import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# The defect of a five-by-five intersection grid

Represent a linear functional on septics by weights at the 36 nodes.
All weights off the grid vanish for the chosen functional. On
ordinary grid nodes, a product of four rows and three columns (or vice
versa) transfers vanishing of a weight across an edge. The density
of the ordinary cells makes this graph connected, so each ordinary
weight is nonzero.

At a missing intersection use evaluation there, or the degree-seven
coefficient along the common direction if the two lines are parallel.
Each factor has a private node, and each singleton private node lies
on the line joining the target to the missing cell.

The preliminary interpolation and line lemmas are adapted from @drdedge,
lefttosolve2/open-math-agents #354602 (Apache-2.0).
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
end
end OMA.S_g_gasca_maeztu_7
end
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

abbrev Row := Finset Point
abbrev Family := Finset Row
def equations (X : Row) (u : Row → Equation) : Prop :=
  ∀ l, IsLine X l → proper (u l) ∧ l = lineSet X (u l)
def fprod (u : Row → Equation) (S : Family) := ∏ l ∈ S, form (u l)
theorem fprod_degree (u : Row → Equation) (S : Family) :
    (fprod u S).totalDegree ≤ S.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa using (sum_le_sum (s := S) (fun t _ => form_degree (u t)))
theorem fprod_val {X : Row} {u : Row → Equation} (e : equations X u)
    {S : Family} (sl : ∀ l ∈ S, IsLine X l) {x : Point} (hx : x ∈ X) :
    valAt x (fprod u S) = 0 ↔ x ∈ S.biUnion id := by
  unfold fprod
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  refine exists_congr fun l => and_congr_right fun hl => ?_
  change _ ↔ x ∈ l
  rw [form_through]
  conv_rhs => rw [(e l (sl l hl)).2, lineSet, mem_filter]
  simp [hx]

/-- Write a septic functional in nodal coordinates. -/
theorem coordinates {X : Row} (h : IsGC 7 X) (d : Curve →ₗ[ℝ] ℝ) :
    ∃ w : Point → ℝ, ∀ f : Curve, f.totalDegree ≤ 7 →
      d f = ∑ x ∈ X, valAt x f * w x := by
  have ex : ∀ x ∈ X, ∃ p : DSpace 7, ∀ y ∈ X,
      valAt y p.val = if y = x then 1 else 0 := by
    intro x hx
    obtain ⟨p,hp⟩ := interpolation_onto h (fun y => if y.val = x then 1 else 0)
    exact ⟨p,fun y hy => congrFun hp ⟨y,hy⟩⟩
  choose! p hp using ex
  refine ⟨fun x => d (p x).val,?_⟩
  intro f deg
  let g := ∑ x ∈ X, valAt x f • (p x).val
  have fg : f = g := by
    apply sub_eq_zero.mp
    apply vanishing_zero h
    · refine (totalDegree_sub ..).trans (max_le deg ?_)
      apply totalDegree_finsetSum_le
      intro x _
      exact (totalDegree_smul_le _ _).trans
        ((mem_restrictTotalDegree _ _ _).mp (p x).property)
    intro y hy
    unfold g
    rw [map_sub,map_sum,sum_eq_single_of_mem y hy]
    · rw [map_smul, hp y hy y hy, if_pos rfl,smul_eq_mul,mul_one,sub_self]
    intro x hx ne
    rw [map_smul,hp x hx y hy,if_neg ne.symm,smul_zero]
  conv_lhs => rw [fg]
  unfold g
  simp only [map_sum,map_smul,smul_eq_mul]

theorem weight {X : Row} {u : Row → Equation} (e : equations X u)
    {d : Curve →ₗ[ℝ] ℝ} {w : Point → ℝ}
    (exp : ∀ f : Curve, f.totalDegree ≤ 7 → d f = ∑ x ∈ X, valAt x f * w x)
    {x : Point} (hx : x ∈ X) {S : Family} (s : IsCover X x S) :
    d (fprod u S) = 0 ↔ w x = 0 := by
  have val := fun y hy => fprod_val e s.2.1 (x := y) hy
  have nz : valAt x (fprod u S) ≠ 0 := by rw [ne_eq,val x hx,s.2.2]; simp
  rw [exp _ ((fprod_degree _ _).trans_eq s.1),sum_eq_single_of_mem x hx]
  · simp [nz]
  intro y hy ne
  have zy := (val y hy).mpr (by rw [s.2.2]; exact mem_erase.mpr ⟨ne,hy⟩)
  rw [zy,zero_mul]

structure Square (X : Row) (D E : Family) : Prop where
  dx : D.card = 5
  ex : E.card = 5
  dl : ∀ l ∈ D, IsLine X l
  el : ∀ l ∈ E, IsLine X l
  dis : Disjoint D E
  left : ∀ x ∈ X \ D.biUnion id, ∃ S, IsCover X x S ∧ D ⊆ S
  right : ∀ x ∈ X \ E.biUnion id, ∃ S, IsCover X x S ∧ E ⊆ S

variable {X : Row} {D E : Family}
theorem Square.sym (g : Square X D E) : Square X E D :=
  ⟨g.ex,g.dx,g.el,g.dl,g.dis.symm,g.right,g.left⟩
theorem Square.cross (g : Square X D E)
    {r c : Row} (hr : r ∈ D) (hc : c ∈ E) : (r ∩ c).card ≤ 1 :=
  (g.dl r hr).overlap (g.el c hc) (fun eq => disjoint_left.mp g.dis hr (eq.symm ▸ hc))

end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical


def Plain (D : Family) (x : Point) : Prop :=
  ∀ r ∈ D, x ∈ r → ∀ t ∈ D, x ∈ t → t = r

def Protect (D E : Family) (C : Row) (u : Row → Equation) (d : Curve →ₗ[ℝ] ℝ) : Prop :=
  ∀ S : Family, S.card ≤ 7 →
    (∀ r ∈ D, ∀ c ∈ E, r ∉ S → c ∉ S → ∃ p ∈ C, p ∈ r ∩ c) → d (fprod u S) = 0

variable {X C : Row} {D E : Family} {u : Row → Equation}
    {d : Curve →ₗ[ℝ] ℝ} {w : Point → ℝ}

theorem Protect.rev (pr : Protect D E C u d) : Protect E D C u d := by
  intro S n ok
  refine pr S n (fun r hr c hc a b => ?_)
  rw [inter_comm]
  exact ok c hc r hr b a

/-- A weight propagates along any row of ordinary cells. The product
of the four other rows and the three other columns vanishes on every
common point except these two and pairs to zero with the functional. -/
theorem adjacent (g : Square X D E) (e : equations X u)
    (exp : ∀ f : Curve, f.totalDegree ≤ 7 → d f = ∑ x ∈ X, valAt x f * w x)
    (pr : Protect D E C u d)
    (live : ∀ p ∈ X, w p ≠ 0 → p ∈ D.biUnion id ∩ E.biUnion id)
    (sub : C ⊆ D.biUnion id ∩ E.biUnion id)
    (ud : ∀ p ∈ C, Plain D p) (ue : ∀ p ∈ C, Plain E p)
    {x y : Point} (hx : x ∈ C) (hy : y ∈ C) (wx : w x = 0)
    {r : Row} (hr : r ∈ D) (xr : x ∈ r) (yr : y ∈ r) : w y = 0 := by
  by_cases eq : x = y
  · exact eq ▸ wx
  obtain ⟨b,hb,xb⟩ := mem_biUnion.mp (mem_inter.mp (sub hx)).2
  obtain ⟨c,hc,yc⟩ := mem_biUnion.mp (mem_inter.mp (sub hy)).2
  change x ∈ b at xb
  change y ∈ c at yc
  have bc : c ≠ b := by
    rintro rfl
    exact eq (card_le_one.mp (g.cross hr hc) x (mem_inter.mpr ⟨xr,xb⟩)
      y (mem_inter.mpr ⟨yr,yc⟩))
  let S := D.erase r ∪ (E.erase b).erase c
  have n : S.card ≤ 7 := by
    refine (card_union_le _ _).trans ?_
    rw [card_erase_of_mem hr,card_erase_of_mem (mem_erase.mpr ⟨bc,hc⟩),
      card_erase_of_mem hb,g.dx,g.ex]
  have zero : d (fprod u S) = 0 := by
    apply pr S n
    intro i hi j hj ni nj
    have ir : i = r := by
      by_contra ne
      exact ni (mem_union_left _ (mem_erase.mpr ⟨ne,hi⟩))
    subst i
    by_cases jb : j = b
    · subst j; exact ⟨x,hx,mem_inter.mpr ⟨xr,xb⟩⟩
    by_cases jc : j = c
    · subst j; exact ⟨y,hy,mem_inter.mpr ⟨yr,yc⟩⟩
    exact (nj (mem_union_right _ (mem_erase.mpr ⟨jc,mem_erase.mpr ⟨jb,hj⟩⟩))).elim
  have lines (l) (hl : l ∈ S) : IsLine X l := by
    rcases mem_union.mp hl with a | a
    · exact g.dl l (mem_erase.mp a).2
    · exact g.el l (mem_erase.mp (mem_erase.mp a).2).2
  have yX := (g.dl _ hr).sub yr
  have vy : valAt y (fprod u S) ≠ 0 := by
    intro ey
    obtain ⟨l,hl,yl⟩ := mem_biUnion.mp ((fprod_val e lines yX).mp ey)
    rcases mem_union.mp hl with a | a
    · exact (mem_erase.mp a).1 (ud y hy r hr yr l (mem_erase.mp a).2 yl)
    · exact (mem_erase.mp a).1 (ue y hy c hc yc l (mem_erase.mp (mem_erase.mp a).2).2 yl)
  rw [exp _ ((fprod_degree _ _).trans n),sum_eq_single_of_mem y yX] at zero
  · exact (mul_eq_zero.mp zero).resolve_left vy
  intro z hz zy
  by_cases wz : w z = 0
  · rw [wz,mul_zero]
  apply mul_eq_zero_of_left
  apply (fprod_val e lines hz).mpr
  obtain ⟨rd,ce⟩ := mem_inter.mp (live z hz wz)
  obtain ⟨i,hi,zi⟩ := mem_biUnion.mp rd
  by_cases ir : i = r
  · subst i
    obtain ⟨j,hj,zj⟩ := mem_biUnion.mp ce
    have jb : j ≠ b := by
      rintro rfl
      have zx := card_le_one.mp (g.cross hr hj) z (mem_inter.mpr ⟨zi,zj⟩)
        x (mem_inter.mpr ⟨xr,xb⟩)
      exact wz (zx.symm ▸ wx)
    have jc : j ≠ c := by
      rintro rfl
      exact zy (card_le_one.mp (g.cross hr hj) z (mem_inter.mpr ⟨zi,zj⟩)
        y (mem_inter.mpr ⟨yr,yc⟩))
    exact mem_biUnion.mpr ⟨j,mem_union_right _ (mem_erase.mpr
      ⟨jc,mem_erase.mpr ⟨jb,hj⟩⟩),zj⟩
  exact mem_biUnion.mpr ⟨i,mem_union_left _ (mem_erase.mpr ⟨ir,hi⟩),zi⟩

end
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

variable {X C : Row} {D E : Family} {u : Row → Equation}
    {d : Curve →ₗ[ℝ] ℝ} {w : Point → ℝ}

theorem solid (h : IsGC 7 X) (g : Square X D E) (e : equations X u)
    (pr : Protect D E C u d)
    (sub : C ⊆ D.biUnion id ∩ E.biUnion id) (big : 20 < C.card)
    (ud : ∀ p ∈ C, Plain D p) (ue : ∀ p ∈ C, Plain E p)
    {P : Curve} (deg : P.totalDegree ≤ 7) (nz : d P ≠ 0)
    (van : ∀ p ∈ D.biUnion id ∩ E.biUnion id, p ∉ C → valAt p P = 0)
    {x : Point} (hx : x ∈ C) {S : Family} (s : IsCover X x S) :
    d (fprod u S) ≠ 0 := by
  obtain ⟨w,exp⟩ := coordinates h d
  have live : ∀ p ∈ X, w p ≠ 0 → p ∈ D.biUnion id ∩ E.biUnion id := by
    intro p hp wp
    apply mem_inter.mpr
    constructor
    · by_contra miss
      obtain ⟨T,t,subT⟩ := g.left p (mem_sdiff.mpr ⟨hp,miss⟩)
      have act := mt (weight e exp hp t).mp wp
      apply act
      apply pr T (le_of_eq t.1)
      intro r hr _ _ ne
      exact (ne (subT hr)).elim
    · by_contra miss
      obtain ⟨T,t,subT⟩ := g.right p (mem_sdiff.mpr ⟨hp,miss⟩)
      have act := mt (weight e exp hp t).mp wp
      apply act
      apply pr T (le_of_eq t.1)
      intro _ _ j hj _ ne
      exact (ne (subT hj)).elim
  obtain ⟨y,hy,wy⟩ : ∃ y ∈ C, w y ≠ 0 := by
    by_contra! all
    apply nz
    rw [exp _ deg]
    refine sum_eq_zero fun p hp => ?_
    by_cases wp : w p = 0
    · rw [wp,mul_zero]
    rw [van p (live p hp wp) (fun pc => wp (all p pc)),zero_mul]
  obtain ⟨b,hb,xb⟩ := mem_biUnion.mp (mem_inter.mp (sub hx)).2
  obtain ⟨c,hc,yc⟩ := mem_biUnion.mp (mem_inter.mp (sub hy)).2
  intro dead
  have wx := (weight e exp ((g.el b hb).sub xb) s).mp dead
  have sd {p q : Point} (hp : p ∈ C) (hq : q ∈ C) (wp : w p = 0) {r : Row} (hr : r ∈ D) := adjacent g e exp pr live sub ud ue hp hq wp hr
  have se {p q : Point} (hp : p ∈ C) (hq : q ∈ C) (wp : w p = 0) {t : Row} (ht : t ∈ E) := adjacent g.sym e exp pr.rev (by rw [inter_comm]; exact live)
    (by rw [inter_comm]; exact sub) ue ud hp hq wp ht
  have bound (r) (hr : r ∈ D) : (r ∩ C).card ≤ 4 := by
    obtain ⟨j,hj,none⟩ : ∃ j ∈ E, ∀ p ∈ r ∩ C, p ∉ j := by
      by_cases meet : ∃ p ∈ r ∩ C, p ∈ b
      · obtain ⟨p,hp,pb⟩ := meet
        obtain ⟨rp,cp⟩ := mem_inter.mp hp
        have wp := se hx cp wx hb xb pb
        refine ⟨c,hc,?_⟩
        intro q hq qc
        obtain ⟨rq,cq⟩ := mem_inter.mp hq
        exact wy (se cq hy (sd cp cq wp hr rp rq) hc qc yc)
      exact ⟨b,hb,fun p hp pb => meet ⟨p,hp,pb⟩⟩
    have incl : r ∩ C ⊆ (E.erase j).biUnion fun t => r ∩ t := by
      intro p hp
      obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (mem_inter.mp (sub (mem_inter.mp hp).2)).2
      have ne : t ≠ j := by rintro rfl;exact none p hp pt
      exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨ne,ht⟩,mem_inter.mpr ⟨(mem_inter.mp hp).1,pt⟩⟩
    apply (card_le_card incl).trans
    refine card_biUnion_le.trans ?_
    have lim := sum_le_sum (s := E.erase j) (fun t ht => g.cross hr (mem_erase.mp ht).2)
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hj,g.ex] at lim
    exact lim
  have incl : C ⊆ D.biUnion fun r => r ∩ C := by
    intro p hp
    obtain ⟨r,hr,pr'⟩ := mem_biUnion.mp (mem_inter.mp (sub hp)).1
    exact mem_biUnion.mpr ⟨r,hr,mem_inter.mpr ⟨pr',hp⟩⟩
  have lim := sum_le_sum bound
  rw [sum_const,smul_eq_mul,g.dx] at lim
  exact (not_le.mpr big) ((card_le_card incl).trans (card_biUnion_le.trans lim))

end
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

variable {X : Row} {D E S : Family} {u : Row → Equation} {z : Point} {a b c : Row}
theorem from_mem (e : equations X u) (ha : IsLine X a) (za : z ∈ a) :
    through (u a) z := by
  have eq := (e a ha).2
  exact (mem_filter.mp (show z ∈ lineSet X (u a) by rw [← eq]; exact za)).2

end
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical


def infinity (x y : ℝ) : Curve →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![Polynomial.C x * Polynomial.X,Polynomial.C y * Polynomial.X]
def topAt (x y : ℝ) : Curve →ₗ[ℝ] ℝ :=
  (Polynomial.lcoeff ℝ 7).comp (infinity x y).toLinearMap

theorem top_witness {x y : ℝ} (nz : x ≠ 0 ∨ y ≠ 0) :
    ∃ P : Curve, P.totalDegree ≤ 7 ∧ topAt x y P ≠ 0 := by
  rcases nz with nx|ny
  · refine ⟨(MvPolynomial.X 0)^7,?_,?_⟩
    · apply (totalDegree_pow ..).trans; simp
    change (infinity x y ((MvPolynomial.X 0)^7)).coeff 7 ≠ 0
    simp [infinity,mul_pow]
    rw [← map_pow,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_self,mul_one]
    exact pow_ne_zero _ nx
  refine ⟨(MvPolynomial.X 1)^7,?_,?_⟩
  · apply (totalDegree_pow ..).trans; simp
  change (infinity x y ((MvPolynomial.X 1)^7)).coeff 7 ≠ 0
  simp [infinity,mul_pow]
  rw [← map_pow,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_self,mul_one]
  exact pow_ne_zero _ ny

theorem top_kill (x y : ℝ) (u : Row → Equation) {S : Family} (n : S.card ≤ 7)
    {l : Row} (hl : l ∈ S) (par : (u l).1*x + (u l).2.1*y = 0) :
    topAt x y (fprod u S) = 0 := by
  have at_inf (a : Equation) :
      infinity x y (form a) = Polynomial.C (a.1*x + a.2.1*y) * Polynomial.X +
        Polynomial.C a.2.2 := by
    simp [form,infinity]
    ring
  change (infinity x y (fprod u S)).coeff 7 = 0
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  unfold fprod
  rw [map_prod, ← mul_prod_erase _ _ hl,at_inf,par,map_zero,zero_mul,zero_add]
  apply lt_of_le_of_lt (Polynomial.natDegree_mul_le)
  have lim (t : Row) (_ : t ∈ S.erase l) :
      (infinity x y (form (u t))).natDegree ≤ 1 := by
    rw [at_inf]
    refine (Polynomial.natDegree_add_le ..).trans (max_le ?_ (by simp))
    exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C,Polynomial.natDegree_X])
  have b := (Polynomial.natDegree_prod_le _ _).trans (sum_le_sum lim)
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hl] at b
  rw [Polynomial.natDegree_C]
  omega

variable {X : Row} {D E S : Family} {u : Row → Equation} {a b : Row}
end
end OMA.S_g_gasca_maeztu_7


open OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

variable {X : Row} {D E S : Family} {u : Row → Equation} {x : Point} {a b : Row}

theorem footprint (h : IsGC 7 X) (g : Square X D E) (e : equations X u)
    (ad : a ∈ D) (be : b ∈ E) (gap : Disjoint a b)
    (hx : x ∈ D.biUnion id ∩ E.biUnion id) (s : IsCover X x S)
    (d : Curve →ₗ[ℝ] ℝ) (act : d (fprod u S) ≠ 0)
    (kill : ∀ T : Family, T.card ≤ 7 → (a ∈ T ∨ b ∈ T) → d (fprod u T) = 0) :
    let Z := D.biUnion id ∩ E.biUnion id
    let A := fun p => valAt p (form (u a))
    let B := fun p => valAt p (form (u b))
    let K := Z.filter fun p => A x * B p = B x * A p
    let Y := fun l => Z.erase x \ (S.erase l).biUnion id
    (∀ l ∈ S, 1 ≤ (Y l).card) ∧ 14 ≤ (∑ l ∈ S, min 2 (Y l).card) + (K.erase x).card := by
  intro Z A B K Y
  obtain ⟨w,exp⟩ := coordinates h d
  have xmem : x ∈ X := by
    obtain ⟨l,hl,xl⟩ := mem_biUnion.mp (mem_inter.mp hx).1
    exact (g.dl _ hl).sub xl
  have wx := mt (weight e exp xmem s).mpr act
  have as' : a ∉ S := fun i => act (kill S s.1.le (Or.inl i))
  have bs : b ∉ S := fun i => act (kill S s.1.le (Or.inr i))
  have live (p) (hp : p ∈ X) (wp : w p ≠ 0) : p ∈ Z := by
    apply mem_inter.mpr
    constructor
    · by_contra out
      obtain ⟨T,t,subT⟩ := g.left p (mem_sdiff.mpr ⟨hp,out⟩)
      have live' := mt (weight e exp hp t).mp wp
      exact live' (kill T t.1.le (Or.inl (subT ad)))
    · by_contra out
      obtain ⟨T,t,subT⟩ := g.right p (mem_sdiff.mpr ⟨hp,out⟩)
      have live' := mt (weight e exp hp t).mp wp
      exact live' (kill T t.1.le (Or.inr (subT be)))
  have either : A x ≠ 0 ∨ B x ≠ 0 := by
    by_contra! bad
    have p (t) (ht : IsLine X t) (v : valAt x (form (u t)) = 0) : x ∈ t := by
      rw [(e _ ht).2]
      exact mem_filter.mpr ⟨xmem,(form_through ..).mp v⟩
    exact disjoint_left.mp gap (p _ (g.dl _ ad) bad.1) (p _ (g.el _ be) bad.2)
  have one (l) (hl : l ∈ S) : 2 ≤ (Y l).card + (Y l ∩ K).card := by
    by_contra! bad
    obtain ⟨i,j,non,van⟩ : ∃ i j : ℝ, i * A x + j * B x ≠ 0 ∧
        ∀ p ∈ Y l, i * A p + j * B p = 0 := by
      by_cases nn : (Y l).Nonempty
      · obtain ⟨y,hy⟩ := nn
        have out : y ∉ K := by
          intro yk
          have := card_pos.mpr (show (Y l ∩ K).Nonempty from ⟨y,mem_inter.mpr ⟨hy,yk⟩⟩)
          have := card_pos.mpr (show (Y l).Nonempty from ⟨y,hy⟩)
          omega
        have ne : A x * B y ≠ B x * A y := fun eq =>
          out (mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).2,eq⟩)
        refine ⟨B y,-A y,?_,?_⟩
        · intro eq;apply ne;linear_combination eq
        intro p hp
        have py := card_le_one.mp (show (Y l).card ≤ 1 by omega) p hp y hy
        rw [py];ring
      rcases either with a1|b1
      · exact ⟨1,0,by simpa using a1,fun p hp => (nn ⟨p,hp⟩).elim⟩
      exact ⟨0,1,by simpa using b1,fun p hp => (nn ⟨p,hp⟩).elim⟩
    let R := S.erase l
    have nr : R.card = 6 := by unfold R;rw [card_erase_of_mem hl,s.1]
    have aux (t) (ht : t ∉ S) (eq : t = a ∨ t = b) :
        d (form (u t) * fprod u R) = 0 := by
      have tr : t ∉ R := fun z => ht (mem_erase.mp z).2
      have n : (insert t R).card ≤ 7 := by rw [card_insert_of_notMem tr,nr]
      have hit : a ∈ insert t R ∨ b ∈ insert t R := by
        rcases eq with rfl|rfl <;> simp
      simpa [fprod,prod_insert tr] using kill (insert t R) n hit
    let F := fun t => form (u t) * fprod u R
    let Q := i • F a + j • F b
    have killed : d Q = 0 := by
      unfold Q F
      rw [map_add,map_smul,map_smul,aux a as' (Or.inl rfl),aux b bs (Or.inr rfl),smul_zero,smul_zero,zero_add]
    have df (t) : (F t).totalDegree ≤ 7 := (totalDegree_mul ..).trans
      ((Nat.add_le_add (form_degree _) (fprod_degree _ _)).trans (by omega))
    have dq : Q.totalDegree ≤ 7 := (totalDegree_add ..).trans (max_le
      ((totalDegree_smul_le _ _).trans (df a)) ((totalDegree_smul_le _ _).trans (df b)))
    have val (p) : valAt p Q = (i * A p + j * B p) * valAt p (fprod u R) := by
      unfold Q F A B
      rw [map_add,map_smul,map_smul,map_mul,map_mul,smul_eq_mul,smul_eq_mul];ring
    have rl (t) (ht : t ∈ R) := s.2.1 t (mem_erase.mp ht).2
    rw [exp Q dq,sum_eq_single_of_mem x xmem] at killed
    · have nx : valAt x (fprod u R) ≠ 0 := by
        intro a0
        obtain ⟨m,hm,xm⟩ := mem_biUnion.mp ((fprod_val e rl xmem).mp a0)
        have xs : x ∈ S.biUnion id := mem_biUnion.mpr ⟨m,(mem_erase.mp hm).2,xm⟩
        rw [s.2.2] at xs
        exact notMem_erase _ _ xs
      rw [val] at killed
      exact mul_ne_zero (mul_ne_zero non nx) wx killed
    intro p hp ne
    by_cases wp : w p = 0
    · rw [wp,mul_zero]
    rw [val]
    by_cases inR : p ∈ R.biUnion id
    · rw [(fprod_val e rl hp).mpr inR,mul_zero,zero_mul]
    rw [van p (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,live p hp wp⟩,inR⟩),zero_mul,zero_mul]
  have dj : (S : Set Row).PairwiseDisjoint (fun l => Y l ∩ K) := by
    intro l hl t ht lt
    apply disjoint_left.mpr
    intro p pl pt
    obtain ⟨a1,a2⟩ := mem_sdiff.mp (mem_inter.mp pl).1
    obtain ⟨ne,zp⟩ := mem_erase.mp a1
    obtain ⟨r,hr,pr⟩ := mem_biUnion.mp (mem_inter.mp zp).1
    have ok : p ∈ S.biUnion id := by rw [s.2.2];exact mem_erase.mpr ⟨ne,(g.dl _ hr).sub pr⟩
    obtain ⟨m,hm,pm⟩ := mem_biUnion.mp ok
    by_cases ml : m = l
    · exact (mem_sdiff.mp (mem_inter.mp pt).1).2
        (mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨ml.symm ▸ lt,hm⟩,pm⟩)
    exact a2 (mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨ml,hm⟩,pm⟩)
  have sub : S.biUnion (fun l => Y l ∩ K) ⊆ K.erase x := by
    intro p hp
    obtain ⟨l,_,h'⟩ := mem_biUnion.mp hp
    exact mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp (mem_inter.mp h').1).1).1,(mem_inter.mp h').2⟩
  have lim := card_le_card sub
  rw [card_biUnion dj] at lim
  have capped (l) (hl : l ∈ S) : 2 ≤ min 2 (Y l).card + (Y l ∩ K).card := by
    have := one l hl
    omega
  refine ⟨?_,?_⟩
  · intro l hl
    have := one l hl
    have : (Y l ∩ K).card ≤ (Y l).card := card_le_card inter_subset_left
    omega
  have n := sum_le_sum capped
  rw [sum_add_distrib,sum_const,smul_eq_mul,s.1] at n
  exact n.trans (Nat.add_le_add_left lim _)

end
end OMA.S_g_gasca_maeztu_7


namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

variable {X : Row} {D E S : Family} {u : Row → Equation} {x : Point} {a b : Row}
theorem small_ray (g : Square X D E) (e : equations X u)
    (ad : a ∈ D) (be : b ∈ E) (gap : Disjoint a b)
    (occ : ∀ r ∈ D, r ≠ a → (r ∩ b).Nonempty)
    (hx : x ∈ D.biUnion id ∩ E.biUnion id) :
    let Z := D.biUnion id ∩ E.biUnion id
    let A := fun p => valAt p (form (u a))
    let B := fun p => valAt p (form (u b))
    let K := Z.filter fun p => A x * B p = B x * A p
    (K.erase x).card ≤ 3 := by
  intro Z A B K
  have xk : x ∈ K := mem_filter.mpr ⟨hx,mul_comm _ _⟩
  rw [card_erase_of_mem xk]
  suffices K.card ≤ 4 by omega
  have sub : K ⊆ Z := filter_subset _ _
  have xsub : Z ⊆ X := by
    intro p hp
    obtain ⟨r,hr,pr⟩ := mem_biUnion.mp (mem_inter.mp hp).1
    exact (g.dl _ hr).sub pr
  have atLine (r) (hr : IsLine X r) {p : Point} (hp : p ∈ X) :
      valAt p (form (u r)) = 0 ↔ p ∈ r := by
    rw [form_through]
    conv_rhs => rw [(e r hr).2,lineSet,mem_filter]
    simp [hp]
  have va (p) (hp : p ∈ X) : A p = 0 ↔ p ∈ a := atLine a (g.dl _ ad) hp
  have vb (p) (hp : p ∈ X) : B p = 0 ↔ p ∈ b := atLine b (g.el _ be) hp
  have ax : A x = 0 ↔ x ∈ a := va x (xsub hx)
  have bx : B x = 0 ↔ x ∈ b := vb x (xsub hx)
  have det (p) (hp : p ∈ K) : A x * B p = B x * A p := (mem_filter.mp hp).2
  by_cases aa : A x = 0
  · have bb : B x ≠ 0 := fun h => disjoint_left.mp gap (ax.mp aa) (bx.mp h)
    have incl : K ⊆ (E.erase b).biUnion (fun t => a ∩ t) := by
      intro p hp
      have z := det p hp
      rw [aa,zero_mul] at z
      have pa := (va p (xsub (sub hp))).mp ((mul_eq_zero.mp z.symm).resolve_left bb)
      obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (mem_inter.mp (sub hp)).2
      have ne : t ≠ b := fun eq => disjoint_left.mp gap pa (eq ▸ pt)
      exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨ne,ht⟩,mem_inter.mpr ⟨pa,pt⟩⟩
    have lim := sum_le_sum (s := E.erase b) (fun t ht => g.cross ad (mem_erase.mp ht).2)
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem be,g.ex] at lim
    exact (card_le_card incl).trans (card_biUnion_le.trans lim)
  have away (p) (hp : p ∈ K) : p ∉ a := by
    intro pa
    have q := det p hp
    rw [(va p (xsub (sub hp))).mpr pa,mul_zero] at q
    exact disjoint_left.mp gap pa ((vb p (xsub (sub hp))).mp ((mul_eq_zero.mp q).resolve_left aa))
  have incl : K ⊆ (D.erase a).biUnion (fun r => r ∩ K) := by
    intro p hp
    obtain ⟨r,hr,pr⟩ := mem_biUnion.mp (mem_inter.mp (sub hp)).1
    have ne : r ≠ a := fun eq => away p hp (eq ▸ pr)
    exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨ne,hr⟩,mem_inter.mpr ⟨pr,hp⟩⟩
  let v : Equation := (A x * (u b).1 - B x * (u a).1,
    A x * (u b).2.1 - B x * (u a).2.1, A x * (u b).2.2 - B x * (u a).2.2)
  have ray (p) : through v p ↔ A x * B p = B x * A p := by
    have eval (t) : valAt p (form (u t)) = (u t).1*p.1+(u t).2.1*p.2+(u t).2.2 := by
      simp [valAt,form]
    unfold through v A B
    simp only [eval]
    constructor <;> intro q <;> linear_combination q
  have bound (r) (hr : r ∈ D.erase a) : (r ∩ K).card ≤ 1 := by
    obtain ⟨ne,rd⟩ := mem_erase.mp hr
    by_cases bb : B x = 0
    · refine (card_le_card (show r ∩ K ⊆ r ∩ b from ?_)).trans (g.cross rd be)
      intro p hp
      obtain ⟨pr,pk⟩ := mem_inter.mp hp
      have q := det p pk
      rw [bb,zero_mul] at q
      exact mem_inter.mpr ⟨pr,(vb p (xsub (sub pk))).mp ((mul_eq_zero.mp q).resolve_left aa)⟩
    obtain ⟨z,hz⟩ := occ r rd ne
    obtain ⟨zr,zb⟩ := mem_inter.mp hz
    have rl := g.dl _ rd
    refine card_le_one.mpr ?_
    intro p hp q hq
    by_contra diff
    obtain ⟨pr,pk⟩ := mem_inter.mp hp
    obtain ⟨qr,qk⟩ := mem_inter.mp hq
    have zv := through_of_shared (e _ rl).1 diff (from_mem e rl pr) (from_mem e rl qr)
      ((ray p).mpr (det p pk)) ((ray q).mpr (det q qk)) (from_mem e rl zr)
    have zd := (ray z).mp zv
    rw [(vb z (rl.sub zr)).mpr zb,mul_zero] at zd
    exact disjoint_left.mp gap ((va z (rl.sub zr)).mp ((mul_eq_zero.mp zd.symm).resolve_left bb)) zb
  have lim := sum_le_sum bound
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem ad,g.dx] at lim
  exact (card_le_card incl).trans (card_biUnion_le.trans lim)

end
end OMA.S_g_gasca_maeztu_7


namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

variable {X : Row} {D E S : Family} {u : Row → Equation} {x : Point} {a b : Row}
theorem occupied (g : Square X D E) (ad : a ∈ D) (be : b ∈ E) (gap : Disjoint a b)
    (big : (D.biUnion id ∩ E.biUnion id).card = 24) :
    ∀ r ∈ D, r ≠ a → (r ∩ b).Nonempty := by
  intro r hr ne
  by_contra miss
  let L := ((D ×ˢ E).erase (a,b)).erase (r,b)
  have n : L.card = 23 := by
    have hmem : (r,b) ∈ (D ×ˢ E).erase (a,b) :=
      mem_erase.mpr ⟨by simp [ne],mem_product.mpr ⟨hr,be⟩⟩
    unfold L
    rw [card_erase_of_mem hmem,card_erase_of_mem (mem_product.mpr ⟨ad,be⟩),
      card_product,g.dx,g.ex]
  have sub : D.biUnion id ∩ E.biUnion id ⊆ L.biUnion (fun p => p.1 ∩ p.2) := by
    intro y hy
    obtain ⟨i,hi,yi⟩ := mem_biUnion.mp (mem_inter.mp hy).1
    obtain ⟨j,hj,yj⟩ := mem_biUnion.mp (mem_inter.mp hy).2
    have n1 : (i,j) ≠ (r,b) := by
      intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact miss ⟨y,mem_inter.mpr ⟨yi,yj⟩⟩
    have n2 : (i,j) ≠ (a,b) := by
      intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact disjoint_left.mp gap yi yj
    exact mem_biUnion.mpr ⟨(i,j),mem_erase.mpr ⟨n1,mem_erase.mpr
      ⟨n2,mem_product.mpr ⟨hi,hj⟩⟩⟩,mem_inter.mpr ⟨yi,yj⟩⟩
  have bound (p) (hp : p ∈ L) : (p.1 ∩ p.2).card ≤ 1 := by
    obtain ⟨i,j⟩ := mem_product.mp (mem_erase.mp (mem_erase.mp hp).2).2
    exact g.cross i j
  have lim := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum bound))
  rw [sum_const,smul_eq_mul,mul_one,n,big] at lim
  omega

theorem functional (g : Square X D E) (e : equations X u) (ad : a ∈ D) (_be : b ∈ E) :
    ∃ d : Curve →ₗ[ℝ] ℝ, (∃ P : Curve, P.totalDegree ≤ 7 ∧ d P ≠ 0) ∧
      ∀ T : Family, T.card ≤ 7 → (a ∈ T ∨ b ∈ T) → d (fprod u T) = 0 := by
  let k := (u a).1*(u b).2.1-(u a).2.1*(u b).1
  by_cases nk : k = 0
  · let v := (u a).2.1
    let w := -(u a).1
    have nz : v ≠ 0 ∨ w ≠ 0 := by
      rcases (e a (g.dl a ad)).1 with h|h
      · exact Or.inr (neg_ne_zero.mpr h)
      exact Or.inl h
    refine ⟨topAt v w,top_witness nz,?_⟩
    rintro T n (ha|hb)
    · exact top_kill v w u n ha (by unfold v w;ring)
    · exact top_kill v w u n hb (by unfold v w;unfold k at nk;linear_combination -nk)
  let p : Point := (((u a).2.1*(u b).2.2-(u a).2.2*(u b).2.1)/k,
    ((u a).2.2*(u b).1-(u a).1*(u b).2.2)/k)
  have ap : through (u a) p := by
    unfold through p
    dsimp only
    field_simp
    unfold k;ring
  have bp : through (u b) p := by
    unfold through p
    dsimp only
    field_simp
    unfold k;ring
  refine ⟨(valAt p).toLinearMap,⟨1,by simp,by simp⟩,?_⟩
  intro T _ h
  change valAt p (fprod u T) = 0
  rw [fprod,map_prod]
  rcases h with ha|hb
  · exact prod_eq_zero ha ((form_through ..).mpr ap)
  exact prod_eq_zero hb ((form_through ..).mpr bp)

/-- Every common target has at least eleven common nodes covered privately. -/
theorem eleven (h : IsGC 7 X) (g : Square X D E) (e : equations X u)
    (ad : a ∈ D) (be : b ∈ E) (gap : Disjoint a b)
    (big : (D.biUnion id ∩ E.biUnion id).card = 24)
    (ud : ∀ p ∈ D.biUnion id ∩ E.biUnion id, Plain D p)
    (ue : ∀ p ∈ D.biUnion id ∩ E.biUnion id, Plain E p)
    (hx : x ∈ D.biUnion id ∩ E.biUnion id) (s : IsCover X x S) :
    let Y := fun l => (D.biUnion id ∩ E.biUnion id).erase x \ (S.erase l).biUnion id
    (∀ l ∈ S, 1 ≤ (Y l).card) ∧ 11 ≤ ∑ l ∈ S, min 2 (Y l).card := by
  obtain ⟨d,⟨P,deg,nz⟩,kill⟩ := functional g e ad be
  have pr : Protect D E (D.biUnion id ∩ E.biUnion id) u d := by
    intro T n good
    apply kill T n
    by_contra! bad
    obtain ⟨p,_,hp⟩ := good a ad b be bad.1 bad.2
    exact disjoint_left.mp gap (mem_inter.mp hp).1 (mem_inter.mp hp).2
  have act := solid h g e pr Subset.rfl (by omega) ud ue deg nz
    (fun _ hp hnp => (hnp hp).elim) hx s
  have low := footprint h g e ad be gap hx s d act kill
  have high := small_ray g e ad be gap (occupied g ad be gap big) hx
  dsimp only at low high ⊢
  have bound {i j : ℕ} (h : 14 ≤ i + j) (b : j ≤ 3) : 11 ≤ i := by omega
  exact ⟨low.1,bound low.2 high⟩

end
end OMA.S_g_gasca_maeztu_7




namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
variable {X : Row} {D E S : Family} {u : Row → Equation} {x : Point} {a b : Row}

theorem has_big_cover (h : IsGC 7 X) (e : equations X u)
    (d : D.card = 5) (dl : ∀ l ∈ D, IsLine X l) (md : IsGC 2 (X \ D.biUnion id))
    (x : Point) (xp : x ∈ X \ D.biUnion id) :
    ∃ S, IsCover X x S ∧ D ⊆ S := by
  obtain ⟨L,good,cov⟩ := md.2 x xp
  let T := univ.image (fun i => lineSet X (L i))
  let B := D ∪ T
  have ts : T.card ≤ 2 := card_image_le.trans (by simp)
  have bs : B.card ≤ 7 := (card_union_le D T).trans (by omega)
  have bl : ∀ l ∈ B, IsLine X l := by
    intro l hl
    rcases mem_union.mp hl with il|il
    · exact dl _ il
    obtain ⟨i,_,rfl⟩ := mem_image.mp il
    exact ⟨L i,good i,rfl⟩
  have eq : B.biUnion id = X.erase x := by
    ext p
    constructor
    · intro hp
      obtain ⟨l,lb,pl⟩ := mem_biUnion.mp hp
      refine mem_erase.mpr ⟨?_,(bl _ lb).sub pl⟩
      intro same
      subst p
      rcases mem_union.mp lb with ld|lt
      · exact (mem_sdiff.mp xp).2 (mem_biUnion.mpr ⟨l,ld,pl⟩)
      obtain ⟨i,_,rfl⟩ := mem_image.mp lt
      exact (cov x xp).mp ⟨i,(mem_filter.mp pl).2⟩ rfl
    intro hp
    obtain ⟨ne,px⟩ := mem_erase.mp hp
    by_cases pd : p ∈ D.biUnion id
    · exact biUnion_subset_biUnion_of_subset_left id subset_union_left pd
    obtain ⟨i,hi⟩ := (cov p (mem_sdiff.mpr ⟨px,pd⟩)).mpr ne
    exact mem_biUnion.mpr ⟨_,mem_union_right _ (mem_image_of_mem _ (mem_univ i)),mem_filter.mpr ⟨px,hi⟩⟩
  have eq2 : (B.biUnion fun t => lineSet X (u t)) = B.biUnion id := by
    refine biUnion_congr rfl ?_
    exact fun t ht => (e t (bl _ ht)).2.symm
  have q := union_capacity h B u (fun l hl => (e l (bl _ hl)).1) bs
  rw [eq2,eq,card_erase_of_mem (mem_sdiff.mp xp).1,h.1] at q
  refine ⟨B,⟨?_,bl,eq⟩,subset_union_left⟩
  have : 5 ≤ B.card := d.symm.le.trans (card_le_card (show D ⊆ B from subset_union_left))
  generalize B.card = k at *
  interval_cases k <;> norm_num at *

theorem incidence {α : Type} [DecidableEq α] (R : Finset (Finset α)) (A : Finset α) :
    (∑ x ∈ A, (R.filter fun l => x ∈ l).card) = ∑ l ∈ R, (l ∩ A).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← card_filter]
  simp [filter_mem_eq_inter,inter_comm]

/-- For two full families the common 24 nodes consume all but one of
the 25 available pairs of traces. Count the excess on both sides. -/
theorem cross {α : Type} [DecidableEq α] {A : Finset α}
    {R Q : Finset (Finset α)} (n : A.card = 36)
    (rs : R.biUnion id ⊆ A) (qs : Q.biUnion id ⊆ A)
    (r : R.card = 5) (q : Q.card = 5)
    (rc : (R.biUnion id).card = 30) (qc : (Q.biUnion id).card = 30)
    (apart : Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (meet : ∀ l ∈ R, ∀ t ∈ Q, (l ∩ t).card ≤ 1) :
    (∑ x ∈ Q.biUnion id, ((R.filter fun l => x ∈ l).card - 1)) +
      (∑ x ∈ R.biUnion id, ((Q.filter fun l => x ∈ l).card - 1)) +
      ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card = 1 := by
  let B := R.biUnion id ∩ Q.biUnion id
  let deg (W : Finset (Finset α)) (x : α) := (W.filter fun l => x ∈ l).card
  have trim (W T : Finset (Finset α)) :
      (∑ x ∈ T.biUnion id, (deg W x - 1)) =
      ∑ x ∈ W.biUnion id ∩ T.biUnion id, (deg W x - 1) := by
    symm
    refine sum_subset inter_subset_right ?_
    intro x hx out
    have empty : W.filter (fun l => x ∈ l) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro l hl
      exact out (mem_inter.mpr ⟨mem_biUnion.mpr ⟨l,(mem_filter.mp hl).1,
        (mem_filter.mp hl).2⟩,hx⟩)
    simp [deg,empty]
  have positive (W : Finset (Finset α)) (x : α) (hx : x ∈ W.biUnion id) :
      1 ≤ deg W x := by
    obtain ⟨l,hl,xl⟩ := mem_biUnion.mp hx
    exact card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,xl⟩⟩
  have size : B.card = 24 := by
    have u : R.biUnion id ∪ Q.biUnion id = A := by
      apply Subset.antisymm (union_subset rs qs)
      intro x hx
      by_contra bad
      rw [mem_union,not_or] at bad
      exact disjoint_left.mp apart (mem_sdiff.mpr ⟨hx,bad.1⟩) (mem_sdiff.mpr ⟨hx,bad.2⟩)
    have t := card_union_add_card_inter (R.biUnion id) (Q.biUnion id)
    rw [u] at t
    unfold B
    omega

  let holes := ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card
  have grid : (∑ x ∈ B, deg R x * deg Q x) + holes = 25 := by
    have e : (∑ x ∈ B, deg R x * deg Q x) = ∑ l ∈ R, ∑ x ∈ l ∩ B, deg Q x := by
      simp only [deg,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [← sum_filter,filter_mem_eq_inter,inter_comm]
    unfold holes
    rw [e,card_filter,sum_product,← sum_add_distrib]
    calc
      _ = ∑ _l ∈ R, 5 := by
        refine sum_congr rfl fun l hl => ?_
        unfold deg
        rw [incidence,← sum_add_distrib]
        calc
          _ = ∑ _t ∈ Q, 1 := by
            refine sum_congr rfl fun t ht => ?_
            have same : t ∩ (l ∩ B) = l ∩ t := by
              ext x
              simp only [mem_inter]
              exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,mem_inter.mpr
                ⟨mem_biUnion.mpr ⟨l,hl,h.1⟩,mem_biUnion.mpr ⟨t,ht,h.2⟩⟩⟩⟩
            rw [same]
            by_cases d : Disjoint l t
            · simp [d,disjoint_iff_inter_eq_empty.mp d]
            · have pos : 0 < (l ∩ t).card := Nat.pos_of_ne_zero (fun z =>
                d (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp z)))
              have h := meet l hl t ht
              simp only [if_neg d,add_zero]
              omega
          _ = 5 := by simp [q]
      _ = 25 := by simp [r]
  have cost : (∑ x ∈ B, ((deg R x - 1) + (deg Q x - 1) + 1)) ≤ 25 := by
    refine le_trans ?_ ((Nat.le_add_right _ holes).trans grid.le)
    refine sum_le_sum fun x hx => ?_
    have a := positive R x (mem_inter.mp hx).1
    have b := positive Q x (mem_inter.mp hx).2
    have p := Nat.mul_le_mul_left (deg R x - 1) b
    have eq : (deg R x - 1) * deg Q x + deg Q x = deg R x * deg Q x := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel a]
    omega
  rw [sum_add_distrib,← card_eq_sum_ones,size] at cost
  have exactCost : (∑ x ∈ B, deg R x * deg Q x) =
      ∑ x ∈ B, ((deg R x - 1) + (deg Q x - 1) + 1) := by
    refine sum_congr rfl fun x hx => ?_
    have d : deg R x - 1 + (deg Q x - 1) ≤
        ∑ y ∈ B, ((deg R y - 1) + (deg Q y - 1)) :=
      single_le_sum (f := fun y => deg R y - 1 + (deg Q y - 1)) (fun _ _ => Nat.zero_le _) hx
    have a := positive R x (mem_inter.mp hx).1
    have b := positive Q x (mem_inter.mp hx).2
    rcases (show deg R x = 1 ∨ deg Q x = 1 by omega) with h|h
    · rw [h,one_mul]
      omega
    · rw [h,mul_one]
      omega
  rw [exactCost,sum_add_distrib,sum_add_distrib,← card_eq_sum_ones,size] at grid
  change (∑ x ∈ Q.biUnion id, (deg R x - 1)) + (∑ x ∈ R.biUnion id, (deg Q x - 1)) + holes = 1
  rw [trim R Q,trim Q R,inter_comm (Q.biUnion id)]
  unfold B at grid
  omega


end
end OMA.S_g_gasca_maeztu_7

open Finset OMA.S_g_gasca_maeztu_7 OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1
open scoped Classical

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro X gc hit line cov u e cap flat four G size full gc2 D hd E he ne dis apart Z big a ad b be
    gap avoids x hx S s
  obtain ⟨dl,dc,dr⟩ := (full D).mp hd
  obtain ⟨el,ec,er⟩ := (full E).mp he
  have g : Square X D E := ⟨dc,ec,dl,el,dis,
    has_big_cover gc e dc dl (gc2 D hd),has_big_cover gc e ec el (gc2 E he)⟩
  have sub (F : Family) (fl : ∀ l ∈ F, IsLine X l) : F.biUnion id ⊆ X := by
    intro p hp
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp hp
    exact (fl _ hl).sub pl
  have rel := cross (show X.card = 36 from gc.1) (sub D dl) (sub E el)
    dc ec dr er apart (fun _ ha _ hb => g.cross ha hb)
  have bad : 0 < ((D ×ˢ E).filter fun p => Disjoint p.1 p.2).card :=
    card_pos.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ad,be⟩,gap⟩⟩
  apply eleven gc g e ad be gap big _ _ hx s
  · intro p hp
    exact few (D := D) (mem_inter.mp hp).2 (by omega)
  · intro p hp
    exact few (D := E) (mem_inter.mp hp).1 (by omega)
