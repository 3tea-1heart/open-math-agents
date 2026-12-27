import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
# Two five-line families with 24 shared nodes

Credit: @remuonageru
Source: https://arxiv.org/abs/2507.11207, Section 1, for interpolation and GC sets.
Source: https://github.com/lefttosolve2/open-math-agents/pull/376753 (via LTS Wiki).
The dimension and evaluation arguments adapt the interpolation in the proof of
residual by @drdedge (Apache-2.0).

For the missing intersection we use evaluation there, or a leading coefficient
when the lines are parallel. At a doubled node we use a derivative along the
column. Interpolation writes each functional as a weighted sum over the nodes.
All exterior weights vanish since the covers there use a whole family.

The regular cells are those away from the defect. Products of three rows and
four columns show that every regular cell in the exceptional column has nonzero
weight. Products of four rows and three columns propagate this to all other
regular cells. Applying the result to a fundamental product yields the required
constraint on its factors.
-/

noncomputable section
namespace GridSeven
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

abbrev Pt := ℝ × ℝ
abbrev Vec := ℝ × ℝ × ℝ
abbrev Tr := Finset Pt
abbrev Fam := Finset Tr
abbrev Labels := Tr → Vec
abbrev Poly := MvPolynomial (Fin 2) ℝ

def ev (v : Vec) (x : Pt) : ℝ := v.1*x.1 + v.2.1*x.2 + v.2.2
def dir (v : Vec) (d : Pt) : ℝ := v.1*d.1 + v.2.1*d.2
def Valid (v : Vec) : Prop := v.1 ≠ 0 ∨ v.2.1 ≠ 0
def Line (X l : Tr) : Prop := ∃ v : Vec, Valid v ∧ l = X.filter fun p => ev v p = 0
def Correct (X : Tr) (u : Labels) : Prop := ∀ l, Line X l →
  Valid (u l) ∧ l = X.filter fun p => ev (u l) p = 0
def Cover (X : Tr) (x : Pt) (S : Fam) : Prop :=
  S.card = 7 ∧ (∀ l ∈ S, Line X l) ∧ S.biUnion id = X.erase x
def outside (X : Tr) (D : Fam) : Prop :=
  ∀ x ∈ X \ D.biUnion id, ∀ S, Cover X x S → D ⊆ S

def form (v : Vec) : Poly :=
  MvPolynomial.C v.1 * MvPolynomial.X 0 + MvPolynomial.C v.2.1 * MvPolynomial.X 1 +
    MvPolynomial.C v.2.2
def piece (u : Labels) (S : Fam) : Poly := ∏ l ∈ S, form (u l)
def sample (u : Labels) (S : Fam) (x : Pt) : ℝ := ∏ l ∈ S, ev (u l) x
def Represents (X : Tr) (u : Labels) (W : Pt → ℝ) (Q : Fam → Prop) : Prop :=
  ∀ S : Fam, S.card = 7 → (∀ l ∈ S, Line X l) →
    ((∑ p ∈ X, W p * sample u S p) ≠ 0 ↔ Q S)
def Plain (D : Fam) (p : Pt) : Prop := ∀ r ∈ D, p ∈ r → ∀ t ∈ D, p ∈ t → t = r
def base (D E : Fam) : Tr := D.biUnion id ∩ E.biUnion id

structure Board (X : Tr) (u : Labels) (D E : Fam) : Prop where
  gc : IsGC 7 X
  ok : Correct X u
  rows : D.card = 5
  cols : E.card = 5
  dl : ∀ l ∈ D, Line X l
  el : ∀ l ∈ E, Line X l
  disj : Disjoint D E
  outD : outside X D
  outE : outside X E
  count : (base D E).card = 24

def AtMost (X : Tr) : Prop :=
  ∀ r s : Tr, Line X r → Line X s → r ≠ s → ∀ p ∈ r, p ∈ s → ∀ q ∈ r, q ∈ s → p = q

def goodAt (R : Fam) (b : Tr) (r s : Tr) : Prop := r ∉ R ∨ s ≠ b

structure Regular (D E : Fam) (G : Tr) (R : Fam) (b : Tr) : Prop where
  rows : R ⊆ D
  column : b ∈ E
  nonempty : R.Nonempty
  sub : G ⊆ base D E
  simpleD : ∀ p ∈ G, Plain D p
  simpleE : ∀ p ∈ G, Plain E p
  cell : ∀ r ∈ D, ∀ s ∈ E, (∃ p ∈ G, p ∈ r ∧ p ∈ s) ↔ goodAt R b r s

def leftTest (D E : Fam) (a r b : Tr) := ((D.erase r).erase a) ∪ E.erase b
def rightTest (D E : Fam) (r b s : Tr) := D.erase r ∪ ((E.erase b).erase s)
def weighted (G : Tr) (W : Pt → ℝ) (u : Labels) (S : Fam) : ℝ :=
  ∑ p ∈ G, W p * sample u S p

lemma ev_iff {X l : Tr} {u : Labels} (ok : Correct X u) (hl : Line X l)
    {p : Pt} (hp : p ∈ X) : ev (u l) p = 0 ↔ p ∈ l := by
  exact ⟨fun he => (ok l hl).2.symm ▸ mem_filter.mpr ⟨hp, he⟩,
    fun h => (mem_filter.mp ((ok l hl).2 ▸ h : p ∈ X.filter fun q => ev (u l) q = 0)).2⟩

lemma sub_line {X l : Tr} (hl : Line X l) : l ⊆ X := by
  obtain ⟨v, _, rfl⟩ := hl
  exact filter_subset _ _

lemma base_sub {X : Tr} {u : Labels} {D E : Fam} (A : Board X u D E) :
    base D E ⊆ X := by
  intro p hp
  obtain ⟨r, hr, h⟩ := mem_biUnion.mp (mem_inter.mp hp).1
  exact sub_line (A.dl r hr) h

-- Degree count and separating polynomials adapted from drdedge's interpolation proof.
open MvPolynomial in
private lemma interp_dim (d : ℕ) :
    Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) = (d+2)*(d+1)/2 := by
  let exps (d : ℕ) : Set (Fin 2 →₀ ℕ) :=
    {m | m.sum (fun _ e => e) ≤ d}
  have exps_iff (d : ℕ) (m : Fin 2 →₀ ℕ) :
      m ∈ exps d ↔ m 0 + m 1 ≤ d := by
    simp only [exps, Set.mem_ofPred_eq]
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  let expEquiv (d : ℕ) : ↥(exps d) ≃ (Σ i : Fin (d+1), Fin (i.val+1)) := {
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
  }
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

open MvPolynomial in
set_option maxHeartbeats 1000000 in
lemma interpolate {X : Tr} (gc : IsGC 7 X) (u : Labels) :
    ∀ L : Poly →ₗ[ℝ] ℝ, ∃ W : Pt → ℝ,
      ∀ S : Fam, S.card = 7 → (∑ p ∈ X, W p * sample u S p) = L (piece u S) := by
  let DSpace := restrictTotalDegree (Fin 2) ℝ 7
  let valAt (p : Pt) : Poly →ₐ[ℝ] ℝ := aeval ![p.1, p.2]
  have form_eval (v : Vec) (p : Pt) : valAt p (form v) = ev v p := by
    simp [valAt, form, ev]
  have form_degree (v : Vec) : (form v).totalDegree ≤ 1 := by
    unfold form
    apply (totalDegree_add _ _).trans
    refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
    · exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)
    · simp
  let samples : DSpace →ₗ[ℝ] (↥X → ℝ) := {
    toFun f p := valAt p.val f.val
    map_add' f g := by
      ext p
      change valAt p.val (f.val + g.val) = _
      exact map_add _ _ _
    map_smul' a f := by
      ext p
      change valAt p.val (a • f.val) = a • valAt p.val f.val
      exact map_smul _ _ _
  }
  have sep (x : ↥X) :
      ∃ q : DSpace, ∀ y : ↥X, samples q y = if y = x then 1 else 0 := by
    obtain ⟨L, _, cov⟩ := gc.2 x.val x.property
    let F := ∏ i : Fin 7, form (L i)
    have degree : F.totalDegree ≤ 7 := by
      refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
      simpa using (sum_le_sum (s := (univ : Finset (Fin 7)))
        (fun i _ => form_degree (L i)))
    have hx : valAt x.val F ≠ 0 := by
      unfold F
      rw [map_prod]
      apply prod_ne_zero_iff.mpr
      intro i _ e
      rw [form_eval] at e
      exact (cov x.val x.property).mp ⟨i, e⟩ rfl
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
        exact prod_eq_zero (mem_univ i) ((form_eval _ _).trans hi)
      rw [z, mul_zero]
  choose q hq using sep
  have reconstruct (g : ↥X → ℝ) : samples (∑ x : ↥X, g x • q x) = g := by
    rw [map_sum]
    ext y
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
    simp
  have hinj : Function.Injective samples := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
      (fun g => ⟨_, reconstruct g⟩)
    dsimp only [DSpace]
    rw [interp_dim, Module.finrank_pi, Fintype.card_coe, gc.1]
  -- Restrict the functional to degree seven and evaluate it on the cardinal basis.
  intro L
  let F : DSpace →ₗ[ℝ] ℝ := L.comp DSpace.subtype
  let W (p : Pt) := if hp : p ∈ X then F (q ⟨p, hp⟩) else 0
  refine ⟨W, ?_⟩
  intro S hs
  have deg : (piece u S).totalDegree ≤ 7 := by
    refine (totalDegree_finsetProd S (fun l => form (u l))).trans ?_
    simpa [hs] using (sum_le_sum (s := S) (fun l _ => form_degree (u l)))
  let f : DSpace := ⟨piece u S, (mem_restrictTotalDegree _ _ _).mpr deg⟩
  have expansion : (∑ x : ↥X, sample u S x.val • q x) = f := by
    apply hinj
    rw [reconstruct]
    ext x
    change sample u S x.val = valAt x.val (piece u S)
    simp only [piece, sample, map_prod, form_eval]
  rw [← Finset.sum_attach]
  change (∑ x : ↥X, W x.val * sample u S x.val) = F f
  rw [← expansion, map_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [W, dif_pos x.property, map_smul, smul_eq_mul, mul_comm]

-- Avoid the finitely many slopes that would put another point on the line.
private lemma covers_singleton {X : Tr} {q : Pt} (hq : q ∈ X) : Line X {q} := by
  obtain ⟨a, ha⟩ := (X.image fun p => (q.1-p.1)/(p.2-q.2)).exists_notMem
  refine ⟨(1, a, -(q.1 + a*q.2)), Or.inl one_ne_zero, ?_⟩
  apply Finset.ext
  intro p
  rw [mem_singleton, mem_filter]
  constructor
  · rintro rfl
    exact ⟨hq, by simp [ev]⟩
  · rintro ⟨hp, he⟩
    change 1 * p.1 + a * p.2 + -(q.1 + a * q.2) = 0 at he
    by_cases hs : p.2 = q.2
    · rw [hs] at he
      exact Prod.ext (by linarith) hs
    · exfalso
      apply ha
      refine mem_image.mpr ⟨p, hp, ?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr hs)).mpr
      linarith

-- A witness gives at most seven distinct traces. Adding singleton traces
-- of points it already covers preserves the union and avoids x.
lemma has_cover {X : Tr} (gc : IsGC 7 X) (x : Pt) (hx : x ∈ X) :
    ∃ S, Cover X x S := by
  obtain ⟨L, valid, hits⟩ := gc.2 x hx
  let trace := fun i : Fin 7 => X.filter fun p => ev (L i) p = 0
  let A := univ.image trace
  let B := (X.erase x).image fun p => ({p} : Tr)
  have small : A.card ≤ 7 := card_image_le.trans_eq (card_fin 7)
  have large : 7 ≤ B.card := by
    unfold B
    rw [card_image_of_injective _ Finset.singleton_injective, card_erase_of_mem hx, gc.1]
    decide
  have good (l : Tr) (hl : l ∈ A ∪ B) : Line X l ∧ l ⊆ X.erase x := by
    rcases mem_union.mp hl with ha | hb
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      refine ⟨⟨L i, valid i, rfl⟩, ?_⟩
      intro p hp
      obtain ⟨h, he⟩ := mem_filter.mp hp
      exact mem_erase.mpr ⟨(hits p h).mp ⟨i, he⟩, h⟩
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
      exact ⟨covers_singleton (mem_erase.mp hq).2, singleton_subset_iff.mpr hq⟩
  obtain ⟨S, sub, sup, size⟩ := exists_subsuperset_card_eq (subset_union_left (s₂ := B)) small
    (large.trans (card_le_card subset_union_right))
  refine ⟨S, size, fun l hl => (good l (sup hl)).1, ?_⟩
  apply Finset.ext
  intro p
  constructor
  · intro hp
    obtain ⟨l, hl, h⟩ := mem_biUnion.mp hp
    exact (good l (sup hl)).2 h
  · intro hp
    obtain ⟨hne, h⟩ := mem_erase.mp hp
    obtain ⟨i, hi⟩ := (hits p h).mpr hne
    exact mem_biUnion.mpr ⟨trace i, sub (mem_image_of_mem trace (mem_univ i)),
      mem_filter.mpr ⟨h, hi⟩⟩

open Polynomial in
private lemma constant_functional (u : Labels) (d : Pt) (k : ℝ) :
    ∃ L : Poly →ₗ[ℝ] ℝ, ∀ S : Fam, S.card = 7 →
      L (piece u S) = ∏ l ∈ S, (dir (u l) d + (u l).2.2 * k) := by
  by_cases hk : k = 0
  · -- Along the ray T d, the coefficient of degree seven selects the
    -- linear term of every factor, even when some of those terms vanish.
    subst k
    let a : Poly →ₐ[ℝ] Polynomial ℝ := MvPolynomial.aeval ![C d.1 * X, C d.2 * X]
    have line (v : Vec) : a (form v) = C (dir v d) * X + C v.2.2 := by
      simp only [a, form, dir, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Polynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, add_mul, mul_assoc]
    have deg (v : Vec) : (a (form v)).natDegree ≤ 1 := by
      rw [line]
      exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
        (by simp)
    refine ⟨(lcoeff ℝ 7).comp a.toLinearMap, ?_⟩
    intro S hs
    change (a (piece u S)).coeff 7 = _
    rw [piece, map_prod]
    have h := coeff_prod_of_natDegree_le S (fun l => a (form (u l))) 1
      (fun l _ => deg (u l))
    rw [hs, mul_one] at h
    rw [h]
    refine prod_congr rfl fun l _ => ?_
    rw [line]
    simp
  · -- For k nonzero, scale evaluation at d/k once for each of the seven factors.
    let a : Poly →ₐ[ℝ] ℝ := MvPolynomial.aeval ![d.1 / k, d.2 / k]
    have line (v : Vec) : k * a (form v) = dir v d + v.2.2 * k := by
      simp only [a, form, dir, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self_apply]
      field_simp
    refine ⟨k ^ 7 • a.toLinearMap, ?_⟩
    intro S hs
    change k ^ 7 * a (piece u S) = _
    rw [piece, map_prod]
    simp_rw [← line]
    rw [prod_mul_distrib, prod_const, hs]

lemma pencil_weights {X : Tr} {u : Labels}
    (give : ∀ L : Poly →ₗ[ℝ] ℝ, ∃ W : Pt → ℝ,
      ∀ S : Fam, S.card = 7 → (∑ p ∈ X, W p * sample u S p) = L (piece u S)) (d : Pt) (k : ℝ) :
    ∃ W, Represents X u W (fun S => ∀ l ∈ S, dir (u l) d + (u l).2.2 * k ≠ 0) := by
  obtain ⟨L, hL⟩ := constant_functional u d k
  obtain ⟨W, hW⟩ := give L
  refine ⟨W, fun S hs _ => ?_⟩
  rw [hW S hs, hL S hs, prod_ne_zero_iff]

-- Once a line through z has been selected, the other factors are
-- nonzero there exactly when this line is the only hit.
private lemma deriv_unique {X : Tr} {u : Labels} (ok : Correct X u)
    {z : Pt} (hz : z ∈ X) {S : Fam} (lines : ∀ t ∈ S, Line X t) (l : Tr) :
    sample u (S.erase l) z ≠ 0 ↔ ∀ t ∈ S, z ∈ t → t = l := by
  unfold sample
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h t ht hzt
    by_contra hne
    exact h t (mem_erase.mpr ⟨hne, ht⟩) ((ev_iff ok (lines t ht) hz).mpr hzt)
  · intro h t ht hzero
    obtain ⟨hne, htS⟩ := mem_erase.mp ht
    exact hne (h t htS ((ev_iff ok (lines t htS) hz).mp hzero))

lemma double_weights {X : Tr} {u : Labels} (ok : Correct X u)
    (give : ∀ L : Poly →ₗ[ℝ] ℝ, ∃ W : Pt → ℝ,
      ∀ S : Fam, S.card = 7 → (∑ p ∈ X, W p * sample u S p) = L (piece u S)) (b : Tr) (hb : Line X b) (z : Pt) (hz : z ∈ b)
    (d : Pt) (along : ∀ l, Line X l → z ∈ l → (dir (u l) d = 0 ↔ l = b)) :
    ∃ (W : Pt → ℝ) (Q : Fam → Prop), Represents X u W Q ∧
      ∀ S : Fam, S.card = 7 → (∀ l ∈ S, Line X l) → z ∈ S.biUnion id →
        (Q S ↔ b ∉ S ∧ (S.filter fun t => z ∈ t).card = 1) := by
  -- Prescribe the two coordinate derivatives, then evaluate at z.
  let D : Derivation ℝ Poly Poly := MvPolynomial.mkDerivation ℝ
    (![MvPolynomial.C d.1, MvPolynomial.C d.2] : Fin 2 → Poly)
  let E : Poly →ₐ[ℝ] ℝ := MvPolynomial.aeval ![z.1, z.2]
  let L : Poly →ₗ[ℝ] ℝ := E.toLinearMap.comp D.toLinearMap
  have eval_form (v : Vec) : E (form v) = ev v z := by
    simp [E, form, ev]
  have diff_form (v : Vec) : E (D (form v)) = dir v d := by
    simp [D, E, form, dir]
  have eval_piece (A : Fam) : E (piece u A) = sample u A z := by
    unfold piece sample
    rw [map_prod]
    exact prod_congr rfl fun t _ => eval_form (u t)
  obtain ⟨W, hW⟩ := give L
  refine ⟨W, fun S => L (piece u S) ≠ 0, ?_, ?_⟩
  · intro S hcard _
    rw [hW S hcard]
  intro S _ lines hit
  obtain ⟨l, hl, hzl⟩ := mem_biUnion.mp hit
  have hzX := sub_line hb hz
  have zero := (ev_iff ok (lines l hl) hzX).mpr hzl
  -- The derivative falling on the remaining product is multiplied by zero.
  have factor : piece u S = form (u l) * piece u (S.erase l) :=
    (mul_prod_erase S (fun t => form (u t)) hl).symm
  have rule : L (piece u S) = sample u (S.erase l) z * dir (u l) d := by
    change E (D (piece u S)) = _
    rw [factor, D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      eval_form, zero, zero_mul, zero_add, diff_form, eval_piece]
  change L (piece u S) ≠ 0 ↔ _
  rw [rule, mul_ne_zero_iff, deriv_unique ok hzX lines, card_eq_one_iff_existsUnique]
  have hdir := along l (lines l hl) hzl
  have hlhit : l ∈ S.filter (fun t => z ∈ t) := mem_filter.mpr ⟨hl, hzl⟩
  constructor
  · rintro ⟨unique, hne⟩
    refine ⟨fun hbs => hne (hdir.mpr (unique b hbs hz).symm), l, hlhit, ?_⟩
    intro t ht
    exact unique t (mem_filter.mp ht).1 (mem_filter.mp ht).2
  · rintro ⟨hbs, unique⟩
    refine ⟨fun t ht hzt => unique.unique (mem_filter.mpr ⟨ht, hzt⟩) hlhit, ?_⟩
    intro hzero
    exact hbs ((hdir.mp hzero) ▸ hl)

-- Parallel normals and a common zero force containment of zero sets.
private lemma geometry_transfer {v w : Vec} {z p : Pt} (hv : Valid v)
    (hdet : v.1 * w.2.1 - w.1 * v.2.1 = 0)
    (hz : ev v z = 0) (hz' : ev w z = 0) (hp : ev v p = 0) :
    ev w p = 0 := by
  unfold ev at hz hz' hp ⊢
  rcases hv with h | h
  · apply mul_left_cancel₀ h
    rw [mul_zero]
    linear_combination w.1 * hp - w.1 * hz + v.1 * hz' + (p.2 - z.2) * hdet
  · apply mul_left_cancel₀ h
    rw [mul_zero]
    linear_combination w.2.1 * hp - w.2.1 * hz + v.2.1 * hz' - (p.1 - z.1) * hdet

private lemma geometry_det {X r s : Tr} {u : Labels} (ok : Correct X u)
    (hr : Line X r) (hs : Line X s) (hne : r ≠ s) {z : Pt} (hz : z ∈ r) (hz' : z ∈ s) :
    (u r).1 * (u s).2.1 - (u s).1 * (u r).2.1 ≠ 0 := by
  intro hdet
  have hx := sub_line hr hz
  have h₁ := (ev_iff ok hr hx).mpr hz
  have h₂ := (ev_iff ok hs hx).mpr hz'
  have rev : (u s).1 * (u r).2.1 - (u r).1 * (u s).2.1 = 0 :=
    sub_eq_zero.mpr (sub_eq_zero.mp hdet).symm
  apply hne
  apply Finset.ext
  intro p
  constructor
  · intro hp
    have h := sub_line hr hp
    exact (ev_iff ok hs h).mp (geometry_transfer (ok r hr).1 hdet h₁ h₂
      ((ev_iff ok hr h).mpr hp))
  · intro hp
    have h := sub_line hs hp
    exact (ev_iff ok hr h).mp (geometry_transfer (ok s hs).1 rev h₂ h₁
      ((ev_iff ok hs h).mpr hp))

-- Elimination works also at homogeneous scale zero.
private lemma geometry_hom {X r s : Tr} {u : Labels} (ok : Correct X u)
    (hr : Line X r) (hs : Line X s) (hne : r ≠ s) {p : Pt} (hp : p ∈ r) (hp' : p ∈ s)
    (d : Pt) (k : ℝ) (hd : dir (u r) d + (u r).2.2 * k = 0)
    (hd' : dir (u s) d + (u s).2.2 * k = 0) :
    d.1 = k*p.1 ∧ d.2 = k*p.2 := by
  have hdet := geometry_det ok hr hs hne hp hp'
  have hx := sub_line hr hp
  have h₁ := (ev_iff ok hr hx).mpr hp
  have h₂ := (ev_iff ok hs hx).mpr hp'
  unfold dir at hd hd'
  unfold ev at h₁ h₂
  constructor
  · apply mul_left_cancel₀ hdet
    linear_combination (u s).2.1 * hd - (u s).2.1 * k * h₁ -
      (u r).2.1 * hd' + (u r).2.1 * k * h₂
  · apply mul_left_cancel₀ hdet
    linear_combination (u r).1 * hd' - (u r).1 * k * h₂ -
      (u s).1 * hd + (u s).1 * k * h₁

lemma incidence_tools {X : Tr} {u : Labels} (ok : Correct X u) :
    AtMost X ∧
    (∀ b, Line X b → ∀ z ∈ b, ∃ d, ∀ l, Line X l → z ∈ l → (dir (u l) d = 0 ↔ l = b)) ∧
    (∀ d : Pt, ∀ k : ℝ, (d.1 ≠ 0 ∨ d.2 ≠ 0 ∨ k ≠ 0) →
      ∀ r s, Line X r → Line X s → r ≠ s →
      dir (u r) d + (u r).2.2 * k = 0 → dir (u s) d + (u s).2.2 * k = 0 →
      ∀ p ∈ r, p ∈ s → d.1 = k*p.1 ∧ d.2 = k*p.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r s hr hs hne p hp hp' q hq hq'
    have hx := sub_line hr hp
    have h := geometry_hom ok hr hs hne hq hq' p 1
      (by simpa only [dir,ev,mul_one] using (ev_iff ok hr hx).mpr hp)
      (by simpa only [dir,ev,mul_one] using (ev_iff ok hs hx).mpr hp')
    exact Prod.ext (h.1.trans (one_mul _)) (h.2.trans (one_mul _))
  · intro b hb z hz
    refine ⟨((u b).2.1, -(u b).1), ?_⟩
    intro l hl hzl
    constructor
    · intro h
      by_contra hne
      apply geometry_det ok hl hb hne hzl hz
      simp only [dir] at h
      linear_combination h
    · rintro rfl
      simp only [dir]
      ring
  · intro d k _ r s hr hs hne hd hd' p hp hp'
    exact geometry_hom ok hr hs hne hp hp' d k hd hd'

lemma regular_cells {X : Tr} {u : Labels} {D E : Fam} (A : Board X u D E)
    (uniq : AtMost X) {G : Tr} {R : Fam} {b : Tr} (hr : R ⊆ D) (hb : b ∈ E)
    (hn : R.Nonempty) (sub : G ⊆ base D E) (hc : G.card + R.card = 25)
    (pd : ∀ p ∈ G, Plain D p) (pe : ∀ p ∈ G, Plain E p)
    (avoid : ∀ r ∈ R, ∀ p ∈ G, p ∈ r → p ∉ b) :
    Regular D E G R b := by
  let C := (D ×ˢ E) \ (R ×ˢ ({b} : Fam))
  have count : C.card = G.card := by
    have incl : R ×ˢ ({b} : Fam) ⊆ D ×ˢ E := by
      intro z hz
      obtain ⟨hzr, hzb⟩ := mem_product.mp hz
      refine mem_product.mpr ⟨hr hzr, ?_⟩
      rw [mem_singleton.mp hzb]
      exact hb
    have total := card_sdiff_add_card_eq_card incl
    change C.card + (R ×ˢ ({b} : Fam)).card = (D ×ˢ E).card at total
    rw [card_product, card_singleton, Nat.mul_one, card_product, A.rows, A.cols] at total
    omega
  -- Select one allowed cell through each point.
  have pick (p : Pt) (hp : p ∈ G) :
      ∃ z : Tr × Tr, z ∈ C ∧ p ∈ z.1 ∧ p ∈ z.2 := by
    obtain ⟨hd, he⟩ := mem_inter.mp (sub hp)
    obtain ⟨r, hrd, hpr⟩ := mem_biUnion.mp hd
    obtain ⟨s, hse, hps⟩ := mem_biUnion.mp he
    refine ⟨(r,s), mem_sdiff.mpr ⟨mem_product.mpr ⟨hrd, hse⟩, ?_⟩, hpr, hps⟩
    intro h
    obtain ⟨hrr, hsb⟩ := mem_product.mp h
    have eq : s = b := mem_singleton.mp hsb
    exact avoid r hrr p hp hpr (eq ▸ (show p ∈ s from hps))
  let f : Pt → Tr × Tr := fun p => if hp : p ∈ G then (pick p hp).choose else (∅,∅)
  have hf (p : Pt) (hp : p ∈ G) : f p ∈ C ∧ p ∈ (f p).1 ∧ p ∈ (f p).2 := by
    unfold f
    rw [dif_pos hp]
    exact (pick p hp).choose_spec
  -- Distinct row and column lines have at most one common point.
  have inj : Set.InjOn f (↑G : Set Pt) := by
    intro p hp q hq eq
    obtain ⟨hcell, hp₁, hp₂⟩ := hf p hp
    obtain ⟨_, hq₁, hq₂⟩ := hf q hq
    rw [← eq] at hq₁ hq₂
    obtain ⟨hd, he⟩ := mem_product.mp (mem_sdiff.mp hcell).1
    have ne : (f p).1 ≠ (f p).2 := by
      intro e
      exact Finset.disjoint_left.mp A.disj hd (e.symm ▸ he)
    exact uniq _ _ (A.dl _ hd) (A.el _ he) ne p hp₁ hp₂ q hq₁ hq₂
  have onto : G.image f = C := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
      exact (hf p hp).1
    · rw [card_image_of_injOn inj, count]
  refine ⟨hr, hb, hn, sub, pd, pe, ?_⟩
  intro r hrd s hse
  constructor
  · rintro ⟨p, hp, hpr, hps⟩
    by_cases hrr : r ∈ R
    · exact Or.inr (fun e => avoid r hrr p hp hpr (e ▸ hps))
    · exact Or.inl hrr
  · intro good
    have mem : (r,s) ∈ C := by
      refine mem_sdiff.mpr ⟨mem_product.mpr ⟨hrd, hse⟩, ?_⟩
      intro h
      obtain ⟨hrr, hsb⟩ := mem_product.mp h
      exact good.elim (fun h => h hrr) (fun h => h (mem_singleton.mp hsb))
    rw [← onto] at mem
    obtain ⟨p, hp, eq⟩ := mem_image.mp mem
    have both := (hf p hp).2
    rw [eq] at both
    exact ⟨p, hp, both⟩

private lemma support_sample_zero {X : Tr} {u : Labels} (ok : Correct X u)
    {S : Fam} (lines : ∀ l ∈ S, Line X l) {x : Pt} (hx : x ∈ X)
    (hit : x ∈ S.biUnion id) : sample u S x = 0 := by
  obtain ⟨l, hl, h⟩ := mem_biUnion.mp hit
  unfold sample
  apply Finset.prod_eq_zero hl
  exact (ev_iff ok (lines l hl) hx).mpr h

lemma restrict_weights {X : Tr} {u : Labels} {D E : Fam} (A : Board X u D E)
    (cover : ∀ x ∈ X, ∃ S, Cover X x S)
    {Q : Fam → Prop} {W : Pt → ℝ} (rep : Represents X u W Q)
    (zero : ∀ S : Fam, S.card = 7 → (∀ l ∈ S, Line X l) → D ⊆ S ∨ E ⊆ S → ¬ Q S) :
    (∀ x ∈ X, ∀ S, Cover X x S → (W x ≠ 0 ↔ Q S)) ∧
    (∀ G ⊆ base D E, ∀ S : Fam, S.card = 7 → (∀ l ∈ S, Line X l) →
      base D E \ G ⊆ S.biUnion id → (weighted G W u S ≠ 0 ↔ Q S)) := by
  have single : ∀ x ∈ X, ∀ S, Cover X x S → (W x ≠ 0 ↔ Q S) := by
    intro x hx S c
    have hn : sample u S x ≠ 0 := by
      unfold sample
      apply Finset.prod_ne_zero_iff.mpr
      intro l hl he
      have hit : x ∈ S.biUnion id :=
        mem_biUnion.mpr ⟨l, hl, (ev_iff A.ok (c.2.1 l hl) hx).mp he⟩
      rw [c.2.2] at hit
      exact (notMem_erase x X) hit
    have eq : (∑ p ∈ X, W p * sample u S p) = W x * sample u S x := by
      apply Finset.sum_eq_single x
      · intro y hy hne
        have hit : y ∈ S.biUnion id := by
          rw [c.2.2]
          exact mem_erase.mpr ⟨hne, hy⟩
        rw [support_sample_zero A.ok c.2.1 hy hit, mul_zero]
      · intro h
        exact (h hx).elim
    rw [← rep S c.1 c.2.1, eq]
    exact ⟨fun h => mul_ne_zero h hn, fun h hw => h (by rw [hw, zero_mul])⟩
  have vanish (x : Pt) (hx : x ∈ X) (hbase : x ∉ base D E) : W x = 0 := by
    obtain ⟨S, c⟩ := cover x hx
    by_contra h
    refine zero S c.1 c.2.1 ?_ ((single x hx S c).mp h)
    by_cases hd : x ∈ D.biUnion id
    · have he : x ∉ E.biUnion id := fun h => hbase (mem_inter.mpr ⟨hd, h⟩)
      exact Or.inr (A.outE x (mem_sdiff.mpr ⟨hx, he⟩) S c)
    · exact Or.inl (A.outD x (mem_sdiff.mpr ⟨hx, hd⟩) S c)
  refine ⟨single, ?_⟩
  intro G hg S hs lines rest
  have eq : weighted G W u S = ∑ p ∈ X, W p * sample u S p := by
    unfold weighted
    apply Finset.sum_subset (hg.trans (base_sub A))
    intro x hx hng
    by_cases hb : x ∈ base D E
    · have hit := rest (mem_sdiff.mpr ⟨hb, hng⟩)
      rw [support_sample_zero A.ok lines hx hit, mul_zero]
    · rw [vanish x hx hb, zero_mul]
  rw [eq]
  exact rep S hs lines

lemma prop_unique {X : Tr} {u : Labels} {D E : Fam} (A : Board X u D E)
    (uniq : AtMost X) {r s : Tr} (hr : r ∈ D) (hs : s ∈ E)
    {x y : Pt} (hxr : x ∈ r) (hxs : x ∈ s) (hyr : y ∈ r) (hys : y ∈ s) :
    x = y := by
  have hrs : r ≠ s := by
    intro he
    subst s
    exact disjoint_left.mp A.disj hr hs
  exact uniq r s (A.dl r hr) (A.el s hs) hrs x hxr hxs y hyr hys

lemma prop_term {G : Tr} {W : Pt → ℝ} {u : Labels} {S : Fam}
    (hne : weighted G W u S ≠ 0) : ∃ p ∈ G, W p * sample u S p ≠ 0 := by
  by_contra! h
  exact hne (sum_eq_zero h)

lemma prop_avoids {X : Tr} {u : Labels} {W : Pt → ℝ} {S : Fam} {p : Pt}
    (ok : Correct X u) (hp : p ∈ X) (hn : W p * sample u S p ≠ 0) :
    ∀ l ∈ S, Line X l → p ∉ l := by
  intro l hl hline hpl
  apply hn
  unfold sample
  rw [prod_eq_zero hl ((ev_iff ok hline hp).mpr hpl), mul_zero]

lemma propagate {X : Tr} {u : Labels} {D E : Fam} (A : Board X u D E)
    (uniq : AtMost X) {G : Tr} {R : Fam} {b : Tr} (reg : Regular D E G R b)
    (W : Pt → ℝ) (a : Tr) (ha : a ∈ R)
    (left : ∀ r ∈ D, r ∉ R → weighted G W u (leftTest D E a r b) ≠ 0)
    (right : ∀ r ∈ D, ∀ s ∈ E, s ≠ b →
      (weighted G W u (rightTest D E r b s) ≠ 0 ↔ r ∈ R)) :
    ∀ x ∈ G, W x ≠ 0 := by
  have row_ok : ∀ p ∈ G, p ∈ b → ∀ d ∈ D, p ∈ d → d ∉ R := by
    intro p hp hpb d hd hpd
    exact Or.resolve_right ((reg.cell d hd b reg.column).mp ⟨p, hp, hpd, hpb⟩)
      (fun hn => hn rfl)
  have column : ∀ x ∈ G, x ∈ b → W x ≠ 0 := by
    intro x hx hxb
    obtain ⟨r, hr, hxr⟩ := mem_biUnion.mp (mem_inter.mp (reg.sub hx)).1
    obtain ⟨y, hy, hn⟩ := prop_term (left r hr (row_ok x hx hxb r hr hxr))
    have avoid := prop_avoids A.ok (base_sub A (reg.sub hy)) hn
    have hyb : y ∈ b := by
      obtain ⟨t, ht, hyt⟩ := mem_biUnion.mp (mem_inter.mp (reg.sub hy)).2
      by_cases he : t = b
      · subst t
        exact hyt
      exact (avoid t (mem_union.mpr (.inr (mem_erase.mpr ⟨he, ht⟩))) (A.el t ht) hyt).elim
    have hyr : y ∈ r := by
      obtain ⟨d, hd, hyd⟩ := mem_biUnion.mp (mem_inter.mp (reg.sub hy)).1
      by_cases he : d = r
      · subst d
        exact hyd
      have hda : d ≠ a := fun e => row_ok y hy hyb d hd hyd (e.symm ▸ ha)
      exact (avoid d (mem_union.mpr (.inl (mem_erase.mpr ⟨hda, mem_erase.mpr ⟨he, hd⟩⟩)))
        (A.dl d hd) hyd).elim
    rw [prop_unique A uniq hr reg.column hxr hxb hyr hyb]
    exact left_ne_zero_of_mul hn
  intro x hx
  obtain ⟨r, hr, hxr⟩ := mem_biUnion.mp (mem_inter.mp (reg.sub hx)).1
  obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp (mem_inter.mp (reg.sub hx)).2
  by_cases hsb : s = b
  · subst s
    exact column x hx hxs
  intro hw
  have only : ∀ p ∈ G, W p * sample u (rightTest D E r b s) p ≠ 0 → p ∈ r ∧ p ∈ b := by
    intro p hp hn
    have avoid := prop_avoids A.ok (base_sub A (reg.sub hp)) hn
    have hpr : p ∈ r := by
      obtain ⟨d, hd, hpd⟩ := mem_biUnion.mp (mem_inter.mp (reg.sub hp)).1
      by_cases he : d = r
      · subst d
        exact hpd
      exact (avoid d (mem_union.mpr (.inl (mem_erase.mpr ⟨he, hd⟩))) (A.dl d hd) hpd).elim
    refine ⟨hpr, ?_⟩
    obtain ⟨t, ht, hpt⟩ := mem_biUnion.mp (mem_inter.mp (reg.sub hp)).2
    by_cases he : t = b
    · subst t
      exact hpt
    have hts : t ≠ s := by
      intro e
      subst t
      exact left_ne_zero_of_mul hn ((prop_unique A uniq hr hs hxr hxs hpr hpt) ▸ hw)
    exact (avoid t (mem_union.mpr (.inr (mem_erase.mpr ⟨hts, mem_erase.mpr ⟨he, ht⟩⟩)))
      (A.el t ht) hpt).elim
  by_cases hrR : r ∈ R
  · obtain ⟨p, hp, hn⟩ := prop_term ((right r hr s hs hsb).mpr hrR)
    obtain ⟨hpr, hpb⟩ := only p hp hn
    exact row_ok p hp hpb r hr hpr hrR
  obtain ⟨y, hy, hyr, hyb⟩ := (reg.cell r hr b reg.column).mpr (Or.inl hrR)
  apply hrR
  apply (right r hr s hs hsb).mp
  unfold weighted
  rw [sum_eq_single_of_mem y hy]
  · apply mul_ne_zero (column y hy hyb)
    unfold sample
    refine prod_ne_zero_iff.mpr ?_
    intro l hl
    rcases mem_union.mp hl with hd | he
    · obtain ⟨hlr, hld⟩ := mem_erase.mp hd
      exact (ev_iff A.ok (A.dl l hld) (base_sub A (reg.sub hy))).not.mpr
        (fun hyl => hlr (reg.simpleD y hy r hr hyr l hld hyl))
    · obtain ⟨hlb, hle⟩ := mem_erase.mp (mem_erase.mp he).2
      exact (ev_iff A.ok (A.el l hle) (base_sub A (reg.sub hy))).not.mpr
        (fun hyl => hlb (reg.simpleE y hy b reg.column hyb l hle hyl))
  · intro p hp hpy
    by_contra hn
    obtain ⟨hpr, hpb⟩ := only p hp hn
    exact hpy (prop_unique A uniq hr reg.column hpr hpb hyr hyb)

-- No extra row or column can satisfy the same incidence condition, since
-- every cell outside the defect set contains a regular point.
lemma identify {D E : Fam} {G : Tr} {R : Fam} {b : Tr}
    (reg : Regular D E G R b) (F : Tr → Prop) (rows : ∀ r ∈ R, F r) (col : F b)
    (avoid : ∀ r ∈ D, ∀ s ∈ E, F r → F s → ∀ p ∈ G, p ∈ r → p ∉ s) :
    ∀ l ∈ D ∪ E, F l ↔ l ∈ R ∨ l = b := by
  intro l hl
  constructor
  · intro fl
    rcases mem_union.mp hl with h | h
    · left
      by_contra no
      obtain ⟨p, hp, hr, hs⟩ := (reg.cell l h b reg.column).mpr (Or.inl no)
      exact avoid l h b reg.column fl col p hp hr hs
    · right
      by_contra no
      obtain ⟨r, hr⟩ := reg.nonempty
      obtain ⟨p, hp, hpr, hps⟩ := (reg.cell r (reg.rows hr) l h).mpr (Or.inr no)
      exact avoid r (reg.rows hr) l h (rows r hr) fl p hp hpr hps
  · rintro (h | rfl)
    · exact rows l h
    · exact col

/-- Use the same two shapes of test product in the ordinary and doubled cases.
All test products omit the distinguished column and contain all but at most
one exceptional row. -/
lemma all_cells {X : Tr} {u : Labels} {D E : Fam} (A : Board X u D E) (uniq : AtMost X)
    {G : Tr} {R : Fam} {b : Tr} (reg : Regular D E G R b)
    {Q : Fam → Prop} {W : Pt → ℝ} (rep : Represents X u W Q)
    (zero : ∀ S : Fam, S.card = 7 → (∀ l ∈ S, Line X l) → D ⊆ S ∨ E ⊆ S → ¬ Q S)
    (test : ∀ (S : Fam) (t : Tr), S.card = 7 → S ⊆ D ∪ E → b ∉ S → R.erase t ⊆ S →
      base D E \ G ⊆ S.biUnion id ∧ (Q S ↔ ¬ R ⊆ S)) :
    ∀ x ∈ G, ∀ S, Cover X x S → Q S := by
  obtain ⟨single, restrict⟩ := restrict_weights A (has_cover A.gc) rep zero
  obtain ⟨a, ha⟩ := reg.nonempty
  have doTest (P T : Fam) (t : Tr) (hd : P ⊆ D) (he : T ⊆ E) (size : P.card + T.card = 7)
      (nb : b ∉ T) (enough : R.erase t ⊆ P) :
      weighted G W u (P ∪ T) ≠ 0 ↔ ¬ R ⊆ P := by
    have cnt : (P ∪ T).card = 7 := (card_union_of_disjoint (A.disj.mono hd he)).trans size
    have sub : P ∪ T ⊆ D ∪ E := union_subset_union hd he
    have bb : b ∉ P ∪ T := by
      intro h
      rcases mem_union.mp h with h | h
      · exact disjoint_left.mp A.disj (hd h) reg.column
      · exact nb h
    have lns (l) (hl : l ∈ P ∪ T) : Line X l :=
      (mem_union.mp (sub hl)).elim (A.dl l) (A.el l)
    obtain ⟨rest, h⟩ := test _ t cnt sub bb (enough.trans subset_union_left)
    rw [restrict G reg.sub _ cnt lns rest, h]
    apply not_congr
    constructor
    · intro hs l hl
      rcases mem_union.mp (hs hl) with hp | ht
      · exact hp
      · exact (disjoint_left.mp A.disj (reg.rows hl) (he ht)).elim
    · exact fun hs => hs.trans subset_union_left
  have left (r) (hr : r ∈ D) (nr : r ∉ R) :
      weighted G W u (leftTest D E a r b) ≠ 0 := by
    have har : a ∈ D.erase r := mem_erase.mpr ⟨fun e => nr (e ▸ ha), reg.rows ha⟩
    have sz : ((D.erase r).erase a).card + (E.erase b).card = 7 := by
      rw [card_erase_of_mem har, card_erase_of_mem hr, card_erase_of_mem reg.column, A.rows, A.cols]
    have en : R.erase a ⊆ (D.erase r).erase a := by
      intro l hl
      obtain ⟨la, lr⟩ := mem_erase.mp hl
      exact mem_erase.mpr ⟨la, mem_erase.mpr ⟨fun e => nr (e ▸ lr), reg.rows lr⟩⟩
    exact (doTest _ _ a ((erase_subset _ _).trans (erase_subset _ _)) (erase_subset _ _)
      sz (notMem_erase _ _) en).mpr (fun h => notMem_erase _ _ (h ha))
  have right (r) (hr : r ∈ D) (s) (hs : s ∈ E) (sb : s ≠ b) :
      weighted G W u (rightTest D E r b s) ≠ 0 ↔ r ∈ R := by
    have hsb : s ∈ E.erase b := mem_erase.mpr ⟨sb, hs⟩
    have sz : (D.erase r).card + ((E.erase b).erase s).card = 7 := by
      rw [card_erase_of_mem hr, card_erase_of_mem hsb, card_erase_of_mem reg.column, A.rows, A.cols]
    have en : R.erase r ⊆ D.erase r := by
      intro l hl
      obtain ⟨lr, lR⟩ := mem_erase.mp hl
      exact mem_erase.mpr ⟨lr, reg.rows lR⟩
    refine (doTest _ _ r (erase_subset _ _) ((erase_subset _ _).trans (erase_subset _ _))
      sz (fun h => notMem_erase _ _ (mem_erase.mp h).2) en).trans ?_
    constructor
    · intro h
      by_contra nr
      exact h (fun l hl => mem_erase.mpr ⟨fun e => nr (e ▸ hl), reg.rows hl⟩)
    · exact fun h h' => notMem_erase _ _ (h' h)
  intro x hx S cov
  exact (single x (base_sub A (reg.sub hx)) S cov).mp
    (propagate A uniq reg W a ha left right x hx)

/-- A single projective calculation treats both an ordinary missing point
and a missing intersection at infinity. -/
lemma missing {X : Tr} {u : Labels} {D E : Fam} (A : Board X u D E) (a b : Tr) (ha : a ∈ D) (hb : b ∈ E)
    (ab : Disjoint a b) (pd : ∀ p ∈ base D E, Plain D p)
    (pe : ∀ p ∈ base D E, Plain E p) (d : Pt) (k : ℝ)
    (nz : d.1 ≠ 0 ∨ d.2 ≠ 0 ∨ k ≠ 0)
    (fa : dir (u a) d + (u a).2.2 * k = 0)
    (fb : dir (u b) d + (u b).2.2 * k = 0) :
    ∀ x ∈ base D E, ∀ S, Cover X x S → ∀ t ∈ S, dir (u t) d + (u t).2.2 * k ≠ 0 := by
  obtain ⟨uniq, _, meet⟩ := incidence_tools A.ok
  have reg : Regular D E (base D E) {a} b := by
    apply regular_cells A uniq (singleton_subset_iff.mpr ha) hb (singleton_nonempty a)
      (Subset.refl _) (by rw [A.count, card_singleton]) pd pe
    intro r hr p _ h
    rw [mem_singleton.mp hr] at h
    exact disjoint_left.mp ab h
  let F := fun l => dir (u l) d + (u l).2.2 * k = 0
  have marks : ∀ l ∈ D ∪ E, F l ↔ l ∈ ({a} : Fam) ∨ l = b := by
    apply identify reg F (fun r h => (mem_singleton.mp h).symm ▸ fa) fb
    intro r hr s hs fr fs p _ pr ps
    have ne : r ≠ s := fun e => disjoint_left.mp A.disj (e ▸ hr) hs
    obtain ⟨dx, dy⟩ := meet d k nz r s (A.dl r hr) (A.el s hs) ne fr fs p pr ps
    have kn : k ≠ 0 := by
      intro hk
      rw [hk, zero_mul] at dx dy
      exact nz.elim (fun h => h dx) (fun h => h.elim (fun h' => h' dy) (fun h' => h' hk))
    have incidence (l) (hl : Line X l) (h : F l) : p ∈ l := by
      apply (ev_iff A.ok hl (sub_line (A.dl r hr) pr)).mp
      apply (mul_eq_zero.mp (show k * ev (u l) p = 0 from ?_)).resolve_left kn
      unfold F dir at h
      rw [dx, dy] at h
      unfold ev
      linear_combination h
    exact disjoint_left.mp ab (incidence a (A.dl a ha) fa) (incidence b (A.el b hb) fb)
  obtain ⟨W, rep⟩ := pencil_weights (interpolate A.gc u) d k
  refine all_cells A uniq reg rep ?_ ?_
  · intro S _ _ hh good
    rcases hh with h | h
    · exact good a (h ha) fa
    · exact good b (h hb) fb
  · intro S _ _ sub nb _
    refine ⟨by simp, ?_⟩
    constructor
    · exact fun good h => good a (h (mem_singleton_self _)) fa
    · intro no l hl hit
      rcases (marks l (sub hl)).mp hit with h | h
      · exact no (singleton_subset_iff.mpr ((mem_singleton.mp h) ▸ hl))
      · exact nb (h ▸ hl)

/-- At the doubled node z, the two exceptional rows account for the two
missing regular cells. Differentiate along b. We use the derivative criterion
only on products that vanish at z. -/
lemma doubled {X : Tr} {u : Labels} {D E : Fam} (A : Board X u D E) (a b c : Tr) (ha : a ∈ D) (hb : b ∈ E) (hc : c ∈ D)
    (ca : c ≠ a) (z : Pt) (za : z ∈ a) (zc : z ∈ c) (zb : z ∈ b)
    (pd : ∀ p ∈ (base D E).erase z, Plain D p) (pe : ∀ p ∈ (base D E).erase z, Plain E p) :
    ∀ x ∈ (base D E).erase z, ∀ S, Cover X x S →
      b ∉ S ∧ (S.filter fun t => z ∈ t).card = 1 := by
  let R : Fam := {a, c}
  let G := (base D E).erase z
  have zbase : z ∈ base D E := mem_inter.mpr
    ⟨mem_biUnion.mpr ⟨a, ha, za⟩, mem_biUnion.mpr ⟨b, hb, zb⟩⟩
  have zrow (r) (hr : r ∈ R) : z ∈ r := by
    simp only [R, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact za
    · exact zc
  have hR : R ⊆ D := insert_subset ha (singleton_subset_iff.mpr hc)
  have nR : R.card = 2 := card_pair ca.symm
  have ra : a ∈ R := mem_insert_self _ _
  have rc : c ∈ R := mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨uniq, along, _⟩ := incidence_tools A.ok
  have reg : Regular D E G R b := by
    refine regular_cells A uniq hR hb ⟨a, ra⟩ (erase_subset _ _) ?_ pd pe ?_
    · unfold G
      rw [card_erase_of_mem zbase, A.count, nR]
    · intro r hr p hp pr pb
      have ne : r ≠ b := fun e => disjoint_left.mp A.disj (e ▸ hR hr) hb
      exact (mem_erase.mp hp).1 (uniq r b (A.dl r (hR hr)) (A.el b hb) ne p pr pb z (zrow r hr) zb)
  have marks : ∀ l ∈ D ∪ E, z ∈ l ↔ l ∈ R ∨ l = b := by
    apply identify reg (fun l => z ∈ l) zrow zb
    intro r hr s hs zr zs p hp pr ps
    have ne : r ≠ s := fun e => disjoint_left.mp A.disj (e ▸ hr) hs
    exact (mem_erase.mp hp).1 (uniq r s (A.dl r hr) (A.el s hs) ne p pr ps z zr zs)
  obtain ⟨d, hd⟩ := along b (A.el b hb) z zb
  obtain ⟨W, Q, rep, criterion⟩ :=
    double_weights A.ok (interpolate A.gc u) b (A.el b hb) z zb d hd
  have many (S : Fam) (both : R ⊆ S) : 2 ≤ (S.filter fun t => z ∈ t).card := by
    rw [← nR]
    exact card_le_card (fun l hl => mem_filter.mpr ⟨both hl, zrow l hl⟩)
  have zero (S : Fam) (cnt : S.card = 7) (ln : ∀ l ∈ S, Line X l)
      (sub : D ⊆ S ∨ E ⊆ S) : ¬ Q S := by
    intro q
    rcases sub with h | h
    · have inZ : z ∈ S.biUnion id := mem_biUnion.mpr ⟨a, h ha, za⟩
      have eq := ((criterion S cnt ln inZ).mp q).2
      have bd := many S (hR.trans h)
      omega
    · have inZ : z ∈ S.biUnion id := mem_biUnion.mpr ⟨b, h hb, zb⟩
      exact ((criterion S cnt ln inZ).mp q).1 (h hb)
  have test (S : Fam) (t : Tr) (cnt : S.card = 7) (sub : S ⊆ D ∪ E) (nb : b ∉ S)
      (en : R.erase t ⊆ S) :
      base D E \ G ⊆ S.biUnion id ∧ (Q S ↔ ¬ R ⊆ S) := by
    have ex : ∃ l ∈ S, z ∈ l := by
      by_cases h : t = a
      · exact ⟨c, en (mem_erase.mpr ⟨h ▸ ca, rc⟩), zc⟩
      · exact ⟨a, en (mem_erase.mpr ⟨Ne.symm h, ra⟩), za⟩
    have inZ : z ∈ S.biUnion id := mem_biUnion.mpr ex
    have ln (l) (hl : l ∈ S) : Line X l := (mem_union.mp (sub hl)).elim (A.dl l) (A.el l)
    constructor
    · intro p hp
      obtain ⟨h, h'⟩ := mem_sdiff.mp hp
      have eq : p = z := by
        by_contra no
        exact h' (mem_erase.mpr ⟨no, h⟩)
      exact eq.symm ▸ inZ
    · rw [criterion S cnt ln inZ, and_iff_right nb]
      constructor
      · intro eq both
        have bd := many S both
        omega
      · intro no
        have lt : (S.filter fun l => z ∈ l).card < R.card := by
          apply card_lt_card
          constructor
          · intro l hl
            obtain ⟨hs, hz⟩ := mem_filter.mp hl
            exact ((marks l (sub hs)).mp hz).resolve_right (fun e => nb (e ▸ hs))
          · exact fun h => no (h.trans (filter_subset _ _))
        have pos : 0 < (S.filter fun l => z ∈ l).card := by
          obtain ⟨l, hl, hz⟩ := ex
          exact card_pos.mpr ⟨l, mem_filter.mpr ⟨hl, hz⟩⟩
        omega
  intro x hx S cov
  have inZ : z ∈ S.biUnion id := by
    rw [cov.2.2]
    exact mem_erase.mpr ⟨Ne.symm (mem_erase.mp hx).1, base_sub A zbase⟩
  exact (criterion S cov.1 cov.2.1 inZ).mp (all_cells A uniq reg rep zero test x hx S cov)

end GridSeven
end

open GridSeven Finset
open scoped Classical

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro X gc hit line cov u ok D E rows cols dl el disj outD outE Z plain count a ha b hb
  have A : Board X u D E := ⟨gc, ok, rows, cols, dl, el, disj, outD, outE, count⟩
  constructor
  · intro ab pd pe x hx S hs
    constructor
    · intro p pa pb t ht
      have h := missing A a b ha hb ab pd pe p 1 (Or.inr (Or.inr one_ne_zero))
        (by rw [mul_one]; exact pa)
        (by rw [mul_one]; exact pb) x hx S hs t ht
      rw [mul_one] at h
      exact h
    · intro v w vw av bv t ht
      have h := missing A a b ha hb ab pd pe (v,w) 0 (vw.imp_right Or.inl)
        (by simpa only [mul_zero, add_zero] using (show dir (u a) (v,w) = 0 from av))
        (by simpa only [mul_zero, add_zero] using (show dir (u b) (v,w) = 0 from bv)) x hx S hs t ht
      rw [mul_zero, add_zero] at h
      exact h
  · intro c hc ca z za zc zb pd pe
    exact doubled A a b c ha hb hc ca z za zc zb pd pe
