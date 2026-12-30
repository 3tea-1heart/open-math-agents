import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-!
# How many nodes can use a line in a GC₇ set?

Credit: @remuonageru
Source: https://aixiv.online/pdf/2611.01237, Lemma 2.5, for the use of evaluation relations.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H1.lean (via LTS Wiki).
The dimension, interpolation and line-degree arguments build on @drdedge's
work (Apache-2.0) and https://github.com/lefttosolve2/open-math-agents/pull/385577.

Remove a k-node line. The space of relations on degree-six evaluations has
dimension 8−k. Each user has coefficient zero in every relation. Restrict
to the support of the relations and write dᵢ for the increments of the
Hilbert function there. If the proposed bound fails then either d₆ = d₇
or d₅ = d₆ = d₇+1.

For a generic coordinate x we use these equalities to express multiplication
by y on a collection of weights using polynomial coefficients in x. A weighted
degree count gives a nonzero determinant of degree at most d₆ vanishing on
the support. A user's remaining six lines cover this support. Repeatedly
removing a line with more points than the current degree gives a cover by at
most d₆ lines. The union bounds now force the conclusion.
-/

noncomputable section
namespace UsesSeven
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

def form (v : Vec) : Poly :=
  MvPolynomial.C v.1 * MvPolynomial.X 0 + MvPolynomial.C v.2.1 * MvPolynomial.X 1 +
    MvPolynomial.C v.2.2

abbrev FunOn (B : Tr) := ↥B → ℝ
abbrev Space (n : ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) ℝ n
def tri (n : ℕ) := (n + 2) * (n + 1) / 2
def atPt (p : Pt) : Poly →ₐ[ℝ] ℝ := MvPolynomial.aeval ![p.1, p.2]
def vals (B : Tr) (n : ℕ) : Space n →ₗ[ℝ] FunOn B where
  toFun f p := atPt p.1 f.1
  map_add' f g := by
    ext p
    exact map_add (atPt p.1) f.1 g.1
  map_smul' a f := by
    ext p
    exact map_smul (atPt p.1) a f.1

def rel (B : Tr) (n : ℕ) : Submodule ℝ (FunOn B) where
  carrier := {w | ∀ F : Poly, F.totalDegree ≤ n → ∑ p : ↥B, w p * atPt p.1 F = 0}
  add_mem' := by
    intro a b ha hb F hF
    simp only [Pi.add_apply, add_mul, sum_add_distrib, ha F hF, hb F hF, add_zero]
  zero_mem' := by intro F _; simp
  smul_mem' := by
    intro a w h F hF
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, h F hF, mul_zero]

def rho (B : Tr) (n : ℕ) := Module.finrank ℝ (rel B n)
def H (B : Tr) (n : ℕ) := B.card - rho B n
def inc (B : Tr) (n : ℕ) := if n = 0 then H B 0 else H B n - H B (n-1)
def supported (B : Tr) := ∀ p : ↥B, ∃ w ∈ rel B 6, w p ≠ 0
def curve (B : Tr) (n : ℕ) : Prop :=
  ∃ f : Poly, f ≠ 0 ∧ f.totalDegree ≤ n ∧ ∀ p ∈ B, atPt p f = 0
def xp (t : ℝ) (p : Pt) : ℝ := p.1 - t * p.2
def tx (B : Tr) (t : ℝ) : Module.End ℝ (FunOn B) where
  toFun w p := xp t p.1 * w p
  map_add' a b := by ext; simp [mul_add]
  map_smul' a w := by ext; simp [mul_left_comm]
def ty (B : Tr) : Module.End ℝ (FunOn B) where
  toFun w p := p.1.2 * w p
  map_add' a b := by ext; simp [mul_add]
  map_smul' a w := by ext; simp [mul_left_comm]

def Good (B : Tr) (t : ℝ) (n : ℕ) : Prop :=
  ∀ w ∈ rel B n, tx B t w ∈ rel B n → w ∈ rel B (n+1)

def users (X : Tr) (S : Pt → Fam) (l : Tr) := X.filter fun p => l ∈ S p

def limit (R : Fam) (l : Tr) := if l.card = 7 then 11 else if l.card = 6 then 7
  else if l ∈ R then 6 else if l.card = 5 then 4 else if l.card = 4 then 3
  else if l.card = 3 then 3 else 1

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

-- Degree count and separating polynomials adapted from drdedge's interpolation proof.
open MvPolynomial in
lemma space_dim (d : ℕ) : Module.finrank ℝ (Space d) = tri d := by
  unfold tri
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
lemma eval_gc {X : Tr} (gc : IsGC 7 X) :
    Function.Bijective (vals X 7) ∧
    (∀ l, Line X l → Function.Injective (vals (X \ l) 6)) := by
  have form_eval (v : Vec) (p : Pt) : atPt p (form v) = ev v p := by
    simp [atPt, form, ev]
  have form_degree (v : Vec) : (form v).totalDegree ≤ 1 := by
    unfold form
    apply (totalDegree_add _ _).trans
    refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
    · exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)
    · simp
  have sep (x : ↥X) :
      ∃ q : Space 7, ∀ y : ↥X, vals X 7 q y = if y = x then 1 else 0 := by
    obtain ⟨L, _, cov⟩ := gc.2 x.val x.property
    let F := ∏ i : Fin 7, form (L i)
    have degree : F.totalDegree ≤ 7 := by
      refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
      simpa using (sum_le_sum (s := (univ : Finset (Fin 7)))
        (fun i _ => form_degree (L i)))
    have hx : atPt x.val F ≠ 0 := by
      unfold F
      rw [map_prod]
      apply prod_ne_zero_iff.mpr
      intro i _ e
      rw [form_eval] at e
      exact (cov x.val x.property).mp ⟨i, e⟩ rfl
    refine ⟨⟨(atPt x.val F)⁻¹ • F, (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans degree)⟩, ?_⟩
    intro y
    change atPt y.val ((atPt x.val F)⁻¹ • F) = _
    rw [map_smul, smul_eq_mul]
    split_ifs with e
    · subst y
      exact inv_mul_cancel₀ hx
    · obtain ⟨i, hi⟩ := (cov y.val y.property).mpr (fun he => e (Subtype.ext he))
      have z : atPt y.val F = 0 := by
        unfold F
        rw [map_prod]
        exact prod_eq_zero (mem_univ i) ((form_eval _ _).trans hi)
      rw [z, mul_zero]
  choose q hq using sep
  have onto : Function.Surjective (vals X 7) := by
    intro g
    refine ⟨∑ x : ↥X, g x • q x, ?_⟩
    rw [map_sum]
    ext y
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
    simp
  have inj : Function.Injective (vals X 7) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr onto
    rw [space_dim, tri, Module.finrank_pi, Fintype.card_coe, gc.1]
  refine ⟨⟨inj, onto⟩, ?_⟩
  intro l hl
  obtain ⟨v, hv, hl⟩ := hl
  have nonzero : form v ≠ 0 := by
    intro hz
    have van (p : Pt) : ev v p = 0 := by rw [← form_eval, hz, map_zero]
    have h0 : v.2.2 = 0 := by simpa [ev] using van (0, 0)
    rcases hv with h | h
    · exact h (by simpa [ev, h0] using van (1, 0))
    · exact h (by simpa [ev, h0] using van (0, 1))
  -- Multiplying by the line equation extends vanishing to all of X.
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have deg : (form v * f.val).totalDegree ≤ 7 :=
    (totalDegree_mul _ _).trans
      (Nat.add_le_add (form_degree v) ((mem_restrictTotalDegree _ _ _).mp f.property))
  let g : Space 7 := ⟨form v * f.val, (mem_restrictTotalDegree _ _ _).mpr deg⟩
  have hg : g = 0 := by
    apply inj
    rw [map_zero]
    ext x
    change atPt x.val (form v * f.val) = 0
    rw [map_mul, form_eval]
    by_cases hx : x.val ∈ l
    · rw [hl] at hx
      exact mul_eq_zero_of_left (mem_filter.mp hx).2 _
    · exact mul_eq_zero_of_right _ (congrFun hf ⟨x.val, mem_sdiff.mpr ⟨x.property, hx⟩⟩)
  have hz : form v * f.val = 0 := congrArg Subtype.val hg
  exact Subtype.ext ((mul_eq_zero.mp hz).resolve_left nonzero)

-- Remove the used trace. The six remaining factors separate x on X minus l.
-- The affine degree bound follows the interpolation argument of drdedge.
open MvPolynomial in
lemma no_user {X l : Tr} (hl : Line X l) (S : Pt → Fam)
    (cov : ∀ x ∈ X, Cover X x (S x)) (x : ↥(X \ l)) (used : l ∈ S x.val)
    (w : FunOn (X \ l)) (hw : w ∈ rel (X \ l) 6) :
    w x = 0 := by
  have hx := (mem_sdiff.mp x.property).1
  obtain ⟨size, lines, union⟩ := cov x.val hx
  obtain ⟨v, _, _⟩ := hl
  let u := fun r : Tr => if h : r ∈ S x.val then Classical.choose (lines r h) else v
  have through (r : Tr) (hr : r ∈ S x.val) (p : Pt) (hp : p ∈ X) :
      atPt p (form (u r)) = 0 ↔ p ∈ r := by
    have trace : r = X.filter fun q => ev (u r) q = 0 := by
      unfold u
      rw [dif_pos hr]
      exact (Classical.choose_spec (lines r hr)).2
    conv_rhs => rw [trace, mem_filter, and_iff_right hp]
    simp [atPt, form, ev]
  let T := (S x.val).erase l
  let F := ∏ r ∈ T, form (u r)
  have degree (a : Vec) : (form a).totalDegree ≤ 1 := by
    unfold form
    apply (totalDegree_add _ _).trans
    refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
    · exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)
    · simp
  have low : F.totalDegree ≤ 6 := by
    refine (totalDegree_finsetProd T (fun r => form (u r))).trans ?_
    have six : T.card = 6 := by unfold T; rw [card_erase_of_mem used, size]
    simpa [six] using sum_le_sum (s := T) (fun r _ => degree (u r))
  have nz : atPt x.val F ≠ 0 := by
    unfold F
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro r hr he
    have h := (mem_erase.mp hr).2
    have bad : x.val ∈ (S x.val).biUnion id :=
      mem_biUnion.mpr ⟨r, h, (through r h x.val hx).mp he⟩
    rw [union] at bad
    exact (mem_erase.mp bad).1 rfl
  have vanish (y : ↥(X \ l)) (ne : y ≠ x) : atPt y.val F = 0 := by
    obtain ⟨hy, off⟩ := mem_sdiff.mp y.property
    have inside : y.val ∈ (S x.val).biUnion id := by
      rw [union]
      exact mem_erase.mpr ⟨fun e => ne (Subtype.ext e), hy⟩
    obtain ⟨r, hr, hit⟩ := mem_biUnion.mp inside
    have mem : r ∈ T := mem_erase.mpr ⟨by rintro rfl; exact off hit, hr⟩
    unfold F
    rw [map_prod]
    exact prod_eq_zero mem ((through r hr y.val hy).mpr hit)
  have ann : ∑ y : ↥(X \ l), w y * atPt y.val F = 0 := hw F low
  rw [sum_eq_single x] at ann
  · exact (mul_eq_zero.mp ann).resolve_right nz
  · intro y _ ne
    rw [vanish y ne, mul_zero]
  · exact fun h => (h (mem_univ x)).elim

lemma support_relations (Y : Tr) :
    ∃ B ⊆ Y, supported B ∧ rho B 6 = rho Y 6 ∧
      ∀ p ∈ B, ∃ w ∈ rel Y 6, ∃ y : ↥Y, y.val = p ∧ w y ≠ 0 := by
  let B := Y.filter fun p => ∃ w ∈ rel Y 6, ∃ y : ↥Y, y.val = p ∧ w y ≠ 0
  have sub : B ⊆ Y := filter_subset _ _
  let i : ↥B → ↥Y := fun p => ⟨p.val, sub p.property⟩
  have vanish (w : FunOn Y) (hw : w ∈ rel Y 6) (y : ↥Y) (hy : y.val ∉ B) : w y = 0 := by
    by_contra h
    exact hy (mem_filter.mpr ⟨y.property, w, hw, y, rfl, h⟩)
  -- Reindex any sum whose terms vanish away from B.
  have reindex (f : ↥Y → ℝ) (hf : ∀ y : ↥Y, y.val ∉ B → f y = 0) :
      ∑ p : ↥B, f (i p) = ∑ y : ↥Y, f y := by
    calc
      _ = ∑ y ∈ (univ.filter fun y : ↥Y => y.val ∈ B), f y := by
        refine sum_bij (fun p _ => i p) ?_ ?_ ?_ ?_
        · intro p _
          exact mem_filter.mpr ⟨mem_univ _, p.property⟩
        · intro p _ q _ e
          exact Subtype.ext (congrArg (fun y : ↥Y => y.val) e)
        · intro y hy
          exact ⟨⟨y.val, (mem_filter.mp hy).2⟩, mem_univ _, rfl⟩
        · intro _ _
          rfl
      _ = ∑ y : ↥Y, f y := by
        apply sum_subset (filter_subset _ _)
        intro y hy h
        exact hf y (fun e => h (mem_filter.mpr ⟨hy, e⟩))
  have restricts (w : FunOn Y) (hw : w ∈ rel Y 6) :
      (fun p : ↥B => w (i p)) ∈ rel B 6 := by
    intro F hF
    have eq := reindex (fun y => w y * atPt y.val F) (by
      intro y hy
      rw [vanish w hw y hy, zero_mul])
    exact eq.trans (hw F hF)
  let extend : FunOn B → FunOn Y := fun w y =>
    if h : y.val ∈ B then w ⟨y.val, h⟩ else 0
  have onB (w : FunOn B) (p : ↥B) : extend w (i p) = w p := by
    simp only [extend, i, dif_pos p.property]
  have extendsByZero (w : FunOn B) (hw : w ∈ rel B 6) : extend w ∈ rel Y 6 := by
    intro F hF
    have eq := reindex (fun y => extend w y * atPt y.val F) (by
      intro y hy
      rw [show extend w y = 0 from dif_neg hy, zero_mul])
    refine eq.symm.trans ?_
    simp only [onB]
    exact hw F hF
  -- Restriction and extension by zero are inverse on the relation spaces.
  let e : rel Y 6 ≃ₗ[ℝ] rel B 6 := {
    toFun := fun w => ⟨fun p => w.val (i p), restricts w.val w.property⟩
    invFun := fun w => ⟨extend w.val, extendsByZero w.val w.property⟩
    left_inv := by
      intro w
      apply Subtype.ext
      funext y
      change extend (fun p => w.val (i p)) y = w.val y
      unfold extend
      split
      · rfl
      · rename_i hy
        exact (vanish w.val w.property y hy).symm
    right_inv := by
      intro w
      apply Subtype.ext
      funext p
      exact onB w.val p
    map_add' := by intro _ _; rfl
    map_smul' := by intro _ _; rfl
  }
  refine ⟨B, sub, ?_, e.finrank_eq.symm, ?_⟩
  · intro p
    obtain ⟨w, hw, y, ey, hny⟩ := (mem_filter.mp p.property).2
    refine ⟨_, restricts w hw, ?_⟩
    have eq : i p = y := Subtype.ext ey.symm
    change w (i p) ≠ 0
    rw [eq]
    exact hny
  · exact fun p hp => (mem_filter.mp hp).2

lemma rel_dimension (B : Tr) (d : ℕ) :
    rho B d + Module.finrank ℝ (LinearMap.range (vals B d)) = B.card := by
  let V := LinearMap.range (vals B d)
  let e : FunOn B ≃ₗ[ℝ] Module.Dual ℝ (FunOn B) := dotProductEquiv ℝ ↥B
  have hrel : rel B d = V.dualAnnihilator.comap e.toLinearMap := by
    apply Submodule.ext
    intro w
    rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    constructor
    · intro hw v hv
      obtain ⟨F, rfl⟩ := hv
      exact hw F.val ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp F.property)
    · intro hw F hF
      let f : Space d := ⟨F, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hF⟩
      exact hw (vals B d f) ⟨f, rfl⟩
  unfold rho
  rw [hrel, (e.ofSubmodule' V.dualAnnihilator).finrank_eq, Nat.add_comm]
  exact (Subspace.finrank_add_finrank_dualAnnihilator_eq V).trans
    ((Module.finrank_pi ℝ).trans (Fintype.card_coe B))

private lemma mul_transfer (B : Tr) (n : ℕ) (T : Module.End ℝ (FunOn B))
    (L : Poly) (hl : L.totalDegree ≤ 1)
    (ht : ∀ w : FunOn B, ∀ p : ↥B, T w p = atPt p.1 L * w p) :
    Submodule.map T (rel B (n+1)) ≤ rel B n := by
  rintro _ ⟨w, hw, rfl⟩ F hF
  have degree : (F * L).totalDegree ≤ n + 1 :=
    (MvPolynomial.totalDegree_mul F L).trans (Nat.add_le_add hF hl)
  refine Eq.trans (Finset.sum_congr rfl ?_) (hw (F * L) degree)
  intro p _
  rw [ht, map_mul]
  ring

lemma shift_relations (B : Tr) (n : ℕ) (t : ℝ) :
    rel B (n+1) ≤ rel B n ∧
    Submodule.map (tx B t) (rel B (n+1)) ≤ rel B n ∧
    Submodule.map (ty B) (rel B (n+1)) ≤ rel B n := by
  refine ⟨fun _ hw F hF => hw F (hF.trans (Nat.le_succ n)), ?_, ?_⟩
  · let L : Poly := MvPolynomial.X 0 - MvPolynomial.C t * MvPolynomial.X 1
    apply mul_transfer B n (tx B t) L
    · exact (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (by simp) ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
    · intro w p
      change xp t p.1 * w p = _
      simp [xp, atPt, L]
  · apply mul_transfer B n (ty B) (MvPolynomial.X 1)
    · simp
    · intro w p
      change p.1.2 * w p = _
      simp [atPt]

private lemma mul_rank {M : Type} [AddCommGroup M] [Module ℝ M] (B : Tr)
    (U : Submodule ℝ (FunOn B)) (f : FunOn B →ₗ[ℝ] M) :
    Module.finrank ℝ (U.map f) + Module.finrank ℝ ↥(U ⊓ LinearMap.ker f) =
      Module.finrank ℝ U := by
  have h := (f.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq U (LinearMap.ker (f.comp U.subtype)),
    LinearMap.ker_comp, Submodule.map_comap_subtype] at h
  exact h

lemma shift_dim (B : Tr) (t : ℝ) (n : ℕ) (good : Good B t n) :
    Module.finrank ℝ ↥(rel B n ⊔ Submodule.map (tx B t) (rel B n)) + rho B (n+1) =
      2 * rho B n := by
  have cut : rel B n ⊓ (rel B n).comap (tx B t) = rel B (n+1) := by
    obtain ⟨mono, forward, _⟩ := shift_relations B n t
    exact le_antisymm (fun w hw => good w hw.1 hw.2)
      (le_inf mono (Submodule.map_le_iff_le_comap.mp forward))
  have h := mul_rank B (rel B n) ((rel B n).mkQ.comp (tx B t))
  rw [Submodule.map_comp, LinearMap.ker_comp, Submodule.ker_mkQ, cut] at h
  have h' := mul_rank B (rel B n ⊔ (rel B n).map (tx B t)) (rel B n).mkQ
  rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.ker_mkQ,
    inf_eq_right.mpr le_sup_left] at h'
  unfold rho
  omega

-- Substitution of an affine linear form respects the degree bound.
private lemma det_subst (x : Poly) (hx : x.totalDegree ≤ 1) (P : Polynomial ℝ) :
    (Polynomial.aeval x P).totalDegree ≤ P.natDegree := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_pow x i).trans ((Nat.mul_le_mul_left i hx).trans ?_)
  rw [mul_one]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

-- In each Leibniz summand the row and column weights cancel.
private lemma det_weighted {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (M : Matrix ι ι Poly)
    (h : ∀ i j, (M i j).totalDegree + w i ≤ 1 + w j) :
    M.det.totalDegree ≤ Fintype.card ι := by
  have cast (z : ℤ) : (z : Poly).totalDegree = 0 := by
    rw [← map_intCast (MvPolynomial.C : ℝ →+* Poly) z, MvPolynomial.totalDegree_C]
  rw [Matrix.det_apply']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [cast, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have bound := sum_le_sum (s := univ) (fun i _ => h (σ i) i)
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp σ w, sum_const, card_univ,
    smul_eq_mul, mul_one] at bound
  exact Nat.le_of_add_le_add_right bound

-- Specialize both coordinates, with the first coordinate landing in the
-- base field. This applies to a real point and to the whole line x = 0.
private lemma det_map {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Type} [CommRing A] [Algebra ℝ A] (f : Poly →ₐ[ℝ] A)
    (x y : Poly) (r : ℝ) (hx : f x = algebraMap ℝ A r) (C : ι → ι → Polynomial ℝ) :
    f.mapMatrix (Matrix.diagonal (fun _ : ι => y) -
      Matrix.of (fun i j => Polynomial.aeval x (C i j))) =
    Matrix.diagonal (fun _ : ι => f y) -
      Matrix.of (fun i j => algebraMap ℝ A ((C i j).eval r)) := by
  ext i j
  change f (Matrix.diagonal (fun _ : ι => y) i j - Polynomial.aeval x (C i j)) =
    Matrix.diagonal (fun _ : ι => f y) i j - algebraMap ℝ A ((C i j).eval r)
  rw [map_sub, ← Polynomial.aeval_algHom_apply f x, hx,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  by_cases e : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ e, Matrix.diagonal_apply_ne _ e, map_zero]

lemma determinant_curve {B : Tr} {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (w : ι → ℕ) (C : ι → ι → Polynomial ℝ)
    (deg : ∀ i j, (C i j).natDegree + w i ≤ 1 + w j)
    (ker : ∀ p ∈ B, ∃ v : ι → ℝ, v ≠ 0 ∧
      ∀ i, p.2 * v i = ∑ j, (C i j).eval (xp t p) * v j) :
    curve B (Fintype.card ι) := by
  let y : Poly := MvPolynomial.X 1
  let x : Poly := MvPolynomial.X 0 - MvPolynomial.C t * y
  let M : Matrix ι ι Poly := Matrix.diagonal (fun _ => y) -
    Matrix.of (fun i j => Polynomial.aeval x (C i j))
  refine ⟨M.det, ?_, det_weighted w M ?_, ?_⟩
  · -- On (t T, T) the determinant is the monic characteristic polynomial of C(0).
    let f : Poly →ₐ[ℝ] Polynomial ℝ :=
      MvPolynomial.aeval ![Polynomial.C t * Polynomial.X, Polynomial.X]
    have fx : f x = algebraMap ℝ (Polynomial ℝ) 0 := by
      simp only [x, y, f, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_eq, sub_self, map_zero]
    have fy : f y = Polynomial.X := by
      simp only [f, y, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    intro vanish
    have zero := congrArg f vanish
    rw [map_zero, AlgHom.map_det, det_map f x y 0 fx C, fy] at zero
    exact (Matrix.charpoly_monic (Matrix.of fun i j => (C i j).eval 0)).ne_zero zero
  · have hy : y.totalDegree ≤ 1 := by simp [y]
    have hx : x.totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [y])
    intro i j
    have h := (Nat.add_le_add (det_subst x hx (C i j)) le_rfl).trans (deg i j)
    change (Matrix.diagonal (fun _ : ι => y) i j -
      Polynomial.aeval x (C i j)).totalDegree + w i ≤ 1 + w j
    by_cases e : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      exact Nat.add_le_add ((MvPolynomial.totalDegree_sub _ _).trans
        (max_le hy (Nat.le_of_add_le_add_right h))) le_rfl
    · rw [Matrix.diagonal_apply_ne _ e, zero_sub, MvPolynomial.totalDegree_neg]
      exact h
  · intro p hp
    have px : atPt p x = algebraMap ℝ ℝ (xp t p) := by
      simp only [x, y, atPt, xp, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self_apply]
    have py : atPt p y = p.2 := by
      simp only [atPt, y, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [AlgHom.map_det, det_map (atPt p) x y (xp t p) px C, py]
    obtain ⟨v, hv, eq⟩ := ker p hp
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, sub_eq_zero]
    funext i
    rw [Matrix.mulVec_diagonal]
    exact eq i

private lemma dep_expand {B : Tr} {I : Type} [Fintype I] {A : Submodule ℝ (FunOn B)}
    (a : Module.Basis I ℝ A) {x : FunOn B} (hx : x ∈ A) :
    ∃ r : I → ℝ, ∀ p : ↥B, x p = ∑ i, r i * (a i).val p := by
  let u : A := ⟨x, hx⟩
  refine ⟨a.repr u, fun p => ?_⟩
  let evalAt : A →ₗ[ℝ] ℝ := (LinearMap.proj p : FunOn B →ₗ[ℝ] ℝ).comp A.subtype
  have h := congrArg evalAt (a.sum_repr u).symm
  simp only [map_sum, map_smul, smul_eq_mul] at h
  exact h

open Polynomial in
set_option maxHeartbeats 1000000 in
lemma dependency {B : Tr} (t : ℝ) (A C : Submodule ℝ (FunOn B))
    (cover : ∀ p : ↥B, (∃ w ∈ A, w p ≠ 0) ∨ (∃ w ∈ C, w p ≠ 0))
    (short : Submodule.map (ty B) A ≤ (A ⊔ Submodule.map (tx B t) A) ⊔ C)
    (long : Submodule.map (ty B) C ≤
      (((A ⊔ Submodule.map (tx B t) A) ⊔ C) ⊔
        Submodule.map (tx B t) ((A ⊔ Submodule.map (tx B t) A) ⊔ C))) :
    let ι := Fin (Module.finrank ℝ A) ⊕ Fin (Module.finrank ℝ C)
    ∃ (w : ι → ℕ) (coeff : ι → ι → Polynomial ℝ),
      (∀ i j, (coeff i j).natDegree + w i ≤ 1 + w j) ∧
      ∀ p ∈ B, ∃ v : ι → ℝ, v ≠ 0 ∧
      ∀ i, p.2 * v i = ∑ j, (coeff i j).eval (xp t p) * v j := by
  intro ι
  let a := Module.finBasis ℝ A
  let c := Module.finBasis ℝ C
  let f : ι → FunOn B := Sum.elim (fun i => (a i).val) (fun j => (c j).val)
  let w : ι → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
  let U := (A ⊔ Submodule.map (tx B t) A) ⊔ C
  -- In U only the columns from A may carry a linear coefficient.
  have expand (x : FunOn B) (hx : x ∈ U) :
      ∃ r : ι → Polynomial ℝ, (∀ j, (r j).natDegree ≤ w j) ∧
        ∀ p : ↥B, x p = ∑ j, (r j).eval (xp t p.val) * f j p := by
    obtain ⟨g, hg, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hg
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hv
    obtain ⟨r, hr⟩ := dep_expand a hu
    obtain ⟨s, hs⟩ := dep_expand a hy
    obtain ⟨q, hq⟩ := dep_expand c hz
    refine ⟨Sum.elim (fun i => Polynomial.C (r i) + X * Polynomial.C (s i))
      (fun j => Polynomial.C (q j)), ?_, ?_⟩
    · rintro (i | j)
      · change (Polynomial.C (r i) + X * Polynomial.C (s i)).natDegree ≤ 1
        exact (natDegree_add_le _ _).trans
          (max_le (by simp) (natDegree_mul_le.trans (by simp)))
      · simp [w]
    · intro p
      rw [Fintype.sum_sum_type]
      change u p + xp t p.val * y p + z p = _
      rw [hr, hs, hq]
      simp only [f, Sum.elim_inl, Sum.elim_inr, eval_add, eval_mul, eval_X, eval_C,
        add_mul, mul_assoc, sum_add_distrib, mul_sum]
  -- Rows from C allow one more power of the coordinate xp.
  have rows (i : ι) :
      ∃ r : ι → Polynomial ℝ, (∀ j, (r j).natDegree + w i ≤ 1 + w j) ∧
        ∀ p : ↥B, p.val.2 * f i p = ∑ j, (r j).eval (xp t p.val) * f j p := by
    cases i with
    | inl i =>
      have h : ty B (f (.inl i)) ∈ U := short ⟨f (.inl i), (a i).property, rfl⟩
      obtain ⟨r, hr, he⟩ := expand _ h
      refine ⟨r, fun j => ?_, he⟩
      change (r j).natDegree + 1 ≤ 1 + w j
      rw [Nat.add_comm 1]
      exact Nat.add_le_add_right (hr j) _
    | inr i =>
      have h : ty B (f (.inr i)) ∈ U ⊔ Submodule.map (tx B t) U :=
        long ⟨f (.inr i), (c i).property, rfl⟩
      obtain ⟨g, hg, z, hz, hgz⟩ := Submodule.mem_sup.mp h
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
      obtain ⟨r, hr, he⟩ := expand _ hg
      obtain ⟨s, hs, hd⟩ := expand _ hy
      refine ⟨fun j => r j + X * s j, fun j => ?_, fun p => ?_⟩
      · change (r j + X * s j).natDegree ≤ 1 + w j
        exact (natDegree_add_le _ _).trans (max_le ((hr j).trans (Nat.le_add_left _ _))
          (natDegree_mul_le_of_le (by simp) (hs j)))
      · change ty B (f (.inr i)) p = _
        rw [← hgz]
        change g p + xp t p.val * y p = _
        rw [he, hd]
        simp only [eval_add, eval_mul, eval_X, add_mul, mul_assoc, sum_add_distrib, mul_sum]
  choose coeff hc he using rows
  refine ⟨w, coeff, hc, ?_⟩
  intro p hp
  let q : ↥B := ⟨p, hp⟩
  refine ⟨fun i => f i q, ?_, fun i => he i q⟩
  intro hzero
  rcases cover q with ⟨x, hx, hn⟩ | ⟨x, hx, hn⟩
  · obtain ⟨r, hr⟩ := dep_expand a hx
    apply hn
    rw [hr]
    exact sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun hzero (.inl i))
  · obtain ⟨r, hr⟩ := dep_expand c hx
    apply hn
    rw [hr]
    exact sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun hzero (.inr i))

-- An affine substitution into a single variable preserves the degree bound.
open MvPolynomial in
private lemma divide_degree {m : ℕ} {F : Poly} (hd : F.totalDegree ≤ m)
    {a : Fin 2 → Polynomial ℝ} (ha : ∀ i, (a i).natDegree ≤ 1) :
    (aeval a F).natDegree ≤ m := by
  rw [F.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro d h
  rw [aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod]
  refine (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_prod_le _ _).trans ?_)
  apply le_trans _ ((le_totalDegree h).trans hd)
  unfold Finsupp.sum
  refine Finset.sum_le_sum ?_
  intro i _
  exact Polynomial.natDegree_pow_le.trans
    ((Nat.mul_le_mul_left (d i) (ha i)).trans_eq (Nat.mul_one _))

-- Substitution fixes every polynomial modulo P when it fixes each variable.
open MvPolynomial in
private lemma divide_congr {P : Poly} (g : Poly →ₐ[ℝ] Poly)
    (h : ∀ i, P ∣ X i - g (X i)) (F : Poly) : P ∣ F - g F := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    have hc : g (C r) = C r := g.commutes r
    rw [hc,sub_self]
    exact dvd_zero _
  | add F G hF hG =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hF hG
  | mul_X F i hF =>
    rw [map_mul, show F * X i - g F * g (X i) =
      (F - g F) * X i + g F * (X i - g (X i)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hF _) (dvd_mul_of_dvd_right (h i) _)

-- Solve for whichever coordinate has nonzero coefficient.
open MvPolynomial in
private lemma divide_param {v : Vec} (hv : Valid v) :
    ∃ (Z : Poly) (a : Fin 2 → Polynomial ℝ), (∀ i, (a i).natDegree ≤ 1) ∧
      ∀ i, form v ∣ X i - Polynomial.aeval Z (a i) := by
  let L (s b c : ℝ) := -(Polynomial.C s * (Polynomial.C b * Polynomial.X + Polynomial.C c))
  have deg (s b c : ℝ) : (L s b c).natDegree ≤ 1 := by
    unfold L
    rw [Polynomial.natDegree_neg]
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X.le) (by simp)))
  rcases hv with hx | hy
  · refine ⟨X 1, ![L v.1⁻¹ v.2.1 v.2.2, Polynomial.X], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact deg _ _ _
      · exact Polynomial.natDegree_X.le
    · intro i
      fin_cases i
      · refine ⟨C v.1⁻¹, ?_⟩
        have e : C v.1 * C v.1⁻¹ = (1 : Poly) := by rw [← map_mul,mul_inv_cancel₀ hx,map_one]
        simp [L,form,MvPolynomial.algebraMap_eq]
        linear_combination -X (0 : Fin 2) * e
      · simp
  · refine ⟨X 0, ![Polynomial.X, L v.2.1⁻¹ v.1 v.2.2], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact Polynomial.natDegree_X.le
      · exact deg _ _ _
    · intro i
      fin_cases i
      · simp
      · refine ⟨C v.2.1⁻¹, ?_⟩
        have e : C v.2.1 * C v.2.1⁻¹ = (1 : Poly) := by rw [← map_mul,mul_inv_cancel₀ hy,map_one]
        simp [L,form,MvPolynomial.algebraMap_eq]
        linear_combination -X (1 : Fin 2) * e

-- Agreement modulo the form gives both evaluation on the line and
-- injectivity of the chosen parameter there, by testing the two variables.
open MvPolynomial in
private lemma divide_factor {m : ℕ} {F : Poly} {v : Vec} {A : Tr} (hv : Valid v)
    (hd : F.totalDegree ≤ m) (many : m < A.card)
    (line : ∀ p ∈ A, atPt p (form v) = 0) (zeros : ∀ p ∈ A, atPt p F = 0) :
    form v ∣ F := by
  obtain ⟨Z,a,ha,hZ⟩ := divide_param hv
  let φ : Poly →ₐ[ℝ] Polynomial ℝ := aeval a
  let g : Poly →ₐ[ℝ] Poly := (Polynomial.aeval Z).comp φ
  have h (G : Poly) : form v ∣ G - g G := by
    apply divide_congr
    intro i
    simpa only [g,φ,AlgHom.comp_apply,aeval_X] using hZ i
  let t (p : ↥A) := atPt p.val Z
  have he (p : ↥A) (G : Poly) : atPt p.val G = Polynomial.eval (t p) (φ G) := by
    have e := map_dvd (atPt p.val) (h G)
    rw [line p.val p.property, zero_dvd_iff, map_sub] at e
    exact (sub_eq_zero.mp e).trans (Polynomial.aeval_algHom_apply (atPt p.val) Z (φ G)).symm
  have hi : Function.Injective t := by
    intro p q hpq
    have same (G : Poly) : atPt p.val G = atPt q.val G := by rw [he,he,hpq]
    apply Subtype.ext
    apply Prod.ext
    · simpa [atPt] using same (X 0)
    · simpa [atPt] using same (X 1)
  have zero : φ F = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
    · intro p
      exact (he p F).symm.trans (zeros p.val p.property)
    · rw [Fintype.card_coe]
      exact (divide_degree hd ha).trans_lt many
  simpa only [g,AlgHom.comp_apply,zero,map_zero,sub_zero] using h F

lemma divide_line {B X l : Tr} {m : ℕ} (sub : B ⊆ X) (hl : Line X l)
    (c : curve B m) (many : m < (B ∩ l).card) :
    curve (B \ l) (m-1) := by
  obtain ⟨v,hv,eq⟩ := hl
  obtain ⟨F,hF,hd,hB⟩ := c
  have val (p : Pt) : atPt p (form v) = ev v p := by simp [atPt,form,ev]
  have line (p : Pt) (hp : p ∈ B ∩ l) : atPt p (form v) = 0 := by
    have hl' := (mem_inter.mp hp).2
    rw [eq] at hl'
    exact (val p).trans (mem_filter.mp hl').2
  obtain ⟨G,rfl⟩ := divide_factor hv hd many line (fun p hp => hB p (mem_inter.mp hp).1)
  have hform := left_ne_zero_of_mul hF
  have hG := right_ne_zero_of_mul hF
  refine ⟨G,hG,?_,?_⟩
  · have pos : (form v).totalDegree ≠ 0 := by
      intro h
      have const := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h
      obtain ⟨p,hp⟩ := card_pos.mp ((Nat.zero_le m).trans_lt many)
      have zero := line p hp
      rw [const] at zero
      have hc : (form v).coeff 0 = 0 := by simpa [atPt] using zero
      exact hform (const.trans (by rw [hc,map_zero]))
    rw [MvPolynomial.totalDegree_mul_of_isDomain hform hG] at hd
    omega
  · intro p hp
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hp
    have nz : atPt p (form v) ≠ 0 := by
      intro h
      apply hn
      rw [eq]
      exact mem_filter.mpr ⟨sub hb,(val p).symm.trans h⟩
    have zero := hB p hb
    rw [map_mul] at zero
    exact (mul_eq_zero.mp zero).resolve_left nz

-- After i removals at most 7*i points have been lost. The strict
-- inequalities ensure the next factor is forced at every positive degree.
private lemma peel_budget {X B : Tr} {S : Fam} {m : ℕ}
    (cap : ∀ l, Line X l → l.card ≤ 7)
    (divLine : ∀ {P l : Tr} {j : ℕ}, P ⊆ X → Line X l → curve P j →
      j < (P ∩ l).card → curve (P \ l) (j-1))
    (sub : B ⊆ X) (ln : ∀ l ∈ S, Line X l) (cov : B ⊆ S.biUnion id)
    (c : curve B m) (budget : ∀ i < m, (S.card-i)*(m-i) + 7*i < B.card) :
    ∃ T ⊆ S, T.card ≤ m ∧ B ⊆ T.biUnion id := by
  induction m generalizing B S with
  | zero =>
    refine ⟨∅, empty_subset _, by simp, ?_⟩
    intro p hp
    obtain ⟨f, nf, deg, van⟩ := c
    have eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero deg)
    have hw := van p hp
    rw [eq] at hw
    have hz : f.coeff 0 = 0 := by simpa [atPt] using hw
    exact (nf (eq.trans (by rw [hz, map_zero]))).elim
  | succ m ih =>
    have high : ∃ l ∈ S, m+1 < (B ∩ l).card := by
      by_contra! h
      have incl : B ⊆ S.biUnion fun l => B ∩ l := by
        intro p hp
        obtain ⟨l, hl, pl⟩ := mem_biUnion.mp (cov hp)
        exact mem_biUnion.mpr ⟨l, hl, mem_inter.mpr ⟨hp, pl⟩⟩
      have upper := (card_le_card incl).trans (card_biUnion_le_card_mul _ _ _ h)
      have lower : S.card * (m+1) < B.card := by simpa using budget 0 (by omega)
      exact lower.not_ge upper
    obtain ⟨l, hl, high⟩ := high
    have cv : B \ l ⊆ (S.erase l).biUnion id := by
      intro p hp
      obtain ⟨pb, npl⟩ := mem_sdiff.mp hp
      obtain ⟨k, hk, pk⟩ := mem_biUnion.mp (cov pb)
      have ne : k ≠ l := by rintro rfl; exact npl pk
      exact mem_biUnion.mpr ⟨k, mem_erase.mpr ⟨ne, hk⟩, pk⟩
    have bu : ∀ i < m, ((S.erase l).card-i)*(m-i) + 7*i < (B \ l).card := by
      intro i hi
      have prev := budget (i+1) (by omega)
      have count := card_sdiff_add_card_inter B l
      have lost : (B ∩ l).card ≤ 7 := (card_le_card inter_subset_right).trans (cap l (ln l hl))
      rw [card_erase_of_mem hl, Nat.sub_sub, Nat.add_comm 1 i]
      rw [Nat.add_sub_add_right] at prev
      omega
    obtain ⟨T, ts, size, cover⟩ :=
      ih (B := B \ l) (S := S.erase l) (sdiff_subset.trans sub) (fun k h => ln k (mem_erase.mp h).2) cv
        (divLine sub (ln l hl) c high) bu
    refine ⟨insert l T, insert_subset hl (ts.trans (erase_subset _ _)),
      (card_insert_le _ _).trans (Nat.succ_le_succ size), ?_⟩
    intro p hp
    by_cases pl : p ∈ l
    · exact mem_biUnion.mpr ⟨l, mem_insert_self _ _, pl⟩
    · obtain ⟨k, hk, pk⟩ := mem_biUnion.mp (cover (mem_sdiff.mpr ⟨hp, pl⟩))
      exact mem_biUnion.mpr ⟨k, mem_insert_of_mem hk, pk⟩

lemma small_cover {X B : Tr} (sub : B ⊆ X)
    (cap : ∀ l, Line X l → l.card ≤ 7) (S : Fam) (size : S.card = 6)
    (ln : ∀ l ∈ S, Line X l) (cov : B ⊆ S.biUnion id)
    (m : ℕ) (c : curve B m)
    (lb : (m = 1 ∧ 8 ≤ B.card) ∨ (m = 2 ∧ 14 ≤ B.card) ∨
      (m = 3 ∧ 20 ≤ B.card) ∨ (m = 4 ∧ 25 ≤ B.card))
    (divLine : ∀ {P l : Tr} {j : ℕ}, P ⊆ X → Line X l → curve P j →
      j < (P ∩ l).card → curve (P \ l) (j-1)) :
    ∃ T ⊆ S, T.card ≤ m ∧ B ⊆ T.biUnion id := by
  refine peel_budget cap divLine sub ln cov c ?_
  intro i hi
  rw [size]
  rcases lb with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    interval_cases i <;> omega

lemma numbers_lower {d : ℕ → ℕ} {b : ℕ}
    (steps : ∀ i : ℕ, i < 7 → min (i+1) (d (i+1)) ≤ d i)
    (tot : b = d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 + d 7)
    (t : ℕ) (ht : t ≤ d 5) :
    min 1 t + min 2 t + min 3 t + min 4 t + min 5 t + t + d 6 + d 7 ≤ b := by
  have down (i : ℕ) (hi : i < 5) (ih : min (i+2) t ≤ d (i+1)) :
      min (i+1) t ≤ d i := by
    apply le_trans _ (steps i (by omega))
    apply le_min (min_le_left _ _)
    exact (le_min ((min_le_left (i+1) t).trans (Nat.le_succ _)) (min_le_right _ _)).trans ih
  have h4 := down 4 (by decide) ((min_le_right 6 t).trans ht)
  have h3 := down 3 (by decide) h4
  have h2 := down 2 (by decide) h3
  have h1 := down 1 (by decide) h2
  have h0 := down 0 (by decide) h1
  rw [tot]
  have h01 := Nat.add_le_add h0 h1
  have h03 := Nat.add_le_add (Nat.add_le_add h01 h2) h3
  have h05 := Nat.add_le_add (Nat.add_le_add h03 h4) ht
  exact Nat.add_le_add (Nat.add_le_add h05 le_rfl) le_rfl

set_option maxHeartbeats 1000000 in
lemma sequences (k b u : ℕ) (d : ℕ → ℕ)
    (cap : k ≤ 7) (num : b + u + k ≤ 36)
    (fail : (if k = 7 then 11 else if k = 6 then 7 else if k = 5 then 4
      else if k = 4 then 3 else if k = 3 then 3 else 1) < u)
    (steps : ∀ i : ℕ, i < 7 → min (i+1) (d (i+1)) ≤ d i)
    (tot : b = d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 + d 7)
    (last : d 7 + k = 8) (small : d 6 ≤ 6) :
    (d 6 = d 7 ∨ d 5 = d 6 ∧ d 6 = d 7 + 1) ∧
    ((d 6 = 1 ∧ 8 ≤ b ∧ k = 7) ∨
      (d 6 = 2 ∧ 14 ≤ b ∧ 21 ≤ b + k) ∨
      (d 6 = 3 ∧ 20 ≤ b ∧ 26 ≤ b + k) ∨
      (d 6 = 4 ∧ 25 ≤ b ∧ 30 ≤ b + k ∧ k ≤ 5)) := by
  have h67 : d 7 ≤ d 6 := by
    have h : min 7 (d 7) ≤ d 6 := steps 6 (by decide)
    omega
  have h56 : d 6 ≤ d 5 := by
    have h : min 6 (d 6) ≤ d 5 := steps 5 (by decide)
    omega
  have h1 : 6 + d 6 + d 7 ≤ b := numbers_lower steps tot 1 (by omega)
  have h2 : 2 ≤ d 5 → 11 + d 6 + d 7 ≤ b := numbers_lower steps tot 2
  have h3 : 3 ≤ d 5 → 15 + d 6 + d 7 ≤ b := numbers_lower steps tot 3
  have h4 : 4 ≤ d 5 → 18 + d 6 + d 7 ≤ b := numbers_lower steps tot 4
  have h5 : 5 ≤ d 5 → 20 + d 6 + d 7 ≤ b := numbers_lower steps tot 5
  have h6 : 6 ≤ d 5 → 21 + d 6 + d 7 ≤ b := numbers_lower steps tot 6
  clear steps tot
  have hu : 2 ≤ u ∧ (3 ≤ k → 4 ≤ u) ∧ (5 ≤ k → 5 ≤ u) ∧
      (6 ≤ k → 8 ≤ u) ∧ (7 ≤ k → 12 ≤ u) := by
    split_ifs at fail <;> omega
  clear fail
  have hk : 3 ≤ k := by
    by_contra! h
    have := h6 (by omega)
    omega
  have hd : d 6 ≤ 4 := by
    by_contra! h
    have := h5 (by omega)
    omega
  clear h6
  interval_cases k <;> omega

private lemma good_degree (e : Fin 2 →₀ ℕ) :
    (e.sum fun _ i => i) = e 0 + e 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

-- The highest-degree terms of a nonzero polynomial cannot all cancel
-- on the chart (t, 1), since their first exponents are distinct.
private lemma good_top (F : Poly) (hF : F ≠ 0) :
    ∃ t : ℝ, (∑ e ∈ F.support with e 0 + e 1 = F.totalDegree,
      MvPolynomial.coeff e F * t ^ e 0) ≠ 0 := by
  let S := F.support.filter fun e => e 0 + e 1 = F.totalDegree
  let P : Polynomial ℝ := ∑ e ∈ S, Polynomial.monomial (e 0) (MvPolynomial.coeff e F)
  obtain ⟨a, ha, hmax⟩ := F.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hF)
    (fun e => e.sum fun _ i => i)
  change F.totalDegree = (a.sum fun _ i => i) at hmax
  rw [good_degree] at hmax
  have haS : a ∈ S := mem_filter.mpr ⟨ha, hmax.symm⟩
  have hcoeff : P.coeff (a 0) = MvPolynomial.coeff a F := by
    unfold P
    rw [Polynomial.finsetSum_coeff, sum_eq_single_of_mem a haS, Polynomial.coeff_monomial_same]
    intro e he hne
    have h0 : e 0 ≠ a 0 := by
      intro heq
      have hd : e 0 + e 1 = F.totalDegree := (mem_filter.mp he).2
      apply hne
      ext i
      fin_cases i
      · exact heq
      · change e 1 = a 1
        omega
    rw [Polynomial.coeff_monomial, if_neg h0]
  by_contra hnone
  have hz : P = 0 := by
    apply Polynomial.funext
    intro t
    unfold P
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero]
    simp only [Polynomial.eval_monomial]
    exact Classical.byContradiction fun h => hnone ⟨t, h⟩
  rw [hz, Polynomial.coeff_zero] at hcoeff
  exact MvPolynomial.mem_support_iff.mp ha hcoeff.symm

private lemma good_lower {B : Tr} {w : FunOn B} {d i j : ℕ}
    (hw : w ∈ rel B d) (hij : i + j ≤ d) :
    (∑ p : ↥B, w p * (p.1.1 ^ i * p.1.2 ^ j)) = 0 := by
  let G : Poly := MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j
  have hG : G.totalDegree ≤ d := by
    unfold G
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
    exact hij
  simpa [G, atPt] using hw G hG

-- Each factor x in a top-degree moment can be exchanged for t*y.
private lemma good_moment {B : Tr} {w : FunOn B} {d : ℕ} {t : ℝ}
    (hx : tx B t w ∈ rel B d) (i j : ℕ) (hij : i + j = d + 1) :
    (∑ p : ↥B, w p * (p.1.1 ^ i * p.1.2 ^ j)) =
      t ^ i * ∑ p : ↥B, w p * p.1.2 ^ (d + 1) := by
  induction i generalizing j with
  | zero =>
    have hj : j = d + 1 := by omega
    simp [hj]
  | succ i ih =>
    have hs := good_lower hx (i := i) (j := j) (by omega)
    change (∑ p : ↥B, (xp t p.1 * w p) * (p.1.1 ^ i * p.1.2 ^ j)) = 0 at hs
    calc
      _ = (∑ p : ↥B, (xp t p.1 * w p) * (p.1.1 ^ i * p.1.2 ^ j)) +
          t * ∑ p : ↥B, w p * (p.1.1 ^ i * p.1.2 ^ (j + 1)) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun p _ => ?_
        simp only [xp, pow_succ]
        ring
      _ = _ := by
        rw [hs, zero_add, ih (j + 1) (by omega), pow_succ]
        ring

-- Multiplying by y^k brings the terms of degree m to degree d+1.
-- Every term of smaller degree has zero weighted sum.
private lemma good_eval {B : Tr} {w : FunOn B} {d m k : ℕ} {t : ℝ}
    (hw : w ∈ rel B d) (hx : tx B t w ∈ rel B d) (F : Poly)
    (hF : F.totalDegree ≤ m) (hm : m + k = d + 1) :
    (∑ p : ↥B, w p * (atPt p.1 F * p.1.2 ^ k)) =
      (∑ e ∈ F.support with e 0 + e 1 = m, MvPolynomial.coeff e F * t ^ e 0) *
        ∑ p : ↥B, w p * p.1.2 ^ (d + 1) := by
  conv_lhs =>
    rw [MvPolynomial.as_sum F]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  have hterm : (∑ p : ↥B, w p *
      (atPt p.1 (MvPolynomial.monomial e (MvPolynomial.coeff e F)) * p.1.2 ^ k)) =
      MvPolynomial.coeff e F * ∑ p : ↥B, w p * (p.1.1 ^ e 0 * p.1.2 ^ (e 1 + k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [MvPolynomial.monomial_fin_two]
    simp [atPt, pow_add]
    ring
  rw [hterm]
  by_cases heq : e 0 + e 1 = m
  · rw [if_pos heq, good_moment hx (e 0) (e 1 + k) (by omega), mul_assoc]
  · have hle := (MvPolynomial.le_totalDegree he).trans hF
    rw [good_degree] at hle
    rw [if_neg heq, good_lower hw (i := e 0) (j := e 1 + k) (by omega), mul_zero, zero_mul]

lemma good_slope (B : Tr) (n : ℕ) (c : curve B n) :
    ∃ t : ℝ, ∀ d : ℕ, n ≤ d → Good B t d := by
  obtain ⟨F, hne, hdeg, hzero⟩ := c
  obtain ⟨t, ht⟩ := good_top F hne
  refine ⟨t, ?_⟩
  intro d hd w hw hx
  have hmoment : (∑ p : ↥B, w p * p.1.2 ^ (d + 1)) = 0 := by
    have e := good_eval hw hx F (m := F.totalDegree) (k := d + 1 - F.totalDegree)
      le_rfl (by omega)
    have hvanish : (∑ p : ↥B, w p *
        (atPt p.1 F * p.1.2 ^ (d + 1 - F.totalDegree))) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [hzero p.1 p.2, zero_mul, mul_zero]
    exact (mul_eq_zero.mp (e.symm.trans hvanish)).resolve_left ht
  intro G hG
  have e := good_eval hw hx G (m := d + 1) (k := 0) hG rfl
  simpa only [pow_zero, mul_one, hmoment, mul_zero] using e

lemma rho_le (B : Tr) (i : ℕ) : rho B i ≤ B.card :=
  (Nat.le_add_right _ _).trans_eq (rel_dimension B i)

lemma rho_step (B : Tr) (i : ℕ) : rho B (i+1) ≤ rho B i :=
  Submodule.finrank_mono (shift_relations B i 0).1

lemma inc_eq (B : Tr) (i : ℕ) : inc B (i+1) + rho B (i+1) = rho B i := by
  have h := rho_step B i
  have h' := rho_le B i
  simp only [inc, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, H]
  omega

lemma hilbert_rank (B : Tr) (i : ℕ) :
    H B i = Module.finrank ℝ (LinearMap.range (vals B i)) := by
  have h := rel_dimension B i
  unfold H
  omega

lemma hilbert_cap (B : Tr) (i : ℕ) : H B i ≤ tri i := by
  rw [hilbert_rank, ← space_dim]
  exact LinearMap.finrank_range_le (vals B i)

lemma below (B : Tr) (i : ℕ) (h : inc B i < i+1) : H B i < tri i := by
  cases i with
  | zero => simpa [inc, tri] using h
  | succ j =>
    have ub := hilbert_cap B j
    have diff : tri (j+1) = tri j + (j+2) := by
      unfold tri
      rw [show (j+1+2)*(j+1+1) = (j+2)*(j+1)+2*(j+2) by ring]
      omega
    simp only [inc, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h
    omega

lemma rank_curve (B : Tr) (i : ℕ) (h : inc B i < i+1) :
    curve B i := by
  have lt := below B i h
  rw [hilbert_rank, ← space_dim] at lt
  have no : ¬ Function.Injective (vals B i) := fun he =>
    lt.ne (LinearMap.finrank_range_of_inj he)
  rw [injective_iff_map_eq_zero] at no
  by_contra neg
  apply no
  intro f hf
  by_contra ne
  refine neg ⟨f.val, fun eq => ne (Subtype.ext eq),
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mp f.property, ?_⟩
  intro p hp
  exact congrFun hf ⟨p,hp⟩

lemma independent_subset {X B : Tr} (gc : IsGC 7 X) (sub : B ⊆ X) :
    rho B 7 = 0 := by
  have onto : Function.Surjective (vals B 7) := by
    intro f
    obtain ⟨g,hg⟩ := (eval_gc gc).1.2 (fun x => if h : x.val ∈ B then f ⟨x.val,h⟩ else 0)
    refine ⟨g, funext fun p => ?_⟩
    have h := congrFun hg ⟨p.val, sub p.property⟩
    rw [dif_pos p.property] at h
    exact h
  have h := rel_dimension B 7
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_pi, Fintype.card_coe] at h
  omega

lemma next_space (B : Tr) (t : ℝ) (i : ℕ) :
    rel B (i+1) ⊔ Submodule.map (tx B t) (rel B (i+1)) ≤ rel B i :=
  sup_le (shift_relations B i t).1 (shift_relations B i t).2.1

lemma hilbert_growth (B : Tr) (i : ℕ) :
    min (i+1) (inc B (i+1)) ≤ inc B i := by
  by_cases full : i + 1 ≤ inc B i
  · exact (min_le_left _ _).trans full
  obtain ⟨t, ht⟩ := good_slope B i (rank_curve B i (by omega))
  have hd := shift_dim B t i (ht i le_rfl)
  apply le_trans (min_le_right _ _)
  cases i with
  | zero =>
    have h := Submodule.finrank_le (rel B 0 ⊔ Submodule.map (tx B t) (rel B 0))
    rw [Module.finrank_pi, Fintype.card_coe] at h
    have inc1 := inc_eq B 0
    have inc0 : inc B 0 = B.card - rho B 0 := rfl
    omega
  | succ j =>
    have h := Submodule.finrank_mono (next_space B t j)
    change _ ≤ rho B j at h
    have h₁ := inc_eq B j
    have h₂ := inc_eq B (j+1)
    omega

/-- Once the increments agree, the obvious inclusion between spaces of
relations is an equality for a suitable linear coordinate. -/
lemma fill_level {B : Tr} {t : ℝ} {n : ℕ} (good : Good B t (n+1))
    (flat : inc B (n+1) = inc B (n+2)) :
    rel B (n+1) ⊔ Submodule.map (tx B t) (rel B (n+1)) = rel B n := by
  apply Submodule.eq_of_le_of_finrank_le (next_space B t n)
  have dim := shift_dim B t (n+1) good
  have h₁ := inc_eq B n
  have h₂ := inc_eq B (n+1)
  change rho B n ≤ _
  change inc B (n+1) = inc B (n+1+1) at flat
  linarith only [dim, h₁, h₂, flat]

/-- Use a basis of degree-six relations, with a complement C in degree
five when needed. The two sorts of basis elements get different weights
in the determinant. The nonzero evaluation vector at every point of B
makes the matrix singular there. -/
lemma plateau (B : Tr) (suppt : supported B) (ind : rho B 7 = 0)
    (small : inc B 6 ≤ 4)
    (flat : inc B 6 = inc B 7 ∨ inc B 5 = inc B 6 ∧ inc B 6 = inc B 7 + 1) :
    curve B (inc B 6) := by
  have finish (t : ℝ) (C : Submodule ℝ (FunOn B))
      (dim : rho B 6 + Module.finrank ℝ C = inc B 6)
      (short : Submodule.map (ty B) (rel B 6) ≤
        (rel B 6 ⊔ Submodule.map (tx B t) (rel B 6)) ⊔ C)
      (long : Submodule.map (ty B) C ≤
        ((rel B 6 ⊔ Submodule.map (tx B t) (rel B 6)) ⊔ C) ⊔
          Submodule.map (tx B t) ((rel B 6 ⊔ Submodule.map (tx B t) (rel B 6)) ⊔ C)) :
      curve B (inc B 6) := by
    obtain ⟨w, coeff, deg, ker⟩ :=
      dependency t (rel B 6) C (fun p => Or.inl (suppt p)) short long
    have h := determinant_curve t w coeff deg ker
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
    rw [← dim]
    exact h
  rcases flat with h | ⟨h, _⟩
  · obtain ⟨t, ht⟩ := good_slope B 6 (rank_curve B 6 (by omega))
    have fill := fill_level (n := 5) (ht 6 le_rfl) h
    refine finish t ⊥ ?_ ?_ ?_
    · rw [finrank_bot, Nat.add_zero, h, ← inc_eq B 6, ind, Nat.add_zero]
    · rw [sup_bot_eq, fill]
      exact (shift_relations B 5 t).2.2
    · rw [Submodule.map_bot]
      exact bot_le
  · obtain ⟨t, ht⟩ := good_slope B 5 (rank_curve B 5 (by omega))
    have fill := fill_level (n := 4) (ht 5 le_rfl) h
    let P := rel B 6 ⊔ Submodule.map (tx B t) (rel B 6)
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P
    let C := Q ⊓ rel B 5
    have join : P ⊔ C = rel B 5 := by
      unfold C
      rw [← sup_inf_assoc_of_le Q (show P ≤ rel B 5 from next_space B t 5), hQ.sup_eq_top, top_inf_eq]
    have meet : P ⊓ C = ⊥ := by
      unfold C
      rw [← inf_assoc, hQ.inf_eq_bot, bot_inf_eq]
    refine finish t C ?_ ?_ ?_
    · have dim := Submodule.finrank_sup_add_finrank_inf_eq P C
      rw [join, meet, finrank_bot] at dim
      change rho B 5 + 0 = Module.finrank ℝ P + Module.finrank ℝ C at dim
      have dual := shift_dim B t 6 (ht 6 (by decide))
      change Module.finrank ℝ P + rho B 7 = 2 * rho B 6 at dual
      have h₆ : inc B 6 + rho B 6 = rho B 5 := inc_eq B 5
      linarith only [dim, dual, h₆, ind]
    · rw [join]
      exact (shift_relations B 5 t).2.2
    · rw [join, fill]
      exact le_trans (Submodule.map_mono (show C ≤ rel B 5 from inf_le_right))
        (shift_relations B 4 t).2.2

-- As in drdedge's interpolation argument, vanishing off a curve gives
-- vanishing everywhere after multiplication by the curve equation.
open MvPolynomial in
lemma five_bound {X : Tr} (gc : IsGC 7 X) (D : Fam)
    (line : ∀ l ∈ D, Line X l) (sz : D.card = 5)
    (inj : Function.Injective (vals X 7))
    (dim : Module.finrank ℝ (Space 2) = 6) :
    (D.biUnion id).card ≤ 30 := by
  let u := fun l : Tr => if h : l ∈ D then Classical.choose (line l h) else (0, 0, 0)
  have spec (l : Tr) (hl : l ∈ D) : Valid (u l) ∧ l = X.filter fun p => ev (u l) p = 0 := by
    unfold u
    rw [dif_pos hl]
    exact Classical.choose_spec (line l hl)
  have eval (v : Vec) (p : Pt) : atPt p (form v) = ev v p := by
    simp [atPt, form, ev]
  have degree (v : Vec) : (form v).totalDegree ≤ 1 := by
    unfold form
    apply (totalDegree_add _ _).trans
    refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
    · exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)
    · simp
  let F := ∏ l ∈ D, form (u l)
  have low : F.totalDegree ≤ 5 := by
    refine (totalDegree_finsetProd D (fun l => form (u l))).trans ?_
    simpa [sz] using sum_le_sum (s := D) (fun l _ => degree (u l))
  have nz : F ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro l hl hz
    have zero (p : Pt) : ev (u l) p = 0 := by rw [← eval, hz, map_zero]
    have h0 : (u l).2.2 = 0 := by simpa [ev] using zero (0, 0)
    rcases (spec l hl).1 with h | h
    · exact h (by simpa [ev, h0] using zero (1, 0))
    · exact h (by simpa [ev, h0] using zero (0, 1))
  have covered (p : Pt) (hp : p ∈ D.biUnion id) : p ∈ X ∧ atPt p F = 0 := by
    obtain ⟨l, hl, hit⟩ := mem_biUnion.mp hp
    change p ∈ l at hit
    rw [(spec l hl).2] at hit
    obtain ⟨hx, he⟩ := mem_filter.mp hit
    refine ⟨hx, ?_⟩
    unfold F
    rw [map_prod]
    exact prod_eq_zero hl ((eval _ _).trans he)
  have quad : Function.Injective (vals (X \ D.biUnion id) 2) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have deg : (F * f.val).totalDegree ≤ 7 :=
      (totalDegree_mul _ _).trans
        (Nat.add_le_add low ((mem_restrictTotalDegree _ _ _).mp f.property))
    let g : Space 7 := ⟨F * f.val, (mem_restrictTotalDegree _ _ _).mpr deg⟩
    have hg : g = 0 := by
      apply inj
      rw [map_zero]
      ext x
      change atPt x.val (F * f.val) = 0
      rw [map_mul]
      by_cases hx : x.val ∈ D.biUnion id
      · exact mul_eq_zero_of_left (covered x.val hx).2 _
      · exact mul_eq_zero_of_right _ (congrFun hf ⟨x.val, mem_sdiff.mpr ⟨x.property, hx⟩⟩)
    have hz : F * f.val = 0 := congrArg Subtype.val hg
    exact Subtype.ext ((mul_eq_zero.mp hz).resolve_left nz)
  have sub : D.biUnion id ⊆ X := fun p hp => (covered p hp).1
  have le := LinearMap.finrank_le_finrank_of_injective quad
  rw [dim, Module.finrank_pi, Fintype.card_coe, card_sdiff_of_subset sub] at le
  have count : X.card = 36 := gc.1
  omega

lemma line_subset {X l : Tr} (hl : Line X l) : l ⊆ X := by
  obtain ⟨_, _, rfl⟩ := hl
  exact filter_subset _ _

/-- Remove a line, then discard all the coordinates on which every
degree-six relation vanishes. The remaining coordinates are covered
by six lines whenever the original line is used. -/
lemma support_count {X : Tr} (gc : IsGC 7 X) (l : Tr) (hl : Line X l)
    (S : Pt → Fam) (cov : ∀ x ∈ X, Cover X x (S x)) :
    ∃ B ⊆ X \ l, supported B ∧ rho B 7 = 0 ∧ rho B 6 + l.card = 8 ∧
      B.card + (users X S l).card + l.card ≤ 36 ∧
      ∀ x ∈ users X S l, B ⊆ ((S x).erase l).biUnion id := by
  have cardX : X.card = 36 := gc.1
  have countY := card_sdiff_add_card_eq_card (line_subset hl)
  have h := rel_dimension (X \ l) 6
  rw [LinearMap.finrank_range_of_inj ((eval_gc gc).2 l hl), space_dim] at h
  change rho (X \ l) 6 + 28 = _ at h
  obtain ⟨B, sub, supp, eq, wit⟩ := support_relations (X \ l)
  have into : B ⊆ X := sub.trans sdiff_subset
  have live : users X S l ⊆ X \ l := by
    intro x huser
    obtain ⟨hx, hxl⟩ := mem_filter.mp huser
    refine mem_sdiff.mpr ⟨hx, fun xl => ?_⟩
    have bad : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨l, hxl, xl⟩
    rw [(cov x hx).2.2] at bad
    exact notMem_erase _ _ bad
  have disj : Disjoint B (users X S l) := by
    apply disjoint_left.mpr
    intro p hp hu
    obtain ⟨w, hw, y, rfl, hy⟩ := wit p hp
    exact hy (no_user hl S cov y (mem_filter.mp hu).2 w hw)
  refine ⟨B, sub, supp, independent_subset gc into, by omega, ?_, ?_⟩
  · have bd := card_le_card (union_subset sub live)
    rw [card_union_of_disjoint disj] at bd
    omega
  · intro x hx p hp
    have ne : p ≠ x := fun e => disjoint_left.mp disj hp (e.symm ▸ hx)
    have hcov : p ∈ (S x).biUnion id := by
      rw [(cov x (mem_filter.mp hx).1).2.2]
      exact mem_erase.mpr ⟨ne, into hp⟩
    obtain ⟨r, hr, pr⟩ := mem_biUnion.mp hcov
    have rl : r ≠ l := by
      intro e
      subst r
      exact (mem_sdiff.mp (sub hp)).2 pr
    exact mem_biUnion.mpr ⟨r, mem_erase.mpr ⟨rl,hr⟩,pr⟩

lemma increments_total {B : Tr} (ind : rho B 7 = 0) :
    B.card = inc B 0 + inc B 1 + inc B 2 + inc B 3 + inc B 4 +
      inc B 5 + inc B 6 + inc B 7 := by
  have h₀ : inc B 0 + rho B 0 = B.card := Nat.sub_add_cancel (rho_le B 0)
  have h1 : inc B 1 + rho B 1 = rho B 0 := inc_eq B 0
  have h2 : inc B 2 + rho B 2 = rho B 1 := inc_eq B 1
  have h3 : inc B 3 + rho B 3 = rho B 2 := inc_eq B 2
  have h4 : inc B 4 + rho B 4 = rho B 3 := inc_eq B 3
  have h5 : inc B 5 + rho B 5 = rho B 4 := inc_eq B 4
  have h6 : inc B 6 + rho B 6 = rho B 5 := inc_eq B 5
  have h7 : inc B 7 + rho B 7 = rho B 6 := inc_eq B 6
  omega

/- The estimates hold for every choice of seven-line covers. -/
set_option maxHeartbeats 1200000 in
lemma usage_bound {X : Tr} (gc : IsGC 7 X)
    (cap : ∀ l, Line X l → l.card ≤ 7)
    (three : ∀ D : Fam, (∀ l ∈ D, Line X l) → D.card = 3 → (D.biUnion id).card ≤ 20)
    (four : ∀ D : Fam, (∀ l ∈ D, Line X l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25)
    (R : Fam)
    (unique : ∀ D : Fam, (∀ l ∈ D, Line X l) → D.card = 5 → (D.biUnion id).card = 30 → D = R)
    (S : Pt → Fam) (cov : ∀ x ∈ X, Cover X x (S x))
    (l : Tr) (hl : Line X l) :
    (users X S l).card ≤ limit R l := by
  by_contra denied
  have fail : (if l.card = 7 then 11 else if l.card = 6 then 7 else if l.card = 5 then 4
      else if l.card = 4 then 3 else if l.card = 3 then 3 else 1) < (users X S l).card := by
    have gt := lt_of_not_ge denied
    unfold limit at gt
    split_ifs at * <;> omega
  have positive : 0 < (users X S l).card := by split_ifs at fail <;> omega
  obtain ⟨x, hx⟩ := card_pos.mp positive
  obtain ⟨xin, used⟩ := mem_filter.mp hx
  obtain ⟨B, sub, supp, ind, rels, num, cover⟩ := support_count gc l hl S cov
  have total := increments_total ind
  have steps : ∀ i : ℕ, i < 7 → min (i+1) (inc B (i+1)) ≤ inc B i :=
    fun i _ => hilbert_growth B i
  have top : inc B 7 + l.card = 8 := by
    have h : inc B 7 + rho B 7 = rho B 6 := inc_eq B 6
    omega
  have small : inc B 6 ≤ 6 := by
    by_contra no
    have h : min 6 (inc B 6) ≤ inc B 5 := steps 5 (by decide)
    have q := numbers_lower steps total 6 (by omega)
    norm_num at q
    omega
  obtain ⟨flat, cases⟩ :=
    sequences _ _ _ _ (cap l hl) num fail steps total top small
  have high : inc B 6 ≤ 4 := by omega
  have cv := plateau B supp ind high flat
  have sz : ((S x).erase l).card = 6 := by rw [card_erase_of_mem used, (cov x xin).1]
  have ln (r) (hr : r ∈ (S x).erase l) := (cov x xin).2.1 r (mem_erase.mp hr).2
  obtain ⟨T, subT, few, covers⟩ :=
    small_cover (sub.trans sdiff_subset) cap _ sz ln (cover x hx) _ cv (by omega)
      (fun h₁ h₂ h₃ h₄ => divide_line h₁ h₂ h₃ h₄)
  have linesT (r) (hr : r ∈ T) := ln r (subT hr)
  have sizeT := card_le_card covers
  let D := insert l T
  have lines (r) (hr : r ∈ D) : Line X r := by
    rcases mem_insert.mp hr with e | h
    · exact e.symm ▸ hl
    · exact linesT r h
  have bound7 (J : Fam) (hJ : ∀ r ∈ J, Line X r) : (J.biUnion id).card ≤ J.card * 7 := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := J) (fun r hr => cap r (hJ r hr))
  have cnt : D.card ≤ T.card + 1 := card_insert_le l T
  have lower : B.card + l.card ≤ (D.biUnion id).card := by
    have disj : Disjoint B l := disjoint_left.mpr (fun _ hp => (mem_sdiff.mp (sub hp)).2)
    rw [← card_union_of_disjoint disj]
    unfold D
    rw [biUnion_insert, union_comm B]
    exact card_le_card (union_subset_union (Subset.refl _) covers)
  rcases cases with ⟨m,b,_⟩ | ⟨m,_,b⟩ | ⟨m,_,b⟩ | ⟨m,_,b,k⟩
  · have h := bound7 T linesT
    omega
  · by_cases h : D.card = 3
    · have u := three D lines h
      omega
    · have u := bound7 D lines
      omega
  · have h := four D lines (by omega)
    omega
  · have ht := four T linesT (few.trans_eq m)
    have size : D.card = 5 := by
      by_contra no
      have h := four D lines (by omega)
      omega
    have maxD := five_bound gc D lines size (eval_gc gc).1.1 (space_dim 2)
    have eq := unique D lines size (by omega)
    have member : l ∈ R := eq ▸ (show l ∈ D from mem_insert_self _ _)
    have five : l.card = 5 := by omega
    apply denied
    simp only [limit, five, member, if_true]
    norm_num
    omega

end UsesSeven
end

open UsesSeven Finset
open scoped Classical

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro X gc L cap three four R _ _ A _ unique
  let S (x : Pt) := if h : x ∈ X then Classical.choose (has_cover gc x h) else ∅
  have cov (x) (hx : x ∈ X) : Cover X x (S x) := by
    unfold S
    rw [dif_pos hx]
    exact Classical.choose_spec (has_cover gc x hx)
  exact ⟨S, cov, usage_bound gc cap three four R unique S cov⟩
