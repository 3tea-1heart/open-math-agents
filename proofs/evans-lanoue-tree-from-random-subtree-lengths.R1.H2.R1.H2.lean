import OMAReductions.R_evans_lanoue_tree_from_random_subtree_lengths_R1_H2_R1
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Proof of `evans-lanoue-tree-from-random-subtree-lengths.R1.H2.R1.H2`

Author: Xavier Butler (with AI research assistance)

Reconstructs a finite reduced weighted tree `(G, ℓ)` with positive integer edge lengths up to
weight-preserving graph isomorphism from the rooted subset-size/span-length marginals at a root `o`
(cf. F. Lin, arXiv:2612.02091, Lemma 2.2):

1. **Bivariate generating polynomial in `(ℚ[Y])[X]`:** Associate to each rooted subtree `t` the
   polynomial `poly t = ∑_{A ⊆ Leaf(t)} X^{|A|} · Y^{subSpan(t, A)} ∈ (ℚ[Y])[X]`, and to each
   branch of positive integer edge length `d` the branch polynomial
   `branchPoly d t = 1 + Y^d · (poly t - 1)`.
2. **Irreducibility and edge-length recovery:** Every branch polynomial `G = branchPoly d t`
   satisfies `G(0, Y) = 1`, `lc_X(G) = Y^{d + totalLen(t)}`, `G(X, 1) = (1 + X)^{leafCount(t)}`,
   and `(∂_Y G)(-1, 1) = -d ≠ 0`. In particular `(Y - 1)² ∤ G(-1, Y)`, which forces `G` to be
   irreducible in the UFD `(ℚ[Y])[X]` and uniquely recovers both `d` and `poly t` from `G`.
3. **Unique factorization and graph isomorphism gluing:** Unique factorization of the rooted
   generating polynomial in `(ℚ[Y])[X]` recovers whether the root is a leaf (via `Y = 0`) and
   matches all child branches up to permutation, yielding a weight-preserving isomorphism
   `φ : G ≃g G'` by strong induction on subtree size.
-/

namespace OMA.EvansLanoueR1H2R1H2

open Polynomial OMA.S_evans_lanoue_tree_from_random_subtree_lengths

/-! ### Part 1: Bivariate polynomial UFD & irreducibility for weighted rooted trees -/

/-- Univariate polynomial ring `ℚ[Y]` (tracking integer edge-length weights). -/
private abbrev QY : Type := Polynomial ℚ

/-- Bivariate polynomial ring `(ℚ[Y])[X]` (outer `X` counts leaves, inner `Y` tracks length). -/
private abbrev QYX : Type := Polynomial QY

/-- The inner indeterminate `Y ∈ ℚ[Y]`. -/
private noncomputable abbrev Y : QY := Polynomial.X

/-- The outer indeterminate `X ∈ (ℚ[Y])[X]`. -/
private noncomputable abbrev X : QYX := Polynomial.X

/-- Evaluate `Y = 1`, mapping `(ℚ[Y])[X] →+* ℚ[X]`. -/
private noncomputable def evalY1 : QYX →+* Polynomial ℚ :=
  Polynomial.mapRingHom (Polynomial.evalRingHom (1 : ℚ))

/-- Evaluate `Y = 0`, mapping `(ℚ[Y])[X] →+* ℚ[X]`. -/
private noncomputable def evalY0 : QYX →+* Polynomial ℚ :=
  Polynomial.mapRingHom (Polynomial.evalRingHom (0 : ℚ))

/-- Inductive weighted rooted subtree (every non-leaf internal node has ≥ 2 children). -/
private inductive WTree : Type
  | leaf : WTree
  | node : List (ℕ × WTree) → WTree

private lemma sizeOf_snd_lt_node {p : ℕ × WTree} {bs : List (ℕ × WTree)} (h : p ∈ bs) :
    sizeOf p.2 < sizeOf (WTree.node bs) := by
  have h1 := List.sizeOf_lt_of_mem h
  cases p
  simp only [WTree.node.sizeOf_spec, Prod.mk.sizeOf_spec] at h1 ⊢
  omega

private def WTree.WF : WTree → Prop
  | .leaf => True
  | .node bs => 2 ≤ bs.length ∧ ∀ (p : ℕ × WTree) (_ : p ∈ bs), 0 < p.1 ∧ WF p.2
termination_by t => sizeOf t
decreasing_by exact sizeOf_snd_lt_node ‹_›

private def WTree.leafCount : WTree → ℕ
  | .leaf => 1
  | .node bs => (bs.attach.map (fun ⟨p, _⟩ => leafCount p.2)).sum
termination_by t => sizeOf t
decreasing_by exact sizeOf_snd_lt_node ‹_›

private def WTree.totalLen : WTree → ℕ
  | .leaf => 0
  | .node bs => (bs.attach.map (fun ⟨p, _⟩ => p.1 + totalLen p.2)).sum
termination_by t => sizeOf t
decreasing_by exact sizeOf_snd_lt_node ‹_›

private noncomputable def WTree.poly : WTree → QYX
  | .leaf => 1 + X
  | .node bs => (bs.attach.map (fun ⟨p, _⟩ => 1 + C (Y ^ p.1) * (poly p.2 - 1))).prod
termination_by t => sizeOf t
decreasing_by exact sizeOf_snd_lt_node ‹_›

private noncomputable def branchPoly (d : ℕ) (t : WTree) : QYX :=
  1 + C (Y ^ d) * (t.poly - 1)

private lemma WTree.leafCount_node (bs : List (ℕ × WTree)) :
    (WTree.node bs).leafCount = (bs.map (fun p => p.2.leafCount)).sum := by
  rw [WTree.leafCount]
  congr 1
  exact List.map_attach_eq_pmap .. |>.trans (by simp [List.pmap_eq_map])

private lemma WTree.totalLen_node (bs : List (ℕ × WTree)) :
    (WTree.node bs).totalLen = (bs.map (fun p => p.1 + p.2.totalLen)).sum := by
  rw [WTree.totalLen]
  congr 1
  exact List.map_attach_eq_pmap .. |>.trans (by simp [List.pmap_eq_map])

private lemma WTree.poly_node (bs : List (ℕ × WTree)) :
    (WTree.node bs).poly = (bs.map (fun p => branchPoly p.1 p.2)).prod := by
  rw [WTree.poly]
  congr 1
  exact List.map_attach_eq_pmap .. |>.trans (by simp [List.pmap_eq_map, branchPoly])

private lemma WTree.leafCount_pos (t : WTree) (ht : t.WF) : 0 < t.leafCount := by
  match t with
  | .leaf => simp [WTree.leafCount]
  | .node bs =>
    rw [WTree.WF] at ht
    rw [WTree.leafCount_node]
    match hbs : bs with
    | [] =>
      have h0 := ht.1
      simp only [List.length_nil] at h0
      omega
    | p :: rest =>
      simp only [List.map_cons, List.sum_cons]
      have hp := WTree.leafCount_pos p.2 (ht.2 p (by simp)).2
      omega
termination_by sizeOf t
decreasing_by exact sizeOf_snd_lt_node (by simp [hbs])

private lemma evalY1_poly (t : WTree) : evalY1 t.poly = (1 + Polynomial.X) ^ t.leafCount := by
  match t with
  | .leaf =>
    simp [WTree.poly, WTree.leafCount, evalY1, X]
  | .node bs =>
    rw [WTree.poly_node, WTree.leafCount_node, map_list_prod, List.map_map]
    have hrec : ∀ p ∈ bs, evalY1 (branchPoly p.1 p.2) = (1 + Polynomial.X) ^ p.2.leafCount := by
      intro p hp
      unfold branchPoly
      simp only [map_add, map_one, map_mul, map_sub, evalY1_poly p.2]
      have hcy : evalY1 (C (Y ^ p.1)) = 1 := by simp [evalY1, Y]
      rw [hcy, one_mul, add_sub_cancel]
    clear evalY1_poly
    induction bs with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add, Function.comp_apply]
      rw [hrec p (by simp), ih (fun q hq => hrec q (by simp [hq]))]
termination_by sizeOf t
decreasing_by exact sizeOf_snd_lt_node hp

private lemma evalY1_branchPoly (d : ℕ) (t : WTree) :
    evalY1 (branchPoly d t) = (1 + Polynomial.X) ^ t.leafCount := by
  unfold branchPoly
  simp only [map_add, map_one, map_mul, map_sub, evalY1_poly]
  have hcy : evalY1 (C (Y ^ d)) = 1 := by simp [evalY1, Y]
  rw [hcy, one_mul, add_sub_cancel]

private lemma evalY0_branchPoly {d : ℕ} (hd : 0 < d) (t : WTree) :
    evalY0 (branchPoly d t) = 1 := by
  unfold branchPoly
  simp only [map_add, map_one, map_mul, map_sub]
  have hcy : evalY0 (C (Y ^ d)) = 0 := by
    simp [evalY0, Y, zero_pow (Nat.ne_of_gt hd)]
  rw [hcy, zero_mul, add_zero]

private lemma evalY0_list_branchPoly {l : List (ℕ × WTree)} (hl : ∀ p ∈ l, 0 < p.1) :
    evalY0 (l.map (fun p => branchPoly p.1 p.2)).prod = 1 := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.prod_cons, map_mul]
    rw [evalY0_branchPoly (hl p (by simp)), ih (fun q hq => hl q (by simp [hq])), one_mul]

private lemma coeff_zero_poly (t : WTree) : t.poly.coeff 0 = 1 := by
  match t with
  | .leaf => simp [WTree.poly, X]
  | .node bs =>
    rw [WTree.poly_node]
    have hrec : ∀ p ∈ bs, (branchPoly p.1 p.2).coeff 0 = 1 := by
      intro p hp
      simp [branchPoly, coeff_zero_poly p.2]
    clear coeff_zero_poly
    induction bs with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.prod_cons, Polynomial.mul_coeff_zero]
      rw [hrec p (by simp), ih (fun q hq => hrec q (by simp [hq])), one_mul]
termination_by sizeOf t
decreasing_by exact sizeOf_snd_lt_node hp

private lemma coeff_zero_branchPoly (d : ℕ) (t : WTree) :
    (branchPoly d t).coeff 0 = 1 := by
  simp [branchPoly, coeff_zero_poly]

private lemma natDegree_and_leadingCoeff_branch_step {d : ℕ} {t : WTree}
    (hpos : 0 < t.leafCount)
    (hsub : t.poly.natDegree = t.leafCount ∧ t.poly.leadingCoeff = Y ^ t.totalLen) :
    (branchPoly d t).natDegree = t.leafCount ∧
      (branchPoly d t).leadingCoeff = Y ^ (d + t.totalLen) := by
  have hlt1 : (1 : QYX).natDegree < t.poly.natDegree := by
    rw [hsub.1, Polynomial.natDegree_one]; exact hpos
  have hsub_deg : (t.poly - 1).natDegree = t.leafCount := by
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt1)]
    exact hsub.1
  have hsub_lc : (t.poly - 1).leadingCoeff = Y ^ t.totalLen := by
    rw [sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt' (by
      rw [Polynomial.degree_neg]; exact Polynomial.degree_lt_degree hlt1)]
    exact hsub.2
  have hcy_ne : (Y ^ d : QY) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hmul_deg : (C (Y ^ d) * (t.poly - 1)).natDegree = t.leafCount := by
    rw [Polynomial.natDegree_C_mul hcy_ne, hsub_deg]
  have hmul_lc : (C (Y ^ d) * (t.poly - 1)).leadingCoeff = Y ^ (d + t.totalLen) := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hsub_lc, pow_add]
  unfold branchPoly
  have hlt2 : (1 : QYX).natDegree < (C (Y ^ d) * (t.poly - 1)).natDegree := by
    rw [hmul_deg, Polynomial.natDegree_one]; exact hpos
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt2, hmul_deg]
  · rw [Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlt2), hmul_lc]

private lemma natDegree_and_leadingCoeff_poly (t : WTree) (ht : t.WF) :
    t.poly.natDegree = t.leafCount ∧ t.poly.leadingCoeff = Y ^ t.totalLen := by
  match t with
  | .leaf =>
    refine ⟨?_, ?_⟩
    · rw [WTree.poly, WTree.leafCount, add_comm]
      exact Polynomial.natDegree_X_add_C 1
    · rw [WTree.poly, WTree.totalLen, add_comm, pow_zero]
      exact Polynomial.leadingCoeff_X_add_C 1
  | .node bs =>
    rw [WTree.WF] at ht
    rw [WTree.poly_node, WTree.leafCount_node, WTree.totalLen_node]
    have hrec : ∀ p ∈ bs,
        (branchPoly p.1 p.2).natDegree = p.2.leafCount ∧
        (branchPoly p.1 p.2).leadingCoeff = Y ^ (p.1 + p.2.totalLen) := by
      intro p hp
      have hwf := (ht.2 p hp).2
      exact natDegree_and_leadingCoeff_branch_step (WTree.leafCount_pos p.2 hwf)
        (natDegree_and_leadingCoeff_poly p.2 hwf)
    clear natDegree_and_leadingCoeff_poly ht
    induction bs with
    | nil => simp
    | cons p rest ih =>
      have hp := hrec p (by simp)
      have hrest := ih (fun q hq => hrec q (by simp [hq]))
      have hbr_ne : branchPoly p.1 p.2 ≠ 0 := by
        intro h0
        have := congrArg Polynomial.leadingCoeff h0
        rw [hp.2, Polynomial.leadingCoeff_zero] at this
        exact pow_ne_zero _ Polynomial.X_ne_zero this
      have hrest_ne : (rest.map (fun q => branchPoly q.1 q.2)).prod ≠ 0 := by
        intro h0
        have := congrArg Polynomial.leadingCoeff h0
        rw [hrest.2, Polynomial.leadingCoeff_zero] at this
        exact pow_ne_zero _ Polynomial.X_ne_zero this
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      refine ⟨?_, ?_⟩
      · rw [Polynomial.natDegree_mul hbr_ne hrest_ne, hp.1, hrest.1]
      · rw [Polynomial.leadingCoeff_mul, hp.2, hrest.2, ← pow_add]
termination_by sizeOf t
decreasing_by exact sizeOf_snd_lt_node hp

private lemma natDegree_and_leadingCoeff_branchPoly {d : ℕ} {t : WTree} (ht : t.WF) :
    (branchPoly d t).natDegree = t.leafCount ∧
      (branchPoly d t).leadingCoeff = Y ^ (d + t.totalLen) :=
  natDegree_and_leadingCoeff_branch_step (WTree.leafCount_pos t ht)
    (natDegree_and_leadingCoeff_poly t ht)

private lemma eval_neg_one_eval_one (f : QYX) :
    (f.eval (-1)).eval 1 = (evalY1 f).eval (-1) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [evalY1]

private lemma dvd_eval_neg_one_branchPoly (d : ℕ) (t : WTree) (ht : t.WF) :
    (Y - 1) ∣ (branchPoly d t).eval (-1) := by
  rw [show (Y - 1 : QY) = Polynomial.X - C (1 : ℚ) by simp [Y],
    Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_neg_one_eval_one, evalY1_branchPoly]
  have hpos := WTree.leafCount_pos t ht
  simp [zero_pow (Nat.ne_of_gt hpos)]

private lemma deriv_eval_one_of_sq_dvd {f : QY} (h : (Y - 1) ^ 2 ∣ f) :
    (Polynomial.derivative f).eval 1 = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow, Y]

/-- Key derivative formula: `(∂/∂Y)(branchPoly d t)(-1, 1) = -d` for every well-formed `t`. -/
private lemma deriv_eval_neg_one_branchPoly (d : ℕ) (t : WTree) (ht : t.WF) :
    (Polynomial.derivative ((branchPoly d t).eval (-1))).eval 1 = -(d : ℚ) := by
  have heq : (branchPoly d t).eval (-1) = 1 - Y ^ d + Y ^ d * t.poly.eval (-1) := by
    unfold branchPoly
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub]
    ring
  rw [heq, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, zero_sub]
  have hrem : (Polynomial.derivative (Y ^ d * t.poly.eval (-1))).eval 1 = 0 := by
    cases t with
    | leaf =>
      have h0 : (WTree.leaf.poly).eval (-1) = 0 := by simp [WTree.poly, X]
      simp [h0]
    | node bs =>
      rw [WTree.WF] at ht
      obtain ⟨hlen, hmem⟩ := ht
      rcases bs with _ | ⟨p1, _ | ⟨p2, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · have h1 := dvd_eval_neg_one_branchPoly p1.1 p1.2 (hmem p1 (by simp)).2
        have h2 := dvd_eval_neg_one_branchPoly p2.1 p2.2 (hmem p2 (by simp)).2
        have hsq : (Y - 1) ^ 2 ∣ Y ^ d * (WTree.node (p1 :: p2 :: rest)).poly.eval (-1) := by
          rw [WTree.poly_node]
          simp only [List.map_cons, List.prod_cons, Polynomial.eval_mul]
          obtain ⟨q1, hq1⟩ := h1
          obtain ⟨q2, hq2⟩ := h2
          refine ⟨Y ^ d * q1 * q2 * (rest.map (fun p => branchPoly p.1 p.2)).prod.eval (-1), ?_⟩
          rw [hq1, hq2]
          ring
        exact deriv_eval_one_of_sq_dvd hsq
  rw [hrem, add_zero]

private lemma isUnit_QYX_iff (f : QYX) :
    IsUnit f ↔ ∃ c : ℚ, c ≠ 0 ∧ f = C (C c) := by
  constructor
  · intro hf
    obtain ⟨g, hfg⟩ := isUnit_iff_exists_inv.mp hf
    have hdeg : f.natDegree = 0 := by
      have hne_f : f ≠ 0 := hf.ne_zero
      have hne_g : g ≠ 0 := by intro h0; rw [h0, mul_zero] at hfg; exact zero_ne_one hfg
      have := Polynomial.natDegree_mul hne_f hne_g
      rw [hfg, Polynomial.natDegree_one] at this
      omega
    have hfC : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hcoeff_unit : IsUnit (f.coeff 0) := by
      rw [isUnit_iff_exists_inv]
      refine ⟨g.coeff 0, ?_⟩
      have := congrArg (fun p : QYX => p.coeff 0) hfg
      simpa using this
    obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp hcoeff_unit
    refine ⟨c, hc.1.ne_zero, ?_⟩
    rw [hfC, ← hc.2]
  · rintro ⟨c, hc, rfl⟩
    exact (IsUnit.mk0 c hc).map C |>.map C

private lemma natDegree_evalY1_eq_of_leadingCoeff_eval_one_ne_zero {f : QYX}
    (hlc : f.leadingCoeff.eval 1 ≠ 0) :
    (evalY1 f).natDegree = f.natDegree := by
  refine le_antisymm Polynomial.natDegree_map_le ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  unfold evalY1
  rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_natDegree]
  simpa using hlc

/-- Every branch polynomial `branchPoly d t` (`0 < d`, `t.WF`) is irreducible in `(ℚ[Y])[X]`. -/
private lemma branchPoly_irreducible {d : ℕ} (hd : 0 < d) {t : WTree} (ht : t.WF) :
    Irreducible (branchPoly d t) := by
  have hdl := natDegree_and_leadingCoeff_branchPoly (d := d) ht
  have hpos := WTree.leafCount_pos t ht
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨c, _, heq⟩ := (isUnit_QYX_iff _).mp hu
    have hdeg := congrArg Polynomial.natDegree heq
    rw [hdl.1, Polynomial.natDegree_C] at hdeg
    omega
  · intro A B hAB
    by_cases hA0 : A.natDegree = 0
    · left
      have hAC : A = C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hA0
      have h0 : A.coeff 0 * B.coeff 0 = 1 := by
        have := congrArg (fun p : QYX => p.coeff 0) hAB
        simpa [coeff_zero_branchPoly] using this.symm
      have hu : IsUnit (A.coeff 0) := isUnit_iff_exists_inv.mpr ⟨B.coeff 0, h0⟩
      obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp hu
      exact (isUnit_QYX_iff A).mpr ⟨c, hc.1.ne_zero, by rw [hAC, ← hc.2]⟩
    · by_cases hB0 : B.natDegree = 0
      · right
        have hBC : B = C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hB0
        have h0 : B.coeff 0 * A.coeff 0 = 1 := by
          have := congrArg (fun p : QYX => p.coeff 0) hAB
          simpa [coeff_zero_branchPoly, mul_comm] using this.symm
        have hu : IsUnit (B.coeff 0) := isUnit_iff_exists_inv.mpr ⟨A.coeff 0, h0⟩
        obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp hu
        exact (isUnit_QYX_iff B).mpr ⟨c, hc.1.ne_zero, by rw [hBC, ← hc.2]⟩
      · exfalso
        have hlc_prod : A.leadingCoeff * B.leadingCoeff = Y ^ (d + t.totalLen) := by
          rw [← Polynomial.leadingCoeff_mul, ← hAB, hdl.2]
        have hlc1 : A.leadingCoeff.eval 1 * B.leadingCoeff.eval 1 = 1 := by
          have := congrArg (Polynomial.eval (1 : ℚ)) hlc_prod
          simpa [Y] using this
        have hAlc_ne : A.leadingCoeff.eval 1 ≠ 0 := fun h0 => by simp [h0] at hlc1
        have hBlc_ne : B.leadingCoeff.eval 1 ≠ 0 := fun h0 => by simp [h0] at hlc1
        have hdegA1 : (evalY1 A).natDegree = A.natDegree :=
          natDegree_evalY1_eq_of_leadingCoeff_eval_one_ne_zero hAlc_ne
        have hdegB1 : (evalY1 B).natDegree = B.natDegree :=
          natDegree_evalY1_eq_of_leadingCoeff_eval_one_ne_zero hBlc_ne
        have hprod1 : evalY1 A * evalY1 B = (1 + Polynomial.X) ^ t.leafCount := by
          rw [← map_mul, ← hAB, evalY1_branchPoly]
        have hroot_of_dvd : ∀ f : Polynomial ℚ, 0 < f.natDegree →
            f ∣ (1 + Polynomial.X) ^ t.leafCount → f.eval (-1) = 0 := by
          intro f hfpos hfdvd
          have hp_irred : Irreducible (1 + Polynomial.X : Polynomial ℚ) := by
            have hdeg1 : (1 + Polynomial.X : Polynomial ℚ).natDegree = 1 := by
              rw [add_comm]; exact Polynomial.natDegree_X_add_C 1
            have hne0 : (1 + Polynomial.X : Polynomial ℚ) ≠ 0 := fun h0 => by simp [h0] at hdeg1
            exact Polynomial.irreducible_of_degree_eq_one (by
              rw [Polynomial.degree_eq_natDegree hne0, hdeg1]; rfl)
          have hf_not_unit : ¬ IsUnit f := fun hu => by
            have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
          obtain ⟨q, hq_irred, hq_dvd_f⟩ := WfDvdMonoid.exists_irreducible_factor hf_not_unit
            (by intro h0; simp [h0] at hfpos)
          have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irred
          have hq_dvd_pow : q ∣ (1 + Polynomial.X) ^ t.leafCount := dvd_trans hq_dvd_f hfdvd
          have hq_dvd_lin : q ∣ (1 + Polynomial.X) := hq_prime.dvd_of_dvd_pow hq_dvd_pow
          have hassoc : Associated q (1 + Polynomial.X) := by
            obtain ⟨u, hu⟩ := hq_dvd_lin
            rcases hp_irred.isUnit_or_isUnit hu with hqu | huu
            · exact absurd hqu hq_irred.not_isUnit
            · exact ⟨huu.unit, hu.symm⟩
          have hlin_dvd_f : (1 + Polynomial.X) ∣ f := dvd_trans hassoc.symm.dvd hq_dvd_f
          obtain ⟨r, rfl⟩ := hlin_dvd_f
          simp
        have hAroot : (A.eval (-1)).eval 1 = 0 := by
          rw [eval_neg_one_eval_one]
          exact hroot_of_dvd (evalY1 A) (by omega) ⟨evalY1 B, hprod1.symm⟩
        have hBroot : (B.eval (-1)).eval 1 = 0 := by
          rw [eval_neg_one_eval_one]
          exact hroot_of_dvd (evalY1 B) (by omega) ⟨evalY1 A, by rw [mul_comm, hprod1]⟩
        have hAdvd : (Y - 1) ∣ A.eval (-1) := by
          rw [show (Y - 1 : QY) = Polynomial.X - C (1 : ℚ) by simp [Y]]
          exact Polynomial.dvd_iff_isRoot.mpr hAroot
        have hBdvd : (Y - 1) ∣ B.eval (-1) := by
          rw [show (Y - 1 : QY) = Polynomial.X - C (1 : ℚ) by simp [Y]]
          exact Polynomial.dvd_iff_isRoot.mpr hBroot
        have hsq : (Y - 1) ^ 2 ∣ (branchPoly d t).eval (-1) := by
          rw [hAB, Polynomial.eval_mul, sq]
          exact mul_dvd_mul hAdvd hBdvd
        have h0 := deriv_eval_one_of_sq_dvd hsq
        rw [deriv_eval_neg_one_branchPoly d t ht] at h0
        have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
        exact hd0 (neg_eq_zero.mp h0)

private lemma eq_of_associated_coeff_zero_one {f g : QYX}
    (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1) (ha : Associated f g) : f = g := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨c, _, hc⟩ := (isUnit_QYX_iff u.val).mp u.isUnit
  have h0 := congrArg (fun p : QYX => p.coeff 0) hu
  rw [Polynomial.mul_coeff_zero, hf, hg, hc, Polynomial.coeff_C_zero, one_mul] at h0
  have hc1 : c = 1 := by
    have := congrArg (Polynomial.eval (0 : ℚ)) h0
    simpa using this
  rw [← hu, hc, hc1]
  simp

/-- From equal branch polynomials, recover both the edge length and the child subtree polynomial. -/
private lemma branchPoly_eq_iff {d₁ d₂ : ℕ} {t₁ t₂ : WTree}
    (ht₁ : t₁.WF) (ht₂ : t₂.WF)
    (heq : branchPoly d₁ t₁ = branchPoly d₂ t₂) :
    d₁ = d₂ ∧ t₁.poly = t₂.poly := by
  have hd : d₁ = d₂ := by
    have h1 := congrArg (fun f : QYX => (Polynomial.derivative (f.eval (-1))).eval 1) heq
    rw [deriv_eval_neg_one_branchPoly d₁ t₁ ht₁, deriv_eval_neg_one_branchPoly d₂ t₂ ht₂] at h1
    have hq : (d₁ : ℚ) = (d₂ : ℚ) := by linarith
    exact Nat.cast_injective hq
  subst hd
  refine ⟨rfl, ?_⟩
  unfold branchPoly at heq
  have hsub : C (Y ^ d₁) * (t₁.poly - 1) = C (Y ^ d₁) * (t₂.poly - 1) := add_left_cancel heq
  have hcy_ne : (C (Y ^ d₁) : QYX) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (pow_ne_zero _ Polynomial.X_ne_zero)
  have hsub' : t₁.poly - 1 = t₂.poly - 1 := mul_left_cancel₀ hcy_ne hsub
  exact sub_left_inj.mp hsub'

private lemma multiset_eq_of_rel_associated :
    ∀ {s₁ s₂ : Multiset QYX},
      Multiset.Rel Associated s₁ s₂ →
      (∀ f ∈ s₁, f.coeff 0 = 1) →
      (∀ g ∈ s₂, g.coeff 0 = 1) →
      s₁ = s₂ := by
  intro s₁ s₂ hrel
  induction hrel with
  | zero => intro _ _; rfl
  | cons hab _ ih =>
    intro h1 h2
    have hEq := eq_of_associated_coeff_zero_one (h1 _ (Multiset.mem_cons_self _ _))
      (h2 _ (Multiset.mem_cons_self _ _)) hab
    rw [hEq, ih (fun f hf => h1 f (Multiset.mem_cons_of_mem hf))
      (fun g hg => h2 g (Multiset.mem_cons_of_mem hg))]

/-- Equal products of irreducible `coeff 0 = 1` polynomials induce a bijection between index finsets. -/
private lemma equiv_of_finset_prod_eq {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (f₁ : ι₁ → QYX) (f₂ : ι₂ → QYX)
    (h1 : ∀ i ∈ s₁, Irreducible (f₁ i) ∧ (f₁ i).coeff 0 = 1)
    (h2 : ∀ j ∈ s₂, Irreducible (f₂ j) ∧ (f₂ j).coeff 0 = 1)
    (hprod : ∏ i ∈ s₁, f₁ i = ∏ j ∈ s₂, f₂ j) :
    ∃ e : {i // i ∈ s₁} ≃ {j // j ∈ s₂}, ∀ i, f₁ i.1 = f₂ (e i).1 := by
  have hrel : Multiset.Rel Associated (s₁.val.map f₁) (s₂.val.map f₂) :=
    UniqueFactorizationMonoid.factors_unique
      (fun p hp => by obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hp; exact (h1 i hi).1)
      (fun p hp => by obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hp; exact (h2 j hj).1)
      (by
        change Associated (∏ i ∈ s₁, f₁ i) (∏ j ∈ s₂, f₂ j)
        rw [hprod])
  have hms : s₁.val.map f₁ = s₂.val.map f₂ :=
    multiset_eq_of_rel_associated hrel
      (fun p hp => by obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hp; exact (h1 i hi).2)
      (fun p hp => by obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hp; exact (h2 j hj).2)
  classical
  have hcard_eq : ∀ q : QYX,
      (s₁.filter (fun i => f₁ i = q)).card = (s₂.filter (fun j => f₂ j = q)).card := by
    intro q
    have h1c : (s₁.filter (fun i => f₁ i = q)).card = Multiset.count q (s₁.val.map f₁) := by
      rw [Multiset.count_map]
      simp only [Finset.card, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun a _ => eq_comm
    have h2c : (s₂.filter (fun j => f₂ j = q)).card = Multiset.count q (s₂.val.map f₂) := by
      rw [Multiset.count_map]
      simp only [Finset.card, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun a _ => eq_comm
    rw [h1c, h2c, hms]
  have hfib : ∀ q : QYX,
      Nonempty ({i : {i // i ∈ s₁} // f₁ i.1 = q} ≃ {j : {j // j ∈ s₂} // f₂ j.1 = q}) := by
    intro q
    apply Fintype.card_eq.mp
    have hc1 : Fintype.card {i : {i // i ∈ s₁} // f₁ i.1 = q} = (s₁.filter (fun i => f₁ i = q)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun x => ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩,
        fun y => ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, (Finset.mem_filter.mp y.2).2⟩,
        fun _ => rfl, fun _ => rfl⟩
    have hc2 : Fintype.card {j : {j // j ∈ s₂} // f₂ j.1 = q} = (s₂.filter (fun j => f₂ j = q)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun x => ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩,
        fun y => ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, (Finset.mem_filter.mp y.2).2⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [hc1, hc2, hcard_eq q]
  let ef : ∀ q : QYX, {i : {i // i ∈ s₁} // f₁ i.1 = q} ≃ {j : {j // j ∈ s₂} // f₂ j.1 = q} :=
    fun q => Classical.choice (hfib q)
  refine ⟨
    { toFun := fun i => (ef (f₁ i.1) ⟨i, rfl⟩).1
      invFun := fun j => ((ef (f₂ j.1)).symm ⟨j, rfl⟩).1
      left_inv := fun i => by
        have hq : f₂ (ef (f₁ i.1) ⟨i, rfl⟩).1.1 = f₁ i.1 := (ef (f₁ i.1) ⟨i, rfl⟩).2
        have hsub : (⟨(ef (f₁ i.1) ⟨i, rfl⟩).1, hq⟩ : {j : {j // j ∈ s₂} // f₂ j.1 = f₁ i.1}) =
            ef (f₁ i.1) ⟨i, rfl⟩ := rfl
        have hback : ((ef (f₁ i.1)).symm ⟨(ef (f₁ i.1) ⟨i, rfl⟩).1, hq⟩) = ⟨i, rfl⟩ := by
          rw [hsub, Equiv.symm_apply_apply]
        have hcast : ∀ (q₁ q₂ : QYX) (hqe : q₁ = q₂) (y : {j // j ∈ s₂}) (hy1 : f₂ y.1 = q₁)
            (hy2 : f₂ y.1 = q₂), ((ef q₁).symm ⟨y, hy1⟩).1 = ((ef q₂).symm ⟨y, hy2⟩).1 := by
          rintro q _ rfl y _ _; rfl
        dsimp only
        rw [hcast _ (f₁ i.1) hq _ rfl hq, hback]
      right_inv := fun j => by
        have hq : f₁ ((ef (f₂ j.1)).symm ⟨j, rfl⟩).1.1 = f₂ j.1 :=
          ((ef (f₂ j.1)).symm ⟨j, rfl⟩).2
        have hcast : ∀ (q₁ q₂ : QYX) (hqe : q₁ = q₂) (x : {i // i ∈ s₁}) (hx1 : f₁ x.1 = q₁)
            (hx2 : f₁ x.1 = q₂), (ef q₁ ⟨x, hx1⟩).1 = (ef q₂ ⟨x, hx2⟩).1 := by
          rintro q _ rfl x _ _; rfl
        dsimp only
        rw [hcast _ (f₂ j.1) hq _ rfl hq]
        have hfwd : ef (f₂ j.1) ⟨((ef (f₂ j.1)).symm ⟨j, rfl⟩).1, hq⟩ = ⟨j, rfl⟩ :=
          Equiv.apply_symm_apply (ef (f₂ j.1)) ⟨j, rfl⟩
        rw [hfwd] },
    fun i => ((ef (f₁ i.1) ⟨i, rfl⟩).2).symm⟩

/-! ### Part 2: Rooted tree orientation, span-length polynomial, and graph reconstruction -/

section TreeBridge

variable {V : Type} (G : SimpleGraph V)

/-- The unique simple path from `u` to `v` in a tree `G`. -/
private noncomputable def treePath (hT : G.IsTree) (u v : V) : G.Walk u v :=
  (hT.existsUnique_path u v).choose

private lemma treePath_isPath (hT : G.IsTree) (u v : V) : (treePath G hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

private lemma treePath_unique (hT : G.IsTree) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p = treePath G hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

private lemma treePath_self (hT : G.IsTree) (u : V) : treePath G hT u u = SimpleGraph.Walk.nil :=
  (treePath_unique G hT SimpleGraph.Walk.IsPath.nil).symm

/-- Descendants of `v` in `(G, o)`: vertices whose unique path from `o` passes through `v`. -/
private noncomputable def below [Fintype V] (hT : G.IsTree) (o v : V) : Finset V :=
  by classical exact Finset.univ.filter (fun w => v ∈ (treePath G hT o w).support)

/-- Children of `v` in `(G, o)`: neighbors `c` of `v` whose path from `o` passes through `v`. -/
private noncomputable def children [Fintype V] (hT : G.IsTree) (o v : V) : Finset V :=
  by classical exact Finset.univ.filter (fun c => G.Adj v c ∧ v ∈ (treePath G hT o c).support)

private lemma mem_below_iff [Fintype V] (hT : G.IsTree) (o v w : V) :
    w ∈ below G hT o v ↔ v ∈ (treePath G hT o w).support := by
  classical simp [below]

private lemma mem_children_iff [Fintype V] (hT : G.IsTree) (o v c : V) :
    c ∈ children G hT o v ↔ G.Adj v c ∧ v ∈ (treePath G hT o c).support := by
  classical simp [children]

private lemma self_mem_below [Fintype V] (hT : G.IsTree) (o v : V) : v ∈ below G hT o v := by
  rw [mem_below_iff]
  exact SimpleGraph.Walk.end_mem_support _

private lemma below_root [Fintype V] (hT : G.IsTree) (o : V) : below G hT o o = Finset.univ := by
  ext w
  rw [mem_below_iff]
  simp [SimpleGraph.Walk.start_mem_support]

private lemma treePath_child_eq_concat [Fintype V] (hT : G.IsTree) (o v c : V)
    (hc : c ∈ children G hT o v) :
    treePath G hT o c = (treePath G hT o v).concat ((mem_children_iff G hT o v c).mp hc).1 := by
  obtain ⟨hadj, hv⟩ := (mem_children_iff G hT o v c).mp hc
  exact hT.isAcyclic.path_concat (treePath_isPath G hT o v) (treePath_isPath G hT o c) hadj hv

private lemma adj_child_dichotomy [Fintype V] (hT : G.IsTree) (o u v : V) (huv : G.Adj u v) :
    (v ∈ children G hT o u ∧ u ∉ children G hT o v) ∨
    (u ∈ children G hT o v ∧ v ∉ children G hT o u) := by
  by_cases hv : v ∈ (treePath G hT o u).support
  · right
    refine ⟨(mem_children_iff G hT o v u).mpr ⟨huv.symm, hv⟩, fun hcu => ?_⟩
    have hnot := hT.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
      (treePath_isPath G hT o u) (treePath_isPath G hT o v) huv hv
    exact hnot ((mem_children_iff G hT o u v).mp hcu).2
  · left
    have hu : u ∈ (treePath G hT o v).support :=
      hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (treePath_isPath G hT o v) (treePath_isPath G hT o u) huv.symm hv
    refine ⟨(mem_children_iff G hT o u v).mpr ⟨huv, hu⟩, fun hcv => hv ((mem_children_iff G hT o v u).mp hcv).2⟩

private lemma below_trans [Fintype V] [DecidableEq V] (hT : G.IsTree) (o u v w : V)
    (huv : v ∈ below G hT o u) (hvw : w ∈ below G hT o v) :
    w ∈ below G hT o u := by
  rw [mem_below_iff] at huv hvw ⊢
  have htake : (treePath G hT o w).takeUntil v hvw = treePath G hT o v :=
    treePath_unique G hT ((treePath_isPath G hT o w).takeUntil hvw)
  rw [← htake] at huv
  exact SimpleGraph.Walk.support_takeUntil_subset_support _ hvw huv

private lemma not_mem_below_child [Fintype V] (hT : G.IsTree) (o v c : V)
    (hc : c ∈ children G hT o v) :
    v ∉ below G hT o c := by
  rw [mem_below_iff]
  obtain ⟨hadj, hv⟩ := (mem_children_iff G hT o v c).mp hc
  exact hT.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
    (treePath_isPath G hT o c) (treePath_isPath G hT o v) hadj.symm hv

private lemma below_child_ssubset [Fintype V] [DecidableEq V] (hT : G.IsTree) (o v c : V)
    (hc : c ∈ children G hT o v) :
    below G hT o c ⊂ below G hT o v := by
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨v, self_mem_below G hT o v, not_mem_below_child G hT o v c hc⟩
  · intro w hw
    exact below_trans G hT o v c w ((mem_below_iff G hT o v c).mpr
      ((mem_children_iff G hT o v c).mp hc).2) hw

private lemma card_below_child_lt [Fintype V] [DecidableEq V] (hT : G.IsTree) (o v c : V)
    (hc : c ∈ children G hT o v) :
    (below G hT o c).card < (below G hT o v).card :=
  Finset.card_lt_card (below_child_ssubset G hT o v c hc)

/-- If `w ∈ below o v` and `w ≠ v`, there is a unique child `c ∈ children o v` with `w ∈ below o c`. -/
private lemma existsUnique_child_of_mem_below [Fintype V] [DecidableEq V] (hT : G.IsTree) (o v w : V)
    (hw : w ∈ below G hT o v) (hne : w ≠ v) :
    ∃! c, c ∈ children G hT o v ∧ w ∈ below G hT o c := by
  rw [mem_below_iff] at hw
  let q := (treePath G hT o w).dropUntil v hw
  have hq_path : q.IsPath := (treePath_isPath G hT o w).dropUntil hw
  have hspec : ((treePath G hT o w).takeUntil v hw).append q = treePath G hT o w :=
    SimpleGraph.Walk.take_spec _ hw
  cases hq : q with
  | nil => exact absurd rfl hne
  | @cons _ c _ hadj rest =>
    have hc_supp_q : c ∈ q.support := by rw [hq]; simp
    have hc_supp : c ∈ (treePath G hT o w).support := by
      rw [← hspec]
      exact SimpleGraph.Walk.support_subset_support_append_right _ _ hc_supp_q
    have hc_child : c ∈ children G hT o v := by
      rw [mem_children_iff]
      refine ⟨hadj, ?_⟩
      have htake_c : (treePath G hT o w).takeUntil c hc_supp = treePath G hT o c :=
        treePath_unique G hT ((treePath_isPath G hT o w).takeUntil hc_supp)
      have htake_v : (treePath G hT o w).takeUntil v hw = treePath G hT o v :=
        treePath_unique G hT ((treePath_isPath G hT o w).takeUntil hw)
      have hconcat : ((treePath G hT o w).takeUntil v hw).concat hadj =
          (treePath G hT o w).takeUntil c hc_supp := by
        have hv_notin : c ∉ ((treePath G hT o w).takeUntil v hw).support := by
          rw [htake_v]
          intro hcv
          rcases adj_child_dichotomy G hT o v c hadj with ⟨hvc, _⟩ | ⟨hcv', _⟩
          · exact not_mem_below_child G hT o v c hvc (by rwa [mem_below_iff])
          · have hp_eq := treePath_child_eq_concat G hT o c v hcv'
            have h1 : (treePath G hT o w).support.Nodup := (treePath_isPath G hT o w).support_nodup
            rw [← hspec, htake_v, hp_eq, hq] at h1
            simp only [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_concat,
              SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_append] at h1
            exact h1.2.2 c (by simp) c (by simp) rfl
        have hpath_cat : (((treePath G hT o w).takeUntil v hw).concat hadj).IsPath :=
          ((treePath_isPath G hT o w).takeUntil hw).concat hv_notin hadj
        rw [htake_c]
        exact treePath_unique G hT hpath_cat
      rw [← htake_c, ← hconcat]
      exact SimpleGraph.Walk.support_subset_support_concat _ _ (SimpleGraph.Walk.end_mem_support _)
    refine ⟨c, ⟨hc_child, (mem_below_iff G hT o c w).mpr hc_supp⟩, ?_⟩
    rintro c' ⟨hc'_child, hw'⟩
    have hc'_supp : c' ∈ (treePath G hT o w).support := (mem_below_iff G hT o c' w).mp hw'
    have hc'_in_q : c' ∈ q.support := by
      have hmem_app : c' ∈ ((treePath G hT o w).takeUntil v hw).support ∨ c' ∈ q.support.tail := by
        rw [← hspec, SimpleGraph.Walk.support_append, List.mem_append] at hc'_supp
        exact hc'_supp
      rcases hmem_app with hl | hr
      · exfalso
        have htake_v : (treePath G hT o w).takeUntil v hw = treePath G hT o v :=
          treePath_unique G hT ((treePath_isPath G hT o w).takeUntil hw)
        rw [htake_v] at hl
        exact not_mem_below_child G hT o v c' hc'_child ((mem_below_iff G hT o c' v).mpr hl)
      · exact List.mem_of_mem_tail hr
    have hsnd := hT.isAcyclic.eq_snd_of_adj_start hq_path
      ((mem_children_iff G hT o v c').mp hc'_child).1 hc'_in_q
    rw [hq] at hsnd
    simpa using hsnd

private lemma disjoint_below_children [Fintype V] [DecidableEq V] (hT : G.IsTree) (o v c₁ c₂ : V)
    (hc₁ : c₁ ∈ children G hT o v) (hc₂ : c₂ ∈ children G hT o v) (hne : c₁ ≠ c₂) :
    Disjoint (below G hT o c₁) (below G hT o c₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  have hwv : w ∈ below G hT o v := (below_child_ssubset G hT o v c₁ hc₁).subset hw₁
  have hwne : w ≠ v := fun h => not_mem_below_child G hT o v c₁ hc₁ (h ▸ hw₁)
  obtain ⟨c, _, huniq⟩ := existsUnique_child_of_mem_below G hT o v w hwv hwne
  exact hne ((huniq c₁ ⟨hc₁, hw₁⟩).trans (huniq c₂ ⟨hc₂, hw₂⟩).symm)

private lemma below_eq_insert_biUnion [Fintype V] [DecidableEq V] (hT : G.IsTree) (o v : V) :
    below G hT o v = insert v ((children G hT o v).biUnion (below G hT o)) := by
  ext w
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · intro hw
    by_cases h : w = v
    · exact Or.inl h
    · right
      obtain ⟨c, ⟨hc, hwc⟩, _⟩ := existsUnique_child_of_mem_below G hT o v w hw h
      exact ⟨c, hc, hwc⟩
  · rintro (h | ⟨c, hc, hwc⟩)
    · rw [h]; exact self_mem_below G hT o v
    · exact (below_child_ssubset G hT o v c hc).subset hwc

/-- Every non-root vertex has a unique parent `p` such that `v ∈ children o p`. -/
private lemma existsUnique_parent [Fintype V] (hT : G.IsTree) (o v : V) (hne : v ≠ o) :
    ∃! p, v ∈ children G hT o p := by
  cases hr : (treePath G hT o v).reverse with
  | nil => exact absurd rfl hne.symm
  | @cons _ u _ hadj rest =>
    have hu_supp : u ∈ (treePath G hT o v).support := by
      have : u ∈ (treePath G hT o v).reverse.support := by rw [hr]; simp
      simpa using this
    have hv_child : v ∈ children G hT o u :=
      (mem_children_iff G hT o u v).mpr ⟨hadj.symm, hu_supp⟩
    refine ⟨u, hv_child, fun u' hu' => ?_⟩
    have h1 := hT.isAcyclic.eq_penultimate_of_adj_end (treePath_isPath G hT o v)
      ((mem_children_iff G hT o u' v).mp hu').1.symm ((mem_children_iff G hT o u' v).mp hu').2
    have h2 := hT.isAcyclic.eq_penultimate_of_adj_end (treePath_isPath G hT o v)
      hadj hu_supp
    exact h1.trans h2.symm

/-- For a non-root vertex `v`, `degree v = (children o v).card + 1`. -/
private lemma degree_eq_card_children_add_one [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hT : G.IsTree) (o v : V) (hne : v ≠ o) :
    G.degree v = (children G hT o v).card + 1 := by
  obtain ⟨p, hp_child, hp_uniq⟩ := existsUnique_parent G hT o v hne
  have hnb : G.neighborFinset v = insert p (children G hT o v) := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert]
    constructor
    · intro huv
      rcases adj_child_dichotomy G hT o v u huv with ⟨hcu, _⟩ | ⟨hcv, _⟩
      · exact Or.inr hcu
      · exact Or.inl (hp_uniq u hcv)
    · rintro (h | hcu)
      · rw [h]; exact ((mem_children_iff G hT o p v).mp hp_child).1.symm
      · exact ((mem_children_iff G hT o v u).mp hcu).1
  have hp_notin : p ∉ children G hT o v := by
    intro hp2
    rcases adj_child_dichotomy G hT o p v ((mem_children_iff G hT o p v).mp hp_child).1 with
      ⟨_, hnp⟩ | ⟨_, hnv⟩
    · exact hnp hp2
    · exact hnv hp_child
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hp_notin]

/-- For the root `o`, `degree o = (children o o).card`. -/
private lemma degree_root_eq_card_children [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) (o : V) :
    G.degree o = (children G hT o o).card := by
  have hnb : G.neighborFinset o = children G hT o o := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, mem_children_iff,
      SimpleGraph.Walk.start_mem_support, and_true]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb]

/-- Edge membership characterization for `smallestSubtree G (insert o S)`. -/
private lemma edge_mem_smallestSubtree_iff [Fintype V] [DecidableEq V] (hT : G.IsTree) (o v c : V)
    (hc : c ∈ children G hT o v) (S : Set V) :
    s(v, c) ∈ (smallestSubtree G (insert o S)).edgeSet ↔
      ∃ x ∈ S, x ∈ below G hT o c := by
  have hadj : G.Adj v c := ((mem_children_iff G hT o v c).mp hc).1
  constructor
  · intro hedge
    by_contra hno
    push Not at hno
    let U : Set V := {w : V | w ∉ below G hT o c}
    let H : G.Subgraph := (⊤ : G.Subgraph).induce U
    have ho_mem : o ∈ H.verts := by
      change o ∉ below G hT o c
      rw [mem_below_iff, treePath_self]
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
      intro hoc
      have hv_in := ((mem_children_iff G hT o v c).mp hc).2
      rw [← hoc, treePath_self] at hv_in
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv_in
      exact hadj.ne hv_in
    have hS_sub : insert o S ⊆ H.verts := by
      intro x hx
      rcases hx with rfl | hxS
      · exact ho_mem
      · exact hno x hxS
    have hH_conn : H.Connected := by
      refine ⟨@SimpleGraph.Connected.mk _ H.coe ?_ ⟨⟨o, ho_mem⟩⟩⟩
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      have hreach_o : ∀ u (hu : u ∈ H.verts), H.coe.Reachable ⟨o, ho_mem⟩ ⟨u, hu⟩ := by
        intro u hu
        have hall : ∀ z ∈ (treePath G hT o u).support, z ∈ U := by
          intro z hz hzc
          exact hu (below_trans G hT o c z u hzc ((mem_below_iff G hT o z u).mpr hz))
        have hlift : ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ U) (hb : b ∈ U),
            (∀ z ∈ p.support, z ∈ U) → H.coe.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b p
          induction p with
          | nil => intro ha _ _; exact SimpleGraph.Reachable.refl _
          | @cons a d b hadj_ad rest ih =>
            intro ha hb hsupp
            have hdU : d ∈ U := hsupp d (by simp)
            have hstep : H.coe.Adj ⟨a, ha⟩ ⟨d, hdU⟩ := ⟨ha, hdU, hadj_ad⟩
            exact hstep.reachable.trans (ih hdU hb (fun z hz => hsupp z (by simp [hz])))
        exact hlift (treePath G hT o u) ho_mem hu hall
      exact (hreach_o x hx).symm.trans (hreach_o y hy)
    have hle : smallestSubtree G (insert o S) ≤ H :=
      sInf_le ⟨hS_sub, hH_conn⟩
    have hinH : s(v, c) ∈ H.edgeSet := (SimpleGraph.Subgraph.edgeSet_mono hle) hedge
    have hc_vert : c ∈ H.verts := H.edge_vert (SimpleGraph.Subgraph.mem_edgeSet.mp hinH).symm
    exact hc_vert (self_mem_below G hT o c)
  · rintro ⟨x, hxS, hxc⟩
    have hall : ∀ H ∈ {H : G.Subgraph | insert o S ⊆ H.verts ∧ H.Connected}, s(v, c) ∈ H.edgeSet := by
      rintro H ⟨hsub, hconn⟩
      have hoH : o ∈ H.verts := hsub (Set.mem_insert o S)
      have hxH : x ∈ H.verts := hsub (Set.mem_insert_of_mem o hxS)
      obtain ⟨wH⟩ := hconn.1 ⟨o, hoH⟩ ⟨x, hxH⟩
      let pH := wH.toPath
      let pG : G.Walk (H.hom ⟨o, hoH⟩) (H.hom ⟨x, hxH⟩) := pH.1.map H.hom
      have hpG_path : pG.IsPath :=
        SimpleGraph.Walk.IsPath.mk' (by
          rw [SimpleGraph.Walk.support_map]
          exact pH.2.support_nodup.map Subtype.val_injective)
      have hpG_eq : pG = treePath G hT o x := treePath_unique G hT hpG_path
      have hc_supp : c ∈ (treePath G hT o x).support := (mem_below_iff G hT o c x).mp hxc
      have htake : (treePath G hT o x).takeUntil c hc_supp = treePath G hT o c :=
        treePath_unique G hT ((treePath_isPath G hT o x).takeUntil hc_supp)
      have hcat := treePath_child_eq_concat G hT o v c hc
      have hsvc_edges : s(v, c) ∈ (treePath G hT o x).edges := by
        have h1 : s(v, c) ∈ (treePath G hT o c).edges := by
          simp [hcat, SimpleGraph.Walk.edges_concat]
        rw [← htake] at h1
        have hspec := SimpleGraph.Walk.take_spec (treePath G hT o x) hc_supp
        rw [← hspec, SimpleGraph.Walk.edges_append]
        exact List.mem_append_left _ h1
      rw [← hpG_eq] at hsvc_edges
      have hmap_edges : ∀ {a b : H.verts} (q : H.coe.Walk a b),
          ∀ e ∈ (q.map H.hom).edges, e ∈ H.edgeSet := by
        intro a b q
        induction q with
        | nil => intro e he; simp at he
        | @cons a d b hadj_ad rest ih =>
          intro e he
          simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | hrest
          · exact SimpleGraph.Subgraph.mem_edgeSet.mpr hadj_ad
          · exact ih e hrest
      exact hmap_edges pH.1 s(v, c) hsvc_edges
    have hmem_sInf : (smallestSubtree G (insert o S)).Adj v c := by
      unfold smallestSubtree
      rw [SimpleGraph.Subgraph.sInf_adj]
      exact ⟨fun H hH => SimpleGraph.Subgraph.mem_edgeSet.mp (hall H hH), hadj⟩
    exact SimpleGraph.Subgraph.mem_edgeSet.mpr hmem_sInf

/-- Parent of a non-root vertex `u ≠ o` in a rooted tree `(G, o)`. -/
private noncomputable def parent [Fintype V] (hT : G.IsTree) (o u : V) (hu : u ≠ o) : V :=
  (existsUnique_parent G hT o u hu).choose

private lemma mem_children_parent [Fintype V] (hT : G.IsTree) (o u : V) (hu : u ≠ o) :
    u ∈ children G hT o (parent G hT o u hu) :=
  (existsUnique_parent G hT o u hu).choose_spec.1

private lemma parent_eq_of_mem_children [Fintype V] (hT : G.IsTree) (o v u : V) (hu : u ≠ o)
    (h : u ∈ children G hT o v) : parent G hT o u hu = v :=
  ((existsUnique_parent G hT o u hu).choose_spec.2 v h).symm

private lemma ne_root_of_mem_children [Fintype V] (hT : G.IsTree) (o v c : V)
    (hc : c ∈ children G hT o v) : c ≠ o := by
  intro hoc
  have hadj := ((mem_children_iff G hT o v c).mp hc).1
  have hv_in := ((mem_children_iff G hT o v c).mp hc).2
  rw [hoc, treePath_self] at hv_in
  simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv_in
  exact hadj.ne (hv_in.trans hoc.symm)

private lemma ne_root_of_mem_below_erase [Fintype V] [DecidableEq V] (hT : G.IsTree) (o v u : V)
    (hu : u ∈ (below G hT o v).erase v) : u ≠ o := by
  intro huo
  have hmem := Finset.mem_of_mem_erase hu
  have hne := Finset.ne_of_mem_erase hu
  rw [huo, mem_below_iff, treePath_self] at hmem
  simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
  exact hne (huo.trans hmem.symm)

/-- Natural-number edge weight extracted from `ℓ` under integrality hypothesis. -/
private noncomputable def edgeLen (ℓ : Sym2 V → ℝ)
    (hInt : ∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ)) (u v : V) : ℕ :=
  by classical exact if h : G.Adj u v then (hInt s(u, v) h).choose else 0

private lemma edgeLen_cast (ℓ : Sym2 V → ℝ)
    (hInt : ∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ)) {u v : V} (h : G.Adj u v) :
    (edgeLen G ℓ hInt u v : ℝ) = ℓ s(u, v) := by
  classical
  unfold edgeLen
  rw [dif_pos h]
  exact (hInt s(u, v) h).choose_spec.symm

private lemma edgeLen_pos (ℓ : Sym2 V → ℝ)
    (hpos : ∀ e ∈ G.edgeSet, 0 < ℓ e)
    (hInt : ∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ)) {u v : V} (h : G.Adj u v) :
    0 < edgeLen G ℓ hInt u v := by
  have hreal : (0 : ℝ) < (edgeLen G ℓ hInt u v : ℝ) := by
    rw [edgeLen_cast G ℓ hInt h]
    exact hpos s(u, v) h
  exact_mod_cast hreal

/-- Leaves of `G` lying inside `below G hT o v`. -/
private noncomputable def leavesIn [Fintype V] [DecidableRel G.Adj] (hT : G.IsTree) (o v : V) :
    Finset V :=
  (below G hT o v).filter (fun w => G.degree w = 1)

/-- Convert the subtree rooted at `v` into an inductive `WTree`. -/
private noncomputable def subWTree [Fintype V] [DecidableEq V] (hT : G.IsTree)
    (ℓ : Sym2 V → ℝ) (hInt : ∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ)) (o v : V) : WTree :=
  if (children G hT o v).Nonempty then
    WTree.node ((children G hT o v).toList.attach.map fun ⟨c, hc⟩ =>
      have hc' : c ∈ children G hT o v := Finset.mem_toList.mp hc
      have _ : (below G hT o c).card < (below G hT o v).card := card_below_child_lt G hT o v c hc'
      (edgeLen G ℓ hInt v c, subWTree hT ℓ hInt o c))
  else
    WTree.leaf
termination_by (below G hT o v).card

private lemma subWTree_eq_leaf [Fintype V] [DecidableEq V] (hT : G.IsTree)
    (ℓ : Sym2 V → ℝ) (hInt : ∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ)) (o v : V)
    (h : children G hT o v = ∅) :
    subWTree G hT ℓ hInt o v = WTree.leaf := by
  rw [subWTree, if_neg]
  simp [h]

private lemma subWTree_poly_of_nonempty [Fintype V] [DecidableEq V] (hT : G.IsTree)
    (ℓ : Sym2 V → ℝ) (hInt : ∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ)) (o v : V)
    (h : (children G hT o v).Nonempty) :
    (subWTree G hT ℓ hInt o v).poly =
      ∏ c ∈ children G hT o v, branchPoly (edgeLen G ℓ hInt v c) (subWTree G hT ℓ hInt o c) := by
  conv_lhs => rw [subWTree, if_pos h]
  rw [WTree.poly_node, List.map_map]
  have hmap : (((children G hT o v).toList.attach.map
      ((fun p : ℕ × WTree => branchPoly p.1 p.2) ∘ fun ⟨c, _⟩ =>
        (edgeLen G ℓ hInt v c, subWTree G hT ℓ hInt o c))).prod) =
      ((children G hT o v).toList.map (fun c =>
        branchPoly (edgeLen G ℓ hInt v c) (subWTree G hT ℓ hInt o c))).prod := by
    congr 1
    rw [List.map_attach_eq_pmap]
    simp [List.pmap_eq_map]
  rw [hmap, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma subWTree_WF [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (ℓ : Sym2 V → ℝ) (hRed : IsReducedTree G ℓ)
    (hInt : ∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ)) (o v : V) (hv : v ≠ o) :
    (subWTree G hRed.1 ℓ hInt o v).WF := by
  by_cases h : (children G hRed.1 o v).Nonempty
  · rw [subWTree, if_pos h, WTree.WF]
    have hdeg : G.degree v = (children G hRed.1 o v).card + 1 :=
      degree_eq_card_children_add_one G hRed.1 o v hv
    have hne2 : G.degree v ≠ 2 := hRed.2.2.1 v
    have hcard_ge2 : 2 ≤ (children G hRed.1 o v).card := by
      have hpos : 0 < (children G hRed.1 o v).card := Finset.card_pos.mpr h
      omega
    refine ⟨by simpa using hcard_ge2, fun p hp => ?_⟩
    obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hp
    have hc' : c ∈ children G hRed.1 o v := Finset.mem_toList.mp hc
    have hadj : G.Adj v c := ((mem_children_iff G hRed.1 o v c).mp hc').1
    have hlt : (below G hRed.1 o c).card < (below G hRed.1 o v).card :=
      card_below_child_lt G hRed.1 o v c hc'
    exact ⟨edgeLen_pos G ℓ hRed.2.2.2 hInt hadj,
      subWTree_WF ℓ hRed hInt o c (ne_root_of_mem_children G hRed.1 o v c hc')⟩
  · rw [subWTree, if_neg h, WTree.WF]
    trivial
termination_by (below G hRed.1 o v).card

/-- Natural-number span length of a leaf subset `A` within the subtree below `v`. -/
private noncomputable def subSpan [Fintype V] [DecidableEq V] (hT : G.IsTree)
    (ℓ : Sym2 V → ℝ) (hInt : ∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ)) (o v : V)
    (A : Finset V) : ℕ :=
  by classical exact
    ∑ u ∈ ((below G hT o v).erase v).attach,
      if (A ∩ below G hT o u.1).Nonempty then
        edgeLen G ℓ hInt (parent G hT o u.1 (ne_root_of_mem_below_erase G hT o v u.1 u.2)) u.1
      else 0

private lemma subSpan_empty [Fintype V] [DecidableEq V] (hT : G.IsTree)
    (ℓ : Sym2 V → ℝ) (hInt : ∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ)) (o v : V) :
    subSpan G hT ℓ hInt o v ∅ = 0 := by
  classical simp [subSpan]

/-- Exact additive decomposition of `subSpan v A` across children of `v`. -/
private lemma subSpan_eq_sum_children [Fintype V] [DecidableEq V] (hT : G.IsTree)
    (ℓ : Sym2 V → ℝ) (hInt : ∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ)) (o v : V)
    (A : Finset V) :
    subSpan G hT ℓ hInt o v A =
      ∑ c ∈ children G hT o v,
        if (A ∩ below G hT o c).Nonempty then
          edgeLen G ℓ hInt v c + subSpan G hT ℓ hInt o c (A ∩ below G hT o c)
        else 0 := by
  classical
  -- Rewrite subSpan using unattached sum via Finset.sum_attach with a total function
  let f : V → ℕ := fun u =>
    if hu : u ≠ o then
      if (A ∩ below G hT o u).Nonempty then edgeLen G ℓ hInt (parent G hT o u hu) u else 0
    else 0
  have hsub_eq : ∀ w, subSpan G hT ℓ hInt o w A = ∑ u ∈ (below G hT o w).erase w, f u := by
    intro w
    unfold subSpan
    have : (∑ u ∈ ((below G hT o w).erase w).attach,
        if (A ∩ below G hT o u.1).Nonempty then
          edgeLen G ℓ hInt (parent G hT o u.1 (ne_root_of_mem_below_erase G hT o w u.1 u.2)) u.1
        else 0) =
      ∑ u ∈ ((below G hT o w).erase w).attach, f u.1 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [f, ne_root_of_mem_below_erase G hT o w u.1 u.2]
    rw [this, Finset.sum_attach]
  have hsub_inter : ∀ c ∈ children G hT o v,
      subSpan G hT ℓ hInt o c (A ∩ below G hT o c) = ∑ u ∈ (below G hT o c).erase c, f u := by
    intro c hc
    unfold subSpan
    have : (∑ u ∈ ((below G hT o c).erase c).attach,
        if ((A ∩ below G hT o c) ∩ below G hT o u.1).Nonempty then
          edgeLen G ℓ hInt (parent G hT o u.1 (ne_root_of_mem_below_erase G hT o c u.1 u.2)) u.1
        else 0) =
      ∑ u ∈ ((below G hT o c).erase c).attach, f u.1 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hu_sub : below G hT o u.1 ⊆ below G hT o c := fun w hw =>
        below_trans G hT o c u.1 w (Finset.mem_of_mem_erase u.2) hw
      have hinter : (A ∩ below G hT o c) ∩ below G hT o u.1 = A ∩ below G hT o u.1 := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hu_sub]
      simp [f, ne_root_of_mem_below_erase G hT o c u.1 u.2, hinter]
    rw [this, Finset.sum_attach]
  rw [hsub_eq v]
  have herase : (below G hT o v).erase v = (children G hT o v).biUnion (below G hT o) := by
    rw [below_eq_insert_biUnion G hT o v, Finset.erase_insert]
    simp only [Finset.mem_biUnion, not_exists, not_and]
    exact fun c hc => not_mem_below_child G hT o v c hc
  rw [herase, Finset.sum_biUnion (fun c₁ hc₁ c₂ hc₂ hne =>
    disjoint_below_children G hT o v c₁ c₂ hc₁ hc₂ hne)]
  refine Finset.sum_congr rfl fun c hc => ?_
  by_cases hne : (A ∩ below G hT o c).Nonempty
  · rw [if_pos hne, hsub_inter c hc]
    rw [← Finset.add_sum_erase _ _ (self_mem_below G hT o c)]
    congr 1
    have hc_ne : c ≠ o := ne_root_of_mem_children G hT o v c hc
    simp only [f, dif_pos hc_ne, if_pos hne, parent_eq_of_mem_children G hT o v c hc_ne hc]
  · rw [if_neg hne]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hu_sub : below G hT o u ⊆ below G hT o c := fun w hw => below_trans G hT o c u w hu hw
    have hno : ¬ (A ∩ below G hT o u).Nonempty := fun ⟨w, hw⟩ =>
      hne ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hu_sub (Finset.mem_inter.mp hw).2⟩⟩
    simp [f, hno]

/-- At the root `o`, `subSpan o` equals `spanLength` cast to `ℝ`. -/
private lemma subSpan_root_eq_spanLength [Fintype V] [DecidableEq V] (hT : G.IsTree)
    (ℓ : Sym2 V → ℝ) (hInt : ∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ)) (o : V)
    (A : Finset V) :
    (subSpan G hT ℓ hInt o o A : ℝ) = spanLength G ℓ (insert o (A : Set V)) := by
  classical
  unfold spanLength subSpan
  have hfin : ((smallestSubtree G (insert o (A : Set V))).edgeSet).Finite := Set.toFinite _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Nat.cast_sum]
  -- Filter Finset.univ.erase o to vertices u whose parent edge lies in smallestSubtree
  have herase : (below G hT o o).erase o = Finset.univ.erase o := by rw [below_root]
  -- Biject {u ∈ (below o o).erase o | (A ∩ below o u).Nonempty} with hfin.toFinset
  simp_rw [Nat.cast_ite, Nat.cast_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun u _ =>
    s(parent G hT o u.1 (ne_root_of_mem_below_erase G hT o o u.1 u.2), u.1)) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hu
    rw [Set.Finite.mem_toFinset]
    have hpc := mem_children_parent G hT o u.1 (ne_root_of_mem_below_erase G hT o o u.1 u.2)
    rw [edge_mem_smallestSubtree_iff G hT o _ u.1 hpc (A : Set V)]
    obtain ⟨x, hx⟩ := hu
    exact ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
  · intro u₁ _ u₂ _ heq
    have hpc1 := mem_children_parent G hT o u₁.1 (ne_root_of_mem_below_erase G hT o o u₁.1 u₁.2)
    have hpc2 := mem_children_parent G hT o u₂.1 (ne_root_of_mem_below_erase G hT o o u₂.1 u₂.2)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h2
    · exfalso
      have hadj1 := ((mem_children_iff G hT o _ u₁.1).mp hpc1).1
      rcases adj_child_dichotomy G hT o _ u₁.1 hadj1 with ⟨_, hno⟩ | ⟨_, hno⟩
      · exact hno (h1 ▸ h2 ▸ hpc2)
      · exact hno hpc1
  · intro e he
    rw [Set.Finite.mem_toFinset] at he
    have heG : e ∈ G.edgeSet := (SimpleGraph.Subgraph.edgeSet_mono le_top) he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := heG
      rcases adj_child_dichotomy G hT o a b hab with ⟨hbc, _⟩ | ⟨hac, _⟩
      · have hb_ne : b ≠ o := ne_root_of_mem_children G hT o a b hbc
        have hb_mem : b ∈ (below G hT o o).erase o := by
          rw [herase]; exact Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_univ _⟩
        have hpar : parent G hT o b (ne_root_of_mem_below_erase G hT o o b hb_mem) = a :=
          parent_eq_of_mem_children G hT o a b hb_ne hbc
        refine ⟨⟨b, hb_mem⟩, ?_, by rw [hpar]⟩
        simp only [Finset.mem_filter, Finset.mem_attach, true_and]
        obtain ⟨x, hxA, hxb⟩ := (edge_mem_smallestSubtree_iff G hT o a b hbc (A : Set V)).mp he
        exact ⟨x, Finset.mem_inter.mpr ⟨hxA, hxb⟩⟩
      · have ha_ne : a ≠ o := ne_root_of_mem_children G hT o b a hac
        have ha_mem : a ∈ (below G hT o o).erase o := by
          rw [herase]; exact Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ _⟩
        have hpar : parent G hT o a (ne_root_of_mem_below_erase G hT o o a ha_mem) = b :=
          parent_eq_of_mem_children G hT o b a ha_ne hac
        refine ⟨⟨a, ha_mem⟩, ?_, by rw [hpar, Sym2.eq_swap]⟩
        simp only [Finset.mem_filter, Finset.mem_attach, true_and]
        have he' : s(b, a) ∈ (smallestSubtree G (insert o (A : Set V))).edgeSet := by
          rwa [Sym2.eq_swap]
        obtain ⟨x, hxA, hxa⟩ := (edge_mem_smallestSubtree_iff G hT o b a hac (A : Set V)).mp he'
        exact ⟨x, Finset.mem_inter.mpr ⟨hxA, hxa⟩⟩
  · intro u _
    have hpc := mem_children_parent G hT o u.1 (ne_root_of_mem_below_erase G hT o o u.1 u.2)
    exact edgeLen_cast G ℓ hInt ((mem_children_iff G hT o _ u.1).mp hpc).1

/-- Distributivity of a product of powerset sums over a disjoint `biUnion`. -/
private lemma prod_powerset_sum_eq_sum_biUnion {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (S : Finset ι) (L : ι → Finset α) (g : ι → Finset α → QYX)
    (hdisj : ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → Disjoint (L c₁) (L c₂)) :
    ∏ c ∈ S, (∑ B ∈ (L c).powerset, g c B) =
      ∑ A ∈ (S.biUnion L).powerset, ∏ c ∈ S, g c (A ∩ L c) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert c S hc ih =>
    rw [Finset.prod_insert hc, ih (fun c₁ h₁ c₂ h₂ hne =>
      hdisj c₁ (Finset.mem_insert_of_mem h₁) c₂ (Finset.mem_insert_of_mem h₂) hne)]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hdisj_c : Disjoint (L c) (S.biUnion L) := by
      rw [Finset.disjoint_left]
      intro x hxc hxS
      obtain ⟨d, hd, hxd⟩ := Finset.mem_biUnion.mp hxS
      exact Finset.disjoint_left.mp
        (hdisj c (Finset.mem_insert_self _ _) d (Finset.mem_insert_of_mem hd) (fun h => hc (h ▸ hd)))
        hxc hxd
    refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · rintro ⟨B, A'⟩ hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      rw [Finset.mem_powerset, Finset.biUnion_insert]
      exact Finset.union_subset_union hp.1 hp.2
    · rintro ⟨B₁, A₁⟩ hp₁ ⟨B₂, A₂⟩ hp₂ heq
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp₁ hp₂
      have hB : B₁ = B₂ := by
        have h1 : (B₁ ∪ A₁) ∩ L c = B₁ := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp₁.1,
            Finset.disjoint_iff_inter_eq_empty.mp (hdisj_c.symm.mono_left hp₁.2), Finset.union_empty]
        have h2 : (B₂ ∪ A₂) ∩ L c = B₂ := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp₂.1,
            Finset.disjoint_iff_inter_eq_empty.mp (hdisj_c.symm.mono_left hp₂.2), Finset.union_empty]
        rw [← h1, ← h2, heq]
      have hA : A₁ = A₂ := by
        have h1 : (B₁ ∪ A₁) ∩ S.biUnion L = A₁ := by
          rw [Finset.union_inter_distrib_right,
            Finset.disjoint_iff_inter_eq_empty.mp (hdisj_c.mono_left hp₁.1),
            Finset.inter_eq_left.mpr hp₁.2, Finset.empty_union]
        have h2 : (B₂ ∪ A₂) ∩ S.biUnion L = A₂ := by
          rw [Finset.union_inter_distrib_right,
            Finset.disjoint_iff_inter_eq_empty.mp (hdisj_c.mono_left hp₂.1),
            Finset.inter_eq_left.mpr hp₂.2, Finset.empty_union]
        rw [← h1, ← h2, heq]
      exact Prod.ext hB hA
    · intro A hA
      rw [Finset.mem_powerset, Finset.biUnion_insert] at hA
      refine ⟨(A ∩ L c, A ∩ S.biUnion L), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
        exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
      · rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hA]
    · rintro ⟨B, A'⟩ hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      rw [Finset.prod_insert hc]
      have hBc : (B ∪ A') ∩ L c = B := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj_c.symm.mono_left hp.2), Finset.union_empty]
      rw [hBc]
      congr 1
      refine Finset.prod_congr rfl fun d hd => ?_
      have hdisj_d : Disjoint B (L d) :=
        (hdisj c (Finset.mem_insert_self _ _) d (Finset.mem_insert_of_mem hd)
          (fun h => hc (h ▸ hd))).mono_left hp.1
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj_d,
        Finset.empty_union]

/-- Exact formula for the generating polynomial of a subtree `v ≠ o`. -/
private lemma subWTree_poly_eq_sum [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (ℓ : Sym2 V → ℝ) (hRed : IsReducedTree G ℓ)
    (hInt : ∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ)) (o v : V) (hv : v ≠ o) :
    (subWTree G hRed.1 ℓ hInt o v).poly =
      ∑ A ∈ (leavesIn G hRed.1 o v).powerset,
        X ^ A.card * C (Y ^ subSpan G hRed.1 ℓ hInt o v A) := by
  by_cases hch : (children G hRed.1 o v).Nonempty
  · rw [subWTree_poly_of_nonempty G hRed.1 ℓ hInt o v hch]
    have hdeg_ge : 2 ≤ G.degree v := by
      have h1 := degree_eq_card_children_add_one G hRed.1 o v hv
      have hpos : 0 < (children G hRed.1 o v).card := Finset.card_pos.mpr hch
      omega
    have hleaves_eq : leavesIn G hRed.1 o v = (children G hRed.1 o v).biUnion (leavesIn G hRed.1 o) := by
      ext w
      simp only [leavesIn, Finset.mem_filter, Finset.mem_biUnion]
      rw [below_eq_insert_biUnion G hRed.1 o v, Finset.mem_insert, Finset.mem_biUnion]
      constructor
      · rintro ⟨rfl | ⟨c, hc, hwc⟩, hdw⟩
        · omega
        · exact ⟨c, hc, hwc, hdw⟩
      · rintro ⟨c, hc, hwc, hdw⟩
        exact ⟨Or.inr ⟨c, hc, hwc⟩, hdw⟩
    let g : V → Finset V → QYX := fun c B =>
      if B = ∅ then 1 else X ^ B.card * C (Y ^ (edgeLen G ℓ hInt v c + subSpan G hRed.1 ℓ hInt o c B))
    have hbr_eq : ∀ c ∈ children G hRed.1 o v,
        branchPoly (edgeLen G ℓ hInt v c) (subWTree G hRed.1 ℓ hInt o c) =
          ∑ B ∈ (leavesIn G hRed.1 o c).powerset, g c B := by
      intro c hc
      have hlt : (below G hRed.1 o c).card < (below G hRed.1 o v).card :=
        card_below_child_lt G hRed.1 o v c hc
      have ih := subWTree_poly_eq_sum ℓ hRed hInt o c (ne_root_of_mem_children G hRed.1 o v c hc)
      unfold branchPoly
      rw [ih]
      have h0mem : (∅ : Finset V) ∈ (leavesIn G hRed.1 o c).powerset := Finset.empty_mem_powerset _
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem]
      have hg0 : g c ∅ = 1 := by simp [g]
      have ht0 : X ^ (∅ : Finset V).card * C (Y ^ subSpan G hRed.1 ℓ hInt o c ∅) = 1 := by
        simp [subSpan_empty]
      rw [hg0, ht0, add_sub_cancel_left, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun B hB => ?_
      have hBne : B ≠ ∅ := Finset.ne_of_mem_erase hB
      simp only [g, if_neg hBne, pow_add, map_mul]
      ring
    rw [Finset.prod_congr rfl hbr_eq]
    rw [prod_powerset_sum_eq_sum_biUnion (children G hRed.1 o v) (leavesIn G hRed.1 o) g
      (fun c₁ h₁ c₂ h₂ hne => (disjoint_below_children G hRed.1 o v c₁ c₂ h₁ h₂ hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [← hleaves_eq]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.mem_powerset] at hA
    -- Match A ∩ leavesIn o c = A ∩ below o c (since A ⊆ leavesIn o v)
    have hinter_eq : ∀ c ∈ children G hRed.1 o v, A ∩ leavesIn G hRed.1 o c = A ∩ below G hRed.1 o c := by
      intro c _
      ext w
      simp only [Finset.mem_inter, leavesIn, Finset.mem_filter]
      exact ⟨fun ⟨hwA, hwc, _⟩ => ⟨hwA, hwc⟩,
        fun ⟨hwA, hwc⟩ => ⟨hwA, hwc, (Finset.mem_filter.mp (hA hwA)).2⟩⟩
    -- Card of A = ∑ c, (A ∩ leavesIn o c).card
    have hA_eq : A = (children G hRed.1 o v).biUnion (fun c => A ∩ leavesIn G hRed.1 o c) := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hwA
        have hwL := hA hwA
        rw [hleaves_eq, Finset.mem_biUnion] at hwL
        obtain ⟨c, hc, hwc⟩ := hwL
        exact ⟨c, hc, hwA, hwc⟩
      · rintro ⟨_, _, hwA, _⟩; exact hwA
    have hcard_sum : A.card = ∑ c ∈ children G hRed.1 o v, (A ∩ leavesIn G hRed.1 o c).card := by
      conv_lhs => rw [hA_eq]
      exact Finset.card_biUnion fun c₁ h₁ c₂ h₂ hne =>
        ((disjoint_below_children G hRed.1 o v c₁ c₂ h₁ h₂ hne).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)).mono
          Finset.inter_subset_right Finset.inter_subset_right
    rw [hcard_sum, ← Finset.prod_pow_eq_pow_sum, subSpan_eq_sum_children G hRed.1 ℓ hInt o v A,
      ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [hinter_eq c hc]
    by_cases hne : (A ∩ below G hRed.1 o c).Nonempty
    · have hne' : A ∩ below G hRed.1 o c ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
      simp [g, hne, hne']
    · have hem : A ∩ below G hRed.1 o c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [g, hem]
  · have hemp : children G hRed.1 o v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hch
    rw [subWTree_eq_leaf G hRed.1 ℓ hInt o v hemp, WTree.poly]
    have hbelow : below G hRed.1 o v = {v} := by
      rw [below_eq_insert_biUnion G hRed.1 o v, hemp]; simp
    have hdeg1 : G.degree v = 1 := by
      rw [degree_eq_card_children_add_one G hRed.1 o v hv, hemp]; simp
    have hleaves : leavesIn G hRed.1 o v = {v} := by
      ext w
      simp only [leavesIn, Finset.mem_filter, hbelow, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      exact hdeg1
    have hspan : ∀ A : Finset V, subSpan G hRed.1 ℓ hInt o v A = 0 := fun A => by
      rw [subSpan_eq_sum_children, hemp]; simp
    have hps : ({v} : Finset V).powerset = {∅, {v}} := by
      ext s
      simp [Finset.mem_powerset, Finset.subset_singleton_iff]
    rw [hleaves, hps, Finset.sum_pair (Finset.singleton_ne_empty v).symm]
    simp [hspan]
termination_by (below G hRed.1 o v).card

/-- Generating polynomial at the root `o` (accounting for whether `o` itself is a leaf). -/
private lemma root_sum_eq_prod [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (ℓ : Sym2 V → ℝ) (hRed : IsReducedTree G ℓ)
    (hInt : ∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ)) (o : V) :
    (∑ A ∈ (Finset.univ : Finset (Leaf G)).powerset,
        X ^ A.card * C (Y ^ subSpan G hRed.1 ℓ hInt o o (A.map ⟨Subtype.val, Subtype.val_injective⟩))) =
      (if G.degree o = 1 then (1 + X) else 1) *
        ∏ c ∈ children G hRed.1 o o,
          branchPoly (edgeLen G ℓ hInt o c) (subWTree G hRed.1 ℓ hInt o c) := by
  -- Biject powerset (univ : Finset (Leaf G)) with powerset (leavesIn o o)
  have hbij :
      (∑ A ∈ (Finset.univ : Finset (Leaf G)).powerset,
          X ^ A.card * C (Y ^ subSpan G hRed.1 ℓ hInt o o (A.map ⟨Subtype.val, Subtype.val_injective⟩))) =
      ∑ A ∈ (leavesIn G hRed.1 o o).powerset,
        X ^ A.card * C (Y ^ subSpan G hRed.1 ℓ hInt o o A) := by
    refine Finset.sum_bij (fun A _ => A.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_ ?_
    · intro A _
      rw [Finset.mem_powerset]
      intro w hw
      obtain ⟨⟨w, hdw⟩, _, rfl⟩ := Finset.mem_map.mp hw
      simp [leavesIn, below_root, hdw]
    · intro A₁ _ A₂ _ h
      ext ⟨w, hdw⟩
      have h' := Finset.ext_iff.mp h w
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h'
      constructor
      · intro h1
        obtain ⟨⟨w', _⟩, hw', heq⟩ := h'.mp ⟨⟨w, hdw⟩, h1, rfl⟩
        cases heq; exact hw'
      · intro h2
        obtain ⟨⟨w', _⟩, hw', heq⟩ := h'.mpr ⟨⟨w, hdw⟩, h2, rfl⟩
        cases heq; exact hw'
    · intro B hB
      rw [Finset.mem_powerset] at hB
      refine ⟨Finset.univ.filter (fun l : Leaf G => l.1 ∈ B), Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      ext w
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨w, _⟩, hwB, rfl⟩; exact hwB
      · intro hwB
        have hdw : G.degree w = 1 := (Finset.mem_filter.mp (hB hwB)).2
        exact ⟨⟨w, hdw⟩, hwB, rfl⟩
    · intro A _
      simp
  rw [hbij]
  let Lrest : Finset V := (children G hRed.1 o o).biUnion (leavesIn G hRed.1 o)
  have ho_notin : o ∉ Lrest := by
    simp only [Lrest, Finset.mem_biUnion, leavesIn, Finset.mem_filter, not_exists, not_and]
    intro c hc hoc _
    exact not_mem_below_child G hRed.1 o o c hc hoc
  have hprod_rest :
      ∏ c ∈ children G hRed.1 o o,
        branchPoly (edgeLen G ℓ hInt o c) (subWTree G hRed.1 ℓ hInt o c) =
      ∑ A ∈ Lrest.powerset, X ^ A.card * C (Y ^ subSpan G hRed.1 ℓ hInt o o A) := by
    let g : V → Finset V → QYX := fun c B =>
      if B = ∅ then 1 else X ^ B.card * C (Y ^ (edgeLen G ℓ hInt o c + subSpan G hRed.1 ℓ hInt o c B))
    have hbr_eq : ∀ c ∈ children G hRed.1 o o,
        branchPoly (edgeLen G ℓ hInt o c) (subWTree G hRed.1 ℓ hInt o c) =
          ∑ B ∈ (leavesIn G hRed.1 o c).powerset, g c B := by
      intro c hc
      unfold branchPoly
      rw [subWTree_poly_eq_sum G ℓ hRed hInt o c (ne_root_of_mem_children G hRed.1 o o c hc)]
      have h0mem : (∅ : Finset V) ∈ (leavesIn G hRed.1 o c).powerset := Finset.empty_mem_powerset _
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem]
      have hg0 : g c ∅ = 1 := by simp [g]
      have ht0 : X ^ (∅ : Finset V).card * C (Y ^ subSpan G hRed.1 ℓ hInt o c ∅) = 1 := by
        simp [subSpan_empty]
      rw [hg0, ht0, add_sub_cancel_left, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun B hB => ?_
      have hBne : B ≠ ∅ := Finset.ne_of_mem_erase hB
      simp only [g, if_neg hBne, pow_add, map_mul]
      ring
    rw [Finset.prod_congr rfl hbr_eq]
    rw [prod_powerset_sum_eq_sum_biUnion (children G hRed.1 o o) (leavesIn G hRed.1 o) g
      (fun c₁ h₁ c₂ h₂ hne => (disjoint_below_children G hRed.1 o o c₁ c₂ h₁ h₂ hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.mem_powerset] at hA
    have hinter_eq : ∀ c ∈ children G hRed.1 o o, A ∩ leavesIn G hRed.1 o c = A ∩ below G hRed.1 o c := by
      intro c _
      ext w
      simp only [Finset.mem_inter, leavesIn, Finset.mem_filter]
      refine ⟨fun ⟨hwA, hwc, _⟩ => ⟨hwA, hwc⟩, fun ⟨hwA, hwc⟩ => ⟨hwA, hwc, ?_⟩⟩
      have hwL := hA hwA
      simp only [Lrest, Finset.mem_biUnion, leavesIn, Finset.mem_filter] at hwL
      obtain ⟨_, _, _, hdw⟩ := hwL
      exact hdw
    have hA_eq : A = (children G hRed.1 o o).biUnion (fun c => A ∩ leavesIn G hRed.1 o c) := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hwA
        have hwL := hA hwA
        rw [Finset.mem_biUnion] at hwL
        obtain ⟨c, hc, hwc⟩ := hwL
        exact ⟨c, hc, hwA, hwc⟩
      · rintro ⟨_, _, hwA, _⟩; exact hwA
    have hcard_sum : A.card = ∑ c ∈ children G hRed.1 o o, (A ∩ leavesIn G hRed.1 o c).card := by
      conv_lhs => rw [hA_eq]
      exact Finset.card_biUnion fun c₁ h₁ c₂ h₂ hne =>
        ((disjoint_below_children G hRed.1 o o c₁ c₂ h₁ h₂ hne).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)).mono
          Finset.inter_subset_right Finset.inter_subset_right
    rw [hcard_sum, ← Finset.prod_pow_eq_pow_sum, subSpan_eq_sum_children G hRed.1 ℓ hInt o o A,
      ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [hinter_eq c hc]
    by_cases hne : (A ∩ below G hRed.1 o c).Nonempty
    · have hne' : A ∩ below G hRed.1 o c ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
      simp [g, hne, hne']
    · have hem : A ∩ below G hRed.1 o c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [g, hem]
  rw [hprod_rest]
  by_cases hdo : G.degree o = 1
  · rw [if_pos hdo]
    have hleaves_eq : leavesIn G hRed.1 o o = insert o Lrest := by
      ext w
      simp only [leavesIn, Finset.mem_filter, Finset.mem_insert, Lrest, Finset.mem_biUnion]
      rw [below_eq_insert_biUnion G hRed.1 o o, Finset.mem_insert, Finset.mem_biUnion]
      constructor
      · rintro ⟨rfl | ⟨c, hc, hwc⟩, hdw⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨c, hc, hwc, hdw⟩
      · rintro (rfl | ⟨c, hc, hwc, hdw⟩)
        · exact ⟨Or.inl rfl, hdo⟩
        · exact ⟨Or.inr ⟨c, hc, hwc⟩, hdw⟩
    rw [hleaves_eq, Finset.powerset_insert, Finset.sum_union]
    · conv_rhs => rw [add_mul, one_mul, Finset.mul_sum]
      rw [add_right_inj]
      rw [Finset.sum_image (fun A₁ h₁ A₂ h₂ heq => by
        rw [Finset.mem_coe, Finset.mem_powerset] at h₁ h₂
        have h1 : o ∉ A₁ := fun h => ho_notin (h₁ h)
        have h2 : o ∉ A₂ := fun h => ho_notin (h₂ h)
        ext x
        by_cases hx : x = o
        · subst hx; simp [h1, h2]
        · have := Finset.ext_iff.mp heq x
          simpa [hx] using this)]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [Finset.mem_powerset] at hA
      have hoA : o ∉ A := fun h => ho_notin (hA h)
      have hspan_ins : subSpan G hRed.1 ℓ hInt o o (insert o A) = subSpan G hRed.1 ℓ hInt o o A := by
        rw [subSpan_eq_sum_children, subSpan_eq_sum_children]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hoc : o ∉ below G hRed.1 o c := not_mem_below_child G hRed.1 o o c hc
        have hint : insert o A ∩ below G hRed.1 o c = A ∩ below G hRed.1 o c := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hxc⟩ => ⟨hx.resolve_left (fun h => hoc (h ▸ hxc)), hxc⟩,
            fun ⟨hx, hxc⟩ => ⟨Or.inr hx, hxc⟩⟩
        rw [hint]
      rw [Finset.card_insert_of_notMem hoA, hspan_ins, pow_succ]
      ring
    · rw [Finset.disjoint_left]
      intro A hA1 hA2
      rw [Finset.mem_powerset] at hA1
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA2
      exact ho_notin (hA1 (Finset.mem_insert_self o B))
  · rw [if_neg hdo, one_mul]
    have hleaves_eq : leavesIn G hRed.1 o o = Lrest := by
      ext w
      simp only [leavesIn, Finset.mem_filter, Lrest, Finset.mem_biUnion]
      rw [below_eq_insert_biUnion G hRed.1 o o, Finset.mem_insert, Finset.mem_biUnion]
      constructor
      · rintro ⟨rfl | ⟨c, hc, hwc⟩, hdw⟩
        · exact absurd hdw hdo
        · exact ⟨c, hc, hwc, hdw⟩
      · rintro ⟨c, hc, hwc, hdw⟩
        exact ⟨Or.inr ⟨c, hc, hwc⟩, hdw⟩
    rw [hleaves_eq]

/-- Adjacency characterization inside `below o v`. -/
private lemma adj_in_below_iff [Fintype V] [DecidableEq V] (hT : G.IsTree) (o v a b : V)
    (ha : a ∈ below G hT o v) (hb : b ∈ below G hT o v) :
    G.Adj a b ↔
      (a = v ∧ b ∈ children G hT o v) ∨
      (b = v ∧ a ∈ children G hT o v) ∨
      ∃ c ∈ children G hT o v, a ∈ below G hT o c ∧ b ∈ below G hT o c ∧ G.Adj a b := by
  constructor
  · intro hab
    by_cases hav : a = v
    · left
      refine ⟨hav, ?_⟩
      subst hav
      rcases adj_child_dichotomy G hT o a b hab with ⟨hbc, _⟩ | ⟨hac, _⟩
      · exact hbc
      · exfalso
        have hle1 : (below G hT o a).card < (below G hT o b).card :=
          card_below_child_lt G hT o b a hac
        have hle2 : (below G hT o b).card ≤ (below G hT o a).card :=
          Finset.card_le_card (fun w hw => below_trans G hT o a b w hb hw)
        omega
    · by_cases hbv : b = v
      · right; left
        refine ⟨hbv, ?_⟩
        subst hbv
        rcases adj_child_dichotomy G hT o b a hab.symm with ⟨hac, _⟩ | ⟨hbc, _⟩
        · exact hac
        · exfalso
          have hba : b ∈ below G hT o a := (mem_below_iff G hT o a b).mpr
            ((mem_children_iff G hT o a b).mp hbc).2
          have hle1 : (below G hT o b).card < (below G hT o a).card :=
            card_below_child_lt G hT o a b hbc
          have hle2 : (below G hT o a).card ≤ (below G hT o b).card :=
            Finset.card_le_card (fun w hw => below_trans G hT o b a w ha hw)
          omega
      · right; right
        obtain ⟨ca, ⟨hca, haca⟩, _⟩ := existsUnique_child_of_mem_below G hT o v a ha hav
        obtain ⟨cb, ⟨hcb, hbcb⟩, _⟩ := existsUnique_child_of_mem_below G hT o v b hb hbv
        have hceq : ca = cb := by
          by_contra hne
          have hdisj := disjoint_below_children G hT o v ca cb hca hcb hne
          rcases adj_child_dichotomy G hT o a b hab with ⟨hba, _⟩ | ⟨hab', _⟩
          · have hb_in_ca : b ∈ below G hT o ca :=
              below_trans G hT o ca a b haca ((mem_below_iff G hT o a b).mpr
                ((mem_children_iff G hT o a b).mp hba).2)
            exact Finset.disjoint_left.mp hdisj hb_in_ca hbcb
          · have ha_in_cb : a ∈ below G hT o cb :=
              below_trans G hT o cb b a hbcb ((mem_below_iff G hT o b a).mpr
                ((mem_children_iff G hT o b a).mp hab').2)
            exact Finset.disjoint_left.mp hdisj haca ha_in_cb
        exact ⟨ca, hca, haca, hceq ▸ hbcb, hab⟩
  · rintro (⟨rfl, hbc⟩ | ⟨rfl, hac⟩ | ⟨_, _, _, _, hab⟩)
    · exact ((mem_children_iff G hT o _ _).mp hbc).1
    · exact ((mem_children_iff G hT o _ _).mp hac).1.symm
    · exact hab

private lemma sigma_subtype_ext {α β : Type} (P : α → β → Prop) {a₁ a₂ : α}
    {x₁ : {w : β // P a₁ w}} {x₂ : {w : β // P a₂ w}}
    (ha : a₁ = a₂) (hx : x₁.1 = x₂.1) :
    (⟨a₁, x₁⟩ : Σ a, {w : β // P a w}) = ⟨a₂, x₂⟩ := by
  subst ha
  exact congrArg (Sigma.mk a₁) (Subtype.ext hx)

/-- Decomposition equivalence `below o v ≃ Unit ⊕ Σ c : children o v, below o c`. -/
private noncomputable def belowEquiv [Fintype V] [DecidableEq V] (hT : G.IsTree) (o v : V) :
    {w : V // w ∈ below G hT o v} ≃
      Unit ⊕ Σ c : {c : V // c ∈ children G hT o v}, {w : V // w ∈ below G hT o c.1} :=
  { toFun := fun ⟨w, hw⟩ =>
      if h : w = v then Sum.inl ()
      else
        let c := (existsUnique_child_of_mem_below G hT o v w hw h).choose
        let hc := (existsUnique_child_of_mem_below G hT o v w hw h).choose_spec.1
        Sum.inr ⟨⟨c, hc.1⟩, ⟨w, hc.2⟩⟩
    invFun := fun s =>
      match s with
      | Sum.inl () => ⟨v, self_mem_below G hT o v⟩
      | Sum.inr ⟨⟨c, hc⟩, ⟨w, hwc⟩⟩ => ⟨w, (below_child_ssubset G hT o v c hc).subset hwc⟩
    left_inv := fun ⟨w, hw⟩ => by
      dsimp only
      split_ifs with h
      · exact Subtype.ext h.symm
      · rfl
    right_inv := fun s => by
      match s with
      | Sum.inl () => simp
      | Sum.inr ⟨⟨c, hc⟩, ⟨w, hwc⟩⟩ =>
        have hne : w ≠ v := fun h => not_mem_below_child G hT o v c hc (h ▸ hwc)
        dsimp only
        rw [dif_neg hne]
        have huniq := (existsUnique_child_of_mem_below G hT o v w
          ((below_child_ssubset G hT o v c hc).subset hwc) hne).choose_spec.2 c ⟨hc, hwc⟩
        exact congrArg Sum.inr (sigma_subtype_ext
          (fun (c : {c : V // c ∈ children G hT o v}) (w : V) => w ∈ below G hT o c.1)
          (Subtype.ext huniq.symm) rfl) }

/-- Strong induction: equal products of child branch polynomials yield a root-preserving weighted
isomorphism between `below o v` and `below o' v'`. -/
private lemma subtree_iso_of_children_prod_eq
    {V' : Type} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype V'] [DecidableEq V'] (G' : SimpleGraph V') [DecidableRel G'.Adj]
    (ℓ : Sym2 V → ℝ) (ℓ' : Sym2 V' → ℝ)
    (hRed : IsReducedTree G ℓ) (hRed' : IsReducedTree G' ℓ')
    (hInt : ∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ))
    (hInt' : ∀ e ∈ G'.edgeSet, ∃ n : ℕ, ℓ' e = (n : ℝ))
    (o : V) (o' : V') (v : V) (v' : V')
    (hprod :
      ∏ c ∈ children G hRed.1 o v,
        branchPoly (edgeLen G ℓ hInt v c) (subWTree G hRed.1 ℓ hInt o c) =
      ∏ c' ∈ children G' hRed'.1 o' v',
        branchPoly (edgeLen G' ℓ' hInt' v' c') (subWTree G' hRed'.1 ℓ' hInt' o' c')) :
    ∃ f : {w : V // w ∈ below G hRed.1 o v} ≃ {w' : V' // w' ∈ below G' hRed'.1 o' v'},
      f ⟨v, self_mem_below G hRed.1 o v⟩ = ⟨v', self_mem_below G' hRed'.1 o' v'⟩ ∧
      (∀ a b, G.Adj a.1 b.1 ↔ G'.Adj (f a).1 (f b).1) ∧
      (∀ a b, G.Adj a.1 b.1 → ℓ s(a.1, b.1) = ℓ' s((f a).1, (f b).1)) := by
  -- Match children via UFD factorization
  have h1 : ∀ c ∈ children G hRed.1 o v,
      Irreducible (branchPoly (edgeLen G ℓ hInt v c) (subWTree G hRed.1 ℓ hInt o c)) ∧
      (branchPoly (edgeLen G ℓ hInt v c) (subWTree G hRed.1 ℓ hInt o c)).coeff 0 = 1 := by
    intro c hc
    have hadj := ((mem_children_iff G hRed.1 o v c).mp hc).1
    have hwf := subWTree_WF G ℓ hRed hInt o c (ne_root_of_mem_children G hRed.1 o v c hc)
    exact ⟨branchPoly_irreducible (edgeLen_pos G ℓ hRed.2.2.2 hInt hadj) hwf,
      coeff_zero_branchPoly _ _⟩
  have h2 : ∀ c' ∈ children G' hRed'.1 o' v',
      Irreducible (branchPoly (edgeLen G' ℓ' hInt' v' c') (subWTree G' hRed'.1 ℓ' hInt' o' c')) ∧
      (branchPoly (edgeLen G' ℓ' hInt' v' c') (subWTree G' hRed'.1 ℓ' hInt' o' c')).coeff 0 = 1 := by
    intro c' hc'
    have hadj' := ((mem_children_iff G' hRed'.1 o' v' c').mp hc').1
    have hwf' := subWTree_WF G' ℓ' hRed' hInt' o' c' (ne_root_of_mem_children G' hRed'.1 o' v' c' hc')
    exact ⟨branchPoly_irreducible (edgeLen_pos G' ℓ' hRed'.2.2.2 hInt' hadj') hwf',
      coeff_zero_branchPoly _ _⟩
  obtain ⟨e, he⟩ := equiv_of_finset_prod_eq _ _ _ _ h1 h2 hprod
  -- For each child c, recover edge length and child subtree isomorphism by IH
  have hchild_iso : ∀ c : {c : V // c ∈ children G hRed.1 o v},
      edgeLen G ℓ hInt v c.1 = edgeLen G' ℓ' hInt' v' (e c).1 ∧
      ∃ fc : {w : V // w ∈ below G hRed.1 o c.1} ≃ {w' : V' // w' ∈ below G' hRed'.1 o' (e c).1},
        fc ⟨c.1, self_mem_below G hRed.1 o c.1⟩ = ⟨(e c).1, self_mem_below G' hRed'.1 o' (e c).1⟩ ∧
        (∀ a b, G.Adj a.1 b.1 ↔ G'.Adj (fc a).1 (fc b).1) ∧
        (∀ a b, G.Adj a.1 b.1 → ℓ s(a.1, b.1) = ℓ' s((fc a).1, (fc b).1)) := by
    intro c
    have hwf := subWTree_WF G ℓ hRed hInt o c.1 (ne_root_of_mem_children G hRed.1 o v c.1 c.2)
    have hwf' := subWTree_WF G' ℓ' hRed' hInt' o' (e c).1
      (ne_root_of_mem_children G' hRed'.1 o' v' (e c).1 (e c).2)
    obtain ⟨hd_eq, hpoly_eq⟩ := branchPoly_eq_iff hwf hwf' (he c)
    refine ⟨hd_eq, ?_⟩
    -- Check if c is a leaf or internal node via evalY0
    have hprod_c :
        ∏ d ∈ children G hRed.1 o c.1,
          branchPoly (edgeLen G ℓ hInt c.1 d) (subWTree G hRed.1 ℓ hInt o d) =
        ∏ d' ∈ children G' hRed'.1 o' (e c).1,
          branchPoly (edgeLen G' ℓ' hInt' (e c).1 d') (subWTree G' hRed'.1 ℓ' hInt' o' d') := by
      by_cases hne : (children G hRed.1 o c.1).Nonempty
      · by_cases hne' : (children G' hRed'.1 o' (e c).1).Nonempty
        · rw [← subWTree_poly_of_nonempty G hRed.1 ℓ hInt o c.1 hne,
              ← subWTree_poly_of_nonempty G' hRed'.1 ℓ' hInt' o' (e c).1 hne', hpoly_eq]
        · exfalso
          have hemp' := Finset.not_nonempty_iff_eq_empty.mp hne'
          rw [subWTree_poly_of_nonempty G hRed.1 ℓ hInt o c.1 hne,
              subWTree_eq_leaf G' hRed'.1 ℓ' hInt' o' (e c).1 hemp', WTree.poly] at hpoly_eq
          have hy0 := congrArg evalY0 hpoly_eq
          have h1y : evalY0 (∏ d ∈ children G hRed.1 o c.1,
              branchPoly (edgeLen G ℓ hInt c.1 d) (subWTree G hRed.1 ℓ hInt o d)) = 1 := by
            rw [map_prod]
            exact Finset.prod_eq_one fun d hd =>
              evalY0_branchPoly (edgeLen_pos G ℓ hRed.2.2.2 hInt
                ((mem_children_iff G hRed.1 o c.1 d).mp hd).1) _
          have h2y : evalY0 (1 + X) = 1 + Polynomial.X := by simp [evalY0, X]
          rw [h1y, h2y] at hy0
          have h01 := congrArg (Polynomial.eval (1 : ℚ)) hy0
          norm_num at h01
      · have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
        by_cases hne' : (children G' hRed'.1 o' (e c).1).Nonempty
        · exfalso
          rw [subWTree_eq_leaf G hRed.1 ℓ hInt o c.1 hemp, WTree.poly,
              subWTree_poly_of_nonempty G' hRed'.1 ℓ' hInt' o' (e c).1 hne'] at hpoly_eq
          have hy0 := congrArg evalY0 hpoly_eq
          have h1y : evalY0 (1 + X) = 1 + Polynomial.X := by simp [evalY0, X]
          have h2y : evalY0 (∏ d' ∈ children G' hRed'.1 o' (e c).1,
              branchPoly (edgeLen G' ℓ' hInt' (e c).1 d') (subWTree G' hRed'.1 ℓ' hInt' o' d')) = 1 := by
            rw [map_prod]
            exact Finset.prod_eq_one fun d' hd' =>
              evalY0_branchPoly (edgeLen_pos G' ℓ' hRed'.2.2.2 hInt'
                ((mem_children_iff G' hRed'.1 o' (e c).1 d').mp hd').1) _
          rw [h1y, h2y] at hy0
          have h01 := congrArg (Polynomial.eval (1 : ℚ)) hy0
          norm_num at h01
        · have hemp' := Finset.not_nonempty_iff_eq_empty.mp hne'
          simp [hemp, hemp']
    have _ : (below G hRed.1 o c.1).card < (below G hRed.1 o v).card :=
      card_below_child_lt G hRed.1 o v c.1 c.2
    exact subtree_iso_of_children_prod_eq G' ℓ ℓ' hRed hRed' hInt hInt' o o' c.1 (e c).1 hprod_c
  let fc : ∀ c : {c : V // c ∈ children G hRed.1 o v},
      {w : V // w ∈ below G hRed.1 o c.1} ≃ {w' : V' // w' ∈ below G' hRed'.1 o' (e c).1} :=
    fun c => (hchild_iso c).2.choose
  have hfc_root : ∀ c, fc c ⟨c.1, self_mem_below G hRed.1 o c.1⟩ =
      ⟨(e c).1, self_mem_below G' hRed'.1 o' (e c).1⟩ := fun c => (hchild_iso c).2.choose_spec.1
  have hfc_adj : ∀ c a b, G.Adj a.1 b.1 ↔ G'.Adj (fc c a).1 (fc c b).1 :=
    fun c => (hchild_iso c).2.choose_spec.2.1
  have hfc_len : ∀ c a b, G.Adj a.1 b.1 → ℓ s(a.1, b.1) = ℓ' s((fc c a).1, (fc c b).1) :=
    fun c => (hchild_iso c).2.choose_spec.2.2
  -- Glue belowEquiv with e and fc
  let f : {w : V // w ∈ below G hRed.1 o v} ≃ {w' : V' // w' ∈ below G' hRed'.1 o' v'} :=
    (belowEquiv G hRed.1 o v).trans <|
      (Equiv.sumCongr (Equiv.refl Unit) (Equiv.sigmaCongr e fc)).trans
        (belowEquiv G' hRed'.1 o' v').symm
  have hf_root : f ⟨v, self_mem_below G hRed.1 o v⟩ = ⟨v', self_mem_below G' hRed'.1 o' v'⟩ := by
    simp [f, belowEquiv]
  have hf_child : ∀ (c : {c : V // c ∈ children G hRed.1 o v})
      (w : {w : V // w ∈ below G hRed.1 o c.1}),
      f ⟨w.1, (below_child_ssubset G hRed.1 o v c.1 c.2).subset w.2⟩ =
        ⟨(fc c w).1, (below_child_ssubset G' hRed'.1 o' v' (e c).1 (e c).2).subset (fc c w).2⟩ := by
    intro c w
    have hbe : belowEquiv G hRed.1 o v ⟨w.1, (below_child_ssubset G hRed.1 o v c.1 c.2).subset w.2⟩ =
        Sum.inr ⟨c, w⟩ := by
      apply (belowEquiv G hRed.1 o v).symm.injective
      rw [Equiv.symm_apply_apply]
      rfl
    change (belowEquiv G' hRed'.1 o' v').symm
      ((Equiv.sumCongr (Equiv.refl Unit) (Equiv.sigmaCongr e fc))
        (belowEquiv G hRed.1 o v ⟨w.1, (below_child_ssubset G hRed.1 o v c.1 c.2).subset w.2⟩)) = _
    rw [hbe]
    rfl
  have hf_child_pt : ∀ (c : {c : V // c ∈ children G hRed.1 o v}),
      f ⟨c.1, (below_child_ssubset G hRed.1 o v c.1 c.2).subset (self_mem_below G hRed.1 o c.1)⟩ =
        ⟨(e c).1, (below_child_ssubset G' hRed'.1 o' v' (e c).1 (e c).2).subset
          (self_mem_below G' hRed'.1 o' (e c).1)⟩ := by
    intro c
    rw [hf_child c ⟨c.1, self_mem_below G hRed.1 o c.1⟩]
    have hval : (fc c ⟨c.1, self_mem_below G hRed.1 o c.1⟩).1 = (e c).1 :=
      congrArg Subtype.val (hfc_root c)
    exact Subtype.ext hval
  refine ⟨f, hf_root, ?_, ?_⟩
  · intro a b
    rw [adj_in_below_iff G hRed.1 o v a.1 b.1 a.2 b.2,
        adj_in_below_iff G' hRed'.1 o' v' (f a).1 (f b).1 (f a).2 (f b).2]
    constructor
    · rintro (⟨hav, hbc⟩ | ⟨hbv, hac⟩ | ⟨c, hc, hac, hbc, hab⟩)
      · left
        have ha_eq : a = ⟨v, self_mem_below G hRed.1 o v⟩ := Subtype.ext hav
        have hb_eq : b = ⟨b.1, (below_child_ssubset G hRed.1 o v b.1 hbc).subset
            (self_mem_below G hRed.1 o b.1)⟩ := rfl
        rw [ha_eq, hf_root, hb_eq, hf_child_pt ⟨b.1, hbc⟩]
        exact ⟨rfl, (e ⟨b.1, hbc⟩).2⟩
      · right; left
        have hb_eq : b = ⟨v, self_mem_below G hRed.1 o v⟩ := Subtype.ext hbv
        have ha_eq : a = ⟨a.1, (below_child_ssubset G hRed.1 o v a.1 hac).subset
            (self_mem_below G hRed.1 o a.1)⟩ := rfl
        rw [hb_eq, hf_root, ha_eq, hf_child_pt ⟨a.1, hac⟩]
        exact ⟨rfl, (e ⟨a.1, hac⟩).2⟩
      · right; right
        have ha_eq : a = ⟨a.1, (below_child_ssubset G hRed.1 o v c hc).subset hac⟩ := rfl
        have hb_eq : b = ⟨b.1, (below_child_ssubset G hRed.1 o v c hc).subset hbc⟩ := rfl
        rw [ha_eq, hf_child ⟨c, hc⟩ ⟨a.1, hac⟩, hb_eq, hf_child ⟨c, hc⟩ ⟨b.1, hbc⟩]
        exact ⟨(e ⟨c, hc⟩).1, (e ⟨c, hc⟩).2, (fc ⟨c, hc⟩ ⟨a.1, hac⟩).2, (fc ⟨c, hc⟩ ⟨b.1, hbc⟩).2,
          (hfc_adj ⟨c, hc⟩ ⟨a.1, hac⟩ ⟨b.1, hbc⟩).mp hab⟩
    · rintro (⟨hfa, hfb⟩ | ⟨hfb, hfa⟩ | ⟨c', hc', hfa, hfb, hab'⟩)
      · left
        have ha_eq : a = ⟨v, self_mem_below G hRed.1 o v⟩ :=
          f.injective (by rw [hf_root]; exact Subtype.ext hfa)
        let c := e.symm ⟨(f b).1, hfb⟩
        have hb_eq : b = ⟨c.1, (below_child_ssubset G hRed.1 o v c.1 c.2).subset
            (self_mem_below G hRed.1 o c.1)⟩ := by
          apply f.injective
          rw [hf_child_pt c]
          exact Subtype.ext (by simp [c])
        exact ⟨congrArg Subtype.val ha_eq, hb_eq ▸ c.2⟩
      · right; left
        have hb_eq : b = ⟨v, self_mem_below G hRed.1 o v⟩ :=
          f.injective (by rw [hf_root]; exact Subtype.ext hfb)
        let c := e.symm ⟨(f a).1, hfa⟩
        have ha_eq : a = ⟨c.1, (below_child_ssubset G hRed.1 o v c.1 c.2).subset
            (self_mem_below G hRed.1 o c.1)⟩ := by
          apply f.injective
          rw [hf_child_pt c]
          exact Subtype.ext (by simp [c])
        exact ⟨congrArg Subtype.val hb_eq, ha_eq ▸ c.2⟩
      · right; right
        let c := e.symm ⟨c', hc'⟩
        have hec : e c = ⟨c', hc'⟩ := Equiv.apply_symm_apply e ⟨c', hc'⟩
        let wa : {w : V // w ∈ below G hRed.1 o c.1} :=
          (fc c).symm ⟨(f a).1, by rw [hec]; exact hfa⟩
        let wb : {w : V // w ∈ below G hRed.1 o c.1} :=
          (fc c).symm ⟨(f b).1, by rw [hec]; exact hfb⟩
        have ha_eq : a = ⟨wa.1, (below_child_ssubset G hRed.1 o v c.1 c.2).subset wa.2⟩ := by
          apply f.injective
          rw [hf_child c wa]
          exact Subtype.ext (by simp [wa])
        have hb_eq : b = ⟨wb.1, (below_child_ssubset G hRed.1 o v c.1 c.2).subset wb.2⟩ := by
          apply f.injective
          rw [hf_child c wb]
          exact Subtype.ext (by simp [wb])
        have hadj_w : G.Adj wa.1 wb.1 := by
          rw [hfc_adj c wa wb]
          simpa [wa, wb] using hab'
        exact ⟨c.1, c.2, ha_eq ▸ wa.2, hb_eq ▸ wb.2, ha_eq ▸ hb_eq ▸ hadj_w⟩
  · intro a b hab
    rw [adj_in_below_iff G hRed.1 o v a.1 b.1 a.2 b.2] at hab
    rcases hab with ⟨hav, hbc⟩ | ⟨hbv, hac⟩ | ⟨c, hc, hac, hbc, hab'⟩
    · have ha_eq : a = ⟨v, self_mem_below G hRed.1 o v⟩ := Subtype.ext hav
      have hb_eq : b = ⟨b.1, (below_child_ssubset G hRed.1 o v b.1 hbc).subset
          (self_mem_below G hRed.1 o b.1)⟩ := rfl
      rw [ha_eq, hf_root, hb_eq, hf_child_pt ⟨b.1, hbc⟩]
      have hadj1 := ((mem_children_iff G hRed.1 o v b.1).mp hbc).1
      have hadj2 := ((mem_children_iff G' hRed'.1 o' v' (e ⟨b.1, hbc⟩).1).mp (e ⟨b.1, hbc⟩).2).1
      rw [← edgeLen_cast G ℓ hInt hadj1, ← edgeLen_cast G' ℓ' hInt' hadj2, (hchild_iso ⟨b.1, hbc⟩).1]
    · have hb_eq : b = ⟨v, self_mem_below G hRed.1 o v⟩ := Subtype.ext hbv
      have ha_eq : a = ⟨a.1, (below_child_ssubset G hRed.1 o v a.1 hac).subset
          (self_mem_below G hRed.1 o a.1)⟩ := rfl
      rw [hb_eq, hf_root, ha_eq, hf_child_pt ⟨a.1, hac⟩]
      dsimp only
      rw [Sym2.eq_swap (a := a.1), Sym2.eq_swap (a := (e ⟨a.1, hac⟩).1)]
      have hadj1 := ((mem_children_iff G hRed.1 o v a.1).mp hac).1
      have hadj2 := ((mem_children_iff G' hRed'.1 o' v' (e ⟨a.1, hac⟩).1).mp (e ⟨a.1, hac⟩).2).1
      rw [← edgeLen_cast G ℓ hInt hadj1, ← edgeLen_cast G' ℓ' hInt' hadj2, (hchild_iso ⟨a.1, hac⟩).1]
    · have ha_eq : a = ⟨a.1, (below_child_ssubset G hRed.1 o v c hc).subset hac⟩ := rfl
      have hb_eq : b = ⟨b.1, (below_child_ssubset G hRed.1 o v c hc).subset hbc⟩ := rfl
      rw [ha_eq, hf_child ⟨c, hc⟩ ⟨a.1, hac⟩, hb_eq, hf_child ⟨c, hc⟩ ⟨b.1, hbc⟩]
      exact hfc_len ⟨c, hc⟩ ⟨a.1, hac⟩ ⟨b.1, hbc⟩ hab'
termination_by (below G hRed.1 o v).card

end TreeBridge

end OMA.EvansLanoueR1H2R1H2

theorem OMA.solution : OMA.R_evans_lanoue_tree_from_random_subtree_lengths_R1_H2_R1.H2 := by
  intro V _ _ G _ ℓ V' _ _ G' _ ℓ' hRed hRed' hInt hInt' o o' hmarg
  classical
  -- Step 1: Equal marginals imply equal rooted generating polynomials in (ℚ[Y])[X]
  let P1 : OMA.EvansLanoueR1H2R1H2.QYX :=
    ∑ A ∈ (Finset.univ : Finset (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G)).powerset,
      OMA.EvansLanoueR1H2R1H2.X ^ A.card *
        Polynomial.C (OMA.EvansLanoueR1H2R1H2.Y ^
          OMA.EvansLanoueR1H2R1H2.subSpan G hRed.1 ℓ hInt o o
            (A.map ⟨Subtype.val, Subtype.val_injective⟩))
  let P2 : OMA.EvansLanoueR1H2R1H2.QYX :=
    ∑ A ∈ (Finset.univ : Finset (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G')).powerset,
      OMA.EvansLanoueR1H2R1H2.X ^ A.card *
        Polynomial.C (OMA.EvansLanoueR1H2R1H2.Y ^
          OMA.EvansLanoueR1H2R1H2.subSpan G' hRed'.1 ℓ' hInt' o' o'
            (A.map ⟨Subtype.val, Subtype.val_injective⟩))
  have hPeq : P1 = P2 := by
    let f1 := fun A : Finset (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G) =>
      (A.card, OMA.EvansLanoueR1H2R1H2.subSpan G hRed.1 ℓ hInt o o
        (A.map ⟨Subtype.val, Subtype.val_injective⟩))
    let f2 := fun A : Finset (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G') =>
      (A.card, OMA.EvansLanoueR1H2R1H2.subSpan G' hRed'.1 ℓ' hInt' o' o'
        (A.map ⟨Subtype.val, Subtype.val_injective⟩))
    let K : Finset (ℕ × ℕ) :=
      ((Finset.univ : Finset (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G)).powerset.image f1) ∪
      ((Finset.univ : Finset (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G')).powerset.image f2)
    have hsum1 : P1 = ∑ p ∈ K,
        (((Finset.univ : Finset (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G)).powerset.filter
          (fun A => f1 A = p)).card : OMA.EvansLanoueR1H2R1H2.QYX) *
          (OMA.EvansLanoueR1H2R1H2.X ^ p.1 * Polynomial.C (OMA.EvansLanoueR1H2R1H2.Y ^ p.2)) := by
      dsimp only [P1]
      rw [← Finset.sum_fiberwise_of_maps_to (g := f1) (t := K)
        (fun A hA => Finset.mem_union_left _ (Finset.mem_image_of_mem f1 hA))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_congr rfl fun A hA => by
        have hp := (Finset.mem_filter.mp hA).2
        change OMA.EvansLanoueR1H2R1H2.X ^ (f1 A).1 *
            Polynomial.C (OMA.EvansLanoueR1H2R1H2.Y ^ (f1 A).2) = _
        rw [hp]]
      simp [nsmul_eq_mul]
    have hsum2 : P2 = ∑ p ∈ K,
        (((Finset.univ : Finset (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G')).powerset.filter
          (fun A => f2 A = p)).card : OMA.EvansLanoueR1H2R1H2.QYX) *
          (OMA.EvansLanoueR1H2R1H2.X ^ p.1 * Polynomial.C (OMA.EvansLanoueR1H2R1H2.Y ^ p.2)) := by
      dsimp only [P2]
      rw [← Finset.sum_fiberwise_of_maps_to (g := f2) (t := K)
        (fun A hA => Finset.mem_union_right _ (Finset.mem_image_of_mem f2 hA))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_congr rfl fun A hA => by
        have hp := (Finset.mem_filter.mp hA).2
        change OMA.EvansLanoueR1H2R1H2.X ^ (f2 A).1 *
            Polynomial.C (OMA.EvansLanoueR1H2R1H2.Y ^ (f2 A).2) = _
        rw [hp]]
      simp [nsmul_eq_mul]
    rw [hsum1, hsum2]
    refine Finset.sum_congr rfl fun ⟨k, m⟩ _ => ?_
    congr 2
    have h1 :
        ((Finset.univ : Finset (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G)).powerset.filter
          (fun A => f1 A = (k, m))) =
        ((Finset.univ : Finset (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G)).powerset.filter
          (fun A : Finset (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G) => A.card = k ∧
            OMA.S_evans_lanoue_tree_from_random_subtree_lengths.spanLength G ℓ
              (insert o ((fun a : OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G => a.val) ''
                (A : Set (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G)))) = (m : ℝ))) := by
      ext A
      simp only [Finset.mem_filter, f1, Prod.mk.injEq]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      have hset : ((A.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) =
          (fun a : OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G => a.val) ''
            (A : Set (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G)) := by
        ext x; simp
      rw [← hset, ← OMA.EvansLanoueR1H2R1H2.subSpan_root_eq_spanLength G hRed.1 ℓ hInt o]
      exact Nat.cast_inj.symm
    have h2 :
        ((Finset.univ : Finset (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G')).powerset.filter
          (fun A => f2 A = (k, m))) =
        ((Finset.univ : Finset (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G')).powerset.filter
          (fun A : Finset (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G') => A.card = k ∧
            OMA.S_evans_lanoue_tree_from_random_subtree_lengths.spanLength G' ℓ'
              (insert o' ((fun a : OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G' => a.val) ''
                (A : Set (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G')))) = (m : ℝ))) := by
      ext A
      simp only [Finset.mem_filter, f2, Prod.mk.injEq]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      have hset : ((A.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V') : Set V') =
          (fun a : OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G' => a.val) ''
            (A : Set (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.Leaf G')) := by
        ext x; simp
      rw [← hset, ← OMA.EvansLanoueR1H2R1H2.subSpan_root_eq_spanLength G' hRed'.1 ℓ' hInt' o']
      exact Nat.cast_inj.symm
    rw [h1, h2]
    exact hmarg k (m : ℝ)
  -- Step 2: Factor out root-leaf factor via evalY0
  have hP1 := OMA.EvansLanoueR1H2R1H2.root_sum_eq_prod G ℓ hRed hInt o
  have hP2 := OMA.EvansLanoueR1H2R1H2.root_sum_eq_prod G' ℓ' hRed' hInt' o'
  have hprod_all :
      (if G.degree o = 1 then (1 + OMA.EvansLanoueR1H2R1H2.X) else 1) *
        ∏ c ∈ OMA.EvansLanoueR1H2R1H2.children G hRed.1 o o,
          OMA.EvansLanoueR1H2R1H2.branchPoly (OMA.EvansLanoueR1H2R1H2.edgeLen G ℓ hInt o c)
            (OMA.EvansLanoueR1H2R1H2.subWTree G hRed.1 ℓ hInt o c) =
      (if G'.degree o' = 1 then (1 + OMA.EvansLanoueR1H2R1H2.X) else 1) *
        ∏ c' ∈ OMA.EvansLanoueR1H2R1H2.children G' hRed'.1 o' o',
          OMA.EvansLanoueR1H2R1H2.branchPoly (OMA.EvansLanoueR1H2R1H2.edgeLen G' ℓ' hInt' o' c')
            (OMA.EvansLanoueR1H2R1H2.subWTree G' hRed'.1 ℓ' hInt' o' c') :=
    hP1.symm.trans (hPeq.trans hP2)
  have hleaf_iff : G.degree o = 1 ↔ G'.degree o' = 1 := by
    have hy0 := congrArg OMA.EvansLanoueR1H2R1H2.evalY0 hprod_all
    simp only [map_mul] at hy0
    have hy1 : OMA.EvansLanoueR1H2R1H2.evalY0
        (∏ c ∈ OMA.EvansLanoueR1H2R1H2.children G hRed.1 o o,
          OMA.EvansLanoueR1H2R1H2.branchPoly (OMA.EvansLanoueR1H2R1H2.edgeLen G ℓ hInt o c)
            (OMA.EvansLanoueR1H2R1H2.subWTree G hRed.1 ℓ hInt o c)) = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun c hc =>
        OMA.EvansLanoueR1H2R1H2.evalY0_branchPoly
          (OMA.EvansLanoueR1H2R1H2.edgeLen_pos G ℓ hRed.2.2.2 hInt
            ((OMA.EvansLanoueR1H2R1H2.mem_children_iff G hRed.1 o o c).mp hc).1) _
    have hy2 : OMA.EvansLanoueR1H2R1H2.evalY0
        (∏ c' ∈ OMA.EvansLanoueR1H2R1H2.children G' hRed'.1 o' o',
          OMA.EvansLanoueR1H2R1H2.branchPoly (OMA.EvansLanoueR1H2R1H2.edgeLen G' ℓ' hInt' o' c')
            (OMA.EvansLanoueR1H2R1H2.subWTree G' hRed'.1 ℓ' hInt' o' c')) = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun c' hc' =>
        OMA.EvansLanoueR1H2R1H2.evalY0_branchPoly
          (OMA.EvansLanoueR1H2R1H2.edgeLen_pos G' ℓ' hRed'.2.2.2 hInt'
            ((OMA.EvansLanoueR1H2R1H2.mem_children_iff G' hRed'.1 o' o' c').mp hc').1) _
    rw [hy1, hy2, mul_one, mul_one] at hy0
    by_cases h1 : G.degree o = 1 <;> by_cases h2 : G'.degree o' = 1 <;> simp [h1, h2] at hy0 ⊢
    · have hX : OMA.EvansLanoueR1H2R1H2.evalY0 OMA.EvansLanoueR1H2R1H2.X = Polynomial.X := by
        simp [OMA.EvansLanoueR1H2R1H2.evalY0, OMA.EvansLanoueR1H2R1H2.X]
      rw [hX] at hy0
      exact Polynomial.X_ne_zero hy0
    · have hX : OMA.EvansLanoueR1H2R1H2.evalY0 OMA.EvansLanoueR1H2R1H2.X = Polynomial.X := by
        simp [OMA.EvansLanoueR1H2R1H2.evalY0, OMA.EvansLanoueR1H2R1H2.X]
      rw [hX] at hy0
      exact Polynomial.X_ne_zero hy0
  have hprod_eq :
      ∏ c ∈ OMA.EvansLanoueR1H2R1H2.children G hRed.1 o o,
        OMA.EvansLanoueR1H2R1H2.branchPoly (OMA.EvansLanoueR1H2R1H2.edgeLen G ℓ hInt o c)
          (OMA.EvansLanoueR1H2R1H2.subWTree G hRed.1 ℓ hInt o c) =
      ∏ c' ∈ OMA.EvansLanoueR1H2R1H2.children G' hRed'.1 o' o',
        OMA.EvansLanoueR1H2R1H2.branchPoly (OMA.EvansLanoueR1H2R1H2.edgeLen G' ℓ' hInt' o' c')
          (OMA.EvansLanoueR1H2R1H2.subWTree G' hRed'.1 ℓ' hInt' o' c') := by
    by_cases h1 : G.degree o = 1
    · have h2 : G'.degree o' = 1 := hleaf_iff.mp h1
      rw [if_pos h1, if_pos h2] at hprod_all
      have hne0 : (1 + OMA.EvansLanoueR1H2R1H2.X : OMA.EvansLanoueR1H2R1H2.QYX) ≠ 0 := by
        intro h0
        have := congrArg (fun p : OMA.EvansLanoueR1H2R1H2.QYX => p.coeff 0) h0
        simp [OMA.EvansLanoueR1H2R1H2.X] at this
      exact mul_left_cancel₀ hne0 hprod_all
    · have h2 : G'.degree o' ≠ 1 := fun h => h1 (hleaf_iff.mpr h)
      simpa [h1, h2] using hprod_all
  -- Step 3: Build global weighted graph isomorphism from subtree isomorphism at (o, o')
  obtain ⟨f, _, hadj, hlen⟩ :=
    OMA.EvansLanoueR1H2R1H2.subtree_iso_of_children_prod_eq G G' ℓ ℓ' hRed hRed' hInt hInt' o o' o o' hprod_eq
  have hmem : ∀ w : V, w ∈ OMA.EvansLanoueR1H2R1H2.below G hRed.1 o o := fun w => by
    rw [OMA.EvansLanoueR1H2R1H2.below_root]; exact Finset.mem_univ w
  have hmem' : ∀ w' : V', w' ∈ OMA.EvansLanoueR1H2R1H2.below G' hRed'.1 o' o' := fun w' => by
    rw [OMA.EvansLanoueR1H2R1H2.below_root]; exact Finset.mem_univ w'
  let eV : V ≃ V' :=
    { toFun := fun w => (f ⟨w, hmem w⟩).1
      invFun := fun w' => (f.symm ⟨w', hmem' w'⟩).1
      left_inv := fun w => by
        dsimp only
        have h : (⟨(f ⟨w, hmem w⟩).1, hmem' (f ⟨w, hmem w⟩).1⟩ :
            {w' : V' // w' ∈ OMA.EvansLanoueR1H2R1H2.below G' hRed'.1 o' o'}) = f ⟨w, hmem w⟩ := rfl
        rw [h, Equiv.symm_apply_apply]
      right_inv := fun w' => by
        dsimp only
        have h : (⟨(f.symm ⟨w', hmem' w'⟩).1, hmem (f.symm ⟨w', hmem' w'⟩).1⟩ :
            {w : V // w ∈ OMA.EvansLanoueR1H2R1H2.below G hRed.1 o o}) = f.symm ⟨w', hmem' w'⟩ := rfl
        rw [h, Equiv.apply_symm_apply] }
  let φ : G ≃g G' :=
    { toEquiv := eV
      map_rel_iff' := fun {a b} => (hadj ⟨a, hmem a⟩ ⟨b, hmem b⟩).symm }
  refine ⟨φ, fun e he => ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := he
    exact (hlen ⟨a, hmem a⟩ ⟨b, hmem b⟩ hab).symm
