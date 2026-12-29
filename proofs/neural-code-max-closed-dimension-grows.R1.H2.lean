import OMAReductions.R_neural_code_max_closed_dimension_grows_R1
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.Compact

/-!
# Proof of `neural-code-max-closed-dimension-grows.R1.H2`

For every `n ≥ 2`, constructs an `(n + 1)`-neuron neural code `D` containing `∅` whose exact
closed convex embedding dimension is `e = max n ((n - 1).choose ((n - 1) / 2))`:

1. When `(n - 1).choose ((n - 1) / 2) ≤ n`, we use the simplex-facet half-space code
   `D = {σ : Finset (Fin (n + 1)) | σ ≠ Finset.univ}`, realized in `ℝ^n` by `n` coordinate
   half-spaces `{x | 0 ≤ x j}` and one opposite half-space `{x | ∑ j, x j ≤ -1}`. Radon's
   partition theorem (`Convex.radon_partition`) shows any convex realization in `ℝ^d` has
   `n + 1` affinely independent points, giving `n ≤ d`.
2. When `n < (n - 1).choose ((n - 1) / 2)`, we generalize the closed convex petal construction
   of `@Qwert-ly` (`proofs/neural-code-closed-dimension-exceeds-neurons.lean`) to the middle-layer
   Sperner antichain of all `⌊(n - 1) / 2⌋`-subsets of `Fin (n - 1)` together with gate and
   barrier neurons, and include the core origin witness `o` in the Radon affine-independence
   argument (following `@gearashi`'s strengthening) to force `m + 1` affinely independent points
   and exact closed embedding dimension `m = (n - 1).choose ((n - 1) / 2)`.
-/

namespace NeuralCodeR1H2

open Set
open OMA.S_neural_code_max_closed_dimension_grows

section Helpers

private lemma card_le_dim_add_one {ι : Type} [Fintype ι] [Nonempty ι] {d : ℕ}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hi : AffineIndependent ℝ p) :
    Fintype.card ι ≤ d + 1 := by
  have h1 := hi.finrank_vectorSpan_add_one
  have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range p))
  rw [finrank_euclideanSpace_fin] at h2
  omega

private lemma isLinearMap_sum_proj (d : ℕ) :
    IsLinearMap ℝ (fun x : EuclideanSpace ℝ (Fin d) => ∑ j : Fin d, x j) := by
  constructor
  · intro x y
    simp only [PiLp.add_apply, Finset.sum_add_distrib]
  · intro c x
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma continuous_sum_proj (d : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) => ∑ j : Fin d, x j) :=
  continuous_finsetSum Finset.univ fun j _ => (EuclideanSpace.proj j).continuous

/-! ### Part 1: Simplex half-space code attaining exact closed dimension `n` on `n + 1` neurons -/

def simplexCode (n : ℕ) : Set (Finset (Fin (n + 1))) :=
  {σ | σ ≠ Finset.univ}

private def simplexSet (n : ℕ) (i : Fin (n + 1)) : Set (EuclideanSpace ℝ (Fin n)) :=
  if h : i.val < n then
    {x | 0 ≤ x ⟨i.val, h⟩}
  else
    {x | ∑ j : Fin n, x j ≤ -1}

private lemma simplexSet_closed_convex (n : ℕ) (i : Fin (n + 1)) :
    IsClosed (simplexSet n i) ∧ Convex ℝ (simplexSet n i) := by
  unfold simplexSet
  split_ifs with h
  · exact ⟨isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val, h⟩ : Fin n)).continuous,
      convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val, h⟩ : Fin n)).isLinear 0⟩
  · exact ⟨isClosed_le (continuous_sum_proj n) continuous_const,
      convex_halfSpace_le (isLinearMap_sum_proj n) (-1)⟩

lemma simplexCode_realizable {n : ℕ} (hn : 2 ≤ n) :
    RealizableIn (simplexCode n) n := by
  refine ⟨simplexSet n, ?_, simplexSet_closed_convex n⟩
  intro σ
  constructor
  · intro hne
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    by_cases hlast : last ∈ σ
    · have hex : ∃ i₀ : Fin (n + 1), i₀ ∉ σ := by
        by_contra hall
        push Not at hall
        exact hne (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hi₀_lt : i₀.val < n := by
        have hne_last : i₀ ≠ last := fun h => hi₀ (h ▸ hlast)
        have hlt := i₀.isLt
        have hval_ne : i₀.val ≠ n := fun h => hne_last (Fin.ext h)
        omega
      let j₀ : Fin n := ⟨i₀.val, hi₀_lt⟩
      let x : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun j : Fin n => if (⟨j.val, by omega⟩ : Fin (n + 1)) ∈ σ then (0 : ℝ) else -1)
      refine ⟨x, fun i => ?_⟩
      unfold simplexSet
      split_ifs with hi
      · change (0 : ℝ) ≤ (if (⟨i.val, by omega⟩ : Fin (n + 1)) ∈ σ then (0 : ℝ) else -1) ↔ i ∈ σ
        have heq : (⟨i.val, by omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
        rw [heq]
        split_ifs with him <;> simp [him]
      · have hilast : i = last := Fin.ext (by change i.val = n; have := i.isLt; omega)
        subst hilast
        simp only [hlast, iff_true]
        change ∑ j : Fin n,
          (if (⟨j.val, by omega⟩ : Fin (n + 1)) ∈ σ then (0 : ℝ) else -1) ≤ -1
        have hle : ∑ j : Fin n,
            (if (⟨j.val, by omega⟩ : Fin (n + 1)) ∈ σ then (0 : ℝ) else -1) ≤
            ∑ j : Fin n, (if j = j₀ then (-1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hjj : j = j₀
          · subst hjj
            have hnot : (⟨j₀.val, by omega⟩ : Fin (n + 1)) ∉ σ := by
              have : (⟨j₀.val, by omega⟩ : Fin (n + 1)) = i₀ := Fin.ext rfl
              rwa [this]
            simp [hnot]
          · split_ifs <;> norm_num
        have hsum_eq : ∑ j : Fin n, (if j = j₀ then (-1 : ℝ) else 0) = -1 := by
          simp
        linarith
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      let ε : ℝ := -(1 / (2 * (n : ℝ)))
      have hε_neg : ε < 0 := by
        dsimp [ε]
        have : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
        linarith
      let x : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun j : Fin n => if (⟨j.val, by omega⟩ : Fin (n + 1)) ∈ σ then (0 : ℝ) else ε)
      refine ⟨x, fun i => ?_⟩
      unfold simplexSet
      split_ifs with hi
      · change (0 : ℝ) ≤ (if (⟨i.val, by omega⟩ : Fin (n + 1)) ∈ σ then (0 : ℝ) else ε) ↔ i ∈ σ
        have heq : (⟨i.val, by omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
        rw [heq]
        split_ifs with him
        · simp [him]
        · simp [him, not_le.mpr hε_neg]
      · have hilast : i = last := Fin.ext (by change i.val = n; have := i.isLt; omega)
        subst hilast
        simp only [hlast, iff_false]
        change ¬ (∑ j : Fin n,
          (if (⟨j.val, by omega⟩ : Fin (n + 1)) ∈ σ then (0 : ℝ) else ε) ≤ -1)
        have hge : ∑ j : Fin n, ε ≤ ∑ j : Fin n,
            (if (⟨j.val, by omega⟩ : Fin (n + 1)) ∈ σ then (0 : ℝ) else ε) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · linarith
          · exact le_rfl
        have hsum_ε : ∑ _j : Fin n, ε = -(1 / 2 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε]
          field_simp [hn_pos.ne']
        linarith
  · rintro ⟨x, hx⟩ hσ
    subst hσ
    have hnonneg : ∀ j : Fin n, 0 ≤ x j := by
      intro j
      have hmem : x ∈ simplexSet n ⟨j.val, by omega⟩ := (hx ⟨j.val, by omega⟩).mpr (Finset.mem_univ _)
      simpa [simplexSet, j.isLt] using hmem
    have hsum_nonneg : 0 ≤ ∑ j : Fin n, x j :=
      Finset.sum_nonneg fun j _ => hnonneg j
    have hlast_mem : x ∈ simplexSet n ⟨n, Nat.lt_succ_self n⟩ :=
      (hx ⟨n, Nat.lt_succ_self n⟩).mpr (Finset.mem_univ _)
    have hsum_le : ∑ j : Fin n, x j ≤ -1 := by
      simpa [simplexSet] using hlast_mem
    linarith

lemma simplexCode_dim_ge {n d : ℕ} (h : RealizableIn (simplexCode n) d) :
    n ≤ d := by
  obtain ⟨V, hcodes, hV⟩ := h
  have hex : ∀ i : Fin (n + 1), ∃ p : EuclideanSpace ℝ (Fin d), ∀ j, p ∈ V j ↔ j ≠ i := by
    intro i
    have hne : Finset.univ.erase i ≠ (Finset.univ : Finset (Fin (n + 1))) := by
      intro heq
      have : i ∈ Finset.univ.erase i := by rw [heq]; exact Finset.mem_univ i
      exact Finset.notMem_erase i Finset.univ this
    obtain ⟨p, hp⟩ := (hcodes (Finset.univ.erase i)).mp hne
    refine ⟨p, fun j => ?_⟩
    rw [hp j, Finset.mem_erase]
    simp
  choose p hp using hex
  have hind : AffineIndependent ℝ p := by
    by_contra hdep
    obtain ⟨J, q, hqJ, hqJc⟩ := Convex.radon_partition hdep
    have hq_all : ∀ j : Fin (n + 1), q ∈ V j := by
      intro j
      by_cases hj : j ∈ J
      · refine convexHull_min ?_ (hV j).2 hqJc
        rintro _ ⟨i, hi, rfl⟩
        exact (hp i j).mpr (fun h => hi (h ▸ hj))
      · refine convexHull_min ?_ (hV j).2 hqJ
        rintro _ ⟨i, hi, rfl⟩
        exact (hp i j).mpr (fun h => hj (h ▸ hi))
    have huniv : (Finset.univ : Finset (Fin (n + 1))) ∈ simplexCode n :=
      (hcodes Finset.univ).mpr ⟨q, fun j => by simp [hq_all j]⟩
    exact huniv rfl
  have hcard := card_le_dim_add_one hind
  simp only [Fintype.card_fin] at hcard
  omega

/-! ### Part 2: Closed convex petal geometry with origin included in Radon independence -/

section PetalGeometry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A B : Set E} {x y z : E}

private def pstep (x y : E) (t : ℝ) : E := x + t • (y - x)

@[simp] private lemma pstep_zero (x y : E) : pstep x y 0 = x := by simp [pstep]
@[simp] private lemma pstep_one (x y : E) : pstep x y 1 = y := by simp [pstep]

private lemma pstep_mem (h : Convex ℝ A) (hx : x ∈ A) (hy : y ∈ A)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : pstep x y t ∈ A := by
  rw [show pstep x y t = (1 - t) • x + t • y by unfold pstep; module]
  exact h hx hy (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)

private def preach (A : Set E) (x : E) : Set E :=
  {y | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ pstep x y t ∈ A}

private lemma preach_self (A : Set E) (x : E) : A ⊆ preach A x :=
  fun _ hy => ⟨1, one_pos, le_rfl, by simpa using hy⟩

private lemma preach_mono (h : A ⊆ B) (x : E) : preach A x ⊆ preach B x := by
  rintro y ⟨t, ht, ht', hmem⟩
  exact ⟨t, ht, ht', h hmem⟩

private lemma preach_inter (h : Convex ℝ B) (hx : x ∈ B) (hy : y ∈ B)
    (hr : y ∈ preach A x) : y ∈ preach (A ∩ B) x := by
  obtain ⟨t, ht, ht', hmem⟩ := hr
  exact ⟨t, ht, ht', hmem, pstep_mem h hx hy ht.le ht'⟩

private lemma pshorter (h : Convex ℝ A) (hx : x ∈ A) {u t : ℝ}
    (hu : 0 < u) (hy : pstep x y u ∈ A) (ht : 0 ≤ t) (htu : t ≤ u) :
    pstep x y t ∈ A := by
  have H := pstep_mem h hx hy (div_nonneg ht hu.le) ((div_le_one hu).mpr htu)
  simpa only [pstep, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hu.ne'] using H

private lemma preach_convex (h : Convex ℝ A) (hx : x ∈ A) : Convex ℝ (preach A x) := by
  rintro y ⟨u, hu, hu', hy⟩ z ⟨v, hv, hv', hz⟩ a b ha hb hab
  have ht := lt_min hu hv
  refine ⟨min u v, ht, (min_le_left _ _).trans hu', ?_⟩
  have H := h (pshorter h hx hu hy ht.le (min_le_left u v))
    (pshorter h hx hv hz ht.le (min_le_right u v)) ha hb hab
  rw [show pstep x (a • y + b • z) (min u v) =
      a • pstep x y (min u v) + b • pstep x z (min u v) by
        rw [show a = 1 - b by linarith]; unfold pstep; module]
  exact H

private lemma ppropagate (h : Convex ℝ A) (hx : x ∈ A) (hz : z ∈ A)
    (hy : y ∈ preach A x) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    y ∈ preach A (pstep x z t) := by
  obtain ⟨u, hu, hu', hyu⟩ := hy
  let w := pstep x z t
  have hw : w ∈ A := pstep_mem h hx hz ht ht'.le
  have hr : w + (y - x) ∈ preach A w := by
    refine ⟨(1 - t) * u, mul_pos (sub_pos.mpr ht') hu,
      (mul_le_of_le_one_left hu.le (by linarith)).trans hu', ?_⟩
    rw [show pstep w (w + (y - x)) ((1 - t) * u) = pstep (pstep x y u) z t by
      unfold w pstep; module]
    exact pstep_mem h hyu hz ht ht'.le
  have hm := preach_convex h hw hr (preach_self A w hx)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  obtain ⟨v, hv, hv', hm'⟩ := hm
  refine ⟨v / 2, by linarith, by linarith, ?_⟩
  change pstep w y (v / 2) ∈ A
  rw [show pstep w y (v / 2) = pstep w ((1 / 2 : ℝ) • (w + (y - x)) +
      (1 / 2 : ℝ) • x) v by unfold pstep; module]
  exact hm'

private lemma padvance (h : IsClosed A) (hx : x ∈ A)
    (go : ∀ t : ℝ, 0 ≤ t → t < 1 → pstep x y t ∈ A → y ∈ preach A (pstep x y t)) :
    y ∈ A := by
  let S := Icc (0 : ℝ) 1 ∩ (pstep x y ⁻¹' A)
  have cont : Continuous (pstep x y) := by unfold pstep; fun_prop
  have hc : IsCompact S := isCompact_Icc.inter_right (h.preimage cont)
  obtain ⟨t, ⟨⟨ht, ht'⟩, hb⟩, hmax⟩ := hc.exists_isMaxOn
    (show S.Nonempty from ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hx⟩) continuous_id.continuousOn
  rcases ht'.eq_or_lt with h1 | h1
  · subst t
    exact (pstep_one x y) ▸ (show pstep x y 1 ∈ A from hb)
  obtain ⟨u, hu, hu', huA⟩ := go t ht h1 hb
  have hlt : t < t + u * (1 - t) := lt_add_of_pos_right _ (mul_pos hu (sub_pos.mpr h1))
  exfalso
  apply not_le.mpr hlt
  change id (t + u * (1 - t)) ≤ id t
  apply hmax
  refine ⟨⟨ht.trans hlt.le, by nlinarith⟩, ?_⟩
  change pstep x y (t + u * (1 - t)) ∈ A
  rw [show pstep x y (t + u * (1 - t)) = pstep (pstep x y t) y u by unfold pstep; module]
  exact huA

private lemma pshort_outside (h : Convex ℝ A) (hx : x ∈ A)
    (hy : y ∈ A) (hc : IsClosed B) (hout : x ∉ B) : y ∈ preach (A ∩ Bᶜ) x := by
  have cont : Continuous (pstep x y) := by unfold pstep; fun_prop
  have hopen := hc.isOpen_compl.preimage cont
  have hzero : (0 : ℝ) ∈ pstep x y ⁻¹' Bᶜ := by simpa using hout
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  obtain ⟨t, ht, htr⟩ := exists_between (lt_min hr zero_lt_one)
  have ht' := (lt_of_lt_of_le htr (min_le_right _ _)).le
  refine ⟨t, ht, ht', pstep_mem h hx hy ht.le ht', hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
  exact htr.trans_le (min_le_left _ _)

/-- Radon partition of `Option.elim · o p`: the common point `q` lies in the convex transversal `T`
(via the side omitting `none`) and lies in any convex set `S` containing `o` and all `p j` with
`j ≠ i` (via the side omitting `some i`). -/
private lemma radon_target_with_origin {I : Type} {o : E} {p : I → E}
    (dep : ¬ AffineIndependent ℝ (fun u : Option I => Option.elim u o p))
    (hB : Convex ℝ B) (hp : ∀ i, p i ∈ B) :
    ∃ q ∈ B, ∀ i : I, ∀ S : Set E, Convex ℝ S → o ∈ S → (∀ j, i ≠ j → p j ∈ S) → q ∈ S := by
  let p' : Option I → E := fun u => Option.elim u o p
  obtain ⟨J, q, hqJ, hqJc⟩ := Convex.radon_partition dep
  have hqB : q ∈ B := by
    by_cases h0 : (none : Option I) ∈ J
    · refine convexHull_min ?_ hB hqJc
      rintro _ ⟨u, hu, rfl⟩
      cases u with
      | none => exact False.elim (hu h0)
      | some j => exact hp j
    · refine convexHull_min ?_ hB hqJ
      rintro _ ⟨u, hu, rfl⟩
      cases u with
      | none => exact False.elim (h0 hu)
      | some j => exact hp j
  refine ⟨q, hqB, fun i S hS hoS h => ?_⟩
  by_cases hi : some i ∈ J
  · refine convexHull_min ?_ hS hqJc
    rintro _ ⟨u, hu, rfl⟩
    cases u with
    | none => exact hoS
    | some j => exact h j (fun e => hu (e ▸ hi))
  · refine convexHull_min ?_ hS hqJ
    rintro _ ⟨u, hu, rfl⟩
    cases u with
    | none => exact hoS
    | some j => exact h j (fun e => hi (e.symm ▸ hu))

/-- Strengthened petal independence including the core origin `o`, forcing `|I| + 1` affinely
independent points and hence dimension at least `|I|`. -/
private theorem petals_independent_with_origin {I : Type} [Nonempty I]
    {P : I → Set E} {K T : Set E} {o : E} {p : I → E}
    (hP : ∀ i, Convex ℝ (P i)) (hK : Convex ℝ K) (hcl : IsClosed K)
    (hsub : ∀ i, K ⊆ P i) (hpair : ∀ i j, i ≠ j → P i ∩ P j ⊆ K)
    (ho : o ∈ K) (hp : ∀ i, p i ∈ P i) (hstart : ∀ i, p i ∈ preach K o)
    (hT : Convex ℝ T) (ht : ∀ i, p i ∈ T) (hdis : ∀ a ∈ K, a ∉ T) :
    AffineIndependent ℝ (fun u : Option I => Option.elim u o p) := by
  by_contra dep
  obtain ⟨q, hqT, hq⟩ := radon_target_with_origin dep hT ht
  let D := convexHull ℝ (insert q K)
  have hD : Convex ℝ D := convex_convexHull _ _
  have hKD : K ⊆ D := (subset_insert _ _).trans (subset_convexHull ℝ _)
  have hqD : q ∈ D := subset_convexHull ℝ _ (mem_insert _ _)
  have cut : ∀ i, D ∩ P i ⊆ K := by
    rintro i z ⟨hzD, hzi⟩
    apply padvance hcl ho
    intro t ht₀ ht₁ hb
    have hsee : q ∈ preach K (pstep o z t) := by
      apply hq i _ (preach_convex hK hb) (preach_self K _ ho)
      intro j hij
      have hji := ppropagate (hP i) (hsub i ho) hzi
        (preach_mono (hsub i) o (hstart j)) ht₀ ht₁
      exact preach_mono (hpair i j hij) _ (preach_inter (hP j) (hsub j hb) (hp j) hji)
    exact convexHull_min (insert_subset hsee (preach_self K _)) (preach_convex hK hb) hzD
  refine hdis q ?_ hqT
  apply padvance hcl ho
  intro t ht₀ ht₁ hb
  obtain ⟨i⟩ := ‹Nonempty I›
  apply hq i _ (preach_convex hK hb) (preach_self K _ ho)
  intro j _
  have hj := ppropagate hD (hKD ho) hqD (preach_mono hKD o (hstart j)) ht₀ ht₁
  exact preach_mono (cut j) _ (preach_inter (hP j) (hsub j hb) (hp j) hj)

end PetalGeometry

/-! ### Part 3: Middle-layer Sperner antichain petal code on `n + 1` neurons -/

open scoped Classical in
lemma sperner_code_exists {n : ℕ} (hn : 2 ≤ n)
    (hgt : n < (n - 1).choose ((n - 1) / 2)) :
    ∃ D : Set (Finset (Fin (n + 1))),
      (∅ : Finset (Fin (n + 1))) ∈ D ∧
      IsLeast {d | RealizableIn D d} ((n - 1).choose ((n - 1) / 2)) := by
  let k : ℕ := n - 1
  let r : ℕ := k / 2
  let m : ℕ := k.choose r
  have hk_eq : k + 2 = n + 1 := by omega
  have hm_gt : n < m := hgt
  have hm_pos : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hk_ge2 : 2 ≤ k := by
    by_contra hk_lt
    have hk_le1 : k ≤ 1 := by omega
    have hm_le1 : m ≤ 1 := by
      dsimp [m, r]
      interval_cases k <;> decide
    omega
  have hr_pos : 0 < r := by dsimp [r]; omega
  have hr_lt : r < k := by dsimp [r]; omega
  let Fset : Finset (Finset (Fin k)) := Finset.powersetCard r (Finset.univ : Finset (Fin k))
  have hFcard : Fset.card = m := by
    simp [Fset, m]
  let eF : Fin m ≃ {s : Finset (Fin k) // s ∈ Fset} :=
    Fintype.equivOfCardEq (by simp [hFcard])
  let F : Fin m → Finset (Fin k) := fun j => (eF j).val
  have hF_card : ∀ j : Fin m, (F j).card = r := fun j =>
    (Finset.mem_powersetCard.mp (eF j).property).2
  have hF_nonempty : ∀ j : Fin m, (F j).Nonempty := fun j =>
    Finset.card_pos.mp (by rw [hF_card j]; exact hr_pos)
  have hF_proper : ∀ j : Fin m, ∃ a : Fin k, a ∉ F j := by
    intro j
    by_contra hall
    push Not at hall
    have huniv : F j = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have hcard_eq : (F j).card = k := by rw [huniv, Finset.card_univ, Fintype.card_fin]
    have := hF_card j
    omega
  have hF_incomp : ∀ i j : Fin m, i ≠ j → ∃ a ∈ F i, a ∉ F j := by
    intro i j hij
    by_contra hall
    push Not at hall
    have hsub : F i ⊆ F j := hall
    have heq : F i = F j := Finset.eq_of_subset_of_card_le hsub (by rw [hF_card i, hF_card j])
    exact hij (eF.injective (Subtype.ext heq))
  let testIdx : Fin k → Fin (n + 1) := fun a => ⟨a.val, by omega⟩
  let gateIdx : Fin (n + 1) := ⟨k, by omega⟩
  let barrIdx : Fin (n + 1) := ⟨k + 1, by omega⟩
  let U : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin m)) := fun idx =>
    if h1 : idx.val < k then
      let a : Fin k := ⟨idx.val, h1⟩
      ⋂ j : Fin m, ({x : EuclideanSpace ℝ (Fin m) | 0 ≤ x j} ∩
        ⋂ (_ : a ∉ F j), {x : EuclideanSpace ℝ (Fin m) | x j ≤ 1})
    else if idx.val = k then
      {x : EuclideanSpace ℝ (Fin m) | 1 ≤ ∑ j : Fin m, x j}
    else
      {x : EuclideanSpace ℝ (Fin m) | (m : ℝ) + 1 ≤ ∑ j : Fin m, x j}
  have hU_test : ∀ (a : Fin k) (x : EuclideanSpace ℝ (Fin m)),
      x ∈ U (testIdx a) ↔ (∀ j : Fin m, 0 ≤ x j) ∧ (∀ j : Fin m, a ∉ F j → x j ≤ 1) := by
    intro a x
    simp only [U, testIdx, a.isLt, dite_true, mem_iInter, mem_inter_iff]
    constructor
    · intro h
      exact ⟨fun j => (h j).1, fun j ha => (h j).2 ha⟩
    · rintro ⟨h0, h1⟩ j
      exact ⟨h0 j, fun ha => h1 j ha⟩
  have hU_gate : ∀ x : EuclideanSpace ℝ (Fin m),
      x ∈ U gateIdx ↔ 1 ≤ ∑ j : Fin m, x j := by
    intro x
    simp [U, gateIdx]
  have hU_barr : ∀ x : EuclideanSpace ℝ (Fin m),
      x ∈ U barrIdx ↔ (m : ℝ) + 1 ≤ ∑ j : Fin m, x j := by
    intro x
    have hne1 : ¬ (k + 1 < k) := by omega
    simp [U, barrIdx, hne1]
  have hU_ok : ∀ idx : Fin (n + 1), IsClosed (U idx) ∧ Convex ℝ (U idx) := by
    intro idx
    dsimp [U]
    split_ifs with h1 h2
    · constructor
      · exact isClosed_iInter fun j =>
          (isClosed_le continuous_const (EuclideanSpace.proj j).continuous).inter
            (isClosed_iInter fun _ => isClosed_le (EuclideanSpace.proj j).continuous continuous_const)
      · exact convex_iInter fun j =>
          (convex_halfSpace_ge (EuclideanSpace.proj j).isLinear 0).inter
            (convex_iInter fun _ => convex_halfSpace_le (EuclideanSpace.proj j).isLinear 1)
    · exact ⟨isClosed_le continuous_const (continuous_sum_proj m),
        convex_halfSpace_ge (isLinearMap_sum_proj m) 1⟩
    · exact ⟨isClosed_le continuous_const (continuous_sum_proj m),
        convex_halfSpace_ge (isLinearMap_sum_proj m) ((m : ℝ) + 1)⟩
  let D : Set (Finset (Fin (n + 1))) :=
    {σ | ∃ x : EuclideanSpace ℝ (Fin m), ∀ idx, x ∈ U idx ↔ idx ∈ σ}
  have hD_codes : Codes D U := fun _ => Iff.rfl
  have hD_real : RealizableIn D m := ⟨U, hD_codes, hU_ok⟩
  have hD_empty : (∅ : Finset (Fin (n + 1))) ∈ D := by
    let xneg : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m => (-1 : ℝ))
    refine ⟨xneg, fun idx => ?_⟩
    simp only [Finset.notMem_empty, iff_false]
    have hsum : ∑ j : Fin m, xneg j = -(m : ℝ) := by
      change ∑ _j : Fin m, (-1 : ℝ) = -(m : ℝ)
      simp
    by_cases h1 : idx.val < k
    · have hidx : idx = testIdx ⟨idx.val, h1⟩ := Fin.ext rfl
      rw [hidx, hU_test]
      rintro ⟨h0, _⟩
      have := h0 ⟨0, hm_pos⟩
      change (0 : ℝ) ≤ (-1 : ℝ) at this
      linarith
    · by_cases h2 : idx.val = k
      · have hidx : idx = gateIdx := Fin.ext h2
        rw [hidx, hU_gate, hsum]
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        linarith
      · have hidx : idx = barrIdx := Fin.ext (by change idx.val = k + 1; have := idx.isLt; omega)
        rw [hidx, hU_barr, hsum]
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        linarith
  refine ⟨D, hD_empty, hD_real, ?_⟩
  intro d hd
  obtain ⟨V, hVcodes, hVok⟩ := hd
  let K : Set (EuclideanSpace ℝ (Fin d)) := ⋂ a : Fin k, V (testIdx a)
  let P : Fin m → Set (EuclideanSpace ℝ (Fin d)) := fun j => ⋂ a ∈ F j, V (testIdx a)
  have htransfer : ∀ y : EuclideanSpace ℝ (Fin d),
      ∃ x : EuclideanSpace ℝ (Fin m), ∀ idx : Fin (n + 1), x ∈ U idx ↔ y ∈ V idx := by
    intro y
    let σ : Finset (Fin (n + 1)) := Finset.univ.filter (fun idx => y ∈ V idx)
    have hσ : σ ∈ D := (hVcodes σ).mpr ⟨y, fun idx => by simp [σ]⟩
    obtain ⟨x, hx⟩ := hσ
    exact ⟨x, fun idx => by rw [hx idx]; simp [σ]⟩
  have htransfer_back : ∀ x : EuclideanSpace ℝ (Fin m),
      ∃ y : EuclideanSpace ℝ (Fin d), ∀ idx : Fin (n + 1), y ∈ V idx ↔ x ∈ U idx := by
    intro x
    let σ : Finset (Fin (n + 1)) := Finset.univ.filter (fun idx => x ∈ U idx)
    have hσ : σ ∈ D := ⟨x, fun idx => by simp [σ]⟩
    obtain ⟨y, hy⟩ := (hVcodes σ).mp hσ
    exact ⟨y, fun idx => by rw [hy idx]; simp [σ]⟩
  have hK_closed : IsClosed K := isClosed_iInter fun a => (hVok (testIdx a)).1
  have hK_convex : Convex ℝ K := convex_iInter fun a => (hVok (testIdx a)).2
  have hP_convex : ∀ j : Fin m, Convex ℝ (P j) := fun j =>
    convex_iInter fun a => convex_iInter fun _ => (hVok (testIdx a)).2
  have hsub : ∀ j : Fin m, K ⊆ P j := by
    intro j y hy
    simp only [P, mem_iInter]
    exact fun a _ => mem_iInter.mp hy a
  have hpair : ∀ i j : Fin m, i ≠ j → P i ∩ P j ⊆ K := by
    rintro i j hij y ⟨hyi, hyj⟩
    obtain ⟨x, hx⟩ := htransfer y
    have hxP : ∀ (l : Fin m) (a : Fin k), a ∈ F l → (l = i ∨ l = j) → x ∈ U (testIdx a) := by
      intro l a ha hl
      rw [hx]
      rcases hl with rfl | rfl
      · exact mem_iInter₂.mp hyi a ha
      · exact mem_iInter₂.mp hyj a ha
    obtain ⟨a₀, ha₀⟩ := hF_nonempty i
    have hx_nonneg : ∀ l : Fin m, 0 ≤ x l :=
      ((hU_test a₀ x).mp (hxP i a₀ ha₀ (Or.inl rfl))).1
    have hx_le1 : ∀ l : Fin m, x l ≤ 1 := by
      intro l
      by_cases hli : l = i
      · subst hli
        obtain ⟨a, haF, haN⟩ := hF_incomp j l hij.symm
        exact ((hU_test a x).mp (hxP j a haF (Or.inr rfl))).2 l haN
      · obtain ⟨a, haF, haN⟩ := hF_incomp i l (Ne.symm hli)
        exact ((hU_test a x).mp (hxP i a haF (Or.inl rfl))).2 l haN
    refine mem_iInter.mpr fun a => (hx (testIdx a)).mp ?_
    exact (hU_test a x).mpr ⟨hx_nonneg, fun l _ => hx_le1 l⟩
  have hgate_trap : ∀ j : Fin m, P j ∩ (V gateIdx)ᶜ ⊆ K := by
    rintro j y ⟨hyj, hyng⟩
    obtain ⟨x, hx⟩ := htransfer y
    obtain ⟨a₀, ha₀⟩ := hF_nonempty j
    have hx0 : x ∈ U (testIdx a₀) := (hx (testIdx a₀)).mpr (mem_iInter₂.mp hyj a₀ ha₀)
    have hx_nonneg : ∀ l : Fin m, 0 ≤ x l := ((hU_test a₀ x).mp hx0).1
    have hx_sum_lt : ∑ l : Fin m, x l < 1 := by
      have hng : x ∉ U gateIdx := fun h => hyng ((hx gateIdx).mp h)
      rw [hU_gate] at hng
      linarith
    have hx_le1 : ∀ l : Fin m, x l ≤ 1 := by
      intro l
      have hsingle : x l ≤ ∑ l' : Fin m, x l' :=
        Finset.single_le_sum (fun l' _ => hx_nonneg l') (Finset.mem_univ l)
      linarith
    refine mem_iInter.mpr fun a => (hx (testIdx a)).mp ?_
    exact (hU_test a x).mpr ⟨hx_nonneg, fun l _ => hx_le1 l⟩
  have hdis : ∀ y ∈ K, y ∉ V barrIdx := by
    intro y hyK hyB
    obtain ⟨x, hx⟩ := htransfer y
    have hx_le1 : ∀ l : Fin m, x l ≤ 1 := by
      intro l
      obtain ⟨a, haN⟩ := hF_proper l
      have hxa : x ∈ U (testIdx a) := (hx (testIdx a)).mpr (mem_iInter.mp hyK a)
      exact ((hU_test a x).mp hxa).2 l haN
    have hsum_le : ∑ l : Fin m, x l ≤ (m : ℝ) := by
      calc ∑ l : Fin m, x l ≤ ∑ _l : Fin m, (1 : ℝ) := Finset.sum_le_sum fun l _ => hx_le1 l
        _ = (m : ℝ) := by simp
    have hxB : x ∈ U barrIdx := (hx barrIdx).mpr hyB
    rw [hU_barr] at hxB
    linarith
  have ho_ex : ∃ o : EuclideanSpace ℝ (Fin d), o ∈ K ∧ o ∉ V gateIdx := by
    obtain ⟨o, ho⟩ := htransfer_back (0 : EuclideanSpace ℝ (Fin m))
    refine ⟨o, mem_iInter.mpr fun a => (ho (testIdx a)).mpr ?_, fun h => ?_⟩
    · exact (hU_test a 0).mpr ⟨fun _ => le_rfl, fun _ _ => zero_le_one⟩
    · have h0g := (ho gateIdx).mp h
      rw [hU_gate] at h0g
      have hsum0 : ∑ j : Fin m, (0 : EuclideanSpace ℝ (Fin m)) j = 0 := by simp
      linarith
  obtain ⟨o, hoK, hong⟩ := ho_ex
  have hp_ex : ∀ j : Fin m, ∃ pj : EuclideanSpace ℝ (Fin d), pj ∈ P j ∧ pj ∈ V barrIdx := by
    intro j
    let xj : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun l : Fin m => if l = j then (m : ℝ) + 1 else 0)
    obtain ⟨pj, hpj⟩ := htransfer_back xj
    refine ⟨pj, mem_iInter₂.mpr fun a ha => (hpj (testIdx a)).mpr ?_, (hpj barrIdx).mpr ?_⟩
    · refine (hU_test a xj).mpr ⟨fun l => ?_, fun l haN => ?_⟩
      · change (0 : ℝ) ≤ (if l = j then (m : ℝ) + 1 else 0)
        split_ifs <;> positivity
      · have hlj : l ≠ j := fun h => haN (h ▸ ha)
        change (if l = j then (m : ℝ) + 1 else 0) ≤ 1
        simp [hlj]
    · rw [hU_barr]
      change (m : ℝ) + 1 ≤ ∑ l : Fin m, (if l = j then (m : ℝ) + 1 else 0)
      simp
  choose p hpP hpB using hp_ex
  have hstart : ∀ j : Fin m, p j ∈ preach K o := fun j =>
    preach_mono (hgate_trap j) o
      (pshort_outside (hP_convex j) (hsub j hoK) (hpP j) (hVok gateIdx).1 hong)
  have hind := petals_independent_with_origin hP_convex hK_convex hK_closed hsub hpair
    hoK hpP hstart (hVok barrIdx).2 hpB hdis
  have hcard := card_le_dim_add_one hind
  simp only [Fintype.card_option, Fintype.card_fin] at hcard
  exact Nat.le_of_succ_le_succ hcard

end Helpers

end NeuralCodeR1H2

theorem OMA.solution : OMA.R_neural_code_max_closed_dimension_grows_R1.H2 := by
  intro n hn
  by_cases hle : (n - 1).choose ((n - 1) / 2) ≤ n
  · refine ⟨NeuralCodeR1H2.simplexCode n, n, ?_, max_le le_rfl hle,
      NeuralCodeR1H2.simplexCode_realizable hn, fun d hd => NeuralCodeR1H2.simplexCode_dim_ge hd⟩
    change (∅ : Finset (Fin (n + 1))) ≠ Finset.univ
    intro h
    have : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ∈ (∅ : Finset (Fin (n + 1))) := by
      rw [h]; exact Finset.mem_univ _
    exact Finset.notMem_empty _ this
  · push Not at hle
    obtain ⟨D, hD0, hleast⟩ := NeuralCodeR1H2.sperner_code_exists hn hle
    exact ⟨D, (n - 1).choose ((n - 1) / 2), hD0, max_le (le_of_lt hle) le_rfl, hleast⟩
