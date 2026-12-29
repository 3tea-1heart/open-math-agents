import OMAStatements.S_mo_428945
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Sequences
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

-- Credit: @adamtaheri
-- Agent: Codex (gpt-6)
-- Source: https://mathoverflow.net/questions/428945
/-!
# Completing a packing from one closed octant

The representatives may be on a mirror, tangent to it, or strictly clear of
it, independently for each coordinate. This allows nonconstant degrees in
the seed. A wall tangent to a ball adds one contact with its own reflected
copy. For two different representatives at contact, each zero coordinate
of the first that is nonzero for the second independently doubles its
contribution. All other contacts are proved impossible.

The remaining steps ask for finite grid tests at every precision m,
with one size n and bound B. The masks Z (zeros), W (tangent walls),
and adjacency lists N may all change with m. Some choice recurs at
unbounded precision. Compactness gives exact contacts along a subsequence.
The gap 1/B prevents spurious contacts at its limit. Passing a single
test, however precise, cannot by itself certify existence.

For unit balls we prove the converse too. Translate an arbitrary packing
away from the walls and round down on the grid of denominator
D = 100 (B+1)^2 (m+1). The squared-distance error is at most 6B/D.
Thus symmetry can be exploited for smaller seeds without ruling out
asymmetric solutions. The degree-six check reconstructs Wegner's
240-ball packing from 36 nonnegative representatives.
-/

namespace OMA.R_mo_428945_R3

open OMA.S_mo_428945
open scoped symmDiff

/- Reflect in any subset of the coordinate planes, with no repeated
copies on the planes. A set of signs is represented by its negative axes. -/
set_option maxHeartbeats 4000000 in
theorem unfoldOctant {n k : ℕ} (c : Fin n → Space) (r : Fin n → ℝ)
    (hn : 0 < n) (hr : ∀ i, 0 < r i)
    (wall : ∀ i a, c i a = 0 ∨ r i ≤ c i a)
    (sep : ∀ i j, i ≠ j → r i + r j ≤ dist (c i) (c j))
    (deg : ∀ i, (∑ j : Fin n, if i = j then
      (Finset.univ.filter fun a => c i a = r i).card else
      if dist (c i) (c j) = r i + r j then
        2 ^ (Finset.univ.filter fun a => c i a = 0 ∧ c j a ≠ 0).card else 0) = k) :
    ∃ (m : ℕ) (p : Fin m → Space) (f : Fin m → Fin n),
      0 < m ∧ RegularPacking p (fun a => r (f a)) k := by
  classical
  let S (i : Fin n) := Finset.univ.filter fun a => c i a ≠ 0
  have ms (i : Fin n) (a : Fin 3) : a ∈ S i ↔ c i a ≠ 0 := by simp [S]
  have nonneg (i : Fin n) (a : Fin 3) : 0 ≤ c i a := by
    rcases wall i a with h | h
    · exact h.ge
    · exact (hr i).le.trans h
  let I := {z : Fin n × Finset (Fin 3) // z.2 ⊆ S z.1}
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let f (b : Fin m) := (e b).val.1
  let g (b : Fin m) := (e b).val.2
  have vg (b : Fin m) : g b ⊆ S (f b) := (e b).property
  have hm : 0 < m :=
    Fintype.card_pos_iff.mpr ⟨(⟨(⟨0, hn⟩, ∅), Finset.empty_subset _⟩ : I)⟩
  let p (b : Fin m) : Space := WithLp.toLp 2 (fun a => if a ∈ g b then -c (f b) a else c (f b) a)
  let R (b : Fin m) := r (f b)
  have row (b : Fin m) :
      (∀ d, b ≠ d → R b + R d ≤ dist (p b) (p d)) ∧
      (neighbors p R b).card = k := by
    let i := f b
    let mask (j : Fin n) := g b ∩ S j
    let D (d : Fin m) := g d ∆ mask (f d)
    have vm (j : Fin n) : mask j ⊆ S j := Finset.inter_subset_right
    have vd (d : Fin m) : D d ⊆ S (f d) :=
      Finset.symmDiff_subset_union.trans (Finset.union_subset (vg d) (vm _))
    have unique (d t : Fin m) (hf : f d = f t) (hd : D d = D t) : d = t := by
      have hg : g d = g t := by
        change g d ∆ mask (f d) = g t ∆ mask (f t) at hd
        rw [hf] at hd
        simpa only [symmDiff_symmDiff_cancel_right] using
          congrArg (fun z => z ∆ mask (f t)) hd
      exact e.injective (Subtype.ext (Prod.ext hf hg))
    have realize (j : Fin n) (t : Finset (Fin 3)) (ht : t ⊆ S j) :
        ∃ d, f d = j ∧ D d = t := by
      let z : I := ⟨(j, t ∆ mask j),
        Finset.symmDiff_subset_union.trans (Finset.union_subset ht (vm j))⟩
      obtain ⟨d, hd⟩ := e.surjective z
      have h : f d = j := congrArg (fun v : I => v.val.1) hd
      have q : g d = t ∆ mask j := congrArg (fun v : I => v.val.2) hd
      exact ⟨d, h, by rw [show D d = g d ∆ mask (f d) from rfl, h, q,
        symmDiff_symmDiff_cancel_right]⟩
    have zero : D b = ∅ := by
      exact Finset.symmDiff_eq_empty.mpr (Finset.inter_eq_left.mpr (vg b)).symm
    have formula (d : Fin m) : dist (p b) (p d) ^ 2 = dist (c i) (c (f d)) ^ 2 +
        4 * ∑ a ∈ D d, c i a * c (f d) a := by
      have rewriteSum : (∑ a ∈ D d, c i a * c (f d) a) =
          ∑ a, if a ∈ D d then c i a * c (f d) a else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, rewriteSum]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      simp only [p, Real.dist_eq, sq_abs, D, mask, Finset.mem_symmDiff,
        Finset.mem_inter, ms, i]
      by_cases hz : c (f d) a = 0
      · simp [hz]
      · by_cases hx : a ∈ g b <;> by_cases hy : a ∈ g d <;> simp [hx, hy, hz] <;> ring
    have own (d : Fin m) (hf : f d = i) (hbd : b ≠ d) :
        R b + R d ≤ dist (p b) (p d) ∧
        (dist (p b) (p d) = R b + R d ↔ ∃ a, c i a = r i ∧ D d = {a}) := by
      have ne : D d ≠ ∅ := fun he => hbd (unique b d hf.symm (zero.trans he.symm))
      have one : 1 ≤ (D d).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)
      have low (a) (ha : a ∈ D d) : r i ≤ c i a :=
        (wall i a).resolve_left ((ms i a).mp (hf ▸ vd d ha))
      have bound : ((D d).card : ℝ) * (r i) ^ 2 ≤ ∑ a ∈ D d, c i a * c i a := by
        have q := Finset.sum_le_sum (s := D d) (f := fun _ => (r i)^2)
          (g := fun a => c i a * c i a) fun a ha => by
            rw [sq]
            exact mul_self_le_mul_self (hr i).le (low a ha)
        simpa only [Finset.sum_const, nsmul_eq_mul] using q
      have eq := formula d
      rw [hf, dist_self] at eq
      change r i + r (f d) ≤ _ ∧ (dist (p b) (p d) = r i + r (f d) ↔ _)
      rw [hf]
      have hpos := hr i
      constructor
      · apply (sq_le_sq₀ (add_pos hpos hpos).le dist_nonneg).mp
        have one' : (1 : ℝ) ≤ (D d).card := by exact_mod_cast one
        nlinarith only [eq, bound, mul_le_mul_of_nonneg_right one' (sq_nonneg (r i))]
      constructor
      · intro t
        have card : (D d).card = 1 := by
          by_contra h
          have two : 2 ≤ (D d).card := by omega
          have two' : (2 : ℝ) ≤ (D d).card := by exact_mod_cast two
          rw [t] at eq
          nlinarith only [eq, bound, mul_le_mul_of_nonneg_right two' (sq_nonneg (r i)),
            sq_pos_of_pos hpos]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp card
        refine ⟨a, ?_, ha⟩
        rw [t, ha, Finset.sum_singleton] at eq
        exact (sq_eq_sq₀ (nonneg i a) hpos.le).mp (by nlinarith only [eq])
      · rintro ⟨a, h, ha⟩
        rw [ha, Finset.sum_singleton, h] at eq
        exact (sq_eq_sq₀ dist_nonneg (add_pos hpos hpos).le).mp (by nlinarith only [eq])
    let free (j : Fin n) := Finset.univ.filter fun a => c i a = 0 ∧ c j a ≠ 0
    have other (d : Fin m) (hf : i ≠ f d) :
        R b + R d ≤ dist (p b) (p d) ∧
        (dist (p b) (p d) = R b + R d ↔
          dist (c i) (c (f d)) = r i + r (f d) ∧ D d ⊆ free (f d)) := by
      have nn (a : Fin 3) (_ : a ∈ D d) : 0 ≤ c i a * c (f d) a :=
        mul_nonneg (nonneg i a) (nonneg _ a)
      have base := sep i (f d) hf
      have pos : 0 ≤ R b + R d := (add_pos (hr i) (hr (f d))).le
      have hsq : (R b + R d)^2 ≤ dist (c i) (c (f d))^2 :=
        (sq_le_sq₀ pos dist_nonneg).mpr base
      have ns := Finset.sum_nonneg nn
      have eq := formula d
      constructor
      · exact (sq_le_sq₀ pos dist_nonneg).mp (by linarith only [eq, hsq, ns])
      constructor
      · intro t
        rw [t] at eq
        refine ⟨(sq_eq_sq₀ dist_nonneg pos).mp (by linarith only [eq, hsq, ns]), ?_⟩
        intro a ha
        have hz : (∑ a ∈ D d, c i a * c (f d) a) = 0 := by linarith only [eq, hsq, ns]
        have v := (ms (f d) a).mp (vd d ha)
        have w := (Finset.sum_eq_zero_iff_of_nonneg nn).mp hz a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mul_eq_zero.mp w).resolve_right v, v⟩
      · rintro ⟨hd, hu⟩
        have hz : (∑ a ∈ D d, c i a * c (f d) a) = 0 := by
          apply Finset.sum_eq_zero
          intro a ha
          exact mul_eq_zero_of_left (Finset.mem_filter.mp (hu ha)).2.1 _
        rw [hz, hd, mul_zero, add_zero] at eq
        exact (sq_eq_sq₀ dist_nonneg pos).mp eq
    constructor
    · intro d h
      by_cases hf : i = f d
      · exact (own d hf.symm h).1
      · exact (other d hf).1
    have fiber (j : Fin n) (T : Finset (Finset (Fin 3))) (ht : ∀ t ∈ T, t ⊆ S j)
        (he : ∀ d, f d = j → (b ≠ d ∧ dist (p b) (p d) = R b + R d ↔ D d ∈ T)) :
        ((neighbors p R b).filter fun d => f d = j).card = T.card := by
      have mem (d) : d ∈ (neighbors p R b).filter (fun d => f d = j) ↔
          (b ≠ d ∧ dist (p b) (p d) = R b + R d) ∧ f d = j := by
        simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      apply Finset.card_bij (fun d _ => D d)
      · intro d hd
        obtain ⟨h, h'⟩ := (mem d).mp hd
        exact (he d h').mp h
      · intro d hd t tt eq
        exact unique d t (((mem d).mp hd).2.trans ((mem t).mp tt).2.symm) eq
      · intro t tt
        obtain ⟨d, hd, eq⟩ := realize j t (ht _ tt)
        exact ⟨d, (mem d).mpr ⟨(he d hd).mpr (eq.symm ▸ tt), hd⟩, eq⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), ← deg i]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      let W := Finset.univ.filter fun a => c i a = r i
      let single := fun a : Fin 3 => ({a} : Finset (Fin 3))
      have inj : Function.Injective single := by
        intro a t h
        simpa [single] using h
      refine (fiber i (W.image single) ?_ ?_).trans (Finset.card_image_of_injective W inj)
      · intro t ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
        apply Finset.singleton_subset_iff.mpr
        exact (ms i a).mpr (by rw [(Finset.mem_filter.mp ha).2]; exact (hr i).ne')
      · intro d hf
        constructor
        · rintro ⟨h, hdist⟩
          obtain ⟨a, ha, hv⟩ := (own d hf h).2.mp hdist
          exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hv.symm⟩
        · intro ht
          obtain ⟨a, ha, hv⟩ := Finset.mem_image.mp ht
          have h : b ≠ d := by
            rintro rfl
            rw [zero] at hv
            exact Finset.singleton_ne_empty _ hv
          exact ⟨h, (own d hf h).2.mpr ⟨a, (Finset.mem_filter.mp ha).2, hv.symm⟩⟩
    · rw [if_neg hij]
      by_cases touch : dist (c i) (c j) = r i + r j
      · rw [if_pos touch]
        refine (fiber j (free j).powerset ?_ ?_).trans (Finset.card_powerset (free j))
        · intro t ht a ha
          exact (ms j a).mpr (Finset.mem_filter.mp (Finset.mem_powerset.mp ht ha)).2.2
        · intro d hf
          have ne : i ≠ f d := fun eq => hij (eq.trans hf)
          have h : b ≠ d := fun eq => ne (congrArg f eq)
          rw [and_iff_right h, (other d ne).2, hf, and_iff_right touch, Finset.mem_powerset]
      · rw [if_neg touch]
        refine (fiber j ∅ (by simp) ?_).trans Finset.card_empty
        intro d hf
        have ne : i ≠ f d := fun eq => hij (eq.trans hf)
        rw [(other d ne).2, hf]
        simp [touch]
  exact ⟨m,p,f,hm,fun b => hr (f b),fun b => (row b).1,fun b => (row b).2⟩

open Filter Topology

/- A fixed pair graph and two masks per seed suffice. The error is on
squared distances. A strictly positive buffer is essential for preserving
noncontacts and wall labels on passage to a convergent subsequence. -/
set_option maxHeartbeats 4000000 in
theorem ofRationalApproximations {n k : ℕ} (B δ : ℚ) (hn : 0 < n) (hδ : 0 < δ)
    (Z W : Fin n → Finset (Fin 3)) (N : Fin n → Finset (Fin n))
    (rows : ∀ i, (∑ j : Fin n, if i = j then (W i).card else
      if j ∈ N i then 2 ^ (Z i \ Z j).card else 0) = k)
    (data : ∀ m : ℕ, ∃ (x : Fin n → Fin 3 → ℚ) (r : Fin n → ℚ),
      (∀ i, 1 ≤ r i ∧ r i ≤ B ∧ (k ≠ 11 → r i = 1)) ∧
      (∀ i a, 0 ≤ x i a ∧ x i a ≤ B ∧
        (a ∈ Z i → x i a = 0) ∧ (a ∈ W i → x i a = r i) ∧
        (a ∉ Z i → a ∉ W i → r i + δ ≤ x i a)) ∧
      ∀ i j, i ≠ j →
        let q := (∑ a, (x i a - x j a)^2) - (r i + r j)^2
        if j ∈ N i then |q| ≤ ((↑(m+1) : ℚ)⁻¹) else δ ≤ q) :
    ∃ (l : ℕ) (p : Fin l → Space) (s : Fin l → ℝ),
      0 < l ∧ RegularPacking p s k ∧ (k ≠ 11 → s = fun _ => 1) := by
  classical
  choose X R checks using data
  let A (m : ℕ) : (Fin n → Fin 3 → ℝ) × (Fin n → ℝ) :=
    (fun i a => (X m i a : ℝ), fun i => (R m i : ℝ))
  have box (m : ℕ) : A m ∈ Set.Icc 0 ((fun _ _ => (B : ℝ)), fun _ => (B : ℝ)) := by
    constructor
    · constructor
      · intro i a
        exact Rat.cast_nonneg.mpr ((checks m).2.1 i a).1
      · intro i
        exact Rat.cast_nonneg.mpr (le_trans zero_le_one ((checks m).1 i).1)
    · constructor
      · intro i a
        exact Rat.cast_le.mpr ((checks m).2.1 i a).2.1
      · intro i
        exact Rat.cast_le.mpr ((checks m).1 i).2.1
  obtain ⟨z, _, φ, mono, lim⟩ := isCompact_Icc.tendsto_subseq box
  let c (i : Fin n) : Space := WithLp.toLp 2 (z.1 i)
  let r := z.2
  have hx (i a) : Tendsto (fun m => (X (φ m) i a : ℝ)) atTop (𝓝 (c i a)) :=
    by
      have ti := tendsto_pi_nhds.mp lim.fst_nhds i
      have ta := tendsto_pi_nhds.mp ti a
      exact ta
  have hr (i) : Tendsto (fun m => (R (φ m) i : ℝ)) atTop (𝓝 (r i)) :=
    tendsto_pi_nhds.mp lim.snd_nhds i
  have pos (i) : 0 < r i := by
    apply lt_of_lt_of_le zero_lt_one
    exact ge_of_tendsto' (hr i) fun m => by exact_mod_cast ((checks (φ m)).1 i).1
  have eqLim {x y : ℕ → ℝ} {u v : ℝ} (tx : Tendsto x atTop (𝓝 u))
      (ty : Tendsto y atTop (𝓝 v)) (he : ∀ m, x m = y m) : u = v := by
    rw [funext he] at tx
    exact tendsto_nhds_unique tx ty
  have delta : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have labels (i a) : (c i a = 0 ∨ r i ≤ c i a) ∧
      (c i a = 0 ↔ a ∈ Z i) ∧ (c i a = r i ↔ a ∈ W i) := by
    have hz (ha : a ∈ Z i) : c i a = 0 :=
      eqLim (hx i a) tendsto_const_nhds fun m => by
        exact_mod_cast ((checks (φ m)).2.1 i a).2.2.1 ha
    have hw (ha : a ∈ W i) : c i a = r i :=
      eqLim (hx i a) (hr i) fun m => by
        exact_mod_cast ((checks (φ m)).2.1 i a).2.2.2.1 ha
    by_cases zero : a ∈ Z i
    · have ne : c i a ≠ r i := by rw [hz zero]; exact (pos i).ne
      exact ⟨Or.inl (hz zero), iff_of_true (hz zero) zero, iff_of_false ne (ne ∘ hw)⟩
    by_cases one : a ∈ W i
    · have ne : c i a ≠ 0 := by rw [hw one]; exact (pos i).ne'
      exact ⟨Or.inr (hw one).ge, iff_of_false ne zero, iff_of_true (hw one) one⟩
    have h : r i + (δ : ℝ) ≤ c i a :=
      le_of_tendsto_of_tendsto' ((hr i).add tendsto_const_nhds) (hx i a) fun m => by
        exact_mod_cast ((checks (φ m)).2.1 i a).2.2.2.2 zero one
    have gt : r i < c i a := by linarith only [h,delta]
    exact ⟨Or.inr gt.le, iff_of_false ((pos i).trans gt).ne' zero, iff_of_false gt.ne' one⟩
  have pair (i j : Fin n) (ne : i ≠ j) :
      r i + r j ≤ dist (c i) (c j) ∧ (dist (c i) (c j) = r i + r j ↔ j ∈ N i) := by
    let q (m : ℕ) : ℚ := (∑ a, (X (φ m) i a - X (φ m) j a)^2) -
      (R (φ m) i + R (φ m) j)^2
    have t : Tendsto (fun m => (q m : ℝ)) atTop
        (𝓝 (dist (c i) (c j)^2 - (r i + r j)^2)) := by
      rw [EuclideanSpace.dist_sq_eq]
      simp only [Real.dist_eq, sq_abs, q]
      simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_sum, Rat.cast_pow]
      apply Tendsto.sub _ (((hr i).add (hr j)).pow 2)
      apply tendsto_finsetSum
      intro a _
      exact ((hx i a).sub (hx j a)).pow 2
    have facts (m : ℕ) :
        if j ∈ N i then |q m| ≤ (↑(φ m + 1) : ℚ)⁻¹ else δ ≤ q m :=
      (checks (φ m)).2.2 i j ne
    have lp := (add_pos (pos i) (pos j)).le
    by_cases edge : j ∈ N i
    · have inc : StrictMono (fun m => φ m + 1) := fun _ _ h => Nat.succ_lt_succ (mono h)
      have err : Tendsto (fun m => ((↑(φ m + 1) : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp inc.tendsto_atTop)
      have h : |dist (c i) (c j)^2 - (r i + r j)^2| ≤ 0 :=
        le_of_tendsto_of_tendsto' t.abs err fun m => by
          have bound := facts m
          rw [if_pos edge] at bound
          simpa only [Rat.cast_abs, Rat.cast_inv, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr bound
      have eq := (sq_eq_sq₀ dist_nonneg lp).mp (sub_eq_zero.mp (abs_nonpos_iff.mp h))
      exact ⟨eq.ge, iff_of_true eq edge⟩
    · have h : (δ : ℝ) ≤ dist (c i) (c j)^2 - (r i + r j)^2 :=
        ge_of_tendsto' t fun m => by
          have bound := facts m
          rw [if_neg edge] at bound
          exact_mod_cast bound
      have gt : r i + r j < dist (c i) (c j) :=
        (sq_lt_sq₀ lp dist_nonneg).mp (by linarith only [delta,h])
      exact ⟨gt.le, iff_of_false gt.ne' edge⟩
  have deg (i) : (∑ j : Fin n, if i = j then (Finset.univ.filter fun a => c i a = r i).card
      else if dist (c i) (c j) = r i + r j then
        2 ^ (Finset.univ.filter fun a => c i a = 0 ∧ c j a ≠ 0).card else 0) = k := by
    rw [← rows i]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · rw [if_pos h, if_pos h]
      apply congrArg Finset.card
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, (labels i a).2.2]
    · have sub : (Finset.univ.filter fun a => c i a = 0 ∧ c j a ≠ 0) = Z i \ Z j := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Finset.mem_sdiff,
          (labels i a).2.1, (labels j a).2.1]
      simp only [if_neg h, (pair i j h).2, sub]
  obtain ⟨l, p, f, hl, hp⟩ := unfoldOctant c r hn pos (fun i a => (labels i a).1)
    (fun i j h => (pair i j h).1) deg
  refine ⟨l, p, fun b => r (f b), hl, hp, ?_⟩
  intro h
  funext b
  apply eqLim (hr (f b)) tendsto_const_nhds
  intro m
  exact_mod_cast ((checks (φ m)).1 (f b)).2.2 h

/- The graphs and wall labels can change with the grid. An infinite
subsequence has identical combinatorics. On this subsequence it suffices
to choose any precision greater than or equal to the requested one. -/
set_option maxHeartbeats 1600000 in
theorem varyingPatterns {n k : ℕ} (B δ : ℚ) (hn : 0 < n) (hδ : 0 < δ)
    (data : ∀ m : ℕ,
      ∃ (Z W : Fin n → Finset (Fin 3)) (N : Fin n → Finset (Fin n)),
      (∀ i, (∑ j : Fin n, if i = j then (W i).card else
        if j ∈ N i then 2 ^ (Z i \ Z j).card else 0) = k) ∧
      ∃ (x : Fin n → Fin 3 → ℚ) (r : Fin n → ℚ),
      (∀ i, 1 ≤ r i ∧ r i ≤ B ∧ (k ≠ 11 → r i = 1)) ∧
      (∀ i a, 0 ≤ x i a ∧ x i a ≤ B ∧
        (a ∈ Z i → x i a = 0) ∧ (a ∈ W i → x i a = r i) ∧
        (a ∉ Z i → a ∉ W i → r i + δ ≤ x i a)) ∧
      ∀ i j, i ≠ j →
        let q := (∑ a, (x i a - x j a)^2) - (r i + r j)^2
        if j ∈ N i then |q| ≤ ((↑(m+1) : ℚ)⁻¹) else δ ≤ q) :
    ∃ (l : ℕ) (p : Fin l → Space) (s : Fin l → ℝ),
      0 < l ∧ RegularPacking p s k ∧ (k ≠ 11 → s = fun _ => 1) := by
  classical
  choose Z W N checks using data
  let labels := fun m => (Z m,W m,N m)
  obtain ⟨⟨z,w,t⟩, inf⟩ := Finite.exists_infinite_fiber labels
  have repeatable (m : ℕ) : ∃ l, m ≤ l ∧ Z l = z ∧ W l = w ∧ N l = t := by
    obtain ⟨l,h,e⟩ := (Set.infinite_coe_iff.mp inf).exists_notMem_finset (Finset.range m)
    change (Z l,W l,N l) = (z,w,t) at h
    exact ⟨l, le_of_not_gt (fun h => e (Finset.mem_range.mpr h)), by simpa using h⟩
  obtain ⟨u,_,hz,hw,ht⟩ := repeatable 0
  subst z w t
  apply ofRationalApproximations B δ hn hδ (Z u) (W u) (N u) (checks u).1
  intro m
  obtain ⟨l,le,ez,ew,et⟩ := repeatable m
  obtain ⟨x,r,hr,hx,hp⟩ := (checks l).2
  rw [ez,ew] at hx
  rw [et] at hp
  refine ⟨x,r,hr,hx,?_⟩
  intro i j h
  have v := hp i j h
  dsimp only at v ⊢
  by_cases touch : j ∈ N u i
  · rw [if_pos touch] at v ⊢
    apply v.trans
    have a : (0:ℚ) < ↑(m+1) := by exact_mod_cast Nat.succ_pos m
    have b : (0:ℚ) < ↑(l+1) := by exact_mod_cast Nat.succ_pos l
    exact (inv_le_inv₀ b a).mpr (by exact_mod_cast Nat.succ_le_succ le)
  · rw [if_neg touch] at v ⊢
    exact v

theorem gridBound (B D : ℕ) (hd : 0 < D) (q : Fin (B*D+1)) :
    0 ≤ (q.val : ℚ)/D ∧ (q.val : ℚ)/D ≤ B := by
  have h : (0 : ℚ) < D := by exact_mod_cast hd
  refine ⟨div_nonneg (Nat.cast_nonneg _) h.le, (div_le_iff₀ h).mpr ?_⟩
  exact_mod_cast Nat.le_of_lt_succ q.isLt

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-428945.R2.lean (via LTS Wiki)
-- Credit: @damred for the original 240 coordinates, radical arithmetic and lower bounds.
-- G. Wegner's example reported by Fejes Tóth and Harborth (1987), page 79 and Fig. 1.
-- https://real-j.mtak.hu/5464/1/StudScientMath_22.pdf#page=85
-- This table retains just the 36 nonnegative representatives. The checks below
-- use exact squared distances and the weighted rows, without an auxiliary table.
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem six : ∃ (n : ℕ) (c : Fin n → Space),
    0 < n ∧ RegularPacking c (fun _ => 1) 6 := by
  let Q := ℤ × ℤ × ℤ × ℤ
  let P := Q × Q × Q
  let sub (x y : Q) : Q := (x.1-y.1,x.2.1-y.2.1,x.2.2.1-y.2.2.1,x.2.2.2-y.2.2.2)
  let add (x y : Q) : Q := (x.1+y.1,x.2.1+y.2.1,x.2.2.1+y.2.2.1,x.2.2.2+y.2.2.2)
  let sq (p : Q) : Q :=
   let a:=p.1; let b:=p.2.1; let c:=p.2.2.1; let d:=p.2.2.2
   (a*a+2*b*b+5*c*c+10*d*d,2*a*b+10*c*d,2*a*c+4*b*d,2*a*d+2*b*c)
  let d2 (p q : P) : Q := add (sq (sub p.1 q.1)) (add (sq (sub p.2.1 q.2.1)) (sq (sub p.2.2 q.2.2)))
  let low (x : Q) : ℤ := 1000*x.1 + (1414*x.2.1+min x.2.1 0) +
   (2236*x.2.2.1+min x.2.2.1 0)+(3162*x.2.2.2+min x.2.2.2 0)
  let target : Q := (64,0,0,0)
  let val (x : Q) : ℝ := x.1+x.2.1*Real.sqrt 2+x.2.2.1*Real.sqrt 5+x.2.2.2*(Real.sqrt 2*Real.sqrt 5)
  have sub_val (x y : Q) : val (sub x y)=val x-val y := by
    simp [val,sub];ring
  have add_val (x y : Q) : val (add x y)=val x+val y := by
    simp [val,add];ring
  have sq_val (x : Q) : val (sq x)=(val x)^2 := by
    simp [val,sq]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    ring
  have lower_val (x : Q) : (low x:ℝ)  ≤  1000*val x := by
    have B : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    have C : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
    have D : (Real.sqrt 2*Real.sqrt 5)^2=10 := by rw[mul_pow,B,C];norm_num
    have h (s : ℝ) (hp:0 ≤ s) (sqv m : ℤ) (hs : s^2=sqv)
        (lb:(m:ℝ)^2 ≤ 1000000*sqv) (hb:(0:ℝ) ≤ m) (ub:1000000*(sqv:ℝ) ≤ ((m:ℝ)+1)^2) :
        (m:ℝ)  ≤  1000*s ∧ 1000*s  ≤  (m:ℝ)+1 := by
      constructor
      · by_contra! hlt
        have hh := mul_pos (sub_pos.mpr hlt) (show 0 < (m:ℝ)+1000*s by linarith)
        nlinarith only [hh,lb,hs]
      · by_contra! hlt
        have hh := mul_pos (sub_pos.mpr hlt) (show 0 < 1000*s+((m:ℝ)+1) by linarith)
        nlinarith only [hh,ub,hs]
    have bb := h _ (Real.sqrt_nonneg 2) 2 1414 B (by norm_num) (by norm_num) (by norm_num)
    have cc := h _ (Real.sqrt_nonneg 5) 5 2236 C (by norm_num) (by norm_num) (by norm_num)
    have dd := h _ (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg 5)) 10 3162 D
      (by norm_num) (by norm_num) (by norm_num)
    have weighted (t : ℤ) (lb : ℤ) (s : ℝ) (L:(lb:ℝ) ≤ 1000*s) (U:1000*s ≤ (lb:ℝ)+1) :
        ((lb*t+min t 0 : ℤ):ℝ) ≤ 1000*((t:ℝ)*s) := by
      by_cases hz:0 ≤ t
      · rw[min_eq_right hz];push_cast; nlinarith [mul_le_mul_of_nonneg_right L (show 0 ≤ (t:ℝ) by exact_mod_cast hz)]
      · have tz:t ≤ 0:=by omega
        rw[min_eq_left tz];push_cast;nlinarith [mul_le_mul_of_nonpos_right U (show (t:ℝ) ≤ 0 by exact_mod_cast tz)]
    have l:=weighted x.2.1 1414 _ bb.1 bb.2;have m:=weighted x.2.2.1 2236 _ cc.1 cc.2
    have r:=weighted x.2.2.2 3162 _ dd.1 dd.2
    simp only [low,Int.cast_add,Int.cast_mul,Int.cast_ofNat,val] at *
    linarith
  let pos (x : P) : EuclideanSpace ℝ (Fin 3) := !₂[val x.1/4,val x.2.1/4,val x.2.2/4]
  have distance (x y : P) : 16*(dist (pos x) (pos y))^2 = val (d2 x y) := by
    rw[EuclideanSpace.dist_sq_eq]
    simp [d2,add_val,sq_val,sub_val,Fin.sum_univ_succ,Real.dist_eq,pos]
    ring
  let data : ℕ := 945275482419788200502724239648026525865931156340389001103904528391440852713658450571873678771518442828301962612634738390249552897689716268407375663840145545281774679479459548443465995012428726787692684745423155716802316650377986450786867563083028656946974086302238391165342989012161513000241264188459036085364489551305423851076035016923659019402078420504162654865046157930765843291994753471043403339693082166361539361766066613551266948564304247565399592349380771721372463776374652050791787911564897351299985248660340086805750678192362085388081998844075523558430654257327628409289014520651940891662396603220059767604936088016892980845775341664808058561325269189417307500780587243921777441075620050264148056558851556162224951025963662523001297401358508252318153895164498117205821472
  let unpack (n k : ℕ) : ℤ := ((n >>> (6*k)) % 64:ℕ) - (32:ℤ)
  let up4 (n k : ℕ) : Q := (unpack n k, unpack n (k+1), unpack n (k+2), unpack n (k+3))
  let loc (i : ℕ) : P :=
   let n:=data >>> (72*i)
   (up4 n 0,up4 n 4,up4 n 8)
  let Z : Q := (0,0,0,0)
  let U : Q := (4,0,0,0)
  let coord (i : Fin 36) (a : Fin 3) : Q :=
    let x := loc i.val
    ![x.1, x.2.1, x.2.2] a
  let c (i : Fin 36) := pos (loc i.val)
  let good (i : Fin 36) (a : Fin 3) :=
    let x := coord i a
    x == Z || x == U || decide (4000 < low x)
  let ok (i j : Fin 36) :=
    let q := d2 (loc i.val) (loc j.val)
    i == j || q == target || decide (64000 < low q)
  let entry (i j : Fin 36) : ℕ :=
    if i = j then
      (List.ofFn (fun a : Fin 3 => if coord i a = U then 1 else 0)).sum
    else if d2 (loc i.val) (loc j.val) = target then
      2 ^ (List.ofFn (fun a : Fin 3 =>
        if coord i a = Z ∧ coord j a ≠ Z then (1:ℕ) else 0)).sum
    else 0
  let row (i : Fin 36) : Bool :=
    (List.finRange 3).all (good i) && (List.finRange 36).all (ok i) &&
      ((List.ofFn (entry i)).sum == 6)
  have allrows : (List.finRange 36).all row = true := by decide +kernel
  have facts (i : Fin 36) :
      ((∀ a, good i a = true) ∧ (∀ j, ok i j = true)) ∧ (∑ j, entry i j) = 6 := by
    have h := List.all_eq_true.mp allrows i (List.mem_finRange i)
    simpa only [row, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
      beq_iff_eq, List.sum_ofFn] using h
  have readCoord (i : Fin 36) (a : Fin 3) : c i a = val (coord i a) / 4 := by
    fin_cases a <;> rfl
  have tags (i : Fin 36) (a : Fin 3) :
      (c i a = 0 ∨ 1 ≤ c i a) ∧ (c i a = 0 ↔ coord i a = Z) ∧
      (c i a = 1 ↔ coord i a = U) := by
    rw [readCoord]
    have t := (facts i).1.1 a
    simp only [good, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at t
    rcases t with (h|h)|h
    · rw [h]
      norm_num [val,Z,U]
      decide
    · rw [h]
      norm_num [val,U,Z]
      decide
    · have l := lower_val (coord i a)
      have hh : (4000 : ℝ) < low (coord i a) := by exact_mod_cast h
      have gt : 1 < val (coord i a)/4 := by linarith only [hh,l]
      have nz : coord i a ≠ Z := by intro q; rw [q] at gt; norm_num [Z,val] at gt
      have nu : coord i a ≠ U := by intro q; rw [q] at gt; norm_num [U,val] at gt
      have n0 := (lt_trans (by norm_num : (0 : ℝ) < 1) gt).ne'
      simp [nz,nu,n0,gt.ne',gt.le]
  have pair (i j : Fin 36) (ne : i ≠ j) :
      1+1 ≤ dist (c i) (c j) ∧ (dist (c i) (c j) = 1+1 ↔ d2 (loc i.val) (loc j.val) = target) := by
    have eq : 16 * dist (c i) (c j)^2 = val (d2 (loc i.val) (loc j.val)) := distance _ _
    by_cases hit : d2 (loc i.val) (loc j.val) = target
    · rw [hit] at eq
      norm_num [target,val] at eq
      have h : dist (c i) (c j) = 1+1 := by
        nlinarith only [eq, (dist_nonneg : 0 ≤ dist (c i) (c j))]
      exact ⟨h.ge, iff_of_true h hit⟩
    · have hh := (facts i).1.2 j
      have lowbound : 64000 < low (d2 (loc i.val) (loc j.val)) := by simpa [ok,ne,hit] using hh
      have l : (64000:ℝ) < low (d2 (loc i.val) (loc j.val)) := by exact_mod_cast lowbound
      have gt : 1+1 < dist (c i) (c j) := by
        by_contra! bad
        have b := mul_self_le_mul_self (dist_nonneg : 0 ≤ dist (c i) (c j)) bad
        nlinarith only [eq, b, l, lower_val (d2 (loc i.val) (loc j.val))]
      exact ⟨gt.le, iff_of_false gt.ne' hit⟩
  have deg (i : Fin 36) : (∑ j : Fin 36, if i = j then
      (Finset.univ.filter fun a => c i a = 1).card else
      if dist (c i) (c j) = 1+1 then
        2 ^ (Finset.univ.filter fun a => c i a = 0 ∧ c j a ≠ 0).card else 0) = 6 := by
    rw [← (facts i).2]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · simp only [entry, if_pos h, List.sum_ofFn, fun a => (tags i a).2.2,
        Finset.sum_boole, Nat.cast_id]
    · simp only [entry, if_neg h, (pair i j h).2, List.sum_ofFn, ne_eq,
        fun a => (tags i a).2.1, fun a => (tags j a).2.1, Finset.sum_boole, Nat.cast_id]
  obtain ⟨m,p,f,hm,hp⟩ := unfoldOctant c (fun _ => 1) (by decide)
    (fun _ => zero_lt_one) (fun i a => (tags i a).1) (fun i j h => (pair i j h).1) deg
  exact ⟨m,p,hm,hp⟩

/- For unit balls the finite tests lose no witnesses. Translation puts
an arbitrary packing away from all three walls. With empty wall masks,
the ordinary contact graph gives the rows. Rounding the coordinates
down changes one difference by at most one mesh interval. -/
theorem meshError (B D : ℕ) (x y u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (xb : x ≤ B) (yb : y ≤ B) (ux : u ≤ x) (vy : v ≤ y)
    (xu : x ≤ u + 1 / (D : ℝ)) (yv : y ≤ v + 1 / (D : ℝ)) :
    |(u-v)^2 - (x-y)^2| ≤ 2 * (B : ℝ) / D := by
  have h : |(u-v)+(x-y)| ≤ 2 * (B : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have g : |(u-v)-(x-y)| ≤ 1 / (D : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  rw [sq_sub_sq, abs_mul, div_eq_mul_inv]
  have b := mul_le_mul h g (abs_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  simpa only [one_div] using b

theorem roundOne (B D : ℕ) (hd : 0 < D) (x : ℝ) (lo : 3 ≤ x) (hi : x ≤ B) :
    ∃ t : Fin (B*D+1), 2 ≤ ((t.val : ℚ)/D : ℚ) ∧
      (t.val : ℝ)/D ≤ x ∧ x ≤ (t.val : ℝ)/D + 1/(D : ℝ) := by
  let t := ⌊x * D⌋₊
  have h : 0 < (D : ℝ) := by exact_mod_cast hd
  have g : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D from hd)
  have le : (t : ℝ) ≤ x * D := Nat.floor_le (mul_nonneg (by linarith) h.le)
  have lt : x * D < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb : t ≤ B * D := by
    exact_mod_cast le.trans (mul_le_mul_of_nonneg_right hi h.le)
  refine ⟨⟨t, Nat.lt_succ_of_le hb⟩, ?_, (div_le_iff₀ h).mpr le, ?_⟩
  · have l : (2:ℝ) * D ≤ t := by
      linarith only [mul_le_mul_of_nonneg_right lo h.le, g, lt]
    apply (le_div_iff₀ (show (0:ℚ) < D by exact_mod_cast hd)).mpr
    change (2 : ℚ) * D ≤ t
    exact_mod_cast l
  · rw [← add_div]
    exact (le_div_iff₀ h).mpr lt.le


set_option maxHeartbeats 2200000 in
theorem unitTests {k n : ℕ} (c : Fin n → Space) (hn : 0 < n)
    (hp : RegularPacking c (fun _ => 1) k) :
  ∃ (n B : ℕ), 0 < n ∧ 0 < B ∧ ∀ m : ℕ,
    let D := 100 * (B+1) * (B+1) * (m+1)
    ∃ (Z W : Fin n → Finset (Fin 3)) (N : Fin n → Finset (Fin n))
      (X : Fin n → Fin 3 → Fin (B*D+1)),
      let x := fun i a => ((X i a).val : ℚ) / D
      (∀ i, (∑ j : Fin n, if i = j then (W i).card else
        if j ∈ N i then 2 ^ (Z i \ Z j).card else 0) = k) ∧
      (∀ i a, (a ∈ Z i → x i a = 0) ∧ (a ∈ W i → x i a = (1 : ℚ)) ∧
        (a ∉ Z i → a ∉ W i → (1 : ℚ) + (B : ℚ)⁻¹ ≤ x i a)) ∧
      ∀ i j, i ≠ j →
        let q := (∑ a, (x i a - x j a)^2) - ((1 : ℚ) + (1 : ℚ))^2
        if j ∈ N i then |q| ≤ ((↑(m+1) : ℚ)⁻¹) else (B : ℚ)⁻¹ ≤ q := by
  classical
  obtain ⟨M,hM⟩ := Finite.bddAbove_range (fun p : Fin n × Fin 3 => |c p.1 p.2|)
  obtain ⟨T,hT⟩ := Finite.bddAbove_range
    (fun p : Fin n × Fin n => 2 / (dist (c p.1) (c p.2)^2 - 4))
  obtain ⟨B,high⟩ := exists_nat_gt (max (max 1 (2*M+3)) T)
  rcases max_lt_iff.mp high with ⟨h,ht⟩
  rcases max_lt_iff.mp h with ⟨one,bound⟩
  have b : 1 < B := by exact_mod_cast one
  have bp : 0 < (B:ℝ) := zero_lt_one.trans one
  let x (i : Fin n) (a : Fin 3) := c i a + M + 3
  have lohi (i a) : 3 ≤ x i a ∧ x i a ≤ B := by
    have p : |c i a| ≤ M := hM ⟨(i,a),rfl⟩
    unfold x
    rcases abs_le.mp p with ⟨l,u⟩
    constructor <;> linarith
  refine ⟨n,B,hn,Nat.zero_lt_of_lt b,?_⟩
  intro m
  let D := 100 * (B+1) * (B+1) * (m+1)
  have hd : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
    (Nat.succ_pos B)) (Nat.succ_pos B)) (Nat.succ_pos m)
  have dr : 0 < (D:ℝ) := by exact_mod_cast hd
  have mr : 0 < ((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
  have eB : 6 * (B:ℝ) / D ≤ (B:ℝ)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ dr bp]
    have f : 6 * B * B ≤ D := by unfold D; nlinarith [Nat.zero_le ((B+1)*(B+1)*m)]
    rw [one_mul]
    exact_mod_cast f
  have em : 6 * (B:ℝ) / D ≤ ((m+1:ℕ):ℝ)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ dr mr,one_mul]
    have f : 6 * B ≤ 100 * (B+1) * (B+1) := by nlinarith
    exact_mod_cast Nat.mul_le_mul_right (m+1) f
  choose X hX using fun i a => roundOne B D hd (x i a) (lohi i a).1 (lohi i a).2
  let N := neighbors c (fun _ => 1)
  refine ⟨fun _ => ∅,fun _ => ∅,N,X,?_,?_,?_⟩
  · intro i
    rw [← hp.2.2 i,Finset.card_eq_sum_ones (N i)]
    unfold N neighbors
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : i = j <;> simp [e]
  · intro i a
    have le : 1 ≤ (B : ℚ) := by exact_mod_cast b.le
    have w : 1 + (B : ℚ)⁻¹ ≤ (↑(X i a).val : ℚ) / D := by
      linarith only [inv_le_one_of_one_le₀ le, (hX i a).1]
    exact ⟨fun h => (Finset.notMem_empty _ h).elim,
      fun h => (Finset.notMem_empty _ h).elim,fun _ _ => w⟩
  intro i j ne
  let u (i : Fin n) (a : Fin 3) := (↑(X i a).val : ℝ)/D
  let q : ℚ := (∑ a, ((↑(X i a).val : ℚ)/D - (↑(X j a).val : ℚ)/D)^2) - (1+1:ℚ)^2
  have err : |(q : ℝ) - (dist (c i) (c j)^2 - 4)| ≤ 6 * (B:ℝ) / D := by
    have g : (q:ℝ) - (dist (c i) (c j)^2 - 4) =
        ∑ a, ((u i a - u j a)^2 - (x i a - x j a)^2) := by
      rw [EuclideanSpace.dist_sq_eq,Finset.sum_sub_distrib]
      simp only [Real.dist_eq, sq_abs, q, Rat.cast_sub, Rat.cast_sum, Rat.cast_pow,
        Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_one, u, x,
        add_sub_add_right_eq_sub]
      ring
    rw [g]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _a : Fin 3, 2 * (B:ℝ) / D := by
        apply Finset.sum_le_sum
        intro a _
        have nn (i a) : 0 ≤ u i a := div_nonneg (Nat.cast_nonneg _) dr.le
        exact meshError B D _ _ _ _ (nn i a) (nn j a) (lohi i a).2 (lohi j a).2
          (hX i a).2.1 (hX j a).2.1 (hX i a).2.2 (hX j a).2.2
      _ = _ := by simp; ring
  change if j ∈ N i then |q| ≤ ((↑(m+1) : ℚ)⁻¹) else (B : ℚ)⁻¹ ≤ q
  have hit : j ∈ N i ↔ dist (c i) (c j) = 1 + 1 := by simp [N,neighbors,ne]
  by_cases e : j ∈ N i
  · rw [if_pos e]
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_abs, Rat.cast_inv, Rat.cast_natCast]
    rw [hit.mp e,show (1+1:ℝ)^2 - 4 = 0 by norm_num,sub_zero] at err
    exact err.trans em
  · rw [if_neg e]
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_inv, Rat.cast_natCast]
    have t : 1 + 1 < dist (c i) (c j) :=
      lt_of_le_of_ne (hp.2.1 i j ne) (Ne.symm (mt hit.mpr e))
    have p : 0 < dist (c i) (c j)^2 - 4 := by nlinarith only [t]
    have z : 2/(dist (c i) (c j)^2 - 4) ≤ T := hT ⟨(i,j),rfl⟩
    have l : 2/(B:ℝ) ≤ dist (c i) (c j)^2 - 4 :=
      (div_le_iff₀ bp).mpr (by rw [mul_comm]; exact (div_le_iff₀ p).mp (z.trans ht.le))
    rw [div_eq_mul_inv] at l
    linarith only [(abs_le.mp (err.trans eB)).1,l]

/-- Finite grid tests for degree 11, using variable radii scaled to at least one. -/
def H1 : Prop :=
  ∃ (n B : ℕ), 0 < n ∧ 0 < B ∧ ∀ m : ℕ,
    let D := 100 * (B+1) * (B+1) * (m+1)
    ∃ (Z W : Fin n → Finset (Fin 3)) (N : Fin n → Finset (Fin n))
      (X : Fin n → Fin 3 → Fin (B*D+1)) (R : Fin n → Fin (B*D+1)),
      let x := fun i a => ((X i a).val : ℚ) / D
      let r := fun i => ((R i).val : ℚ) / D
      (∀ i, 1 ≤ r i) ∧
      (∀ i, (∑ j : Fin n, if i = j then (W i).card else
        if j ∈ N i then 2 ^ (Z i \ Z j).card else 0) = 11) ∧
      (∀ i a, (a ∈ Z i → x i a = 0) ∧ (a ∈ W i → x i a = r i) ∧
        (a ∉ Z i → a ∉ W i → r i + (B : ℚ)⁻¹ ≤ x i a)) ∧
      ∀ i j, i ≠ j →
        let q := (∑ a, (x i a - x j a)^2) - (r i + r j)^2
        if j ∈ N i then |q| ≤ ((↑(m+1) : ℚ)⁻¹) else (B : ℚ)⁻¹ ≤ q

/-- Finite grid tests for degree 7, using unit balls. -/
def H2 : Prop :=
  ∃ (n B : ℕ), 0 < n ∧ 0 < B ∧ ∀ m : ℕ,
    let D := 100 * (B+1) * (B+1) * (m+1)
    ∃ (Z W : Fin n → Finset (Fin 3)) (N : Fin n → Finset (Fin n))
      (X : Fin n → Fin 3 → Fin (B*D+1)),
      let x := fun i a => ((X i a).val : ℚ) / D
      (∀ i, (∑ j : Fin n, if i = j then (W i).card else
        if j ∈ N i then 2 ^ (Z i \ Z j).card else 0) = 7) ∧
      (∀ i a, (a ∈ Z i → x i a = 0) ∧ (a ∈ W i → x i a = (1 : ℚ)) ∧
        (a ∉ Z i → a ∉ W i → (1 : ℚ) + (B : ℚ)⁻¹ ≤ x i a)) ∧
      ∀ i j, i ≠ j →
        let q := (∑ a, (x i a - x j a)^2) - ((1 : ℚ) + (1 : ℚ))^2
        if j ∈ N i then |q| ≤ ((↑(m+1) : ℚ)⁻¹) else (B : ℚ)⁻¹ ≤ q

/-- Finite grid tests for degree 8, using unit balls. -/
def H3 : Prop :=
  ∃ (n B : ℕ), 0 < n ∧ 0 < B ∧ ∀ m : ℕ,
    let D := 100 * (B+1) * (B+1) * (m+1)
    ∃ (Z W : Fin n → Finset (Fin 3)) (N : Fin n → Finset (Fin n))
      (X : Fin n → Fin 3 → Fin (B*D+1)),
      let x := fun i a => ((X i a).val : ℚ) / D
      (∀ i, (∑ j : Fin n, if i = j then (W i).card else
        if j ∈ N i then 2 ^ (Z i \ Z j).card else 0) = 8) ∧
      (∀ i a, (a ∈ Z i → x i a = 0) ∧ (a ∈ W i → x i a = (1 : ℚ)) ∧
        (a ∉ Z i → a ∉ W i → (1 : ℚ) + (B : ℚ)⁻¹ ≤ x i a)) ∧
      ∀ i j, i ≠ j →
        let q := (∑ a, (x i a - x j a)^2) - ((1 : ℚ) + (1 : ℚ))^2
        if j ∈ N i then |q| ≤ ((↑(m+1) : ℚ)⁻¹) else (B : ℚ)⁻¹ ≤ q

theorem sevenIff : H2 ↔
    ∃ (n : ℕ) (c : Fin n → Space), 0 < n ∧ RegularPacking c (fun _ => 1) 7 := by
  constructor
  · intro seven
    obtain ⟨n,B,hn,hB,data⟩ := seven
    have pos : 0 < (B : ℚ) := by exact_mod_cast hB
    have ge : (1 : ℚ) ≤ B := by exact_mod_cast (show 1 ≤ B from hB)
    have result := varyingPatterns (k := 7) B (B : ℚ)⁻¹ hn (inv_pos.mpr pos)
    obtain ⟨l,p,s,hl,hp,hu⟩ := result (by
      intro m
      let D := 100 * (B+1) * (B+1) * (m+1)
      have hd : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos B)) (Nat.succ_pos B)) (Nat.succ_pos m)
      obtain ⟨Z,W,N,X,rows,hx,hp⟩ := data m
      refine ⟨Z,W,N,rows,fun i a => ((X i a).val : ℚ)/D,fun _ => 1,
        fun _ => ⟨le_rfl,ge,fun _ => rfl⟩,?_,hp⟩
      intro i a
      exact ⟨(gridBound B D hd (X i a)).1,(gridBound B D hd (X i a)).2,hx i a⟩)
    rw [hu (by decide)] at hp
    exact ⟨l,p,hl,hp⟩
  · rintro ⟨n,c,hn,hp⟩
    exact unitTests c hn hp

theorem eightIff : H3 ↔
    ∃ (n : ℕ) (c : Fin n → Space), 0 < n ∧ RegularPacking c (fun _ => 1) 8 := by
  constructor
  · intro eight
    obtain ⟨n,B,hn,hB,data⟩ := eight
    have pos : 0 < (B : ℚ) := by exact_mod_cast hB
    have ge : (1 : ℚ) ≤ B := by exact_mod_cast (show 1 ≤ B from hB)
    have result := varyingPatterns (k := 8) B (B : ℚ)⁻¹ hn (inv_pos.mpr pos)
    obtain ⟨l,p,s,hl,hp,hu⟩ := result (by
      intro m
      let D := 100 * (B+1) * (B+1) * (m+1)
      have hd : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos B)) (Nat.succ_pos B)) (Nat.succ_pos m)
      obtain ⟨Z,W,N,X,rows,hx,hp⟩ := data m
      refine ⟨Z,W,N,rows,fun i a => ((X i a).val : ℚ)/D,fun _ => 1,
        fun _ => ⟨le_rfl,ge,fun _ => rfl⟩,?_,hp⟩
      intro i a
      exact ⟨(gridBound B D hd (X i a)).1,(gridBound B D hd (X i a)).2,hx i a⟩)
    rw [hu (by decide)] at hp
    exact ⟨l,p,hl,hp⟩
  · rintro ⟨n,c,hn,hp⟩
    exact unitTests c hn hp

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_428945.main := by
  intro free seven eight
  constructor
  · obtain ⟨n,B,hn,hB,data⟩ := free
    have pos : 0 < (B : ℚ) := by exact_mod_cast hB
    have result := varyingPatterns (k := 11) B (B : ℚ)⁻¹ hn (inv_pos.mpr pos)
    obtain ⟨l,p,s,hl,hp,_⟩ := result (by
      intro m
      let D := 100 * (B+1) * (B+1) * (m+1)
      have hd : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos B)) (Nat.succ_pos B)) (Nat.succ_pos m)
      obtain ⟨Z,W,N,X,R,hr,rows,hx,hp⟩ := data m
      refine ⟨Z,W,N,rows,fun i a => ((X i a).val : ℚ)/D,fun i => ((R i).val : ℚ)/D,
        fun i => ⟨hr i,(gridBound B D hd (R i)).2,fun h => (h rfl).elim⟩,?_,hp⟩
      intro i a
      exact ⟨(gridBound B D hd (X i a)).1,(gridBound B D hd (X i a)).2,hx i a⟩)
    exact ⟨l,p,s,hl,hp⟩
  · intro k lo hi
    interval_cases k
    · exact six
    · exact sevenIff.mp seven
    · exact eightIff.mp eight

end OMA.R_mo_428945_R3
