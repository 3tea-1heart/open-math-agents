import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Weighted Erdos-Faudree-Pach-Spencer four-cycle codegree low-density bound (cost <= 43 / 250).

namespace OMA.P_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H2_R1_H2

open Finset SimpleGraph
open scoped Classical
noncomputable section

private def entry {V : Type} (G : SimpleGraph V) (c : V → Bool) (i j : V) : ℝ :=
  if G.Adj i j ∧ c i = c j then 1 else 0

private def row {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, entry G c i j * w j

private def cost {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ) : ℝ :=
  ∑ i, w i * row G c w i

private def best {V : Type} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun c => cost G c w)

private lemma best_le {V : Type} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (c : V → Bool) :
    best G w ≤ cost G c w :=
  inf'_le _ (mem_univ c)

private lemma not_adj_of_cf3 {V : Type} {G : SimpleGraph V} (hg : G.CliqueFree 3)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c :=
  fun hbc => G.isIndepSet_neighborSet_of_triangleFree hg a hab hac hbc.ne hbc

private def subCost {V : Type} (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ)
    (S : Finset V) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, w i * (entry G c i j * w j)

private lemma subCost_univ {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool)
    (w : V → ℝ) : subCost G c w univ = cost G c w := by
  unfold subCost cost row
  simp_rw [mul_sum]

private lemma entry_symm {V : Type} (G : SimpleGraph V) (c : V → Bool) (i j : V) :
    entry G c i j = entry G c j i := by
  simp only [entry, G.adj_comm i j, eq_comm (a := c i) (b := c j)]

private lemma subCost_insert {V : Type} (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ)
    {S : Finset V} {x : V} (hx : x ∉ S) :
    subCost G c w (insert x S) =
      subCost G c w S + 2 * w x * ∑ j ∈ S, entry G c x j * w j := by
  unfold subCost
  rw [sum_insert hx, sum_insert hx]
  have hxx : entry G c x x = 0 := by simp [entry]
  have hrest : (∑ i ∈ S, ∑ j ∈ insert x S, w i * (entry G c i j * w j)) =
      (∑ i ∈ S, w i * (entry G c i x * w x)) + ∑ i ∈ S, ∑ j ∈ S, w i * (entry G c i j * w j) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_insert hx
  rw [hrest, hxx]
  have hsym : (∑ i ∈ S, w i * (entry G c i x * w x)) = w x * ∑ j ∈ S, entry G c x j * w j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [entry_symm G c j x]
    ring
  have htop : (∑ j ∈ S, w x * (entry G c x j * w j)) = w x * ∑ j ∈ S, entry G c x j * w j := by
    rw [mul_sum]
  linarith

private lemma greedy_extend {V : Type} {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j)
    (hB : ∀ i ∈ B, ∀ j ∈ B, ¬ G.Adj i j) :
    ∀ (R : Finset V), Disjoint R (A ∪ B) →
      ∃ c : V → Bool, (∀ i ∈ A, c i = false) ∧ (∀ i ∈ B, c i = true) ∧
        2 * subCost G c w (R ∪ (A ∪ B)) ≤
          subCost G (fun _ => false) w (R ∪ (A ∪ B)) -
            2 * ∑ i ∈ A, ∑ j ∈ B, w i * (entry G (fun _ => false) i j * w j) := by
  let z : V → Bool := fun _ => false
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _
    rw [empty_union]
    let c0 : V → Bool := fun i => decide (i ∈ B)
    refine ⟨c0, ?_, ?_, ?_⟩
    · intro i hi
      have hnb : i ∉ B := Finset.disjoint_left.mp hdisj hi
      simp [c0, hnb]
    · intro i hi
      simp [c0, hi]
    · have hc0 : subCost G c0 w (A ∪ B) = 0 := by
        unfold subCost
        refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
        rcases mem_union.mp hi with hiA | hiB <;> rcases mem_union.mp hj with hjA | hjB
        · simp [entry, hA i hiA j hjA]
        · have hni : i ∉ B := Finset.disjoint_left.mp hdisj hiA
          simp [entry, c0, hni, hjB]
        · have hnj : j ∉ B := Finset.disjoint_left.mp hdisj hjA
          simp [entry, c0, hiB, hnj]
        · simp [entry, hB i hiB j hjB]
      have hz0 : subCost G z w (A ∪ B) =
          2 * ∑ i ∈ A, ∑ j ∈ B, w i * (entry G z i j * w j) := by
        unfold subCost
        rw [sum_union hdisj]
        simp_rw [sum_union hdisj]
        rw [sum_add_distrib, sum_add_distrib]
        have hAA : (∑ i ∈ A, ∑ j ∈ A, w i * (entry G z i j * w j)) = 0 :=
          sum_eq_zero fun i hi => sum_eq_zero fun j hj => by
            have hnij : ¬ G.Adj i j := hA i hi j hj
            simp [entry, hnij]
        have hBB : (∑ i ∈ B, ∑ j ∈ B, w i * (entry G z i j * w j)) = 0 :=
          sum_eq_zero fun i hi => sum_eq_zero fun j hj => by
            have hnij : ¬ G.Adj i j := hB i hi j hj
            simp [entry, hnij]
        have hBA : (∑ i ∈ B, ∑ j ∈ A, w i * (entry G z i j * w j)) =
            ∑ i ∈ A, ∑ j ∈ B, w i * (entry G z i j * w j) := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          rw [entry_symm G z j i]
          ring
        linarith
      linarith
  | @insert x R hxR ih =>
    intro hR
    have hxAB : x ∉ A ∪ B := Finset.disjoint_left.mp hR (mem_insert_self x R)
    have hR' : Disjoint R (A ∪ B) := Disjoint.mono_left (subset_insert x R) hR
    obtain ⟨c, hcA, hcB, hle⟩ := ih hR'
    let U := R ∪ (A ∪ B)
    have hxU : x ∉ U := by simp [U, hxR, hxAB]
    have hins : insert x R ∪ (A ∪ B) = insert x U := insert_union x R (A ∪ B)
    let Wf : ℝ := ∑ j ∈ U, if G.Adj x j ∧ c j = false then w j else 0
    let Wt : ℝ := ∑ j ∈ U, if G.Adj x j ∧ c j = true then w j else 0
    have hWsum : Wf + Wt = ∑ j ∈ U, entry G z x j * w j := by
      dsimp [Wf, Wt]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      cases c j <;> simp [entry, z]
    let b : Bool := if Wf ≤ Wt then false else true
    let c' : V → Bool := Function.update c x b
    have hneU : ∀ u ∈ U, u ≠ x := fun u hu h => hxU (h ▸ hu)
    refine ⟨c', ?_, ?_, ?_⟩
    · intro i hi
      have hiu : i ∈ U := mem_union_right _ (mem_union_left _ hi)
      simp [c', hneU i hiu, hcA i hi]
    · intro i hi
      have hiu : i ∈ U := mem_union_right _ (mem_union_right _ hi)
      simp [c', hneU i hiu, hcB i hi]
    · rw [hins, subCost_insert G c' w hxU, subCost_insert G z w hxU]
      have hsame : subCost G c' w U = subCost G c w U := by
        unfold subCost
        refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
        simp [entry, c', hneU i hi, hneU j hj]
      have hcross : (∑ j ∈ U, entry G c' x j * w j) = if Wf ≤ Wt then Wf else Wt := by
        by_cases hcmp : Wf ≤ Wt
        · have hb : b = false := if_pos hcmp
          rw [if_pos hcmp]
          dsimp [Wf]
          refine sum_congr rfl fun j hj => ?_
          simp [entry, hb, c', hneU j hj, eq_comm (a := false)]
        · have hb : b = true := if_neg hcmp
          rw [if_neg hcmp]
          dsimp [Wt]
          refine sum_congr rfl fun j hj => ?_
          simp [entry, hb, c', hneU j hj, eq_comm (a := true)]
      have hmin : 2 * (if Wf ≤ Wt then Wf else Wt) ≤ Wf + Wt := by
        split_ifs <;> linarith
      have hwx : 0 ≤ w x := hw x
      rw [hsame, hcross, ← hWsum]
      nlinarith

theorem efps_c4_bound {V : Type} [Fintype V] {G : SimpleGraph V} (hg : G.CliqueFree 3)
    {w : V → ℝ} (hw : w ∈ stdSimplex ℝ V)
    (hp_le : cost G (fun _ => false) w ≤ 43 / 250) :
    best G w ≤ 2 / 25 := by
  let z : V → Bool := fun _ => false
  let p : ℝ := cost G z w
  have half_bound : 2 * best G w ≤ p := by
    obtain ⟨c, _, _, hle⟩ := greedy_extend (G := G) hw.1 (A := ∅) (B := ∅)
      (disjoint_empty_left ∅) (by simp) (by simp) (univ \ (∅ ∪ ∅)) sdiff_disjoint
    rw [sdiff_union_of_subset (subset_univ _), subCost_univ, subCost_univ] at hle
    simp only [sum_empty, mul_zero, sub_zero] at hle
    change 2 * cost G c w ≤ p at hle
    linarith [best_le G w c]
  by_cases hp_low : p ≤ 4 / 25
  · linarith
  push Not at hp_low
  have hp_pos : 0 < p := by linarith
  have h1p_pos : 0 < 1 - p := by change cost G z w ≤ 43 / 250 at hp_le; linarith
  have edge_cut (u v : V) (huv : G.Adj u v) :
      2 * best G w + 2 * (∑ i, ∑ j,
        if G.Adj u i ∧ G.Adj v j ∧ G.Adj i j then w i * w j else 0) ≤ p := by
    let A := univ.filter (G.Adj u)
    let B := univ.filter (G.Adj v)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      exact not_adj_of_cf3 hg (mem_filter.mp hxA).2 huv (mem_filter.mp hxB).2.symm
    have hA : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j := fun i hi j hj =>
      not_adj_of_cf3 hg (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have hB : ∀ i ∈ B, ∀ j ∈ B, ¬ G.Adj i j := fun i hi j hj =>
      not_adj_of_cf3 hg (mem_filter.mp hi).2 (mem_filter.mp hj).2
    obtain ⟨c, _, _, hle⟩ := greedy_extend (G := G) hw.1 hdisj hA hB
      (univ \ (A ∪ B)) sdiff_disjoint
    rw [sdiff_union_of_subset (subset_univ _), subCost_univ, subCost_univ] at hle
    have hAB : (∑ i ∈ A, ∑ j ∈ B, w i * (entry G z i j * w j)) =
        ∑ i, ∑ j, if G.Adj u i ∧ G.Adj v j ∧ G.Adj i j then w i * w j else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with hui
      · rw [sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases hvj : G.Adj v j <;> by_cases hij : G.Adj i j <;>
          simp [entry, z, hui, hvj, hij, mul_comm]
      · symm
        exact sum_eq_zero fun j _ => by simp [hui]
    rw [hAB] at hle
    linarith [best_le G w c]
  let codeg (x y : V) : ℝ := ∑ u, if G.Adj x u ∧ G.Adj y u then w u else 0
  let D (i : V) : ℝ := row G z w i
  let q : ℝ := ∑ i, w i * D i ^ 2
  have havg : 2 * p * best G w + 2 * (∑ x, ∑ y, w x * w y * codeg x y ^ 2) ≤ p ^ 2 := by
    have hstep (u v : V) :
        w u * (entry G z u v * w v) * (2 * best G w + 2 * (∑ i, ∑ j,
          if G.Adj u i ∧ G.Adj v j ∧ G.Adj i j then w i * w j else 0)) ≤
        w u * (entry G z u v * w v) * p := by
      by_cases huv : G.Adj u v
      · exact mul_le_mul_of_nonneg_left (edge_cut u v huv)
          (mul_nonneg (hw.1 u) (mul_nonneg (by simp [entry, z, huv]) (hw.1 v)))
      · simp [entry, huv]
    have hsum := sum_le_sum (s := (univ : Finset V)) fun u _ =>
      sum_le_sum (s := (univ : Finset V)) fun v _ => hstep u v
    have hp_def : (∑ u, ∑ v, w u * (entry G z u v * w v)) = p := by
      unfold p cost row
      simp_rw [mul_sum]
    have hrhs : (∑ u, ∑ v, w u * (entry G z u v * w v) * p) = p ^ 2 := by
      simp_rw [← sum_mul]
      rw [hp_def]; ring
    have hlhs1 : (∑ u, ∑ v, w u * (entry G z u v * w v) * (2 * best G w)) = 2 * p * best G w := by
      simp_rw [← sum_mul]
      rw [hp_def]; ring
    have hc4 : (∑ u, ∑ v, w u * (entry G z u v * w v) *
          (∑ i, ∑ j, if G.Adj u i ∧ G.Adj v j ∧ G.Adj i j then w i * w j else 0)) =
        ∑ x, ∑ y, w x * w y * codeg x y ^ 2 := by
      calc
        _ = ∑ u, ∑ v, ∑ i, ∑ j,
              (if G.Adj u v ∧ G.Adj u i ∧ G.Adj v j ∧ G.Adj i j then w u * w v * w i * w j else 0) := by
            refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun i _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun j _ => ?_
            by_cases huv : G.Adj u v <;> by_cases hui : G.Adj u i <;>
              by_cases hvj : G.Adj v j <;> by_cases hij : G.Adj i j
            all_goals simp only [entry, z, huv, hui, hvj, hij, and_self, and_true, and_false,
              ↓reduceIte]; ring
        _ = ∑ i, ∑ v, ∑ u, ∑ j,
              (if G.Adj u v ∧ G.Adj u i ∧ G.Adj v j ∧ G.Adj i j then w u * w v * w i * w j else 0) := by
            refine ((sum_congr rfl fun u _ => sum_comm).trans sum_comm).trans
              (sum_congr rfl fun i _ => sum_comm)
        _ = ∑ x, ∑ y, w x * w y * codeg x y ^ 2 := by
            refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
            dsimp [codeg]
            rw [sq, sum_mul]
            simp_rw [mul_sum]
            refine sum_congr rfl fun u _ => sum_congr rfl fun j _ => ?_
            by_cases hxu : G.Adj x u <;> by_cases hyu : G.Adj y u <;>
              by_cases hxj : G.Adj x j <;> by_cases hyj : G.Adj y j
            all_goals simp only [G.adj_comm u y, G.adj_comm u x,
              hxu, hyu, hxj, hyj, and_true, and_false, ↓reduceIte]; ring
    have hsplit : (∑ u, ∑ v, w u * (entry G z u v * w v) * (2 * best G w + 2 * (∑ i, ∑ j,
          if G.Adj u i ∧ G.Adj v j ∧ G.Adj i j then w i * w j else 0))) =
        2 * p * best G w + 2 * (∑ x, ∑ y, w x * w y * codeg x y ^ 2) := by
      simp_rw [mul_add, sum_add_distrib]
      rw [hlhs1, ← hc4]
      congr 1
      simp_rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← mul_sum]
    linarith
  have hcodeg_zero (x y : V) (hxy : G.Adj x y) : codeg x y = 0 := by
    dsimp [codeg]
    refine sum_eq_zero fun u _ => ?_
    by_cases hxu : G.Adj x u
    · have hnyu : ¬ G.Adj y u := fun hyu => not_adj_of_cf3 hg hxu hxy hyu.symm
      simp [hxu, hnyu]
    · simp [hxu]
  have hcodeg_sum : (∑ x, ∑ y, w x * w y * codeg x y) = q := by
    dsimp [codeg, q, D]
    unfold row
    calc
      (∑ x, ∑ y, w x * w y * ∑ u, if G.Adj x u ∧ G.Adj y u then w u else 0)
        = ∑ x, ∑ y, ∑ u, if G.Adj x u ∧ G.Adj y u then w u * w x * w y else 0 := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun u _ => ?_
          split_ifs <;> ring
      _ = ∑ u, ∑ x, ∑ y, if G.Adj x u ∧ G.Adj y u then w u * w x * w y else 0 := by
          exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm
      _ = ∑ i, w i * (∑ j, entry G z i j * w j) ^ 2 := by
          refine sum_congr rfl fun u _ => ?_
          rw [sq, sum_mul]
          simp_rw [mul_sum]
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          by_cases hux : G.Adj u x <;> by_cases huy : G.Adj u y
          all_goals simp only [entry, z, G.adj_comm x u, G.adj_comm y u,
            hux, huy, and_self, and_true, and_false, ↓reduceIte]; ring
  have hnonadj_sum : (∑ x, ∑ y, if ¬ G.Adj x y then w x * w y else 0) = 1 - p := by
    have htot : (∑ x, ∑ y, w x * w y) = 1 := by
      simp_rw [← mul_sum, ← sum_mul, hw.2, one_mul]
    have hadj_sum : (∑ x, ∑ y, if G.Adj x y then w x * w y else 0) = p := by
      unfold p cost row
      simp_rw [mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases h : G.Adj x y
      · simp [entry, z, h, mul_comm]
      · simp [entry, z, h]
    have hpart : (∑ x, ∑ y, if ¬ G.Adj x y then w x * w y else 0) +
        (∑ x, ∑ y, if G.Adj x y then w x * w y else 0) = ∑ x, ∑ y, w x * w y := by
      simp_rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases h : G.Adj x y <;> simp [h]
    linarith
  have hcs_codeg : q ^ 2 ≤ (1 - p) * ∑ x, ∑ y, w x * w y * codeg x y ^ 2 := by
    have hsq : 0 ≤ ∑ x, ∑ y,
        if ¬ G.Adj x y then w x * w y * ((1 - p) * codeg x y - q) ^ 2 else 0 :=
      sum_nonneg fun x _ => sum_nonneg fun y _ => by
        by_cases h : G.Adj x y
        · simp [h]
        · simp only [h, not_false_eq_true, if_true]
          exact mul_nonneg (mul_nonneg (hw.1 x) (hw.1 y)) (sq_nonneg _)
    have hexp : (∑ x, ∑ y,
        if ¬ G.Adj x y then w x * w y * ((1 - p) * codeg x y - q) ^ 2 else 0) =
        (1 - p) ^ 2 * (∑ x, ∑ y, w x * w y * codeg x y ^ 2) -
          2 * (1 - p) * q * (∑ x, ∑ y, w x * w y * codeg x y) +
          q ^ 2 * (∑ x, ∑ y, if ¬ G.Adj x y then w x * w y else 0) := by
      have hterm (x y : V) :
          (if ¬ G.Adj x y then w x * w y * ((1 - p) * codeg x y - q) ^ 2 else 0) =
          (1 - p) ^ 2 * (w x * w y * codeg x y ^ 2) -
            2 * (1 - p) * q * (w x * w y * codeg x y) +
            q ^ 2 * (if ¬ G.Adj x y then w x * w y else 0) := by
        by_cases h : G.Adj x y
        · simp [h, hcodeg_zero x y h]
        · simp [h]; ring
      simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [hexp, hcodeg_sum, hnonadj_sum] at hsq
    have hfac : (1 - p) ^ 2 * (∑ x, ∑ y, w x * w y * codeg x y ^ 2) -
        2 * (1 - p) * q * q + q ^ 2 * (1 - p) =
        (1 - p) * ((1 - p) * (∑ x, ∑ y, w x * w y * codeg x y ^ 2) - q ^ 2) := by ring
    rw [hfac] at hsq
    have hnn := nonneg_of_mul_nonneg_right hsq h1p_pos
    linarith
  have hcs_deg : p ^ 2 ≤ q := by
    have hsq : 0 ≤ ∑ i, w i * (D i - p) ^ 2 :=
      sum_nonneg fun i _ => mul_nonneg (hw.1 i) (sq_nonneg _)
    have hpD : (∑ i, w i * D i) = p := rfl
    have hexp : (∑ i, w i * (D i - p) ^ 2) = q - 2 * p * (∑ i, w i * D i) + p ^ 2 * (∑ i, w i) := by
      have hterm (i : V) : w i * (D i - p) ^ 2 = w i * D i ^ 2 - 2 * p * (w i * D i) + p ^ 2 * w i := by ring
      simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rfl
    rw [hexp, hpD, hw.2] at hsq
    linarith
  have hq2 : p ^ 4 ≤ q ^ 2 := by
    have hp2_nn : 0 ≤ p ^ 2 := sq_nonneg p
    have h := mul_le_mul hcs_deg hcs_deg hp2_nn (hp2_nn.trans hcs_deg)
    nlinarith
  have hcomb : 2 * p * (1 - p) * best G w + 2 * p ^ 4 ≤ p ^ 2 * (1 - p) := by
    have h1 := mul_le_mul_of_nonneg_left havg h1p_pos.le
    nlinarith
  have hdiv : 2 * (1 - p) * best G w ≤ p * (1 - p) - 2 * p ^ 3 := by
    have h : p * (2 * (1 - p) * best G w - (p * (1 - p) - 2 * p ^ 3)) ≤ 0 := by linarith
    have hle := nonpos_of_mul_nonpos_right h hp_pos
    linarith
  have hpoly : p * (1 - p) - 2 * p ^ 3 ≤ (4 / 25) * (1 - p) := by
    change cost G z w ≤ 43 / 250 at hp_le
    have hu : 0 ≤ p - 4 / 25 := by linarith
    have hv : 0 ≤ 43 / 250 - p := by linarith
    have hid : (4 / 25) * (1 - p) - (p * (1 - p) - 2 * p ^ 3) =
        (941 / 156250 + (19953 / 1250) * (43 / 250 - p) +
          (251 / 5) * (43 / 250 - p) ^ 2 +
          50 * (p - 4 / 25) * (43 / 250 - p) ^ 2) / 25 := by ring
    have hnn : 0 ≤ (4 / 25) * (1 - p) - (p * (1 - p) - 2 * p ^ 3) := by
      rw [hid]
      positivity
    linarith
  have hfin : (1 - p) * (best G w - 2 / 25) ≤ 0 := by linarith
  have hres := nonpos_of_mul_nonpos_right hfin h1p_pos
  linarith

end
end OMA.P_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H2_R1.H2 := by
  intro V inst G hg w hw hcost
  exact OMA.P_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H2_R1_H2.efps_c4_bound hg hw hcost
