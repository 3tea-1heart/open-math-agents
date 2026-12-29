import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Tactic

/-!
Refine the five-block partition by the four colors and adjacency to a vertex.
Split according to whether a vertex's neighborhood and its own color class
can reach `⌊n/2⌋`. If they can, a fractional cut supported on those two
independent sets gives an explicit lower bound on their crossing edges.
-/

open scoped BigOperators
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

private lemma two_block_edge_floor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hBpos : 0 < #B) (hAk : #A ≤ Fintype.card V / 2)
    (hkAB : Fintype.card V / 2 ≤ #A + #B)
    (hno : ¬ ∃ S : Set V, Fintype.card V ≤ 2 * S.ncard + 1 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2) :
    Fintype.card V ^ 2 * #B <
      50 * (Fintype.card V / 2 - #A) * ∑ x ∈ A, #(B.filter (G.Adj x)) := by
  let k := Fintype.card V / 2
  let r : ℚ := ((k - #A : ℕ) : ℚ) / (#B : ℚ)
  have hBq : (0 : ℚ) < #B := by exact_mod_cast hBpos
  have hr0 : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hBq.le
  have hr1 : r ≤ 1 := (div_le_one hBq).2 (by exact_mod_cast (show k - #A ≤ #B by omega))
  have hrB : r * (#B : ℚ) = ((k - #A : ℕ) : ℚ) := div_mul_cancel₀ _ hBq.ne'
  let w (x : V) : ℚ := (if x ∈ A then 1 else 0) + (if x ∈ B then r else 0)
  have hbox x : 0 ≤ w x ∧ w x ≤ 1 := by
    by_cases hx : x ∈ A
    · have hxb : x ∉ B := fun hb => Finset.disjoint_left.mp hAB hx hb
      simp [w, hx, hxb]
    · by_cases hxb : x ∈ B <;> simp [w, hx, hxb, hr0, hr1]
  have hmass : (k : ℚ) ≤ ∑ x, w x := by
    simp only [w, Finset.sum_add_distrib]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one, mul_comm (#B : ℚ) r, hrB]
    rw [Nat.cast_sub (show #A ≤ k from hAk)]
    linarith
  have hblock (S T : Finset V) (s t : ℚ) :
      (∑ x : V, ∑ y : V, if G.Adj x y then
        (if x ∈ S then s else 0) * (if y ∈ T then t else 0) else 0) =
      s * t * ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then (1 : ℚ) else 0 := by
    simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    conv_rhs => rw [← Finset.univ_inter S, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ S
    · simp only [hx, if_true]
      conv_rhs => rw [← Finset.univ_inter T, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y ∈ T <;> simp [hy]
    · simp [hx]
  have hAA : (∑ x ∈ A, ∑ y ∈ A, if G.Adj x y then (1 : ℚ) else 0) = 0 := by
    exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hA x hx y hy)
  have hBB : (∑ x ∈ B, ∑ y ∈ B, if G.Adj x y then (1 : ℚ) else 0) = 0 := by
    exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hB x hx y hy)
  have hBA : (∑ x ∈ B, ∑ y ∈ A, if G.Adj x y then (1 : ℚ) else 0) =
      ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then (1 : ℚ) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp only [G.adj_comm x y]
  let b := ∑ x ∈ A, #(B.filter (G.Adj x))
  have hb : (∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then (1 : ℚ) else 0) = (b : ℚ) := by
    simp only [b, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
  have hquad : (∑ x : V, ∑ y : V, if G.Adj x y then w x * w y else 0) = 2 * r * b := by
    have hterm (x y : V) :
        (if G.Adj x y then w x * w y else 0) =
        (if G.Adj x y then (if x ∈ A then (1 : ℚ) else 0) * (if y ∈ A then 1 else 0) else 0) +
        (if G.Adj x y then (if x ∈ A then (1 : ℚ) else 0) * (if y ∈ B then r else 0) else 0) +
        (if G.Adj x y then (if x ∈ B then r else 0) * (if y ∈ A then 1 else 0) else 0) +
        (if G.Adj x y then (if x ∈ B then r else 0) * (if y ∈ B then r else 0) else 0) := by
      by_cases h : G.Adj x y
      · simp only [h, if_true, w]
        ring
      · simp only [h, if_false, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib, hblock]
    rw [hAA, hBB, hBA, hb]
    ring
  have hcut : (Fintype.card V : ℚ) ^ 2 < 25 * (2 * r * b) := by
    apply lt_of_not_ge
    intro hle
    exact hno (fractional_sparse_half G w hbox hmass (by rwa [hquad]))
  have hmul := mul_lt_mul_of_pos_right hcut hBq
  have hright : 25 * (2 * r * (b : ℚ)) * (#B : ℚ) =
      50 * ((k - #A : ℕ) : ℚ) * b := by
    linear_combination 50 * (b : ℚ) * hrB
  rw [hright] at hmul
  exact_mod_cast hmul

/-- No vertex can fill a half with its neighborhood and its own color class. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (c : (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Coloring (Fin 3))
    (c4 : G.Coloring (Fin 4)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let K := Fin 2 ⊕ Fin 3
  let p : V → K := fun x => if hu : G.Adj u x then .inl 0 else if hv : G.Adj v x then .inl 1
    else .inr (c ⟨x, by simp [SimpleGraph.mem_neighborSet, hu, hv]⟩)
  let C i := univ.filter (c4 · = i); let a i := #(C i)
  let q z x := (p x, c4 x, decide (G.Adj z x))
  G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 → 11196 * n^2 < 100000 * e → 8 * e ≤ n^2 →
  2 * (∑ x, d x ^ 2) ≤ n * e → 11240 * (∑ x, d x ^ 2) + 931 * n^3 < 14163 * n * e →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧ d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 6250 * R.ncard < 3451 * n →
  n^2 < 50 * E R → 1000 * E R < 47 * n^2 → ¬ (G.induce R).Colorable 2 →
  (∀ i, let S := univ.filter (p · = i)
    8 * #S < 3 * n ∧ 1000 * (∑ x ∈ S, d x) ≤ 312 * n * #S) →
  (∀ i j, i ≠ j → ∃ x y, p x = i ∧ p y = j ∧ G.Adj x y) →
  (∀ z (w : K × Fin 4 × Bool → ℚ), (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
    ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (q z x) →
    (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (q z x) * w (q z y) else 0) →
  a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 0 < a 3 →
  4 * a 3 < n → n < 4 * a 1 → n < 8 * a 2 → n < 2 * (a 1 + a 2) →
  3 * n^3 * (n - a 3) < 25 * (n - 2 * a 3) * (n + 2 * a 3) * e →
  (∀ z, d z + a (c4 z) < n / 2) →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n^2

/-- A vertex and its own color class supply a two-block cut with many crossing edges. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (c : (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Coloring (Fin 3))
    (c4 : G.Coloring (Fin 4)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let K := Fin 2 ⊕ Fin 3
  let p : V → K := fun x => if hu : G.Adj u x then .inl 0 else if hv : G.Adj v x then .inl 1
    else .inr (c ⟨x, by simp [SimpleGraph.mem_neighborSet, hu, hv]⟩)
  let C i := univ.filter (c4 · = i); let a i := #(C i)
  let q z x := (p x, c4 x, decide (G.Adj z x))
  G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 → 11196 * n^2 < 100000 * e → 8 * e ≤ n^2 →
  2 * (∑ x, d x ^ 2) ≤ n * e → 11240 * (∑ x, d x ^ 2) + 931 * n^3 < 14163 * n * e →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧ d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 6250 * R.ncard < 3451 * n →
  n^2 < 50 * E R → 1000 * E R < 47 * n^2 → ¬ (G.induce R).Colorable 2 →
  (∀ i, let S := univ.filter (p · = i)
    8 * #S < 3 * n ∧ 1000 * (∑ x ∈ S, d x) ≤ 312 * n * #S) →
  (∀ i j, i ≠ j → ∃ x y, p x = i ∧ p y = j ∧ G.Adj x y) →
  (∀ z (w : K × Fin 4 × Bool → ℚ), (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
    ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (q z x) →
    (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (q z x) * w (q z y) else 0) →
  a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 0 < a 3 →
  4 * a 3 < n → n < 4 * a 1 → n < 8 * a 2 → n < 2 * (a 1 + a 2) →
  3 * n^3 * (n - a 3) < 25 * (n - 2 * a 3) * (n + 2 * a 3) * e →
  (∃ z, n / 2 ≤ d z + a (c4 z) ∧ n^2 * a (c4 z) <
    50 * (n / 2 - d z) * ∑ x ∈ univ.filter (G.Adj z), #((C (c4 z)).filter (G.Adj x))) →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro hsmall hlarge V _ _ G _ u v c c4 n e N d E R K p F bE Fq bEq a
    hTF hn hnot3 he he8 hD hmom hα hdeg hmin hsum huv hduv h41 h4e
    hsumR hR2 hRmax hER hERmax hRnb hF hfull _hrefine hcase
  obtain ⟨h32, h21, h10, h3, h34, h14, h28, h12, hcubic⟩ := hcase
  by_contra hno
  have hcut (z : V) (w : K × Fin 4 × Bool → ℚ)
      (hbox : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
      (hmass : ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x, c4 x, decide (G.Adj z x))) :
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then
        w (p x, c4 x, decide (G.Adj z x)) * w (p y, c4 y, decide (G.Adj z y)) else 0 := by
    apply lt_of_not_ge
    intro hle
    exact hno (fractional_sparse_half G (fun x => w (p x, c4 x, decide (G.Adj z x)))
      (fun x => hbox _) hmass hle)
  have hrow (i : K) : 8 * #(F i) < 3 * n ∧
      1000 * (∑ x ∈ F i, d x) ≤ 312 * n * #(F i) := by
    refine ⟨(hF i).1, ?_⟩
    calc
      1000 * (∑ x ∈ F i, d x) = ∑ x ∈ F i, 1000 * d x := Finset.mul_sum ..
      _ ≤ ∑ _x ∈ F i, 312 * n := Finset.sum_le_sum fun x _ => (hdeg x).le
      _ = 312 * n * #(F i) := by simp [Finset.sum_const, Nat.mul_comm]
  by_cases hcover : ∃ z, n / 2 ≤ d z + a (c4 z)
  · obtain ⟨z, hz⟩ := hcover
    let A := univ.filter (G.Adj z)
    let B := univ.filter (c4 · = c4 z)
    have hAcard : #A = d z := (ncard_neighborSet_eq_card_filter G z).symm
    have hBcard : #B = a (c4 z) := rfl
    have hAB : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro x hxA hxB
      exact c4.valid (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2.symm
    have hA := filter_adj_indep hTF (Finset.univ : Finset V) z
    have hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := by
      intro x hx y hy hxy
      exact c4.valid hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hBpos : 0 < #B := Finset.card_pos.mpr ⟨z, by simp [B]⟩
    have hAk : #A ≤ n / 2 := by have := hdeg z; omega
    have hkAB : n / 2 ≤ #A + #B := by simpa only [hAcard, hBcard] using hz
    have hb := two_block_edge_floor G hAB hA hB hBpos hAk hkAB hno
    rw [hAcard, hBcard] at hb
    exact hno (hlarge V G u v c c4 hTF hn hnot3 he he8 hD hmom hα hdeg hmin
      hsum huv hduv h41 h4e hsumR hR2 hRmax hER hERmax hRnb hrow hfull hcut
      h32 h21 h10 h3 h34 h14 h28 h12 hcubic ⟨z, hz, hb⟩)
  · have hshort (z : V) : d z + a (c4 z) < n / 2 :=
      lt_of_not_ge fun hz => hcover ⟨z, hz⟩
    exact hno (hsmall V G u v c c4 hTF hn hnot3 he he8 hD hmom hα hdeg hmin
      hsum huv hduv h41 h4e hsumR hR2 hRmax hER hERmax hRnb hrow hfull hcut
      h32 h21 h10 h3 h34 h14 h28 h12 hcubic hshort)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
