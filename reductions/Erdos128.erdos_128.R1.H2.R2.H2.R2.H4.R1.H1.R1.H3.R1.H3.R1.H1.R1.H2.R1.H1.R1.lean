import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1

/-!
In Case 4B, every other color can fill the largest color class to half.
The resulting pair cuts bound the degree sum of the largest class.
If no neighborhood of a vertex in that class can fill it to half, its size
is less than `53 * n / 200`. Otherwise, the largest class and the neighborhood
give two lower bounds on the sum of their common-neighbor counts.
The vertex-weight cut condition retains all joint palette and neighborhood cuts.
-/

open scoped BigOperators
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1

private def remainder {V : Type} (G : SimpleGraph V) (u v : V) : Set V :=
  Set.univ \ (G.neighborSet u ∪ G.neighborSet v)

/-- The first two labels refer to the neighborhoods. The rest are residual colors. -/
private def block {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {k : ℕ}
    (c : (G.induce (remainder G u v)).Coloring (Fin k)) (x : V) :
    Sum (Fin 2) (Fin k) :=
  if hu : G.Adj u x then .inl 0
    else if hv : G.Adj v x then .inl 1
    else .inr (c ⟨x, by simp [remainder, SimpleGraph.mem_neighborSet, hu, hv]⟩)

private lemma block_valid {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {k : ℕ}
    (hTF : G.CliqueFree 3) (c : (G.induce (remainder G u v)).Coloring (Fin k))
    {x y : V} (hxy : G.Adj x y) : block c x ≠ block c y := by
  intro heq
  by_cases hux : G.Adj u x
  · by_cases huy : G.Adj u y
    · exact not_adj_of_cliqueFree_three hTF hux hxy huy
    · by_cases hvy : G.Adj v y <;> simp [block, hux, huy, hvy] at heq
  · by_cases huy : G.Adj u y
    · by_cases hvx : G.Adj v x <;> simp [block, hux, huy, hvx] at heq
    · by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
      · exact not_adj_of_cliqueFree_three hTF hvx hxy hvy
      · simp [block, hux, huy, hvx, hvy] at heq
      · simp [block, hux, huy, hvx, hvy] at heq
      · have hx : x ∈ remainder G u v := by
          simp [remainder, SimpleGraph.mem_neighborSet, hux, hvx]
        have hy : y ∈ remainder G u v := by
          simp [remainder, SimpleGraph.mem_neighborSet, huy, hvy]
        exact c.valid (show (G.induce (remainder G u v)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
          (by simpa [block, hux, huy, hvx, hvy] using heq)

private lemma weighted_rectangle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (s t : ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
        (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
      (∑ x ∈ A, (#(B.filter (G.Adj x)) : ℚ)) * (s * t) := by
  have h (x : V) : (∑ y : V, if G.Adj x y then
      (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
      if x ∈ A then (#(B.filter (G.Adj x)) : ℚ) * (s * t) else 0 := by
    by_cases hx : x ∈ A
    · simp only [hx, if_true]
      have hs : (∑ y : V, if y ∈ B then (if G.Adj x y then s * t else 0) else 0) =
          ∑ y ∈ B, if G.Adj x y then s * t else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_filter]
      simp only [Nat.cast_one, one_mul]
      rw [← hs]
      refine sum_congr rfl fun y _ => ?_
      by_cases hB : y ∈ B <;> by_cases hxy : G.Adj x y <;> simp [hB, hxy]
    · simp [hx]
  simp_rw [h, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_mul]

private lemma pair_floor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hAB : Disjoint A B) (hb : 0 < #B)
    (hsmall : 2 * #A ≤ Fintype.card V) (hcover : Fintype.card V ≤ 2 * (#A + #B))
    (hfloor : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) :
    (Fintype.card V : ℚ)^2 * #B < 25 * ((Fintype.card V : ℚ) - 2 * #A) *
      ∑ x ∈ A, (#(B.filter (G.Adj x)) : ℚ) := by
  let n : ℚ := Fintype.card V
  let t : ℚ := (n / 2 - #A) / #B
  have hbq : (0 : ℚ) < #B := by exact_mod_cast hb
  have ha := (show 2 * (#A : ℚ) ≤ n by dsimp [n]; exact_mod_cast hsmall)
  have hc := (show n ≤ 2 * ((#A : ℚ) + #B) by dsimp [n]; exact_mod_cast hcover)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hbq.le
  have ht1 : t ≤ 1 := (div_le_one hbq).mpr (by linarith)
  have ht : t * #B = n / 2 - #A := div_mul_cancel₀ _ hbq.ne'
  let f : V → ℚ := fun x => if x ∈ A then 1 else 0
  let g : V → ℚ := fun x => if x ∈ B then t else 0
  let w : V → ℚ := fun x => f x + g x
  have hw (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    by_cases hx : x ∈ A
    · have hx' : x ∉ B := fun hy => disjoint_left.mp hAB hx hy
      simp [w, f, g, hx, hx']
    · by_cases hx' : x ∈ B <;> simp [w, f, g, hx, hx', ht0, ht1]
  have hm : ∑ x, w x = n / 2 := by
    dsimp only [w, f, g]
    rw [sum_add_distrib, ← sum_filter, ← sum_filter]
    simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hk : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x := by
    have hkq : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ n := by
      dsimp [n]
      exact_mod_cast (show 2 * (Fintype.card V / 2) ≤ Fintype.card V by omega)
    linarith
  have hq := hfloor w hw hk
  have hexpand (x y : V) : (if G.Adj x y then w x * w y else 0) =
      (if G.Adj x y then f x * f y else 0) + (if G.Adj x y then f x * g y else 0) +
      (if G.Adj x y then g x * f y else 0) + (if G.Adj x y then g x * g y else 0) := by
    by_cases h : G.Adj x y <;> simp [h, w]; ring
  have hzero (S : Finset V) (hs : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
      (∑ x ∈ S, (#(S.filter (G.Adj x)) : ℚ)) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have hf : S.filter (G.Adj x) = ∅ := filter_eq_empty_iff.mpr (hs x hx)
    simp [hf]
  have hsym : (∑ x ∈ B, (#(A.filter (G.Adj x)) : ℚ)) =
      ∑ x ∈ A, (#(B.filter (G.Adj x)) : ℚ) := by
    simp only [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [G.adj_comm y x]
  simp_rw [hexpand, sum_add_distrib] at hq
  dsimp only [f, g] at hq
  rw [weighted_rectangle, weighted_rectangle, weighted_rectangle, weighted_rectangle,
    hzero A hA, hzero B hB, hsym] at hq
  have hq' := mul_lt_mul_of_pos_right hq hbq
  change n ^ 2 * #B < _
  nlinarith only [hq', congrArg (fun q : ℚ => q * ∑ x ∈ A, (#(B.filter (G.Adj x)) : ℚ)) ht]


/-- Every vertex of the largest class has too few neighbors to complete it to half. -/
def H1 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v : V) (p : V → Fin 2 ⊕ Fin 3) (c : G.Coloring (Fin 4)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun x => (N x).ncard; let R := Set.univ \ (N u ∪ N v)
  let r := (G.induce R).edgeSet.ncard
  let C := fun i => univ.filter (c · = i); let a := fun i => #(C i)
  let b := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
  G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 → 29 * n^2 < 250 * e → 8 * e ≤ n^2 →
  2 * (∑ x, d x^2) ≤ n * e → 11240 * (∑ x, d x^2) + 931 * n^3 < 14163 * n * e →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 125 * R.ncard < 67 * n →
  n^2 < 50 * r → 1000 * r < 47 * n^2 → ¬ (G.induce R).Colorable 2 →
  (∀ x, (p x = .inl 0 ↔ G.Adj u x) ∧ (p x = .inl 1 ↔ G.Adj v x)) →
  (∀ x y, G.Adj x y → p x ≠ p y) →
  (∀ i j, i ≠ j → ∃ x y, p x = i ∧ p y = j ∧ G.Adj x y) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
    (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 2 * (a 1 + a 2) ≤ n → 4 * a 2 ≤ n →
  50 * a 0^2 + 4 * n^2 < 29 * a 0 * n → 1000 * a 0 < 355 * n → 29 * n < 200 * a 3 →
  (∀ j, j ≠ 0 → n^2 * a j < 25 * (n - 2 * a 0) * b 0 j) →
  200 * a 0 < 53 * n → (∀ z ∈ C 0, 2 * (a 0 + d z) < n) → False

/-- A neighborhood completes the largest color class to half. -/
def H2 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v : V) (p : V → Fin 2 ⊕ Fin 3) (c : G.Coloring (Fin 4)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun x => (N x).ncard; let R := Set.univ \ (N u ∪ N v)
  let r := (G.induce R).edgeSet.ncard
  let C := fun i => univ.filter (c · = i); let a := fun i => #(C i)
  let b := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
  G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 → 29 * n^2 < 250 * e → 8 * e ≤ n^2 →
  2 * (∑ x, d x^2) ≤ n * e → 11240 * (∑ x, d x^2) + 931 * n^3 < 14163 * n * e →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 125 * R.ncard < 67 * n →
  n^2 < 50 * r → 1000 * r < 47 * n^2 → ¬ (G.induce R).Colorable 2 →
  (∀ x, (p x = .inl 0 ↔ G.Adj u x) ∧ (p x = .inl 1 ↔ G.Adj v x)) →
  (∀ x y, G.Adj x y → p x ≠ p y) →
  (∀ i j, i ≠ j → ∃ x y, p x = i ∧ p y = j ∧ G.Adj x y) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
    (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 2 * (a 1 + a 2) ≤ n → 4 * a 2 ≤ n →
  50 * a 0^2 + 4 * n^2 < 29 * a 0 * n → 1000 * a 0 < 355 * n → 29 * n < 200 * a 3 →
  (∀ j, j ≠ 0 → n^2 * a j < 25 * (n - 2 * a 0) * b 0 j) →
  (∃ z ∈ C 0, n ≤ 2 * (a 0 + d z)) →
  (∀ z ∈ C 0, n ≤ 2 * (a 0 + d z) →
    let b := ∑ x ∈ C 0, #(univ.filter fun y => G.Adj x y ∧ G.Adj z y)
    n^2 * d z < 25 * (n - 2 * a 0) * b ∧ n^2 * a 0 < 25 * (n - 2 * d z) * b) →
  False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro hlow hhigh V _ _ G _ u v c c4 n e N d E R K p F bE Fq bEq a
    hTF hn hnot3 he29 he8 hD hmom hI hdeg hmin hmax huv hduv h41 h4e
    hsumR hR2 hR67 hER50 hER47 hRnb _hF hfull _hrefine hsize
  by_contra hno
  have hfloor (w : V → ℚ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      (hm : ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x) :
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0 := by
    by_contra! hle
    exact hno (fractional_sparse_half G w hw hm hle)
  have hpalette (x : V) : (p x = .inl 0 ↔ G.Adj u x) ∧ (p x = .inl 1 ↔ G.Adj v x) := by
    change (block c x = .inl 0 ↔ _) ∧ (block c x = .inl 1 ↔ _)
    by_cases hu : G.Adj u x
    · have hv : ¬ G.Adj v x := fun hv => not_adj_of_cliqueFree_three hTF huv hv hu
      simp [block, hu, hv]
    · by_cases hv : G.Adj v x <;> simp [block, hu, hv]
  have hp (x y : V) (hxy : G.Adj x y) : p x ≠ p y := block_valid hTF c hxy
  obtain ⟨h32, h21, h10, hmid, h2, hquad, ha355, ha3⟩ := hsize
  let C : Fin 4 → Finset V := fun i => univ.filter (c4 · = i)
  let b : Fin 4 → Fin 4 → ℕ := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
  have hcolor (i : Fin 4) : ∀ x ∈ C i, ∀ y ∈ C i, ¬ G.Adj x y :=
    fun _ hx _ hy hxy => c4.valid hxy
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hCdis (i j : Fin 4) (hij : i ≠ j) : Disjoint (C i) (C j) :=
    disjoint_left.mpr fun _ hx hy => hij ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have hfiber (f : V → ℕ) :
      (∑ x : V, f x) = ∑ i : Fin 4, ∑ x ∈ C i, f x :=
    (sum_fiberwise_of_maps_to (g := fun x => c4 x) (fun _ _ => mem_univ _) f).symm
  have hcard : a 0 + a 1 + a 2 + a 3 = n := by
    have h := hfiber (fun _ => 1)
    simpa [Fin.sum_univ_four, a, C, n] using h.symm
  have hsmall : 2 * #(C 0) ≤ n := by change 2 * a 0 ≤ n; omega
  have hpair (j : Fin 4) (hj : j ≠ 0) :
      n^2 * a j < 25 * (n - 2 * a 0) * b 0 j := by
    have hjp : 0 < #(C j) := by
      change 0 < a j
      fin_cases j
      · exact (hj rfl).elim
      · exact (show 0 < a 1 by omega)
      · exact (show 0 < a 2 by omega)
      · exact (show 0 < a 3 by omega)
    have hjh : n ≤ 2 * (#(C 0) + #(C j)) := by
      change n ≤ 2 * (a 0 + a j)
      fin_cases j
      · exact (hj rfl).elim
      · exact (show n ≤ 2 * (a 0 + a 1) by omega)
      · exact (show n ≤ 2 * (a 0 + a 2) by omega)
      · exact (show n ≤ 2 * (a 0 + a 3) by omega)
    have h := pair_floor G (C 0) (C j) (hcolor 0) (hcolor j) (hCdis 0 j hj.symm)
      hjp hsmall hjh hfloor
    have he : 2 * a 0 ≤ n := hsmall
    have h' : (n : ℚ)^2 * (a j : ℚ) < 25 * ((n : ℚ) - 2 * (a 0 : ℚ)) * (b 0 j : ℚ) := by
      simpa [b, a, C, n] using h
    exact_mod_cast (show ((n^2 * a j : ℕ) : ℚ) < ((25 * (n - 2 * a 0) * b 0 j : ℕ) : ℚ) by
      push_cast [Nat.cast_sub he]; exact h')
  have hbrow : b 0 1 + b 0 2 + b 0 3 = ∑ x ∈ C 0, d x := by
    have hrow (x : V) :
        ∑ j : Fin 4, #((C j).filter (G.Adj x)) = d x := by
      change _ = (G.neighborSet x).ncard
      rw [ncard_neighborSet_eq_card_filter]
      simp only [card_eq_sum_ones, sum_filter]
      exact (hfiber (fun y => if G.Adj x y then 1 else 0)).symm
    have hzero : b 0 0 = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [filter_eq_empty_iff.mpr (hcolor 0 x hx), card_empty]
    calc
      b 0 1 + b 0 2 + b 0 3 = ∑ j : Fin 4, b 0 j := by rw [Fin.sum_univ_four, hzero, zero_add]
      _ = ∑ x ∈ C 0, d x := by
        dsimp only [b]
        rw [sum_comm]
        exact sum_congr rfl fun x _ => hrow x
  by_cases hcover : ∃ z ∈ C 0, n ≤ 2 * (a 0 + d z)
  · refine hhigh V G u v p c4 hTF hn hnot3 he29 he8 hD hmom hI hdeg hmin
      (fun x y hxy => (hmax x y hxy).2) huv hduv h41 h4e hsumR hR2 hR67 hER50 hER47
      hRnb hpalette hp hfull hfloor h32 h21 h10 hmid h2 hquad ha355 ha3 hpair hcover ?_
    intro z hz hzcover
    let B : Finset V := univ.filter (G.Adj z)
    have hB : #B = d z := (ncard_neighborSet_eq_card_filter G z).symm
    have hIB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := filter_adj_indep hTF univ z
    have hdis : Disjoint (C 0) B := disjoint_left.mpr fun x hx hy =>
      hcolor 0 z hz x hx (mem_filter.mp hy).2
    have hd := hdeg z
    have hdz : 2 * d z ≤ n := by omega
    have hBa : 2 * #B ≤ n := by omega
    have hBp : 0 < #B := by
      have ha : 1000 * #(C 0) < 355 * n := ha355
      have hc : n ≤ 2 * (#(C 0) + d z) := hzcover
      omega
    have hAp : 0 < #(C 0) := card_pos.mpr ⟨z, hz⟩
    have hcv : n ≤ 2 * (#(C 0) + #B) := by rw [hB]; exact hzcover
    have hforward := pair_floor G _ _ (hcolor 0) hIB hdis hBp hsmall hcv hfloor
    have hreverse := pair_floor G _ _ hIB (hcolor 0) hdis.symm hAp hBa
      (by rw [add_comm]; exact hcv) hfloor
    have hsym : (∑ x ∈ B, (#((C 0).filter (G.Adj x)) : ℚ)) =
        ∑ x ∈ C 0, (#(B.filter (G.Adj x)) : ℚ) := by
      simp only [card_eq_sum_ones, Nat.cast_sum, sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [G.adj_comm y x]
    rw [hsym] at hreverse
    let q := ∑ x ∈ C 0, #(univ.filter fun y => G.Adj x y ∧ G.Adj z y)
    have hq : (∑ x ∈ C 0, (#(B.filter (G.Adj x)) : ℚ)) = (q : ℚ) := by
      unfold q
      push_cast
      exact sum_congr rfl fun x _ => congrArg (fun s : Finset V => (s.card : ℚ)) (by
        ext y; simp [B, and_comm])
    rw [hB, hq] at hforward hreverse
    have ha : 2 * a 0 ≤ n := hsmall
    change n^2 * d z < 25 * (n - 2 * a 0) * q ∧ n^2 * a 0 < 25 * (n - 2 * d z) * q
    constructor
    · exact_mod_cast (show ((n^2 * d z : ℕ) : ℚ) < ((25 * (n - 2 * a 0) * q : ℕ) : ℚ) by
        push_cast [Nat.cast_sub ha]; exact hforward)
    · exact_mod_cast (show ((n^2 * a 0 : ℕ) : ℚ) < ((25 * (n - 2 * d z) * q : ℕ) : ℚ) by
        push_cast [Nat.cast_sub hdz]; exact hreverse)
  · have hlowdeg (z : V) (hz : z ∈ C 0) : 2 * (a 0 + d z) < n :=
      Nat.lt_of_not_ge fun h => hcover ⟨z, hz, h⟩
    have hab : 200 * a 0 < 53 * n := by
      by_contra! hbig
      have ha : 2 * a 0 ≤ n := hsmall
      have hsum : 2 * (∑ x ∈ C 0, d x) ≤ a 0 * (n - 2 * a 0) := by
        rw [mul_sum]
        calc
          (∑ x ∈ C 0, 2 * d x) ≤ ∑ _x ∈ C 0, (n - 2 * a 0) :=
            sum_le_sum fun x hx => by have := hlowdeg x hx; omega
          _ = _ := by simp [a, C]
      have hp1 := hpair 1 (by decide)
      have hp2 := hpair 2 (by decide)
      have hp3 := hpair 3 (by decide)
      have htotal : n^2 * (a 1 + a 2 + a 3) <
          25 * (n - 2 * a 0) * (∑ x ∈ C 0, d x) := by
        rw [← hbrow]
        simp only [mul_add]
        omega
      let x : ℚ := a 0
      let m : ℚ := n
      let s : ℚ := (∑ x ∈ C 0, d x : ℕ)
      have hmq : (0 : ℚ) ≤ m := by dsimp [m]; positivity
      have ha' : 2*x ≤ m := by dsimp [x, m]; exact_mod_cast ha
      have hbig' : 53*m ≤ 200*x := by dsimp [m, x]; exact_mod_cast hbig
      have htotal' : m^2 * (m - x) < 25 * (m-2*x) * s := by
        have hcard' : (a 1 : ℚ) + a 2 + a 3 = m - x := by
          have hc : (a 0 : ℚ) + a 1 + a 2 + a 3 = n := by exact_mod_cast hcard
          dsimp [m, x]; linarith
        have hcast : (n : ℚ)^2 * ((a 1 : ℚ) + a 2 + a 3) <
            25 * ((n : ℚ) - 2 * (a 0 : ℚ)) * s := by
          have h : ((n^2 * (a 1 + a 2 + a 3) : ℕ) : ℚ) <
              ((25 * (n - 2 * a 0) * (∑ x ∈ C 0, d x) : ℕ) : ℚ) := by exact_mod_cast htotal
          push_cast [Nat.cast_sub ha] at h
          simpa only [s, Nat.cast_sum] using h
        simpa only [hcard'] using hcast
      have hsum' : 2*s ≤ x*(m-2*x) := by
        have hcast : ((2 * (∑ x ∈ C 0, d x) : ℕ) : ℚ) ≤ ((a 0 * (n - 2*a 0) : ℕ) : ℚ) := by
          exact_mod_cast hsum
        push_cast [Nat.cast_sub ha] at hcast
        simpa only [s, Nat.cast_sum, x, m] using hcast
      have hprod : x*(m-2*x) ≤ (2491/20000 : ℚ)*m^2 := by
        have h1 : 0 ≤ (x - 53*m/200)*(2*x - 47*m/100) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith only [h1]
      have hlin : 25*(2491/20000 : ℚ)*(m-2*x) ≤ 2*(m-x) := by linarith
      have hmul1 := mul_le_mul_of_nonneg_left hsum' (show 0 ≤ 25*(m-2*x) by linarith)
      have hmul2 := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 25*(m-2*x) by linarith)
      have hmul3 := mul_le_mul_of_nonneg_left hlin (sq_nonneg m)
      linarith only [htotal', hmul1, hmul2, hmul3]
    exact hlow V G u v p c4 hTF hn hnot3 he29 he8 hD hmom hI hdeg hmin
      (fun x y hxy => (hmax x y hxy).2) huv hduv h41 h4e hsumR hR2 hR67 hER50 hER47
      hRnb hpalette hp hfull hfloor h32 h21 h10 hmid h2 hquad ha355 ha3 hpair hab hlowdeg

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
