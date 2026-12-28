import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-!
The degree sum of the largest color class bounds its size and forces a large
union of the class with a neighborhood. Split by whether such a union exceeds
99/200 of the vertices. When every union is at most that large, the color
class has size strictly below 103/400 of the vertices. In both cases a
fractional padding of the union gives a lower bound on its edge count.
-/

open scoped BigOperators
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

private lemma padded_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (t : ℚ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hmass : (Fintype.card V : ℚ) / 2 ≤ #S + ((Fintype.card V : ℚ) - #S) * t)
    (hfloor : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) :
    (Fintype.card V : ℚ)^2 <
      50 * (((G.induce (S : Set V)).edgeSet.ncard : ℚ) + (G.edgeSet.ncard : ℚ) * t) := by
  let w : V → ℚ := fun x => if x ∈ S then 1 else t
  have hw (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    by_cases hx : x ∈ S <;> simp [w, hx, ht, ht1]
  have hsum : ∑ x, w x = (#S : ℚ) + ((Fintype.card V : ℚ) - #S) * t := by
    have hw' (x : V) : w x = t + (if x ∈ S then 1 - t else 0) := by
      by_cases hx : x ∈ S <;> simp [w, hx]
    simp_rw [hw', sum_add_distrib, ← sum_filter]
    simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, card_univ]
    ring
  have hhalf : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ Fintype.card V := by
    exact_mod_cast (show 2 * (Fintype.card V / 2) ≤ Fintype.card V by omega)
  have hf := hfloor w hw (by rw [hsum]; linarith)
  let f : V → V → ℚ := fun x y => if x ∈ S ∧ y ∈ S ∧ G.Adj x y then 1 else 0
  let g : V → V → ℚ := fun x y => if G.Adj x y then 1 else 0
  have he (x y : V) : (if G.Adj x y then w x * w y else 0) ≤ f x y + t * g x y := by
    by_cases hxy : G.Adj x y
    · by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
        simp [w, f, g, hxy, hx, hy, ht, mul_le_of_le_one_right ht ht1]
    · simp [f, g, hxy]
  have hsumf : ∑ x, ∑ y, f x y = 2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
    have h (x : V) : ∑ y, f x y = if x ∈ S then (#(S.filter (G.Adj x)) : ℚ) else 0 := by
      by_cases hx : x ∈ S
      · simp only [f, hx, true_and, if_true, ← mem_filter, ← sum_filter,
          filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
      · simp [f, hx]
    simp_rw [h, ← sum_filter, filter_mem_eq_inter, univ_inter]
    exact_mod_cast (two_mul_induce_edgeSet_ncard G S).symm
  have hsumg : ∑ x, ∑ y, g x y = 2 * (G.edgeSet.ncard : ℚ) := by
    have h (x : V) : ∑ y, g x y = ((G.neighborSet x).ncard : ℚ) := by
      simp [g, ncard_neighborSet_eq_card_filter]
    simp_rw [h]
    exact_mod_cast (two_mul_edgeSet_ncard G).symm
  have hle := sum_le_sum fun x (_ : x ∈ (univ : Finset V)) =>
    sum_le_sum fun y (_ : y ∈ (univ : Finset V)) => he x y
  simp_rw [sum_add_distrib, ← mul_sum] at hle
  rw [hsumf, hsumg] at hle
  linarith only [hf, hle]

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
  n ≤ 4 * a 0 → 29 * n < 200 * a 3 →
  (∀ j, j ≠ 0 → n^2 * a j < 25 * (n - 2 * a 0) * b 0 j) →
  400 * a 0 < 103 * n → (∀ z ∈ C 0, 2 * (a 0 + d z) < n) →
  (∀ z ∈ C 0, 200 * (a 0 + d z) ≤ 99 * n) →
  (∃ z ∈ C 0, 49 * n < 100 * (a 0 + d z) ∧
    let S := C 0 ∪ univ.filter (G.Adj z)
    175 * n^2 < 10000 * (G.induce (S : Set V)).edgeSet.ncard) → False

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
  n ≤ 4 * a 0 → 29 * n < 200 * a 3 →
  (∀ j, j ≠ 0 → n^2 * a j < 25 * (n - 2 * a 0) * b 0 j) →
  125 * a 0 < 33 * n → (∀ z ∈ C 0, 2 * (a 0 + d z) < n) →
  (∃ z ∈ C 0, 99 * n < 200 * (a 0 + d z) ∧
    let S := C 0 ∪ univ.filter (G.Adj z)
    187 * n^2 < 10000 * (G.induce (S : Set V)).edgeSet.ncard) → False

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro hlo hhi V _ _ G _ u v p c n e N d R r C a b
    hTF hn hnot3 he29 he8 hD hmom hI hdeg hmin hmax huv hduv h41 h4e
    hsumR hR2 hR67 hER50 hER47 hRnb hpalette hp hfull hfloor
    h32 h21 h10 hmid h2 _hquad _ha355 ha3 hpair h53 hcap
  have hcolor (i : Fin 4) : ∀ x ∈ C i, ∀ y ∈ C i, ¬ G.Adj x y :=
    fun _ hx _ hy hxy => c.valid hxy
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hfiber (f : V → ℕ) :
      (∑ x : V, f x) = ∑ i : Fin 4, ∑ x ∈ C i, f x :=
    (sum_fiberwise_of_maps_to (g := fun x => c x) (fun _ _ => mem_univ _) f).symm
  have hcard : a 0 + a 1 + a 2 + a 3 = n := by
    have h := hfiber (fun _ => 1)
    simpa [Fin.sum_univ_four, a, C, n] using h.symm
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
  have hquarter : n ≤ 4 * a 0 := by omega
  have hsmall : 2 * a 0 ≤ n := by omega
  have htotal : n^2 * (a 1 + a 2 + a 3) < 25 * (n - 2 * a 0) * ∑ z ∈ C 0, d z := by
    have h1 := hpair 1 (by decide)
    have h2 := hpair 2 (by decide)
    have h3 := hpair 3 (by decide)
    rw [← hbrow]
    simp only [mul_add]
    omega
  let m : ℚ := n
  let x : ℚ := a 0
  let s : ℚ := ∑ z ∈ C 0, (d z : ℚ)
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast (show 0 < n by omega)
  have hx : m / 4 ≤ x := by
    have h : m ≤ 4 * x := by dsimp [m, x]; exact_mod_cast hquarter
    linarith
  have h265 : x < 53 * m / 200 := by
    have h : 200 * x < 53 * m := by dsimp [m, x]; exact_mod_cast h53
    linarith
  have hrow : m^2 * (m - x) < 25 * (m - 2 * x) * s := by
    have hcardq : x + (a 1 : ℚ) + a 2 + a 3 = m := by
      dsimp [x, m]
      exact_mod_cast hcard
    have hq := (show ((n^2 * (a 1 + a 2 + a 3) : ℕ) : ℚ) <
        ((25 * (n - 2 * a 0) * ∑ z ∈ C 0, d z : ℕ) : ℚ) by exact_mod_cast htotal)
    push_cast [Nat.cast_sub hsmall] at hq
    change m^2 * ((a 1 : ℚ) + a 2 + a 3) < 25 * (m - 2 * x) * s at hq
    rw [show (a 1 : ℚ) + a 2 + a 3 = m - x by linarith] at hq
    exact hq
  have hbound (L : ℚ) (hL : ∀ z ∈ C 0, x + (d z : ℚ) ≤ L) :
      m^2 * (m - x) < 25 * (m - 2 * x) * (x * (L - x)) := by
    have hs : s ≤ x * (L - x) := calc
      s ≤ ∑ _z ∈ C 0, (L - x) := sum_le_sum fun z hz => by linarith [hL z hz]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
    exact hrow.trans_le (mul_le_mul_of_nonneg_left hs (by linarith))
  have h264 : 125 * a 0 < 33 * n := by
    by_contra! h
    have hq : 33 * m ≤ 125 * x := by dsimp [m, x]; exact_mod_cast h
    let t := x - 33 * m / 125
    have ht : 0 ≤ t := by dsimp [t]; linarith
    have hb := hbound (m / 2) fun z hz => by
      have hzq : 2 * (x + (d z : ℚ)) < m := by
        dsimp [x, m]
        exact_mod_cast hcap z hz
      linarith
    have hpoly :
        m^2 * (m - x) - 25 * (m - 2 * x) * (x * (m / 2 - x)) =
          t^2 * (52 * m / 5 - 50 * t) + 3057 * t * m^2 / 1250 + 127 * m^3 / 156250 := by
      dsimp [t]
      ring
    have hterm : 0 ≤ t^2 * (52 * m / 5 - 50 * t) :=
      mul_nonneg (sq_nonneg _) (by dsimp [t]; linarith)
    have hterm' : 0 ≤ 3057 * t * m^2 / 1250 := by positivity
    have hm3 : 0 ≤ 127 * m^3 / 156250 := by positivity
    linarith only [hb, hpoly, hterm, hterm', hm3]
  have hlarge : ∃ z ∈ C 0, 49 * m / 100 + 2 * (x - m / 4) / 3 < x + (d z : ℚ) := by
    by_contra! h
    have hb := hbound _ h
    let t := x - m / 4
    have ht : 0 ≤ t := sub_nonneg.mpr hx
    have hpoly :
        m^2 * (m - x) - 25 * (m - 2 * x) * (x * (49 * m / 100 + 2 * t / 3 - x)) =
          t^2 * (12 * m - 50 * t / 3) + t * m^2 / 24 := by
      dsimp [t]
      ring
    have hterm : 0 ≤ t^2 * (12 * m - 50 * t / 3) :=
      mul_nonneg (sq_nonneg _) (by dsimp [t]; linarith)
    have hterm' : 0 ≤ t * m^2 / 24 := by positivity
    change m^2 * (m - x) < 25 * (m - 2 * x) * (x * (49 * m / 100 + 2 * t / 3 - x)) at hb
    linarith only [hb, hpoly, hterm, hterm']
  obtain ⟨z, hz, hzlarge⟩ := hlarge
  have hz49 : 49 * n < 100 * (a 0 + d z) := by
    have h : 49 * m < 100 * (x + (d z : ℚ)) := by linarith
    dsimp [m, x] at h
    exact_mod_cast h
  have hcut (y : V) (hy : y ∈ C 0) (t : ℚ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
      (hmass : m / 2 ≤ x + (d y : ℚ) + (m - (x + (d y : ℚ))) * t) :
      let S := C 0 ∪ univ.filter (G.Adj y)
      m^2 < 50 * (((G.induce (S : Set V)).edgeSet.ncard : ℚ) + (e : ℚ) * t) := by
    let B : Finset V := univ.filter (G.Adj y)
    have hdis : Disjoint (C 0) B := disjoint_left.mpr fun v hv hvB =>
      hcolor 0 y hy v hv (mem_filter.mp hvB).2
    have hB : #B = d y := (ncard_neighborSet_eq_card_filter G y).symm
    have hS : (#(C 0 ∪ B) : ℚ) = x + (d y : ℚ) := by
      rw [card_union_of_disjoint hdis, hB, Nat.cast_add]
    exact padded_cut G (C 0 ∪ B) t ht ht1 (by rw [hS]; exact hmass) hfloor
  have heq : 8 * (e : ℚ) ≤ m^2 := by dsimp [m]; exact_mod_cast he8
  by_cases h99 : ∃ y ∈ C 0, 99 * n < 200 * (a 0 + d y)
  · obtain ⟨y, hy, hy99⟩ := h99
    have hyq : 99 * m < 200 * (x + (d y : ℚ)) := by
      dsimp [m, x]
      exact_mod_cast hy99
    have hc := hcut y hy (1/101) (by norm_num) (by norm_num) (by linarith only [hyq])
    dsimp only at hc
    have hq : 187 * n^2 < 10000 *
        (G.induce ((C 0 ∪ univ.filter (G.Adj y) : Finset V) : Set V)).edgeSet.ncard := by
      have h : 187 * m^2 < 10000 *
          ((G.induce ((C 0 ∪ univ.filter (G.Adj y) : Finset V) : Set V)).edgeSet.ncard : ℚ) :=
        by linarith only [hc, heq, sq_nonneg m]
      dsimp [m] at h
      exact_mod_cast h
    exact hhi V G u v p c hTF hn hnot3 he29 he8 hD hmom hI hdeg hmin hmax huv hduv
      h41 h4e hsumR hR2 hR67 hER50 hER47 hRnb hpalette hp hfull hfloor
      h32 h21 h10 hmid h2 hquarter ha3 hpair h264 hcap ⟨y, hy, hy99, hq⟩
  · push Not at h99
    have hz99 : 200 * (x + (d z : ℚ)) ≤ 99 * m := by
      dsimp [x, m]
      exact_mod_cast h99 z hz
    have h103 : 400 * a 0 < 103 * n := by
      have h : 400 * x < 103 * m := by linarith only [hz99, hzlarge]
      dsimp [x, m] at h
      exact_mod_cast h
    have hzq : 49 * m < 100 * (x + (d z : ℚ)) := by
      dsimp [m, x]
      exact_mod_cast hz49
    have hc := hcut z hz (1/51) (by norm_num) (by norm_num) (by linarith only [hzq])
    dsimp only at hc
    have hq : 175 * n^2 < 10000 *
        (G.induce ((C 0 ∪ univ.filter (G.Adj z) : Finset V) : Set V)).edgeSet.ncard := by
      have h : 175 * m^2 < 10000 *
          ((G.induce ((C 0 ∪ univ.filter (G.Adj z) : Finset V) : Set V)).edgeSet.ncard : ℚ) :=
        by linarith only [hc, heq, sq_nonneg m]
      dsimp [m] at h
      exact_mod_cast h
    exact hlo V G u v p c hTF hn hnot3 he29 he8 hD hmom hI hdeg hmin hmax huv hduv
      h41 h4e hsumR hR2 hR67 hER50 hER47 hRnb hpalette hp hfull hfloor
      h32 h21 h10 hmid h2 hquarter ha3 hpair h103 hcap h99 ⟨z, hz, hz49, hq⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
