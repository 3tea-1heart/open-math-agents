import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1
import Mathlib
-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H2.R1.H1.R1.H1.R1.H3.R1
-- Credit: @Digital-ZEL
/-!
# Improving an independent high-degree cut by a neighborhood switch

The seven-neighbor floor on every pivot gives hD ≤ 2P, where h is
the number of degree-seven vertices, D the total deficit from seven,
and P the deficit weighted by incidence with those vertices. Initially
put all high vertices on one side. For each low center, move its low
neighbors of positive gain to the high side. Triangle-freeness makes
their gains additive. A low vertex with degree q and k high neighbors
has gain max(0,q-2k) and occurs at q-k centers.

If every cut fails, the sum of the gains at one center is at most B
where 2B ≤ 119-14h-D. It is also at most six times the number of
low neighbors there. Combine these bounds using a nonnegative slack
term. The finite point inequalities below rule out h = 5, 6, 7 and
h = 4 with D ≥ 32. With four high vertices, the low neighbors
of a low center must collectively reach the high vertices the center
misses. Each of the first two required incidences reduces the crude
gain cap by two. If all low vertices meet the high set, each individual
gain is at most four instead of six. If some vertex misses them all,
every low vertex has a low neighbor. The sharpened inequalities and
degree parity first force 64 to 66 edges and a degree-four vertex
adjacent to at least three high vertices.

A vertex of type (4,3) has one low neighbor. This is the only
possible exclusive neighbor of the high vertex it misses. Counting
these incidences excludes (4,3). The remaining inequalities force
two vertices of type (4,4) and at least twelve of type (6,1).
At 64 edges, the latter incidence bound is tight. Every two low
vertices of degree below six must share a high neighbor, contradicting
the equal division of the residual degree deficit across high columns.
At 65 and 66 edges we obtain exactly three candidate histograms in
total. H1 keeps at most three high vertices. H2 retains four with
these additional necessary conditions.
-/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1
open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 8500000 in
lemma arithmetic (h n D P B : ℕ) (size : n+h=22) (small : h ≤ 7)
    (base : n ≤ D) (lower : h*D ≤ 2*P)
    (hi : 14*h + 2*B + D ≤ 119) (lo : 118 ≤ 14*h + 2*B + D)
    (use : ∀ t a e b c, t ≤ 2*B → (∀ i j : Fin 7, let q := i.val; let k := j.val;     4 ≤ q → k ≤ q → k ≤ h → (k = q → h ≤ q) →     c + e * (k * (7-q)) ≤       (2 * ((q-k) * (q-2*k)) + (t-12*(q-k))) + (a+e) * k + b * (6-q)) →
      n*c + e*P ≤ n*(2*B) + (a+e)*(7*h) + b*(D-n)) :
    h ≤ 3 ∨ h = 4 ∧ D ≤ 31 := by
  by_cases few : h ≤ 3
  · exact Or.inl few
  have cases : h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · have sn : n = 18 := by omega
    subst n
    by_cases low : D ≤ 31
    · exact Or.inr ⟨rfl,low⟩
    by_cases a : D ≤ 35
    · have := use 28 32 22 46 72 (by omega) (by decide +kernel)
      omega
    by_cases b : D ≤ 45
    · have := use 18 32 19 42 72 (by omega) (by decide +kernel)
      omega
    have := use 0 46 23 36 72 (by omega) (by decide +kernel)
    omega
  · have sn : n = 17 := by omega
    subst n
    by_cases a : D ≤ 27
    · have := use 22 24 38 112 64 (by omega) (by decide +kernel)
      have par : D = 2*(D/2) ∨ D = 2*(D/2)+1 := by omega
      rcases par with p|p <;> omega
    have := use 0 24 26 74 64 (by omega) (by decide +kernel)
    have par : D = 2*(D/2) ∨ D = 2*(D/2)+1 := by omega
    rcases par with p|p <;> omega
  · have sn : n = 16 := by omega
    subst n
    by_cases a : D ≤ 22
    · have := use 12 22 60 212 60 (by omega) (by decide +kernel)
      omega
    have := use 0 24 28 80 64 (by omega) (by decide +kernel)
    omega
  · have sn : n = 15 := by omega
    subst n
    have := use 0 15 60 225 45 (by omega) (by decide +kernel)
    omega

set_option maxHeartbeats 8500000 in
lemma aggregate (L : Finset (Fin 25)) (q k r gain : (Fin 25) → ℕ) (h D P B : ℕ)
    (qlo : ∀ i ∈ L, 4 ≤ q i) (qhi : ∀ i ∈ L, q i ≤ 6)
    (split : ∀ i, r i + k i = q i)
    (kh : ∀ i ∈ L, k i ≤ h) (remote : ∀ i ∈ L, k i = q i → h ≤ q i)
    (total : (∑ i ∈ L, k i) = 7*h)
    (deficit : (∑ i ∈ L, (7-q i)) = D)
    (product : (∑ i ∈ L, k i * (7-q i)) = P)
    (balance : (∑ i ∈ L, r i * (q i-2*k i)) = ∑ i ∈ L, gain i)
    (lim : ∀ i ∈ L, gain i ≤ B) (cap : ∀ i ∈ L, gain i ≤ 6*r i)
    (t a e b c : ℕ) (bound : t ≤ 2*B) (ok : (∀ i j : Fin 7, let q := i.val; let k := j.val;     4 ≤ q → k ≤ q → k ≤ h → (k = q → h ≤ q) →     c + e * (k * (7-q)) ≤       (2 * ((q-k) * (q-2*k)) + (t-12*(q-k))) + (a+e) * k + b * (6-q))) :
    L.card*c + e*P ≤ L.card*(2*B) + (a+e)*(7*h) + b*(D-L.card) := by
  have one (i : (Fin 25)) (hi : i ∈ L) :
      c + e*(k i * (7-q i)) ≤
        (2*(r i*(q i-2*k i)) + (t-12*r i)) + (a+e) * k i + b * (6-q i) := by
    have d := qhi i hi
    have s := split i
    have z := ok ⟨q i,by omega⟩ ⟨k i,by omega⟩ (qlo i hi) (by simp; omega) (kh i hi) (remote i hi)
    simp only at z
    rwa [show q i - k i = r i by omega] at z
  have rest : (∑ i ∈ L, (6-q i)) = D-L.card := by
    have z : (∑ i ∈ L, ((6-q i)+1)) = D := by
      rw [← deficit]
      exact sum_congr rfl fun i hi => by have := qhi i hi; omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at z
    omega
  have maxed := sum_le_sum (s := L) fun i hi =>
    show 2*gain i + (t-12*r i) ≤ 2*B by have := lim i hi; have := cap i hi; omega
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at maxed
  have z := sum_le_sum one
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,product,total,balance,rest] at z
  omega

set_option maxHeartbeats 8500000 in
lemma countInside (G : SimpleGraph (Fin 25)) (W A : Finset (Fin 25)) (sub : A ⊆ W) :
    (∑ i ∈ W \ A, (A.filter (G.Adj i)).card) +
      (∑ i ∈ A, (A.filter (G.Adj i)).card) = ∑ i ∈ A, (W.filter (G.Adj i)).card := by
  rw [sum_sdiff sub]
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j i]

set_option maxHeartbeats 8500000 in
lemma move (G : SimpleGraph (Fin 25)) (W H X : Finset (Fin 25))
    (sub : H ⊆ W) (xs : X ⊆ W \ H)
    (hs : ∀ i ∈ H, (W.filter (G.Adj i)).card = 7)
    (fh : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (fx : ∀ i ∈ X, ∀ j ∈ X, ¬ G.Adj i j)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    14 * H.card + 2 * (∑ i ∈ X, ((W.filter (G.Adj i)).card - 2*(H.filter (G.Adj i)).card)) +
      34 < ∑ i ∈ W, (W.filter (G.Adj i)).card := by
  let q := fun i => (W.filter (G.Adj i)).card
  let k := fun i => (H.filter (G.Adj i)).card
  let Y := X.filter (fun i => 2*k i < q i)
  let A := H ∪ Y
  have yx : Y ⊆ X := filter_subset _ _
  have d : Disjoint H Y := disjoint_left.mpr fun i hi yi => (mem_sdiff.mp (xs (yx yi))).2 hi
  have s : A ⊆ W := union_subset sub (yx.trans (xs.trans sdiff_subset))
  have gain : (∑ i ∈ X, (q i - 2*k i)) + 2 * (∑ i ∈ Y, k i) = ∑ i ∈ Y, q i := by
    have rem : ∑ i ∈ X \ Y, (q i - 2*k i) = 0 := by
      apply sum_eq_zero
      intro i hi
      obtain ⟨ix,iy⟩ := mem_sdiff.mp hi
      exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => iy (mem_filter.mpr ⟨ix,h⟩))
    rw [← sum_sdiff yx (f := fun i => q i - 2*k i),rem,zero_add,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i hi => Nat.sub_add_cancel (le_of_lt (mem_filter.mp hi).2)
  have split (i : (Fin 25)) : (A.filter (G.Adj i)).card =
      k i + (Y.filter (G.Adj i)).card := by
    rw [show A = H ∪ Y from rfl,filter_union,card_union_of_disjoint
      (Disjoint.mono (filter_subset _ _) (filter_subset _ _) d)]
  have inH (i : (Fin 25)) (hi : i ∈ H) :
      (A.filter (G.Adj i)).card = (Y.filter (G.Adj i)).card := by
    have z : k i = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr (fh i hi))
    rw [split,z,zero_add]
  have inY (i : (Fin 25)) (hi : i ∈ Y) : (A.filter (G.Adj i)).card = k i := by
    have z : (Y.filter (G.Adj i)).card = 0 :=
      card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j hj => fx i (yx hi) j (yx hj))
    rw [split,z,add_zero]
  have symm : (∑ i ∈ H, (Y.filter (G.Adj i)).card) = ∑ i ∈ Y, k i := by
    simp only [k,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j i]
  have cnt := countInside G W A s
  change (∑ i ∈ W \ A, (A.filter (G.Adj i)).card) +
      (∑ i ∈ H ∪ Y, (A.filter (G.Adj i)).card) = ∑ i ∈ H ∪ Y, q i at cnt
  have h7 : ∀ i ∈ H, q i = 7 := hs
  rw [sum_union d,sum_congr (show H = H from rfl) inH,
    sum_congr (show Y = Y from rfl) inY,symm,sum_union d,sum_congr (show H = H from rfl) h7,
    sum_const,smul_eq_mul] at cnt
  let c : (Fin 25) → Bool := fun i => decide (i ∈ A)
  have loss : 34 < ∑ i ∈ W, ∑ j ∈ W,
      if G.Adj i j ∧ c i = c j then (1:ℕ) else 0 :=
    lt_of_not_ge fun h => hard ⟨c,h⟩
  have eq := OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.cut G W A s
  change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) +
      2 * (∑ i ∈ W \ A, (A.filter (G.Adj i)).card) = ∑ i ∈ W, q i at eq
  change 14 * H.card + 2 * (∑ i ∈ X, (q i - 2*k i)) + 34 < ∑ i ∈ W, q i
  rw [← gain] at cnt
  change (∑ i ∈ W \ A, (A.filter (G.Adj i)).card) + (Y.sum k + Y.sum k) =
    H.card * 7 + ((∑ i ∈ X, (q i - 2*k i)) + 2 * Y.sum k) at cnt
  clear symm gain
  omega

set_option maxHeartbeats 9000000 in
lemma fourBudget (L : Finset (Fin 25)) (q k r gain : (Fin 25) → ℕ) (D P B : ℕ)
    (size : L.card = 18) (bounds : 18 ≤ D ∧ D ≤ 31) (price : 2*D ≤ P) (even : ∃ t, D = 2*t)
    (budget : 62 ≤ 2*B + D ∧ 2*B + D ≤ 63)
    (qlo : ∀ i ∈ L, 4 ≤ q i) (qhi : ∀ i ∈ L, q i ≤ 6)
    (split : ∀ i, r i + k i = q i) (kh : ∀ i ∈ L, k i ≤ 4)
    (total : (∑ i ∈ L, k i) = 28)
    (deficit : (∑ i ∈ L, (7-q i)) = D)
    (product : (∑ i ∈ L, k i * (7-q i)) = P)
    (balance : (∑ i ∈ L, r i * (q i-2*k i)) = ∑ i ∈ L, gain i)
    (lim : ∀ i ∈ L, gain i ≤ B)
    (reach : ∀ i ∈ L, gain i + 2 * min 2 (4-k i) ≤ 6*r i)
    (plain : (∀ i ∈ L, 1 ≤ k i) → ∀ i ∈ L, gain i ≤ 4*r i)
    (isolated : (∃ i ∈ L, k i = 0) → ∀ i ∈ L, k i < q i) :
    22 ≤ D ∧ D ≤ 27 ∧ ∃ i ∈ L, q i = 4 ∧ 3 ≤ k i := by
  obtain ⟨t0,ht0⟩ := even
  have rest : (∑ i ∈ L, (6-q i)) = D-18 := by
    have z : (∑ i ∈ L, ((6-q i)+1)) = D := by
      rw [← deficit]
      exact sum_congr rfl fun i hi => by have := qhi i hi; omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,size] at z
    omega
  have bot : 22 ≤ D := by
    have z := sum_le_sum (s := L) fun i hi =>
      show k i * (7-q i) ≤ k i + 4*(6-q i) by
        rw [show 7-q i = 1+(6-q i) by have := qhi i hi; omega, Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (kh i hi)) _
    rw [sum_add_distrib,← mul_sum,product,total,rest] at z
    omega
  let Z := ∑ i ∈ L, if k i = 0 then 1 else (0:ℕ)
  have use (m t a e b c w : ℕ) (ht : t ≤ 2*B)
      (pre : ∀ i ∈ L, (m = 0 → 1 ≤ k i) ∧ (m = 1 → k i < q i) ∧
        (m = 2 → q i = 4 → k i ≤ 2))
      (ok : ∀ i j : Fin 7, let x := i.val; let y := j.val
        4 ≤ x → y ≤ x → y ≤ 4 → (m = 0 → 1 ≤ y) → (m = 1 → y < x) →
        (m = 2 → x = 4 → y ≤ 2) →
        c + w * (if y = 0 then 1 else 0) + e*(y*(7-x)) ≤
          2*((x-y)*(x-2*y)) + (t - (if m = 0 then 8*(x-y)
            else 12*(x-y) - 4*min 2 (4-y))) + (a+e)*y + b*(6-x)) :
      18*c + w*Z + e*P ≤ 18*(2*B) + (a+e)*28 + b*(D-18) := by
    let u (i : (Fin 25)) := if m = 0 then 8*r i else 12*r i - 4*min 2 (4-k i)
    have cap (i : (Fin 25)) (hi : i ∈ L) : 2*gain i ≤ u i := by
      dsimp [u]
      split
      next h => have := plain (fun z hz => (pre z hz).1 h) i hi; omega
      next => have := reach i hi; omega
    have one (i : (Fin 25)) (hi : i ∈ L) :
        c + w*(if k i = 0 then 1 else 0) + e*(k i * (7-q i)) ≤
        2*(r i*(q i-2*k i)) + (t-u i) + (a+e)*k i + b*(6-q i) := by
      have d := qhi i hi
      have s := split i
      have p := kh i hi
      obtain ⟨f,g,h⟩ := pre i hi
      have z := ok ⟨q i,by omega⟩ ⟨k i,by omega⟩ (qlo i hi) (show k i ≤ q i by omega) p f g h
      simp only at z
      rw [show q i - k i = r i by omega] at z
      exact z
    have maxed := sum_le_sum (s := L) fun i hi =>
      show 2*gain i + (t-u i) ≤ 2*B by have := lim i hi; have := cap i hi; omega
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,size] at maxed
    have z := sum_le_sum one
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,product,total,balance,rest,size] at z
    unfold Z
    omega
  have top : D ≤ 27 := by
    by_contra! big
    by_cases none : ∃ i ∈ L, k i = 0
    · have pre (i : (Fin 25)) (hi : i ∈ L) : (1 = 0 → 1 ≤ k i) ∧ (1 = 1 → k i < q i) ∧
          (1 = 2 → q i = 4 → k i ≤ 2) := by have := isolated none i hi; omega
      have zp : 1 ≤ Z := by
        obtain ⟨i,hi,zero⟩ := none
        have := single_le_sum (f := fun j => if k j = 0 then 1 else (0:ℕ))
          (fun j _ => Nat.zero_le _) hi
        simpa only [zero,if_true] using this
      by_cases lo : D ≤ 29
      · have := use 1 34 24 21 46 64 8 (by omega) pre (by decide +kernel)
        omega
      have := use 1 32 32 22 42 72 0 (by omega) pre (by decide +kernel)
      omega
    · have pre (i : (Fin 25)) (hi : i ∈ L) : (0 = 0 → 1 ≤ k i) ∧ (0 = 1 → k i < q i) ∧
          (0 = 2 → q i = 4 → k i ≤ 2) := by
        have ne : k i ≠ 0 := fun eq => none ⟨i,hi,eq⟩
        omega
      by_cases lo : D ≤ 29
      · have := use 0 34 26 17 32 66 0 (by omega) pre (by decide +kernel)
        omega
      have := use 0 32 28 18 34 68 0 (by omega) pre (by decide +kernel)
      omega
  refine ⟨bot,top,?_⟩
  by_contra bad
  have pre (i : (Fin 25)) (hi : i ∈ L) : (2 = 0 → 1 ≤ k i) ∧ (2 = 1 → k i < q i) ∧
      (2 = 2 → q i = 4 → k i ≤ 2) := by
    have : ¬(q i = 4 ∧ 3 ≤ k i) := fun p => bad ⟨i,hi,p⟩
    omega
  by_cases lo : D ≤ 23
  · have := use 2 40 32 44 92 72 0 (by omega) pre (by decide +kernel)
    omega
  by_cases mid : D ≤ 25
  · have := use 2 38 32 44 94 72 0 (by omega) pre (by decide +kernel)
    omega
  have := use 2 36 32 38 78 72 0 (by omega) pre (by decide +kernel)
  omega

set_option maxHeartbeats 9000000 in
lemma twice (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) :
    ∃ m : ℕ, (∑ i ∈ W, (W.filter (G.Adj i)).card) = 2*m := by
  induction W using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a W hn ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m+(W.filter (G.Adj a)).card,?_⟩
    have other (i : (Fin 25)) (_ : i ∈ W) : ((insert a W).filter (G.Adj i)).card =
        (W.filter (G.Adj i)).card + if G.Adj a i then 1 else 0 := by
      rw [card_filter,sum_insert hn,← card_filter,G.adj_comm i a,add_comm]
    rw [sum_insert hn,sum_congr (show W = W from rfl) other,sum_add_distrib,hm,← card_filter]
    have e : ((insert a W).filter (G.Adj a)).card = (W.filter (G.Adj a)).card := by
      rw [card_filter,sum_insert hn,← card_filter,if_neg (G.loopless.irrefl a),zero_add]
    rw [e]
    change (W.filter (G.Adj a)).card + (2*m+(W.filter (G.Adj a)).card) = _
    omega

set_option maxHeartbeats 9000000 in
lemma relief (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (sub : H ⊆ W) (four : H.card = 4)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (low : ∀ i ∈ W \ H, (W.filter (G.Adj i)).card ≤ 6) (i : (Fin 25)) (hi : i ∈ W \ H) :
    (∑ j ∈ (W \ H).filter (G.Adj i),
      ((W.filter (G.Adj j)).card - 2*(H.filter (G.Adj j)).card)) +
       2*min 2 (4-(H.filter (G.Adj i)).card) ≤ 6*((W \ H).filter (G.Adj i)).card := by
  let X := (W \ H).filter (G.Adj i)
  let Y := H \ H.filter (G.Adj i)
  let k (j : (Fin 25)) := (H.filter (G.Adj j)).card
  let q (j : (Fin 25)) := (W.filter (G.Adj j)).card
  have count : Y.card = 4-k i := by unfold Y k; rw [card_sdiff_of_subset (filter_subset _ _),four]
  have enough : 4-k i ≤ ∑ j ∈ X, k j := by
    have b := sum_le_sum (s := Y) fun y hy =>
      show 1 ≤ (X.filter (G.Adj y)).card by
        obtain ⟨yh,non⟩ := mem_sdiff.mp hy
        obtain ⟨iw,il⟩ := mem_sdiff.mp hi
        obtain ⟨z,hz,iz,yz⟩ := common i iw y (sub yh) (fun e => il (e ▸ yh))
          (fun e => non (mem_filter.mpr ⟨yh,e⟩))
        have zl : z ∈ W \ H := mem_sdiff.mpr ⟨hz,fun zh => free y yh z zh yz⟩
        exact card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨zl,iz⟩,yz⟩⟩
    rw [sum_const,smul_eq_mul,mul_one,count] at b
    refine b.trans ?_
    simp only [k,card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro j hj
    simp_rw [G.adj_comm _ j,← card_filter]
    exact card_le_card (filter_subset_filter _ sdiff_subset)
  have cover : min 2 (4-k i) ≤ ∑ j ∈ X, min 2 (k j) := by
    by_cases big : ∃ j ∈ X, 2 ≤ k j
    · obtain ⟨j,hj,large⟩ := big
      have u := single_le_sum (f := fun z => min 2 (k z)) (fun z _ => Nat.zero_le _) hj
      omega
    · have z := sum_congr (show X = X from rfl) fun j hj =>
        show min 2 (k j) = k j from min_eq_right (by
          have : ¬2 ≤ k j := fun b => big ⟨j,hj,b⟩
          omega)
      rw [z]
      exact (min_le_right _ _).trans enough
  have u := sum_le_sum (s := X) fun j hj =>
    show q j - 2*k j + 2*min 2 (k j) ≤ 6 by
      have : q j ≤ 6 := low j (mem_filter.mp hj).1
      omega
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at u
  change (∑ j ∈ X, (q j - 2*k j)) + 2*min 2 (4-k i) ≤ 6*X.card
  omega

/- Numerical obstruction to a degree-four vertex missing exactly one high vertex. -/
set_option maxHeartbeats 12000000 in
lemma multiBound (L : Finset (Fin 25)) (q k : (Fin 25) → ℕ) (D P : ℕ)
    (size : L.card = 18) (price : 2*D ≤ P)
    (qlo : ∀ i ∈ L, 4 ≤ q i) (qhi : ∀ i ∈ L, q i ≤ 6)
    (kh : ∀ i ∈ L, k i ≤ 4)
    (total : (∑ i ∈ L, k i) = 28)
    (deficit : (∑ i ∈ L, (6-q i)) = D-18) (base : 18 ≤ D)
    (product : (∑ i ∈ L, k i * (7-q i)) = P) :
    (L.filter (fun i => 2 ≤ k i)).card ≤ 6 + (L.filter (fun i => k i = 0)).card := by
  have point : ∀ x y : Fin 7, 4 ≤ x.val → y.val ≤ 4 →
      2*(if 2 ≤ y.val then 1 else 0) + 2 + y.val*(7-x.val) ≤
        2*(if y.val = 0 then 1 else 0) + 3*y.val + 2*(6-x.val) := by decide +kernel
  have s := sum_le_sum (s := L) fun i hi =>
    show 2*(if 2 ≤ k i then 1 else 0) + 2 + k i*(7-q i) ≤
        2*(if k i = 0 then 1 else 0) + 3*k i + 2*(6-q i) from
    point ⟨q i, by have := qhi i hi; omega⟩ ⟨k i,by have := kh i hi; omega⟩ (qlo i hi) (kh i hi)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,size,total,product,deficit] at s
  rw [card_filter,card_filter]
  omega

set_option maxHeartbeats 12000000 in
lemma zeroBudget (L : Finset (Fin 25)) (q k r gain : (Fin 25) → ℕ) (D P B : ℕ)
    (size : L.card = 18) (cases : D = 22 ∨ D = 24 ∨ D = 26)
    (price : 2*D ≤ P) (budget : 2*B + D = 62)
    (qlo : ∀ i ∈ L, 4 ≤ q i) (qhi : ∀ i ∈ L, q i ≤ 6)
    (split : ∀ i, r i + k i = q i) (kh : ∀ i ∈ L, k i ≤ 4)
    (total : (∑ i ∈ L, k i) = 28)
    (deficit : (∑ i ∈ L, (6-q i)) = D-18)
    (product : (∑ i ∈ L, k i * (7-q i)) = P)
    (balance : (∑ i ∈ L, r i * (q i-2*k i)) = ∑ i ∈ L, gain i)
    (lim : ∀ i ∈ L, gain i ≤ B)
    (reach : ∀ i ∈ L, gain i + 2 * min 2 (4-k i) ≤ 6*r i)
    (isolated : ∀ i ∈ L, k i < q i)
    (many : 7 ≤ (L.filter (fun i => 2 ≤ k i)).card) :
    let A := (L.filter (fun i => q i = 4 ∧ k i = 3)).card
    D = 26 ∧ 3 ≤ A ∧ (L.filter (fun i => k i = 0)).card < A := by
  let A := (L.filter (fun i => q i = 4 ∧ k i = 3)).card
  let M := (L.filter (fun i => 2 ≤ k i)).card
  let Z := (L.filter (fun i => k i = 0)).card
  have use (t a e b c m z w : ℕ) (ht : t = B)
      (ok : ∀ i j : Fin 7, let x := i.val; let y := j.val
        4 ≤ x → y < x → y ≤ 4 →
        c + e*(y*(7-x)) + m*(if 2 ≤ y then 1 else 0) + z*(if y = 0 then 1 else 0) ≤
          (x-y)*(x-2*y) + (t - (6*(x-y) - 2*min 2 (4-y))) +
          (a+e)*y + b*(6-x) + w*(if x = 4 ∧ y = 3 then 1 else 0)) :
      18*c + e*P + m*M + z*Z ≤ 18*t + (a+e)*28 + b*(D-18) + w*A := by
    let u (i : (Fin 25)) := 6*r i - 2*min 2 (4-k i)
    have one (i : (Fin 25)) (hi : i ∈ L) :
        c + e*(k i*(7-q i)) + m*(if 2 ≤ k i then 1 else 0) + z*(if k i = 0 then 1 else 0) ≤
        r i*(q i-2*k i) + (t-u i) + (a+e)*k i + b*(6-q i) +
          w*(if q i = 4 ∧ k i = 3 then 1 else 0) := by
      have d := qhi i hi
      have s := split i
      have p := kh i hi
      have v := ok ⟨q i,by omega⟩ ⟨k i,by omega⟩ (qlo i hi) (isolated i hi) p
      simp only at v
      rw [show q i - k i = r i by omega] at v
      exact v
    have top := sum_le_sum (s := L) fun i hi =>
      show gain i + (t-u i) ≤ t by
        have := lim i hi
        have := reach i hi
        unfold u
        omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,size] at top
    have v := sum_le_sum one
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,product,total,balance,deficit,size] at v
    unfold M Z A
    simp only [card_filter]
    omega
  change 7 ≤ M at many
  change D = 26 ∧ 3 ≤ A ∧ Z < A
  rcases cases with h|h|h
  · have := use 20 16 29 74 36 0 0 0 (by omega) (by decide +kernel)
    omega
  · have := use 19 16 26 67 36 4 0 0 (by omega) (by decide +kernel)
    omega
  · have := use 18 13 14 28 33 0 0 8 (by omega) (by decide +kernel)
    have := use 18 12 12 25 32 0 4 4 (by omega) (by decide +kernel)
    omega

/- A degree-four vertex with three high neighbors singles out the only
possible exclusive neighbor of the high vertex it misses. -/
set_option maxHeartbeats 12000000 in
lemma thinStar (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (sub : H ⊆ W)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (a : (Fin 25)) (ha : a ∈ W \ H) (one : ((W \ H).filter (G.Adj a)).card = 1)
    (h : (Fin 25)) (hh : h ∈ H) (miss : ¬ G.Adj a h) :
    (((W \ H).filter fun x => (H.filter (G.Adj x)).card = 1).filter (G.Adj h)).card ≤ 1 := by
  obtain ⟨aw,al⟩ := mem_sdiff.mp ha
  obtain ⟨b,hb,ab,hb'⟩ := common a aw h (sub hh) (fun e => al (e ▸ hh)) miss
  have bl : b ∈ W \ H := mem_sdiff.mpr ⟨hb,fun bh => free h hh b bh hb'⟩
  have uniq (y : (Fin 25)) (hy : y ∈ W \ H) (e : G.Adj a y) : y = b :=
    card_le_one.mp one.le y (mem_filter.mpr ⟨hy,e⟩) b (mem_filter.mpr ⟨bl,ab⟩)
  refine card_le_one_iff_subset_singleton.mpr ⟨b,?_⟩
  intro x hx
  obtain ⟨xl,hx'⟩ := mem_filter.mp hx
  obtain ⟨xw,kx⟩ := mem_filter.mp xl
  apply mem_singleton.mpr
  by_cases ax : G.Adj a x
  · exact uniq x xw ax
  obtain ⟨y,hy,ay,xy⟩ := common a aw x (mem_sdiff.mp xw).1 (fun e => miss (e ▸ hx'.symm)) ax
  by_cases yh : y ∈ H
  · have eq : y = h := card_le_one.mp kx.le y (mem_filter.mpr ⟨yh,xy⟩) h (mem_filter.mpr ⟨hh,hx'.symm⟩)
    exact (miss (eq ▸ ay)).elim
  have eq := uniq y (mem_sdiff.mpr ⟨hy,yh⟩) ay
  exact (tri _ (is3Clique_triple_iff.mpr ⟨hx',hb',show G.Adj x b from eq ▸ xy⟩)).elim

set_option maxHeartbeats 12000000 in
lemma manyMulti (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (sub : H ⊆ W) (four : H.card = 4)
    (full : ∀ h ∈ H, (W.filter (G.Adj h)).card = 7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (a : (Fin 25)) (ha : a ∈ W \ H) (one : ((W \ H).filter (G.Adj a)).card = 1)
    (three : (H.filter (G.Adj a)).card = 3) :
    7 ≤ ((W \ H).filter fun i => 2 ≤ (H.filter (G.Adj i)).card).card := by
  obtain ⟨h,hh,miss⟩ : ∃ h ∈ H, ¬ G.Adj a h := by
    by_contra! bad
    rw [filter_true_of_mem bad,four] at three
    contradiction
  let X := ((W \ H).filter fun x => (H.filter (G.Adj x)).card = 1).filter (G.Adj h)
  let Y := W.filter (G.Adj h)
  have small : X.card ≤ 1 := thinStar G W H sub free tri common a ha one h hh miss
  have n : Y.card = 7 := full h hh
  have le : insert a (Y \ X) ⊆ ((W \ H).filter fun i => 2 ≤ (H.filter (G.Adj i)).card) := by
    apply insert_subset (mem_filter.mpr ⟨ha,by omega⟩)
    intro i hi
    obtain ⟨iy,ix⟩ := mem_sdiff.mp hi
    obtain ⟨iw,hi'⟩ := mem_filter.mp iy
    have il : i ∈ W \ H := mem_sdiff.mpr ⟨iw,fun ih => free h hh i ih hi'⟩
    have pos : 0 < (H.filter (G.Adj i)).card := card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,hi'.symm⟩⟩
    have ne : (H.filter (G.Adj i)).card ≠ 1 := fun e =>
      ix (mem_filter.mpr ⟨mem_filter.mpr ⟨il,e⟩,hi'⟩)
    exact mem_filter.mpr ⟨il,by omega⟩
  have out : a ∉ Y \ X := fun p => miss (mem_filter.mp (mem_sdiff.mp p).1).2.symm
  have xs : X ⊆ Y := fun i hi =>
    mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp hi).1).1).1,(mem_filter.mp hi).2⟩
  have bound := card_le_card le
  rw [card_insert_of_notMem out,card_sdiff_of_subset xs] at bound
  omega

/- Count incidences between high vertices and low vertices with exactly
one high neighbor. The degree deficit limits how many witnesses can miss
the same high vertex. -/
set_option maxHeartbeats 12000000 in
lemma exclusiveCount (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (sub : H ⊆ W) (four : H.card = 4)
    (full : ∀ h ∈ H, (W.filter (G.Adj h)).card = 7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let X := L.filter fun i => k i = 1
    let A := L.filter fun i => q i = 4 ∧ k i = 3
    L.card = 18 → (∀ i ∈ L, q i ≤ 6) → (∑ i ∈ L, (7-q i)) = 26 →
    (∀ h ∈ H, 26 ≤ 2 * ∑ j ∈ W.filter (G.Adj h), (7-q j)) →
    3 ≤ A.card → X.card + 3*A.card ≤ 16 := by
  intro L q k X A sz low deficit charge many
  have column (h : (Fin 25)) (hh : h ∈ H) :
      (X.filter (G.Adj h)).card + 3*A.card ≤ 4 + 3*(A.filter (G.Adj h)).card := by
    let Y := W.filter (G.Adj h)
    let T := A.filter (G.Adj h)
    let U := X.filter (G.Adj h)
    have ys : Y ⊆ L := fun i hi =>
      mem_sdiff.mpr ⟨(mem_filter.mp hi).1,fun ih => free h hh i ih (mem_filter.mp hi).2⟩
    have yn : Y.card = 7 := full h hh
    have ts : T ⊆ A := filter_subset _ _
    change U.card + 3*A.card ≤ 4 + 3*T.card
    by_cases miss : ∃ a ∈ A, ¬ G.Adj h a
    · obtain ⟨a,ha,na⟩ := miss
      obtain ⟨al,qa,ka⟩ := mem_filter.mp ha
      have one : (L.filter (G.Adj a)).card = 1 := by
        have eq : (L.filter (G.Adj a)).card + k a = q a := by
          simp only [L,k,q,card_filter]
          exact sum_sdiff sub
        omega
      have uc : U.card ≤ 1 := thinStar G W H sub free tri common a al one h hh (fun e => na e.symm)
      have ms : A \ T ⊆ L \ Y := by
        intro i hi
        obtain ⟨ia,it⟩ := mem_sdiff.mp hi
        exact mem_sdiff.mpr ⟨(mem_filter.mp ia).1,fun iy => it (mem_filter.mpr ⟨ia,(mem_filter.mp iy).2⟩)⟩
      have eq : ((L \ Y).filter (fun i => i ∈ A \ T)) = A \ T := by
        ext i
        exact ⟨fun hi => (mem_filter.mp hi).2, fun hi => mem_filter.mpr ⟨ms hi,hi⟩⟩
      have cnt := sum_le_sum (s := L \ Y) fun i hi =>
        show 1 + 2*(if i ∈ A \ T then 1 else 0) ≤ 7-q i by
          have := low i (mem_sdiff.mp hi).1
          split
          next ha' =>
            have qi : q i = 4 := (mem_filter.mp (mem_sdiff.mp ha').1).2.1
            omega
          next => omega
      rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,← card_filter,eq,
        card_sdiff_of_subset ys,card_sdiff_of_subset ts,sz,yn] at cnt
      have s := sum_sdiff ys (f := fun j => 7-q j)
      rw [deficit] at s
      have pay : 26 ≤ 2 * ∑ j ∈ Y, (7-q j) := charge h hh
      omega
    · have same : T = A := filter_true_of_mem fun i hi => by
        by_contra no
        exact miss ⟨i,hi,no⟩
      have us : U ∪ T ⊆ Y := by
        intro i hi
        rcases mem_union.mp hi with h'|h' <;>
          exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp h').1).1).1,(mem_filter.mp h').2⟩
      have d : Disjoint U T := disjoint_left.mpr fun i iu it => by
        have x : k i = 1 := (mem_filter.mp (mem_filter.mp iu).1).2
        have a : k i = 3 := (mem_filter.mp (mem_filter.mp it).1).2.2
        omega
      have ub := card_le_card us
      rw [card_union_of_disjoint d,same] at ub
      rw [same]
      omega
  have swap (S : Finset (Fin 25)) (c : ℕ) (hc : ∀ i ∈ S, k i = c) :
      (∑ h ∈ H, (S.filter (G.Adj h)).card) = S.card*c := by
    simp only [card_filter]
    rw [sum_comm]
    have eq (i : (Fin 25)) (hi : i ∈ S) : (∑ h ∈ H, if G.Adj h i then 1 else (0:ℕ)) = c := by
      simp_rw [G.adj_comm _ i,← card_filter]
      exact hc i hi
    rw [sum_congr (show S = S from rfl) eq,sum_const,smul_eq_mul]
  have z := sum_le_sum column
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,four,
    ← mul_sum,swap X 1 (fun i hi => (mem_filter.mp hi).2),
    swap A 3 (fun i hi => (mem_filter.mp hi).2.2)] at z
  omega

/- Once every low vertex meets the high set, exactly two meet all
four high vertices and at least twelve have type (6,1). -/
set_option maxHeartbeats 12000000 in
lemma twinsBudget (L : Finset (Fin 25)) (q k r gain : (Fin 25) → ℕ) (D P B : ℕ)
    (size : L.card = 18) (cases : D = 22 ∨ D = 24 ∨ D = 26)
    (price : 2*D ≤ P) (budget : 2*B + D = 62)
    (qlo : ∀ i ∈ L, 4 ≤ q i) (qhi : ∀ i ∈ L, q i ≤ 6)
    (split : ∀ i, r i + k i = q i) (kh : ∀ i ∈ L, k i ≤ 4)
    (total : (∑ i ∈ L, k i) = 28)
    (deficit : (∑ i ∈ L, (6-q i)) = D-18)
    (product : (∑ i ∈ L, k i * (7-q i)) = P)
    (balance : (∑ i ∈ L, r i * (q i-2*k i)) = ∑ i ∈ L, gain i)
    (lim : ∀ i ∈ L, gain i ≤ B)
    (plain : ∀ i ∈ L, gain i ≤ 4*r i)
    (pos : ∀ i ∈ L, 1 ≤ k i)
    (allFour : ∀ i ∈ L, k i = 4 → q i = 4)
    (noThree : ∀ i ∈ L, q i = 4 → k i ≠ 3) :
    (L.filter (fun i => k i = 4)).card = 2 ∧
      12 ≤ (L.filter (fun i => q i = 6 ∧ k i = 1)).card := by
  let F := (L.filter (fun i => k i = 4)).card
  let T := (L.filter (fun i => q i = 6 ∧ k i = 1)).card
  have use (t a e b c m w v : ℕ) (ht : t ≤ B)
      (ok : ∀ i j : Fin 7, let x := i.val; let y := j.val
        4 ≤ x → 1 ≤ y → y ≤ 4 → (y = 4 → x = 4) → (x = 4 → y ≠ 3) →
        c + e*(y*(7-x)) + m*(if y = 4 then 1 else 0) ≤
          (x-y)*(x-2*y) + (t - 4*(x-y)) + (a+e)*y + b*(6-x) +
          w*(if y = 4 then 1 else 0) + v*(if x = 6 ∧ y = 1 then 1 else 0)) :
      18*c + e*P + m*F ≤ 18*B + (a+e)*28 + b*(D-18) + w*F + v*T := by
    have one (i : (Fin 25)) (hi : i ∈ L) :
        c + e*(k i*(7-q i)) + m*(if k i = 4 then 1 else 0) ≤
        r i*(q i-2*k i) + (t-4*r i) + (a+e)*k i + b*(6-q i) +
          w*(if k i = 4 then 1 else 0) + v*(if q i = 6 ∧ k i = 1 then 1 else 0) := by
      have d := qhi i hi
      have s := split i
      have p := kh i hi
      have z := ok ⟨q i,by omega⟩ ⟨k i,by omega⟩ (qlo i hi) (pos i hi) p (allFour i hi) (noThree i hi)
      simp only at z
      rw [show q i - k i = r i by omega] at z
      exact z
    have top := sum_le_sum (s := L) fun i hi =>
      show gain i + (t-4*r i) ≤ B by have := lim i hi; have := plain i hi; omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,size] at top
    have z := sum_le_sum one
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,product,total,balance,deficit,size] at z
    unfold F T
    simp only [card_filter]
    omega
  have cheap (a e b c m w v : ℕ)
      (ok : ∀ i j : Fin 7, let x := i.val; let y := j.val
        4 ≤ x → 1 ≤ y → y ≤ 4 → (y = 4 → x = 4) → (x = 4 → y ≠ 3) →
        c + e*(y*(7-x)) + m*(if y = 4 then 1 else 0) ≤
          (a+e)*y + b*(6-x) + w*(if y = 4 then 1 else 0) +
            v*(if x = 6 ∧ y = 1 then 1 else 0)) :
      18*c + e*P + m*F ≤ (a+e)*28 + b*(D-18) + w*F + v*T := by
    have one (i : (Fin 25)) (hi : i ∈ L) :
        c + e*(k i*(7-q i)) + m*(if k i = 4 then 1 else 0) ≤
          (a+e)*k i + b*(6-q i) + w*(if k i = 4 then 1 else 0) +
            v*(if q i = 6 ∧ k i = 1 then 1 else 0) := by
      have d := qhi i hi
      have p := kh i hi
      exact ok ⟨q i,by omega⟩ ⟨k i,by omega⟩ (qlo i hi) (pos i hi) p (allFour i hi) (noThree i hi)
    have z := sum_le_sum one
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,product,total,deficit,size] at z
    unfold F T
    simp only [card_filter]
    exact z
  change F = 2 ∧ 12 ≤ T
  have t := cheap 1 1 2 2 0 2 1 (by decide +kernel)
  have lo := cheap 2 3 5 2 0 8 0 (by decide +kernel)
  rcases cases with h|h|h
  · have := cheap 0 1 3 0 0 2 0 (by decide +kernel)
    have := cheap 0 0 1 0 2 0 0 (by decide +kernel)
    omega
  · have := use 19 9 1 6 29 30 0 0 (by omega) (by decide +kernel)
    omega
  · have := use 18 10 3 9 30 22 0 0 (by omega) (by decide +kernel)
    omega

/- Combine the scalar bounds with the graph incidence counts. -/
set_option maxHeartbeats 12000000 in
lemma sixOneCount (G : SimpleGraph (Fin 25)) (L : Finset (Fin 25)) (q k : (Fin 25) → ℕ)
    (degree : ∀ i, (L.filter (G.Adj i)).card + k i = q i)
    (bound : ∀ i ∈ L, (∑ j ∈ L.filter (G.Adj i), (q j-2*k j)) ≤ 19) :
    let T := L.filter (fun i => q i = 6 ∧ k i = 1)
    let R := ∑ i ∈ L, (L.filter (G.Adj i)).card
    T.card * 6 ≤ R ∧ (T.card * 6 = R → ∀ i ∈ L,
      (T.filter (G.Adj i)).card + (if q i = 6 ∧ k i = 1 then 1 else 0) =
        (L.filter (G.Adj i)).card) := by
  intro T R
  have ts : T ⊆ L := filter_subset _ _
  have point (i : (Fin 25)) (hi : i ∈ L) :
      (T.filter (G.Adj i)).card + (if q i = 6 ∧ k i = 1 then 1 else 0) ≤
        (L.filter (G.Adj i)).card := by
    have sub : T.filter (G.Adj i) ⊆ L.filter (G.Adj i) := filter_subset_filter _ ts
    split
    next h =>
      have a : (∑ _j ∈ T.filter (G.Adj i), (4:ℕ)) =
          ∑ j ∈ T.filter (G.Adj i), (q j-2*k j) := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨_,u,v⟩ := mem_filter.mp (mem_filter.mp hj).1
        omega
      have b := sum_le_sum_of_subset (f := fun j => q j-2*k j) sub
      rw [← a,sum_const,smul_eq_mul] at b
      have := bound i hi
      have := degree i
      omega
    next => exact (Nat.add_zero _).le.trans (card_le_card sub)
  have swap : (∑ i ∈ L, (T.filter (G.Adj i)).card) = T.card * 5 := by
    simp only [card_filter]
    rw [sum_comm]
    have eq (j : (Fin 25)) (hj : j ∈ T) : (∑ i ∈ L, if G.Adj i j then 1 else (0:ℕ)) = 5 := by
      simp_rw [G.adj_comm _ j,← card_filter]
      obtain ⟨_,u,v⟩ := mem_filter.mp hj
      have := degree j
      change (L.filter (G.Adj j)).card = 5
      omega
    rw [sum_congr (show T = T from rfl) eq,sum_const,smul_eq_mul]
  have eq : (∑ i ∈ L, ((T.filter (G.Adj i)).card +
      (if q i = 6 ∧ k i = 1 then 1 else 0))) = T.card * 6 := by
    rw [sum_add_distrib,swap,← card_filter]
    change T.card * 5 + T.card = T.card * 6
    omega
  exact ⟨eq.ge.trans (sum_le_sum point), fun h => (sum_eq_sum_iff_of_le point).mp (eq.trans h)⟩

set_option maxHeartbeats 12000000 in
lemma twinStructure (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (sub : H ⊆ W) (four : H.card = 4)
    (full : ∀ h ∈ H, (W.filter (G.Adj h)).card = 7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (D P B : ℕ) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let r := fun i => (L.filter (G.Adj i)).card
    let gain := fun i => ∑ j ∈ L.filter (G.Adj i), (q j-2*k j)
    L.card = 18 → (D = 22 ∨ D = 24 ∨ D = 26) →
    2*D ≤ P → 2*B + D = 62 →
    (∀ i ∈ L, 4 ≤ q i) → (∀ i ∈ L, q i ≤ 6) →
    (∀ i, r i + k i = q i) → (∀ i ∈ L, k i ≤ 4) →
    (∑ i ∈ L, k i) = 28 → (∑ i ∈ L, (7-q i)) = D →
    (∑ i ∈ L, k i * (7-q i)) = P →
    (∑ i ∈ L, r i * (q i-2*k i)) = (∑ i ∈ L, gain i) →
    (∀ i ∈ L, gain i ≤ B) →
    (∀ i ∈ L, gain i + 2 * min 2 (4-k i) ≤ 6*r i) →
    ((∀ i ∈ L, 1 ≤ k i) → ∀ i ∈ L, gain i ≤ 4*r i) →
    ((∃ i ∈ L, k i = 0) → ∀ i ∈ L, k i < q i) →
    (∀ h ∈ H, D ≤ 2 * ∑ j ∈ W.filter (G.Adj h), (7-q j)) →
    (∃ i ∈ L, q i = 4 ∧ 3 ≤ k i) →
    (∀ i ∈ L, 1 ≤ k i ∧ (k i = 4 → q i = 4) ∧ (q i = 4 → k i ≠ 3)) ∧
    (L.filter (fun i => k i = 4)).card = 2 ∧
    12 ≤ (L.filter (fun i => q i = 6 ∧ k i = 1)).card ∧
    (24 ≤ D → (L.filter (fun i => q i = 6 ∧ k i = 1)).card = 12) := by
  intro L q k r gain size cases price budget qlo qhi split kh total deficit product balance
    lim reach plain isolated charge witness
  have rest : (∑ i ∈ L, (6-q i)) = D-18 := by
    have z : (∑ i ∈ L, ((6-q i)+1)) = D := by
      rw [← deficit]
      exact sum_congr rfl fun i hi => by have := qhi i hi; omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,size] at z
    omega
  have noThree (a : (Fin 25)) (ha : a ∈ L) (qa : q a = 4) (ka : k a = 3) : False := by
    let Z := L.filter (fun i => k i = 0)
    let X := L.filter (fun i => k i = 1)
    let M := L.filter (fun i => 2 ≤ k i)
    let A := L.filter (fun i => q i = 4 ∧ k i = 3)
    have mb : M.card ≤ 6 + Z.card := multiBound L q k D P size price qlo qhi kh total rest (by omega) product
    have many : 7 ≤ M.card := manyMulti G W H sub four full free tri common a ha
      (show r a = 1 by have := split a; omega) ka
    have zero : ∃ i ∈ L, k i = 0 := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < Z.card by omega)
      exact ⟨i,mem_filter.mp hi⟩
    have cert : D = 26 ∧ 3 ≤ A.card ∧ Z.card < A.card :=
      zeroBudget L q k r gain D P B size cases price budget qlo qhi split kh total rest product
        balance lim reach (isolated zero) many
    have upper : X.card + 3*A.card ≤ 16 := exclusiveCount G W H sub four full free tri common
      size qhi (deficit.trans cert.1) (fun h hh => cert.1 ▸ charge h hh) cert.2.1
    have cover : Z.card + X.card + M.card = 18 := by
      unfold Z X M
      simp only [card_filter,← sum_add_distrib]
      have one (i : (Fin 25)) (_ : i ∈ L) :
          (if k i = 0 then 1 else 0) + (if k i = 1 then 1 else 0) +
            (if 2 ≤ k i then 1 else 0) = 1 := by split_ifs <;> omega
      rw [sum_congr (show L = L from rfl) one,sum_const,smul_eq_mul,mul_one,size]
    omega
  have pos (i : (Fin 25)) (hi : i ∈ L) : 1 ≤ k i := by
    obtain ⟨a,ha,qa,ka⟩ := witness
    by_contra! bad
    have := isolated ⟨i,hi,by omega⟩ a ha
    exact noThree a ha qa (by omega)
  have allFour (i : (Fin 25)) (hi : i ∈ L) (ki : k i = 4) : q i = 4 := by
    have eq : H.filter (G.Adj i) = H :=
      eq_of_subset_of_card_le (filter_subset _ _) (four.trans ki.symm).le
    have zero : r i = 0 := by
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro j hj ij
      obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (H.filter (G.Adj j)).card from pos j hj)
      have ih : G.Adj i h := (mem_filter.mp (show h ∈ H.filter (G.Adj i) by
        rw [eq]; exact (mem_filter.mp hh).1)).2
      exact tri _ (is3Clique_triple_iff.mpr ⟨ij,ih,(mem_filter.mp hh).2⟩)
    have := split i
    omega
  obtain ⟨twins,t⟩ := twinsBudget L q k r gain D P B size cases price budget qlo qhi split kh
      total rest product balance lim (plain pos) pos allFour noThree
  refine ⟨fun i hi => ⟨pos i hi,allFour i hi,noThree i hi⟩,twins,t,?_⟩
  intro big
  have sumr : (∑ i ∈ L, r i) + 28 + D = 126 := by
    have e := sum_congr (show L = L from rfl) fun i hi =>
      show r i + k i + (7-q i) = 7 by have := split i; have := qhi i hi; omega
    rw [sum_add_distrib,sum_add_distrib,total,deficit,sum_const,smul_eq_mul,size] at e
    exact e
  have u : (L.filter (fun i => q i = 6 ∧ k i = 1)).card * 6 ≤ ∑ i ∈ L, r i :=
    (sixOneCount G L q k split (fun i hi => (lim i hi).trans (by omega))).1
  omega

/- Remove the contribution of the two twins. The remaining degree
deficit is split exactly in half by each high neighborhood. -/
set_option maxHeartbeats 12000000 in
lemma halfColumns (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (four : H.card = 4)
    (full : ∀ h ∈ H, (W.filter (G.Adj h)).card = 7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) (D : ℕ) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let w := fun i => if k i = 4 then 0 else 6-q i
    L.card = 18 → (∀ i ∈ L, 4 ≤ q i) → (∀ i ∈ L, q i ≤ 6) →
    (∑ i ∈ L, k i) = 28 → (∑ i ∈ L, (7-q i)) = D →
    (∀ h ∈ H, D ≤ 2 * ∑ j ∈ W.filter (G.Adj h), (7-q j)) →
    (∀ i ∈ L, 1 ≤ k i ∧ (k i = 4 → q i = 4) ∧ (q i = 4 → k i ≠ 3)) →
    (L.filter (fun i => k i = 4)).card = 2 →
    (L.filter (fun i => q i = 6 ∧ k i = 1)).card = 12 →
    (∑ i ∈ L, w i) + 22 = D ∧
    (∑ i ∈ L, k i * w i) = 2*(D-22) ∧
    (∀ h ∈ H, 2*(∑ i ∈ L.filter (G.Adj h), w i) = D-22) := by
  intro L q k w size qlo qhi total deficit charge facts twins count
  have rewriteSum (A : Finset (Fin 25)) (sub : A ⊆ L) :
      (∑ i ∈ A, (7-q i)) = (∑ i ∈ A, w i) + A.card + 2*(A.filter (fun i => k i = 4)).card := by
    have eq := sum_congr (show A = A from rfl) fun i hi =>
      show 7-q i = w i + 1 + 2*(if k i = 4 then 1 else 0) by
        have := qhi i (sub hi)
        have := (facts i (sub hi)).2.1
        unfold w
        split <;> omega
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,← card_filter] at eq
    exact eq
  have all := rewriteSum L Subset.rfl
  rw [size,twins,deficit] at all
  have floor (h : (Fin 25)) (hh : h ∈ H) : D-22 ≤ 2 * ∑ i ∈ L.filter (G.Adj h), w i := by
    have eq : W.filter (G.Adj h) = L.filter (G.Adj h) := by
      exact Subset.antisymm (fun i hi =>
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hi).1,
          fun ih => free h hh i ih (mem_filter.mp hi).2⟩,(mem_filter.mp hi).2⟩)
        (filter_subset_filter _ sdiff_subset)
    have both : (L.filter (G.Adj h)).filter (fun i => k i = 4) = L.filter (fun i => k i = 4) := by
      rw [filter_comm]
      apply filter_true_of_mem
      intro i hi
      have ki : k i = 4 := (mem_filter.mp hi).2
      have e : H.filter (G.Adj i) = H :=
        eq_of_subset_of_card_le (filter_subset _ _) (four.trans ki.symm).le
      exact (mem_filter.mp (show h ∈ H.filter (G.Adj i) by rw [e]; exact hh)).2.symm
    have sz : (L.filter (G.Adj h)).card = 7 := eq ▸ full h hh
    have b := charge h hh
    rw [eq,rewriteSum _ (filter_subset _ _),both,twins,sz] at b
    omega
  have upper : (∑ i ∈ L, k i * w i) ≤ 2*(D-22) := by
    have point : ∀ x y : Fin 7, let d := x.val; let a := y.val
      let t := if a = 4 then 0 else 6-d
      4 ≤ d → 1 ≤ a → a ≤ 4 → (a = 4 → d = 4) → (d = 4 → a ≠ 3) →
      2 + a*t + 2*(if a = 4 then 1 else 0) ≤
        2*t + a + (if d = 6 ∧ a = 1 then 1 else 0) := by decide +kernel
    have one (i : (Fin 25)) (hi : i ∈ L) :
        2 + k i*w i + 2*(if k i = 4 then 1 else 0) ≤
        2*w i + k i + (if q i = 6 ∧ k i = 1 then 1 else 0) := by
      have d := qhi i hi
      have a : k i ≤ 4 := (card_filter_le _ _).trans four.le
      exact point ⟨q i,by omega⟩ ⟨k i,by omega⟩ (qlo i hi) (facts i hi).1 a
        (facts i hi).2.1 (facts i hi).2.2
    have z := sum_le_sum one
    simp only [sum_add_distrib,sum_const,smul_eq_mul,size,← mul_sum,total] at z
    rw [← card_filter,← card_filter,twins,count] at z
    omega
  have swap : (∑ h ∈ H, ∑ i ∈ L.filter (G.Adj h), w i) = ∑ i ∈ L, k i*w i := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [G.adj_comm _ i,← sum_filter,sum_const,smul_eq_mul]
    rfl
  have lower := sum_le_sum floor
  rw [sum_const,smul_eq_mul,four,← mul_sum,swap] at lower
  refine ⟨by omega,by omega,?_⟩
  have same := (sum_eq_sum_iff_of_le floor).mp (by
    rw [sum_const,smul_eq_mul,four,← mul_sum,swap]
    omega)
  exact fun h hh => (same h hh).symm

/- At 64 edges the low incidence inequality is tight. Any two low
vertices of degree below six must share a high neighbor. This contradicts
the equal division of their remaining deficit. -/
set_option maxHeartbeats 12000000 in
lemma splitWeight (G : SimpleGraph (Fin 25)) (L H : Finset (Fin 25)) (w : (Fin 25) → ℕ)
    (total : (∑ i ∈ L, w i) = 4)
    (weighted : (∑ i ∈ L, (H.filter (G.Adj i)).card * w i) = 8)
    (cols : ∀ h ∈ H, (∑ i ∈ L.filter (G.Adj h), w i) = 2)
    (meet : ∀ i ∈ L, 0 < w i → ∀ j ∈ L, 0 < w j → ∃ h ∈ H, G.Adj i h ∧ G.Adj j h) :
    False := by
  obtain ⟨x,hx,wx,small⟩ : ∃ x ∈ L, 0 < w x ∧ (H.filter (G.Adj x)).card ≤ 2 := by
    by_contra! bad
    have z := sum_le_sum (s := L) fun i hi =>
      show 3*w i ≤ (H.filter (G.Adj i)).card * w i by
        by_cases h : 0 < w i
        · exact Nat.mul_le_mul_right _ (bad i hi h)
        · rw [show w i = 0 by omega,mul_zero,mul_zero]
    rw [← mul_sum,total,weighted] at z
    omega
  let U := H.filter (G.Adj x)
  have us : U ⊆ H := filter_subset _ _
  have swap : (∑ i ∈ L, (U.filter (G.Adj i)).card * w i) = U.card*2 := by
    have eq := sum_congr (show U = U from rfl) fun h hh => cols h (us hh)
    rw [sum_const,smul_eq_mul] at eq
    rw [← eq]
    simp_rw [sum_filter]
    rw [sum_comm (s := U)]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [G.adj_comm _ i,← sum_filter,sum_const,smul_eq_mul]
  have le (i : (Fin 25)) (hi : i ∈ L) : w i ≤ (U.filter (G.Adj i)).card * w i := by
    by_cases pos : 0 < w i
    · obtain ⟨h,hh,xh,ih⟩ := meet x hx wx i hi pos
      have non : 1 ≤ (U.filter (G.Adj i)).card :=
        card_pos.mpr ⟨h,mem_filter.mpr ⟨mem_filter.mpr ⟨hh,xh⟩,ih⟩⟩
      exact (one_mul (w i)).ge.trans (Nat.mul_le_mul_right _ non)
    · omega
  have z := sum_le_sum le
  rw [total,swap] at z
  change U.card ≤ 2 at small
  have eq := (sum_eq_sum_iff_of_le le).mp (by rw [total,swap]; omega) x hx
  have same : U.filter (G.Adj x) = U := filter_true_of_mem fun i hi => (mem_filter.mp hi).2
  rw [same,show U.card = 2 by omega] at eq
  omega

set_option maxHeartbeats 12000000 in
lemma exclude64 (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25))
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let r := fun i => (L.filter (G.Adj i)).card
    let w := fun i => if k i = 4 then 0 else 6-q i
    L.card = 18 → (∀ i ∈ L, q i ≤ 6) → (∀ i ∈ L, 1 ≤ k i) →
    (∀ i, r i + k i = q i) → (∑ i ∈ L, k i) = 28 → (∑ i ∈ L, (7-q i)) = 26 →
    (∀ i ∈ L, (∑ j ∈ L.filter (G.Adj i), (q j-2*k j)) ≤ 19) →
    (L.filter (fun i => q i = 6 ∧ k i = 1)).card = 12 →
    (∑ i ∈ L, w i) + 22 = 26 →
    (∑ i ∈ L, k i * w i) = 2*(26-22) →
    (∀ h ∈ H, 2*(∑ i ∈ L.filter (G.Adj h), w i) = 26-22) → False := by
  intro L q k r w size qhi pos degree total deficit bound count sumW weight cols
  let T := L.filter (fun i => q i = 6 ∧ k i = 1)
  have sat : T.card * 6 = ∑ i ∈ L, r i := by
    have eq := sum_congr (show L = L from rfl) fun i hi =>
      show r i + k i + (7-q i) = 7 by have := degree i; have := qhi i hi; omega
    rw [sum_add_distrib,sum_add_distrib,total,deficit,sum_const,smul_eq_mul,size] at eq
    change T.card = 12 at count
    omega
  have ok := (sixOneCount G L q k degree bound).2 sat
  let off := fun z => L.filter (G.Adj z) \ T.filter (G.Adj z)
  have card (z : (Fin 25)) (hz : z ∈ L) : (off z).card = if q z = 6 ∧ k z = 1 then 1 else 0 := by
    have eq : (T.filter (G.Adj z)).card + (if q z = 6 ∧ k z = 1 then 1 else 0) =
        (L.filter (G.Adj z)).card := ok z hz
    unfold off
    rw [card_sdiff_of_subset (filter_subset_filter _ (show T ⊆ L from filter_subset _ _)),← eq]
    omega
  have outside (i : (Fin 25)) (wi : 0 < w i) : q i ≠ 6 := by unfold w at wi; split at wi <;> omega
  have mem (i : (Fin 25)) (hi : i ∈ L) (wi : 0 < w i) (z : (Fin 25)) (zi : G.Adj z i) : i ∈ off z :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi,zi⟩,fun it =>
      outside i wi (mem_filter.mp (mem_filter.mp it).1).2.1⟩
  apply splitWeight G L H w (by omega) weight (fun h hh => by have := cols h hh; omega)
  intro i hi wi j hj wj
  by_cases e : i = j
  · obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (H.filter (G.Adj i)).card from pos i hi)
    exact ⟨h,(mem_filter.mp hh).1,(mem_filter.mp hh).2,e ▸ (mem_filter.mp hh).2⟩
  have na : ¬ G.Adj i j := by
    intro a
    have z := card i hi
    rw [if_neg (fun h => outside i wi h.1)] at z
    have : 0 < (off i).card := card_pos.mpr ⟨j,mem j hj wj i a⟩
    omega
  obtain ⟨z,hz,iz,jz⟩ := common i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1 e na
  by_cases zh : z ∈ H
  · exact ⟨z,zh,iz,jz⟩
  have u := card z (mem_sdiff.mpr ⟨hz,zh⟩)
  have le : (off z).card ≤ 1 := by rw [u]; split <;> decide
  exact (e (card_le_one.mp le i (mem i hi wi z iz.symm) j (mem j hj wj z jz.symm))).elim

/- A low vertex adjacent to three high vertices forces at least
thirteen single incidences, and has enough low neighbors only at degree six. -/
set_option maxHeartbeats 12000000 in
lemma tripleCount (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (four : H.card = 4)
    (full : ∀ h ∈ H, (W.filter (G.Adj h)).card = 7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let X := L.filter (fun i => k i = 1)
    let Y := L.filter (fun i => k i = 3)
    L.card = 18 → (∀ i ∈ L, q i ≤ 6) → (∀ i ∈ L, 1 ≤ k i) →
    (∀ i, (L.filter (G.Adj i)).card + k i = q i) → (∑ i ∈ L, k i) = 28 →
    (L.filter (fun i => k i = 4)).card = 2 →
    X.card = 12 + Y.card ∧ X.card ≤ 13 ∧ (∀ i ∈ L, k i = 3 → q i = 6) := by
  intro L q k X Y size qhi pos deg total twins
  have count : X.card = 12 + Y.card := by
    have z := sum_congr (show L = L from rfl) fun i hi =>
      show k i + (if k i = 1 then 1 else 0) =
          2 + (if k i = 3 then 1 else 0) + 2*(if k i = 4 then 1 else 0) by
        have := pos i hi
        have kh : k i ≤ 4 := (card_filter_le _ _).trans four.le
        split_ifs <;> omega
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,total,← mul_sum,← card_filter,
      ← card_filter,← card_filter,twins,sum_const,smul_eq_mul,size] at z
    unfold X Y
    omega
  have bound (a : (Fin 25)) (ha : a ∈ Y) : X.card ≤ 7 + q a := by
    obtain ⟨al,ka⟩ := mem_filter.mp ha
    have through : (H \ H.filter (G.Adj a)).card = 1 := by
      rw [card_sdiff_of_subset (filter_subset _ _),four,show (H.filter (G.Adj a)).card = 3 from ka]
    obtain ⟨h,h0⟩ := card_pos.mp (show 0 < (H \ H.filter (G.Adj a)).card by omega)
    obtain ⟨hh,na⟩ := mem_sdiff.mp h0
    have miss : ¬ G.Adj a h := fun e => na (mem_filter.mpr ⟨hh,e⟩)
    let N := W.filter (G.Adj h)
    have ns : N ⊆ L := fun i hi => mem_sdiff.mpr ⟨(mem_filter.mp hi).1,
      fun ih => free h hh i ih (mem_filter.mp hi).2⟩
    have small : N ∩ X ⊆ L.filter (G.Adj a) := by
      intro i hi
      obtain ⟨ni,xi⟩ := mem_inter.mp hi
      obtain ⟨il,ki⟩ := mem_filter.mp xi
      have ih : G.Adj i h := (mem_filter.mp ni).2.symm
      refine mem_filter.mpr ⟨il,?_⟩
      by_contra ai
      obtain ⟨z,hz,az,iz⟩ := common a (mem_sdiff.mp al).1 i (mem_sdiff.mp il).1
        (fun e => miss (e ▸ ih)) ai
      by_cases zh : z ∈ H
      · have eq := card_le_one.mp ki.le z (mem_filter.mpr ⟨zh,iz⟩) h (mem_filter.mpr ⟨hh,ih⟩)
        exact miss (eq ▸ az)
      obtain ⟨y,hy⟩ := card_pos.mp
        (show 0 < (H.filter (G.Adj z)).card from pos z (mem_sdiff.mpr ⟨hz,zh⟩))
      obtain ⟨yh,zy⟩ := mem_filter.mp hy
      have ya : y ∈ H \ H.filter (G.Adj a) := mem_sdiff.mpr ⟨yh,fun e =>
        tri _ (is3Clique_triple_iff.mpr ⟨az,(mem_filter.mp e).2,zy⟩)⟩
      have eq := card_le_one.mp through.le y ya h h0
      exact tri _ (is3Clique_triple_iff.mpr ⟨iz,ih,show G.Adj z h from eq ▸ zy⟩)
    have out : a ∉ X := fun p => by have ki : k a = 1 := (mem_filter.mp p).2; omega
    have add : insert a (N \ X) ⊆ L \ X :=
      insert_subset (mem_sdiff.mpr ⟨al,out⟩)
        (fun i hi => mem_sdiff.mpr ⟨ns (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)
    have an : a ∉ N \ X := fun e => miss (mem_filter.mp (mem_sdiff.mp e).1).2.symm
    have le := card_le_card add
    rw [card_insert_of_notMem an,card_sdiff_of_subset (show X ⊆ L from filter_subset _ _),size] at le
    have card := card_sdiff_add_card_inter N X
    have nx := card_le_card small
    have cn : N.card = 7 := full h hh
    have := deg a
    omega
  have finish (a : (Fin 25)) (ha : a ∈ Y) : X.card = 13 ∧ q a = 6 := by
    have := bound a ha
    have := qhi a (mem_filter.mp ha).1
    have := card_pos.mpr (show Y.Nonempty from ⟨a,ha⟩)
    omega
  refine ⟨count,?_,fun i hi ki => (finish i (mem_filter.mpr ⟨hi,ki⟩)).2⟩
  by_cases e : Y.Nonempty
  · obtain ⟨a,ha⟩ := e
    exact (finish a ha).1.le
  · have := not_nonempty_iff_eq_empty.mp e
    rw [this,card_empty] at count
    omega

/- The remaining types are (4,4), (5,2), (6,1), (6,2), (6,3).
Each high vertex sees exactly one degree-five vertex at 65 edges. -/
set_option maxHeartbeats 12000000 in
lemma twinCases (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (sub : H ⊆ W) (four : H.card = 4)
    (full : ∀ h ∈ H, (W.filter (G.Adj h)).card = 7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (D P B : ℕ) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let r := fun i => (L.filter (G.Adj i)).card
    let gain := fun i => ∑ j ∈ L.filter (G.Adj i), (q j-2*k j)
    L.card = 18 → (D = 22 ∨ D = 24 ∨ D = 26) →
    2*D ≤ P → 2*B + D = 62 →
    (∀ i ∈ L, 4 ≤ q i) → (∀ i ∈ L, q i ≤ 6) →
    (∀ i, r i + k i = q i) → (∀ i ∈ L, k i ≤ 4) →
    (∑ i ∈ L, k i) = 28 → (∑ i ∈ L, (7-q i)) = D →
    (∑ i ∈ L, k i * (7-q i)) = P →
    (∑ i ∈ L, r i * (q i-2*k i)) = (∑ i ∈ L, gain i) →
    (∀ i ∈ L, gain i ≤ B) →
    (∀ i ∈ L, gain i + 2 * min 2 (4-k i) ≤ 6*r i) →
    ((∀ i ∈ L, 1 ≤ k i) → ∀ i ∈ L, gain i ≤ 4*r i) →
    ((∃ i ∈ L, k i = 0) → ∀ i ∈ L, k i < q i) →
    (∀ h ∈ H, D ≤ 2 * ∑ j ∈ W.filter (G.Adj h), (7-q j)) →
    (∃ i ∈ L, q i = 4 ∧ 3 ≤ k i) →
    (D = 22 ∨ D = 24) ∧
    (∀ i ∈ L, (q i = 4 ∧ k i = 4) ∨ (q i = 5 ∧ k i = 2) ∨
      (q i = 6 ∧ 1 ≤ k i ∧ k i ≤ 3)) ∧
    (L.filter (fun i => k i = 4)).card = 2 ∧
    (L.filter (fun i => q i = 5)).card = D-22 ∧
    (∀ h ∈ H, 2*((L.filter (G.Adj h)).filter (fun i => q i = 5)).card = D-22) ∧
    ((L.filter (fun i => k i = 1)).card = 12 ∨
      D = 22 ∧ (L.filter (fun i => k i = 1)).card = 13) := by
  intro L q k r gain size cases price budget qlo qhi split kh total deficit product balance
    lim reach plain isolated charge witness
  obtain ⟨facts,twins,lower,exactT⟩ := twinStructure G W H sub four full free tri common D P B
    size cases price budget qlo qhi split kh total deficit product balance lim reach plain isolated charge witness
  have pos (i : (Fin 25)) (hi : i ∈ L) : 1 ≤ k i := (facts i hi).1
  obtain ⟨nx,xmax,k3⟩ := tripleCount G W H four full free tri common size qhi pos split total twins
  let w := fun i => if k i = 4 then 0 else 6-q i
  have balanceW : (∑ i ∈ L, w i) + 22 = D ∧
      (∑ i ∈ L, k i*w i) = 2*(D-22) ∧
      (∀ h ∈ H, 2*(∑ i ∈ L.filter (G.Adj h), w i) = D-22) := by
    by_cases big : 24 ≤ D
    · exact halfColumns G W H four full free D size qlo qhi total deficit charge facts twins (exactT big)
    have eq := sum_congr (show L = L from rfl) fun i hi =>
      show 7-q i = w i + 1 + 2*(if k i = 4 then 1 else 0) by
        have := qhi i hi
        have hq : k i = 4 → q i = 4 := (facts i hi).2.1
        unfold w
        split <;> omega
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,← card_filter,
      twins,size,deficit] at eq
    have zero (i : (Fin 25)) (hi : i ∈ L) : w i = 0 := by
      have := single_le_sum (f := w) (fun j _ => Nat.zero_le _) hi
      omega
    refine ⟨by omega,?_,?_⟩
    · rw [sum_eq_zero fun i hi => by rw [zero i hi,mul_zero]]
      omega
    · intro h _
      rw [sum_eq_zero fun i hi => zero i (mem_filter.mp hi).1]
      omega
  obtain ⟨sw,kw,col⟩ := balanceW
  have small : D = 22 ∨ D = 24 := by
    by_contra bad
    have d : D = 26 := by omega
    subst d
    exact exclude64 G W H common size qhi pos split total deficit
      (fun i hi => (lim i hi).trans (by omega)) (exactT (by decide)) sw kw col
  have le (i : (Fin 25)) (hi : i ∈ L) : k i*w i ≤ 2*w i := by
    by_cases qi : q i = 6
    · have wz : w i = 0 := by unfold w; split <;> omega
      rw [wz,mul_zero,mul_zero]
    by_cases ki : k i = 4
    · have wz : w i = 0 := by simp [w,ki]
      rw [wz,mul_zero,mul_zero]
    have ne : k i ≠ 3 := fun e => qi (k3 i hi e)
    exact Nat.mul_le_mul_right _ (by have := kh i hi; omega)
  have exactW := (sum_eq_sum_iff_of_le le).mp (by rw [kw,← mul_sum]; omega)
  have types (i : (Fin 25)) (hi : i ∈ L) : (q i = 4 ∧ k i = 4) ∨ (q i = 5 ∧ k i = 2) ∨
      (q i = 6 ∧ 1 ≤ k i ∧ k i ≤ 3) := by
    obtain ⟨p,f,_⟩ := facts i hi
    have ub := kh i hi
    have d := qhi i hi
    by_cases ki : k i = 4
    · exact Or.inl ⟨f ki,ki⟩
    obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (H.filter (G.Adj i)).card from p)
    have limW := single_le_sum (f := w) (fun j _ => Nat.zero_le _)
      (show i ∈ L.filter (G.Adj h) from mem_filter.mpr ⟨hi,(mem_filter.mp hh).2.symm⟩)
    have := col h (mem_filter.mp hh).1
    have wi : w i = 6-q i := if_neg ki
    by_cases qi : q i = 6
    · exact Or.inr (Or.inr ⟨qi,p,by omega⟩)
    have eq := exactW i hi
    rw [show w i = 1 by omega,mul_one,mul_one] at eq
    exact Or.inr (Or.inl ⟨by omega,eq⟩)
  have sum5 (S : Finset (Fin 25)) (ss : S ⊆ L) :
      (S.filter (fun i => q i = 5)).card = ∑ i ∈ S, w i := by
    rw [card_filter]
    refine sum_congr rfl fun i hi => ?_
    have := types i (ss hi)
    unfold w
    split_ifs <;> omega
  refine ⟨small,types,twins,by rw [sum5 L Subset.rfl]; omega,?_,?_⟩
  · intro h hh
    rw [sum5 _ (filter_subset _ _)]
    exact col h hh
  · have same : L.filter (fun i => k i = 1) = L.filter (fun i => q i = 6 ∧ k i = 1) := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1,by have := types i h.1; omega,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [same] at xmax ⊢
    by_cases big : 24 ≤ D
    · exact Or.inl (exactT big)
    · change 12 ≤ (L.filter (fun i => q i = 6 ∧ k i = 1)).card at lower
      omega

set_option maxHeartbeats 8500000 in
lemma reduceHigh (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (minimum : ∀ i ∈ W, 4 ≤ (W.filter (G.Adj i)).card)
    (cap : ∀ i ∈ W, (W.filter (G.Adj i)).card ≤ 7)
    (score : ∀ i ∈ W, (W.filter (G.Adj i)).card = 7 →
      56 + 2 * (∑ j ∈ W.filter (G.Adj i), (W.filter (G.Adj j)).card) ≤
      ∑ j ∈ W, (W.filter (G.Adj j)).card)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    H.card ≤ 7 → (∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) →
    H.card ≤ 3 ∨ H.card = 4 ∧
    let total := ∑ j ∈ W, (W.filter (G.Adj j)).card
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    (total = 132 ∨ total = 130) ∧
    (∀ i ∈ L, (q i = 4 ∧ k i = 4) ∨ (q i = 5 ∧ k i = 2) ∨
      (q i = 6 ∧ 1 ≤ k i ∧ k i ≤ 3)) ∧
    (L.filter (fun i => k i = 4)).card = 2 ∧
    (L.filter (fun i => q i = 5)).card = 132-total ∧
    (∀ h ∈ H, 2*((L.filter (G.Adj h)).filter (fun i => q i = 5)).card = 132-total) ∧
    ((L.filter (fun i => k i = 1)).card = 12 ∨
      total = 132 ∧ (L.filter (fun i => k i = 1)).card = 13) := by
  intro H small free
  let q (i : (Fin 25)) := (W.filter (G.Adj i)).card
  let L := W \ H
  let f (i : (Fin 25)) := 7-q i
  let k (i : (Fin 25)) := (H.filter (G.Adj i)).card
  let r (i : (Fin 25)) := (L.filter (G.Adj i)).card
  let D := ∑ i ∈ L, f i
  let P := ∑ i ∈ L, k i * f i
  have sub : H ⊆ W := filter_subset _ _
  have sizes : L.card + H.card = 22 := (card_sdiff_add_card_eq_card sub).trans size
  have full (i : (Fin 25)) (hi : i ∈ H) : q i = 7 := (mem_filter.mp hi).2
  have low (i : (Fin 25)) (hi : i ∈ L) : q i ≤ 6 := by
    obtain ⟨hw,h⟩ := mem_sdiff.mp hi
    have ne : q i ≠ 7 := fun h' => h (mem_filter.mpr ⟨hw,h'⟩)
    have ub : q i ≤ 7 := cap i hw
    omega
  have deg (i : (Fin 25)) : r i + k i = q i := by
    simp only [r,k,q,L,card_filter]
    exact sum_sdiff sub
  have floor : L.card ≤ D := by
    have t := sum_le_sum (s := L) fun i hi => show 1 ≤ f i by
      have := low i hi
      unfold f
      omega
    simpa only [sum_const,smul_eq_mul,mul_one] using t
  have ids (U : Finset (Fin 25)) (us : U ⊆ W) :
      (∑ i ∈ U, q i) + (∑ i ∈ U, f i) = U.card*7 := by
    rw [← sum_add_distrib]
    have t := sum_congr (show U = U from rfl) fun i hi =>
      show q i + f i = 7 from Nat.add_sub_of_le (cap i (us hi))
    rw [t,sum_const,smul_eq_mul]
  have whole : (∑ i ∈ W, q i) + D = 154 := by
    have a := ids W (Subset.rfl)
    have b : ∑ i ∈ H, f i = 0 := sum_eq_zero fun i hi => by simp [f,full i hi]
    have z : D = ∑ i ∈ W, f i := by
      have t := sum_sdiff sub (f := f)
      rw [b,add_zero] at t
      exact t
    rw [z,a,size]
  have charge (i : (Fin 25)) (hi : i ∈ H) :
      D ≤ 2 * ∑ j ∈ W.filter (G.Adj i), f j := by
    have a := ids (W.filter (G.Adj i)) (filter_subset _ _)
    have b := score i (sub hi) (full i hi)
    change 56 + 2 * (∑ j ∈ W.filter (G.Adj i), q j) ≤ ∑ j ∈ W, q j at b
    rw [show (W.filter (G.Adj i)).card = 7 from full i hi] at a
    omega
  have exchange : (∑ i ∈ H, ∑ j ∈ W.filter (G.Adj i), f j) = P := by
    have z : ∑ j ∈ H, k j * f j = 0 := sum_eq_zero fun j hj => by simp [f,full j hj]
    have eq : P = ∑ j ∈ W, k j * f j := by
      have t := sum_sdiff sub (f := fun j => k j * f j)
      rw [z,add_zero] at t
      exact t
    rw [eq]
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [G.adj_comm _ j, ← sum_filter, sum_const, smul_eq_mul]
    rfl
  have lower := sum_le_sum charge
  rw [sum_const,smul_eq_mul,← mul_sum,exchange] at lower
  have kh (i : (Fin 25)) (_ : i ∈ L) : k i ≤ H.card := card_filter_le _ _
  have remote (i : (Fin 25)) (hi : i ∈ L) (eq : k i = q i) : H.card ≤ q i := by
    have zero : r i = 0 := by have := deg i; omega
    have iw := (mem_sdiff.mp hi).1
    apply card_le_card
    intro j hj
    refine mem_filter.mpr ⟨sub hj,?_⟩
    by_contra ne
    obtain ⟨z,hz,iz,jz⟩ := common i iw j (sub hj) (fun e => (mem_sdiff.mp hi).2 (e ▸ hj)) ne
    have zl : z ∈ L := mem_sdiff.mpr ⟨hz,fun zh => free j hj z zh jz⟩
    have pos : 0 < r i := card_pos.mpr ⟨z,mem_filter.mpr ⟨zl,iz⟩⟩
    omega
  have cross : (∑ i ∈ L, k i) = 7*H.card := by
    have z : (∑ i ∈ H, (H.filter (G.Adj i)).card) = 0 :=
      sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
    have u := countInside G W H sub
    change (∑ i ∈ L, k i) + _ = ∑ i ∈ H, q i at u
    rw [z,add_zero,sum_congr (show H = H from rfl) full,sum_const,smul_eq_mul,mul_comm] at u
    exact u
  let gain := fun i => ∑ j ∈ L.filter (G.Adj i), (q j - 2*k j)
  have balance : (∑ i ∈ L, r i * (q i-2*k i)) = ∑ i ∈ L, gain i := by
    unfold gain
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [G.adj_comm _ j,← sum_filter,sum_const,smul_eq_mul]
    rfl
  have gc (i : (Fin 25)) (_ : i ∈ L) : gain i ≤ 6*r i := by
    have u := sum_le_sum (s := L.filter (G.Adj i)) fun j hj =>
      show q j - 2*k j ≤ 6 from (Nat.sub_le _ _).trans (low j (mem_filter.mp hj).1)
    rw [sum_const,smul_eq_mul,mul_comm] at u
    exact u
  have little (i : (Fin 25)) (hi : i ∈ L) : 14 * H.card + 2*gain i + D ≤ 119 := by
    have u : 14 * H.card + 2*gain i + 34 < ∑ j ∈ W, q j :=
      move G W H (L.filter (G.Adj i)) sub (filter_subset _ _) full free
        (fun x hx y hy e => tri _ (is3Clique_triple_iff.mpr
          ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2,e⟩)) hard
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < L.card by omega)
  have smallGain := little i hi
  let B := (119-14*H.card-D)/2
  have lim (j : (Fin 25)) (hj : j ∈ L) : gain j ≤ B := by
    have := little j hj
    unfold B
    omega
  have hiB : 14*H.card+2*B+D ≤ 119 := by unfold B; omega
  have loB : 118 ≤ 14*H.card+2*B+D := by unfold B; omega
  have pay := aggregate L q k r gain H.card D P B
    (fun j hj => minimum j (mem_sdiff.mp hj).1) low deg kh remote cross rfl rfl balance lim gc
  rcases arithmetic H.card L.card D P B sizes small floor lower hiB loB pay with a|⟨a,b⟩
  · exact Or.inl a
  have four := a
  refine Or.inr ⟨a,?_⟩
  have reach (i : (Fin 25)) (hi : i ∈ L) : gain i + 2*min 2 (4-k i) ≤ 6*r i :=
    relief G W H sub four free common low i hi
  have plain (pos : ∀ j ∈ L, 1 ≤ k j) (i : (Fin 25)) (_ : i ∈ L) : gain i ≤ 4*r i := by
    have u := sum_le_sum (s := L.filter (G.Adj i)) fun j hj =>
      show q j - 2*k j ≤ 4 by
        have := pos j (mem_filter.mp hj).1
        have := low j (mem_filter.mp hj).1
        omega
    rw [sum_const,smul_eq_mul,mul_comm] at u
    exact u
  have isolated (miss : ∃ i ∈ L, k i = 0) (j : (Fin 25)) (hj : j ∈ L) : k j < q j := by
    by_contra! bad
    have zero : r j = 0 := by have := deg j; omega
    have pivot (x : (Fin 25)) (hx : x ∈ W) (e : G.Adj j x) : x ∈ H := by
      by_contra no
      have pos : 0 < r j :=
        card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,no⟩,e⟩⟩
      omega
    obtain ⟨i,hi,no⟩ := miss
    obtain ⟨iw,il⟩ := mem_sdiff.mp hi
    have ne : j ≠ i := by
      have : 4 ≤ q j := minimum j (mem_sdiff.mp hj).1
      intro eq
      rw [← eq] at no
      omega
    obtain ⟨z,hz,jz,iz⟩ := common j (mem_sdiff.mp hj).1 i iw ne (fun e => il (pivot i iw e))
    have pos : 0 < k i := card_pos.mpr ⟨z,mem_filter.mpr ⟨pivot z hz jz,iz⟩⟩
    omega
  obtain ⟨m,hm⟩ := twice G W
  change (∑ i ∈ W, q i) = 2*m at hm
  have even : ∃ t, D = 2*t := ⟨77-m,by omega⟩
  rw [four] at lower cross
  obtain ⟨bot,top,j,hj,dj,kj⟩ := fourBudget L q k r gain D P B (by omega)
    (by omega) (by omega) even (by omega)
    (fun j hj => minimum j (mem_sdiff.mp hj).1) low deg
    (fun j hj => (kh j hj).trans four.le) cross rfl rfl balance lim reach plain isolated
  have result := twinCases G W H sub four full free tri common D P B (show L.card = 18 by omega)
    (by omega) (by omega) (by omega)
    (fun x hx => minimum x (mem_sdiff.mp hx).1) low deg (fun x hx => (kh x hx).trans four.le)
    cross rfl rfl balance lim reach plain isolated charge ⟨j,hj,dj,kj⟩
  have convert : D-22 = 132-(∑ i ∈ W, q i) := by omega
  have eq : D = 22 ↔ (∑ i ∈ W, q i) = 132 := by omega
  have eq' : D = 24 ↔ (∑ i ∈ W, q i) = 130 := by omega
  simp only [eq,eq',convert] at result
  exact result

set_option maxHeartbeats 3500000 in
lemma saturate (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (tri : G.CliqueFree 3)
    (support : ∀ i j, G.Adj i j → i ∈ W ∧ j ∈ W)
    (maximal : ∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 →
      (∀ i j, H.Adj i j → i ∈ W ∧ j ∈ W) → H = G) :
    ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z := by
  intro x hx y hy ne miss
  by_contra none
  let J := G ⊔ SimpleGraph.edge x y
  have classify {a b : Fin 25} (p : J.Adj a b) :
      G.Adj a b ∨ (a=x ∧ b=y) ∨ (a=y ∧ b=x) :=
    (show G.Adj a b ∨ (SimpleGraph.edge x y).Adj a b from p).imp_right
      (fun e => ((SimpleGraph.edge_adj x y a b).mp e).1)
  have exclude (z : Fin 25) (a : J.Adj x z) (b : J.Adj y z) : False := by
    have ox := a.ne
    have oy := b.ne
    have u := (classify a).resolve_right (by grind)
    have v := (classify b).resolve_right (by grind)
    exact none ⟨z,(support x z u).2,u,v⟩
  have keep {i j k : Fin 25} (ij : J.Adj i j) (ik : J.Adj i k) (jk : J.Adj j k) :
      G.Adj i j := by
    rcases classify ij with u|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact u
    · exact (exclude k ik jk).elim
    · exact (exclude k jk ik).elim
  have ok : J.CliqueFree 3 := by
    intro C hc
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp hc
    exact tri _ (is3Clique_triple_iff.mpr
      ⟨keep ab ac bc,keep ac ab bc.symm,keep bc ab.symm ac.symm⟩)
  have supported : ∀ i j, J.Adj i j → i ∈ W ∧ j ∈ W := by
    intro i j p
    rcases classify p with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact support i j e
    · exact ⟨hx,hy⟩
    · exact ⟨hy,hx⟩
  have eq := maximal J le_sup_left ok supported
  have e : J.Adj x y := Or.inr ((SimpleGraph.edge_adj x y x y).mpr ⟨Or.inl ⟨rfl,rfl⟩,ne⟩)
  exact miss (eq ▸ e)

def H1 : Prop :=
  let edges : Finset (Fin 9 × Fin 9) := {(2,1),(3,2),(4,1),(5,3),(5,4),(6,0),(6,2),(6,5),(7,0),(7,1),(7,3),(8,0),(8,2),(8,4)}
  ∀ (W : Finset (Fin 25)), W.card = 22 → ∀ K : SimpleGraph (Fin 25), K.CliqueFree 3 →
    (∀ i j, K.Adj i j → i ∈ W ∧ j ∈ W) →
    (∀ H : SimpleGraph (Fin 25), K ≤ H → H.CliqueFree 3 →
      (∀ i j, H.Adj i j → i ∈ W ∧ j ∈ W) → H = K) →
    (∀ i ∈ W, 4 ≤ (W.filter (K.Adj i)).card) →
    (¬ ∃ f : (Fin 25) → Fin 9, (∀ z,∃ i∈W,f i=z) ∧
      ∀ i∈W,∀ j∈W,K.Adj i j → (f i,f j)∈edges ∨ (f j,f i)∈edges) →
    (∃ v ∈ W, 7 ≤ (W.filter (K.Adj v)).card) →
    (∀ i ∈ W, (W.filter (K.Adj i)).card ≤ 7) →
    180 ≤ (∑ i ∈ W, (let d := (W.filter (K.Adj i)).card; 5 * (d / 2) + d % 2 - 3)) →
    (∀ v ∈ W, let N := W.filter (K.Adj v)
              let R := W \ N
              let T := R.erase v
              let vol := ∑ z ∈ T, (T.filter (K.Adj z)).card
              36 ≤ vol ∧ (8 ≤ N.card → vol < (if N.card = 10 then 54 else if N.card = 9 then 66 else 76)) ∧
              ∀ w ∈ W, let S := R.filter (K.Adj w)
                       34 < (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1:ℕ) else 0) +
                         2 * ∑ i ∈ N, min (R.filter (fun j => K.Adj i j ∧ j ∈ S)).card
                           (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card) →
    (∀ v ∈ W, (W.filter (K.Adj v)).card = 7 →
       56 + 2 * (∑ i ∈ W.filter (K.Adj v), (W.filter (K.Adj i)).card) ≤
         ∑ i ∈ W, (W.filter (K.Adj i)).card) →
    (let H := W.filter fun i => (W.filter (K.Adj i)).card = 7
     H.card ≤ 3 ∧ ∀ x ∈ H, ∀ y ∈ H, ¬ K.Adj x y) →
    ∃ c : (Fin 25) → Bool, (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34

def H2 : Prop :=
  let E : Finset (Fin 9 × Fin 9) := {(2,1),(3,2),(4,1),(5,3),(5,4),(6,0),(6,2),(6,5),(7,0),(7,1),(7,3),(8,0),(8,2),(8,4)}
  ∀ (W : Finset (Fin 25)), W.card = 22 → ∀ K : SimpleGraph (Fin 25), K.CliqueFree 3 →
    let q i := (W.filter (K.Adj i)).card
    (∀ i j, K.Adj i j → i ∈ W ∧ j ∈ W) →
    (∀ H : SimpleGraph (Fin 25), K ≤ H → H.CliqueFree 3 →
      (∀ i j, H.Adj i j → i ∈ W ∧ j ∈ W) → H = K) →
    (∀ i ∈ W, 4 ≤ q i) →
    (¬ ∃ f : Fin 25 → Fin 9, (∀ z,∃ i∈W,f i=z) ∧
      ∀ i∈W,∀ j∈W,K.Adj i j → (f i,f j)∈E ∨ (f j,f i)∈E) →
    (∃ v ∈ W, 7 ≤ q v) →
    (∀ i ∈ W, q i ≤ 7) →
    180 ≤ (∑ i ∈ W, (5 * (q i / 2) + q i % 2 - 3)) →
    (∀ v ∈ W,
      let N := W.filter (K.Adj v)
      let R := W \ N
      let T := R.erase v
      let vol := ∑ z ∈ T, (T.filter (K.Adj z)).card
      36 ≤ vol ∧ (8 ≤ N.card → vol < (if N.card = 10 then 54 else if N.card = 9 then 66 else 76)) ∧
      ∀ w ∈ W,
        let S := R.filter (K.Adj w)
        34 < (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1:ℕ) else 0) +
          2 * ∑ i ∈ N, min (R.filter (fun j => K.Adj i j ∧ j ∈ S)).card
            (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card) →
    (∀ v ∈ W, q v = 7 →
       56 + 2 * (∑ i ∈ W.filter (K.Adj v), q i) ≤
         ∑ i ∈ W, q i) →
    (let H := W.filter fun i => q i = 7
     H.card = 4 ∧ (∀ x ∈ H, ∀ y ∈ H, ¬ K.Adj x y) ∧
    let m := ∑ j ∈ W, q j
    let L := W \ H
    let k := fun i => (H.filter (K.Adj i)).card
    (m = 132 ∨ m = 130) ∧
    (∀ i ∈ L, (q i = 4 ∧ k i = 4) ∨ (q i = 5 ∧ k i = 2) ∨
      (q i = 6 ∧ 1 ≤ k i ∧ k i ≤ 3)) ∧
    (L.filter (fun i => k i = 4)).card = 2 ∧
    (L.filter (fun i => q i = 5)).card = 132-m ∧
    (∀ h ∈ H, 2*((L.filter (K.Adj h)).filter (fun i => q i = 5)).card = 132-m) ∧
    ((L.filter (fun i => k i = 1)).card = 12 ∨
      m = 132 ∧ (L.filter (fun i => k i = 1)).card = 13)) →
    ∃ c : Fin 25 → Bool, (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.H3 := by
  intro few four W n K tri support maximal low avoid high cap mass pivots score prior
  by_cases good : ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34
  · exact good
  rcases reduceHigh K W n tri (saturate K W tri support maximal) low cap score good
      prior.1 prior.2 with small|⟨eq,z⟩
  · exact few W n K tri support maximal low avoid high cap mass pivots score ⟨small,prior.2⟩
  exact four W n K tri support maximal low avoid high cap mass pivots score ⟨eq,prior.2,z⟩
end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1

namespace Child0
-- Proof Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H2.R1.H1.R1.H1.R1.H3.R1.H1
-- Credit: @Digital-ZEL
/-
# One to three independent degree-seven vertices on a triangle-free 22-set

Write q for the degree in W and k for the number of high neighbors.
On the nineteen low vertices let E be the sum of 6-q. Each high column
has deficit at least (5+E)/2. Starting with the three high vertices on
one side, add the profitable low neighbors of a low center. They form
an independent set. Summing the gains with several pointwise bounds
restricts the degree types of a graph without a good cut.

A vertex of type (4,3) has just one low neighbor. By maximality that
neighbor meets every other low vertex with no high neighbors. The
resulting star and the required incidences with the remaining vertices
rule out this type. All high columns must then have the same deficit.
In each column the vertices of type (5,2) have even multiplicity,
excluding a unique such vertex and thus excluding 62 edges.

For a vertex of type (5,3), its two remaining neighbors form a
nonadjacent pair dominating the set Z of vertices with k=0. Add
one endpoint to the Z-neighbors of the other, starting with the
high set. The two resulting cut bounds force 3|Z| ≤ B, where
B is the number of edges minus 39. At 61 and 63 edges, local
gain bounds and a cut using Z force a contradiction. At 65 edges
Z partitions into two independent sets. Adding the single-incidence
vertices from one high column at a time yields too many edges into Z.

This proves the full three-high case. For exactly two high vertices,
let T be their common neighbors and S the single-incidence vertices. The pivot bounds
force q(Z) ≥ 42+q(T). A degree-four common neighbor gives a
nonadjacent pair x,y dominating Z. Add one high column of
single-incidence vertices to each of the two neighborhood cuts.
Moving its high vertex gives another bound. Summing shows that
U = Z minus x,y has volume at most q(Z) - 30 - 4|T| - 2 max(0,|S|-7).
The cut adding U itself forces |T|=3 and exactly five edges in U.

On nine vertices any second dominating pair sharing just one
endpoint forces an independent six-set. A disjoint pair covers
the five other vertices in U using all five edges. The resulting
independent five-set can be extended to beat the cut budget. So
all three pairs coincide. Their endpoints have only three slots
each left in Z, too few to dominate the remaining seven vertices.
Thus common neighbors have degree at least five and |T| is six or seven.
A vertex of internal degree five in Z has one remaining neighbor
in T. Its neighborhood cut, extended by one vertex, forces a second
vertex of internal degree five next to it. The two disjoint open
neighborhoods and the remaining vertices require too much volume.
Thus internal degrees in Z are at most four, excluding |T|=7.

When |T|=6 the twelve vertices of Z span 23 or 24 edges. If five
were independent the others would each need at least two neighbors
among them. Those with exactly two form a clique, the rest are
independent by triangle-freeness, and the cut and degree bounds
are incompatible. Each common neighbor has three neighbors in Z.
These independent dominating triples cover Z. Removing a vertex
and its Z-neighbors leaves at least seven vertices of independence
number at most three. The rest of a triple containing that vertex
is a dominating nonadjacent pair. Its structure forces exactly seven
remaining vertices and makes the pair unique. Thus Z is four-regular
and the distinct triples partition it. Two triples span at most four
edges. Use these two triples, the common neighbors missing them,
one of the two single-incidence vertices, and the high vertex it
misses. The two choices average at least 46 of 63 edges crossing.

For a single degree-seven vertex write N for its neighbors, Z for the
remaining fourteen vertices. A member of N of degree four determines
an independent triple C dominating Z. Assign each vertex outside C in
Z to a neighbor in C. For each x in C take the cut whose first side
is N, the other two members of C and all vertices assigned to x.
Summing the three failed cut inequalities would give
159 ≤ q(N)+q(Z)+2q(C) ≤ 155, where q sums the degrees in W.

Otherwise all seven neighbors have degree five and Z has fourteen
degree-six vertices. Put d equal to degree inside Z. The weight
max(0,d-3) sums to at least fourteen, but each independent set
would weigh at most five in a failed graph. Two nonadjacent vertices
of weight two force tight neighborhood sums. Counting their overlaps
gives at most four vertices of weight two. The sum of d over the
seven attachment sets is at least 106 or it is at least 104 with a
tight neighborhood. Switching a column gives an upper bound of 105,
improved to 103 in the tight case by adding one extra vertex.
-/
namespace Independent22
open Finset SimpleGraph OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1
open scoped Classical

set_option maxHeartbeats 24000000 in
lemma reliefThree (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (sub : H ⊆ W) (three : H.card = 3)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (low : ∀ i ∈ W \ H, (W.filter (G.Adj i)).card ≤ 6) (i : (Fin 25)) (hi : i ∈ W \ H) :
    (∑ j ∈ (W \ H).filter (G.Adj i),
      ((W.filter (G.Adj j)).card - 2*(H.filter (G.Adj j)).card)) +
       2*min 2 (3-(H.filter (G.Adj i)).card) ≤ 6*((W \ H).filter (G.Adj i)).card := by
  let X := (W \ H).filter (G.Adj i)
  let Y := H \ H.filter (G.Adj i)
  let k (j : (Fin 25)) := (H.filter (G.Adj j)).card
  let q (j : (Fin 25)) := (W.filter (G.Adj j)).card
  have count : Y.card = 3-k i := by unfold Y k; rw [card_sdiff_of_subset (filter_subset _ _),three]
  have enough : 3-k i ≤ ∑ j ∈ X, k j := by
    have b := sum_le_sum (s := Y) fun y hy =>
      show 1 ≤ (X.filter (G.Adj y)).card by
        obtain ⟨yh,non⟩ := mem_sdiff.mp hy
        obtain ⟨iw,il⟩ := mem_sdiff.mp hi
        obtain ⟨z,hz,iz,yz⟩ := common i iw y (sub yh) (fun e => il (e ▸ yh))
          (fun e => non (mem_filter.mpr ⟨yh,e⟩))
        have zl : z ∈ W \ H := mem_sdiff.mpr ⟨hz,fun zh => free y yh z zh yz⟩
        exact card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨zl,iz⟩,yz⟩⟩
    rw [sum_const,smul_eq_mul,mul_one,count] at b
    refine b.trans ?_
    simp only [k,card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro j hj
    simp_rw [G.adj_comm _ j,← card_filter]
    exact card_le_card (filter_subset_filter _ sdiff_subset)
  have cover : min 2 (3-k i) ≤ ∑ j ∈ X, min 2 (k j) := by
    by_cases big : ∃ j ∈ X, 2 ≤ k j
    · obtain ⟨j,hj,large⟩ := big
      have u := single_le_sum (f := fun z => min 2 (k z)) (fun z _ => Nat.zero_le _) hj
      omega
    · have z := sum_congr (show X = X from rfl) fun j hj =>
        show min 2 (k j) = k j from min_eq_right (by
          have : ¬2 ≤ k j := fun b => big ⟨j,hj,b⟩
          omega)
      rw [z]
      exact (min_le_right _ _).trans enough
  have u := sum_le_sum (s := X) fun j hj =>
    show q j - 2*k j + 2*min 2 (k j) ≤ 6 by
      have : q j ≤ 6 := low j (mem_filter.mp hj).1
      omega
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at u
  change (∑ j ∈ X, (q j - 2*k j)) + 2*min 2 (3-k i) ≤ 6*X.card
  omega

set_option maxHeartbeats 24000000 in
lemma swapDN (G : SimpleGraph (Fin 25)) (A B : Finset (Fin 25)) :
    (∑ i ∈ A, (B.filter (G.Adj i)).card) = ∑ i ∈ B, (A.filter (G.Adj i)).card := by
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j i]

set_option maxHeartbeats 24000000 in
lemma addDN (G : SimpleGraph (Fin 25)) (A B : Finset (Fin 25)) (dis : Disjoint A B) (i : (Fin 25)) :
    ((A ∪ B).filter (G.Adj i)).card = (A.filter (G.Adj i)).card + (B.filter (G.Adj i)).card := by
  rw [filter_union,card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) dis)]

set_option maxHeartbeats 24000000 in
lemma eraseDN (G : SimpleGraph (Fin 25)) (A : Finset (Fin 25)) (i x : (Fin 25)) (hx : x ∈ A) (ix : G.Adj i x) :
    ((A.erase x).filter (G.Adj i)).card + 1 = (A.filter (G.Adj i)).card := by
  have eq : (A.erase x).filter (G.Adj i) = (A.filter (G.Adj i)).erase x := by
    ext j
    simp only [mem_filter,mem_erase,and_assoc]
  have p : x ∈ A.filter (G.Adj i) := mem_filter.mpr ⟨hx,ix⟩
  rw [eq,card_erase_of_mem p]
  have := card_pos.mpr (show (A.filter (G.Adj i)).Nonempty from ⟨x,p⟩)
  omega

set_option maxHeartbeats 24000000 in
lemma addFree (G : SimpleGraph (Fin 25)) (W A X : Finset (Fin 25)) (aw : A ⊆ W) (xw : X ⊆ W)
    (dis : Disjoint A X) (ind : ∀ i ∈ X, ∀ j ∈ X, ¬ G.Adj i j) :
    (∑ j ∈ W \ (A ∪ X), ((A ∪ X).filter (G.Adj j)).card) + 2*(∑ i ∈ X, (A.filter (G.Adj i)).card) =
      (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) + ∑ i ∈ X, (W.filter (G.Adj i)).card := by
  have c (B : Finset (Fin 25)) (bw : B ⊆ W) :
      (∑ j ∈ W \ B, (B.filter (G.Adj j)).card) + (∑ i ∈ B, (B.filter (G.Adj i)).card) = ∑ i ∈ B, (W.filter (G.Adj i)).card := countInside G W B bw
  have z := c (A ∪ X) (union_subset aw xw)
  have zero : (∑ i ∈ X, (X.filter (G.Adj i)).card) = 0 :=
    sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (ind i hi))
  rw [sum_union dis,sum_union dis] at z
  generalize (∑ j ∈ W \ (A ∪ X), ((A ∪ X).filter (G.Adj j)).card) = total at z ⊢
  simp_rw [addDN G A X dis,sum_add_distrib,zero,swapDN G A X] at z
  have := c A aw
  omega

/- A finite set of pointwise charges for three independent high vertices. -/
set_option maxHeartbeats 24000000 in
lemma trioBudget (L : Finset (Fin 25)) (q k r gain : (Fin 25) → ℕ) (E P B : ℕ)
    (size : L.card = 19) (bot : 5 ≤ E) (budget : 2*B+E=57) (price : 15+3*E ≤ 2*P)
    (qlo : ∀ i ∈ L, 4 ≤ q i) (qhi : ∀ i ∈ L, q i ≤ 6)
    (split : ∀ i, r i + k i = q i) (kh : ∀ i ∈ L, k i ≤ 3)
    (total : (∑ i ∈ L, k i) = 21)
    (deficit : (∑ i ∈ L, (6-q i)) = E)
    (product : (∑ i ∈ L, k i * (6-q i)) = P)
    (balance : (∑ i ∈ L, r i * (q i-2*k i)) = ∑ i ∈ L, gain i)
    (lim : ∀ i ∈ L, gain i ≤ B)
    (reach : ∀ i ∈ L, gain i + 2 * min 2 (3-k i) ≤ 6*r i)
    (absent : ∀ i ∈ L, q i = 4 → k i ≠ 3) :
    let F := (L.filter fun i => q i = 5 ∧ k i = 2).card
    let K := (L.filter fun i => q i = 6 ∧ k i = 2).card
    E ≤ 13 ∧ 2*P = 15+3*E ∧
    (∀ i ∈ L, (q i = 4 ∧ k i = 2) ∨ (q i = 5 ∧ 2 ≤ k i) ∨ (q i = 6 ∧ k i ≤ 2)) ∧
    ((E=5 ∧ K ≤ 2) ∨ (E=7 ∧ 5*F+14*K ≤ 21) ∨
      (E=9 ∧ F+3*K ≤ 3) ∨ (E=11 ∧ F ≤ 1 ∧ K=0) ∨ (E=13 ∧ F=0 ∧ K=0)) := by
  intro F K
  let bad (i : (Fin 25)) := if (q i < 6 ∧ k i < 2) ∨ (q i = 6 ∧ k i = 3) then 1 else (0:ℕ)
  let X := ∑ i ∈ L, bad i
  have use (t a e b w u v : ℕ) (ht : t ≤ B)
      (ok : ∀ i j : Fin 7, let x := i.val; let y := j.val
        4 ≤ x → y ≤ 3 → (x = 4 → y ≠ 3) →
        72 + e*(y*(6-x)) + w*(if (x < 6 ∧ y < 2) ∨ (x=6 ∧ y=3) then 1 else 0) +
          u*(if x=5 ∧ y=2 then 1 else 0) + v*(if x=6 ∧ y=2 then 1 else 0) ≤
          2*((x-y)*(x-2*y)) + 2*(t-(6*(x-y)-2*min 2 (3-y))) + a*y + b*(6-x)) :
      19*72 + e*P + w*X + u*F + v*K ≤ 19*(2*B) + a*21 + b*E := by
    let slack (i : (Fin 25)) := t-(6*r i-2*min 2 (3-k i))
    have pay (i : (Fin 25)) (hi : i ∈ L) :
        72 + e*(k i*(6-q i)) + w*bad i +
          u*(if q i=5 ∧ k i=2 then 1 else 0) + v*(if q i=6 ∧ k i=2 then 1 else 0) ≤
          2*(r i*(q i-2*k i)) + 2*slack i + a*k i + b*(6-q i) := by
      have s := split i
      have d := qhi i hi
      have p := kh i hi
      have z := ok ⟨q i,by omega⟩ ⟨k i,by omega⟩ (qlo i hi) p (absent i hi)
      simp only at z
      rw [show q i - k i = r i by omega] at z
      exact z
    have limit := sum_le_sum (s := L) fun i hi =>
      show 2*gain i + 2*slack i ≤ 2*B by
        have := lim i hi
        have := reach i hi
        unfold slack
        omega
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul,size] at limit
    have z := sum_le_sum pay
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,product,total,balance,deficit,size] at z
    unfold X F K
    simp only [card_filter]
    omega
  have solve : E ≤ 13 ∧ 2*P = 15+3*E ∧ X=0 ∧
      ((E=5 ∧ K ≤ 2) ∨ (E=7 ∧ 5*F+14*K ≤ 21) ∨
      (E=9 ∧ F+3*K ≤ 3) ∨ (E=11 ∧ F ≤ 1 ∧ K=0) ∨ (E=13 ∧ F=0 ∧ K=0)) := by
    by_cases a : E ≥ 27
    · have := use 0 50 19 24 0 0 0 (by omega) (by decide +kernel)
      omega
    by_cases b : E ≥ 23
    · have := use 15 38 17 27 0 0 0 (by omega) (by decide +kernel)
      omega
    by_cases c : E ≥ 19
    · have := use 18 34 20 34 0 0 0 (by omega) (by decide +kernel)
      omega
    by_cases d : E ≥ 17
    · have := use 20 32 22 38 0 0 0 (by omega) (by decide +kernel)
      omega
    by_cases f : E ≥ 15
    · have := use 21 32 21 35 0 0 0 (by omega) (by decide +kernel)
      omega
    have cases : E=5 ∨ E=7 ∨ E=9 ∨ E=11 ∨ E=13 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · have := use 26 32 45 83 33 0 16 (by omega) (by decide +kernel)
      omega
    · have := use 25 32 39 67 22 5 14 (by omega) (by decide +kernel)
      omega
    · have := use 24 32 38 66 13 4 12 (by omega) (by decide +kernel)
      omega
    · have := use 23 32 37 65 6 3 10 (by omega) (by decide +kernel)
      omega
    · have := use 22 32 36 64 1 2 8 (by omega) (by decide +kernel)
      omega
  obtain ⟨ub,eq,zero,row⟩ := solve
  refine ⟨ub,eq,?_,row⟩
  intro i hi
  have le : bad i ≤ X := single_le_sum (f := bad) (fun j _ => Nat.zero_le _) hi
  have := qlo i hi
  have := qhi i hi
  have := kh i hi
  have := absent i hi
  unfold bad at le
  split at le <;> omega

/- A degree-four common neighbor makes the vertices missing all highs a star. -/
set_option maxHeartbeats 24000000 in
lemma trioCount (L : Finset (Fin 25)) (q k : (Fin 25) → ℕ) (E P : ℕ)
    (size : L.card = 19) (price : 15+3*E ≤ 2*P)
    (lo : ∀ i ∈ L, 4 ≤ q i) (hi : ∀ i ∈ L, q i ≤ 6)
    (kh : ∀ i ∈ L, k i ≤ 3)
    (total : (∑ i ∈ L, k i) = 21)
    (deficit : (∑ i ∈ L, (6-q i)) = E)
    (product : (∑ i ∈ L, k i * (6-q i)) = P) :
    let Z := L.filter fun i => k i = 0
    let T := L.filter fun i => q i = 4 ∧ k i = 3
    let S := L.filter fun i => q i = 6 ∧ k i = 3
    5 ≤ E ∧ 4 ≤ Z.card ∧ 11 + 4*S.card ≤ 2*(Z.card+T.card) := by
  intro Z T S
  have cnt := sum_le_sum (s := L) fun i h =>
    show k i * (6-q i) ≤ 3 * (6-q i) from Nat.mul_le_mul_right _ (kh i h)
  rw [← mul_sum,product,deficit] at cnt
  have z (i : (Fin 25)) (h : i ∈ L) :
      (k i)*(6-q i) + 2 ≤ (6-q i) + 2*k i + 2*(if k i = 0 then 1 else 0) := by
    have := lo i h
    have := hi i h
    have := kh i h
    have t : ∀ x y : Fin 7, 4 ≤ x.val → y.val ≤ 3 →
        y.val*(6-x.val)+2 ≤ (6-x.val)+2*y.val+2*(if y.val=0 then 1 else 0) := by decide +kernel
    exact t ⟨q i,by omega⟩ ⟨k i,by omega⟩ (lo i h) (kh i h)
  have u := sum_le_sum z
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,product,total,deficit,size,← card_filter] at u
  have p (i : (Fin 25)) (h : i ∈ L) :
      2*(k i*(6-q i))+2+4*(if q i=6 ∧ k i=3 then 1 else 0) ≤
        3*(6-q i)+2*k i+2*(if k i=0 then 1 else 0)+2*(if q i=4 ∧ k i=3 then 1 else 0) := by
    have := hi i h
    have := kh i h
    have t : ∀ x y : Fin 7, 4 ≤ x.val → y.val ≤ 3 →
        2*(y.val*(6-x.val))+2+4*(if x.val=6 ∧ y.val=3 then 1 else 0) ≤
        3*(6-x.val)+2*y.val+2*(if y.val=0 then 1 else 0)+2*(if x.val=4 ∧ y.val=3 then 1 else 0) := by
      decide +kernel
    exact t ⟨q i,by omega⟩ ⟨k i,by omega⟩ (lo i h) (kh i h)
  have v := sum_le_sum p
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,product,total,deficit,size,← card_filter] at v
  have w := sum_le_sum (s := L) fun i h =>
    show 2*(if q i=4 ∧ k i=3 then 1 else 0) ≤ 6-q i by split <;> omega
  rw [← mul_sum,← card_filter,deficit] at w
  unfold Z T S
  by_cases test : 3 ≤ (L.filter fun i => q i = 4 ∧ k i = 3).card
  · omega
  omega

set_option maxHeartbeats 24000000 in
lemma trioStar (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (hw : H ⊆ W) (three : H.card = 3)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let Z := L.filter fun i => k i = 0
    let T := L.filter fun i => q i = 4 ∧ k i = 3
    let S := L.filter fun i => q i = 6 ∧ k i = 3
    (∀ i ∈ L, 4 ≤ q i) → (∀ i ∈ L, q i ≤ 6) →
    4 ≤ Z.card → 11 + 4*S.card ≤ 2*(Z.card+T.card) → T.Nonempty →
    ∃ v ∈ Z, (∀ u ∈ Z.erase v, G.Adj v u) ∧ (∀ t ∈ T, G.Adj v t) ∧
      (∀ t ∈ L, k t = 3 → t ∈ T) ∧ Z.card+T.card ≤ 7 := by
  intro L q k Z T S lo hi big bound someT
  have zw : Z ⊆ W := (filter_subset _ _).trans sdiff_subset
  have loss (a : (Fin 25)) : (L.filter (G.Adj a)).card + k a = q a := by
    simp only [L,k,q,card_filter]
    exact sum_sdiff hw
  have just (a : (Fin 25)) (ha : a ∈ L) (ka : k a = 3) :
      L.filter (G.Adj a) ⊆ Z := by
    have allH : H.filter (G.Adj a) = H :=
      eq_of_subset_of_card_le (filter_subset _ _) (by change H.card ≤ k a; omega)
    intro y hy
    obtain ⟨yl,ay⟩ := mem_filter.mp hy
    apply mem_filter.mpr
    refine ⟨yl,card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)⟩
    intro h hh yh
    have ah := (mem_filter.mp (show h ∈ H.filter (G.Adj a) by rw [allH]; exact hh)).2
    exact tri _ (is3Clique_triple_iff.mpr ⟨ay,ah,yh⟩)
  have cover (a : (Fin 25)) (ha : a ∈ L) (ka : k a = 3) (y : (Fin 25)) (hy : y ∈ Z)
      (ny : ¬ G.Adj a y) : ∃ u ∈ L.filter (G.Adj a), G.Adj y u := by
    have ky : k y = 0 := (mem_filter.mp hy).2
    obtain ⟨u,uw,au,yu⟩ := common a (mem_sdiff.mp ha).1 y (zw hy)
      (fun e => by rw [e] at ka; omega) ny
    have nu : u ∉ H := fun uh => by
      have pos : 0 < k y := card_pos.mpr ⟨u,mem_filter.mpr ⟨uh,yu⟩⟩
      omega
    exact ⟨u,mem_filter.mpr ⟨mem_sdiff.mpr ⟨uw,nu⟩,au⟩,yu⟩
  obtain ⟨a,ha⟩ := someT
  obtain ⟨al,qa,ka⟩ := mem_filter.mp ha
  have card : (L.filter (G.Adj a)).card = 1 := by have := loss a; omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (L.filter (G.Adj a)).card by omega)
  have vz := just a al ka hv
  let U := Z.erase v
  have fan (u : (Fin 25)) (hu : u ∈ U) : G.Adj v u := by
    obtain ⟨ne,uz⟩ := mem_erase.mp hu
    have uniq (y : (Fin 25)) (hy : y ∈ L.filter (G.Adj a)) : y = v :=
      card_le_one.mp card.le y hy v hv
    obtain ⟨y,hy,uy⟩ := cover a al ka u uz
      (fun au => ne (uniq u (mem_filter.mpr ⟨(mem_filter.mp uz).1,au⟩)))
    exact uniq y hy ▸ uy.symm
  have small (t : (Fin 25)) (tl : t ∈ L) (kt : k t = 3) (ub : q t ≤ 5) :
      G.Adj v t ∧ q t = 4 := by
    have vt : G.Adj v t := by
      by_contra no
      have us : U ⊆ L.filter (G.Adj t) := by
        intro u hu
        have uz := (mem_erase.mp hu).2
        refine mem_filter.mpr ⟨(mem_filter.mp uz).1,?_⟩
        by_contra non
        obtain ⟨y,hy,uy⟩ := cover t tl kt u uz non
        have yu : y ∈ U := mem_erase.mpr
          ⟨fun e => no (e ▸ (mem_filter.mp hy).2.symm),just t tl kt hy⟩
        exact tri _ (is3Clique_triple_iff.mpr ⟨fan u hu,fan y yu,uy⟩)
      have a1 := card_le_card us
      have a2 := loss t
      unfold U at a1
      rw [card_erase_of_mem vz] at a1
      omega
    have only : L.filter (G.Adj t) ⊆ {v} := by
      intro y hy
      by_contra no
      have yu : y ∈ U := mem_erase.mpr ⟨fun e => no (mem_singleton.mpr e),just t tl kt hy⟩
      exact tri _ (is3Clique_triple_iff.mpr ⟨vt,fan y yu,(mem_filter.mp hy).2⟩)
    have := card_le_card only
    rw [card_singleton] at this
    have := loss t
    have := lo t tl
    exact ⟨vt,by omega⟩
  have touch (t : (Fin 25)) (ht : t ∈ T) : G.Adj v t := by
    obtain ⟨tl,eq,k3⟩ := mem_filter.mp ht
    exact (small t tl k3 (by omega)).1
  have mon : U ∪ T ⊆ W.filter (G.Adj v) := by
    intro x hx
    rcases mem_union.mp hx with hu|ht
    · exact mem_filter.mpr ⟨zw (mem_erase.mp hu).2,fan x hu⟩
    · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp ht).1).1,touch x ht⟩
  have dis : Disjoint U T := disjoint_left.mpr fun x hu ht => by
    have h0 : k x = 0 := (mem_filter.mp (mem_erase.mp hu).2).2
    have h3 : k x = 3 := (mem_filter.mp ht).2.2
    omega
  have z := card_le_card mon
  change (Z.erase v ∪ T).card ≤ q v at z
  rw [card_union_of_disjoint dis,card_erase_of_mem vz] at z
  have := hi v (mem_filter.mp vz).1
  refine ⟨v,vz,fan,touch,?_,by omega⟩
  intro t tl kt
  have u : q t ≤ 5 := by
    have := hi t tl
    by_contra! no
    have pos : 0 < S.card := card_pos.mpr ⟨t,mem_filter.mpr ⟨tl,by omega,kt⟩⟩
    omega
  exact mem_filter.mpr ⟨tl,(small t tl kt u).2,kt⟩

/- If only two common low vertices remain, their other double incidences
cannot all lie in one high column. -/
set_option maxHeartbeats 24000000 in
lemma noTwo (G : SimpleGraph (Fin 25)) (H R : Finset (Fin 25)) (q k : (Fin 25) → ℕ)
    (three : H.card = 3) (size : R.card = 13)
    (pos : ∀ x ∈ R, 1 ≤ k x) (maxK : ∀ x ∈ R, k x ≤ 2)
    (inc : ∀ x ∈ R, k x = (H.filter (G.Adj x)).card)
    (tot : (∑ x ∈ R, k x) = 15)
    (col : ∀ h ∈ H, 1 + (∑ x ∈ R, (6-q x)) ≤ 2*(∑ x ∈ R.filter (G.Adj h), (6-q x))) :
    False := by
  let X := R.filter fun x => k x = 2
  have eq := sum_congr (show R = R from rfl) fun x hx =>
    show k x = 1+(if k x=2 then 1 else 0) by
      have := pos x hx
      have := maxK x hx
      split <;> omega
  rw [tot,sum_add_distrib,sum_const,smul_eq_mul,size,← card_filter] at eq
  have xx : X.card = 2 := by unfold X; omega
  obtain ⟨a,b,_,ab⟩ := card_eq_two.mp xx
  have neighbors (x : (Fin 25)) (hx : x ∈ X) : (H.filter (G.Adj x)).card = 2 :=
    (inc x (mem_filter.mp hx).1).symm.trans (mem_filter.mp hx).2
  have ca := neighbors a (by rw [ab]; simp)
  have cb := neighbors b (by rw [ab]; simp)
  obtain ⟨h,hh,ah,bh⟩ : ∃ h ∈ H, G.Adj a h ∧ G.Adj b h := by
    by_contra! no
    have dis : Disjoint (H.filter (G.Adj a)) (H.filter (G.Adj b)) :=
      disjoint_left.mpr fun i ha hb => no i (mem_filter.mp ha).1 (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have u := card_le_card (union_subset (filter_subset (G.Adj a) H) (filter_subset (G.Adj b) H))
    rw [card_union_of_disjoint dis,ca,cb,three] at u
    omega
  let M := H.erase h
  have bound (x : (Fin 25)) (hx : x ∈ R) : (M.filter (G.Adj x)).card ≤ 1 := by
    have sub : M ⊆ H := erase_subset _ _
    have size := inc x hx
    by_cases e : k x = 2
    · have hit : G.Adj x h := by
        have xm : x ∈ X := mem_filter.mpr ⟨hx,e⟩
        rw [ab,mem_insert,mem_singleton] at xm
        rcases xm with rfl|rfl
        · exact ah
        · exact bh
      have u : (M.filter (G.Adj x)).card + 1 = (H.filter (G.Adj x)).card :=
        eraseDN G H x h hh hit
      omega
    · have := card_le_card (filter_subset_filter (G.Adj x) sub)
      have := maxK x hx
      omega
  have z := sum_le_sum (s := M) fun i hi => col i (mem_erase.mp hi).2
  have cnt : M.card = 2 := by unfold M; rw [card_erase_of_mem hh,three]
  rw [sum_const,smul_eq_mul,cnt,← mul_sum] at z
  have upper : (∑ i ∈ M, ∑ x ∈ R.filter (G.Adj i), (6-q x)) ≤ ∑ x ∈ R, (6-q x) := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro x hx
    simp_rw [G.adj_comm _ x,← sum_filter,sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (bound x hx)).trans (by simp)
  omega

set_option maxHeartbeats 24000000 in
lemma noFive (G : SimpleGraph (Fin 25)) (W H R U : Finset (Fin 25)) (q k : (Fin 25) → ℕ) (e F B : ℕ)
    (hw : H ⊆ W) (uw : U ⊆ W \ H) (rw' : R ⊆ W \ H)
    (dis : Disjoint U R) (three : H.card=3) (size : R.card=12)
    (full : ∀ i ∈ H, (W.filter (G.Adj i)).card=7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (none : ∀ u ∈ U, (H.filter (G.Adj u)).card = 0)
    (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j)
    (inc : ∀ x ∈ R, k x = (H.filter (G.Adj x)).card)
    (val : ∀ x ∈ R, q x = (W.filter (G.Adj x)).card)
    (hi : ∀ x ∈ R, q x ≤ 6)
    (meet : ∀ x ∈ R, 1 ≤ (U.filter (G.Adj x)).card)
    (tot : (∑ x ∈ R, k x) = 15)
    (pos : ∀ x ∈ R, 1 ≤ k x)
    (eb : e ≤ 1) (budget : 2*B+4+e+F=57)
    (mass : ∑ u ∈ U, (W.filter (G.Adj u)).card = 24-e)
    (fee : ∀ x ∈ R, k x=1 → 3+3*e+2*(6-q x) ≤ F)
    (cap : ∀ A ⊆ W, (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) ≤ 21+B)
    (upper : ∑ x ∈ R, (U.filter (G.Adj x)).card ≤ 20) : False := by
  let A := H ∪ U
  have hu : Disjoint H U := disjoint_left.mpr fun x hx xu => (mem_sdiff.mp (uw xu)).2 hx
  have us := uw.trans (show W \ H ⊆ W from sdiff_subset)
  have aw : A ⊆ W := union_subset hw us
  have base : (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) + e = 45 := by
    have z := addFree G W H U hw us hu ind
    have zero : (∑ i ∈ U, (H.filter (G.Adj i)).card) = 0 := sum_eq_zero none
    have n : (∑ i ∈ H, (H.filter (G.Adj i)).card) = 0 :=
      sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
    have f := countInside G W H hw
    rw [n,add_zero,sum_congr (show H=H from rfl) full,sum_const,smul_eq_mul,three] at f
    change (∑ j ∈ W \ H, (H.filter (G.Adj j)).card) = 3*7 at f
    change (∑ i ∈ U, (W.filter (G.Adj i)).card) = 24-e at mass
    rw [zero,f,mass] at z
    unfold A
    omega
  have lower (x : (Fin 25)) (hx : x ∈ R) : 3 ≤ k x + (U.filter (G.Adj x)).card := by
    by_cases one : k x=1
    · have out : Disjoint A {x} := disjoint_left.mpr fun y hy yx => by
        have eq := mem_singleton.mp yx
        subst y
        rcases mem_union.mp hy with h|u
        · exact (mem_sdiff.mp (rw' hx)).2 h
        · exact disjoint_left.mp dis u hx
      have xw : {x} ⊆ W := singleton_subset_iff.mpr (mem_sdiff.mp (rw' hx)).1
      have step := addFree G W A {x} aw xw out (by simp)
      rw [sum_singleton,sum_singleton,addDN G H U hu] at step
      have ub := cap _ (union_subset aw xw)
      have z := fee x hx one
      have := hi x hx
      have vk : (H.filter (G.Adj x)).card = k x := (inc x hx).symm
      have vq : (W.filter (G.Adj x)).card = q x := (val x hx).symm
      rw [vk,vq] at step
      change 3 ≤ k x + (U.filter (G.Adj x)).card
      omega
    · have := meet x hx
      have := pos x hx
      omega
  have z := sum_le_sum lower
  rw [sum_const,smul_eq_mul,size,sum_add_distrib,tot] at z
  omega

/- Three degree-four common neighbors leave twelve single incidences.
A second switch on the three leaves of the star gives a contradiction. -/
set_option maxHeartbeats 24000000 in
lemma noTwelve (G : SimpleGraph (Fin 25)) (W H R U : Finset (Fin 25)) (q : (Fin 25) → ℕ)
    (tri : G.CliqueFree 3)
    (hw : H ⊆ W) (uw : U ⊆ W \ H) (sub : R ⊆ W \ H)
    (dis : Disjoint U R) (three : H.card=3) (size : R.card=12) (un : U.card=3)
    (full : ∀ i ∈ H, (W.filter (G.Adj i)).card=7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (none : ∀ u ∈ U, (H.filter (G.Adj u)).card = 0)
    (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j)
    (one : ∀ x ∈ R, (H.filter (G.Adj x)).card = 1)
    (val : ∀ x ∈ R, q x = (W.filter (G.Adj x)).card)
    (lo : ∀ x ∈ R, 5 ≤ q x) (hi : ∀ x ∈ R, q x ≤ 6)
    (meet : ∀ x ∈ R, 1 ≤ (U.filter (G.Adj x)).card)
    (links : ∀ u ∈ U, (R.filter (G.Adj u)).card + 1 = q u)
    (other : ∀ x ∈ R, (R.filter (G.Adj x)).card + (U.filter (G.Adj x)).card + 1 = q x)
    (mass : ∑ u ∈ U, (W.filter (G.Adj u)).card = 18)
    (six : ∀ u ∈ U, q u=6)
    (B F : ℕ) (price : 2*B+F=51) (rangeF : F=1 ∨ F=3)
    (eq : ∑ x ∈ R, (6-q x) = F)
    (pay : ∀ u ∈ U, 26 ≤ B + ∑ x ∈ R.filter (G.Adj u), (6-q x))
    (cap : ∀ A ⊆ W, (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) ≤ 21+B) : False := by
  let X := R.filter fun x => q x = 6 ∧ (U.filter (G.Adj x)).card = 1
  have xr : X ⊆ R := filter_subset _ _
  have dr (x : (Fin 25)) (hx : x ∈ X) : (R.filter (G.Adj x)).card = 4 := by
    obtain ⟨r,a,b⟩ := mem_filter.mp hx
    have := other x r
    omega
  have n : (∑ x ∈ R, (U.filter (G.Adj x)).card) = 15 := by
    rw [swapDN,sum_congr (show U=U from rfl) (show ∀ u ∈ U, (R.filter (G.Adj u)).card = 5 from
      fun u hu => by have := links u hu; have := six u hu; omega),sum_const,smul_eq_mul,un]
  have count : 3*26 ≤ 3*B + ∑ x ∈ R, (U.filter (G.Adj x)).card * (6-q x) := by
    have a := sum_le_sum pay
    rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,un] at a
    simp_rw [sum_filter] at a
    rw [sum_comm] at a
    refine a.trans (Nat.add_le_add_left ?_ _)
    apply sum_le_sum
    intro x _
    simp_rw [G.adj_comm _ x,← sum_filter,sum_const,smul_eq_mul]
    exact le_rfl
  have wide : 9 ≤ X.card := by
    have z := sum_le_sum (s := R) fun x hx =>
      show 2 + (U.filter (G.Adj x)).card * (6-q x) ≤
        (if q x=6 ∧ (U.filter (G.Adj x)).card=1 then 1 else 0) + 2*(6-q x) + (U.filter (G.Adj x)).card by
          have := lo x hx
          have := hi x hx
          have := meet x hx
          by_cases eq : q x = 6
          · rw [eq,Nat.sub_self,mul_zero]
            split <;> omega
          · rw [show 6-q x=1 by omega,mul_one]
            omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,size,sum_add_distrib,sum_add_distrib,
        ← card_filter,← mul_sum,eq,n] at z
    unfold X
    omega
  let A := H ∪ U
  have hu : Disjoint H U := disjoint_left.mpr fun x hx xu => (mem_sdiff.mp (uw xu)).2 hx
  have aw : A ⊆ W := union_subset hw (uw.trans sdiff_subset)
  have base : (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) = 39 := by
    have z := addFree G W H U hw (uw.trans sdiff_subset) hu ind
    have zero : (∑ i ∈ U, (H.filter (G.Adj i)).card) = 0 := sum_eq_zero none
    have hn : (∑ i ∈ H, (H.filter (G.Adj i)).card) = 0 :=
      sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
    have f := countInside G W H hw
    rw [hn,add_zero,sum_congr (show H=H from rfl) full,sum_const,smul_eq_mul,three] at f
    change (∑ j ∈ W \ H, (H.filter (G.Adj j)).card) = 3*7 at f
    rw [zero,f,mass] at z
    unfold A
    omega
  have thin (x : (Fin 25)) (_ : x ∈ X) : (X.filter (G.Adj x)).card ≤ 3 := by
    let N := X.filter (G.Adj x)
    have nr : N ⊆ R := (filter_subset _ _).trans xr
    have nw := nr.trans (sub.trans (show W \ H ⊆ W from sdiff_subset))
    have dn' : Disjoint A N := disjoint_left.mpr fun y ha hy => by
      rcases mem_union.mp ha with h|u
      · exact (mem_sdiff.mp (sub (nr hy))).2 h
      · exact disjoint_left.mp dis u (nr hy)
    have step := addFree G W A N aw nw dn' fun i hi j hj ij =>
      tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ij⟩)
    have ax (y : (Fin 25)) (hy : y ∈ N) : (A.filter (G.Adj y)).card = 2 := by
      have yu : (U.filter (G.Adj y)).card = 1 := (mem_filter.mp (mem_filter.mp hy).1).2.2
      rw [addDN G H U hu,one y (nr hy),yu]
    have wx (y : (Fin 25)) (hy : y ∈ N) : (W.filter (G.Adj y)).card = 6 :=
      (val y (nr hy)).symm.trans (mem_filter.mp (mem_filter.mp hy).1).2.1
    rw [base,sum_congr (show N=N from rfl) ax,sum_congr (show N=N from rfl) wx,
        sum_const,sum_const,smul_eq_mul,smul_eq_mul] at step
    have := cap _ (union_subset aw nw)
    change N.card ≤ 3
    omega
  have localBound := sum_le_sum thin
  rw [sum_const,smul_eq_mul] at localBound
  have rr : (∑ x ∈ R, (R.filter (G.Adj x)).card) + F = 45 := by
    have z := sum_congr (show R=R from rfl) fun x hx =>
      show (R.filter (G.Adj x)).card + (U.filter (G.Adj x)).card + (6-q x) = 5 by have := other x hx; have := hi x hx; omega
    rw [sum_add_distrib,sum_add_distrib,n,eq,sum_const,smul_eq_mul,size] at z
    omega
  have out : (∑ x ∈ R \ X, (X.filter (G.Adj x)).card) ≤ ∑ x ∈ R \ X, (R.filter (G.Adj x)).card :=
    sum_le_sum fun x _ => card_le_card (filter_subset_filter _ xr)
  have split := sum_sdiff xr (f := fun x => (R.filter (G.Adj x)).card)
  have mon := countInside G R X xr
  change (∑ i ∈ R \ X, (X.filter (G.Adj i)).card) + (∑ i ∈ X, (X.filter (G.Adj i)).card) = ∑ i ∈ X, (R.filter (G.Adj i)).card at mon
  rw [sum_congr (show X=X from rfl) dr,sum_const,smul_eq_mul] at mon split
  omega

/- The charge of each column outside the common neighborhood and the star. -/
set_option maxHeartbeats 24000000 in
lemma trioColumn (G : SimpleGraph (Fin 25)) (W H Z T R : Finset (Fin 25)) (q : (Fin 25) → ℕ)
    (three : H.card=3) (ts : T ⊆ W \ H)
    (rs : R = (W \ H) \ (Z ∪ T))
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (none : ∀ z ∈ Z, (H.filter (G.Adj z)).card=0)
    (touch : ∀ t ∈ T, (H.filter (G.Adj t)).card=3) (four : ∀ t ∈ T, q t=4)
    (E : ℕ) (charge : ∀ h ∈ H, 5+E ≤ 2 * ∑ i ∈ W.filter (G.Adj h), (6-q i)) :
    ∀ h ∈ H, 5 + E ≤ 4*T.card + 2 * ∑ i ∈ R.filter (G.Adj h), (6-q i) := by
  intro h hh
  have decomp : W.filter (G.Adj h) = T ∪ R.filter (G.Adj h) := by
    ext i
    constructor
    · intro hi
      obtain ⟨iw,adj⟩ := mem_filter.mp hi
      by_cases it : i ∈ T
      · exact mem_union_left _ it
      have iz : i ∉ Z := fun p => by
        have pos : 0 < (H.filter (G.Adj i)).card := card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,adj.symm⟩⟩
        have := none i p
        omega
      have ih : i ∉ H := fun p => free h hh i p adj
      rw [rs]
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨iw,ih⟩,fun p => (mem_union.mp p).elim iz it⟩,adj⟩)
    · intro hi
      rcases mem_union.mp hi with it|ir
      · have eq : H.filter (G.Adj i) = H :=
          eq_of_subset_of_card_le (filter_subset _ _) (by rw [three,touch i it])
        exact mem_filter.mpr ⟨(mem_sdiff.mp (ts it)).1,
          (mem_filter.mp (show h ∈ H.filter (G.Adj i) by rw [eq]; exact hh)).2.symm⟩
      · rw [rs] at ir
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp ir).1).1).1,(mem_filter.mp ir).2⟩
  have d : Disjoint T (R.filter (G.Adj h)) := disjoint_left.mpr fun i it ir => by
    rw [rs] at ir
    exact (mem_sdiff.mp (mem_filter.mp ir).1).2 (mem_union_right _ it)
  have c := charge h hh
  rw [decomp,sum_union d,sum_congr (show T=T from rfl) (show ∀ i ∈ T, 6-q i=2 from
    fun i hi => by rw [four i hi]),sum_const,smul_eq_mul] at c
  omega

set_option maxHeartbeats 24000000 in
lemma trioOneDeficit (G : SimpleGraph (Fin 25)) (H R : Finset (Fin 25)) (q : (Fin 25) → ℕ)
    (three : H.card=3) (one : ∀ x ∈ R, (H.filter (G.Adj x)).card=1)
    (F : ℕ) (small : F=1 ∨ F=3) (eq : ∑ i ∈ R, (6-q i) = F)
    (col : ∀ h ∈ H, 5+6+F ≤ 4*3+2*∑ i ∈ R.filter (G.Adj h), (6-q i)) :
    ∀ x ∈ R, 5 ≤ q x := by
  intro x hx
  have p := single_le_sum (f := fun i => 6-q i) (fun _ _ => Nat.zero_le _) hx
  rcases small with rfl|rfl
  · omega
  let m (h : (Fin 25)) := ∑ i ∈ R.filter (G.Adj h), (6-q i)
  have tot : ∑ h ∈ H, m h = 3 := by
    unfold m
    simp_rw [sum_filter]
    rw [sum_comm,← eq]
    apply sum_congr rfl
    intro i hi
    simp_rw [G.adj_comm _ i,← sum_filter,sum_const,smul_eq_mul]
    change (H.filter (G.Adj i)).card * _ = _
    rw [one i hi,one_mul]
  have pos : 0 < (H.filter (G.Adj x)).card := by rw [one x hx]; decide
  obtain ⟨h,hh⟩ := card_pos.mp pos
  obtain ⟨hm,xh⟩ := mem_filter.mp hh
  have lower := sum_le_sum (s := H.erase h) fun i hi =>
    show 1 ≤ m i by have := col i (mem_erase.mp hi).2; unfold m; omega
  rw [sum_const,smul_eq_mul,card_erase_of_mem hm,three] at lower
  have z := sum_erase_add _ m hm
  have xh' : 6-q x ≤ m h := single_le_sum (f := fun i => 6-q i) (fun _ _ => Nat.zero_le _)
    (mem_filter.mpr ⟨hx,xh.symm⟩)
  omega

/- Once the center has six forced neighbors, each remaining vertex sees
at least one leaf. Count incidences between the leaves and the remainder. -/
set_option maxHeartbeats 24000000 in
lemma trioFan (G : SimpleGraph (Fin 25)) (W H Z T R : Finset (Fin 25)) (v : (Fin 25))
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (hw : H ⊆ W) (zs : Z ⊆ W \ H) (ts : T ⊆ W \ H)
    (dis : Disjoint Z T) (rs : R = (W \ H) \ (Z ∪ T))
    (zero : ∀ z ∈ Z, (H.filter (G.Adj z)).card=0)
    (touch : ∀ t ∈ T, (H.filter (G.Adj t)).card=3) (four : ∀ t ∈ T, (W.filter (G.Adj t)).card=4)
    (vz : v ∈ Z) (star : ∀ u ∈ Z.erase v, G.Adj v u) (vt : ∀ t ∈ T, G.Adj v t)
    (full : Z.card + T.card = 7) (limit : (W.filter (G.Adj v)).card ≤ 6) :
    let U := Z.erase v
    (W.filter (G.Adj v)).card = 6 ∧ (∀ x ∈ R, 1 ≤ (U.filter (G.Adj x)).card) ∧
    (∀ u ∈ U, (R.filter (G.Adj u)).card + 1 = (W.filter (G.Adj u)).card) ∧
    (∀ x ∈ R, (R.filter (G.Adj x)).card + (U.filter (G.Adj x)).card + (H.filter (G.Adj x)).card = (W.filter (G.Adj x)).card) ∧
    (∀ u ∈ U, (W \ H).filter (G.Adj u) = insert v (R.filter (G.Adj u))) := by
  intro U
  have vw := (mem_sdiff.mp (zs vz)).1
  have us : U ⊆ Z := erase_subset _ _
  have rl : R ⊆ W \ H := by rw [rs]; exact sdiff_subset
  have rZ : Disjoint R Z := disjoint_left.mpr fun x hx xz => by
    rw [rs] at hx
    exact (mem_sdiff.mp hx).2 (mem_union_left _ xz)
  have rv : v ∉ R := fun h => disjoint_left.mp rZ h vz
  have cover : U ∪ T = W.filter (G.Adj v) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      rcases mem_union.mp hi with u|t
      · exact mem_filter.mpr ⟨(mem_sdiff.mp (zs (us u))).1,star i u⟩
      · exact mem_filter.mpr ⟨(mem_sdiff.mp (ts t)).1,vt i t⟩
    · rw [card_union_of_disjoint (Disjoint.mono_left us dis)]
      unfold U
      rw [card_erase_of_mem vz]
      have := card_pos.mpr (show Z.Nonempty from ⟨v,vz⟩)
      omega
  have value : (W.filter (G.Adj v)).card = 6 := by
    rw [← cover,card_union_of_disjoint (Disjoint.mono_left us dis)]
    unfold U
    rw [card_erase_of_mem vz]
    have := card_pos.mpr (show Z.Nonempty from ⟨v,vz⟩)
    omega
  have nv (x : (Fin 25)) (hx : x ∈ R) : ¬ G.Adj v x := by
    intro e
    have h : x ∈ U ∪ T := cover ▸ mem_filter.mpr ⟨(mem_sdiff.mp (rl hx)).1,e⟩
    rw [rs] at hx
    exact (mem_sdiff.mp hx).2 (mem_union.mpr ((mem_union.mp h).imp_left (fun hu => us hu)))
  have nt (x : (Fin 25)) (hx : x ∈ R) (t : (Fin 25)) (ht : t ∈ T) : ¬ G.Adj x t := by
    intro e
    have le : ((W \ H).filter (G.Adj t)).card ≤ 1 := by
      have eq : ((W \ H).filter (G.Adj t)).card + (H.filter (G.Adj t)).card = (W.filter (G.Adj t)).card := by
        simp only [card_filter]
        exact sum_sdiff hw
      rw [four t ht,touch t ht] at eq
      omega
    have same : x = v := card_le_one.mp le x (mem_filter.mpr ⟨rl hx,e.symm⟩)
      v (mem_filter.mpr ⟨zs vz,(vt t ht).symm⟩)
    exact rv (same ▸ hx)
  have meet (x : (Fin 25)) (hx : x ∈ R) : 1 ≤ (U.filter (G.Adj x)).card := by
    obtain ⟨y,yw,vy,xy⟩ := common v vw x (mem_sdiff.mp (rl hx)).1 (fun e => rv (e ▸ hx)) (nv x hx)
    have hy : y ∈ U ∪ T := cover ▸ mem_filter.mpr ⟨yw,vy⟩
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(mem_union.mp hy).resolve_right (fun h => nt x hx y h xy),xy⟩⟩
  have leaves (u : (Fin 25)) (hu : u ∈ U) :
      (W \ H).filter (G.Adj u) = insert v (R.filter (G.Adj u)) := by
    ext y
    constructor
    · intro hy
      obtain ⟨yl,uy⟩ := mem_filter.mp hy
      by_cases eq : y=v
      · exact mem_insert.mpr (Or.inl eq)
      have no : y ∉ Z ∪ T := fun h => by
        have e : G.Adj v y := (mem_union.mp h).elim
          (fun z => star y (mem_erase.mpr ⟨eq,z⟩)) (vt y)
        exact tri _ (is3Clique_triple_iff.mpr ⟨star u hu,e,uy⟩)
      rw [rs]
      exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨yl,no⟩,uy⟩))
    · intro hy
      rcases mem_insert.mp hy with rfl|h
      · exact mem_filter.mpr ⟨zs vz,(star u hu).symm⟩
      · exact mem_filter.mpr ⟨rl (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have eq (i : (Fin 25)) : ((W \ H).filter (G.Adj i)).card + (H.filter (G.Adj i)).card = (W.filter (G.Adj i)).card := by
    simp only [card_filter]
    exact sum_sdiff hw
  refine ⟨value,meet,?_,?_,leaves⟩
  · intro u hu
    have b := eq u
    rw [zero u (us hu),add_zero] at b
    rw [leaves u hu,card_insert_of_notMem (fun h => rv (mem_filter.mp h).1)] at b
    exact b
  · intro x hx
    have b : (W \ H).filter (G.Adj x) = (R ∪ U).filter (G.Adj x) := by
      ext y
      constructor
      · intro hy
        obtain ⟨yl,xy⟩ := mem_filter.mp hy
        refine mem_filter.mpr ⟨?_,xy⟩
        by_cases z : y ∈ Z
        · exact mem_union_right _ (mem_erase.mpr ⟨fun e => nv x hx (e ▸ xy.symm),z⟩)
        rw [rs]
        exact mem_union_left _ (mem_sdiff.mpr ⟨yl,fun h => (mem_union.mp h).elim z
          (fun t => nt x hx y t xy)⟩)
      · intro hy
        exact mem_filter.mpr ⟨union_subset rl (us.trans zs) (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
    rw [← addDN G R U (Disjoint.mono_right us rZ),← eq x]
    exact congrArg (fun t : Finset (Fin 25) => t.card + (H.filter (G.Adj x)).card) b.symm

/- The high incidence budget restricts a star to three cases. -/
set_option maxHeartbeats 24000000 in
lemma hubScalar (z t n s E F e p B : ℕ)
    (size : n+z+t=19) (sumK : s+3*t=21)
    (big : 4 ≤ z) (thin : z+t ≤ 7) (has : 1 ≤ t)
    (price : 15+3*E ≤ 2*(6*t+p)) (ds : E=e+2*t+F)
    (maxP : p ≤ 2*F) (rest : p+2*n ≤ 2*s+F)
    (gain : 6*(z-1) ≤ B+e) (budget : 2*B+E=57) (bot : 5 ≤ E) :
    e ≤ 1 ∧ ((z=4 ∧ t=2) ∨ (z=5 ∧ t=2) ∨ (z=4 ∧ t=3)) := by
  have h : 15+3*e+F ≤ 6*t+4*(s-n) := by omega
  have eb : 3*e+11 ≤ 2*(z+t) := by omega
  omega

set_option maxHeartbeats 24000000 in
lemma noHub (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (hw : H ⊆ W) (three : H.card = 3)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (full : ∀ h ∈ H, (W.filter (G.Adj h)).card = 7) (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (E B : ℕ) (bot : 5 ≤ E) (budget : 2*B+E=57)
    (charge : ∀ h ∈ H, 5+E ≤ 2 * ∑ i ∈ W.filter (G.Adj h), (6-(W.filter (G.Adj i)).card))
    (cap : ∀ A ⊆ W, (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) ≤ 21+B) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    L.card = 19 → (∀ i ∈ L, 4 ≤ q i) → (∀ i ∈ L, q i ≤ 6) →
    (∑ i ∈ L, k i) = 21 → (∑ i ∈ L, (6-q i)) = E →
    15+3*E ≤ 2*(∑ i ∈ L, k i*(6-q i)) →
    (∀ i ∈ L, (∑ j ∈ L.filter (G.Adj i), (q j-2*k j)) ≤ B) →
    ∀ i ∈ L, q i=4 → k i ≠ 3 := by
  intro L q k size lo hi sumK deficit price gain a al qa ka
  let Z := L.filter fun i => k i = 0
  let T := L.filter fun i => q i = 4 ∧ k i = 3
  let S := L.filter fun i => q i = 6 ∧ k i = 3
  let R := L \ (Z ∪ T)
  have kh (i : (Fin 25)) (_ : i ∈ L) : k i ≤ 3 := (card_filter_le H (G.Adj i)).trans three.le
  obtain ⟨_,big,bound⟩ := trioCount L q k E _ size price lo hi kh sumK deficit rfl
  change 4 ≤ Z.card at big
  have has : T.Nonempty := ⟨a,mem_filter.mpr ⟨al,qa,ka⟩⟩
  obtain ⟨v,vz,star,vt,allT,thin⟩ := trioStar G W H hw three tri common lo hi big bound has
  change Z.card + T.card ≤ 7 at thin
  change v ∈ Z at vz
  let U := Z.erase v
  have zs : Z ⊆ L := filter_subset _ _
  have ts : T ⊆ L := filter_subset _ _
  have us : U ⊆ Z := erase_subset _ _
  have rs : R ⊆ L := sdiff_subset
  have none (z : (Fin 25)) (hz : z ∈ Z) : k z = 0 := (mem_filter.mp hz).2
  have touch (t : (Fin 25)) (ht : t ∈ T) : k t = 3 := (mem_filter.mp ht).2.2
  have four (t : (Fin 25)) (ht : t ∈ T) : q t = 4 := (mem_filter.mp ht).2.1
  have dis : Disjoint Z T := disjoint_left.mpr fun i iz it => by
    have := none i iz
    have := touch i it
    omega
  have ur : Disjoint U R := disjoint_left.mpr fun x xu xr =>
    (mem_sdiff.mp xr).2 (mem_union_left _ (us xu))
  have pos (i : (Fin 25)) (h : i ∈ R) : 1 ≤ k i := by
    by_contra! no
    exact (mem_sdiff.mp h).2 (mem_union_left _ (mem_filter.mpr ⟨rs h,by omega⟩))
  have small (i : (Fin 25)) (h : i ∈ R) : k i ≤ 2 := by
    have := kh i (rs h)
    by_contra! no
    exact (mem_sdiff.mp h).2 (mem_union_right _ (allT i (rs h) (by change k i=3; omega)))
  have ub (i : (Fin 25)) (h : i ∈ R) : q i ≤ 6 := hi i (rs h)
  let e := ∑ i ∈ Z, (6-q i)
  let F := ∑ i ∈ R, (6-q i)
  let p := ∑ i ∈ R, k i*(6-q i)
  let s := ∑ i ∈ R, k i
  have parts (f : (Fin 25) → ℕ) :
      (∑ i ∈ R, f i) + ((∑ i ∈ Z, f i) + ∑ i ∈ T, f i) = ∑ i ∈ L, f i := by
    rw [← sum_union dis]
    exact sum_sdiff (union_subset zs ts)
  have n : R.card+Z.card+T.card=19 := by
    have z := parts (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one,size] at z
    omega
  have sk : s + 3*T.card = 21 := by
    have z := parts k
    rw [sum_eq_zero none,sum_congr (show T=T from rfl) touch,sum_const,smul_eq_mul,sumK] at z
    unfold s
    omega
  have ds : E=e+2*T.card+F := by
    have z := parts (fun i => 6-q i)
    rw [sum_congr (show T=T from rfl) (show ∀ i ∈ T, 6-q i=2 from fun i h => by rw [four i h]),
        sum_const,smul_eq_mul,deficit] at z
    unfold e F
    omega
  have pay : 15+3*E ≤ 2*(6*T.card+p) := by
    have z := parts (fun i => k i*(6-q i))
    rw [sum_eq_zero (show ∀ i ∈ Z, k i*(6-q i) = 0 from fun i h => by rw [none i h,zero_mul]),
        sum_congr (show T=T from rfl) (show ∀ i ∈ T, k i*(6-q i)=6 from fun i h => by
          rw [four i h,touch i h]),sum_const,smul_eq_mul] at z
    unfold p
    omega
  have upper : p ≤ 2*F := by
    unfold p F
    rw [mul_sum]
    exact sum_le_sum fun i h => Nat.mul_le_mul_right _ (small i h)
  have rest : p+2*R.card ≤ 2*s+F := by
    have b := sum_le_sum (s := R) fun i h =>
      show k i*(6-q i)+2 ≤ 2*k i+(6-q i) by
        have := pos i h
        have := small i h
        have := lo i (rs h)
        rcases (show k i=1 ∨ k i=2 by omega) with eq|eq <;> rw [eq] <;> omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at b
    unfold p s F
    omega
  have un : U.card+1=Z.card := by unfold U; rw [card_erase_of_mem vz]; omega
  have um : (∑ i ∈ U, q i) + e + q v = 6*Z.card := by
    have z := sum_congr (show Z=Z from rfl) fun i hi' =>
      show q i+(6-q i)=6 by have := hi i (zs hi'); omega
    rw [sum_add_distrib,sum_const,smul_eq_mul] at z
    have b := sum_erase_add Z (fun i => q i) vz
    unfold U e
    omega
  have limit := hi v (zs vz)
  have cheap : 6*(Z.card-1) ≤ B+e := by
    have sub : U ⊆ L.filter (G.Adj v) := fun x hx => mem_filter.mpr ⟨zs (us hx),star x hx⟩
    have z := (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => Nat.zero_le (q i-2*k i))).trans
      (gain v (zs vz))
    rw [sum_congr (show U=U from rfl) (show ∀ i ∈ U, q i-2*k i=q i from
      fun i h => by rw [none i (us h)]; simp)] at z
    change (∑ i ∈ U, q i) ≤ B at z
    omega
  obtain ⟨eb,cases⟩ := hubScalar Z.card T.card R.card s E F e p B n sk big thin
    (card_pos.mpr has) pay ds upper rest cheap budget bot
  have col := trioColumn G W H Z T R q three ts rfl free none touch four E charge
  have rich : Z.card+T.card=7 := by
    rcases cases with ⟨z,t⟩|c
    · exfalso
      apply noTwo G H R q k three (by omega) pos small (fun _ _ => rfl) (by unfold s at sk; omega)
      intro h hh
      have a := col h hh
      change 1+F ≤ _
      omega
    · omega
  obtain ⟨six,meet,links,other,leaves⟩ :=
    trioFan G W H Z T R v tri common hw zs ts dis rfl none touch four vz star vt rich limit
  change q v=6 at six
  have ind (i : (Fin 25)) (ix : i ∈ U) (j : (Fin 25)) (jx : j ∈ U) (ij : G.Adj i j) : False :=
    tri _ (is3Clique_triple_iff.mpr ⟨star i ix,star j jx,ij⟩)
  by_cases five : Z.card = 5
  · have mass : ∑ u ∈ U, q u = 24-e := by omega
    have fee (x : (Fin 25)) (hx : x ∈ R) (one : k x=1) : 3+3*e+2*(6-q x) ≤ F := by
      have z := sum_le_sum (s := R) fun i h =>
        show k i*(6-q i) + (if i=x then 6-q i else 0) ≤ 2*(6-q i) by
          split
          next eq => rw [eq,one]; omega
          next => rw [add_zero]; exact Nat.mul_le_mul_right _ (small i h)
      rw [sum_add_distrib,← mul_sum,sum_ite_eq' R x (fun i => 6-q i),if_pos hx] at z
      change p+(6-q x) ≤ 2*F at z
      omega
    have boundU : ∑ x ∈ R, (U.filter (G.Adj x)).card ≤ 20 := by
      rw [swapDN]
      have z := sum_congr (show U=U from rfl) links
      rw [sum_add_distrib,sum_const,smul_eq_mul] at z
      change (∑ u ∈ U, (R.filter (G.Adj u)).card) + U.card*1 = ∑ u ∈ U, q u at z
      omega
    exact noFive G W H R U q k e F B hw (us.trans zs) rs ur three (by omega) full free
      (fun i h => none i (us h)) ind (fun _ _ => rfl) (fun _ _ => rfl) ub meet
      (by unfold s at sk; omega) pos eb (by omega) mass fee cap boundU
  have fourZ : Z.card=4 := by omega
  have threeT : T.card=3 := by omega
  have allOne (x : (Fin 25)) (hx : x ∈ R) : k x=1 := by
    have z := sum_le_sum (s := R.erase x) fun y hy => pos y (mem_erase.mp hy).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx] at z
    have sum := sum_erase_add _ k hx
    have := pos x hx
    unfold s at sk
    omega
  have exactP : p = F := sum_congr rfl fun x h => by rw [allOne x h,one_mul]
  have enough (u : (Fin 25)) (hu : u ∈ U) (qu : q u=6) :
      26 ≤ B + ∑ i ∈ R.filter (G.Adj u), (6-q i) := by
    have z := gain u (zs (us hu))
    have out : v ∉ R.filter (G.Adj u) := fun h =>
      (mem_sdiff.mp (show v ∈ R from (mem_filter.mp h).1)).2 (mem_union_left _ vz)
    rw [leaves u hu,sum_insert out,six,none v vz] at z
    have b := sum_congr (show R.filter (G.Adj u) = R.filter (G.Adj u) from rfl) fun i h =>
      show (q i-2*k i)+(6-q i)=4 by
        have := ub i (mem_filter.mp h).1
        have := lo i (rs (mem_filter.mp h).1)
        rw [allOne i (mem_filter.mp h).1]
        omega
    have link : (R.filter (G.Adj u)).card + 1 = q u := links u hu
    rw [sum_add_distrib,sum_const,smul_eq_mul] at b
    omega
  have ez : e=0 := by
    by_contra! no
    obtain ⟨u,hu,qu⟩ : ∃ u ∈ U, q u=6 := by
      by_contra! all
      have z := sum_le_sum (s := U) fun u hu =>
        show q u ≤ 5 by have := hi u (zs (us hu)); have := all u hu; omega
      rw [sum_const,smul_eq_mul] at z
      omega
    have z := enough u hu qu
    have smallSum : (∑ i ∈ R.filter (G.Adj u), (6-q i)) ≤ F :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => Nat.zero_le _)
    omega
  have ok (u : (Fin 25)) (hu : u ∈ U) : q u=6 := by
    have z : 6-q u ≤ e := single_le_sum (f := fun i => 6-q i) (fun _ _ => Nat.zero_le _) (us hu)
    have := hi u (zs (us hu))
    omega
  have rangeF : F=1 ∨ F=3 := by omega
  have lb := trioOneDeficit G H R q three allOne F rangeF rfl (by
    intro h hh
    have := col h hh
    omega)
  exact noTwelve G W H R U q tri hw (us.trans zs) rs ur three (by omega) (by omega)
    full free (fun u hu => none u (us hu)) ind allOne (fun _ _ => rfl) lb ub meet links
    (fun x hx => by have z := other x hx; rw [show (H.filter (G.Adj x)).card=1 from allOne x hx] at z; exact z)
    (by change (∑ u ∈ U, q u)=18; omega) ok B F (by omega) rangeF rfl
    (fun u hu => enough u hu (ok u hu)) cap

/- Necessary patterns in the case of three independent high vertices. -/
set_option maxHeartbeats 24000000 in
lemma trioProfile (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (minimum : ∀ i ∈ W, 4 ≤ (W.filter (G.Adj i)).card)
    (cap : ∀ i ∈ W, (W.filter (G.Adj i)).card ≤ 7)
    (score : ∀ i ∈ W, (W.filter (G.Adj i)).card = 7 →
      56 + 2 * (∑ j ∈ W.filter (G.Adj i), (W.filter (G.Adj j)).card) ≤
      ∑ j ∈ W, (W.filter (G.Adj j)).card)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    H.card = 3 → (∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) →
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let E := ∑ i ∈ L, (6-q i)
    let F := (L.filter fun i => q i=5 ∧ k i=2).card
    let K := (L.filter fun i => q i=6 ∧ k i=2).card
    let T := (L.filter fun i => k i=3).card
    (∑ i ∈ W, q i) + E = 135 ∧
    (∀ i ∈ L, (q i = 4 ∧ k i = 2) ∨ (q i = 5 ∧ 2 ≤ k i ∧ k i ≤ 3) ∨
      (q i = 6 ∧ k i ≤ 2)) ∧
    2*T + E = 15 ∧
    (∀ h ∈ H, 2 * (∑ i ∈ W.filter (G.Adj h), (6-q i)) = 5+E) ∧
    ((E=5 ∧ K ≤ 2) ∨ (E=7 ∧ 5*F+14*K ≤ 21) ∨
      (E=9 ∧ F+3*K ≤ 3) ∨ (E=11 ∧ F ≤ 1 ∧ K=0) ∨ (E=13 ∧ F=0 ∧ K=0)) := by
  intro H three free
  let q (i : (Fin 25)) := (W.filter (G.Adj i)).card
  let L := W \ H
  let f (i : (Fin 25)) := 7-q i
  let k (i : (Fin 25)) := (H.filter (G.Adj i)).card
  let r (i : (Fin 25)) := (L.filter (G.Adj i)).card
  let D := ∑ i ∈ L, f i
  let P := ∑ i ∈ L, k i * f i
  have sub : H ⊆ W := filter_subset _ _
  have sizes : L.card + H.card = 22 := (card_sdiff_add_card_eq_card sub).trans size
  have full (i : (Fin 25)) (hi : i ∈ H) : q i = 7 := (mem_filter.mp hi).2
  have low (i : (Fin 25)) (hi : i ∈ L) : q i ≤ 6 := by
    obtain ⟨hw,h⟩ := mem_sdiff.mp hi
    have ne : q i ≠ 7 := fun h' => h (mem_filter.mpr ⟨hw,h'⟩)
    have ub : q i ≤ 7 := cap i hw
    omega
  have deg (i : (Fin 25)) : r i + k i = q i := by
    simp only [r,k,q,L,card_filter]
    exact sum_sdiff sub
  have floor : L.card ≤ D := by
    have t := sum_le_sum (s := L) fun i hi => show 1 ≤ f i by
      have := low i hi
      unfold f
      omega
    simpa only [sum_const,smul_eq_mul,mul_one] using t
  have ids (U : Finset (Fin 25)) (us : U ⊆ W) :
      (∑ i ∈ U, q i) + (∑ i ∈ U, f i) = U.card*7 := by
    rw [← sum_add_distrib]
    have t := sum_congr (show U = U from rfl) fun i hi =>
      show q i + f i = 7 from Nat.add_sub_of_le (cap i (us hi))
    rw [t,sum_const,smul_eq_mul]
  have whole : (∑ i ∈ W, q i) + D = 154 := by
    have a := ids W (Subset.rfl)
    have b : ∑ i ∈ H, f i = 0 := sum_eq_zero fun i hi => by simp [f,full i hi]
    have z : D = ∑ i ∈ W, f i := by
      have t := sum_sdiff sub (f := f)
      rw [b,add_zero] at t
      exact t
    rw [z,a,size]
  have charge (i : (Fin 25)) (hi : i ∈ H) :
      D ≤ 2 * ∑ j ∈ W.filter (G.Adj i), f j := by
    have a := ids (W.filter (G.Adj i)) (filter_subset _ _)
    have b := score i (sub hi) (full i hi)
    change 56 + 2 * (∑ j ∈ W.filter (G.Adj i), q j) ≤ ∑ j ∈ W, q j at b
    rw [show (W.filter (G.Adj i)).card = 7 from full i hi] at a
    omega
  have exchange : (∑ i ∈ H, ∑ j ∈ W.filter (G.Adj i), f j) = P := by
    have z : ∑ j ∈ H, k j * f j = 0 := sum_eq_zero fun j hj => by simp [f,full j hj]
    have eq : P = ∑ j ∈ W, k j * f j := by
      have t := sum_sdiff sub (f := fun j => k j * f j)
      rw [z,add_zero] at t
      exact t
    rw [eq]
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [G.adj_comm _ j, ← sum_filter, sum_const, smul_eq_mul]
    rfl
  have lower := sum_le_sum charge
  rw [sum_const,smul_eq_mul,← mul_sum,exchange] at lower
  have kh (i : (Fin 25)) (_ : i ∈ L) : k i ≤ H.card := card_filter_le _ _
  have cross : (∑ i ∈ L, k i) = 7*H.card := by
    have z : (∑ i ∈ H, (H.filter (G.Adj i)).card) = 0 :=
      sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
    have u := countInside G W H sub
    change (∑ i ∈ L, k i) + _ = ∑ i ∈ H, q i at u
    rw [z,add_zero,sum_congr (show H = H from rfl) full,sum_const,smul_eq_mul,mul_comm] at u
    exact u
  let gain := fun i => ∑ j ∈ L.filter (G.Adj i), (q j - 2*k j)
  have balance : (∑ i ∈ L, r i * (q i-2*k i)) = ∑ i ∈ L, gain i := by
    unfold gain
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [G.adj_comm _ j,← sum_filter,sum_const,smul_eq_mul]
    rfl
  have little (i : (Fin 25)) (hi : i ∈ L) : 14 * H.card + 2*gain i + D ≤ 119 := by
    have u : 14 * H.card + 2*gain i + 34 < ∑ j ∈ W, q j :=
      move G W H (L.filter (G.Adj i)) sub (filter_subset _ _) full free
        (fun x hx y hy e => tri _ (is3Clique_triple_iff.mpr
          ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2,e⟩)) hard
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < L.card by omega)
  have smallGain := little i hi
  let B := (119-14*H.card-D)/2
  have lim (j : (Fin 25)) (hj : j ∈ L) : gain j ≤ B := by
    have := little j hj
    unfold B
    omega
  have hiB : 14*H.card+2*B+D ≤ 119 := by unfold B; omega
  have loB : 118 ≤ 14*H.card+2*B+D := by unfold B; omega
  have reach (i : (Fin 25)) (hi : i ∈ L) : gain i + 2*min 2 (3-k i) ≤ 6*r i :=
    reliefThree G W H sub three free common low i hi
  obtain ⟨m,hm⟩ := twice G W
  change (∑ i ∈ W, q i) = 2*m at hm
  rw [three] at lower cross hiB loB
  have n : L.card = 19 := by omega
  let E := ∑ i ∈ L, (6-q i)
  let C := ∑ i ∈ L, k i*(6-q i)
  have botdef (i : (Fin 25)) (hi : i ∈ L) : f i = 1+(6-q i) := by
    have := low i hi
    unfold f
    omega
  have de : D = 19+E := by
    unfold D E
    rw [sum_congr (show L=L from rfl) botdef,sum_add_distrib,sum_const,smul_eq_mul,n,mul_one]
  have cp : P = 21+C := by
    have z := sum_congr (show L=L from rfl) fun i hi =>
      show k i*f i = k i + k i*(6-q i) by rw [botdef i hi,Nat.mul_add,mul_one]
    rw [sum_add_distrib,cross] at z
    exact z
  have bet : 2*B+E=57 := by omega
  have pay : 15+3*E ≤ 2*C := by omega
  have lb (i : (Fin 25)) (h : i ∈ L) : 4 ≤ q i := minimum i (mem_sdiff.mp h).1
  have kc (i : (Fin 25)) (h : i ∈ L) : k i ≤ 3 := (kh i h).trans three.le
  have bot := (trioCount L q k E C n pay lb low kc cross rfl rfl).1
  have ch (h : (Fin 25)) (hh : h ∈ H) :
      (∑ i ∈ W.filter (G.Adj h), f i) = 7 + ∑ i ∈ W.filter (G.Adj h), (6-q i) := by
    have t := sum_congr (show W.filter (G.Adj h)=W.filter (G.Adj h) from rfl) fun i hi =>
      botdef i (mem_sdiff.mpr ⟨(mem_filter.mp hi).1,
        fun ih => free h hh i ih (mem_filter.mp hi).2⟩)
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,
        show (W.filter (G.Adj h)).card=7 from full h hh] at t
    exact t
  have ch' (h : (Fin 25)) (hh : h ∈ H) :
      5+E ≤ 2*(∑ i ∈ W.filter (G.Adj h), (6-q i)) := by
    have a := charge h hh
    rw [ch h hh] at a
    omega
  have cutlim (A : Finset (Fin 25)) (asub : A ⊆ W) : (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) ≤ 21+B := by
    let c : (Fin 25) → Bool := fun x => decide (x ∈ A)
    have a : 34 < ∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0 :=
      lt_of_not_ge fun h => hard ⟨c,h⟩
    have b := OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.cut G W A asub
    change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) +
      2*(∑ j ∈ W \ A, (A.filter (G.Adj j)).card) = ∑ i ∈ W, q i at b
    omega
  have absent := noHub G W H sub three tri common full free E B bot bet ch' cutlim n lb low cross rfl pay lim
  obtain ⟨_,eq,types,rows⟩ := trioBudget L q k r gain E C B n bot bet pay lb low deg kc cross
    rfl rfl balance lim reach absent
  let T := (L.filter fun i => k i=3).card
  have td : 2*T + E = 15 := by
    have z := sum_congr (show L=L from rfl) fun i h =>
      show k i*(6-q i) = 2*(6-q i)+(if k i=3 then 1 else 0) by
        have ty := types i h
        have := kc i h
        rcases ty with h1|h2|h3
        · rw [h1.2]; simp
        · rcases (show k i=2 ∨ k i=3 by omega) with u|u <;> rw [h2.1,u] <;> decide
        · rw [h3.1,if_neg (show k i ≠ 3 by omega)]
          simp
    rw [sum_add_distrib,← mul_sum,← card_filter] at z
    change C = 2*E + T at z
    omega
  have bycol (h : (Fin 25)) (hh : h ∈ H) : 2*(∑ i ∈ W.filter (G.Adj h), (6-q i)) = 5+E := by
    let f' (j : (Fin 25)) := ∑ i ∈ W.filter (G.Adj j), f i
    have z := sum_le_sum (s := H.erase h) fun j hj => charge j (mem_erase.mp hj).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem hh,three,← mul_sum] at z
    have t := sum_erase_add H f' hh
    unfold f' at t
    rw [exchange,ch h hh] at t
    have := ch' h hh
    omega
  change (∑ i ∈ W, q i) + E = 135 ∧ _
  refine ⟨by omega,?_,td,bycol,rows⟩
  intro i h
  have ty := types i h
  have := kc i h
  change (q i=4 ∧ k i=2) ∨ (q i=5 ∧ 2 ≤ k i ∧ k i ≤ 3) ∨ (q i=6 ∧ k i ≤ 2)
  omega

/- The charge in each column forces even incidence of type (5,2).
In particular there cannot be a unique low vertex of this type. -/
set_option maxHeartbeats 24000000 in
lemma tripleRows (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (three : H.card=3)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let E := ∑ i ∈ L, (6-q i)
    let F := (L.filter fun i => q i=5 ∧ k i=2).card
    let K := (L.filter fun i => q i=6 ∧ k i=2).card
    let T := (L.filter fun i => k i=3).card
    let D := (L.filter fun i => q i=4).card
    (∀ i ∈ L, (q i=4 ∧ k i=2) ∨ (q i=5 ∧ 2 ≤ k i ∧ k i ≤ 3) ∨
      (q i=6 ∧ k i ≤ 2)) →
    2*T+E=15 →
    (∀ h ∈ H, 2*(∑ i ∈ W.filter (G.Adj h), (6-q i)) = 5+E) →
    ((E=5 ∧ K ≤ 2) ∨ (E=7 ∧ 5*F+14*K ≤ 21) ∨
      (E=9 ∧ F+3*K ≤ 3) ∨ (E=11 ∧ F ≤ 1 ∧ K=0) ∨ (E=13 ∧ F=0 ∧ K=0)) →
    ((E=5 ∧ T=5 ∧ D=0 ∧ F=0 ∧ K ≤ 2) ∨
     (E=7 ∧ T=4 ∧ D=0 ∧ F=3 ∧ K=0) ∨
     (E=9 ∧ T=3 ∧ D=3 ∧ F=0 ∧ K ≤ 1) ∨
     (E=9 ∧ T=3 ∧ D=2 ∧ F=2 ∧ K=0) ∨
     (E=13 ∧ T=1 ∧ D=6 ∧ F=0 ∧ K=0)) := by
  intro L q k E F K T D types et col cases
  let Y := L.filter fun i => q i=5 ∧ k i=2
  let J := L.filter fun i => k i=3
  have eq (A : Finset (Fin 25)) (sub : A ⊆ L) :
      (∑ i ∈ A, (6-q i)) = 2*(A.filter fun i => q i=4).card +
        (A.filter fun i => q i=5 ∧ k i=2).card + (A.filter fun i => k i=3).card := by
    simp only [card_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := types i (sub hi)
    split_ifs <;> omega
  have sum : E=2*D+F+T := eq L Subset.rfl
  have ne : F ≠ 1 := by
    intro single
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Y.card by change 0 < F; omega)
    obtain ⟨xl,qx,kx⟩ := mem_filter.mp hx
    obtain ⟨h,hm⟩ := card_pos.mp (show 0 < (H.filter (G.Adj x)).card by change 0 < k x; omega)
    obtain ⟨hh,xh⟩ := mem_filter.mp hm
    let A := W.filter (G.Adj h)
    have sub : A ⊆ L := fun i hi => mem_sdiff.mpr
      ⟨(mem_filter.mp hi).1,fun ih => free h hh i ih (mem_filter.mp hi).2⟩
    have f : (A.filter fun i => q i=5 ∧ k i=2).card=1 := by
      have le : A.filter (fun i => q i=5 ∧ k i=2) ⊆ Y := filter_subset_filter _ sub
      have hi := card_le_card le
      have p : 0 < (A.filter fun i => q i=5 ∧ k i=2).card := card_pos.mpr
        ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp xl).1,xh.symm⟩,qx,kx⟩⟩
      change Y.card=1 at single
      omega
    have j : A.filter (fun i => k i=3) = J := by
      refine Subset.antisymm (filter_subset_filter _ sub) ?_
      intro i hi
      obtain ⟨il,ki⟩ := mem_filter.mp hi
      have allH : H.filter (G.Adj i) = H := eq_of_subset_of_card_le (filter_subset _ _)
        (by change H.card ≤ k i; omega)
      have adj := (mem_filter.mp (show h ∈ H.filter (G.Adj i) by rw [allH]; exact hh)).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp il).1,adj.symm⟩,ki⟩
    have c : 2*(∑ i ∈ A, (6-q i))=5+E := col h hh
    rw [eq A sub,f,j] at c
    have jt : J.card = T := rfl
    omega
  rcases cases with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · left
    omega
  · right; left
    have z : F=3 := by
      have : 0 ≤ D := Nat.zero_le _
      by_cases t : F ≤ 1
      · have : F=0 := by omega
        omega
      by_cases u : D=0 <;> omega
    omega
  · right; right
    by_cases t : F=0
    · left; omega
    · right; left; omega
  · have : F=0 := by omega
    omega
  · right; right; right; right
    omega

/- Necessary patterns in the case of three independent high vertices. -/
set_option maxHeartbeats 24000000 in
lemma trioFinal (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (minimum : ∀ i ∈ W, 4 ≤ (W.filter (G.Adj i)).card)
    (cap : ∀ i ∈ W, (W.filter (G.Adj i)).card ≤ 7)
    (score : ∀ i ∈ W, (W.filter (G.Adj i)).card = 7 →
      56 + 2 * (∑ j ∈ W.filter (G.Adj i), (W.filter (G.Adj j)).card) ≤
      ∑ j ∈ W, (W.filter (G.Adj j)).card)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    H.card = 3 → (∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) →
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let E := ∑ i ∈ L, (6-q i)
    let F := (L.filter fun i => q i=5 ∧ k i=2).card
    let K := (L.filter fun i => q i=6 ∧ k i=2).card
    let T := (L.filter fun i => k i=3).card
    let D := (L.filter fun i => q i=4).card
    (∑ i ∈ W, q i) + E = 135 ∧
    (∀ i ∈ L, (q i = 4 ∧ k i = 2) ∨ (q i = 5 ∧ 2 ≤ k i ∧ k i ≤ 3) ∨
      (q i = 6 ∧ k i ≤ 2)) ∧
    2*T + E = 15 ∧
    (∀ h ∈ H, 2 * (∑ i ∈ W.filter (G.Adj h), (6-q i)) = 5+E) ∧
    ((E=5 ∧ T=5 ∧ D=0 ∧ F=0 ∧ K ≤ 2) ∨
     (E=7 ∧ T=4 ∧ D=0 ∧ F=3 ∧ K=0) ∨
     (E=9 ∧ T=3 ∧ D=3 ∧ F=0 ∧ K ≤ 1) ∨
     (E=9 ∧ T=3 ∧ D=2 ∧ F=2 ∧ K=0) ∨
     (E=13 ∧ T=1 ∧ D=6 ∧ F=0 ∧ K=0)) := by
  intro H three free
  obtain ⟨total,types,et,col,rows⟩ := trioProfile G W size tri common minimum cap score hard three free
  exact ⟨total,types,et,col,tripleRows G W H three free types et col rows⟩

/- A pair of nonadjacent vertices that dominates the zero set. -/
set_option maxHeartbeats 24000000 in
lemma pairBound (G : SimpleGraph (Fin 25)) (Z : Finset (Fin 25)) (B : ℕ) (tri : G.CliqueFree 3)
    (test : ∀ A ⊆ Z, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      ∀ w ∈ Z, w ∉ A → 6*A.card+6 ≤ B+2*(A.filter (G.Adj w)).card)
    (x y : (Fin 25)) (hx : x ∈ Z) (hy : y ∈ Z) (ne : x ≠ y) (no : ¬ G.Adj x y)
    (dom : ∀ i ∈ Z, i ≠ x → i ≠ y → G.Adj x i ∨ G.Adj y i) :
    3*Z.card ≤ B ∧ (Z.card=8 → B≤26 → 3 ≤ (Z.filter (G.Adj x)).card ∧ 3 ≤ (Z.filter (G.Adj y)).card) := by
  let A := Z.filter (G.Adj x)
  let C := Z.filter (G.Adj y)
  have ac : A ∪ C = (Z.erase x).erase y := by
    ext i
    simp only [A,C,mem_union,mem_filter,mem_erase]
    constructor
    · rintro (⟨h,e⟩|⟨h,e⟩)
      · exact ⟨fun t => no (t ▸ e),e.ne',h⟩
      · exact ⟨e.ne',fun t => no (t ▸ e.symm),h⟩
    · rintro ⟨iy,ix,h⟩
      exact (dom i h ix iy).imp (fun v => ⟨h,v⟩) (fun v => ⟨h,v⟩)
  have a := card_union_add_card_inter A C
  rw [ac,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),card_erase_of_mem hx] at a
  have two := card_pos.mpr (show (Z.erase x).Nonempty from ⟨y,mem_erase.mpr ⟨ne.symm,hy⟩⟩)
  rw [card_erase_of_mem hx] at two
  have cost (i j : (Fin 25)) (hj : j ∈ Z) (ij : ¬ G.Adj i j) :
      6*(Z.filter (G.Adj i)).card + 6 ≤
      B + 2*((Z.filter (G.Adj i)) ∩ (Z.filter (G.Adj j))).card := by
    have t := test (Z.filter (G.Adj i)) (filter_subset _ _)
      (fun u hu v hv uv => tri _ (is3Clique_triple_iff.mpr
        ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2,uv⟩)) j hj (fun h => ij (mem_filter.mp h).2)
    have e : (Z.filter (G.Adj i)).filter (G.Adj j) =
        Z.filter (G.Adj i) ∩ Z.filter (G.Adj j) := by
      ext u
      simp only [mem_inter,mem_filter]
      tauto
    rwa [e] at t
  have u : 6*A.card+6 ≤ B+2*(A ∩ C).card := cost x y hy no
  have v : 6*C.card+6 ≤ B+2*(C ∩ A).card := cost y x hx (fun e => no e.symm)
  rw [inter_comm C A] at v
  change 3*Z.card ≤ B ∧ (Z.card=8 → B≤26 → 3 ≤ A.card ∧ 3 ≤ C.card)
  omega

/- Local switching and a whole-set cut force even degrees. -/
set_option maxHeartbeats 24000000 in
lemma zeroEven (G : SimpleGraph (Fin 25)) (Z S : Finset (Fin 25)) (B : ℕ) (tri : G.CliqueFree 3)
    (test : ∀ A ⊆ Z, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      ∀ w ∈ Z, w ∉ A → 6*A.card+6 ≤ B+2*(A.filter (G.Adj w)).card)
    (budget : ∀ i ∈ Z, 6*(Z.filter (G.Adj i)).card + 4*(S.filter (G.Adj i)).card ≤ B)
    (whole : 6*Z.card ≤ B + ∑ i ∈ Z, (Z.filter (G.Adj i)).card)
    (cases : (B=22 ∧ Z.card=6 ∧ 28 ≤ ∑ i ∈ Z, ((Z.filter (G.Adj i)).card + (S.filter (G.Adj i)).card)) ∨
      (B=24 ∧ (Z.card=7 ∨ Z.card=8) ∧ 3*Z.card+12 ≤ ∑ i ∈ Z, ((Z.filter (G.Adj i)).card + (S.filter (G.Adj i)).card))) :
    False := by
  let d := fun i => (Z.filter (G.Adj i)).card
  let s := fun i => (S.filter (G.Adj i)).card
  have upper := sum_le_sum budget
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul] at upper
  simp only [sum_add_distrib] at cases
  have lim : B=24 ∧ (Z.card=7 ∨ Z.card=8) ∧ (∑ i ∈ Z, d i)+24=6*Z.card ∧
      6*(∑ i ∈ Z, d i)+4*(∑ i ∈ Z, s i) = Z.card*B := by
    unfold d s
    rcases cases with ⟨h,n,u⟩|⟨h,n,u⟩ <;> rw [h] at upper ⊢ <;> omega
  obtain ⟨b,n,tot,tight⟩ := lim
  have even (i : (Fin 25)) (hi : i ∈ Z) : d i ≤ 2 ∨ d i = 4 := by
    have q := sum_le_sum (s := Z.erase i) fun j hj => budget j (mem_erase.mp hj).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem hi,b] at q
    have t := sum_erase_add Z (fun j => 6*d j+4*s j) hi
    rw [sum_add_distrib (s := Z),← mul_sum,← mul_sum,tight,b] at t
    have w : 6*d i+4*s i ≤ B := budget i hi
    change (∑ j ∈ Z.erase i, (6*d j+4*s j)) ≤ _ at q
    omega
  obtain ⟨x,hx,large⟩ : ∃ x ∈ Z, 2 < d x := by
    by_contra! h
    have k := sum_le_sum h
    rw [sum_const,smul_eq_mul] at k
    omega
  let A := Z.filter (G.Adj x)
  have four : A.card = 4 := (even x hx).resolve_left (by omega)
  have sub : A ⊆ Z := filter_subset _ _
  have ind (i : (Fin 25)) (hi : i ∈ A) (j : (Fin 25)) (hj : j ∈ A) (ij : G.Adj i j) : False :=
    tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ij⟩)
  have high (i : (Fin 25)) (hi : i ∈ Z \ A) : 4 ≤ d i ∧ 3 ≤ (A.filter (G.Adj i)).card := by
    obtain ⟨iz,ia⟩ := mem_sdiff.mp hi
    have t := test A sub ind i iz ia
    rw [four] at t
    have le : (A.filter (G.Adj i)).card ≤ d i := card_le_card (filter_subset_filter _ sub)
    have := even i iz
    omega
  have out := sum_le_sum (s := Z \ A) fun i hi => (high i hi).1
  have into := sum_le_sum (s := Z \ A) fun i hi => (high i hi).2
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,four] at out into
  have z : ∑ i ∈ A, (A.filter (G.Adj i)).card = 0 :=
    sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (ind i hi))
  have e := countInside G Z A sub
  rw [z,add_zero] at e
  change (∑ i ∈ Z \ A, (A.filter (G.Adj i)).card) = ∑ i ∈ A, d i at e
  have := sum_sdiff sub (f := d)
  omega

/- The top row splits into two independent halves. -/
set_option maxHeartbeats 24000000 in
lemma zeroTop (G : SimpleGraph (Fin 25)) (Z S : Finset (Fin 25)) (tri : G.CliqueFree 3)
    (n : Z.card=8)
    (test : ∀ A ⊆ Z, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      ∀ w ∈ Z, w ∉ A → 6*A.card+6 ≤ 26+2*(A.filter (G.Adj w)).card)
    (budget : ∀ i ∈ Z, 6*(Z.filter (G.Adj i)).card + 4*(S.filter (G.Adj i)).card ≤ 26)
    (whole : 6*Z.card ≤ 26 + ∑ i ∈ Z, (Z.filter (G.Adj i)).card)
    (total : (∑ i ∈ Z, ((Z.filter (G.Adj i)).card + (S.filter (G.Adj i)).card)) = 38)
    (high : ∀ A ⊆ Z, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      18*A.card+24 ≤ 3*26+2*∑ i ∈ A, (S.filter (G.Adj i)).card)
    (partner : ∀ x ∈ Z, (Z.filter (G.Adj x)).card + (S.filter (G.Adj x)).card < 6 →
      ∃ y ∈ Z, x ≠ y ∧ ¬ G.Adj x y ∧
        ∀ i ∈ Z, i ≠ x → i ≠ y → G.Adj x i ∨ G.Adj y i) : False := by
  have low (i : (Fin 25)) (hi : i ∈ Z) (small : (Z.filter (G.Adj i)).card + (S.filter (G.Adj i)).card < 6) :
      3 ≤ (Z.filter (G.Adj i)).card := by
    obtain ⟨j,hj,ne,no,dom⟩ := partner i hi small
    exact ((pairBound G Z 26 tri test i j hi hj ne no dom).2 n le_rfl).1
  obtain ⟨x,hx,small⟩ : ∃ x ∈ Z, (Z.filter (G.Adj x)).card + (S.filter (G.Adj x)).card < 6 := by
    by_contra! h
    have u := sum_le_sum h
    rw [sum_const,smul_eq_mul,n,total] at u
    omega
  obtain ⟨y,hy,ne,no,dom⟩ := partner x hx small
  have clash (u i j : (Fin 25)) (ui : G.Adj u i) (uj : G.Adj u j) (ij : G.Adj i j) : False :=
    tri _ (is3Clique_triple_iff.mpr ⟨ui,uj,ij⟩)
  have apart (i : (Fin 25)) (hi : i ∈ Z) (xi : G.Adj x i) (yi : G.Adj y i) : False := by
    have eq : Z.filter (G.Adj i) = {x,y} := by
      ext j
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hj,ij⟩
        by_contra! bad
        rcases dom j hj bad.1 bad.2 with xj|yj
        · exact clash x i j xi xj ij
        · exact clash y i j yi yj ij
      · rintro (rfl|rfl)
        · exact ⟨hx,xi.symm⟩
        · exact ⟨hy,yi.symm⟩
    have two : (Z.filter (G.Adj i)).card = 2 := by rw [eq,card_pair ne]
    have := budget i hi
    have := low i hi (by omega)
    omega
  let A := insert y (Z.filter (G.Adj x))
  have az : A ⊆ Z := insert_subset hy (filter_subset _ _)
  have independent (u v : (Fin 25))
      (ex : ∀ i ∈ Z, G.Adj u i → G.Adj v i → False) :
      ∀ i ∈ insert v (Z.filter (G.Adj u)), ∀ j ∈ insert v (Z.filter (G.Adj u)), ¬ G.Adj i j := by
    intro i im j jm ij
    rcases mem_insert.mp im with rfl|hi <;> rcases mem_insert.mp jm with rfl|hj
    · exact ij.ne rfl
    · exact ex j (mem_filter.mp hj).1 (mem_filter.mp hj).2 ij
    · exact ex i (mem_filter.mp hi).1 (mem_filter.mp hi).2 ij.symm
    · exact clash u i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 ij
  have sub : Z \ A ⊆ insert x (Z.filter (G.Adj y)) := by
    intro i hi
    obtain ⟨iz,ia⟩ := mem_sdiff.mp hi
    by_cases e : i=x
    · exact mem_insert.mpr (.inl e)
    have iy : i≠y := fun h => ia (mem_insert.mpr (.inl h))
    have yi := (dom i iz e iy).resolve_left (fun t => ia (mem_insert.mpr (.inr (mem_filter.mpr ⟨iz,t⟩))))
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨iz,yi⟩))
  have u := high A az (independent x y apart)
  have v := high (Z \ A) sdiff_subset (fun i hi j hj =>
    independent y x (fun w hw yw xw => apart w hw xw yw)
      i (sub hi) j (sub hj))
  have h := card_sdiff_add_card_eq_card az
  have g := sum_sdiff az (f := fun i => (S.filter (G.Adj i)).card)
  rw [sum_add_distrib] at total
  omega

/- Cut inequalities on vertices with no high neighbors. -/
set_option maxHeartbeats 24000000 in
lemma zeroCuts (G : SimpleGraph (Fin 25)) (W H Z S : Finset (Fin 25)) (B : ℕ)
    (hw : H ⊆ W) (three : H.card=3) (tri : G.CliqueFree 3)
    (full : ∀ i ∈ H, (W.filter (G.Adj i)).card = 7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (zs : Z ⊆ W \ H) (ss : S ⊆ W \ H)
    (zero : ∀ i ∈ Z, (H.filter (G.Adj i)).card=0) (one : ∀ i ∈ S, (H.filter (G.Adj i)).card=1)
    (zdeg : ∀ i ∈ Z, (W.filter (G.Adj i)).card=6) (sdeg : ∀ i ∈ S, (W.filter (G.Adj i)).card=6)
    (cap : ∀ A ⊆ W, (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) ≤ 21+B) :
    (∀ A ⊆ Z, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      ∀ w ∈ Z, w ∉ A → 6*A.card+6 ≤ B+2*(A.filter (G.Adj w)).card) ∧
    (∀ i ∈ Z, 6*(Z.filter (G.Adj i)).card + 4*(S.filter (G.Adj i)).card ≤ B) ∧
    6*Z.card ≤ B + (∑ i ∈ Z, (Z.filter (G.Adj i)).card) ∧
    (∀ A ⊆ Z, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      18*A.card+4*S.card ≤ 3*B+2*∑ i ∈ A, (S.filter (G.Adj i)).card) := by
  have base (A : Finset (Fin 25)) (az : A ⊆ Z) :
      (∑ j ∈ W \ (H ∪ A), ((H ∪ A).filter (G.Adj j)).card) + (∑ i ∈ A, (A.filter (G.Adj i)).card) = 21 + 6*A.card := by
    have dis : Disjoint H A := disjoint_left.mpr fun i ih ia => (mem_sdiff.mp (zs (az ia))).2 ih
    have z : (∑ i ∈ A, (H.filter (G.Adj i)).card) = 0 := sum_eq_zero fun i hi => zero i (az hi)
    have u : (∑ i ∈ H, (H.filter (G.Adj i)).card) = 0 :=
      sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
    have a : ∀ i ∈ A, (W.filter (G.Adj i)).card = 6 := fun i hi => zdeg i (az hi)
    have e : (∑ j ∈ W \ (H ∪ A), ((H ∪ A).filter (G.Adj j)).card) + (∑ i ∈ H ∪ A, ((H ∪ A).filter (G.Adj i)).card) =
        ∑ i ∈ H ∪ A, (W.filter (G.Adj i)).card := countInside G W _ (union_subset hw (az.trans (zs.trans sdiff_subset)))
    rw [sum_union dis,sum_union dis,sum_congr (show H=H from rfl) full,
      sum_congr (show A=A from rfl) a,sum_const,sum_const,smul_eq_mul,smul_eq_mul,three] at e
    generalize (∑ j ∈ W \ (H ∪ A), ((H ∪ A).filter (G.Adj j)).card) = t at e ⊢
    simp_rw [addDN G H A dis,sum_add_distrib,swapDN G H A,z,u] at e
    omega
  have extend (A : Finset (Fin 25)) (az : A ⊆ Z) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j)
      (Y : Finset (Fin 25)) (ys : Y ⊆ W \ H) (sep : Disjoint A Y)
      (indY : ∀ i ∈ Y, ∀ j ∈ Y, ¬ G.Adj i j) (k : ℕ)
      (inc : ∀ i ∈ Y, (H.filter (G.Adj i)).card=k) (deg : ∀ i ∈ Y, (W.filter (G.Adj i)).card=6) :
      6*A.card+6*Y.card ≤ B + 2*(Y.card*k + ∑ i ∈ Y, (A.filter (G.Adj i)).card) := by
    have dis : Disjoint H A := disjoint_left.mpr fun i ih ia => (mem_sdiff.mp (zs (az ia))).2 ih
    have dh : Disjoint H Y := disjoint_left.mpr fun i ih iy => (mem_sdiff.mp (ys iy)).2 ih
    have aw := union_subset hw (az.trans (zs.trans sdiff_subset))
    have yw := ys.trans sdiff_subset
    have e := addFree G W (H ∪ A) Y aw yw (disjoint_union_left.mpr ⟨dh,sep⟩) indY
    have a := base A az
    have u : (∑ i ∈ A, (A.filter (G.Adj i)).card) = 0 :=
      sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (ind i hi))
    have v := cap _ (union_subset aw yw)
    have c := sum_congr (show Y=Y from rfl) (fun i _ => addDN G H A dis i)
    rw [c,sum_add_distrib,sum_congr (show Y=Y from rfl) inc,sum_congr (show Y=Y from rfl) deg,
      sum_const,sum_const,smul_eq_mul,smul_eq_mul] at e
    omega
  have use (A : Finset (Fin 25)) (az : A ⊆ Z) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j)
      (Y : Finset (Fin 25)) (ys : Y ⊆ S) (indY : ∀ i ∈ Y, ∀ j ∈ Y, ¬ G.Adj i j) :
      6*A.card+4*Y.card ≤ B+2*∑ i ∈ Y, (A.filter (G.Adj i)).card := by
    have dis : Disjoint A Y := disjoint_left.mpr fun i ia iy => by
      have := zero i (az ia)
      have := one i (ys iy)
      omega
    have e := extend A az ind Y (ys.trans ss) dis indY 1 (fun i hi => one i (ys hi))
      (fun i hi => sdeg i (ys hi))
    omega
  have nb (x : (Fin 25)) (X : Finset (Fin 25)) (i : (Fin 25)) (hi : i ∈ X.filter (G.Adj x))
      (j : (Fin 25)) (hj : j ∈ X.filter (G.Adj x)) (ij : G.Adj i j) : False :=
    tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ij⟩)
  refine ⟨?_,?_,?_,?_⟩
  · intro A az ind w wz wa
    have e := extend A az ind {w} (singleton_subset_iff.mpr (zs wz))
      (disjoint_singleton_right.mpr wa) (by simp) 0 (by simpa using zero w wz) (by simpa using zdeg w wz)
    simpa using e
  · intro i _
    let A := Z.filter (G.Adj i)
    let Y := S.filter (G.Adj i)
    have e := use A (filter_subset _ _) (nb i Z) Y (filter_subset _ _) (nb i S)
    have t : (∑ j ∈ Y, (A.filter (G.Adj j)).card) = 0 := sum_eq_zero fun j hj =>
      card_eq_zero.mpr (filter_eq_empty_iff.mpr fun u hu ju =>
        tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hj).2,(mem_filter.mp hu).2,ju⟩))
    rw [t,mul_zero,add_zero] at e
    exact e
  · have := base Z Subset.rfl
    have := cap _ (union_subset hw (zs.trans sdiff_subset))
    omega
  · intro A az ind
    have e := sum_le_sum (s := H) fun h _ =>
      use A az ind (S.filter (G.Adj h)) (filter_subset _ _) (nb h S)
    have count : (∑ h ∈ H, (S.filter (G.Adj h)).card) = S.card := by
        rw [swapDN,sum_congr (show S=S from rfl) one,sum_const,smul_eq_mul,mul_one]
    have links : (∑ h ∈ H, ∑ i ∈ S.filter (G.Adj h), (A.filter (G.Adj i)).card) = ∑ i ∈ A, (S.filter (G.Adj i)).card := by
      rw [swapDN G A S]
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      simp_rw [G.adj_comm _ i,← sum_filter,sum_const,smul_eq_mul]
      rw [show (H.filter (G.Adj i)).card=1 from one i hi,one_mul]
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      three,← mul_sum,← mul_sum,count,links] at e
    omega

/- The two low neighbors of every triple dominate the zero set. -/
set_option maxHeartbeats 24000000 in
lemma zeroLinks (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (hw : H ⊆ W) (three : H.card=3)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z) :
    let L := W \ H
    let k := fun i => (H.filter (G.Adj i)).card
    let q := fun i => (W.filter (G.Adj i)).card
    let Z := L.filter fun i => k i=0
    (∀ i ∈ L, k i=3 → q i=5) →
    (∀ i ∈ L, k i=2 → (Z.filter (G.Adj i)).card + 3 ≤ q i) ∧
    (∀ i ∈ L, k i=3 → (Z.filter (G.Adj i)).card = 2 ∧
      ∀ x ∈ Z, G.Adj i x → ∃ y ∈ Z, x ≠ y ∧ ¬ G.Adj x y ∧
        ∀ j ∈ Z, j ≠ x → j ≠ y → G.Adj x j ∨ G.Adj y j) := by
  intro L k q Z val
  have part (i : (Fin 25)) : (L.filter (G.Adj i)).card + k i = q i := by
    simp only [k,q,L,card_filter]
    exact sum_sdiff hw
  have none (i : (Fin 25)) (hi : i ∈ Z) (h : (Fin 25)) (hh : h ∈ H) (ih : G.Adj i h) : False := by
    have a : k i = 0 := (mem_filter.mp hi).2
    have b : 0 < k i := card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,ih⟩⟩
    omega
  constructor
  · intro i hi two
    have a : H.filter (G.Adj i) ⊂ H := by
      refine ⟨filter_subset _ _,?_⟩
      intro bad
      have u : H.card ≤ k i := card_le_card bad
      omega
    obtain ⟨h,hh,non⟩ := exists_of_ssubset a
    obtain ⟨j,hj,ij,hj'⟩ := common i (mem_sdiff.mp hi).1 h (hw hh)
      (fun e => (mem_sdiff.mp hi).2 (e ▸ hh)) (fun t => non (mem_filter.mpr ⟨hh,t⟩))
    have le : (Z.filter (G.Adj i)).card < (L.filter (G.Adj i)).card := by
      apply card_lt_card
      refine ⟨filter_subset_filter _ (filter_subset _ _),?_⟩
      intro sub
      have jl : j ∈ L := mem_sdiff.mpr ⟨hj,fun jh => free h hh j jh hj'⟩
      exact none j (mem_filter.mp (sub (mem_filter.mpr ⟨jl,ij⟩))).1 h hh hj'.symm
    have := part i
    omega
  · intro i hi three'
    have allH : H.filter (G.Adj i) = H :=
      eq_of_subset_of_card_le (filter_subset _ _) (by change H.card ≤ k i; omega)
    have eq : L.filter (G.Adj i) = Z.filter (G.Adj i) := by
      refine Subset.antisymm ?_ (filter_subset_filter _ (filter_subset _ _))
      intro j hj
      obtain ⟨jl,ij⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨jl,card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)⟩,ij⟩
      intro h hh jh
      have ih := (mem_filter.mp (show h ∈ H.filter (G.Adj i) by rw [allH]; exact hh)).2
      exact tri _ (is3Clique_triple_iff.mpr ⟨ij,ih,jh⟩)
    have two : (Z.filter (G.Adj i)).card = 2 := by
      have a := part i
      have b := val i hi three'
      have : (L.filter (G.Adj i)).card = (Z.filter (G.Adj i)).card := congrArg card eq
      omega
    refine ⟨two,?_⟩
    intro x hx ix
    let N := Z.filter (G.Adj i)
    have xn : x ∈ N := mem_filter.mpr ⟨hx,ix⟩
    have size : (N.erase x).card=1 := by rw [card_erase_of_mem xn,show N.card=2 from two]
    obtain ⟨y,e⟩ := card_eq_one.mp size
    obtain ⟨yx,yn⟩ := mem_erase.mp (show y ∈ N.erase x by rw [e]; simp)
    obtain ⟨hy,iy⟩ := mem_filter.mp yn
    refine ⟨y,hy,yx.symm,fun xy => tri _ (is3Clique_triple_iff.mpr ⟨ix,iy,xy⟩),?_⟩
    have cases (j : (Fin 25)) (hj : j ∈ N) : j=x ∨ j=y := by
      by_cases t : j=x
      · exact .inl t
      exact .inr (mem_singleton.mp (show j ∈ ({y} : Finset (Fin 25)) by rw [← e]; exact mem_erase.mpr ⟨t,hj⟩))
    intro j hj jx jy
    have ji : j ≠ i := by
      have : k j = 0 := (mem_filter.mp hj).2
      intro u
      rw [u] at this
      omega
    have non : ¬G.Adj i j := fun ij =>
      (cases j (mem_filter.mpr ⟨hj,ij⟩)).elim jx jy
    obtain ⟨w,ww,iw,jw⟩ := common i (mem_sdiff.mp hi).1 j
      (mem_sdiff.mp (mem_filter.mp hj).1).1 ji.symm non
    have wn : w ∈ N := by
      unfold N
      rw [← eq]
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ww,fun wh => none j hj w wh jw⟩,iw⟩
    rcases cases w wn with rfl|rfl
    · exact .inl jw.symm
    · exact .inr jw.symm

/- Counts and the incidence budget on the zero set. -/
set_option maxHeartbeats 24000000 in
lemma zeroCount (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (hw : H ⊆ W) (three : H.card=3)
    (full : ∀ i ∈ H, (W.filter (G.Adj i)).card=7) (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (size : W.card=22) :
    let L := W \ H
    let k := fun i => (H.filter (G.Adj i)).card
    let q := fun i => (W.filter (G.Adj i)).card
    let Z := L.filter fun i => k i=0
    let S := L.filter fun i => k i=1
    let T := (L.filter fun i => k i=3).card
    let D := (L.filter fun i => q i=4).card
    let F := (L.filter fun i => q i=5 ∧ k i=2).card
    let K := (L.filter fun i => q i=6 ∧ k i=2).card
    (∀ i ∈ L, (q i = 4 ∧ k i = 2) ∨ (q i = 5 ∧ 2 ≤ k i ∧ k i ≤ 3) ∨
      (q i = 6 ∧ k i ≤ 2)) →
    (∀ i ∈ L, k i=2 → (Z.filter (G.Adj i)).card + 3 ≤ q i) →
    (∀ i ∈ L, k i=3 → (Z.filter (G.Adj i)).card=2) →
    Z.card+S.card+T+D+F+K=19 ∧ S.card+3*T+2*(D+F+K)=21 ∧
    6*Z.card ≤ (∑ i ∈ Z, ((Z.filter (G.Adj i)).card+(S.filter (G.Adj i)).card))+2*T+D+2*F+3*K ∧
    (D+F+K=0 → 6*Z.card = (∑ i ∈ Z, ((Z.filter (G.Adj i)).card+(S.filter (G.Adj i)).card))+2*T ∧
      ∀ x ∈ Z, (Z.filter (G.Adj x)).card + (S.filter (G.Adj x)).card < 6 → ∃ i ∈ L, k i = 3 ∧ G.Adj i x) := by
  intro L k q Z S T D F K types two triple
  let U := Z ∪ S
  let R := L \ U
  let A := L.filter (fun i => k i=2)
  let C := L.filter (fun i => k i=3)
  have us : U ⊆ L := union_subset (filter_subset _ _) (filter_subset _ _)
  have dis : Disjoint Z S := disjoint_left.mpr fun i hz hs => by
    have : k i=0 := (mem_filter.mp hz).2
    have : k i=1 := (mem_filter.mp hs).2
    omega
  have cells (i : (Fin 25)) (hi : i ∈ L) : k i=0 ∨ k i=1 ∨ k i=2 ∨ k i=3 := by
    have := types i hi
    omega
  have r (i : (Fin 25)) (hi : i ∈ R) : k i=2 ∨ k i=3 := by
    obtain ⟨il,iu⟩ := mem_sdiff.mp hi
    have n0 : k i ≠ 0 := fun e => iu (mem_union.mpr (.inl (mem_filter.mpr ⟨il,e⟩)))
    have n1 : k i ≠ 1 := fun e => iu (mem_union.mpr (.inr (mem_filter.mpr ⟨il,e⟩)))
    have := cells i il
    omega
  have rc : R = A ∪ C := by
    ext i
    simp only [R,U,A,C,Z,S,mem_sdiff,mem_union,mem_filter]
    by_cases h : i ∈ L
    · have := cells i h
      simp only [h,true_and]
      omega
    · simp [h]
  have dc : Disjoint A C := disjoint_left.mpr fun i ia ic => by
    have : k i=2 := (mem_filter.mp ia).2
    have : k i=3 := (mem_filter.mp ic).2
    omega
  have dec : A.card=D+F+K := by
    simp only [A,D,F,K,card_filter,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := types i hi
    split_ifs <;> omega
  have cross : ∑ i ∈ L, k i = 21 := by
    have z : (∑ i ∈ H, (H.filter (G.Adj i)).card) = 0 :=
      sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
    have t : (∑ i ∈ L, k i) + (∑ i ∈ H, (H.filter (G.Adj i)).card) = ∑ i ∈ H, (W.filter (G.Adj i)).card := countInside G W H hw
    rw [z,add_zero,sum_congr (show H=H from rfl) full,sum_const,smul_eq_mul,three] at t
    exact t
  have ct : C.card=T := rfl
  have n : L.card=19 := by
    have u : L.card + H.card = 22 := (card_sdiff_add_card_eq_card hw).trans size
    omega
  have inc : S.card+3*T+2*(D+F+K)=21 := by
    have u := sum_sdiff us (f := k)
    change (∑ i ∈ R, k i) + (∑ i ∈ Z ∪ S, k i) = _ at u
    rw [rc,sum_union dc,sum_union dis,cross] at u
    have c (j : ℕ) : (∑ i ∈ L.filter (fun i => k i=j), k i) =
        (L.filter (fun i => k i=j)).card*j := by
      rw [sum_congr (show L.filter (fun i => k i=j) = _ from rfl)
        (show ∀ i ∈ L.filter (fun i => k i=j), k i=j from fun i hi => (mem_filter.mp hi).2),
        sum_const,smul_eq_mul]
    unfold A C Z S at u
    rw [c 0,c 1,c 2,c 3] at u
    unfold A D F K at dec
    unfold S T D F K
    omega
  have card : Z.card+S.card+T+D+F+K=19 := by
    have u : R.card + (Z ∪ S).card = L.card := card_sdiff_add_card_eq_card us
    rw [rc,card_union_of_disjoint dc,card_union_of_disjoint dis] at u
    omega
  have deg (x : (Fin 25)) (hx : x ∈ Z) : (L.filter (G.Adj x)).card = 6 := by
    have a : (L.filter (G.Adj x)).card + k x = q x := by
      simp only [L,k,q,card_filter]
      exact sum_sdiff hw
    have := types x (mem_filter.mp hx).1
    have : k x = 0 := (mem_filter.mp hx).2
    omega
  have col (x : (Fin 25)) (hx : x ∈ Z) : (R.filter (G.Adj x)).card + ((Z.filter (G.Adj x)).card+(S.filter (G.Adj x)).card) = 6 := by
    rw [← addDN G Z S dis,← deg x hx]
    change ((L \ U).filter (G.Adj x)).card + (U.filter (G.Adj x)).card = (L.filter (G.Adj x)).card
    simp only [card_filter]
    exact sum_sdiff us
  have cap : ∑ i ∈ A, (Z.filter (G.Adj i)).card ≤ D+2*F+3*K := by
    simp only [A,D,F,K,sum_filter,card_filter,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have := types i hi
    have t2 := two i hi
    simp only [card_filter] at t2
    split_ifs <;> omega
  have eq := sum_congr (show Z=Z from rfl) col
  rw [sum_add_distrib,swapDN G Z R,rc,sum_union dc,
      sum_congr (show C=C from rfl) (show ∀ i ∈ C, (Z.filter (G.Adj i)).card=2 from
        fun i hi => triple i (mem_filter.mp hi).1 (mem_filter.mp hi).2),
      sum_const,sum_const,smul_eq_mul,smul_eq_mul,ct] at eq
  refine ⟨card,inc,by omega,?_⟩
  intro none
  have emp : A=∅ := card_eq_zero.mp (dec.trans none)
  rw [emp,sum_empty] at eq
  refine ⟨by omega,?_⟩
  intro x hx small
  have := col x hx
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (R.filter (G.Adj x)).card by omega)
  obtain ⟨ir,xi⟩ := mem_filter.mp hi
  rw [rc,emp,empty_union] at ir
  exact ⟨i,(mem_filter.mp ir).1,(mem_filter.mp ir).2,xi.symm⟩

/- The remaining patterns all have a good cut. -/
set_option maxHeartbeats 24000000 in
lemma zeroFinish (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    H.card = 3 → (∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) →
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let E := ∑ i ∈ L, (6-q i)
    let F := (L.filter fun i => q i=5 ∧ k i=2).card
    let K := (L.filter fun i => q i=6 ∧ k i=2).card
    let T := (L.filter fun i => k i=3).card
    let D := (L.filter fun i => q i=4).card
    (∑ i ∈ W, q i) + E = 135 →
    (∀ i ∈ L, (q i = 4 ∧ k i = 2) ∨ (q i = 5 ∧ 2 ≤ k i ∧ k i ≤ 3) ∨
      (q i = 6 ∧ k i ≤ 2)) →
    ((E=5 ∧ T=5 ∧ D=0 ∧ F=0 ∧ K ≤ 2) ∨
     (E=7 ∧ T=4 ∧ D=0 ∧ F=3 ∧ K=0) ∨
     (E=9 ∧ T=3 ∧ D=3 ∧ F=0 ∧ K ≤ 1) ∨
     (E=9 ∧ T=3 ∧ D=2 ∧ F=2 ∧ K=0) ∨
     (E=13 ∧ T=1 ∧ D=6 ∧ F=0 ∧ K=0)) → False := by
  intro H three free L q k E F K T D total types rows
  let Z := L.filter (fun i => k i=0)
  let S := L.filter (fun i => k i=1)
  let B := (57-E)/2
  have bet : 2*B+E=57 := by unfold B; omega
  have hw : H ⊆ W := filter_subset _ _
  have full (i : (Fin 25)) (hi : i ∈ H) : (W.filter (G.Adj i)).card=7 := (mem_filter.mp hi).2
  have low (i : (Fin 25)) (hi : i ∈ L) (t : k i ≤ 1) : (W.filter (G.Adj i)).card=6 := by
    change q i=6
    have := types i hi
    omega
  have triple (i : (Fin 25)) (hi : i ∈ L) (t : k i=3) : q i=5 := by
    have := types i hi
    omega
  have cap (A : Finset (Fin 25)) (asub : A ⊆ W) : (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) ≤ 21+B := by
    let c : (Fin 25) → Bool := fun x => decide (x ∈ A)
    have a : 34 < ∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0 :=
      lt_of_not_ge fun h => hard ⟨c,h⟩
    have b := OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.cut G W A asub
    change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) +
      2*(∑ j ∈ W \ A, (A.filter (G.Adj j)).card) = ∑ i ∈ W, q i at b
    omega
  obtain ⟨test,budget,whole,high⟩ := zeroCuts G W H Z S B hw three tri full free
    (filter_subset _ _) (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2)
    (fun i hi => (mem_filter.mp hi).2)
    (fun i hi => low i (mem_filter.mp hi).1 (by rw [show k i=0 from (mem_filter.mp hi).2]; decide))
    (fun i hi => low i (mem_filter.mp hi).1 (le_of_eq (mem_filter.mp hi).2)) cap
  obtain ⟨two,links⟩ := zeroLinks G W H hw three free tri common triple
  obtain ⟨a,b,d,special⟩ := zeroCount G W H hw three full free size types two
    (fun i hi t => (links i hi t).1)
  change Z.card+S.card+T+D+F+K=19 at a
  change S.card+3*T+2*(D+F+K)=21 at b
  change 6*Z.card ≤ (∑ i ∈ Z, ((Z.filter (G.Adj i)).card+(S.filter (G.Adj i)).card))+2*T+D+2*F+3*K at d
  have bound : 3*Z.card ≤ B := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (L.filter (fun i => k i=3)).card by change 0 < T; omega)
    obtain ⟨il,t⟩ := mem_filter.mp hi
    have h := links i il t
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Z.filter (G.Adj i)).card by
      rw [show (Z.filter (G.Adj i)).card=2 from h.1]
      decide)
    obtain ⟨xz,ix⟩ := mem_filter.mp hx
    obtain ⟨y,yz,ne,no,dom⟩ := h.2 x xz ix
    exact (pairBound G Z B tri test x y xz yz ne no dom).1
  by_cases top : E=5
  · have n : Z.card=8 := by omega
    have six : S.card=6 := by omega
    have eq : B=26 := by omega
    obtain ⟨tot,partner⟩ := special (show D+F+K=0 by omega)
    change 6*Z.card = (∑ i ∈ Z, ((Z.filter (G.Adj i)).card+(S.filter (G.Adj i)).card))+2*T at tot
    rw [eq] at test budget whole high
    rw [six] at high
    refine zeroTop G Z S tri n test budget whole (by omega) high ?_
    intro x xz small
    obtain ⟨i,il,t,ix⟩ := partner x xz small
    exact (links i il t).2 x xz ix
  apply zeroEven G Z S B tri test budget whole
  omega

/- A good cut for three independent high vertices. -/
set_option maxHeartbeats 24000000 in
lemma threeCut (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (minimum : ∀ i ∈ W, 4 ≤ (W.filter (G.Adj i)).card)
    (cap : ∀ i ∈ W, (W.filter (G.Adj i)).card ≤ 7)
    (score : ∀ i ∈ W, (W.filter (G.Adj i)).card = 7 →
      56 + 2 * (∑ j ∈ W.filter (G.Adj i), (W.filter (G.Adj j)).card) ≤
      ∑ j ∈ W, (W.filter (G.Adj j)).card) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    H.card = 3 → (∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) → ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34 := by
  intro H three free
  by_contra hard
  obtain ⟨total,types,_,_,rows⟩ := trioFinal G W size tri common minimum cap score hard three free
  exact zeroFinish G W size tri common hard three free total types rows

/- Cuts of the zero set augmented by one high column. -/
set_option maxHeartbeats 24000000 in
lemma columnBound (G : SimpleGraph (Fin 25)) (W H Z S : Finset (Fin 25)) (hw : H ⊆ W) (two : H.card=2)
    (tri : G.CliqueFree 3)
    (zs : Z ⊆ W \ H) (ss : S ⊆ W \ H)
    (zero : ∀ i ∈ Z, (H.filter (G.Adj i)).card=0) (one : ∀ i ∈ S, (H.filter (G.Adj i)).card=1)
    (full : ∀ i ∈ H, (W.filter (G.Adj i)).card=7) (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34)
    (B : ℕ) (tot : (∑ i ∈ W, (W.filter (G.Adj i)).card)=2*B+64)
    (A : Finset (Fin 25)) (az : A ⊆ Z) :
    (∑ i ∈ A, (W.filter (G.Adj i)).card) ≤ B+(∑ i ∈ A, (A.filter (G.Adj i)).card) ∧
    2*(∑ i ∈ A, (W.filter (G.Adj i)).card)+(∑ i ∈ S, (W.filter (G.Adj i)).card)+2*(S.card-7) ≤
      2*B+2*(∑ i ∈ A, (A.filter (G.Adj i)).card)+2*S.card+2*∑ i ∈ A, (S.filter (G.Adj i)).card := by
  have cap (D : Finset (Fin 25)) (ds : D ⊆ W) : (∑ j ∈ W \ D, (D.filter (G.Adj j)).card) ≤ 14+B := by
    have ct := OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.cut G W D ds
    let c : (Fin 25) → Bool := fun i => decide (i ∈ D)
    have bad : 34 < ∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0 :=
      lt_of_not_ge fun h => hard ⟨c,h⟩
    change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) +
        2*(∑ j ∈ W \ D, (D.filter (G.Adj j)).card) = ∑ i ∈ W, (W.filter (G.Adj i)).card at ct
    omega
  have dis : Disjoint H A := disjoint_left.mpr fun i ih ia => (mem_sdiff.mp (zs (az ia))).2 ih
  have aw := az.trans (zs.trans sdiff_subset)
  have sw := ss.trans sdiff_subset
  have sub := union_subset hw aw
  have z : (∑ i ∈ A, (H.filter (G.Adj i)).card) = 0 := sum_eq_zero fun i hi => zero i (az hi)
  have a := addFree G W A H aw hw dis.symm free
  rw [swapDN G H A,z,sum_congr (show H=H from rfl) full,sum_const,smul_eq_mul,two,
    union_comm A H] at a
  have b : (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) + (∑ i ∈ A, (A.filter (G.Adj i)).card) = ∑ i ∈ A, (W.filter (G.Adj i)).card :=
    countInside G W A aw
  refine ⟨by have := cap _ sub; omega,?_⟩
  have col (h : (Fin 25)) (hh : h ∈ H) :
      let Y := S.filter (G.Adj h)
      (∑ j ∈ W \ (H ∪ A), ((H ∪ A).filter (G.Adj j)).card)+(∑ i ∈ Y, (W.filter (G.Adj i)).card) ≤
        14+B+2*(Y.card + ∑ i ∈ Y, (A.filter (G.Adj i)).card) ∧
      (∑ j ∈ W \ (H ∪ A), ((H ∪ A).filter (G.Adj j)).card)+(∑ i ∈ Y, (W.filter (G.Adj i)).card)+2*Y.card ≤
        14+B+2*(Y.card + ∑ i ∈ Y, (A.filter (G.Adj i)).card)+7 := by
    intro Y
    have ys : Y ⊆ S := filter_subset _ _
    have sep : Disjoint (H ∪ A) Y := by
      refine disjoint_left.mpr fun i hi iy => ?_
      rcases mem_union.mp hi with u|u
      · exact (mem_sdiff.mp (ss (ys iy))).2 u
      · have := zero i (az u)
        have := one i (ys iy)
        omega
    let D := (H ∪ A) ∪ Y
    have ds : D ⊆ W := union_subset sub (ys.trans sw)
    have cost := addFree G W (H ∪ A) Y sub (ys.trans sw) sep
      (fun i hi j hj ij => tri _ (is3Clique_triple_iff.mpr
        ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ij⟩))
    have cc := sum_congr (show Y=Y from rfl) fun i _ => addDN G H A dis i
    rw [cc,sum_add_distrib,sum_congr (show Y=Y from rfl) (fun i hi => one i (ys hi)),
      sum_const,smul_eq_mul,mul_one] at cost
    have upper := cap D ds
    have hd : h ∈ D := mem_union.mpr (.inl (mem_union.mpr (.inl hh)))
    have es : D.erase h ⊆ W := (erase_subset _ _).trans ds
    have inc : Y.card ≤ ((D.erase h).filter (G.Adj h)).card := by
      apply card_le_card
      intro i hi
      have ih := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ih.ne',mem_union.mpr (.inr hi)⟩,ih⟩
    have rem := addFree G W (D.erase h) {h} es (singleton_subset_iff.mpr (hw hh))
      (disjoint_singleton_right.mpr (notMem_erase _ _)) (by simp)
    rw [sum_singleton,sum_singleton,full h hh,union_singleton,insert_erase hd] at rem
    have := cap _ es
    unfold D at upper rem inc this
    exact ⟨by omega,by omega⟩
  have count : (∑ h ∈ H, (S.filter (G.Adj h)).card) = S.card := by
    rw [swapDN,sum_congr (show S=S from rfl) one,sum_const,smul_eq_mul,mul_one]
  have links (p : (Fin 25) → ℕ) : (∑ h ∈ H, ∑ i ∈ S.filter (G.Adj h), p i) = ∑ i ∈ S, p i := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    simp_rw [G.adj_comm _ i,← sum_filter,sum_const,smul_eq_mul]
    rw [show (H.filter (G.Adj i)).card=1 from one i hi,one_mul]
  have u := sum_le_sum (s := H) fun h hh => (col h hh).1
  have v := sum_le_sum (s := H) fun h hh => (col h hh).2
  simp only [sum_add_distrib,← mul_sum,links,count,sum_const,smul_eq_mul,two] at u v
  rw [swapDN G A S]
  omega

/- Removing the endpoints of a dominating pair. -/
set_option maxHeartbeats 24000000 in
lemma volUnion (G : SimpleGraph (Fin 25)) (A C : Finset (Fin 25)) (dis : Disjoint A C) :
    (∑ i ∈ A ∪ C, ((A ∪ C).filter (G.Adj i)).card) =
    (∑ i ∈ A, (A.filter (G.Adj i)).card)+(∑ i ∈ C, (C.filter (G.Adj i)).card)+2*∑ i ∈ C, (A.filter (G.Adj i)).card := by
  rw [sum_union dis]
  simp_rw [addDN G A C dis,sum_add_distrib,swapDN G A C]
  omega

set_option maxHeartbeats 24000000 in
lemma removePair (G : SimpleGraph (Fin 25)) (Z : Finset (Fin 25)) (x y : (Fin 25))
    (hx : x ∈ Z) (hy : y ∈ Z) (ne : x ≠ y) (no : ¬ G.Adj x y) :
    let U := Z \ {x,y}
    U.card+2=Z.card ∧ (U.filter (G.Adj x)).card=(Z.filter (G.Adj x)).card ∧ (U.filter (G.Adj y)).card=(Z.filter (G.Adj y)).card ∧
    (∑ i ∈ Z, (Z.filter (G.Adj i)).card)=(∑ i ∈ U, (U.filter (G.Adj i)).card)+2*((U.filter (G.Adj x)).card+(U.filter (G.Adj y)).card) ∧
    (∀ p : (Fin 25) → ℕ, (∑ i ∈ U, p i)+p x+p y=∑ i ∈ Z, p i) ∧
    (∀ w : (Fin 25), (U.filter (G.Adj w)).card + (({x,y} : Finset (Fin 25)).filter (G.Adj w)).card = (Z.filter (G.Adj w)).card) := by
  intro U
  have sub : ({x,y} : Finset (Fin 25)) ⊆ Z := insert_subset hx (singleton_subset_iff.mpr hy)
  have eq : U ∪ {x,y} = Z := sdiff_union_of_subset sub
  have ds : Disjoint U {x,y} := sdiff_disjoint
  have split (w : (Fin 25)) : (U.filter (G.Adj w)).card + (({x,y} : Finset (Fin 25)).filter (G.Adj w)).card = (Z.filter (G.Adj w)).card := by
    rw [← addDN G U {x,y} ds,eq]
  have a : (({x,y} : Finset (Fin 25)).filter (G.Adj x)).card=0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr (by simp [no]))
  have b : (({x,y} : Finset (Fin 25)).filter (G.Adj y)).card=0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr (by
    have rev : ¬ G.Adj y x := fun e => no e.symm
    simp [rev]))
  have z := volUnion G U {x,y} ds
  rw [eq,sum_pair ne,sum_pair ne,a,b] at z
  have size := card_sdiff_add_card_eq_card sub
  rw [card_pair ne] at size
  refine ⟨size,by simpa [a] using split x,by simpa [b] using split y,by omega,?_,split⟩
  intro p
  have h := sum_sdiff sub (f := p)
  rw [sum_pair ne,← add_assoc] at h
  exact h

set_option maxHeartbeats 24000000 in
lemma pairVolume (G : SimpleGraph (Fin 25)) (Z S : Finset (Fin 25)) (q : (Fin 25) → ℕ) (B t r : ℕ)
    (tri : G.CliqueFree 3)
    (x y : (Fin 25)) (hx : x ∈ Z) (hy : y ∈ Z) (ne : x ≠ y) (no : ¬ G.Adj x y)
    (dom : ∀ i ∈ Z, i ≠ x → i ≠ y → G.Adj x i ∨ G.Adj y i)
    (col : ∀ A ⊆ Z,
      2*(∑ i ∈ A, q i)+(∑ i ∈ S, q i)+2*(S.card-7) ≤
        2*B+2*(∑ i ∈ A, (A.filter (G.Adj i)).card)+2*S.card+2*∑ i ∈ A, (S.filter (G.Adj i)).card)
    (room : ∀ i ∈ Z, (Z.filter (G.Adj i)).card + (S.filter (G.Adj i)).card ≤ q i)
    (size : Z.card=6+t) (single : S.card+2*t=14)
    (total : (∑ i ∈ Z, q i)+(∑ i ∈ S, q i)+r=2*B+50)
    (inc : (∑ i ∈ Z, (Z.filter (G.Adj i)).card)+(∑ i ∈ Z, (S.filter (G.Adj i)).card)+r=(∑ i ∈ Z, q i)+2*t) :
    let U := Z \ {x,y}
    (∑ i ∈ U, (U.filter (G.Adj i)).card)+30+4*t+2*(S.card-7) ≤ (∑ i ∈ Z, q i) := by
  intro U
  let A := insert y (Z.filter (G.Adj x))
  let C := insert x (Z.filter (G.Adj y))
  let I := Z.filter (fun i => G.Adj x i ∧ G.Adj y i)
  have az : A ⊆ Z := insert_subset hy (filter_subset _ _)
  have cz : C ⊆ Z := insert_subset hx (filter_subset _ _)
  have ac : A ∪ C = Z := by
    refine Subset.antisymm (union_subset az cz) ?_
    intro i hi
    by_cases ix : i=x
    · exact mem_union.mpr (.inr (mem_insert.mpr (.inl ix)))
    by_cases iy : i=y
    · exact mem_union.mpr (.inl (mem_insert.mpr (.inl iy)))
    exact mem_union.mpr ((dom i hi ix iy).imp
      (fun h => mem_insert.mpr (.inr (mem_filter.mpr ⟨hi,h⟩)))
      (fun h => mem_insert.mpr (.inr (mem_filter.mpr ⟨hi,h⟩))))
  have both : A ∩ C = I := by
    ext i
    by_cases a : i=x
    · subst i; simp [A,C,I,ne]
    by_cases b : i=y
    · subst i; simp [A,C,I,ne.symm]
    simp only [A,C,I,mem_inter,mem_insert,mem_filter,a,b]
    tauto
  have overlap := sum_le_sum (s := I) (fun i hi =>
    show 2+(S.filter (G.Adj i)).card ≤ q i by
      obtain ⟨iz,xi,yi⟩ := mem_filter.mp hi
      have h : ({x,y} : Finset (Fin 25)) ⊆ Z.filter (G.Adj i) :=
        insert_subset (mem_filter.mpr ⟨hx,xi.symm⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,yi.symm⟩))
      have le : 2 ≤ (Z.filter (G.Adj i)).card := (card_pair ne).symm.le.trans (card_le_card h)
      have := room i iz
      omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at overlap
  have small (u v : (Fin 25)) (uv : ¬ G.Adj u v) :
      let D := insert v (Z.filter (G.Adj u))
      (∑ i ∈ D, (D.filter (G.Adj i)).card)=2*(Z.filter (fun i => G.Adj u i ∧ G.Adj v i)).card := by
    intro D
    let P := Z.filter (G.Adj u)
    have vp : v ∉ P := fun h => uv (mem_filter.mp h).2
    have f : (∑ i ∈ P, (P.filter (G.Adj i)).card)=0 := sum_eq_zero fun i hi =>
      card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j hj ij =>
        tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ij⟩))
    have g := volUnion G P {v} (disjoint_singleton_right.mpr vp)
    have e : P ∪ {v}=D := union_singleton v P
    have h : (({v} : Finset (Fin 25)).filter (G.Adj v)).card=0 := by simp
    have pe : (P.filter (G.Adj v)).card=(Z.filter (fun i => G.Adj u i ∧ G.Adj v i)).card := by
      simp only [P,filter_filter]
    rw [e,f,sum_singleton,sum_singleton,h,pe] at g
    simpa using g
  have va : (∑ i ∈ A, (A.filter (G.Adj i)).card)=2*I.card := small x y no
  have vc : (∑ i ∈ C, (C.filter (G.Adj i)).card)=2*I.card := by
    have e : Z.filter (fun i => G.Adj y i ∧ G.Adj x i) = I := by simp [I,and_comm]
    exact (small y x (fun h => no h.symm)).trans (by rw [e])
  have sum (p : (Fin 25) → ℕ) :
      (∑ i ∈ Z, p i)+(∑ i ∈ I, p i)=(∑ i ∈ A, p i)+(∑ i ∈ C, p i) := by
    rw [← ac,← both,sum_union_inter]
  have s := sum q
  have h := sum (fun i => (S.filter (G.Adj i)).card)
  have u := col A az
  have v := col C cz
  have count := card_union_add_card_inter A C
  have rev : ¬ G.Adj y x := fun e => no e.symm
  have ca : A.card=(Z.filter (G.Adj x)).card+1 := card_insert_of_notMem (fun hi => no (mem_filter.mp hi).2)
  have cc : C.card=(Z.filter (G.Adj y)).card+1 := card_insert_of_notMem (fun hi => rev (mem_filter.mp hi).2)
  rw [ac,both,ca,cc] at count
  obtain ⟨_,ux,uy,vol,_⟩ := removePair G Z x y hx hy ne no
  change (∑ i ∈ Z, (Z.filter (G.Adj i)).card)=(∑ i ∈ U, (U.filter (G.Adj i)).card)+2*((U.filter (G.Adj x)).card+(U.filter (G.Adj y)).card) at vol
  change (U.filter (G.Adj x)).card=(Z.filter (G.Adj x)).card at ux
  change (U.filter (G.Adj y)).card=(Z.filter (G.Adj y)).card at uy
  omega

/- Two distinct dominating pairs leave a profitable cut on nine vertices. -/
set_option maxHeartbeats 24000000 in
lemma uniquePair (G : SimpleGraph (Fin 25)) (Z : Finset (Fin 25)) (size : Z.card=9) (tri : G.CliqueFree 3)
    (test : ∀ A ⊆ Z, 6*A.card ≤ 32+∑ i ∈ A, (A.filter (G.Adj i)).card)
    (x y : (Fin 25)) (hx : x ∈ Z) (hy : y ∈ Z) (ne : x ≠ y) (no : ¬ G.Adj x y)
    (dom : ∀ i ∈ Z, i ≠ x → i ≠ y → G.Adj x i ∨ G.Adj y i)
    (small : (∑ i ∈ Z \ {x,y}, ((Z \ {x,y}).filter (G.Adj i)).card) ≤ 10)
    (u v : (Fin 25)) (hu : u ∈ Z) (hv : v ∈ Z) (uv : u ≠ v) (miss : ¬ G.Adj u v)
    (cov : ∀ i ∈ Z, i ≠ u → i ≠ v → G.Adj u i ∨ G.Adj v i) :
    x=u ∨ x=v := by
  by_contra! diff
  have clash (a b c : (Fin 25)) (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False :=
    tri _ (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
  have xu := cov x hx diff.1 diff.2
  have shared (a : (Fin 25)) (ha : a ∈ Z) (ax : G.Adj a x)
      (ay : a ≠ y) (cover : ∀ i ∈ Z, i ≠ y → i ≠ a → G.Adj y i ∨ G.Adj a i) : False := by
    let D := (Z \ {x,y}).erase a
    have d : D ⊆ Z.filter (G.Adj y) := by
      intro i hi
      obtain ⟨ia,it⟩ := mem_erase.mp hi
      obtain ⟨iz,ip⟩ := mem_sdiff.mp it
      simp only [mem_insert,mem_singleton,not_or] at ip
      refine mem_filter.mpr ⟨iz,?_⟩
      by_contra yi
      exact clash a x i ax ((cover i iz ip.2 ia).resolve_left yi)
        ((dom i iz ip.1 ip.2).resolve_right yi)
    have ad : a ∈ Z \ {x,y} := mem_sdiff.mpr ⟨ha,by simp [ax.ne,ay]⟩
    have ct := (removePair G Z x y hx hy ne no).1
    have c : D.card = (Z \ {x,y}).card-1 := card_erase_of_mem ad
    have := card_le_card d
    have ub := test (Z.filter (G.Adj y)) (filter_subset _ _)
    have z : (∑ i ∈ Z.filter (G.Adj y), ((Z.filter (G.Adj y)).filter (G.Adj i)).card) = 0 :=
      sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j hj ij =>
        clash y i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 ij)
    omega
  have yu : y ≠ u := by
    intro e
    subst u
    exact shared v hv (xu.resolve_left (fun yx => no yx.symm)) uv.symm cov
  have yv : y ≠ v := by
    intro e
    subst v
    exact shared u hu (xu.resolve_right (fun yx => no yx.symm)) uv
      (fun i hi iy iu => (cov i hi iu iy).symm)
  let U := Z \ {x,y}
  let R := U \ {u,v}
  have ct : U.card+2=Z.card := (removePair G Z x y hx hy ne no).1
  have uu : u ∈ U := mem_sdiff.mpr ⟨hu,by simp [diff.1.symm,yu.symm]⟩
  have vu : v ∈ U := mem_sdiff.mpr ⟨hv,by simp [diff.2.symm,yv.symm]⟩
  have r := removePair G U u v uu vu uv miss
  have rc : R.card+2=U.card := r.1
  have rn : R.card=5 := by omega
  have vol : (∑ i ∈ U, (U.filter (G.Adj i)).card)=(∑ i ∈ R, (R.filter (G.Adj i)).card)+2*((R.filter (G.Adj u)).card+(R.filter (G.Adj v)).card) := r.2.2.2.1
  change (∑ i ∈ U, (U.filter (G.Adj i)).card) ≤ 10 at small
  have rz : R ⊆ Z := sdiff_subset.trans sdiff_subset
  have rdom (i : (Fin 25)) (hi : i ∈ R) : G.Adj u i ∨ G.Adj v i := by
    have ip := (mem_sdiff.mp hi).2
    simp only [mem_insert,mem_singleton,not_or] at ip
    exact cov i (rz hi) ip.1 ip.2
  have touch : R ⊆ R.filter (G.Adj u) ∪ R.filter (G.Adj v) := fun i hi =>
    mem_union.mpr ((rdom i hi).imp (fun h => mem_filter.mpr ⟨hi,h⟩) (fun h => mem_filter.mpr ⟨hi,h⟩))
  have atleast : R.card ≤ (R.filter (G.Adj u)).card+(R.filter (G.Adj v)).card := (card_le_card touch).trans (card_union_le _ _)
  have empty : (∑ i ∈ R, (R.filter (G.Adj i)).card)=0 := by omega
  have dn2 (a : (Fin 25)) (az : a ∈ Z) (ar : a ∉ R) : 2 ≤ (R.filter (G.Adj a)).card := by
    have d := volUnion G R {a} (disjoint_singleton_right.mpr ar)
    have h := test (R ∪ {a}) (union_subset rz (singleton_subset_iff.mpr az))
    rw [card_union_of_disjoint (disjoint_singleton_right.mpr ar),card_singleton] at h
    rw [sum_singleton,sum_singleton,empty,show (({a} : Finset (Fin 25)).filter (G.Adj a)).card=0 by simp] at d
    omega
  have main (a b : (Fin 25)) (az : a ∈ Z) (bz : b ∈ Z) (ar : a ∉ R) (br : b ∉ R)
      (ab : a ≠ b) (ind : ¬ G.Adj a b) : 5 ≤ (R.filter (G.Adj a)).card+(R.filter (G.Adj b)).card := by
    have dis : Disjoint R {a,b} := disjoint_left.mpr fun i hi h => by
      rcases mem_insert.mp h with h|h
      · exact ar (h ▸ hi)
      · exact br ((mem_singleton.mp h) ▸ hi)
    have d := volUnion G R {a,b} dis
    have h := test (R ∪ {a,b}) (union_subset rz (insert_subset az (singleton_subset_iff.mpr bz)))
    rw [card_union_of_disjoint dis,card_pair ab] at h
    have rev : ¬ G.Adj b a := fun ba => ind ba.symm
    rw [sum_pair ab,sum_pair ab,empty,show (({a,b} : Finset (Fin 25)).filter (G.Adj a)).card=0 by simp [ind],
      show (({a,b} : Finset (Fin 25)).filter (G.Adj b)).card=0 by simp [rev]] at d
    omega
  have big (a b : (Fin 25)) (bz : b ∈ Z) (br : b ∉ R) (large : 3 ≤ (R.filter (G.Adj a)).card)
      (little : (R.filter (G.Adj b)).card ≤ 2)
      (hit : ∀ i ∈ R, G.Adj a i ∨ G.Adj b i)
      (meet : G.Adj x a ∨ G.Adj y a) (xb : x ≠ b) (yb : y ≠ b) : False := by
    have work (p : (Fin 25)) (pz : p ∈ Z) (pr : p ∉ R) (pb : p ≠ b) (pa : G.Adj p a) : False := by
      have ds : Disjoint (R.filter (G.Adj p)) (R.filter (G.Adj a)) :=
        disjoint_left.mpr fun i hi hj => clash p a i pa (mem_filter.mp hi).2 (mem_filter.mp hj).2
      have ub : (R.filter (G.Adj p)).card+(R.filter (G.Adj a)).card ≤ R.card := by
        rw [← card_union_of_disjoint ds]
        exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have pos := dn2 p pz pr
      have nb : ¬ G.Adj p b := by
        intro e
        obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (R.filter (G.Adj p)).card by
          omega)
        obtain ⟨ir,pi⟩ := mem_filter.mp hi
        exact (hit i ir).elim (clash p a i pa pi) (clash p b i e pi)
      have := main p b pz bz pr br pb nb
      omega
    exact meet.elim (work x hx (by simp [R,U]) xb) (work y hy (by simp [R,U]) yb)
  by_cases a : 3 ≤ (R.filter (G.Adj u)).card
  · exact big u v hv (by simp [R]) a (by omega) rdom (dom u hu diff.1.symm yu.symm) diff.2 yv
  · exact big v u hu (by simp [R]) (by omega) (by omega) (fun i hi => (rdom i hi).symm)
      (dom v hv diff.2.symm yv.symm) diff.1 yu

/- The low neighbors of a common neighbor lie in the zero set. -/
set_option maxHeartbeats 24000000 in
lemma twinLinks (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (hw : H ⊆ W) (two : H.card=2)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z) :
    let L := W \ H
    let k := fun i => (H.filter (G.Adj i)).card
    let q := fun i => (W.filter (G.Adj i)).card
    let Z := L.filter fun i => k i=0
    ∀ i ∈ L, k i=2 → (Z.filter (G.Adj i)).card+2=q i ∧ (q i=4 →
      ∃ x ∈ Z, ∃ y ∈ Z, G.Adj i x ∧ G.Adj i y ∧ x ≠ y ∧ ¬ G.Adj x y ∧
        ∀ j ∈ Z, j ≠ x → j ≠ y → G.Adj x j ∨ G.Adj y j) := by
  intro L k q Z
  have part (i : (Fin 25)) : (L.filter (G.Adj i)).card + k i = q i := by
    simp only [k,q,L,card_filter]
    exact sum_sdiff hw
  have none (i : (Fin 25)) (hi : i ∈ Z) (h : (Fin 25)) (hh : h ∈ H) (ih : G.Adj i h) : False := by
    have a : k i = 0 := (mem_filter.mp hi).2
    have b : 0 < k i := card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,ih⟩⟩
    omega
  intro i hi two'
  have allH : H.filter (G.Adj i) = H :=
    eq_of_subset_of_card_le (filter_subset _ _) (by change H.card ≤ k i; omega)
  have eq : L.filter (G.Adj i) = Z.filter (G.Adj i) := by
    refine Subset.antisymm ?_ (filter_subset_filter _ (filter_subset _ _))
    intro j hj
    obtain ⟨jl,ij⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨jl,card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)⟩,ij⟩
    intro h hh jh
    have ih := (mem_filter.mp (show h ∈ H.filter (G.Adj i) by rw [allH]; exact hh)).2
    exact tri _ (is3Clique_triple_iff.mpr ⟨ij,ih,jh⟩)
  have link : (Z.filter (G.Adj i)).card+2 = q i := by
    have a := part i
    have : (L.filter (G.Adj i)).card = (Z.filter (G.Adj i)).card := congrArg card eq
    omega
  refine ⟨link,?_⟩
  intro four
  have two : (Z.filter (G.Adj i)).card = 2 := by omega
  obtain ⟨x,hn⟩ := card_pos.mp (show 0 < (Z.filter (G.Adj i)).card by omega)
  obtain ⟨hx,ix⟩ := mem_filter.mp hn
  refine ⟨x,hx,?_⟩
  let N := Z.filter (G.Adj i)
  have xn : x ∈ N := mem_filter.mpr ⟨hx,ix⟩
  have size : (N.erase x).card=1 := by rw [card_erase_of_mem xn,show N.card=2 from two]
  obtain ⟨y,e⟩ := card_eq_one.mp size
  obtain ⟨yx,yn⟩ := mem_erase.mp (show y ∈ N.erase x by rw [e]; simp)
  obtain ⟨hy,iy⟩ := mem_filter.mp yn
  refine ⟨y,hy,ix,iy,yx.symm,fun xy => tri _ (is3Clique_triple_iff.mpr ⟨ix,iy,xy⟩),?_⟩
  have cases (j : (Fin 25)) (hj : j ∈ N) : j=x ∨ j=y := by
    by_cases t : j=x
    · exact .inl t
    exact .inr (mem_singleton.mp (show j ∈ ({y} : Finset (Fin 25)) by rw [← e]; exact mem_erase.mpr ⟨t,hj⟩))
  intro j hj jx jy
  have ji : j ≠ i := by
    have : k j = 0 := (mem_filter.mp hj).2
    intro u
    rw [u] at this
    omega
  have non : ¬G.Adj i j := fun ij =>
    (cases j (mem_filter.mpr ⟨hj,ij⟩)).elim jx jy
  obtain ⟨w,ww,iw,jw⟩ := common i (mem_sdiff.mp hi).1 j
    (mem_sdiff.mp (mem_filter.mp hj).1).1 ji.symm non
  have wn : w ∈ N := by
    unfold N
    rw [← eq]
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ww,fun wh => none j hj w wh jw⟩,iw⟩
  rcases cases w wn with rfl|rfl
  · exact .inl jw.symm
  · exact .inr jw.symm

/- All three common neighbors would have to use the same two vertices. -/
set_option maxHeartbeats 24000000 in
lemma twinObstruction (G : SimpleGraph (Fin 25)) (Z T : Finset (Fin 25)) (nz : Z.card=9) (nt : T.card=3)
    (tri : G.CliqueFree 3)
    (test : ∀ A ⊆ Z, 6*A.card ≤ 32+∑ i ∈ A, (A.filter (G.Adj i)).card)
    (room : ∀ i ∈ Z, (Z.filter (G.Adj i)).card+(T.filter (G.Adj i)).card ≤ 6)
    (pairs : ∀ i ∈ T, ∃ x ∈ Z, ∃ y ∈ Z, G.Adj i x ∧ G.Adj i y ∧ x ≠ y ∧ ¬ G.Adj x y ∧
        ∀ j ∈ Z, j ≠ x → j ≠ y → G.Adj x j ∨ G.Adj y j)
    (x y : (Fin 25)) (hx : x ∈ Z) (hy : y ∈ Z) (ne : x ≠ y) (no : ¬ G.Adj x y)
    (dom : ∀ i ∈ Z, i ≠ x → i ≠ y → G.Adj x i ∨ G.Adj y i)
    (small : (∑ i ∈ Z \ {x,y}, ((Z \ {x,y}).filter (G.Adj i)).card) ≤ 10) : False := by
  have all (a b : (Fin 25)) (ha : a ∈ Z) (hb : b ∈ Z) (ab : a ≠ b) (miss : ¬ G.Adj a b)
      (hit : ∀ i ∈ Z, i ≠ a → i ≠ b → G.Adj a i ∨ G.Adj b i)
      (bound : (∑ i ∈ Z \ {a,b}, ((Z \ {a,b}).filter (G.Adj i)).card) ≤ 10) : (Z.filter (G.Adj a)).card ≤ 3 := by
    have eq : T.filter (G.Adj a)=T := by
      refine filter_eq_self.mpr ?_
      intro i hi
      obtain ⟨u,hu,v,hv,iu,iv,uv,n,c⟩ := pairs i hi
      rcases uniquePair G Z nz tri test a b ha hb ab miss hit bound u v hu hv uv n c with h|h
      · exact h.symm ▸ iu.symm
      · exact h.symm ▸ iv.symm
    have e : (T.filter (G.Adj a)).card=3 := (congrArg card eq).trans nt
    have := room a ha
    omega
  have xle := all x y hx hy ne no dom small
  have yle := all y x hy hx ne.symm (fun h => no h.symm) (fun i hi iy ix => (dom i hi ix iy).symm)
    (by rw [pair_comm y x]; exact small)
  have sub : Z \ {x,y} ⊆ Z.filter (G.Adj x) ∪ Z.filter (G.Adj y) := by
    intro i hi
    obtain ⟨iz,ip⟩ := mem_sdiff.mp hi
    simp only [mem_insert,mem_singleton,not_or] at ip
    exact mem_union.mpr ((dom i iz ip.1 ip.2).imp (fun h => mem_filter.mpr ⟨iz,h⟩)
      (fun h => mem_filter.mpr ⟨iz,h⟩))
  have ub : (Z \ {x,y}).card ≤ (Z.filter (G.Adj x)).card+(Z.filter (G.Adj y)).card := (card_le_card sub).trans (card_union_le _ _)
  have := (removePair G Z x y hx hy ne no).1
  omega

/- Necessary patterns in the case of two independent high vertices. -/
set_option maxHeartbeats 24000000 in
lemma twoSharp (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (minimum : ∀ i ∈ W, 4 ≤ (W.filter (G.Adj i)).card)
    (cap : ∀ i ∈ W, (W.filter (G.Adj i)).card ≤ 7)
    (score : ∀ i ∈ W, (W.filter (G.Adj i)).card = 7 →
      56 + 2 * (∑ j ∈ W.filter (G.Adj i), (W.filter (G.Adj j)).card) ≤
      ∑ j ∈ W, (W.filter (G.Adj j)).card)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    H.card=2 → (∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) →
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let T := L.filter fun i => k i=2
    let S := L.filter fun i => k i=1
    let Z := L.filter fun i => k i=0
    S.card+2*T.card=14 ∧ Z.card=6+T.card ∧
    42 + (∑ i ∈ T, q i) ≤ ∑ i ∈ Z, q i ∧
    (T.card=6 ∨ T.card=7) ∧ (∀ i ∈ T, 5 ≤ q i) ∧
    (∀ i ∈ Z, 5 ≤ q i) ∧ (T.card=6 → (∀ i ∈ T, q i=5) ∧ (∀ i ∈ Z, q i=6)) := by
  intro H two free L q k T S Z
  have hw : H ⊆ W := filter_subset _ _
  have full (i : (Fin 25)) (hi : i ∈ H) : q i=7 := (mem_filter.mp hi).2
  have lo (i : (Fin 25)) (hi : i ∈ L) : 4 ≤ q i := minimum i (mem_sdiff.mp hi).1
  have ub (i : (Fin 25)) (hi : i ∈ L) : q i ≤ 6 := by
    have w := mem_sdiff.mp hi
    have u : q i ≤ 7 := cap i w.1
    have ne : q i ≠ 7 := fun e => w.2 (mem_filter.mpr ⟨w.1,e⟩)
    omega
  have ks (i : (Fin 25)) (_ : i ∈ L) : k i ≤ 2 :=
    (card_filter_le H (G.Adj i)).trans two.le
  have zH (i : (Fin 25)) (hi : i ∈ H) : k i=0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
  have n : L.card=20 := by
    have z : L.card+H.card=22 := (card_sdiff_add_card_eq_card hw).trans size
    omega
  have total : (∑ i ∈ L, q i)+14=∑ i ∈ W, q i := by
    have a := sum_sdiff hw (f := q)
    rw [sum_congr (show H=H from rfl) full,sum_const,smul_eq_mul,two] at a
    exact a
  have cross : ∑ i ∈ L, k i = 14 := by
    have a : (∑ i ∈ L, k i) + (∑ i ∈ H, k i) = ∑ i ∈ H, q i := countInside G W H hw
    rw [sum_eq_zero zH,add_zero,sum_congr (show H=H from rfl) full,sum_const,smul_eq_mul,two] at a
    exact a
  have split (p : (Fin 25) → ℕ) :
      (∑ i ∈ Z, p i)+(∑ i ∈ S, p i)+(∑ i ∈ T, p i) = ∑ i ∈ L, p i := by
    simp only [Z,S,T,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := ks i hi
    split_ifs <;> omega
  have counts := split (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one,n] at counts
  have count := split k
  have zero : ∀ i ∈ Z, k i=0 := fun i hi => (mem_filter.mp hi).2
  have one : ∀ i ∈ S, k i=1 := fun i hi => (mem_filter.mp hi).2
  have both : ∀ i ∈ T, k i=2 := fun i hi => (mem_filter.mp hi).2
  rw [sum_eq_zero zero,sum_congr (show S=S from rfl) one,sum_congr (show T=T from rfl) both,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,cross] at count
  have charge := sum_le_sum (s := H) fun h hh => score h (hw hh) (full h hh)
  change (∑ h ∈ H, (56+2*(∑ i ∈ W.filter (G.Adj h), q i))) ≤
    ∑ _ ∈ H, ∑ i ∈ W, q i at charge
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,two,← mul_sum] at charge
  have exchange : (∑ h ∈ H, ∑ i ∈ W.filter (G.Adj h), q i) = ∑ i ∈ L, k i*q i := by
    have u := sum_sdiff hw (f := fun i => k i*q i)
    rw [sum_eq_zero (s := H) (f := fun i => k i*q i) (fun i hi => by rw [zH i hi,zero_mul]),add_zero] at u
    rw [show (∑ i ∈ L, k i*q i) = ∑ i ∈ W, k i*q i from u]
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [G.adj_comm _ i,← sum_filter,sum_const,smul_eq_mul]
    rfl
  rw [exchange] at charge
  have price : 42 + (∑ i ∈ T, q i) ≤ ∑ i ∈ Z, q i := by
    have a := split (fun i => k i*q i)
    rw [sum_eq_zero (s := Z) (f := fun i => k i*q i) (fun i hi => by rw [zero i hi,zero_mul]),
      sum_congr (show S=S from rfl) (fun i hi => show k i*q i=q i by rw [one i hi,one_mul]),
      sum_congr (show T=T from rfl) (fun i hi => show k i*q i=2*q i by rw [both i hi]),← mul_sum] at a
    have b := split q
    change 0 + (∑ i ∈ S, q i) + 2*(∑ i ∈ T, q i) = ∑ i ∈ L, k i*q i at a
    omega
  have upper (X : Finset (Fin 25)) (xs : X ⊆ L) : (∑ i ∈ X, q i) ≤ 6*X.card := by
    have a := sum_le_sum (s := X) fun i hi => ub i (xs hi)
    rw [sum_const,smul_eq_mul,mul_comm] at a
    exact a
  have z := upper Z (filter_subset _ _)
  have s := upper S (filter_subset _ _)
  have t := sum_le_sum (s := T) fun i hi => lo i (mem_filter.mp hi).1
  rw [sum_const,smul_eq_mul] at t
  have cs : S.card+2*T.card=14 := by omega
  have cz : Z.card=6+T.card := by omega
  have balance := split q
  have atLeast (A : Finset (Fin 25)) (p : (Fin 25) → ℕ) (d : ℕ) (lb : ∀ i ∈ A, d ≤ p i)
      (i : (Fin 25)) (hi : i ∈ A) : A.card*d+p i ≤ (∑ j ∈ A, p j)+d := by
    have b := sum_le_sum (s := A.erase i) fun j hj => lb j (mem_erase.mp hj).2
    have c := sum_erase_add A p hi
    have e := sum_erase_add A (fun _ => d) hi
    simp only [sum_const,smul_eq_mul] at b e
    omega
  have atMost (A : Finset (Fin 25)) (al : A ⊆ L) (i : (Fin 25)) (hi : i ∈ A) :
      (∑ j ∈ A, q j)+6 ≤ 6*A.card+q i := by
    have u := upper (A.erase i) ((erase_subset _ _).trans al)
    have h := sum_erase_add A q hi
    rw [card_erase_of_mem hi] at u
    have := card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
    omega
  have none : ¬ ∃ i ∈ T, q i=4 := by
    rintro ⟨i,hi,qi⟩
    have links := twinLinks G W H hw two tri common
    obtain ⟨x,hx,y,hy,_,_,ne,no,dom⟩ := (links i (mem_filter.mp hi).1 (both i hi)).2 qi
    obtain ⟨m,hm⟩ := twice G W
    change (∑ j ∈ W, q j)=2*m at hm
    let B := m-32
    have sumW : (∑ j ∈ W, q j)=2*B+64 := by unfold B; omega
    have cuts := columnBound G W H Z S hw two tri (filter_subset _ _) (filter_subset _ _)
      zero one full free hard B sumW
    have zt (j : (Fin 25)) (hj : j ∈ Z) : (Z.filter (G.Adj j)).card+(S.filter (G.Adj j)).card+(T.filter (G.Adj j)).card=q j := by
      have a := split (fun i => if G.Adj j i then 1 else 0)
      have b : (L.filter (G.Adj j)).card + k j=q j := by
        simp only [k,q,L,card_filter]
        exact sum_sdiff hw
      simp only [← card_filter] at a
      rw [zero j hj,add_zero] at b
      exact a.trans b
    have inc : (∑ j ∈ Z, (Z.filter (G.Adj j)).card)+(∑ j ∈ Z, (S.filter (G.Adj j)).card)+(∑ j ∈ T, q j)=(∑ j ∈ Z, q j)+2*T.card := by
      have e := sum_congr (show Z=Z from rfl) zt
      rw [sum_add_distrib,sum_add_distrib,swapDN G Z T] at e
      change (∑ j ∈ Z, (Z.filter (G.Adj j)).card)+(∑ j ∈ Z, (S.filter (G.Adj j)).card)+(∑ j ∈ T, (Z.filter (G.Adj j)).card)=(∑ j ∈ Z, q j) at e
      have f := sum_congr (show T=T from rfl) fun j hj => (links j (mem_filter.mp hj).1 (both j hj)).1
      rw [sum_add_distrib,sum_const,smul_eq_mul] at f
      change (∑ j ∈ T, (Z.filter (G.Adj j)).card)+T.card*2=∑ j ∈ T, q j at f
      omega
    have allQ : (∑ j ∈ Z, q j)+(∑ j ∈ S, q j)+(∑ j ∈ T, q j)=2*B+50 := by omega
    have bound := pairVolume G Z S q B T.card (∑ j ∈ T, q j) tri x y hx hy ne no dom
      (fun A az => (cuts A az).2) (fun j hj => by have := zt j hj; omega) cz cs allQ inc
    let U := Z \ {x,y}
    change (∑ j ∈ U, (U.filter (G.Adj j)).card)+30+4*T.card+2*(S.card-7) ≤ (∑ j ∈ Z, q j) at bound
    have gain : (∑ j ∈ U, q j) ≤ B+∑ j ∈ U, (U.filter (G.Adj j)).card := (cuts U sdiff_subset).1
    have erase : (∑ j ∈ U, q j)+q x+q y=∑ j ∈ Z, q j :=
      (removePair G Z x y hx hy ne no).2.2.2.2.1 q
    have ux := ub x (mem_filter.mp hx).1
    have uy := ub y (mem_filter.mp hy).1
    have nt : T.card=3 := by omega
    have nz : Z.card=9 := by omega
    have top : B=32 := by omega
    have tight : (∑ j ∈ U, (U.filter (G.Adj j)).card) ≤ 10 := by omega
    have six (j : (Fin 25)) (hj : j ∈ Z) : q j=6 := by
      have := atMost Z (filter_subset _ _) j hj
      have := ub j (mem_filter.mp hj).1
      omega
    refine twinObstruction G Z T nz nt tri ?_ ?_ ?_ x y hx hy ne no dom tight
    · intro A az
      have a : (∑ j ∈ A, q j) ≤ B+∑ j ∈ A, (A.filter (G.Adj j)).card := (cuts A az).1
      rw [sum_congr (show A=A from rfl) (fun j hj => six j (az hj)),sum_const,smul_eq_mul] at a
      omega
    · intro j hj
      have := zt j hj
      have := six j hj
      omega
    · intro j hj
      refine (links j (mem_filter.mp hj).1 (both j hj)).2 ?_
      change q j=4
      have := atLeast T q 4 (fun k hk => lo k (mem_filter.mp hk).1) j hj
      have := lo j (mem_filter.mp hj).1
      omega
  have five (i : (Fin 25)) (hi : i ∈ T) : 5 ≤ q i := by
    have a : q i ≠ 4 := fun h => none ⟨i,hi,h⟩
    have b := lo i (mem_filter.mp hi).1
    omega
  have a := sum_le_sum five
  rw [sum_const,smul_eq_mul] at a
  refine ⟨cs,cz,price,by omega,five,?_,?_⟩
  · intro i hi
    have := atMost Z (filter_subset _ _) i hi
    omega
  · intro six
    constructor
    · intro i hi
      have := atLeast T q 5 five i hi
      have := five i hi
      omega
    · intro i hi
      have := atMost Z (filter_subset _ _) i hi
      have := ub i (mem_filter.mp hi).1
      omega

/- Extend an independent low set and then add a vertex of the zero set. -/
set_option maxHeartbeats 24000000 in
lemma outsideTest (G : SimpleGraph (Fin 25)) (W H Z : Finset (Fin 25)) (hw : H ⊆ W) (two : H.card=2)
    (zs : Z ⊆ W \ H) (zero : ∀ i ∈ Z, (H.filter (G.Adj i)).card=0)
    (full : ∀ i ∈ H, (W.filter (G.Adj i)).card=7) (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34)
    (A : Finset (Fin 25)) (az : A ⊆ W \ H) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j)
    (w : (Fin 25)) (wz : w ∈ Z) (wa : w ∉ A) :
    (∑ i ∈ A, (W.filter (G.Adj i)).card)+(W.filter (G.Adj w)).card ≤ ((∑ i ∈ W, (W.filter (G.Adj i)).card)-64)/2+2*(A.filter (G.Adj w)).card+2*(∑ i ∈ A, (H.filter (G.Adj i)).card) := by
  have dis : Disjoint H A := disjoint_left.mpr fun i ih ia => (mem_sdiff.mp (az ia)).2 ih
  have aw : A ⊆ W := az.trans sdiff_subset
  have ww := mem_sdiff.mp (zs wz)
  have first := addFree G W H A hw aw dis ind
  have u : (∑ i ∈ H, (H.filter (G.Adj i)).card) = 0 :=
    sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
  have a : (∑ j ∈ W \ H, (H.filter (G.Adj j)).card) + (∑ i ∈ H, (H.filter (G.Adj i)).card) = ∑ i ∈ H, (W.filter (G.Adj i)).card := countInside G W H hw
  rw [u,sum_congr (show H=H from rfl) full,sum_const,smul_eq_mul,two] at a
  have s := union_subset hw aw
  have ws := singleton_subset_iff.mpr ww.1
  have dw : Disjoint (H ∪ A) {w} := disjoint_singleton_right.mpr fun h =>
    (mem_union.mp h).elim ww.2 wa
  have next := addFree G W (H ∪ A) {w} s ws dw (by simp)
  rw [sum_singleton,sum_singleton,addDN G H A dis w,zero w wz] at next
  let U := (H ∪ A) ∪ {w}
  have ct := OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.cut G W U (union_subset s ws)
  let c := fun i => decide (i ∈ U)
  have bad : 34 < ∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0 :=
    lt_of_not_ge fun h => hard ⟨c,h⟩
  change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) +
      2*(∑ j ∈ W \ ((H ∪ A) ∪ {w}), (((H ∪ A) ∪ {w}).filter (G.Adj j)).card) = ∑ i ∈ W, (W.filter (G.Adj i)).card at ct
  obtain ⟨m,hm⟩ := twice G W
  change (∑ i ∈ W, (W.filter (G.Adj i)).card)=2*m at hm
  omega

/- Two disjoint open neighborhoods would use too much of the degree sum. -/
set_option maxHeartbeats 24000000 in
lemma fiveNeighbors (G : SimpleGraph (Fin 25)) (Z : Finset (Fin 25)) (tri : G.CliqueFree 3)
    (n : Z.card=12 ∨ Z.card=13) (ub : ∀ i ∈ Z, (Z.filter (G.Adj i)).card ≤ 5)
    (localBound : ∀ x ∈ Z, (Z.filter (G.Adj x)).card=5 →
      (Z.card=12 → (∑ i ∈ Z, (Z.filter (G.Adj i)).card) ≤ 49) ∧
      (Z.card=13 → (∑ i ∈ Z, (Z.filter (G.Adj i)).card) ≤ 56) ∧
      ∃ p, G.Adj p x ∧ (Z.filter (G.Adj p)).card + 9 ≤ Z.card ∧
        ∀ j ∈ Z, j ≠ x → ¬ G.Adj x j →
          3 ≤ ((Z.filter (G.Adj x)).filter (G.Adj j)).card + (if G.Adj p j then 1 else 0)) :
    ∀ x ∈ Z, (Z.filter (G.Adj x)).card ≤ 4 := by
  have bound (x : (Fin 25)) (hx : x ∈ Z) (d : (Z.filter (G.Adj x)).card=5) :
      let A := Z.filter (G.Adj x)
      2*Z.card ≤ 3+(∑ i ∈ A, (Z.filter (G.Adj i)).card) ∧
      ∀ j ∈ Z, j ≠ x → ¬ G.Adj x j → 2 ≤ (A.filter (G.Adj j)).card := by
    intro A
    obtain ⟨_,_,p,px,sz,hit⟩ := localBound x hx d
    have h (j : (Fin 25)) (hj : j ∈ Z \ insert x A) :
        3 ≤ (A.filter (G.Adj j)).card + (if G.Adj p j then 1 else 0) := by
      obtain ⟨jz,ja⟩ := mem_sdiff.mp hj
      exact hit j jz (fun e => ja (mem_insert.mpr (.inl e)))
        (fun e => ja (mem_insert.mpr (.inr (mem_filter.mpr ⟨jz,e⟩))))
    have ax : x ∉ A := by simp [A]
    have ins : insert x A ⊆ Z := insert_subset hx (filter_subset _ _)
    have sum := sum_le_sum h
    rw [sum_const,smul_eq_mul,sum_add_distrib] at sum
    have a := sum_sdiff ins (f := fun j => (A.filter (G.Adj j)).card)
    have b := sum_sdiff ins (f := fun j => if G.Adj p j then 1 else 0)
    have deg : (A.filter (G.Adj x)).card=5 := by simp [A,filter_filter]; exact d
    rw [sum_insert ax,deg,swapDN G Z A] at a
    rw [sum_insert ax,if_pos px] at b
    have card := card_sdiff_add_card_eq_card ins
    have ca : A.card=5 := d
    rw [card_insert_of_notMem ax,ca] at card
    rw [card_filter] at sz
    refine ⟨by omega,?_⟩
    intro j hj jx no
    have v : 3 ≤ (A.filter (G.Adj j)).card + (if G.Adj p j then 1 else 0) := hit j hj jx no
    split_ifs at v <;> omega
  intro x hx
  by_contra! bad
  have dx : (Z.filter (G.Adj x)).card=5 := by have := ub x hx; omega
  let A := Z.filter (G.Adj x)
  have ha : 2*Z.card ≤ 3+(∑ i ∈ A, (Z.filter (G.Adj i)).card) := (bound x hx dx).1
  have ca : A.card=5 := dx
  obtain ⟨y,hy,dy⟩ : ∃ y ∈ A, (Z.filter (G.Adj y)).card=5 := by
    by_contra! no
    have low := sum_le_sum (s := A) fun i hi =>
      show (Z.filter (G.Adj i)).card ≤ 4 by
        have := ub i (mem_filter.mp hi).1
        have := no i hi
        omega
    rw [sum_const,smul_eq_mul,ca] at low
    omega
  obtain ⟨yz,xy⟩ := mem_filter.mp hy
  let C := Z.filter (G.Adj y)
  have hc : 2*Z.card ≤ 3+(∑ i ∈ C, (Z.filter (G.Adj i)).card) := (bound y yz dy).1
  have cc : C.card=5 := dy
  have dis : Disjoint A C := disjoint_left.mpr fun i ia ic =>
    tri _ (is3Clique_triple_iff.mpr ⟨xy,(mem_filter.mp ia).2,(mem_filter.mp ic).2⟩)
  have sub : A ∪ C ⊆ Z := union_subset (filter_subset _ _) (filter_subset _ _)
  have rest (i : (Fin 25)) (hi : i ∈ Z \ (A ∪ C)) : 4 ≤ (Z.filter (G.Adj i)).card := by
    obtain ⟨iz,out⟩ := mem_sdiff.mp hi
    have ia : i ∉ A := fun h => out (mem_union.mpr (.inl h))
    have ic : i ∉ C := fun h => out (mem_union.mpr (.inr h))
    have ix : i ≠ x := fun e => ic (e.symm ▸ (show x ∈ C from mem_filter.mpr ⟨hx,xy.symm⟩))
    have iy : i ≠ y := fun e => ia (e.symm ▸ hy)
    have a : 2 ≤ (A.filter (G.Adj i)).card := (bound x hx dx).2 i iz ix (fun h => ia (mem_filter.mpr ⟨iz,h⟩))
    have b : 2 ≤ (C.filter (G.Adj i)).card := (bound y yz dy).2 i iz iy (fun h => ic (mem_filter.mpr ⟨iz,h⟩))
    have u : ((A ∪ C).filter (G.Adj i)).card ≤ (Z.filter (G.Adj i)).card := card_le_card (filter_subset_filter _ sub)
    rw [addDN G A C dis] at u
    omega
  have r := sum_le_sum rest
  rw [sum_const,smul_eq_mul] at r
  have total := sum_sdiff sub (f := fun i => (Z.filter (G.Adj i)).card)
  rw [sum_union dis] at total
  have count := card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint dis,ca,cc] at count
  obtain ⟨u,v,_⟩ := localBound x hx dx
  rcases n with n|n
  · have := u n
    omega
  · have := v n
    omega

/- Six common neighbors are necessary for two independent high vertices. -/
set_option maxHeartbeats 24000000 in
lemma twoSix (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (minimum : ∀ i ∈ W, 4 ≤ (W.filter (G.Adj i)).card)
    (cap : ∀ i ∈ W, (W.filter (G.Adj i)).card ≤ 7)
    (score : ∀ i ∈ W, (W.filter (G.Adj i)).card = 7 →
      56 + 2 * (∑ j ∈ W.filter (G.Adj i), (W.filter (G.Adj j)).card) ≤
      ∑ j ∈ W, (W.filter (G.Adj j)).card)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    H.card=2 → (∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) →
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let T := L.filter fun i => k i=2
    let S := L.filter fun i => k i=1
    let Z := L.filter fun i => k i=0
    T.card=6 ∧ S.card=2 ∧ Z.card=12 ∧
    (∀ i ∈ T, q i=5) ∧ (∀ i ∈ Z, q i=6) ∧
    (∀ i ∈ Z, (Z.filter (G.Adj i)).card ≤ 4) ∧ (∀ i ∈ S, (S.filter (G.Adj i)).card=1) ∧
    ((∑ i ∈ S, q i)=10 ∨ (∑ i ∈ S, q i)=12) ∧
    (∑ i ∈ Z, (Z.filter (G.Adj i)).card)+(∑ i ∈ S, q i)=58 := by
  intro H two free L q k T S Z
  have hw : H ⊆ W := filter_subset _ _
  have full (i : (Fin 25)) (hi : i ∈ H) : q i=7 := (mem_filter.mp hi).2
  have lo (i : (Fin 25)) (hi : i ∈ L) : 4 ≤ q i := minimum i (mem_sdiff.mp hi).1
  have ub (i : (Fin 25)) (hi : i ∈ L) : q i ≤ 6 := by
    have w := mem_sdiff.mp hi
    have u : q i ≤ 7 := cap i w.1
    have ne : q i ≠ 7 := fun e => w.2 (mem_filter.mpr ⟨w.1,e⟩)
    omega
  have ks (i : (Fin 25)) (_ : i ∈ L) : k i ≤ 2 :=
    (card_filter_le H (G.Adj i)).trans two.le
  have zH (i : (Fin 25)) (hi : i ∈ H) : k i=0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
  have n : L.card=20 := by
    have z : L.card+H.card=22 := (card_sdiff_add_card_eq_card hw).trans size
    omega
  have total : (∑ i ∈ L, q i)+14=∑ i ∈ W, q i := by
    have a := sum_sdiff hw (f := q)
    rw [sum_congr (show H=H from rfl) full,sum_const,smul_eq_mul,two] at a
    exact a
  have split (p : (Fin 25) → ℕ) :
      (∑ i ∈ Z, p i)+(∑ i ∈ S, p i)+(∑ i ∈ T, p i) = ∑ i ∈ L, p i := by
    simp only [Z,S,T,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := ks i hi
    split_ifs <;> omega
  have zero : ∀ i ∈ Z, k i=0 := fun i hi => (mem_filter.mp hi).2
  have one : ∀ i ∈ S, k i=1 := fun i hi => (mem_filter.mp hi).2
  have both : ∀ i ∈ T, k i=2 := fun i hi => (mem_filter.mp hi).2
  have upper (X : Finset (Fin 25)) (xs : X ⊆ L) : (∑ i ∈ X, q i) ≤ 6*X.card := by
    have a := sum_le_sum (s := X) fun i hi => ub i (xs hi)
    rw [sum_const,smul_eq_mul,mul_comm] at a
    exact a
  have z := upper Z (filter_subset _ _)
  have s := upper S (filter_subset _ _)
  obtain ⟨cs,cz,price,types,five,_,atSix⟩ := twoSharp G W size tri common minimum cap score hard two free
  change S.card+2*T.card=14 at cs
  change Z.card=6+T.card at cz
  change 42+(∑ i ∈ T, q i) ≤ ∑ i ∈ Z, q i at price
  change T.card=6 ∨ T.card=7 at types
  change ∀ i ∈ T, 5 ≤ q i at five
  change T.card=6 → (∀ i ∈ T, q i=5) ∧ (∀ i ∈ Z, q i=6) at atSix
  have tl : T ⊆ L := filter_subset _ _
  have sl : S ⊆ L := filter_subset _ _
  have zl : Z ⊆ L := filter_subset _ _
  have links := twinLinks G W H hw two tri common
  have parts (i : (Fin 25)) (_ : i ∈ L) : (Z.filter (G.Adj i)).card+(S.filter (G.Adj i)).card+(T.filter (G.Adj i)).card+k i=q i := by
    have a := split (fun j => if G.Adj i j then 1 else 0)
    have b : (L.filter (G.Adj i)).card + k i=q i := by
      simp only [k,q,L,card_filter]
      exact sum_sdiff hw
    simp only [← card_filter] at a
    exact (congrArg (· + k i) a).trans b
  have tpl (p : (Fin 25)) (hp : p ∈ T) : (Z.filter (G.Adj p)).card+2=q p := (links p (tl hp) (both p hp)).1
  have quiet (p : (Fin 25)) (hp : p ∈ T) : (S.filter (G.Adj p)).card=0 := by
    have := tpl p hp
    have := both p hp
    have := parts p (tl hp)
    omega
  have meet (i : (Fin 25)) (il : i ∈ L) (h : (Fin 25)) (hh : h ∈ H) (no : ¬ G.Adj i h) :
      ∃ j ∈ L, G.Adj i j ∧ G.Adj j h := by
    obtain ⟨j,jw,ij,hj⟩ := common i (mem_sdiff.mp il).1 h (hw hh)
      (fun e => (mem_sdiff.mp il).2 (e ▸ hh)) no
    exact ⟨j,mem_sdiff.mpr ⟨jw,fun jh => free h hh j jh hj⟩,ij,hj.symm⟩
  have fromS (i : (Fin 25)) (hi : i ∈ S) : (S.filter (G.Adj i)).card=1 ∧ (Z.filter (G.Adj i)).card+2=q i := by
    have absent : H.filter (G.Adj i) ⊂ H := by
      refine ⟨filter_subset _ _,?_⟩
      intro sub
      have a : H.card ≤ k i := card_le_card sub
      have := one i hi
      omega
    have none : (T.filter (G.Adj i)).card=0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j hj ij => by
      have e : 0 < (S.filter (G.Adj j)).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,ij.symm⟩⟩
      have := quiet j hj
      omega)
    obtain ⟨h,hh,ih⟩ := exists_of_ssubset absent
    obtain ⟨j,jl,ij,jh⟩ := meet i (sl hi) h hh (fun e => ih (mem_filter.mpr ⟨hh,e⟩))
    have pos : 0 < k j := card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,jh⟩⟩
    have less : k j ≠ 2 := by
      intro e
      have u : 0 < (T.filter (G.Adj i)).card := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨jl,e⟩,ij⟩⟩
      omega
    have js : j ∈ S := mem_filter.mpr ⟨jl,by have := ks j jl; omega⟩
    have hit : 0 < (S.filter (G.Adj i)).card := card_pos.mpr ⟨j,mem_filter.mpr ⟨js,ij⟩⟩
    have le : (S.filter (G.Adj i)).card < S.card := card_lt_card ⟨filter_subset _ _,
      fun sub => (mem_filter.mp (sub hi)).2.ne rfl⟩
    have := one i hi
    have := parts i (sl hi)
    exact ⟨by omega,by omega⟩
  have volume : (∑ i ∈ Z, (Z.filter (G.Adj i)).card)+(∑ i ∈ T, q i)+(∑ i ∈ S, q i) =
      (∑ i ∈ Z, q i)+2*T.card+2*S.card := by
    have e := sum_congr (show Z=Z from rfl) (fun i hi => parts i (zl hi))
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_eq_zero zero,swapDN G Z S,swapDN G Z T] at e
    have u := sum_congr (show S=S from rfl) (fun i hi => (fromS i hi).2)
    have v := sum_congr (show T=T from rfl) (fun i hi => tpl i hi)
    rw [sum_add_distrib,sum_const,smul_eq_mul] at u v
    change (∑ i ∈ S, (Z.filter (G.Adj i)).card)+S.card*2=∑ i ∈ S, q i at u
    change (∑ i ∈ T, (Z.filter (G.Adj i)).card)+T.card*2=∑ i ∈ T, q i at v
    change (∑ i ∈ Z, (Z.filter (G.Adj i)).card)+(∑ i ∈ S, (Z.filter (G.Adj i)).card)+(∑ i ∈ T, (Z.filter (G.Adj i)).card)+0=∑ i ∈ Z, q i at e
    omega
  have tz := sum_le_sum five
  have ss := sum_le_sum (s := S) (fun i hi => lo i (sl hi))
  rw [sum_const,smul_eq_mul] at tz ss
  have parity := twice G W
  obtain ⟨m,hm⟩ := parity
  change (∑ j ∈ W, q j)=2*m at hm
  have balance := split q
  have budget : (∑ i ∈ T, q i)+(∑ i ∈ S, q i)+(∑ i ∈ Z, q i)+14=2*m := by omega
  have highLink (x : (Fin 25)) (hx : x ∈ Z) (d : 5 ≤ (Z.filter (G.Adj x)).card) :
      (Z.filter (G.Adj x)).card=5 ∧ ∃ p ∈ T, G.Adj x p := by
    have miss (h : (Fin 25)) (hh : h ∈ H) : ¬ G.Adj x h := by
      intro a
      have b : 0 < k x := card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,a⟩⟩
      have := zero x hx
      omega
    have all (h : (Fin 25)) (hh : h ∈ H) : ∃ p ∈ L \ Z, G.Adj x p ∧ G.Adj p h := by
      obtain ⟨p,pl,xp,ph⟩ := meet x (zl hx) h hh (miss h hh)
      have a : 0 < k p := card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,ph⟩⟩
      exact ⟨p,mem_sdiff.mpr ⟨pl,fun pz => by have := zero p pz; omega⟩,xp,ph⟩
    obtain ⟨h,hh⟩ := card_pos.mp (show 0 < H.card by omega)
    obtain ⟨p,pm,xp,_⟩ := all h hh
    have dec : ((L \ Z).filter (G.Adj x)).card+(Z.filter (G.Adj x)).card+k x=q x := by
      simp only [k,q,card_filter]
      rw [sum_sdiff zl,sum_sdiff hw]
    have a := ub x (zl hx)
    have b : 0 < ((L \ Z).filter (G.Adj x)).card := card_pos.mpr ⟨p,mem_filter.mpr ⟨pm,xp⟩⟩
    have uni : (L \ Z).filter (G.Adj x)={p} := eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨pm,xp⟩))
      (by rw [card_singleton]; omega) |>.symm
    have allH : H.filter (G.Adj p)=H := by
      refine filter_eq_self.mpr fun j hj => ?_
      obtain ⟨w,wm,xw,wj⟩ := all j hj
      have eq : w=p := mem_singleton.mp (by rw [← uni]; exact mem_filter.mpr ⟨wm,xw⟩)
      exact eq ▸ wj
    exact ⟨by omega,p,mem_filter.mpr ⟨(mem_sdiff.mp pm).1,(congrArg card allH).trans two⟩,xp⟩
  have limit (x : (Fin 25)) (hx : x ∈ Z) : (Z.filter (G.Adj x)).card ≤ 5 := by
    by_cases big : 5 ≤ (Z.filter (G.Adj x)).card
    · exact (highLink x hx big).1.le
    · omega
  have four : ∀ x ∈ Z, (Z.filter (G.Adj x)).card ≤ 4 := by
    apply fiveNeighbors G Z tri (by omega) limit
    intro x hx dx
    obtain ⟨_,p,hp,xp⟩ := highLink x hx dx.ge
    let A := Z.filter (G.Adj x)
    let F := insert p A
    have ca : A.card=5 := dx
    have az : A ⊆ Z := filter_subset _ _
    have pz : p ∉ Z := by intro e; have := both p hp; have := zero p e; omega
    have pa : p ∉ A := fun h => pz (az h)
    have fl : F ⊆ L := insert_subset (tl hp) (az.trans zl)
    have ind : ∀ i ∈ F, ∀ j ∈ F, ¬ G.Adj i j := by
      have nb (i : (Fin 25)) (hi : i ∈ F) : G.Adj x i :=
        (mem_insert.mp hi).elim (fun e => e.symm ▸ xp) (fun a => (mem_filter.mp a).2)
      exact fun i hi j hj ij => tri _ (is3Clique_triple_iff.mpr ⟨nb i hi,nb j hj,ij⟩)
    have pq := five p hp
    have pk := both p hp
    have topA := upper (Z \ A) (sdiff_subset.trans zl)
    have cntA := card_sdiff_add_card_eq_card az
    have sumA := sum_sdiff az (f := fun j => q j)
    have gain := move G W H F hw fl full free ind hard
    change 14*H.card+2*(∑ j ∈ F, (q j-2*k j))+34 < ∑ j ∈ W, q j at gain
    have e : (∑ j ∈ A, (q j-2*k j))=∑ j ∈ A, q j :=
      sum_congr rfl fun i hi => by rw [zero i (az hi)]; simp
    unfold F at gain
    rw [sum_insert pa,e] at gain
    have tp := tpl p hp
    have up := ub p (tl hp)
    have special (a : Z.card=12) : q p=5 := (atSix (by omega)).1 p hp
    refine ⟨by intro n; have := special n; omega,by intro n; omega,p,xp.symm,?_,?_⟩
    · rcases types with tt|tt
      · have := special (by omega)
        omega
      · omega
    intro j hj _ out
    have ja : j ∉ A := fun h => out (mem_filter.mp h).2
    have jf : j ∉ F := fun h => (mem_insert.mp h).elim (fun v => pz (v ▸ hj)) ja
    have test := outsideTest G W H Z hw two zl zero full free hard F fl ind j hj jf
    change (∑ i ∈ F, q i)+q j ≤ ((∑ i ∈ W, q i)-64)/2+2*(F.filter (G.Adj j)).card+2*(∑ i ∈ F, k i) at test
    have deg : (F.filter (G.Adj j)).card=(A.filter (G.Adj j)).card+(if G.Adj p j then 1 else 0) := by
      simp only [F,card_filter,sum_insert pa,G.adj_comm j p,add_comm]
    rw [deg] at test
    unfold F at test
    rw [sum_insert pa,sum_insert pa,sum_eq_zero (s := A) (f := k) (fun i hi => zero i (az hi))] at test
    have jz : j ∈ Z \ A := mem_sdiff.mpr ⟨hj,ja⟩
    have u := upper ((Z \ A).erase j) ((erase_subset _ _).trans (sdiff_subset.trans zl))
    have count := card_erase_of_mem jz
    have er := sum_erase_add (Z \ A) (fun i => q i) jz
    change 3 ≤ (A.filter (G.Adj j)).card+(if G.Adj p j then 1 else 0)
    omega
  have le := sum_le_sum four
  rw [sum_const,smul_eq_mul] at le
  have low : (∑ i ∈ T, q i)+42 ≤ ∑ i ∈ Z, q i := by omega
  have seven : T.card ≠ 7 := by
    intro bad
    have p0 : (∑ i ∈ S, q i)=0 := by omega
    omega
  have six : T.card=6 := by omega
  exact ⟨six,by omega,by omega,(atSix six).1,(atSix six).2,four,fun i hi => (fromS i hi).1,
    by omega,by omega⟩

/- Five independent vertices would leave too few edges among the other seven. -/
set_option maxHeartbeats 24000000 in
lemma noFiveInTwelve (G : SimpleGraph (Fin 25)) (Z : Finset (Fin 25)) (nz : Z.card=12) (tri : G.CliqueFree 3)
    (volume : 46 ≤ ∑ i ∈ Z, (Z.filter (G.Adj i)).card)
    (ub : ∀ i ∈ Z, (Z.filter (G.Adj i)).card ≤ 4)
    (test : ∀ X ⊆ Z, 6*X.card ≤ 32+∑ i ∈ X, (X.filter (G.Adj i)).card)
    (A : Finset (Fin 25)) (az : A ⊆ Z) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) : A.card ≤ 4 := by
  have zero : (∑ i ∈ A, (A.filter (G.Adj i)).card)=0 := sum_eq_zero fun i hi =>
    card_eq_zero.mpr (filter_eq_empty_iff.mpr (ind i hi))
  have t := test A az
  by_contra! bad
  have five : A.card=5 := by omega
  let R := Z \ A
  have rz : R ⊆ Z := sdiff_subset
  have n : R.card=7 := by have h : R.card+A.card=Z.card := card_sdiff_add_card_eq_card az; omega
  have gain (Y : Finset (Fin 25)) (ys : Y ⊆ R) (iy : ∀ i ∈ Y, ∀ j ∈ Y, ¬ G.Adj i j) :
      6*Y.card ≤ 2+2*∑ i ∈ Y, (A.filter (G.Adj i)).card := by
    have dis : Disjoint A Y := disjoint_left.mpr fun i ia iy => (mem_sdiff.mp (ys iy)).2 ia
    have v := volUnion G A Y dis
    have e : (∑ i ∈ Y, (Y.filter (G.Adj i)).card)=0 := sum_eq_zero fun i hi =>
      card_eq_zero.mpr (filter_eq_empty_iff.mpr (iy i hi))
    have h := test (A ∪ Y) (union_subset az (ys.trans rz))
    rw [card_union_of_disjoint dis] at h
    omega
  have lb (i : (Fin 25)) (hi : i ∈ R) : 2 ≤ (A.filter (G.Adj i)).card := by
    have := gain {i} (singleton_subset_iff.mpr hi) (by simp)
    rw [card_singleton,sum_singleton] at this
    omega
  let U := R.filter (fun i => (A.filter (G.Adj i)).card=2)
  let D := R \ U
  have ur : U ⊆ R := filter_subset _ _
  have du : Disjoint D U := sdiff_disjoint
  have eq : D ∪ U=R := sdiff_union_of_subset ur
  have deg (i : (Fin 25)) (hi : i ∈ U) : (A.filter (G.Adj i)).card=2 := (mem_filter.mp hi).2
  have high (i : (Fin 25)) (hi : i ∈ D) : 3 ≤ (A.filter (G.Adj i)).card := by
    obtain ⟨ir,iu⟩ := mem_sdiff.mp hi
    have a : (A.filter (G.Adj i)).card ≠ 2 := fun e => iu (mem_filter.mpr ⟨ir,e⟩)
    have := lb i ir
    omega
  have highind (i : (Fin 25)) (hi : i ∈ D) (j : (Fin 25)) (hj : j ∈ D) (ij : G.Adj i j) : False := by
    have dis : Disjoint (A.filter (G.Adj i)) (A.filter (G.Adj j)) :=
      disjoint_left.mpr fun k ki kj => tri _ (is3Clique_triple_iff.mpr
        ⟨ij,(mem_filter.mp ki).2,(mem_filter.mp kj).2⟩)
    have a : (A.filter (G.Adj i)).card+(A.filter (G.Adj j)).card ≤ A.card := by
      rw [← card_union_of_disjoint dis]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have := high i hi
    have := high j hj
    omega
  have clique (i : (Fin 25)) (hi : i ∈ U) (j : (Fin 25)) (hj : j ∈ U) (ne : i ≠ j) : G.Adj i j := by
    by_contra no
    have rev : ¬ G.Adj j i := fun h => no h.symm
    have a := gain {i,j} (insert_subset (ur hi) (singleton_subset_iff.mpr (ur hj)))
      (by simp [no,rev])
    rw [card_pair ne,sum_pair ne,deg i hi,deg j hj] at a
    omega
  have c : U.card ≤ 2 := by
    by_contra! h
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
    have u := card_erase_of_mem hi
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (U.erase i).card by omega)
    have v := card_erase_of_mem hj
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((U.erase i).erase j).card by omega)
    obtain ⟨ji,ju⟩ := mem_erase.mp hj
    obtain ⟨kj,h⟩ := mem_erase.mp hk
    obtain ⟨ki,ku⟩ := mem_erase.mp h
    exact tri _ (is3Clique_triple_iff.mpr
      ⟨clique k ku j ju kj,clique k ku i hi ki,clique j ju i hi ji⟩)
  have intD : (∑ i ∈ D, (D.filter (G.Adj i)).card)=0 := sum_eq_zero fun i hi =>
    card_eq_zero.mpr (filter_eq_empty_iff.mpr (highind i hi))
  have intU (i : (Fin 25)) (hi : i ∈ U) : (U.filter (G.Adj i)).card+1=U.card := by
    have e : U.filter (G.Adj i)=U.erase i := by
      ext j
      simp only [mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.2.ne',h.1⟩,fun h => ⟨h.2,clique i hi j h.2 h.1.symm⟩⟩
    have le := card_pos.mpr (show U.Nonempty from ⟨i,hi⟩)
    rw [e,card_erase_of_mem hi]
    omega
  have small (i : (Fin 25)) (hi : i ∈ U) : (D.filter (G.Adj i)).card+(U.filter (G.Adj i)).card ≤ 2 := by
    have a : (R.filter (G.Adj i)).card+(A.filter (G.Adj i)).card=(Z.filter (G.Adj i)).card := by simp only [R,card_filter]; exact sum_sdiff az
    rw [← eq,addDN G D U du,deg i hi] at a
    have := ub i (rz (ur hi))
    omega
  have u := sum_le_sum small
  rw [sum_add_distrib,sum_const,smul_eq_mul] at u
  have v := volUnion G D U du
  rw [eq] at v
  have d := volUnion G R A sdiff_disjoint
  rw [sdiff_union_of_subset az] at d
  have limit := sum_le_sum (s := A) fun i hi => ub i (az hi)
  rw [sum_const,smul_eq_mul] at limit
  have count : (∑ i ∈ A, (R.filter (G.Adj i)).card)+(∑ i ∈ A, (A.filter (G.Adj i)).card)=∑ i ∈ A, (Z.filter (G.Adj i)).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [R,card_filter]; exact sum_sdiff az
  have cnt : D.card+U.card=R.card := card_sdiff_add_card_eq_card ur
  have two : U.card=2 := by omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
  have b := intU i hi
  have f := small i hi
  have h := test (D ∪ {i}) (union_subset (sdiff_subset.trans rz) (singleton_subset_iff.mpr (rz (ur hi))))
  have g := disjoint_singleton_right.mpr (show i ∉ D from fun m => (mem_sdiff.mp m).2 hi)
  rw [card_union_of_disjoint g,card_singleton,volUnion G D {i} g,intD,sum_singleton,
    sum_singleton,show (({i} : Finset (Fin 25)).filter (G.Adj i)).card=0 by simp] at h
  omega

/- Dominating nonadjacent pairs on at least seven vertices with independence number at most three. -/
set_option maxHeartbeats 24000000 in
lemma rigidPair (G : SimpleGraph (Fin 25)) (B : Finset (Fin 25)) (tri : G.CliqueFree 3) (size : 7 ≤ B.card)
    (alpha : ∀ A ⊆ B, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) → A.card ≤ 3)
    (P : Finset (Fin 25)) (ps : P ⊆ B) (pc : P.card=2)
    (pi : ∀ i ∈ P, ∀ j ∈ P, ¬ G.Adj i j)
    (pd : ∀ i ∈ B, i ∉ P → ∃ j ∈ P, G.Adj j i) :
    B.card=7 ∧ (∀ i ∈ P, (B.filter (G.Adj i)).card=3) ∧
    ∃ w ∈ B, w ∉ P ∧ B.filter (G.Adj w)=P := by
  obtain ⟨x,y,ne,pe⟩ := card_eq_two.mp pc
  subst P
  have xm : x ∈ ({x,y} : Finset (Fin 25)) := by simp
  have ym : y ∈ ({x,y} : Finset (Fin 25)) := by simp
  have hx := ps xm
  have hy := ps ym
  have no := pi x xm y ym
  have rev := pi y ym x xm
  let A := B.filter (G.Adj x)
  let C := B.filter (G.Adj y)
  have ind (a : (Fin 25)) (i : (Fin 25)) (hi : i ∈ B.filter (G.Adj a)) (j : (Fin 25)) (hj : j ∈ B.filter (G.Adj a))
      (ij : G.Adj i j) : False := tri _ (is3Clique_triple_iff.mpr
        ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ij⟩)
  have ca : A.card ≤ 3 := alpha A (filter_subset _ _) (ind x)
  have cc : C.card ≤ 3 := alpha C (filter_subset _ _) (ind y)
  have ac : A ∪ C=B \ {x,y} := by
    ext i
    constructor
    · rintro h
      rcases mem_union.mp h with h|h
      · obtain ⟨ib,xi⟩ := mem_filter.mp h
        exact mem_sdiff.mpr ⟨ib,fun m => pi x xm i m xi⟩
      · obtain ⟨ib,yi⟩ := mem_filter.mp h
        exact mem_sdiff.mpr ⟨ib,fun m => pi y ym i m yi⟩
    · intro h
      obtain ⟨ib,out⟩ := mem_sdiff.mp h
      obtain ⟨j,hj,ji⟩ := pd i ib out
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨ib,ji⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨ib,ji⟩))
  have h := card_union_add_card_inter A C
  rw [ac] at h
  have c := card_sdiff_add_card_eq_card ps
  rw [card_pair ne] at c
  obtain ⟨w,hw⟩ : (A ∩ C).Nonempty := by
    by_contra bad
    have empty : ∀ i ∈ A, i ∈ C → False := fun i ia ic => bad ⟨i,mem_inter.mpr ⟨ia,ic⟩⟩
    have add (a b : (Fin 25)) (hb : b ∈ B) (ab : ¬ G.Adj a b)
        (dis : ∀ i ∈ B.filter (G.Adj a), i ∈ B.filter (G.Adj b) → False) :
        (B.filter (G.Adj a)).card+1 ≤ 3 := by
      have out : b ∉ B.filter (G.Adj a) := fun e => ab (mem_filter.mp e).2
      rw [← card_insert_of_notMem out]
      refine alpha _ (insert_subset hb (filter_subset _ _)) ?_
      intro i hi j hj ij
      rcases mem_insert.mp hi with rfl|ia <;> rcases mem_insert.mp hj with rfl|ja
      · exact ij.ne rfl
      · exact dis j ja (mem_filter.mpr ⟨(mem_filter.mp ja).1,ij⟩)
      · exact dis i ia (mem_filter.mpr ⟨(mem_filter.mp ia).1,ij.symm⟩)
      · exact ind a i ia j ja ij
    have a : A.card+1 ≤ 3 := add x y hy no empty
    have b : C.card+1 ≤ 3 := add y x hx rev (fun i ic ia => empty i ia ic)
    omega
  have pos := card_pos.mpr (show (A ∩ C).Nonempty from ⟨w,hw⟩)
  obtain ⟨wa,wc⟩ := mem_inter.mp hw
  obtain ⟨wb,xw⟩ := mem_filter.mp wa
  have yw := (mem_filter.mp wc).2
  refine ⟨by omega,?_,w,wb,fun h => pi x xm w h xw,?_⟩
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact show A.card=3 by omega
    · exact show C.card=3 by omega
  · refine Subset.antisymm ?_ (insert_subset (mem_filter.mpr ⟨hx,xw.symm⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,yw.symm⟩)))
    intro i hi
    obtain ⟨ib,wi⟩ := mem_filter.mp hi
    by_contra out
    obtain ⟨j,hj,ji⟩ := pd i ib out
    have jw : G.Adj j w := by
      simp only [mem_insert,mem_singleton] at hj
      exact hj.elim (fun e => e.symm ▸ xw) (fun e => e.symm ▸ yw)
    exact tri _ (is3Clique_triple_iff.mpr ⟨jw,ji,wi⟩)

/- A cover by independent dominating triples must partition the twelve vertices, allowing repeats. -/
set_option maxHeartbeats 24000000 in
lemma tripleBlocks (G : SimpleGraph (Fin 25)) (Z : Finset (Fin 25)) (tri : G.CliqueFree 3) (size : Z.card=12)
    (ub : ∀ i ∈ Z, (Z.filter (G.Adj i)).card ≤ 4)
    (alpha : ∀ A ⊆ Z, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) → A.card ≤ 4)
    (F : Finset (Finset (Fin 25)))
    (sets : ∀ A ∈ F, A ⊆ Z ∧ A.card=3 ∧ (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) ∧
      (∀ i ∈ Z, i ∉ A → ∃ j ∈ A, G.Adj j i))
    (cover : ∀ i ∈ Z, ∃ A ∈ F, i ∈ A) :
    (∀ i ∈ Z, (Z.filter (G.Adj i)).card=4) ∧ (∀ A ∈ F, ∀ C ∈ F, A ≠ C → Disjoint A C) := by
  have localStep (x : (Fin 25)) (xz : x ∈ Z) :
      (Z.filter (G.Adj x)).card=4 ∧ (∀ A ∈ F, x ∈ A → ∀ C ∈ F, x ∈ C → A=C) := by
    let N := Z.filter (G.Adj x)
    let B := Z \ insert x N
    have bz : B ⊆ Z := sdiff_subset
    have nx : x ∉ N := by simp [N]
    have ct : B.card+(N.card+1)=12 := by
      rw [← card_insert_of_notMem nx,card_sdiff_add_card_eq_card (insert_subset xz (filter_subset _ _)),size]
    have top : N.card ≤ 4 := ub x xz
    have lb : 7 ≤ B.card := by omega
    have out (i : (Fin 25)) (hi : i ∈ B) : i ≠ x ∧ ¬ G.Adj x i :=
      ⟨fun e => (mem_sdiff.mp hi).2 (mem_insert.mpr (.inl e)),fun e =>
        (mem_sdiff.mp hi).2 (mem_insert.mpr (.inr (mem_filter.mpr ⟨bz hi,e⟩)))⟩
    have low (A : Finset (Fin 25)) (ab : A ⊆ B) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) :
        A.card ≤ 3 := by
      have xa : x ∉ A := fun h => (out x (ab h)).1 rfl
      have h := alpha (insert x A) (insert_subset xz (ab.trans bz)) (by
        intro i hi j hj ij
        rcases mem_insert.mp hi with e|ia <;> rcases mem_insert.mp hj with f|ja
        · exact ij.ne (e.trans f.symm)
        · exact (out j (ab ja)).2 (e ▸ ij)
        · exact (out i (ab ia)).2 (f ▸ ij.symm)
        · exact ind i ia j ja ij)
      rw [card_insert_of_notMem xa] at h
      omega
    have rigid (A : Finset (Fin 25)) (af : A ∈ F) (xa : x ∈ A) :
        let P := A.erase x
        P ⊆ B ∧ P.card=2 ∧ (∀ i ∈ B, i ∉ P → ∃ j ∈ P, G.Adj j i) ∧
        B.card=7 ∧ (∀ i ∈ P, (B.filter (G.Adj i)).card=3) ∧ ∃ w ∈ B, w ∉ P ∧ B.filter (G.Adj w)=P := by
      intro P
      obtain ⟨az,ac,ind,dom⟩ := sets A af
      have sub : P ⊆ B := by
        intro i hi
        obtain ⟨ix,ia⟩ := mem_erase.mp hi
        exact mem_sdiff.mpr ⟨az ia,fun h => (mem_insert.mp h).elim ix
          (fun e => ind x xa i ia (mem_filter.mp e).2)⟩
      have pc : P.card=2 := by unfold P; rw [card_erase_of_mem xa,ac]
      have pd (i : (Fin 25)) (ib : i ∈ B) (ip : i ∉ P) : ∃ j ∈ P, G.Adj j i := by
        obtain ⟨j,ja,ji⟩ := dom i (bz ib) (fun h => ip (mem_erase.mpr ⟨(out i ib).1,h⟩))
        exact ⟨j,mem_erase.mpr ⟨fun e => (out i ib).2 (e ▸ ji),ja⟩,ji⟩
      exact ⟨sub,pc,pd,rigidPair G B tri lb low P sub pc
        (fun i hi j hj => ind i (mem_erase.mp hi).2 j (mem_erase.mp hj).2) pd⟩
    obtain ⟨A,af,xa⟩ := cover x xz
    have eq := (rigid A af xa).2.2.2.1
    refine ⟨show N.card=4 by omega,?_⟩
    intro D df xd C cf xc
    let P := D.erase x
    let Q := C.erase x
    obtain ⟨ps,pc,pd,_,deg,w,wb,_,wp⟩ := rigid D df xd
    obtain ⟨qs,qc,qd,_,degQ,_⟩ := rigid C cf xc
    have nw : w ∉ Q := by
      intro h
      have a : (B.filter (G.Adj w)).card=2 := (congrArg card wp).trans pc
      have := degQ w h
      omega
    obtain ⟨u,uq,uw⟩ := qd w wb nw
    have up : u ∈ P := by
      change u ∈ D.erase x
      rw [← wp]
      exact mem_filter.mpr ⟨qs uq,uw.symm⟩
    have get (R : Finset (Fin 25)) (c : R.card=2) (m : u ∈ R) : ∃ y, y ≠ u ∧ R={u,y} := by
      have z : (R.erase u).card=1 := by rw [card_erase_of_mem m,c]
      obtain ⟨y,e⟩ := card_eq_one.mp z
      have hu := mem_erase.mp (show y ∈ R.erase u by rw [e]; simp)
      exact ⟨y,hu.1,by rw [← e,insert_erase m]⟩
    obtain ⟨y,yu,yp⟩ := get P pc up
    obtain ⟨v,vu,vq⟩ := get Q qc uq
    have near : ¬ G.Adj u y := (sets D df).2.2.1 u (mem_erase.mp up).2 y
      (mem_erase.mp (show y ∈ P by rw [yp]; simp)).2
    have qhit (i : (Fin 25)) (ib : i ∈ B) (iu : i ≠ u) (iv : i ≠ v) (no : ¬ G.Adj u i) : G.Adj v i := by
      obtain ⟨j,jq,ji⟩ := qd i ib (show i ∉ Q by rw [vq]; simp [iu,iv])
      change j ∈ Q at jq
      rw [vq,mem_insert,mem_singleton] at jq
      exact (jq.resolve_left (fun e => no (e ▸ ji))) ▸ ji
    have yv : y=v := by
      by_contra bad
      have vy := qhit y (ps (show y ∈ P by rw [yp]; simp)) yu bad near
      let K := B.filter (G.Adj u) ∪ insert v P
      have limit : K.card ≤ 6 := by
        have a : (B.filter (G.Adj u)).card=3 := deg u up
        have b : P.card=2 := pc
        exact (card_union_le _ _).trans (by have := card_insert_le v P; omega)
      have sub : B ⊆ K := by
        intro i ib
        by_contra outK
        have no : ¬ G.Adj u i := fun h => outK (mem_union.mpr (.inl (mem_filter.mpr ⟨ib,h⟩)))
        have ip : i ∉ P := fun h => outK (mem_union.mpr (.inr (mem_insert.mpr (.inr h))))
        have iv : i ≠ v := fun h => outK (mem_union.mpr (.inr (mem_insert.mpr (.inl h))))
        have vi := qhit i ib (fun e => ip (e.symm ▸ up)) iv no
        obtain ⟨j,jp,ji⟩ := pd i ib ip
        change j ∈ P at jp
        rw [yp,mem_insert,mem_singleton] at jp
        have yi : G.Adj y i := (jp.resolve_left (fun e => no (e ▸ ji))) ▸ ji
        exact tri _ (is3Clique_triple_iff.mpr ⟨vy,vi,yi⟩)
      have := card_le_card sub
      omega
    have pq : D.erase x=C.erase x := yp.trans (by rw [yv]; exact vq.symm)
    calc
      D = insert x (D.erase x) := (insert_erase xd).symm
      _ = insert x (C.erase x) := by rw [pq]
      _ = C := insert_erase xc
  exact ⟨fun i hi => (localStep i hi).1, fun A af C cf ne => disjoint_left.mpr
    fun i ia ic => ne ((localStep i ((sets A af).1 ia)).2 A af ia C cf ic)⟩

/- Two of the four triples span at most four edges. -/
set_option maxHeartbeats 24000000 in
lemma blockChoice (G : SimpleGraph (Fin 25)) (Z : Finset (Fin 25)) (size : Z.card=12)
    (full : ∀ i ∈ Z, (Z.filter (G.Adj i)).card=4)
    (F : Finset (Finset (Fin 25)))
    (sets : ∀ A ∈ F, A ⊆ Z ∧ A.card=3 ∧ (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) ∧
      (∀ i ∈ Z, i ∉ A → ∃ j ∈ A, G.Adj j i))
    (cover : ∀ i ∈ Z, ∃ A ∈ F, i ∈ A)
    (sep : ∀ A ∈ F, ∀ C ∈ F, A ≠ C → Disjoint A C) :
    ∃ Y ⊆ Z, Y.card=6 ∧ (∑ i ∈ Y, (Y.filter (G.Adj i)).card) ≤ 8 ∧ ∀ D ∈ F, D ⊆ Y ∨ Disjoint D Y := by
  have un : F.biUnion id=Z := by
    ext i
    constructor
    · intro h
      obtain ⟨A,af,ia⟩ := mem_biUnion.mp h
      exact (sets A af).1 ia
    · intro h
      exact mem_biUnion.mpr (cover i h)
  have dis : (F : Set (Finset (Fin 25))).PairwiseDisjoint id :=
    fun A af C cf ne => sep A af C cf ne
  have cnt := card_biUnion dis
  change (F.biUnion id).card=∑ A ∈ F, A.card at cnt
  rw [un,size,sum_congr (show F=F from rfl) (fun A af => (sets A af).2.1),sum_const,smul_eq_mul] at cnt
  have nf : F.card=4 := by omega
  obtain ⟨A,af⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨az,ac,_,_⟩ := sets A af
  have zero (D : Finset (Fin 25)) (df : D ∈ F) : (∑ i ∈ D, (D.filter (G.Adj i)).card)=0 := sum_eq_zero fun i hi =>
    card_eq_zero.mpr (filter_eq_empty_iff.mpr ((sets D df).2.2.1 i hi))
  have total : ∑ C ∈ F, ∑ i ∈ C, (A.filter (G.Adj i)).card=12 := by
    have eq : (∑ i ∈ F.biUnion id, (A.filter (G.Adj i)).card)=∑ C ∈ F, ∑ i ∈ C, (A.filter (G.Adj i)).card := sum_biUnion dis
    rw [← eq,un,swapDN G Z A,sum_congr (show A=A from rfl) (fun i hi => full i (az hi)),
      sum_const,smul_eq_mul,ac]
  obtain ⟨C,cf,small⟩ : ∃ C ∈ F.erase A, (∑ i ∈ C, (A.filter (G.Adj i)).card) ≤ 4 := by
    by_contra! h
    have u := sum_le_sum (s := F.erase A) fun C hc =>
      show 5 ≤ ∑ i ∈ C, (A.filter (G.Adj i)).card from h C hc
    rw [sum_const,smul_eq_mul,card_erase_of_mem af,nf] at u
    have v := sum_erase_add F (fun D => ∑ i ∈ D, (A.filter (G.Adj i)).card) af
    rw [zero A af,total] at v
    omega
  obtain ⟨ne,cm⟩ := mem_erase.mp cf
  obtain ⟨cz,cc,_,_⟩ := sets C cm
  have ds := sep A af C cm ne.symm
  refine ⟨A ∪ C,union_subset az cz,by rw [card_union_of_disjoint ds,ac,cc],?_,?_⟩
  · rw [volUnion G A C ds,zero A af,zero C cm]
    omega
  · intro D df
    by_cases da : D=A
    · subst D; exact .inl subset_union_left
    by_cases dc : D=C
    · subst D; exact .inl subset_union_right
    exact .inr (disjoint_union_right.mpr ⟨sep D df A af da,sep D df C cm dc⟩)

/- The two orientations of the single-incidence vertices average at least 46 crossings. -/
set_option maxHeartbeats 24000000 in
lemma blockCut (G : SimpleGraph (Fin 25)) (W H S T Z Y : Finset (Fin 25))
    (hw : H ⊆ W) (two : H.card=2)
    (sl : S ⊆ W \ H) (tl : T ⊆ W \ H) (zl : Z ⊆ W \ H)
    (one : ∀ i ∈ S, (H.filter (G.Adj i)).card=1) (both : ∀ i ∈ T, (H.filter (G.Adj i)).card=2)
    (zero : ∀ i ∈ Z, (H.filter (G.Adj i)).card=0)
    (full : ∀ i ∈ H, (W.filter (G.Adj i)).card=7) (tdeg : ∀ i ∈ T, (W.filter (G.Adj i)).card=5)
    (zdeg : ∀ i ∈ Z, (W.filter (G.Adj i)).card=6)
    (ts : T.card=6) (ss : S.card=2) (qs : (∑ i ∈ S, (W.filter (G.Adj i)).card)=10)
    (free : ∀ i ∈ T, ∀ j ∈ T, ¬ G.Adj i j) (apart : ∀ i ∈ T, ∀ j ∈ S, ¬ G.Adj i j)
    (bound : ∀ i ∈ Z, (T.filter (G.Adj i)).card + (S.filter (G.Adj i)).card=2)
    (yz : Y ⊆ Z) (ny : Y.card=6) (vol : (∑ i ∈ Y, (Y.filter (G.Adj i)).card) ≤ 8)
    (touch : ∀ i ∈ T, (Y.filter (G.Adj i)).card=0 ∨ (Y.filter (G.Adj i)).card=3)
    (cap : ∀ X ⊆ W, (∑ j ∈ W \ X, (X.filter (G.Adj j)).card) ≤ 45) : False := by
  let P := T.filter (fun i => (Y.filter (G.Adj i)).card=0)
  have pt : P ⊆ T := filter_subset _ _
  have yw := yz.trans (zl.trans sdiff_subset)
  have pw := pt.trans (tl.trans sdiff_subset)
  have yp : Disjoint Y P := disjoint_left.mpr fun i iy ip => by
    have := zero i (yz iy)
    have := both i (pt ip)
    omega
  have yv : (∑ j ∈ W \ Y, (Y.filter (G.Adj j)).card)+(∑ i ∈ Y, (Y.filter (G.Adj i)).card)=∑ i ∈ Y, (W.filter (G.Adj i)).card := countInside G W Y yw
  rw [sum_congr (show Y=Y from rfl) (fun i hi => zdeg i (yz hi)),sum_const,smul_eq_mul,ny] at yv
  have pv := addFree G W Y P yw pw yp (fun i hi j hj => free i (pt hi) j (pt hj))
  rw [sum_eq_zero (s := P) (f := fun i => (Y.filter (G.Adj i)).card) (fun i hi => (mem_filter.mp hi).2),
    sum_congr (show P=P from rfl) (fun i hi => tdeg i (pt hi)),sum_const,smul_eq_mul] at pv
  have pay : (∑ i ∈ T, (Y.filter (G.Adj i)).card)+3*P.card=18 := by
    have a : ∀ i ∈ T \ P, (Y.filter (G.Adj i)).card=3 := fun i hi =>
      (touch i (mem_sdiff.mp hi).1).resolve_left (fun h =>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩))
    have b := sum_sdiff pt (f := fun i => (Y.filter (G.Adj i)).card)
    rw [sum_congr (show T \ P=T \ P from rfl) a,sum_const,smul_eq_mul,
      sum_eq_zero (s := P) (f := fun i => (Y.filter (G.Adj i)).card) (fun i hi => (mem_filter.mp hi).2)] at b
    have := card_sdiff_add_card_eq_card pt
    omega
  have cnt := sum_congr (show Y=Y from rfl) fun i hi => bound i (yz hi)
  rw [sum_add_distrib,swapDN G Y T,swapDN G Y S,sum_const,smul_eq_mul,ny] at cnt
  have choice (s : (Fin 25)) (hs : s ∈ S) : 35+3*P.card+(W.filter (G.Adj s)).card ≤ 45+2*(Y.filter (G.Adj s)).card := by
    have dis : s ∉ Y ∪ P := by
      intro h
      have := one s hs
      rcases mem_union.mp h with h|h
      · have := zero s (yz h)
        omega
      · have := both s (pt h)
        omega
    have none : (P.filter (G.Adj s)).card=0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i hi si =>
      apart i (pt hi) s hs si.symm)
    have sub := union_subset yw pw
    have sw := singleton_subset_iff.mpr (mem_sdiff.mp (sl hs)).1
    have sg := addFree G W (Y ∪ P) {s} sub sw (disjoint_singleton_right.mpr dis) (by simp)
    rw [sum_singleton,sum_singleton,addDN G Y P yp s,none] at sg
    have missing : H.filter (G.Adj s) ⊂ H := by
      refine ⟨filter_subset _ _,?_⟩
      intro inc
      have u : H.card ≤ (H.filter (G.Adj s)).card := card_le_card inc
      have := one s hs
      omega
    obtain ⟨h,hh,n⟩ := exists_of_ssubset missing
    have no : ¬ G.Adj h s := fun e => n (mem_filter.mpr ⟨hh,e.symm⟩)
    have yh : (Y.filter (G.Adj h)).card=0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i hi hi' => by
      have a : 0 < (H.filter (G.Adj i)).card := card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,hi'.symm⟩⟩
      have := zero i (yz hi)
      omega)
    have sh : (({s} : Finset (Fin 25)).filter (G.Adj h)).card=0 := by simp [no]
    have ph : (P.filter (G.Adj h)).card ≤ P.card := card_filter_le _ _
    have outside : h ∉ (Y ∪ P) ∪ {s} := by
      intro m
      rcases mem_union.mp m with m|m
      · rcases mem_union.mp m with m|m
        · exact (mem_sdiff.mp (zl (yz m))).2 hh
        · exact (mem_sdiff.mp (tl (pt m))).2 hh
      · exact (mem_sdiff.mp (sl hs)).2 ((mem_singleton.mp m) ▸ hh)
    have sub' := union_subset sub sw
    have hs' := singleton_subset_iff.mpr (hw hh)
    have hg := addFree G W ((Y ∪ P) ∪ {s}) {h} sub' hs'
      (disjoint_singleton_right.mpr outside) (by simp)
    rw [sum_singleton,sum_singleton,full h hh,addDN G _ _ (disjoint_singleton_right.mpr dis),
      addDN G Y P yp h,yh,sh] at hg
    have := cap _ (union_subset sub' hs')
    omega
  have last := sum_le_sum choice
  simp only [sum_add_distrib,sum_const,smul_eq_mul,ss,qs,← mul_sum] at last
  omega

/- A cut with loss at most seventeen for two independent high vertices. -/
set_option maxHeartbeats 24000000 in
lemma twoCut (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (minimum : ∀ i ∈ W, 4 ≤ (W.filter (G.Adj i)).card)
    (cap : ∀ i ∈ W, (W.filter (G.Adj i)).card ≤ 7)
    (score : ∀ i ∈ W, (W.filter (G.Adj i)).card = 7 →
      56 + 2 * (∑ j ∈ W.filter (G.Adj i), (W.filter (G.Adj j)).card) ≤
      ∑ j ∈ W, (W.filter (G.Adj j)).card) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    H.card=2 → (∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) →
    ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34 := by
  intro H two free
  by_contra hard
  let L := W \ H
  let q := fun i => (W.filter (G.Adj i)).card
  let k := fun i => (H.filter (G.Adj i)).card
  let T := L.filter fun i => k i=2
  let S := L.filter fun i => k i=1
  let Z := L.filter fun i => k i=0
  have hw : H ⊆ W := filter_subset _ _
  have full (i : (Fin 25)) (hi : i ∈ H) : q i=7 := (mem_filter.mp hi).2
  have ks (i : (Fin 25)) (_ : i ∈ L) : k i ≤ 2 :=
    (card_filter_le H (G.Adj i)).trans two.le
  have total : (∑ i ∈ L, q i)+14=∑ i ∈ W, q i := by
    have a := sum_sdiff hw (f := q)
    rw [sum_congr (show H=H from rfl) full,sum_const,smul_eq_mul,two] at a
    exact a
  have split (p : (Fin 25) → ℕ) :
      (∑ i ∈ Z, p i)+(∑ i ∈ S, p i)+(∑ i ∈ T, p i) = ∑ i ∈ L, p i := by
    simp only [Z,S,T,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := ks i hi
    split_ifs <;> omega
  have zero : ∀ i ∈ Z, k i=0 := fun i hi => (mem_filter.mp hi).2
  have one : ∀ i ∈ S, k i=1 := fun i hi => (mem_filter.mp hi).2
  have both : ∀ i ∈ T, k i=2 := fun i hi => (mem_filter.mp hi).2
  have tl : T ⊆ L := filter_subset _ _
  have sl : S ⊆ L := filter_subset _ _
  have zl : Z ⊆ L := filter_subset _ _
  have links := twinLinks G W H hw two tri common
  have parts (i : (Fin 25)) (_ : i ∈ L) : (Z.filter (G.Adj i)).card+(S.filter (G.Adj i)).card+(T.filter (G.Adj i)).card+k i=q i := by
    have a := split (fun j => if G.Adj i j then 1 else 0)
    have b : (L.filter (G.Adj i)).card + k i=q i := by
      simp only [k,q,L,card_filter]
      exact sum_sdiff hw
    simp only [← card_filter] at a
    exact (congrArg (· + k i) a).trans b
  have tpl (p : (Fin 25)) (hp : p ∈ T) : (Z.filter (G.Adj p)).card+2=q p := (links p (tl hp) (both p hp)).1
  have quiet (p : (Fin 25)) (hp : p ∈ T) : (S.filter (G.Adj p)).card=0 := by
    have := tpl p hp
    have := both p hp
    have := parts p (tl hp)
    omega
  have six := twoSix G W size tri common minimum cap score hard two free
  change T.card=6 ∧ S.card=2 ∧ Z.card=12 ∧
    (∀ i ∈ T, q i=5) ∧ (∀ i ∈ Z, q i=6) ∧
    (∀ i ∈ Z, (Z.filter (G.Adj i)).card ≤ 4) ∧ (∀ i ∈ S, (S.filter (G.Adj i)).card=1) ∧
    ((∑ i ∈ S, q i)=10 ∨ (∑ i ∈ S, q i)=12) ∧
    (∑ i ∈ Z, (Z.filter (G.Adj i)).card)+(∑ i ∈ S, q i)=58 at six
  obtain ⟨nt,ns,nz,tdeg,zdeg,four,pair,qs,vol⟩ := six
  have bal := split q
  rw [sum_congr (show Z=Z from rfl) zdeg,sum_congr (show T=T from rfl) tdeg,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,nz,nt] at bal
  have cost (D : Finset (Fin 25)) (ds : D ⊆ W) : 2*(∑ j ∈ W \ D, (D.filter (G.Adj j)).card)+34 < ∑ i ∈ W, q i := by
    have a := OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.cut G W D ds
    let c : (Fin 25) → Bool := fun i => decide (i ∈ D)
    have b : 34 < ∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0 :=
      lt_of_not_ge fun h => hard ⟨c,h⟩
    change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) +
        2*(∑ j ∈ W \ D, (D.filter (G.Adj j)).card) = ∑ i ∈ W, q i at a
    omega
  have test (A : Finset (Fin 25)) (az : A ⊆ Z) : 6*A.card ≤ 32+∑ i ∈ A, (A.filter (G.Adj i)).card := by
    have aw := az.trans (zl.trans sdiff_subset)
    have dis : Disjoint A H := disjoint_left.mpr fun i ia ih => (mem_sdiff.mp (zl (az ia))).2 ih
    have step := addFree G W A H aw hw dis free
    have a : (∑ i ∈ A, (H.filter (G.Adj i)).card)=0 := sum_eq_zero fun i hi => zero i (az hi)
    have b : ∀ i ∈ H, (W.filter (G.Adj i)).card=7 := full
    rw [swapDN G H A,a,sum_congr (show H=H from rfl) b,sum_const,smul_eq_mul,two] at step
    have cnt : (∑ j ∈ W \ A, (A.filter (G.Adj j)).card)+(∑ i ∈ A, (A.filter (G.Adj i)).card)=∑ i ∈ A, q i := countInside G W A aw
    rw [sum_congr (show A=A from rfl) (fun i hi => zdeg i (az hi)),sum_const,smul_eq_mul] at cnt
    have := cost _ (union_subset aw hw)
    omega
  have alpha := noFiveInTwelve G Z nz tri (by omega) four test
  let N := fun p => Z.filter (G.Adj p)
  let F := T.image N
  have set (p : (Fin 25)) (hp : p ∈ T) :
      N p ⊆ Z ∧ (N p).card=3 ∧ (∀ i ∈ N p, ∀ j ∈ N p, ¬ G.Adj i j) ∧
      (∀ i ∈ Z, i ∉ N p → ∃ j ∈ N p, G.Adj j i) := by
    have count : (Z.filter (G.Adj p)).card=3 := by have := tpl p hp; have := tdeg p hp; omega
    refine ⟨filter_subset _ _,count,fun i hi j hj ij => tri _ (is3Clique_triple_iff.mpr
      ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ij⟩),?_⟩
    intro i hi out
    have eq : H.filter (G.Adj p)=H :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [two]; exact (both p hp).ge)
    have ne : p ≠ i := by
      have a := both p hp
      have b := zero i hi
      intro e
      rw [e] at a
      omega
    obtain ⟨j,jw,pj,ij⟩ := common p (mem_sdiff.mp (tl hp)).1 i (mem_sdiff.mp (zl hi)).1 ne
      (fun e => out (mem_filter.mpr ⟨hi,e⟩))
    have jl : j ∈ L := mem_sdiff.mpr ⟨jw,fun jh => by
      have a : 0 < k i := card_pos.mpr ⟨j,mem_filter.mpr ⟨jh,ij⟩⟩
      have := zero i hi
      omega⟩
    have jz : j ∈ Z := mem_filter.mpr ⟨jl,card_eq_zero.mpr (filter_eq_empty_iff.mpr fun h hh jh =>
      tri _ (is3Clique_triple_iff.mpr
        ⟨pj,(mem_filter.mp (show h ∈ H.filter (G.Adj p) by rw [eq]; exact hh)).2,jh⟩))⟩
    exact ⟨j,mem_filter.mpr ⟨jz,pj⟩,ij.symm⟩
  have sets (A : Finset (Fin 25)) (af : A ∈ F) : A ⊆ Z ∧ A.card=3 ∧ (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) ∧
      (∀ i ∈ Z, i ∉ A → ∃ j ∈ A, G.Adj j i) := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp af
    exact set p hp
  have cover (i : (Fin 25)) (hi : i ∈ Z) : ∃ A ∈ F, i ∈ A := by
    have small : (S.filter (G.Adj i)).card < 2 := by
      by_contra! big
      have eq : S.filter (G.Adj i)=S := eq_of_subset_of_card_le (filter_subset _ _) (by rw [ns]; exact big)
      have adj (j : (Fin 25)) (hj : j ∈ S) := (mem_filter.mp (show j ∈ S.filter (G.Adj i) by rw [eq]; exact hj)).2
      obtain ⟨s,hs⟩ := card_pos.mp (show 0 < S.card by omega)
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (S.filter (G.Adj s)).card from (show 0 < (S.filter (G.Adj s)).card by rw [pair s hs]; exact Nat.zero_lt_one))
      exact tri _ (is3Clique_triple_iff.mpr ⟨adj s hs,adj w (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩)
    have pos : 0 < (T.filter (G.Adj i)).card := by
      have := parts i (zl hi)
      have := four i hi
      have := zero i hi
      have := zdeg i hi
      omega
    obtain ⟨p,hp⟩ := card_pos.mp pos
    exact ⟨N p,mem_image_of_mem N (mem_filter.mp hp).1,mem_filter.mpr ⟨hi,(mem_filter.mp hp).2.symm⟩⟩
  obtain ⟨reg,sep⟩ := tripleBlocks G Z tri nz four alpha F sets cover
  obtain ⟨Y,yz,ny,small,side⟩ := blockChoice G Z nz reg F sets cover sep
  have qq : (∑ i ∈ S, q i)=10 := by
    rw [sum_congr (show Z=Z from rfl) reg,sum_const,smul_eq_mul,nz] at vol
    omega
  refine blockCut G W H S T Z Y hw two sl tl zl one both zero full tdeg zdeg nt ns qq
    ?_ ?_ ?_ yz ny small ?_ ?_
  · intro i hi j hj ij
    have p : 0 < (T.filter (G.Adj i)).card := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,ij⟩⟩
    have := parts i (tl hi)
    have := tpl i hi
    have := both i hi
    omega
  · intro i hi j hj ij
    have p : 0 < (S.filter (G.Adj i)).card := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,ij⟩⟩
    have := quiet i hi
    omega
  · intro i hi
    have := parts i (zl hi)
    have := reg i hi
    have := zero i hi
    have := zdeg i hi
    omega
  · intro i hi
    rcases side (N i) (mem_image_of_mem N hi) with sub|dis
    · have e : Y.filter (G.Adj i)=N i := Subset.antisymm (filter_subset_filter _ yz)
        (fun j hj => mem_filter.mpr ⟨sub hj,(mem_filter.mp hj).2⟩)
      exact .inr ((congrArg card e).trans (set i hi).2.1)
    · exact .inl (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j hj ij =>
        disjoint_left.mp dis (mem_filter.mpr ⟨yz hj,ij⟩) hj))
  · intro X xw
    have := cost X xw
    omega
end Independent22

namespace Solo22
namespace DeficitCut28
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [DecidableEq V]

set_option maxHeartbeats 24000000 in
lemma cut (G : SimpleGraph V) (W H : Finset V) (sub : H ⊆ W) :
    let L := W \ H
    let c : V → Bool := fun i => decide (i ∈ H)
    (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) +
      2 * (∑ i ∈ L, (H.filter (G.Adj i)).card) =
    ∑ i ∈ W, (W.filter (G.Adj i)).card := by
  intro L c
  let F (i j : V) : ℕ := if G.Adj i j ∧ c i = c j then 1 else 0
  have a (i : V) (hi : i ∈ L) :
      (∑ j ∈ W, F i j) + (H.filter (G.Adj i)).card = (W.filter (G.Adj i)).card := by
    have out := (mem_sdiff.mp hi).2
    rw [card_filter,card_filter,← sum_sdiff sub (f := fun j => F i j)]
    have z : (∑ j ∈ H, F i j) = 0 := sum_eq_zero fun j hj => by simp [F,c,out,hj]
    rw [z,add_zero,← sum_sdiff sub (f := fun j => if G.Adj i j then (1:ℕ) else 0)]
    exact congrArg (· + _) (sum_congr rfl fun j hj => by simp [F,c,out,(mem_sdiff.mp hj).2])
  have b (i : V) (hi : i ∈ H) :
      (∑ j ∈ W, F i j) + (L.filter (G.Adj i)).card = (W.filter (G.Adj i)).card := by
    rw [card_filter,card_filter,← sum_sdiff sub (f := fun j => F i j)]
    have z : (∑ j ∈ W \ H, F i j) = 0 := sum_eq_zero fun j hj => by
      simp [F,c,hi,(mem_sdiff.mp hj).2]
    rw [z,zero_add,← sum_sdiff sub (f := fun j => if G.Adj i j then (1:ℕ) else 0),add_comm]
    exact congrArg (_ + ·) (sum_congr rfl fun j hj => by simp [F,c,hi,hj])
  have cross : (∑ i ∈ H, (L.filter (G.Adj i)).card) = ∑ i ∈ L, (H.filter (G.Adj i)).card := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j i]
  have p := sum_congr (show L = L from rfl) a
  have q := sum_congr (show H = H from rfl) b
  rw [sum_add_distrib] at p
  rw [sum_add_distrib,cross] at q
  change (∑ i ∈ W, ∑ j ∈ W, F i j) + 2 * (∑ i ∈ L, (H.filter (G.Adj i)).card) = _
  rw [← sum_sdiff sub (f := fun i => ∑ j ∈ W, F i j),
      ← sum_sdiff sub (f := fun i => (W.filter (G.Adj i)).card)]
  unfold L at *
  omega

end DeficitCut28
namespace ChargeFlip
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [DecidableEq V]

set_option maxHeartbeats 24000000 in
lemma countInside (G : SimpleGraph V) (W A : Finset V) (sub : A ⊆ W) :
    (∑ i ∈ W \ A, (A.filter (G.Adj i)).card) +
      (∑ i ∈ A, (A.filter (G.Adj i)).card) = ∑ i ∈ A, (W.filter (G.Adj i)).card := by
  rw [sum_sdiff sub]
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j i]

set_option maxHeartbeats 24000000 in
lemma twice (G : SimpleGraph V) (W : Finset V) :
    ∃ m : ℕ, (∑ i ∈ W, (W.filter (G.Adj i)).card) = 2*m := by
  induction W using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a W hn ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m+(W.filter (G.Adj a)).card,?_⟩
    have other (i : V) (_ : i ∈ W) : ((insert a W).filter (G.Adj i)).card =
        (W.filter (G.Adj i)).card + if G.Adj a i then 1 else 0 := by
      rw [card_filter,sum_insert hn,← card_filter,G.adj_comm i a,add_comm]
    rw [sum_insert hn,sum_congr (show W = W from rfl) other,sum_add_distrib,hm,← card_filter]
    have e : ((insert a W).filter (G.Adj a)).card = (W.filter (G.Adj a)).card := by
      rw [card_filter,sum_insert hn,← card_filter,if_neg (G.loopless.irrefl a),zero_add]
    rw [e]
    change (W.filter (G.Adj a)).card + (2*m+(W.filter (G.Adj a)).card) = _
    omega

noncomputable def dn (G : SimpleGraph V) (S : Finset V) (i : V) := (S.filter (G.Adj i)).card
noncomputable def crossing (G : SimpleGraph V) (W A : Finset V) := ∑ i ∈ W \ A, dn G A i

set_option maxHeartbeats 24000000 in
omit [DecidableEq V] in
lemma swapDN (G : SimpleGraph V) (A B : Finset V) :
    (∑ i ∈ A, dn G B i) = ∑ i ∈ B, dn G A i := by
  simp only [dn,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j i]

set_option maxHeartbeats 24000000 in
lemma addDN (G : SimpleGraph V) (A B : Finset V) (dis : Disjoint A B) (i : V) :
    dn G (A ∪ B) i = dn G A i + dn G B i := by
  unfold dn
  rw [filter_union,card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) dis)]

set_option maxHeartbeats 24000000 in
lemma eraseDN (G : SimpleGraph V) (A : Finset V) (i x : V) (hx : x ∈ A) (ix : G.Adj i x) :
    dn G (A.erase x) i + 1 = dn G A i := by
  have eq : (A.erase x).filter (G.Adj i) = (A.filter (G.Adj i)).erase x := by
    ext j
    simp only [mem_filter,mem_erase,and_assoc]
  unfold dn
  have p : x ∈ A.filter (G.Adj i) := mem_filter.mpr ⟨hx,ix⟩
  rw [eq,card_erase_of_mem p]
  have := card_pos.mpr (show (A.filter (G.Adj i)).Nonempty from ⟨x,p⟩)
  omega

set_option maxHeartbeats 24000000 in
lemma addFree (G : SimpleGraph V) (W A X : Finset V) (aw : A ⊆ W) (xw : X ⊆ W)
    (dis : Disjoint A X) (ind : ∀ i ∈ X, ∀ j ∈ X, ¬ G.Adj i j) :
    crossing G W (A ∪ X) + 2*(∑ i ∈ X, dn G A i) =
      crossing G W A + ∑ i ∈ X, dn G W i := by
  have c (B : Finset V) (bw : B ⊆ W) :
      crossing G W B + (∑ i ∈ B, dn G B i) = ∑ i ∈ B, dn G W i := countInside G W B bw
  have z := c (A ∪ X) (union_subset aw xw)
  have zero : (∑ i ∈ X, dn G X i) = 0 :=
    sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (ind i hi))
  rw [sum_union dis,sum_union dis] at z
  simp_rw [addDN G A X dis,sum_add_distrib,zero,swapDN G A X] at z
  have := c A aw
  omega

end ChargeFlip

/- Two nonadjacent vertices of weight two force both neighborhood sums to be tight. -/
namespace ChargeFlip
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [DecidableEq V]

set_option maxHeartbeats 24000000 in
lemma soloInd (G : SimpleGraph V) (tri : G.CliqueFree 3) (Z : Finset V) (x : V) :
    ∀ i ∈ Z.filter (G.Adj x), ∀ j ∈ Z.filter (G.Adj x), ¬ G.Adj i j :=
  fun _ hi _ hj ij => tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ij⟩)

set_option maxHeartbeats 24000000 in
lemma smallComplete (G : SimpleGraph V) (tri : G.CliqueFree 3) (C : Finset V)
    (cl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j) : C.card ≤ 2 := by
  by_contra! h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < C.card by omega)
  have := card_erase_of_mem hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (C.erase i).card by omega)
  have := card_erase_of_mem hj
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((C.erase i).erase j).card by omega)
  obtain ⟨ji,ju⟩ := mem_erase.mp hj
  obtain ⟨kj,h⟩ := mem_erase.mp hk
  obtain ⟨ki,ku⟩ := mem_erase.mp h
  exact tri _ (is3Clique_triple_iff.mpr ⟨cl k ku j ju kj,cl k ku i hi ki,cl j ju i hi ji⟩)

set_option maxHeartbeats 24000000 in
lemma soloPair (G : SimpleGraph V) (Z : Finset V) (w : V → ℕ) (tri : G.CliqueFree 3)
    (total : 14 ≤ ∑ i ∈ Z, w i)
    (test : ∀ A ⊆ Z, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) → (∑ i ∈ A, w i) ≤ 5)
    (x y : V) (hx : x ∈ Z) (hy : y ∈ Z) (wx : w x=2) (wy : w y=2)
    (ne : x ≠ y) (no : ¬ G.Adj x y) :
    (∑ i ∈ Z, w i)=14 ∧ (∑ i ∈ Z.filter (G.Adj x), w i)=5 ∧
    (∑ i ∈ Z.filter (G.Adj x) ∩ Z.filter (G.Adj y), w i) ≤ 2 := by
  let X := Z.filter (G.Adj x)
  let Y := Z.filter (G.Adj y)
  let R := Z \ (X ∪ Y)
  have xs : X ⊆ Z := filter_subset _ _
  have ys : Y ⊆ Z := filter_subset _ _
  have rs : R ⊆ Z := sdiff_subset
  have rev : ¬ G.Adj y x := fun a => no a.symm
  have xr : x ∈ R := by simp [R,X,Y,hx,rev]
  have yr : y ∈ R := by simp [R,X,Y,hy,no]
  have xn (i : V) (hi : i ∈ R) : ¬ G.Adj x i := fun a =>
    (mem_sdiff.mp hi).2 (mem_union.mpr (.inl (mem_filter.mpr ⟨rs hi,a⟩)))
  have yn (i : V) (hi : i ∈ R) : ¬ G.Adj y i := fun a =>
    (mem_sdiff.mp hi).2 (mem_union.mpr (.inr (mem_filter.mpr ⟨rs hi,a⟩)))
  have extra (a : V) (ha : a ∈ R) (wa : w a=2) (an : ∀ i ∈ R, ¬ G.Adj a i)
      (A : Finset V) (ar : A ⊆ R) (out : a ∉ A) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) :
      (∑ i ∈ A, w i) ≤ 3 := by
    have h := test (insert a A) (insert_subset (rs ha) (ar.trans rs)) (by
      intro i hi j hj ij
      rcases mem_insert.mp hi with rfl|ia <;> rcases mem_insert.mp hj with rfl|ja
      · exact ij.ne rfl
      · exact an j (ar ja) ij
      · exact an i (ar ia) ij.symm
      · exact ind i ia j ja ij)
    rw [sum_insert out] at h
    omega
  have dx : (∑ i ∈ X, w i) ≤ 5 := test X xs (soloInd G tri Z x)
  have dy : (∑ i ∈ Y, w i) ≤ 5 := test Y ys (soloInd G tri Z y)
  have ex : (∑ i ∈ Y \ X, w i) ≤ 3 := by
    have a : Y \ X ⊆ Y := sdiff_subset
    have out : x ∉ Y \ X := by simp [Y,rev]
    have h := test (insert x (Y \ X)) (insert_subset hx (a.trans ys)) (by
      have u (i : V) (hi : i ∈ Y \ X) : ¬ G.Adj x i := fun b =>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨ys (a hi),b⟩)
      intro i hi j hj ij
      rcases mem_insert.mp hi with rfl|ia <;> rcases mem_insert.mp hj with rfl|ja
      · exact ij.ne rfl
      · exact u j ja ij
      · exact u i ia ij.symm
      · exact soloInd G tri Z y i (a ia) j (a ja) ij)
    rw [sum_insert out] at h
    omega
  let U := R \ {x,y}
  have ur : U ⊆ R := sdiff_subset
  have thin (A : Finset V) (au : A ⊆ U) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) :
      (∑ i ∈ A, w i) ≤ 1 := by
    have ya : y ∉ A := fun h => (mem_sdiff.mp (au h)).2 (by simp)
    have xa : x ∉ A := fun h => (mem_sdiff.mp (au h)).2 (by simp)
    have a := extra x xr wx xn (insert y A) (insert_subset yr (au.trans ur))
      (by simp [ne,xa]) (by
        intro i hi j hj ij
        rcases mem_insert.mp hi with rfl|ia <;> rcases mem_insert.mp hj with rfl|ja
        · exact ij.ne rfl
        · exact yn j (ur (au ja)) ij
        · exact yn i (ur (au ia)) ij.symm
        · exact ind i ia j ja ij)
    rw [sum_insert ya] at a
    omega
  let C := U.filter fun i => 0 < w i
  have cu : C ⊆ U := filter_subset _ _
  have clique := smallComplete G tri C (by
    intro i hi j hj ij
    by_contra a
    have b : ¬ G.Adj j i := fun h => a h.symm
    have p := thin {i,j} (insert_subset (cu hi) (singleton_subset_iff.mpr (cu hj))) (by simp [a,b])
    rw [sum_pair ij] at p
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega)
  have c : (∑ i ∈ U, w i) ≤ C.card := by
    simp only [C,card_filter]
    apply sum_le_sum
    intro i hi
    have p := thin {i} (singleton_subset_iff.mpr hi) (by simp)
    rw [sum_singleton] at p
    split_ifs <;> omega
  have r := sum_sdiff (insert_subset xr (singleton_subset_iff.mpr yr)) (f := w)
  rw [sum_pair ne] at r
  have z := sum_sdiff (union_subset xs ys) (f := w)
  have s : (∑ i ∈ X ∪ Y, w i)+(∑ i ∈ X ∩ Y, w i)=(∑ i ∈ X, w i)+(∑ i ∈ Y, w i) := sum_union_inter
  have e := sum_sdiff (show X ∩ Y ⊆ Y from inter_subset_right) (f := w)
  rw [show Y \ (X ∩ Y)=Y \ X by ext; simp] at e
  change (∑ i ∈ U, w i)+_=∑ i ∈ R, w i at r
  change (∑ i ∈ R, w i)+_=∑ i ∈ Z, w i at z
  change _ ∧ (∑ i ∈ X, w i)=5 ∧ (∑ i ∈ X ∩ Y, w i) ≤ 2
  omega
end ChargeFlip

/- A triangle-free graph with these weight bounds has at most four double vertices. -/
namespace ChargeFlip
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [DecidableEq V]

set_option maxHeartbeats 24000000 in
omit [DecidableEq V] in
lemma soloSwap (G : SimpleGraph V) (A B : Finset V) (w : V → ℕ) :
    (∑ x ∈ A, ∑ i ∈ B.filter (G.Adj x), w i) = ∑ i ∈ B, dn G A i * w i := by
  simp only [sum_filter,dn,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by simp only [G.adj_comm x i]

set_option maxHeartbeats 24000000 in
lemma soloFour (G : SimpleGraph V) (Z : Finset V) (w : V → ℕ) (tri : G.CliqueFree 3)
    (cap : ∀ i ∈ Z, w i ≤ 2) (total : 14 ≤ ∑ i ∈ Z, w i)
    (test : ∀ A ⊆ Z, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) → (∑ i ∈ A, w i) ≤ 5) :
    let F := Z.filter fun i => w i=2
    F.card ≤ 4 ∧ (4 ≤ F.card → ∀ x ∈ F, (∑ i ∈ Z.filter (G.Adj x), w i)=5) := by
  intro F
  have fz : F ⊆ Z := filter_subset _ _
  have wt (i : V) (hi : i ∈ F) : w i=2 := (mem_filter.mp hi).2
  have ub (x : V) : dn G F x ≤ 2 := by
    have a := test _ ((filter_subset (G.Adj x) F).trans fz) (soloInd G tri F x)
    rw [sum_congr rfl (fun i hi => wt i (mem_filter.mp hi).1),sum_const,smul_eq_mul] at a
    unfold dn
    omega
  have tight (many : 4 ≤ F.card) (x : V) (hx : x ∈ F) :
      (∑ i ∈ Z, w i)=14 ∧ (∑ i ∈ Z.filter (G.Adj x), w i)=5 := by
    have e : (F \ insert x (F.filter (G.Adj x))).card + (insert x (F.filter (G.Adj x))).card=F.card :=
      card_sdiff_add_card_eq_card (insert_subset hx (filter_subset _ _))
    rw [card_insert_of_notMem (by simp)] at e
    have b : (F.filter (G.Adj x)).card ≤ 2 := ub x
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (F \ insert x (F.filter (G.Adj x))).card by omega)
    obtain ⟨yf,yn⟩ := mem_sdiff.mp hy
    have ne : x ≠ y := fun h => yn (mem_insert.mpr (.inl h.symm))
    have no : ¬ G.Adj x y := fun h => yn (mem_insert.mpr (.inr (mem_filter.mpr ⟨yf,h⟩)))
    have z := soloPair G Z w tri total test x y (fz hx) (fz yf) (wt x hx) (wt y yf) ne no
    exact ⟨z.1,z.2.1⟩
  refine ⟨?_,fun a x hx => (tight a x hx).2⟩
  by_contra! a
  have many : 4 ≤ F.card := by omega
  have low (x : V) (hx : x ∈ F) : F.card ≤ dn G F x+3 := by
    let C := F \ insert x (F.filter (G.Adj x))
    have outside (i : V) (hi : i ∈ C) : i ∈ F ∧ i ≠ x ∧ ¬ G.Adj x i := by
      simp [C] at hi
      exact ⟨hi.1,hi.2.1,fun h => hi.2.2 hi.1 h⟩
    have u := smallComplete G tri C (by
      intro i hi j hj ij
      obtain ⟨ix,ine,xi⟩ := outside i hi
      obtain ⟨jx,jne,xj⟩ := outside j hj
      by_contra no
      have b : ¬ G.Adj j i := fun h => no h.symm
      have c : ¬ G.Adj i x := fun h => xi h.symm
      have d : ¬ G.Adj j x := fun h => xj h.symm
      have v := test {i,j,x} (insert_subset (fz ix) (insert_subset (fz jx) (singleton_subset_iff.mpr (fz hx))))
        (by simp [no,b,c,d,xi,xj])
      simp [sum_insert,ij,ine,jne,wt i ix,wt j jx,wt x hx] at v)
    have e : C.card + (insert x (F.filter (G.Adj x))).card=F.card :=
      card_sdiff_add_card_eq_card (insert_subset hx (filter_subset _ _))
    rw [card_insert_of_notMem (by simp)] at e
    unfold dn
    omega
  have common (x : V) (hx : x ∈ F) (y : V) (hy : y ∈ F) (ne : x ≠ y) (no : ¬ G.Adj x y) :
      ∃ z ∈ F, G.Adj x z ∧ G.Adj y z := by
    let X := F.filter (G.Adj x)
    let Y := F.filter (G.Adj y)
    have sub : X ∪ Y ⊆ F \ {x,y} := by
      have rev : ¬ G.Adj y x := fun h => no h.symm
      intro i hi
      exact mem_sdiff.mpr ⟨union_subset (filter_subset _ _) (filter_subset _ _) hi,by
        intro m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl <;> simp [X,Y,no,rev] at hi⟩
    have u := card_le_card sub
    have v := card_sdiff_add_card_eq_card (insert_subset hx (singleton_subset_iff.mpr hy))
    rw [card_pair ne] at v
    have e := card_union_add_card_inter X Y
    have h : F.card ≤ X.card+3 := low x hx
    have k : F.card ≤ Y.card+3 := low y hy
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (X ∩ Y).card by omega)
    obtain ⟨xz,yz⟩ := mem_inter.mp hz
    exact ⟨z,(mem_filter.mp xz).1,(mem_filter.mp xz).2,(mem_filter.mp yz).2⟩
  have one (i : V) (hi : i ∈ Z) (wi : w i=1) : dn G F i ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xf,ix⟩ := mem_filter.mp hx
    obtain ⟨yf,iy⟩ := mem_filter.mp hy
    by_contra ne
    have no : ¬ G.Adj x y := fun h => tri _ (is3Clique_triple_iff.mpr ⟨ix,iy,h⟩)
    obtain ⟨z,hz,xz,yz⟩ := common x xf y yf ne no
    have v := (soloPair G Z w tri total test x y (fz xf) (fz yf) (wt x xf) (wt y yf) ne no).2.2
    have iz : i ≠ z := fun h => by have := wt z hz; rw [h] at wi; omega
    have sub : ({i,z} : Finset V) ⊆ Z.filter (G.Adj x) ∩ Z.filter (G.Adj y) :=
      insert_subset (mem_inter.mpr ⟨mem_filter.mpr ⟨hi,ix.symm⟩,mem_filter.mpr ⟨hi,iy.symm⟩⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_filter.mpr ⟨fz hz,xz⟩,mem_filter.mpr ⟨fz hz,yz⟩⟩))
    have b := sum_le_sum_of_subset sub (f := w)
    rw [sum_pair iz,wi,wt z hz] at b
    omega
  have p := sum_le_sum (s := Z) (fun i hi =>
    show dn G F i * w i ≤ w i + (if w i=2 then 2 else 0) by
      have h := ub i
      have k := cap i hi
      interval_cases d : w i
      · simp
      · have := one i hi d
        simp
        omega
      · simp
        omega)
  rw [sum_add_distrib,← sum_filter,← soloSwap,sum_congr rfl (fun i hi => (tight many i hi).2),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at p
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.card by omega)
  have := (tight many x hx).1
  change F.card*5 ≤ (∑ i ∈ Z, w i)+F.card*2 at p
  omega
end ChargeFlip

/- The sum of internal degrees over the seven attachment sets is large. -/
namespace ChargeFlip
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [DecidableEq V]

set_option maxHeartbeats 24000000 in
lemma soloMass (G : SimpleGraph V) (Z : Finset V) (tri : G.CliqueFree 3) (size : Z.card=14)
    (d k : V → ℕ) (vol : (∑ i ∈ Z, d i)=56)
    (part : ∀ i ∈ Z, d i+k i=6) (pos : ∀ i ∈ Z, 1 ≤ k i)
    (act : ∀ i ∈ Z, d i=dn G Z i)
    (test : ∀ A ⊆ Z, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) → (∑ i ∈ A, d i) ≤ 5+3*A.card) :
    106 ≤ (∑ i ∈ Z, k i*d i) ∨
    (104 ≤ (∑ i ∈ Z, k i*d i) ∧ ∃ x ∈ Z, d x=5 ∧ (∑ i ∈ Z.filter (G.Adj x), k i)=10) := by
  let w (i : V) := d i-3
  let F := Z.filter fun i => w i=2
  have ub (i : V) (hi : i ∈ Z) : d i ≤ 5 := by have := part i hi; have := pos i hi; omega
  have hiw (i : V) (hi : i ∈ Z) : w i ≤ 2 := by have := ub i hi; unfold w; omega
  have total : 14 ≤ ∑ i ∈ Z, w i := by
    have u := sum_le_sum (s := Z) fun i _ => show d i ≤ w i+3 by unfold w; omega
    rw [sum_add_distrib,sum_const,smul_eq_mul] at u
    omega
  have bound (A : Finset V) (az : A ⊆ Z) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) :
      (∑ i ∈ A, w i) ≤ 5 := by
    let X := A.filter fun i => 3 ≤ d i
    have xa : X ⊆ A := filter_subset _ _
    have a := test X (xa.trans az) (fun i hi j hj => ind i (xa hi) j (xa hj))
    have b : (∑ i ∈ X, w i)=(∑ i ∈ A, w i) := sum_subset xa fun i hi no => by
      have h : ¬3 ≤ d i := fun e => no (mem_filter.mpr ⟨hi,e⟩)
      unfold w; omega
    have c := sum_congr (show X=X from rfl) fun i hi =>
      show w i+3=d i from Nat.sub_add_cancel (mem_filter.mp hi).2
    rw [sum_add_distrib,sum_const,smul_eq_mul] at c
    change (∑ i ∈ X, w i)+X.card*3=(∑ i ∈ X, d i) at c
    omega
  obtain ⟨fc,four⟩ := soloFour G Z w tri hiw total bound
  change F.card ≤ 4 at fc
  have fz : F ⊆ Z := filter_subset _ _
  have fw (i : V) (hi : i ∈ F) : w i=2 := (mem_filter.mp hi).2
  have fund (i : V) (hi : i ∈ Z) : d i ≤ 4+(if w i=2 then 1 else 0) := by
    have := ub i hi; unfold w; split_ifs <;> omega
  have few (i : V) (hi : i ∈ Z) : 4 ≤ d i+F.card := by
    have c := sum_le_sum (s := Z.erase i) fun j hj => fund j (mem_erase.mp hj).2
    rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter,card_erase_of_mem hi] at c
    have s : ((Z.erase i).filter fun j => w j=2).card ≤ F.card :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    have := sum_erase_add Z (fun i => d i) hi
    omega
  by_cases small : F.card ≤ 2
  · left
    have b := sum_le_sum (s := Z) fun i hi =>
      show 8 ≤ k i*d i + (if w i=2 then 3 else 0) by
        have u : 2 ≤ d i := by have := few i hi; omega
        have v := ub i hi
        have e := part i hi
        unfold w
        interval_cases t : d i <;> simp <;> omega
    rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at b
    change Z.card*8 ≤ (∑ i ∈ Z, k i*d i)+F.card*3 at b
    omega
  have eq : (∑ i ∈ Z, w i)=14 := by
    by_contra bad
    exact small (smallComplete G tri F (by
      intro i hi j hj ne
      by_contra no
      exact bad (soloPair G Z w tri total bound i j (fz hi) (fz hj) (fw i hi) (fw j hj) ne no).1))
  have good (i : V) (hi : i ∈ Z) : w i+3=d i := by
    have a := sum_le_sum (s := Z.erase i) fun j _ => show d j ≤ w j+3 by unfold w; omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hi] at a
    have := sum_erase_add Z (fun i => d i) hi
    have := sum_erase_add Z (fun i => w i) hi
    unfold w at *
    omega
  have b := sum_le_sum (s := Z) fun i hi =>
    show 12 ≤ k i*d i + d i + (if w i=2 then 2 else 0) by
      have u : 3 ≤ d i := by have := good i hi; omega
      have v := ub i hi
      have e := part i hi
      unfold w
      interval_cases t : d i <;> simp <;> omega
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at b
  change Z.card*12 ≤ (∑ i ∈ Z, k i*d i)+(∑ i ∈ Z, d i)+F.card*2 at b
  by_cases cases : F.card=3
  · left; omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.card by omega)
  have dx : d x=5 := by have := good x (fz hx); have := fw x hx; omega
  have t := four (show 4 ≤ F.card by omega) x hx
  have a := sum_congr (show Z.filter (G.Adj x)=Z.filter (G.Adj x) from rfl) fun i hi =>
    show w i+k i=3 by
      have := good i (mem_filter.mp hi).1
      have := part i (mem_filter.mp hi).1
      omega
  rw [sum_add_distrib,sum_const,smul_eq_mul] at a
  have z : (Z.filter (G.Adj x)).card=5 := (act x (fz hx)).symm.trans dx
  exact .inr ⟨by omega,x,fz hx,dx,by omega⟩
end ChargeFlip

/- Switching a column and optionally one extra vertex gives strict upper bounds. -/
namespace ChargeFlip
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [DecidableEq V]

set_option maxHeartbeats 24000000 in
lemma soloColumns (G : SimpleGraph V) (W N Z : Finset V) (tri : G.CliqueFree 3)
    (nw : N ⊆ W) (zw : Z ⊆ W) (nz : Disjoint N Z) (seven : N.card=7)
    (free : ∀ i ∈ N, ∀ j ∈ N, ¬ G.Adj i j)
    (size : Z.card=14) (five : ∀ j ∈ N, dn G W j=5) (four : ∀ j ∈ N, dn G Z j=4)
    (six : ∀ i ∈ Z, dn G W i=6) (pos : ∀ i ∈ Z, 1 ≤ dn G N i)
    (part : ∀ i ∈ Z, dn G Z i+dn G N i=6) (vol : (∑ i ∈ Z, dn G Z i)=56)
    (cap : ∀ A ⊆ W, crossing G W A ≤ 45) : False := by
  let d := dn G Z
  let k := dn G N
  have start (P : Finset V) (ps : P ⊆ N) : crossing G W P=P.card*5 := by
    have a : crossing G W P+(∑ i ∈ P, dn G P i)=∑ i ∈ P, dn G W i :=
      countInside G W P (ps.trans nw)
    have u : (∑ i ∈ P, dn G P i)=0 := sum_eq_zero fun i hi =>
      card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j hj => free i (ps hi) j (ps hj))
    rw [u,add_zero,sum_congr (show P=P from rfl) (fun i hi => five i (ps hi)),sum_const,smul_eq_mul] at a
    exact a
  have flip (P A : Finset V) (ps : P ⊆ N) (az : A ⊆ Z) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) :
      crossing G W (P ∪ A) + 2*(∑ i ∈ A, dn G P i) = P.card*5+A.card*6 := by
    have h := addFree G W P A (ps.trans nw) (az.trans zw) (Disjoint.mono ps az nz) ind
    rw [start P ps,sum_congr (show A=A from rfl) (fun i hi => six i (az hi)),sum_const,smul_eq_mul] at h
    exact h
  have mass (A : Finset V) (az : A ⊆ Z) : (∑ i ∈ A, d i)+(∑ i ∈ A, k i)=A.card*6 := by
    rw [← sum_add_distrib,sum_congr (show A=A from rfl) (fun i hi => part i (az hi)),sum_const,smul_eq_mul]
  have bound (A : Finset V) (az : A ⊆ Z) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) :
      (∑ i ∈ A, d i) ≤ 5+3*A.card := by
    have a := flip N A (Subset.refl _) az ind
    have b := cap _ (union_subset nw (az.trans zw))
    have u := mass A az
    change _ + 2*(∑ i ∈ A, k i)=_ at a
    omega
  let J := fun j => Z.filter (G.Adj j)
  have c (j : V) (hj : j ∈ N) :
      (∑ i ∈ J j, d i) ≤ 15 ∧ ∀ x ∈ Z, d x=5 →
      (∑ i ∈ J j, d i) ≤ 13+dn G (Z.filter (G.Adj x)) j+(if G.Adj x j then 2 else 0) := by
    let A := J j
    let P := N.erase j
    have az : A ⊆ Z := filter_subset _ _
    have ps : P ⊆ N := erase_subset _ _
    have ca : A.card=4 := four j hj
    have cp : P.card=6 := by rw [show P=N.erase j from rfl,card_erase_of_mem hj,seven]
    have a := flip P A ps az (soloInd G tri Z j)
    have s := union_subset (ps.trans nw) (az.trans zw)
    have b := cap _ s
    have u := mass A az
    have v := sum_congr (show A=A from rfl) fun i hi => eraseDN G N i j hj (mem_filter.mp hi).2.symm
    rw [sum_add_distrib,sum_const,smul_eq_mul] at v
    change (∑ i ∈ A, dn G P i)+A.card*1=(∑ i ∈ A, k i) at v
    have base : (∑ i ∈ A, d i) ≤ 15 := by omega
    refine ⟨base,?_⟩
    intro x hx dx
    change (∑ i ∈ A, d i) ≤ _
    split_ifs with xj
    · omega
    have out : x ∉ P ∪ A := by
      intro m
      rcases mem_union.mp m with p|q
      · exact disjoint_left.mp nz (ps p) hx
      exact xj (mem_filter.mp q).2.symm
    have dis := disjoint_singleton_right.mpr out
    have ws := singleton_subset_iff.mpr (zw hx)
    have f := addFree G W (P ∪ A) {x} s ws dis (by simp)
    rw [sum_singleton,sum_singleton,addDN G P A (Disjoint.mono ps az nz),six x hx] at f
    have h := cap _ (union_subset s ws)
    have t : dn G A x=dn G (Z.filter (G.Adj x)) j := by
      simp only [A,J,dn,filter_filter,and_comm]
    have pk : dn G P x ≤ k x := card_le_card (filter_subset_filter _ ps)
    have p : d x+k x=6 := part x hx
    omega
  have e : (∑ j ∈ N, ∑ i ∈ J j, d i)=∑ i ∈ Z, k i*d i := soloSwap G N Z d
  rcases soloMass G Z tri size d k vol part pos (fun i _ => rfl) bound with m|⟨m,x,hx,dx,t⟩
  · have b := sum_le_sum (s := N) fun j hj => (c j hj).1
    rw [sum_const,smul_eq_mul] at b
    omega
  have b := sum_le_sum (s := N) fun j hj => (c j hj).2 x hx dx
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,swapDN,← sum_filter,sum_const,smul_eq_mul] at b
  change (∑ j ∈ N, ∑ i ∈ J j, d i) ≤ N.card*13+(∑ i ∈ Z.filter (G.Adj x), k i)+k x*2 at b
  have p : d x+k x=6 := part x hx
  omega
end ChargeFlip

/- A degree-seven vertex with five on its neighborhood and six everywhere else. -/
namespace ChargeFlip
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [DecidableEq V]

set_option maxHeartbeats 24000000 in
lemma uniformCut (G : SimpleGraph V) (W : Finset V) (size : W.card=22)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (h : V) (hw : h ∈ W) (hq : (W.filter (G.Adj h)).card=7) :
    let N := W.filter (G.Adj h)
    let Z := (W.erase h) \ N
    (∀ j ∈ N, (W.filter (G.Adj j)).card=5) → (∀ i ∈ Z, (W.filter (G.Adj i)).card=6) →
    ∃ c : V → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34 := by
  intro N Z five six
  have seven : N.card=7 := hq
  have ns : N ⊆ W.erase h := fun i hi =>
    mem_erase.mpr ⟨(mem_filter.mp hi).2.ne',(mem_filter.mp hi).1⟩
  have nw : N ⊆ W := filter_subset _ _
  have zs : Z ⊆ W.erase h := sdiff_subset
  have zw : Z ⊆ W := zs.trans (erase_subset _ _)
  have nz : Disjoint N Z := sdiff_disjoint.symm
  have n : Z.card=14 := by
    have e : Z.card+N.card=(W.erase h).card := card_sdiff_add_card_eq_card ns
    rw [card_erase_of_mem hw] at e
    omega
  have free : ∀ i ∈ N, ∀ j ∈ N, ¬ G.Adj i j := soloInd G tri W h
  have away (i : V) (hi : i ∈ Z) : ¬ G.Adj h i :=
    fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨zw hi,e⟩)
  have pos (i : V) (hi : i ∈ Z) : 1 ≤ dn G N i := by
    obtain ⟨j,hj,hj',ij⟩ := common h hw i (zw hi) (mem_erase.mp (zs hi)).1.symm (away i hi)
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨hj,hj'⟩,ij⟩⟩
  have split (i : V) :
      dn G Z i + dn G N i + (if G.Adj h i then 1 else 0)=dn G W i := by
    have a := sum_sdiff ns (f := fun j => if G.Adj i j then 1 else 0)
    have b := sum_erase_add W (fun j => if G.Adj i j then 1 else 0) hw
    rw [G.adj_comm i h] at b
    simp only [Z,dn,card_filter]
    rw [a,b]
  have four (j : V) (hj : j ∈ N) : dn G Z j=4 := by
    have a := split j
    have e : dn G N j=0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr (free j hj))
    have q : dn G W j=5 := five j hj
    rw [if_pos (mem_filter.mp hj).2] at a
    omega
  have part (i : V) (hi : i ∈ Z) : dn G Z i+dn G N i=6 := by
    have a := split i
    rw [if_neg (away i hi),add_zero] at a
    exact a.trans (six i hi)
  have vol := sum_congr (show Z=Z from rfl) part
  rw [sum_add_distrib,swapDN G Z N,sum_congr (show N=N from rfl) four,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul] at vol
  have all : (∑ i ∈ W, dn G W i)=126 := by
    have a := sum_sdiff ns (f := fun i => dn G W i)
    have b := sum_erase_add W (fun i => dn G W i) hw
    change (∑ i ∈ Z, dn G W i)+(∑ i ∈ N, dn G W i)=_ at a
    rw [sum_congr (show Z=Z from rfl) (fun i hi => show dn G W i=6 from six i hi),
      sum_congr (show N=N from rfl) (fun i hi => show dn G W i=5 from five i hi),
      sum_const,sum_const,smul_eq_mul,smul_eq_mul] at a
    have q : dn G W h=7 := hq
    omega
  by_contra hard
  apply soloColumns G W N Z tri nw zw nz seven free n five four six pos part (by omega)
  intro A aw
  let c := fun i => decide (i ∈ A)
  have b : 34 < ∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0 :=
    lt_of_not_ge fun a => hard ⟨c,a⟩
  have a := DeficitCut28.cut G W A aw
  change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) +
      2*crossing G W A=∑ i ∈ W, dn G W i at a
  omega
end ChargeFlip

/- The single high vertex forces equality unless it has a degree-four neighbor. -/
namespace ChargeFlip
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [DecidableEq V]

set_option maxHeartbeats 24000000 in
lemma oneSplit (G : SimpleGraph V) (W : Finset V) (size : W.card = 22)
    (minimum : ∀ i ∈ W, 4 ≤ (W.filter (G.Adj i)).card)
    (cap : ∀ i ∈ W, (W.filter (G.Adj i)).card ≤ 7)
    (score : ∀ i ∈ W, (W.filter (G.Adj i)).card = 7 →
      56 + 2 * (∑ j ∈ W.filter (G.Adj i), (W.filter (G.Adj j)).card) ≤
      ∑ j ∈ W, (W.filter (G.Adj j)).card) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    H.card=1 →
    let q := dn G W
    ∀ h ∈ H, let N := W.filter (G.Adj h)
             let Z := (W.erase h) \ N
             49+(∑ i ∈ N, q i) ≤ (∑ i ∈ Z, q i) ∧
             ((∃ i ∈ N, q i=4) ∨ ((∀ i ∈ N, q i=5) ∧ (∀ i ∈ Z, q i=6))) := by
  intro H one q h hh N Z
  have hw := (mem_filter.mp hh).1
  have hq : q h=7 := (mem_filter.mp hh).2
  have nh : N.card=7 := hq
  have ns : N ⊆ W.erase h := fun i hi =>
    mem_erase.mpr ⟨(mem_filter.mp hi).2.ne',(mem_filter.mp hi).1⟩
  have zw : Z ⊆ W.erase h := sdiff_subset
  have card : Z.card=14 := by
    have e : Z.card+N.card=(W.erase h).card := card_sdiff_add_card_eq_card ns
    rw [card_erase_of_mem hw] at e
    omega
  have high (i : V) (hi : i ∈ Z) : q i ≤ 6 := by
    obtain ⟨ne,iw⟩ := mem_erase.mp (zw hi)
    have a : q i ≤ 7 := cap i iw
    have b : q i ≠ 7 := fun e => ne (card_le_one.mp one.le i (mem_filter.mpr ⟨iw,e⟩) h hh)
    omega
  have b : 56+2*(∑ i ∈ N, q i) ≤ ∑ i ∈ W, q i := score h hw hq
  have s := sum_sdiff ns (f := fun i => q i)
  have u := sum_erase_add W (fun i => q i) hw
  change (∑ i ∈ Z, q i)+(∑ i ∈ N, q i)=∑ i ∈ W.erase h, q i at s
  refine ⟨by omega,?_⟩
  by_cases small : ∃ i ∈ N, q i=4
  · exact .inl small
  have low (i : V) (hi : i ∈ N) : 5 ≤ q i := by
    have a : 4 ≤ q i := minimum i (mem_filter.mp hi).1
    have b : q i ≠ 4 := fun e => small ⟨i,hi,e⟩
    omega
  have z := sum_le_sum high
  have n := sum_le_sum low
  rw [sum_const,smul_eq_mul] at z n
  right
  constructor
  · intro i hi
    have a := sum_le_sum (s := N.erase i) fun j hj => low j (mem_erase.mp hj).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem hi] at a
    have := sum_erase_add N (fun j => q j) hi
    have := low i hi
    omega
  · intro i hi
    have a := sum_le_sum (s := Z.erase i) fun j hj => high j (mem_erase.mp hj).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem hi] at a
    have := sum_erase_add Z (fun j => q j) hi
    have := high i hi
    omega
end ChargeFlip

/- Assign each outside vertex to a neighbor in a dominating triple. Sum the three cuts. -/
namespace ChargeFlip
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [DecidableEq V]

set_option maxHeartbeats 24000000 in
lemma soloTriple (G : SimpleGraph V) (W N Z C : Finset V) (tri : G.CliqueFree 3)
    (nw : N ⊆ W) (zw : Z ⊆ W) (nz : Disjoint N Z)
    (free : ∀ i ∈ N, ∀ j ∈ N, ¬ G.Adj i j)
    (size : Z.card=14) (cz : C ⊆ Z) (three : C.card=3)
    (ind : ∀ i ∈ C, ∀ j ∈ C, ¬ G.Adj i j)
    (dom : ∀ i ∈ Z \ C, ∃ j ∈ C, G.Adj j i)
    (q k : V → ℕ) (qw : ∀ i, q i=dn G W i) (kn : ∀ i, k i=dn G N i)
    (part : ∀ i ∈ Z, dn G Z i+k i=q i)
    (cols : (∑ i ∈ Z, k i)+7=∑ i ∈ N, q i)
    (all : (∑ i ∈ N, q i)+(∑ i ∈ Z, q i)+7=∑ i ∈ W, q i)
    (cap : ∀ X ⊆ W, 2*crossing G W X+36 ≤ ∑ i ∈ W, q i) :
    159 ≤ (∑ i ∈ N, q i)+(∑ i ∈ Z, q i)+2*(∑ i ∈ C, q i) := by
  let U := Z \ C
  have uz : U ⊆ Z := sdiff_subset
  have cardU : U.card=11 := by have a : U.card+C.card=Z.card := card_sdiff_add_card_eq_card cz; omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < C.card by omega)
  have pick (i : V) : ∃ j, i ∈ U → j ∈ C ∧ G.Adj j i := by
    by_cases h : i ∈ U
    · obtain ⟨j,hj,ji⟩ := dom i h
      exact ⟨j,fun _ => ⟨hj,ji⟩⟩
    exact ⟨v,fun m => False.elim (h m)⟩
  choose f hf using pick
  let A (x : V) := U.filter fun i => f i=x
  have sumA (b : V → ℕ) : (∑ x ∈ C, ∑ i ∈ A x, b i)=∑ i ∈ U, b i :=
    sum_fiberwise_of_maps_to (g := f) (fun i hi => (hf i hi).1) b
  have base : crossing G W N=∑ i ∈ N, q i := by
    have a : crossing G W N+(∑ i ∈ N, dn G N i)=∑ i ∈ N, dn G W i := countInside G W N nw
    rw [sum_eq_zero (f := fun i => dn G N i) (fun i hi =>
      card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))),add_zero] at a
    exact a.trans (sum_congr rfl (fun i _ => (qw i).symm))
  have cut (x : V) (hx : x ∈ C) :
      2*(∑ i ∈ N, q i)+2*(∑ i ∈ C, q i)+4*k x+2*(∑ i ∈ A x, q i)+4*(∑ _i ∈ A x, 1)+36 ≤
      (∑ i ∈ W, q i)+4*(∑ i ∈ C, k i)+2*q x+4*(∑ i ∈ A x, k i)+4*(∑ i ∈ A x, dn G C i) := by
    let P := C.erase x
    have pc : P ⊆ C := erase_subset _ _
    have pz := pc.trans cz
    have pw := pz.trans zw
    have au : A x ⊆ U := filter_subset _ _
    have az := au.trans uz
    have ax (i : V) (hi : i ∈ A x) : G.Adj x i := (mem_filter.mp hi).2 ▸ (hf i (au hi)).2
    have np : Disjoint N P := Disjoint.mono_right pz nz
    have dis : Disjoint (N ∪ P) (A x) := by
      refine disjoint_union_left.mpr ⟨Disjoint.mono_right az nz,?_⟩
      exact disjoint_left.mpr fun i ip ia => (mem_sdiff.mp (au ia)).2 (pc ip)
    have u := union_subset nw pw
    have a := addFree G W N P nw pw np (fun i hi j hj => ind i (pc hi) j (pc hj))
    have b := addFree G W (N ∪ P) (A x) u (az.trans zw) dis (fun i hi j hj ij =>
      tri _ (is3Clique_triple_iff.mpr ⟨ax i hi,ax j hj,ij⟩))
    have l := cap _ (union_subset u (az.trans zw))
    simp only [addDN G N P np,sum_add_distrib,← kn,← qw] at a b
    have e := sum_congr (show A x=A x from rfl) fun i hi => eraseDN G C i x hx (ax i hi).symm
    rw [sum_add_distrib] at e
    have eq : (∑ i ∈ P, q i)+q x=∑ i ∈ C, q i := sum_erase_add C _ hx
    have ek : (∑ i ∈ P, k i)+k x=∑ i ∈ C, k i := sum_erase_add C _ hx
    change (∑ i ∈ A x, dn G P i)+(∑ _i ∈ A x, 1)=∑ i ∈ A x, dn G C i at e
    omega
  have s := sum_le_sum cut
  simp only [sum_add_distrib,← mul_sum] at s
  rw [sumA q,sumA k,sumA (fun i => dn G C i),sumA (fun _ => 1)] at s
  simp only [sum_const,smul_eq_mul,three,cardU] at s
  have a : (∑ i ∈ U, q i)+(∑ i ∈ C, q i)=∑ i ∈ Z, q i := sum_sdiff cz
  have b : (∑ i ∈ U, k i)+(∑ i ∈ C, k i)=∑ i ∈ Z, k i := sum_sdiff cz
  have e : (∑ i ∈ U, dn G C i)+(∑ i ∈ C, dn G C i)=∑ i ∈ Z, dn G C i := sum_sdiff cz
  rw [sum_eq_zero (s := C) (f := fun i => dn G C i) (fun i hi =>
    card_eq_zero.mpr (filter_eq_empty_iff.mpr (ind i hi))),add_zero,swapDN G Z C] at e
  have d := sum_congr (show C=C from rfl) (fun i hi => part i (cz hi))
  rw [sum_add_distrib] at d
  change (∑ i ∈ C, dn G Z i)+(∑ i ∈ C, k i)=∑ i ∈ C, q i at d
  omega
end ChargeFlip

/- Every admissible graph with exactly one degree-seven vertex has the required cut. -/
namespace ChargeFlip
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [DecidableEq V]

set_option maxHeartbeats 24000000 in
lemma oneCut (G : SimpleGraph V) (W : Finset V) (size : W.card=22)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (minimum : ∀ i ∈ W, 4 ≤ (W.filter (G.Adj i)).card)
    (cap : ∀ i ∈ W, (W.filter (G.Adj i)).card ≤ 7)
    (score : ∀ i ∈ W, (W.filter (G.Adj i)).card = 7 →
      56 + 2 * (∑ j ∈ W.filter (G.Adj i), (W.filter (G.Adj j)).card) ≤
      ∑ j ∈ W, (W.filter (G.Adj j)).card) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    H.card=1 → ∃ c : V → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34 := by
  intro H one
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨hw,hq⟩ := mem_filter.mp hh
  let N := W.filter (G.Adj h)
  let Z := (W.erase h) \ N
  let q := dn G W
  let k := dn G N
  obtain ⟨budget,small|unif⟩ := oneSplit G W size minimum cap score one h hh
  case inr => exact uniformCut G W size tri common h hw hq unif.1 unif.2
  change 49+(∑ i ∈ N, q i) ≤ ∑ i ∈ Z, q i at budget
  obtain ⟨p,hp,pq⟩ := small
  change q p=4 at pq
  have seven : N.card=7 := hq
  have dh : q h=7 := hq
  have ns : N ⊆ W.erase h := fun i hi =>
    mem_erase.mpr ⟨(mem_filter.mp hi).2.ne',(mem_filter.mp hi).1⟩
  have nw : N ⊆ W := filter_subset _ _
  have zs : Z ⊆ W.erase h := sdiff_subset
  have zw : Z ⊆ W := zs.trans (erase_subset _ _)
  have nz : Disjoint N Z := sdiff_disjoint.symm
  have n : Z.card=14 := by
    have e : Z.card+N.card=(W.erase h).card := card_sdiff_add_card_eq_card ns
    rw [card_erase_of_mem hw] at e
    omega
  have ub (i : V) (hi : i ∈ Z) : q i ≤ 6 := by
    have a : q i ≤ 7 := cap i (zw hi)
    have b : q i ≠ 7 := fun e => (mem_erase.mp (zs hi)).1
      (card_le_one.mp one.le i (mem_filter.mpr ⟨zw hi,e⟩) h hh)
    omega
  have free : ∀ i ∈ N, ∀ j ∈ N, ¬ G.Adj i j := soloInd G tri W h
  have away (i : V) (hi : i ∈ Z) : ¬ G.Adj h i :=
    fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨zw hi,e⟩)
  have split (i : V) : dn G Z i+k i+(if G.Adj h i then 1 else 0)=q i := by
    have a := sum_sdiff ns (f := fun j => if G.Adj i j then 1 else 0)
    have b := sum_erase_add W (fun j => if G.Adj i j then 1 else 0) hw
    rw [G.adj_comm i h] at b
    simp only [Z,k,q,dn,card_filter]
    rw [a,b]
  have rim (j : V) (hj : j ∈ N) : dn G Z j+1=q j := by
    have u := split j
    have v : k j=0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr (free j hj))
    rw [if_pos (mem_filter.mp hj).2,v,add_zero] at u
    exact u
  have part (i : V) (hi : i ∈ Z) : dn G Z i+k i=q i := by
    have a := split i
    rw [if_neg (away i hi),add_zero] at a
    exact a
  have cols : (∑ i ∈ Z, k i)+7=∑ i ∈ N, q i := by
    have a := sum_congr (show N=N from rfl) rim
    rw [sum_add_distrib,swapDN G N Z,sum_const,smul_eq_mul,seven] at a
    exact a
  have all : (∑ i ∈ N, q i)+(∑ i ∈ Z, q i)+7=∑ i ∈ W, q i := by
    have a := sum_sdiff ns (f := fun i => q i)
    have b := sum_erase_add W (fun i => q i) hw
    change (∑ i ∈ Z, q i)+(∑ i ∈ N, q i)=_ at a
    omega
  let C := Z.filter (G.Adj p)
  have cz : C ⊆ Z := filter_subset _ _
  have three : C.card=3 := by have a : C.card+1=q p := rim p hp; omega
  have dom (i : V) (hi : i ∈ Z \ C) : ∃ j ∈ C, G.Adj j i := by
    obtain ⟨iz,ic⟩ := mem_sdiff.mp hi
    have ne : p ≠ i := fun e => disjoint_left.mp nz hp (e.symm ▸ iz)
    have no : ¬ G.Adj p i := fun a => ic (mem_filter.mpr ⟨iz,a⟩)
    obtain ⟨j,jw,pj,ij⟩ := common p (nw hp) i (zw iz) ne no
    have jh : j ≠ h := fun e => away i iz (e ▸ ij.symm)
    have jz : j ∈ Z := mem_sdiff.mpr ⟨mem_erase.mpr ⟨jh,jw⟩,fun m => free p hp j m pj⟩
    exact ⟨j,mem_filter.mpr ⟨jz,pj⟩,ij.symm⟩
  by_contra hard
  have bound (X : Finset V) (xw : X ⊆ W) : 2*crossing G W X+36 ≤ ∑ i ∈ W, q i := by
    let c := fun i => decide (i ∈ X)
    have b : 34 < ∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0 :=
      lt_of_not_ge fun a => hard ⟨c,a⟩
    have a := DeficitCut28.cut G W X xw
    change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) +
        2*crossing G W X=∑ i ∈ W, q i at a
    obtain ⟨m,hm⟩ := twice G W
    change (∑ i ∈ W, q i)=2*m at hm
    omega
  have s := soloTriple G W N Z C tri nw zw nz free n cz three (soloInd G tri Z p) dom q k
    (fun _ => rfl) (fun _ => rfl) part cols all bound
  have z := sum_le_sum ub
  have c := sum_le_sum (s := C) fun i hi => ub i (cz hi)
  rw [sum_const,smul_eq_mul] at z c
  omega
end ChargeFlip

end Solo22

open Finset SimpleGraph Independent22 OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1
open scoped Classical

theorem result : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro W n K tri support maximal low avoid high cap mass pivots score prior
  let H := W.filter fun i => (W.filter (K.Adj i)).card = 7
  have pos : 0 < H.card := by
    obtain ⟨v,vw,vh⟩ := high
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨vw,le_antisymm (cap v vw) vh⟩⟩
  have le : H.card ≤ 3 := prior.1
  rcases (show H.card = 1 ∨ H.card = 2 ∨ H.card = 3 by omega) with h|h|h
  · exact Solo22.ChargeFlip.oneCut K W n tri (saturate K W tri support maximal) low cap score h
  · exact twoCut K W n tri (saturate K W tri support maximal) low cap score h prior.2
  exact threeCut K W n tri (saturate K W tri support maximal) low cap score h prior.2

end Child0

namespace Child1
-- Proof Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H2.R1.H1.R1.H1.R1.H3.R1.H2
-- Credit: @Digital-ZEL
/-
# A cut with at most seventeen losses in the four-high case

Write (q,k) for the degree and number of high neighbors of a low vertex.
Two vertices of type (4,4) meet only the four independent high vertices.
At 65 edges, switch from three high vertices and add profitable neighbors
of the fourth. Every high vertex must then see two vertices of high
incidence two. The two degree-five vertices partition the high set, as
do the two remaining doubles. Both complementary pairs must be edges,
but the twelve single vertices leave room for only one such edge.

At 66 edges, remove the high vertices and both twins. Write T for the
singles and S for the other remaining vertices. Each high vertex h has
a column N of five remaining neighbors, with total high incidence at
least seven. At equality the side formed by the other three high vertices
and N cuts 47 edges. Each outside single must see at least two vertices
in N or its addition cuts 49 edges. We show that for a suitable column
all these counts are tight and some double x in N sees at least three
singles. Drop x, losing four crossings, then add all its single neighbors,
gaining two crossings per neighbor. They form an independent set.
The resulting cut has at least 49 crossings, as required.

The proof uses counting and cut switches throughout.
-/
namespace Order22Four
open Finset SimpleGraph OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1
open scoped Classical

/- Two low vertices each meeting two highs must be adjacent if their
high neighborhoods partition the four high vertices. -/
set_option maxHeartbeats 18000000 in
lemma pairMeet (G : SimpleGraph (Fin 25)) (W H A : Finset (Fin 25))
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (tri : G.CliqueFree 3) (sub : A ⊆ W \ H) (two : A.card = 2)
    (pos : ∀ i ∈ W \ H, 1 ≤ (H.filter (G.Adj i)).card)
    (one : ∀ h ∈ H, (A.filter (G.Adj h)).card = 1) :
    ∀ i ∈ A, ∃ j ∈ A, G.Adj i j := by
  intro i hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (A.erase i).card by rw [card_erase_of_mem hi,two]; decide)
  obtain ⟨ne,ja⟩ := mem_erase.mp hj
  have exactPair : A = {i,j} := by
    have le : ({i,j} : Finset (Fin 25)) ⊆ A := insert_subset hi (singleton_subset_iff.mpr ja)
    exact (eq_of_subset_of_card_le le (by rw [two,card_insert_of_notMem (by simpa using ne.symm),card_singleton])).symm
  refine ⟨j,ja,?_⟩
  by_contra ij
  obtain ⟨z,hz,iz,jz⟩ := common i (mem_sdiff.mp (sub hi)).1 j (mem_sdiff.mp (sub ja)).1 ne.symm ij
  by_cases high : z ∈ H
  · exact ne (card_le_one.mp (one z high).le j (mem_filter.mpr ⟨ja,jz.symm⟩)
      i (mem_filter.mpr ⟨hi,iz.symm⟩))
  obtain ⟨h,hh⟩ := card_pos.mp (pos z (mem_sdiff.mpr ⟨hz,high⟩))
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A.filter (G.Adj h)).card by
    rw [one h (mem_filter.mp hh).1]; decide)
  have yz : G.Adj y z := by
    have ya := (mem_filter.mp hy).1
    rw [exactPair,mem_insert,mem_singleton] at ya
    rcases ya with rfl|rfl <;> assumption
  exact tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hy).2,(mem_filter.mp hh).2.symm,yz⟩)

set_option maxHeartbeats 18000000 in
lemma twoBlocks (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25))
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (tri : G.CliqueFree 3) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let S := L.filter (fun i => k i = 2)
    S.card = 4 → (L.filter (fun i => q i = 5)).card = 2 →
    (∀ i ∈ L, 1 ≤ k i) → (∀ i ∈ L, q i = 5 → k i = 2) →
    (∀ h ∈ H, (S.filter (G.Adj h)).card = 2) →
    (∀ h ∈ H, ((L.filter (G.Adj h)).filter (fun i => q i = 5)).card = 1) →
    ∀ i ∈ S, ∃ j ∈ S, G.Adj i j := by
  intro L q k S size fives pos k5 cols one
  let A := L.filter (fun i => q i = 5)
  let C := S \ A
  have asub : A ⊆ S := by
    intro i hi
    obtain ⟨il,qi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨il,k5 i il qi⟩
  have two : C.card = 2 := by
    unfold C
    rw [card_sdiff_of_subset asub,size,show A.card = 2 from fives]
  have ca (h : (Fin 25)) (hh : h ∈ H) : (A.filter (G.Adj h)).card = 1 := by
    unfold A
    rw [filter_comm]
    exact one h hh
  have cc (h : (Fin 25)) (hh : h ∈ H) : (C.filter (G.Adj h)).card = 1 := by
    have eq : C.filter (G.Adj h) = S.filter (G.Adj h) \ A.filter (G.Adj h) := by
      ext i
      simp only [C,mem_sdiff,mem_filter]
      tauto
    rw [eq,card_sdiff_of_subset (filter_subset_filter _ asub),cols h hh,ca h hh]
  have sl : S ⊆ L := filter_subset _ _
  intro i hi
  by_cases ia : i ∈ A
  · obtain ⟨j,hj,e⟩ := pairMeet G W H A common tri (asub.trans sl) fives pos ca i ia
    exact ⟨j,asub hj,e⟩
  · obtain ⟨j,hj,e⟩ := pairMeet G W H C common tri (sdiff_subset.trans sl) two pos cc i (mem_sdiff.mpr ⟨hi,ia⟩)
    exact ⟨j,(mem_sdiff.mp hj).1,e⟩

/- Switch from three high vertices, taking all profitable neighbors
of the omitted fourth. Every high column at 65 edges sees two doubles. -/
set_option maxHeartbeats 18000000 in
lemma otherThree (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (sub : H ⊆ W) (four : H.card = 4)
    (full : ∀ h ∈ H, (W.filter (G.Adj h)).card = 7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (tri : G.CliqueFree 3)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let S := L.filter (fun i => k i = 2)
    (∑ i ∈ W, q i) = 130 → S.card = 4 →
    (∀ i ∈ L, (q i = 4 ∧ k i = 4) ∨ (q i = 5 ∧ k i = 2) ∨
      (q i = 6 ∧ (k i = 1 ∨ k i = 2))) →
    (L.filter (fun i => k i = 4)).card = 2 →
    (∀ h ∈ H, ((L.filter (G.Adj h)).filter (fun i => q i = 5)).card = 1) →
    ∀ h ∈ H, (S.filter (G.Adj h)).card = 2 := by
  intro L q k S mass size types twins one
  have column (h : (Fin 25)) (hh : h ∈ H) : 2 ≤ (S.filter (G.Adj h)).card := by
    let J := H.erase h
    let N := L.filter (G.Adj h)
    let e := fun i => (J.filter (G.Adj i)).card
    have jh : J ⊆ H := erase_subset _ _
    have sz : J.card = 3 := by unfold J; rw [card_erase_of_mem hh,four]
    have ne : W.filter (G.Adj h) = N :=
      Subset.antisymm (fun i hi => mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hi).1,
        fun ih => free h hh i ih (mem_filter.mp hi).2⟩,(mem_filter.mp hi).2⟩)
        (filter_subset_filter _ sdiff_subset)
    have ns : N.card = 7 := ne ▸ full h hh
    have small : N ⊆ W \ J := by
      intro i hi
      obtain ⟨iw,il⟩ := mem_sdiff.mp (mem_filter.mp hi).1
      exact mem_sdiff.mpr ⟨iw,fun p => il (jh p)⟩
    have paid : 14*J.card + 2*(∑ i ∈ N, (q i - 2*e i)) + 34 < ∑ i ∈ W, q i :=
      move G W J N (jh.trans sub) small (fun i hi => full i (jh hi))
        (fun i hi j hj => free i (jh hi) j (jh hj))
        (fun i hi j hj ij => tri _ (is3Clique_triple_iff.mpr
          ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ij⟩)) hard
    have point (i : (Fin 25)) (hi : i ∈ N) :
        6 ≤ q i - 2*e i + 6*(if k i = 4 then 1 else 0) +
          2*(if k i = 2 then 1 else 0) + (if q i = 5 then 1 else 0) := by
      have split : e i + 1 = k i := by
        have eq : J.filter (G.Adj i) = (H.filter (G.Adj i)).erase h := by
          ext j
          simp only [J,mem_filter,mem_erase,and_assoc]
        unfold e k
        have p : h ∈ H.filter (G.Adj i) := mem_filter.mpr ⟨hh,(mem_filter.mp hi).2.symm⟩
        rw [eq,card_erase_of_mem p]
        have := card_pos.mpr (show (H.filter (G.Adj i)).Nonempty from ⟨h,p⟩)
        omega
      have := types i (mem_filter.mp hi).1
      split_ifs <;> omega
    have z := sum_le_sum point
    rw [sum_const,smul_eq_mul,ns,sum_add_distrib,sum_add_distrib,sum_add_distrib,
        ← mul_sum,← mul_sum,← card_filter,← card_filter,← card_filter] at z
    have small4 : (N.filter (fun i => k i = 4)).card ≤ 2 :=
      (card_le_card (filter_subset_filter _ (show N ⊆ L from filter_subset _ _))).trans twins.le
    have small5 : (N.filter (fun i => q i = 5)).card = 1 := one h hh
    have small2 : N.filter (fun i => k i = 2) = S.filter (G.Adj h) := filter_comm _ _ _
    rw [small2] at z
    omega
  have sum : (∑ h ∈ H, (S.filter (G.Adj h)).card) = S.card*2 := by
    simp only [card_filter]
    rw [sum_comm]
    have eq (i : (Fin 25)) (hi : i ∈ S) : (∑ h ∈ H, if G.Adj h i then 1 else (0:ℕ)) = 2 := by
      simp_rw [G.adj_comm _ i,← card_filter]
      exact (mem_filter.mp hi).2
    rw [sum_congr (show S = S from rfl) eq,sum_const,smul_eq_mul]
  have same := (sum_eq_sum_iff_of_le column).mp (by rw [sum,sum_const,smul_eq_mul,four,size])
  exact fun h hh => (same h hh).symm

/- At 65 edges, the two complementary pairs consume at least four
incidences within the four doubles. At most two are available. -/
set_option maxHeartbeats 18000000 in
lemma noPairs (G : SimpleGraph (Fin 25)) (L : Finset (Fin 25)) (q k : (Fin 25) → ℕ)
    (degree : ∀ i, (L.filter (G.Adj i)).card + k i = q i)
    (low : (∑ i ∈ L, (L.filter (G.Adj i)).card) = 74)
    (limit : ∀ i ∈ L, (∑ j ∈ L.filter (G.Adj i), (q j-2*k j)) ≤ 19)
    (types : ∀ i ∈ L, (q i = 4 ∧ k i = 4) ∨ (q i = 5 ∧ k i = 2) ∨
      (q i = 6 ∧ (k i = 1 ∨ k i = 2))) :
    let T := L.filter (fun i => k i = 1)
    let S := L.filter (fun i => k i = 2)
    T.card = 12 → S.card = 4 → (∀ i ∈ S, ∃ j ∈ S, G.Adj i j) → False := by
  intro T S single double pairs
  have ts : T ⊆ L := filter_subset _ _
  have base (i : (Fin 25)) (hi : i ∈ T) : q i = 6 ∧ k i = 1 := by
    obtain ⟨il,ki⟩ := mem_filter.mp hi
    have := types i il
    omega
  have point (i : (Fin 25)) (hi : i ∈ L) :
      (T.filter (G.Adj i)).card + (if k i = 1 then 1 else 0) + (if k i = 2 then 1 else 0) ≤
        (L.filter (G.Adj i)).card := by
    have sub : T.filter (G.Adj i) ⊆ L.filter (G.Adj i) := filter_subset_filter _ ts
    by_cases h : k i = 1
    · have a : (∑ _j ∈ T.filter (G.Adj i), (4:ℕ)) =
          ∑ j ∈ T.filter (G.Adj i), (q j-2*k j) := by
        apply sum_congr rfl
        intro j hj
        have := base j (mem_filter.mp hj).1
        omega
      have b := sum_le_sum_of_subset (f := fun j => q j-2*k j) sub
      rw [← a,sum_const,smul_eq_mul] at b
      have := limit i hi
      have := degree i
      have := base i (mem_filter.mpr ⟨hi,h⟩)
      rw [if_pos h,if_neg (by omega)]
      omega
    rw [if_neg h,add_zero]
    by_cases d : k i = 2
    · obtain ⟨j,hj,e⟩ := pairs i (mem_filter.mpr ⟨hi,d⟩)
      have neq : j ∉ T.filter (G.Adj i) := by
        intro p
        have u : k j = 1 := (mem_filter.mp (mem_filter.mp p).1).2
        have v : k j = 2 := (mem_filter.mp hj).2
        omega
      have a := card_le_card (insert_subset (mem_filter.mpr ⟨(mem_filter.mp hj).1,e⟩) sub)
      rw [card_insert_of_notMem neq] at a
      rwa [if_pos d]
    · rw [if_neg d,add_zero]
      exact card_le_card sub
  have swap : (∑ i ∈ L, (T.filter (G.Adj i)).card) = T.card * 5 := by
    simp only [card_filter]
    rw [sum_comm]
    have eq (j : (Fin 25)) (hj : j ∈ T) : (∑ i ∈ L, if G.Adj i j then 1 else (0:ℕ)) = 5 := by
      simp_rw [G.adj_comm _ j,← card_filter]
      change (L.filter (G.Adj j)).card = 5
      have := base j hj
      have := degree j
      omega
    rw [sum_congr (show T = T from rfl) eq,sum_const,smul_eq_mul]
  have z := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,low,swap,← card_filter,← card_filter] at z
  change T.card * 5 + T.card + S.card ≤ 74 at z
  omega

set_option maxHeartbeats 18000000 in
lemma exclude65 (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (sub : H ⊆ W) (four : H.card = 4)
    (full : ∀ h ∈ H, (W.filter (G.Adj h)).card = 7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let r := fun i => (L.filter (G.Adj i)).card
    L.card = 18 → (∑ i ∈ W, q i) = 130 →
    (∀ i, r i + k i = q i) → (∑ i ∈ L, k i) = 28 → (∑ i ∈ L, (7-q i)) = 24 →
    (∀ i ∈ L, (∑ j ∈ L.filter (G.Adj i), (q j-2*k j)) ≤ 19) →
    (∀ i ∈ L, (q i = 4 ∧ k i = 4) ∨ (q i = 5 ∧ k i = 2) ∨
      (q i = 6 ∧ 1 ≤ k i ∧ k i ≤ 3)) →
    (L.filter (fun i => k i = 4)).card = 2 →
    (L.filter (fun i => q i = 5)).card = 2 →
    (∀ h ∈ H, 2*((L.filter (G.Adj h)).filter (fun i => q i = 5)).card = 2) →
    (L.filter (fun i => k i = 1)).card = 12 → False := by
  intro L q k r size mass deg total deficit lim types twins fives column single
  have pos (i : (Fin 25)) (hi : i ∈ L) : 1 ≤ k i := by have := types i hi; omega
  have hiq (i : (Fin 25)) (hi : i ∈ L) : q i ≤ 6 := by have := types i hi; omega
  have eq : (L.filter (fun i => k i = 1)).card =
      12 + (L.filter (fun i => k i = 3)).card :=
    (tripleCount G W H four full free tri common size hiq pos deg total twins).1
  have tighter (i : (Fin 25)) (hi : i ∈ L) : (q i = 4 ∧ k i = 4) ∨ (q i = 5 ∧ k i = 2) ∨
      (q i = 6 ∧ (k i = 1 ∨ k i = 2)) := by
    have ne : k i ≠ 3 := by
      intro e
      have p : 0 < (L.filter (fun j => k j = 3)).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
      omega
    have := types i hi
    omega
  have double : (L.filter (fun i => k i = 2)).card = 4 := by
    have cover := sum_congr (show L = L from rfl) fun i hi =>
      show (if k i = 1 then 1 else 0) + (if k i = 2 then 1 else 0) +
        (if k i = 4 then 1 else 0) = 1 by have := tighter i hi; split_ifs <;> omega
    rw [sum_add_distrib,sum_add_distrib,← card_filter,← card_filter,← card_filter,
      single,twins,sum_const,smul_eq_mul,mul_one,size] at cover
    omega
  have one (h : (Fin 25)) (hh : h ∈ H) :
      ((L.filter (G.Adj h)).filter (fun i => q i = 5)).card = 1 := by have := column h hh; omega
  have cols := otherThree G W H sub four full free tri hard mass double tighter twins one
  have pairs := twoBlocks G W H common tri double fives pos
    (fun i hi qi => show k i = 2 by have := tighter i hi; change q i = 5 at qi; omega) cols one
  have low : (∑ i ∈ L, r i) = 74 := by
    have z := sum_congr (show L = L from rfl) fun i hi =>
      show r i + k i + (7-q i) = 7 by have := deg i; have := hiq i hi; omega
    rw [sum_add_distrib,sum_add_distrib,total,deficit,sum_const,smul_eq_mul,size] at z
    omega
  exact noPairs G L q k deg low lim tighter single double pairs

/- Addition of an independent set to a cut, including its internal price. -/
noncomputable def dn (G : SimpleGraph (Fin 25)) (S : Finset (Fin 25)) (i : (Fin 25)) := (S.filter (G.Adj i)).card
noncomputable def crossing (G : SimpleGraph (Fin 25)) (W A : Finset (Fin 25)) := ∑ i ∈ W \ A, dn G A i

set_option maxHeartbeats 18000000 in
lemma swapDN (G : SimpleGraph (Fin 25)) (A B : Finset (Fin 25)) :
    (∑ i ∈ A, dn G B i) = ∑ i ∈ B, dn G A i := by
  simp only [dn,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j i]

set_option maxHeartbeats 18000000 in
lemma addDN (G : SimpleGraph (Fin 25)) (A B : Finset (Fin 25)) (dis : Disjoint A B) (i : (Fin 25)) :
    dn G (A ∪ B) i = dn G A i + dn G B i := by
  unfold dn
  rw [filter_union,card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) dis)]

set_option maxHeartbeats 18000000 in
lemma eraseDN (G : SimpleGraph (Fin 25)) (A : Finset (Fin 25)) (i x : (Fin 25)) (hx : x ∈ A) (ix : G.Adj i x) :
    dn G (A.erase x) i + 1 = dn G A i := by
  have eq : (A.erase x).filter (G.Adj i) = (A.filter (G.Adj i)).erase x := by
    ext j
    simp only [mem_filter,mem_erase,and_assoc]
  unfold dn
  have p : x ∈ A.filter (G.Adj i) := mem_filter.mpr ⟨hx,ix⟩
  rw [eq,card_erase_of_mem p]
  have := card_pos.mpr (show (A.filter (G.Adj i)).Nonempty from ⟨x,p⟩)
  omega

set_option maxHeartbeats 18000000 in
lemma addFree (G : SimpleGraph (Fin 25)) (W A X : Finset (Fin 25)) (aw : A ⊆ W) (xw : X ⊆ W)
    (dis : Disjoint A X) (ind : ∀ i ∈ X, ∀ j ∈ X, ¬ G.Adj i j) :
    crossing G W (A ∪ X) + 2*(∑ i ∈ X, dn G A i) =
      crossing G W A + ∑ i ∈ X, dn G W i := by
  have c (B : Finset (Fin 25)) (bw : B ⊆ W) :
      crossing G W B + (∑ i ∈ B, dn G B i) = ∑ i ∈ B, dn G W i := countInside G W B bw
  have z := c (A ∪ X) (union_subset aw xw)
  have zero : (∑ i ∈ X, dn G X i) = 0 :=
    sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (ind i hi))
  rw [sum_union dis,sum_union dis] at z
  simp_rw [addDN G A X dis,sum_add_distrib,zero,swapDN G A X] at z
  have := c A aw
  omega

set_option maxHeartbeats 18000000 in
lemma charged (G : SimpleGraph (Fin 25)) (W H N : Finset (Fin 25)) (hw : H ⊆ W)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (full : ∀ i ∈ H, dn G W i = 7) (four : H.card = 4)
    (h : (Fin 25)) (hh : h ∈ H) (low : N ⊆ W \ H) (nh : ∀ i ∈ N, G.Adj h i)
    (six : ∀ i ∈ N, dn G W i = 6) (tri : G.CliqueFree 3) :
    crossing G W (H.erase h ∪ N) + 2*(∑ i ∈ N, dn G H i) = 21 + 8*N.card := by
  let J := H.erase h
  have jh : J ⊆ H := erase_subset _ _
  have jw := jh.trans hw
  have n : J.card = 3 := by unfold J; rw [card_erase_of_mem hh,four]
  have z : crossing G W J + (∑ i ∈ J, dn G J i) = ∑ i ∈ J, dn G W i := countInside G W J jw
  have zero : (∑ i ∈ J, dn G J i) = 0 := sum_eq_zero fun i hi =>
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j hj => free i (jh hi) j (jh hj))
  rw [zero,sum_congr (show J = J from rfl) (fun i hi => full i (jh hi)),sum_const,smul_eq_mul,n] at z
  have dis : Disjoint J N := disjoint_left.mpr fun i hi ni => (mem_sdiff.mp (low ni)).2 (jh hi)
  have a := addFree G W J N jw (low.trans sdiff_subset) dis fun i hi j hj ij =>
    tri _ (is3Clique_triple_iff.mpr ⟨nh i hi,nh j hj,ij⟩)
  rw [sum_congr (show N = N from rfl) six,sum_const,smul_eq_mul] at a
  have b := sum_congr (show N = N from rfl) fun i hi => eraseDN G H i h hh (nh i hi).symm
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at b
  change (∑ i ∈ N, dn G (H.erase h) i) + N.card = ∑ i ∈ N, dn G H i at b
  unfold J at a z
  omega

/- Column switching with three high vertices and five low neighbors. -/
structure Frame (G : SimpleGraph (Fin 25)) (W H R T S : Finset (Fin 25)) : Prop where
  tri : G.CliqueFree 3
  common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z
  hw : H ⊆ W
  sub : R ⊆ W \ H
  four : H.card = 4
  full : ∀ h ∈ H, dn G W h = 7
  free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j
  six : ∀ i ∈ R, dn G W i = 6
  low : ∀ i ∈ R, dn G R i + dn G H i = 6
  single : ∀ i ∈ T, dn G H i = 1
  multi : ∀ i ∈ S, dn G H i = 2 ∨ dn G H i = 3
  meet : ∀ i ∈ W \ H, 1 ≤ dn G H i
  join : T ∪ S = R
  dis : Disjoint T S
  five : ∀ h ∈ H, (R.filter (G.Adj h)).card = 5
  cap : ∀ A ⊆ W, crossing G W A ≤ 48

variable {G : SimpleGraph (Fin 25)} {W H R T S : Finset (Fin 25)}

set_option maxHeartbeats 18000000 in
lemma Frame.tr (f : Frame G W H R T S) : T ⊆ R := f.join ▸ subset_union_left
set_option maxHeartbeats 18000000 in
lemma Frame.sr (f : Frame G W H R T S) : S ⊆ R := f.join ▸ subset_union_right
set_option maxHeartbeats 18000000 in
lemma Frame.rw (f : Frame G W H R T S) : R ⊆ W := f.sub.trans sdiff_subset

set_option maxHeartbeats 18000000 in
lemma Frame.floor (f : Frame G W H R T S) (h : (Fin 25)) (hh : h ∈ H) :
    7 ≤ ∑ i ∈ R.filter (G.Adj h), dn G H i := by
  have eq := charged G W H (R.filter (G.Adj h)) f.hw f.free f.full f.four h hh
    ((filter_subset _ _).trans f.sub) (fun i hi => (mem_filter.mp hi).2)
    (fun i hi => f.six i (mem_filter.mp hi).1) f.tri
  have b := f.cap _ (union_subset ((erase_subset h H).trans f.hw)
    ((filter_subset (G.Adj h) R).trans f.rw))
  rw [f.five h hh] at eq
  omega

set_option maxHeartbeats 18000000 in
lemma Frame.base (f : Frame G W H R T S) (h : (Fin 25)) (hh : h ∈ H)
    (N : Finset (Fin 25)) (en : N = R.filter (G.Adj h))
    (pay : (∑ i ∈ N, dn G H i) = 7) :
    crossing G W (H.erase h ∪ N) = 47 := by
  subst N
  have eq := charged G W H _ f.hw f.free f.full f.four h hh
    ((filter_subset _ _).trans f.sub) (fun i hi => (mem_filter.mp hi).2)
    (fun i hi => f.six i (mem_filter.mp hi).1) f.tri
  rw [pay,f.five h hh] at eq
  omega

set_option maxHeartbeats 18000000 in
lemma Frame.two (f : Frame G W H R T S) (h : (Fin 25)) (hh : h ∈ H)
    (N : Finset (Fin 25)) (en : N = R.filter (G.Adj h))
    (pay : (∑ i ∈ N, dn G H i) = 7) (t : (Fin 25)) (ht : t ∈ T \ N) : 2 ≤ dn G N t := by
  obtain ⟨tt,tn⟩ := mem_sdiff.mp ht
  have tr := f.tr tt
  have th := (mem_sdiff.mp (f.sub tr)).2
  have out : t ∉ H.erase h ∪ N := fun p =>
    (mem_union.mp p).elim (fun e => th (mem_erase.mp e).2) tn
  have ns : N ⊆ R := by rw [en]; exact filter_subset _ _
  have dis : Disjoint (H.erase h) N := disjoint_left.mpr fun i hi ni =>
    (mem_sdiff.mp (f.sub (ns ni))).2 (mem_erase.mp hi).2
  have aw := union_subset ((erase_subset h H).trans f.hw) (ns.trans f.rw)
  have tw : ({t} : Finset (Fin 25)) ⊆ W := singleton_subset_iff.mpr (f.rw tr)
  have eq := addFree G W _ _ aw tw (disjoint_singleton_right.mpr out) (by simp)
  rw [sum_singleton,sum_singleton,f.base h hh N en pay,f.six t tr,addDN G _ _ dis] at eq
  have lim := f.cap _ (union_subset aw tw)
  have hb : dn G (H.erase h) t ≤ dn G H t :=
    card_le_card (filter_subset_filter _ (erase_subset h H))
  have := f.single t tt
  omega

set_option maxHeartbeats 18000000 in
lemma Frame.improve (f : Frame G W H R T S) (h : (Fin 25)) (hh : h ∈ H)
    (N : Finset (Fin 25)) (en : N = R.filter (G.Adj h))
    (pay : (∑ i ∈ N, dn G H i) = 7)
    (tight : ∀ i ∈ T \ N, dn G N i = 2)
    (x : (Fin 25)) (hx : x ∈ N) (kx : dn G H x = 2) (many : 3 ≤ dn G T x) : False := by
  have ns : N ⊆ R := by rw [en]; exact filter_subset _ _
  have adj (i : (Fin 25)) (hi : i ∈ N) : G.Adj h i := (mem_filter.mp (en ▸ hi)).2
  let J := H.erase h
  let B := N.erase x
  let Y := T.filter (G.Adj x)
  have bn : B ⊆ N := erase_subset _ _
  have jh : J ⊆ H := erase_subset _ _
  have dis : Disjoint J B := disjoint_left.mpr fun i hi bi =>
    (mem_sdiff.mp (f.sub (ns (bn bi)))).2 (jh hi)
  have aw := union_subset (jh.trans f.hw) (bn.trans (ns.trans f.rw))
  have ys : Y ⊆ T \ N := by
    intro i hi
    obtain ⟨it,xi⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨it,fun ni => f.tri _ (is3Clique_triple_iff.mpr ⟨adj x hx,adj i ni,xi⟩)⟩
  have yr : Y ⊆ R := (filter_subset _ _).trans f.tr
  have dy : Disjoint (J ∪ B) Y := disjoint_left.mpr fun i hi yi =>
    (mem_union.mp hi).elim (fun p => (mem_sdiff.mp (f.sub (yr yi))).2 (jh p))
      (fun p => (mem_sdiff.mp (ys yi)).2 (bn p))
  have cost := charged G W H B f.hw f.free f.full f.four h hh
    (bn.trans (ns.trans f.sub)) (fun i hi => adj i (bn hi)) (fun i hi => f.six i (ns (bn hi))) f.tri
  have n : N.card = 5 := en ▸ f.five h hh
  have card : B.card = 4 := by unfold B; rw [card_erase_of_mem hx,n]
  have s : (∑ i ∈ B, dn G H i) + dn G H x = ∑ i ∈ N, dn G H i :=
    sum_erase_add _ (fun i => dn G H i) hx
  have base : crossing G W (J ∪ B) = 43 := by unfold J; omega
  have eq := addFree G W _ _ aw (yr.trans f.rw) dy (fun i hi j hj ij =>
    f.tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ij⟩))
  have low := sum_le_sum (s := Y) fun i hi => show dn G (J ∪ B) i ≤ 2 by
    rw [addDN G _ _ dis]
    have hi1 : dn G J i ≤ dn G H i := card_le_card (filter_subset_filter _ jh)
    have hi2 : dn G B i + 1 = dn G N i := eraseDN G N i x hx (mem_filter.mp hi).2.symm
    have := f.single i (mem_filter.mp hi).1
    have := tight i (ys hi)
    omega
  rw [sum_const,smul_eq_mul] at low
  rw [base,sum_congr (show Y = Y from rfl) (fun i hi => f.six i (yr hi)),sum_const,smul_eq_mul] at eq
  have b := f.cap _ (union_subset aw (yr.trans f.rw))
  change 3 ≤ Y.card at many
  omega

/- At a column of minimum weight, the outside single vertices must
each send two edges into the column. Count the available incidences. -/
variable {G : SimpleGraph (Fin 25)} {W H R T S : Finset (Fin 25)}

set_option maxHeartbeats 18000000 in
lemma Frame.degrees (f : Frame G W H R T S) (i : (Fin 25)) (hi : i ∈ R) :
    dn G T i + dn G S i + dn G H i = 6 := by
  rw [← addDN G _ _ f.dis,f.join]
  exact f.low i hi

set_option maxHeartbeats 18000000 in
lemma Frame.spent (f : Frame G W H R T S) (h : (Fin 25)) (hh : h ∈ H)
    (N : Finset (Fin 25)) (en : N = R.filter (G.Adj h))
    (pay : (∑ i ∈ N, dn G H i) = 7)
    (singles : dn G T h = 3)
    (enough : 29 ≤ 2*T.card + ∑ i ∈ N, dn G S i) :
    (2*T.card + (∑ i ∈ N, dn G S i) = 29) ∧
      (∀ i ∈ T \ N, dn G N i = 2) := by
  have ns : N ⊆ R := by rw [en]; exact filter_subset _ _
  have n : N.card = 5 := by rw [en,f.five h hh]
  have sum := sum_congr (show N = N from rfl) fun i hi => f.degrees i (ns hi)
  rw [sum_add_distrib,sum_add_distrib,pay,sum_const,smul_eq_mul,n,swapDN G N T] at sum
  have intEq : T ∩ N = T.filter (G.Adj h) := by
    rw [en]
    ext i
    simp only [mem_inter,mem_filter]
    exact ⟨fun p => ⟨p.1,p.2.2⟩,fun p => ⟨p.1,f.tr p.1,p.2⟩⟩
  have nc : (T \ N).card + 3 = T.card := by
    have z := card_sdiff_add_card_inter T N
    rw [intEq] at z
    unfold dn at singles
    rwa [singles] at z
  have nd : (∑ i ∈ T \ N, dn G N i) ≤ ∑ i ∈ T, dn G N i :=
    sum_le_sum_of_subset sdiff_subset
  have all := f.two h hh N en pay
  have low := sum_le_sum all
  rw [sum_const,smul_eq_mul] at low
  refine ⟨by omega,?_⟩
  have eq := (sum_eq_sum_iff_of_le all).mp (by rw [sum_const,smul_eq_mul]; omega)
  exact fun i hi => (eq i hi).symm

set_option maxHeartbeats 18000000 in
lemma Frame.splitColumn (f : Frame G W H R T S) (h : (Fin 25)) (hh : h ∈ H)
    (doubles : ∀ i ∈ S, G.Adj h i → dn G H i = 2) :
    (∑ i ∈ R.filter (G.Adj h), dn G H i) = 5 + dn G S h ∧ 2 ≤ dn G S h := by
  let N := R.filter (G.Adj h)
  have t : N.filter (fun i => i ∈ S) = S.filter (G.Adj h) := by
    ext i
    simp only [N,mem_filter]
    exact ⟨fun p => ⟨p.2,p.1.2⟩,fun p => ⟨⟨f.sr p.1,p.2⟩,p.1⟩⟩
  have one (i : (Fin 25)) (hi : i ∈ N) : dn G H i = 1 + (if i ∈ S then 1 else 0) := by
    obtain ⟨ir,e⟩ := mem_filter.mp hi
    split
    next is => exact doubles i is e
    next no =>
      rw [← f.join] at ir
      exact f.single i ((mem_union.mp ir).resolve_right no)
  have eq := sum_congr (show N = N from rfl) one
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter,t,
    show N.card = 5 from f.five h hh] at eq
  have lb : 7 ≤ ∑ i ∈ N, dn G H i := f.floor h hh
  rw [eq] at lb
  exact ⟨eq,show 2 ≤ (S.filter (G.Adj h)).card by omega⟩

set_option maxHeartbeats 18000000 in
lemma Frame.tripled (f : Frame G W H R T S) (nt : T.card = 13) (ns : S.card = 3)
    (a : (Fin 25)) (ha : a ∈ S) (ka : dn G H a = 3) (unique : ∀ i ∈ S, dn G H i = 3 → i = a) :
    False := by
  obtain ⟨h,hh,miss⟩ : ∃ h ∈ H, ¬ G.Adj a h := by
    by_contra! no
    have z : dn G H a = 4 := by unfold dn; rw [filter_true_of_mem no,f.four]
    omega
  have doubles (i : (Fin 25)) (hi : i ∈ S) (e : G.Adj h i) : dn G H i = 2 :=
    (f.multi i hi).resolve_right fun eq => miss ((unique i hi eq) ▸ e.symm)
  obtain ⟨sum,lo⟩ := f.splitColumn h hh doubles
  have no : a ∉ S.filter (G.Adj h) := fun p => miss (mem_filter.mp p).2.symm
  have b := card_le_card (insert_subset ha (filter_subset (G.Adj h) S))
  rw [card_insert_of_notMem no,ns] at b
  have sh : dn G S h = 2 := le_antisymm (show (S.filter (G.Adj h)).card ≤ 2 by omega) lo
  have bh : dn G R h = 5 := f.five h hh
  rw [← f.join,addDN G _ _ f.dis] at bh
  let N := R.filter (G.Adj h)
  have pay : (∑ i ∈ N, dn G H i) = 7 := by rw [sum,sh]
  have an : R.filter (G.Adj a) ⊆ N := by
    intro i hi
    obtain ⟨ir,ai⟩ := mem_filter.mp hi
    obtain ⟨g,gi⟩ := card_pos.mp (show 0 < (H.filter (G.Adj i)).card from f.meet i (f.sub ir))
    obtain ⟨gh,ig⟩ := mem_filter.mp gi
    have eq : (H \ H.filter (G.Adj a)).card = 1 := by
      rw [card_sdiff_of_subset (filter_subset _ _),f.four,show (H.filter (G.Adj a)).card = 3 from ka]
    have gm : g ∈ H \ H.filter (G.Adj a) := mem_sdiff.mpr ⟨gh,fun p =>
      f.tri _ (is3Clique_triple_iff.mpr ⟨ai,(mem_filter.mp p).2,ig⟩)⟩
    have ge := card_le_one.mp eq.le g gm h (mem_sdiff.mpr ⟨hh,fun p => miss (mem_filter.mp p).2⟩)
    exact mem_filter.mpr ⟨ir,ge ▸ ig.symm⟩
  have z : 3 ≤ ∑ i ∈ N, dn G S i := by
    rw [swapDN]
    have e : dn G R a = 3 := by have := f.low a (f.sr ha); omega
    have l : dn G R a ≤ dn G N a := card_le_card fun i hi => mem_filter.mpr ⟨an hi,(mem_filter.mp hi).2⟩
    exact e.ge.trans (l.trans (single_le_sum (f := fun i => dn G N i) (fun _ _ => Nat.zero_le _) ha))
  have tight := (f.spent h hh N rfl pay (by omega) (by omega)).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S.filter (G.Adj h)).card from (show 0 < dn G S h by omega))
  obtain ⟨xs,hx⟩ := mem_filter.mp hx
  have kx := doubles x xs hx
  apply f.improve h hh N rfl pay tight x (mem_filter.mpr ⟨f.sr xs,hx⟩) kx
  have bound : S.filter (G.Adj x) ⊆ S \ S.filter (G.Adj h) := by
    intro i hi
    exact mem_sdiff.mpr ⟨(mem_filter.mp hi).1,fun p => f.tri _
      (is3Clique_triple_iff.mpr ⟨hx,(mem_filter.mp p).2,(mem_filter.mp hi).2⟩)⟩
  have l := card_le_card bound
  rw [card_sdiff_of_subset (filter_subset _ _),ns] at l
  change dn G S x ≤ 3 - dn G S h at l
  have := f.degrees x (f.sr xs)
  omega

/- When all four multiple incidences are doubles, every residual
vertex meets at least one of the four. -/
variable {G : SimpleGraph (Fin 25)} {W H R T S : Finset (Fin 25)}

set_option maxHeartbeats 18000000 in
lemma Frame.opposite (f : Frame G W H R T S) (ns : S.card = 4)
    (d : ∀ i ∈ S, dn G H i = 2) (bal : ∀ h ∈ H, dn G S h = 2)
    (x : (Fin 25)) (hx : x ∈ S) : 1 ≤ dn G S x := by
  let U := H.filter (G.Adj x)
  have u : U.card = 2 := d x hx
  obtain ⟨y,hy,miss⟩ : ∃ y ∈ S, dn G U y = 0 := by
    by_contra! bad
    have le (y : (Fin 25)) (hy : y ∈ S) : 1 ≤ dn G U y := by have := bad y hy; omega
    have xx : dn G U x = 2 := by
      unfold dn
      rw [filter_true_of_mem (show ∀ i ∈ U, G.Adj x i from fun _ hi => (mem_filter.mp hi).2),u]
    have lt := sum_lt_sum le ⟨x,hx,by omega⟩
    rw [sum_const,smul_eq_mul,ns,swapDN G S U,
      sum_congr (show U = U from rfl) (fun i hi => bal i (mem_filter.mp hi).1),
      sum_const,smul_eq_mul,u] at lt
    omega
  let Y := H.filter (G.Adj y)
  have v : Y.card = 2 := d y hy
  have dis : Disjoint U Y := disjoint_left.mpr fun h hu hv => by
    have p : 0 < (U.filter (G.Adj y)).card :=
      card_pos.mpr ⟨h,mem_filter.mpr ⟨hu,(mem_filter.mp hv).2⟩⟩
    exact (Nat.ne_of_gt p) miss
  have all : U ∪ Y = H := eq_of_subset_of_card_le
    (union_subset (filter_subset _ _) (filter_subset _ _)) (by rw [card_union_of_disjoint dis,u,v,f.four])
  have xy : x ≠ y := by
    intro e
    have eq : U.filter (G.Adj y) = U := filter_true_of_mem fun _ hi => e ▸ (mem_filter.mp hi).2
    unfold dn at miss
    rw [eq,u] at miss
    contradiction
  have edge : G.Adj x y := by
    by_contra ne
    obtain ⟨z,hz,xz,yz⟩ := f.common x (f.rw (f.sr hx)) y (f.rw (f.sr hy)) xy ne
    by_cases zh : z ∈ H
    · exact disjoint_left.mp dis (mem_filter.mpr ⟨zh,xz⟩) (mem_filter.mpr ⟨zh,yz⟩)
    obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (H.filter (G.Adj z)).card from f.meet z (mem_sdiff.mpr ⟨hz,zh⟩))
    obtain ⟨he,zh⟩ := mem_filter.mp hh
    rw [← all] at he
    rcases mem_union.mp he with g|g
    · exact f.tri _ (is3Clique_triple_iff.mpr ⟨xz,(mem_filter.mp g).2,zh⟩)
    · exact f.tri _ (is3Clique_triple_iff.mpr ⟨yz,(mem_filter.mp g).2,zh⟩)
  exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,edge⟩⟩

set_option maxHeartbeats 18000000 in
lemma Frame.sends (f : Frame G W H R T S)
    (pay : ∀ h ∈ H, (∑ i ∈ R.filter (G.Adj h), dn G H i) = 7)
    (t : (Fin 25)) (ht : t ∈ T) : 1 ≤ dn G S t := by
  by_contra! none
  let X := R.filter (G.Adj t)
  have sub : X ⊆ T := by
    intro i hi
    obtain ⟨ir,ti⟩ := mem_filter.mp hi
    rw [← f.join] at ir
    refine (mem_union.mp ir).resolve_right fun p => ?_
    have : 1 ≤ dn G S t := card_pos.mpr ⟨i,mem_filter.mpr ⟨p,ti⟩⟩
    omega
  have n : X.card = 5 := show dn G R t = 5 by
    have := f.low t (f.tr ht)
    have := f.single t ht
    omega
  let U := H \ H.filter (G.Adj t)
  have u : U.card = 3 := by
    unfold U
    rw [card_sdiff_of_subset (filter_subset _ _),f.four,show (H.filter (G.Adj t)).card = 1 from f.single t ht]
  have two (h : (Fin 25)) (hh : h ∈ U) : 2 ≤ dn G X h := by
    obtain ⟨hh,hm⟩ := mem_sdiff.mp hh
    have miss : t ∉ R.filter (G.Adj h) := fun p => hm (mem_filter.mpr ⟨hh,(mem_filter.mp p).2.symm⟩)
    have b := f.two h hh _ rfl (pay h hh) t (mem_sdiff.mpr ⟨ht,miss⟩)
    unfold dn X
    rw [filter_comm]
    exact b
  have b := sum_le_sum two
  rw [sum_const,smul_eq_mul,u,swapDN G U X] at b
  have c := sum_le_sum (s := X) fun i hi =>
    show dn G U i ≤ 1 from (card_le_card (filter_subset_filter _ (show U ⊆ H from sdiff_subset))).trans
      (f.single i (sub hi)).le
  rw [sum_const,smul_eq_mul,n] at c
  have b' : 3*2 ≤ ∑ i ∈ X, dn G U i := b
  omega

set_option maxHeartbeats 18000000 in
lemma Frame.doubled (f : Frame G W H R T S) (nt : T.card = 12) (ns : S.card = 4)
    (d : ∀ i ∈ S, dn G H i = 2) : False := by
  have col (h : (Fin 25)) (hh : h ∈ H) := f.splitColumn h hh (fun i hi _ => d i hi)
  have le (h : (Fin 25)) (hh : h ∈ H) : 2 ≤ dn G S h := (col h hh).2
  have bal (h : (Fin 25)) (hh : h ∈ H) : dn G S h = 2 := by
    have total := (sum_eq_sum_iff_of_le le).mp (by
      rw [swapDN G H S,sum_congr (show S = S from rfl) d,sum_const,sum_const,
        smul_eq_mul,smul_eq_mul,f.four,ns])
    exact (total h hh).symm
  have pay (h : (Fin 25)) (hh : h ∈ H) : (∑ i ∈ R.filter (G.Adj h), dn G H i) = 7 := by
    rw [(col h hh).1,bal h hh]
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < H.card by rw [f.four]; decide)
  let N := R.filter (G.Adj h)
  have n : N.card = 5 := f.five h hh
  have bh : dn G R h = 5 := f.five h hh
  rw [← f.join,addDN G _ _ f.dis,bal h hh] at bh
  have one (i : (Fin 25)) (hi : i ∈ N) : 1 ≤ dn G S i := by
    have ir := (mem_filter.mp hi).1
    rw [← f.join] at ir
    rcases mem_union.mp ir with t|s
    · exact f.sends pay i t
    · exact f.opposite ns d bal i s
  have z := sum_le_sum one
  rw [sum_const,smul_eq_mul,n] at z
  obtain ⟨eq,tight⟩ := f.spent h hh N rfl (pay h hh) (by omega) (by omega)
  have precise := (sum_eq_sum_iff_of_le one).mp (by rw [sum_const,smul_eq_mul,n]; omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S.filter (G.Adj h)).card from
    (show 0 < dn G S h by rw [bal h hh]; decide))
  obtain ⟨xs,hx⟩ := mem_filter.mp hx
  have xn : x ∈ N := mem_filter.mpr ⟨f.sr xs,hx⟩
  apply f.improve h hh N rfl (pay h hh) tight x xn (d x xs)
  have := precise x xn
  have := f.degrees x (f.sr xs)
  have := d x xs
  omega

/- Delete the high vertices and their two common degree-four neighbors.
The sixteen remaining vertices have degree six in the original graph. -/
set_option maxHeartbeats 18000000 in
lemma exclude66 (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (sub : H ⊆ W) (four : H.card = 4)
    (full : ∀ h ∈ H, (W.filter (G.Adj h)).card = 7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    L.card = 18 → (∑ i ∈ W, q i) = 132 →
    (∀ i, (L.filter (G.Adj i)).card + k i = q i) → (∑ i ∈ L, k i) = 28 →
    (∀ i ∈ L, (q i = 4 ∧ k i = 4) ∨ (q i = 5 ∧ k i = 2) ∨
      (q i = 6 ∧ 1 ≤ k i ∧ k i ≤ 3)) →
    (L.filter (fun i => k i = 4)).card = 2 →
    (L.filter (fun i => q i = 5)).card = 0 →
    ((L.filter (fun i => k i = 1)).card = 12 ∨ (L.filter (fun i => k i = 1)).card = 13) → False := by
  intro L q k size mass deg total types twins noFive choices
  let F := L.filter (fun i => k i = 4)
  let R := L \ F
  let T := L.filter (fun i => k i = 1)
  let S := R \ T
  let Y := L.filter (fun i => k i = 3)
  have fs : F ⊆ L := filter_subset _ _
  have rl : R ⊆ L := sdiff_subset
  have sr : S ⊆ R := sdiff_subset
  have rn : R.card = 16 := by unfold R; rw [card_sdiff_of_subset fs,size,show F.card = 2 from twins]
  have tr : T ⊆ R := by
    intro i hi
    obtain ⟨il,ki⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨il,fun p => by have u : k i = 4 := (mem_filter.mp p).2; omega⟩
  have split : S.card = 16-T.card := by unfold S; rw [card_sdiff_of_subset tr,rn]
  have pos (i : (Fin 25)) (hi : i ∈ L) : 1 ≤ k i := by have := types i hi; omega
  have hiq (i : (Fin 25)) (hi : i ∈ L) : q i ≤ 6 := by have := types i hi; omega
  have six (i : (Fin 25)) (hi : i ∈ R) : q i = 6 ∧ k i ≤ 3 := by
    have ne : q i ≠ 5 := by
      intro qi
      have p : 0 < (L.filter (fun z => q z = 5)).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨rl hi,qi⟩⟩
      omega
    have m : k i ≠ 4 := fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨rl hi,e⟩)
    have := types i (rl hi)
    omega
  have a (i : (Fin 25)) (hi : i ∈ S) : k i = 2 ∨ k i = 3 := by
    have ne : k i ≠ 1 := fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨rl (sr hi),e⟩)
    have := pos i (rl (sr hi))
    have := six i (sr hi)
    omega
  have frame : Frame G W H R T S := by
    refine ⟨tri,common,sub,rl,four,full,free,fun i hi => (six i hi).1,?_,
      fun i hi => (mem_filter.mp hi).2,a,pos,union_sdiff_of_subset tr,disjoint_sdiff_self_right,?_,?_⟩
    · intro i hi
      have eq : R.filter (G.Adj i) = L.filter (G.Adj i) := by
        refine Subset.antisymm (filter_subset_filter _ rl) ?_
        intro j hj
        obtain ⟨jl,ij⟩ := mem_filter.mp hj
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨jl,?_⟩,ij⟩
        intro jf
        have kj : k j = 4 := (mem_filter.mp jf).2
        have p : 0 < (L.filter (G.Adj j)).card :=
          card_pos.mpr ⟨i,mem_filter.mpr ⟨rl hi,ij.symm⟩⟩
        have := types j jl
        have := deg j
        omega
      change (R.filter (G.Adj i)).card + k i = 6
      rw [eq,deg,(six i hi).1]
    · intro h hh
      have cover : F ⊆ W.filter (G.Adj h) := by
        intro i fi
        obtain ⟨il,ki⟩ := mem_filter.mp fi
        have eq : H.filter (G.Adj i) = H :=
          eq_of_subset_of_card_le (filter_subset _ _) (four.trans ki.symm).le
        have e : h ∈ H.filter (G.Adj i) := by rw [eq]; exact hh
        exact mem_filter.mpr ⟨(mem_sdiff.mp il).1,(mem_filter.mp e).2.symm⟩
      have eq : R.filter (G.Adj h) = W.filter (G.Adj h) \ F := by
        ext i
        simp only [R,L,mem_filter,mem_sdiff]
        exact ⟨fun p => ⟨⟨p.1.1.1,p.2⟩,p.1.2⟩,
          fun p => ⟨⟨⟨p.1.1,fun ih => free h hh i ih p.1.2⟩,p.2⟩,p.1.2⟩⟩
      rw [eq,card_sdiff_of_subset cover,full h hh,show F.card = 2 from twins]
    · intro A aw
      let c := fun i => decide (i ∈ A)
      have loss : 34 < ∑ i ∈ W, ∑ j ∈ W,
          if G.Adj i j ∧ c i = c j then (1:ℕ) else 0 := lt_of_not_ge fun p => hard ⟨c,p⟩
      have eq := OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.cut G W A aw
      change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) +
        2*crossing G W A = ∑ i ∈ W, q i at eq
      omega
  have n : T.card = 12 + Y.card := (tripleCount G W H four full free tri common size hiq pos deg total twins).1
  change T.card = 12 ∨ T.card = 13 at choices
  rcases choices with t|t
  · apply frame.doubled t (by omega)
    intro i hi
    have ne : k i ≠ 3 := by
      intro ki
      have : 0 < Y.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨rl (sr hi),ki⟩⟩
      omega
    exact (a i hi).resolve_right ne
  · obtain ⟨i,iy⟩ := card_pos.mp (show 0 < Y.card by omega)
    obtain ⟨il,ki⟩ := mem_filter.mp iy
    have is : i ∈ S := by
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨il,?_⟩,?_⟩
      · intro fi
        have p : k i = 4 := (mem_filter.mp fi).2
        omega
      · intro it
        have p : k i = 1 := (mem_filter.mp it).2
        omega
    apply frame.tripled t (by omega) i is ki
    intro j js kj
    exact card_le_one.mp (show Y.card ≤ 1 by omega) j
      (mem_filter.mpr ⟨rl (sr js),kj⟩) i (mem_filter.mpr ⟨il,ki⟩)

/- Complete the four-high case without a graph catalogue. -/
set_option maxHeartbeats 18000000 in
lemma closeProfile (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    H.card = 4 → (∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) →
    let total := ∑ j ∈ W, (W.filter (G.Adj j)).card
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    (total = 132 ∨ total = 130) →
    (∀ i ∈ L, (q i = 4 ∧ k i = 4) ∨ (q i = 5 ∧ k i = 2) ∨
      (q i = 6 ∧ 1 ≤ k i ∧ k i ≤ 3)) →
    (L.filter (fun i => k i = 4)).card = 2 →
    (L.filter (fun i => q i = 5)).card = 132-total →
    (∀ h ∈ H, 2*((L.filter (G.Adj h)).filter (fun i => q i = 5)).card = 132-total) →
    ((L.filter (fun i => k i = 1)).card = 12 ∨
      total = 132 ∧ (L.filter (fun i => k i = 1)).card = 13) →
    ∃ c : (Fin 25) → Bool, (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34 := by
  intro H four free total L q k mass types twins fives col count
  by_contra hard
  have sub : H ⊆ W := filter_subset _ _
  have full (h : (Fin 25)) (hh : h ∈ H) : q h = 7 := (mem_filter.mp hh).2
  have n : L.card = 18 := by unfold L; rw [card_sdiff_of_subset sub,size,four]
  have deg (i : (Fin 25)) : (L.filter (G.Adj i)).card + k i = q i := by
    simp only [L,k,q,card_filter]
    exact sum_sdiff sub
  have hs : (∑ h ∈ H, q h) = 28 := by
    rw [sum_congr (show H = H from rfl) full,sum_const,smul_eq_mul,four]
  have all : (∑ i ∈ L, k i) = 28 := by
    have e := countInside G W H sub
    have z : (∑ i ∈ H, (H.filter (G.Adj i)).card) = 0 :=
      sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
    rw [z,add_zero] at e
    exact e.trans hs
  rcases mass with m|m
  · rw [m] at fives
    exact exclude66 G W H sub four full free tri common hard n m deg all types twins fives
      (count.imp_right (fun h => h.2))
  · have rest : (∑ i ∈ L, (7-q i)) = 24 := by
      have eq := sum_congr (show L = L from rfl) fun i hi =>
        show q i + (7-q i) = 7 by have := types i hi; omega
      rw [sum_add_distrib,sum_const,smul_eq_mul,n] at eq
      have sum : (∑ i ∈ L, q i) + (∑ i ∈ H, q i) = total := sum_sdiff sub
      omega
    have lim (i : (Fin 25)) (_ : i ∈ L) :
        (∑ j ∈ L.filter (G.Adj i), (q j - 2*k j)) ≤ 19 := by
      have u : 14*H.card + 2*(∑ j ∈ L.filter (G.Adj i), (q j - 2*k j)) + 34 < total :=
        move G W H (L.filter (G.Adj i)) sub (filter_subset _ _) full free
          (fun x hx y hy e => tri _ (is3Clique_triple_iff.mpr
            ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2,e⟩)) hard
      omega
    rw [m] at fives col
    exact exclude65 G W H sub four full free tri common hard n m deg all rest lim types twins fives col
      (count.resolve_right (fun h => by omega))

end Order22Four

set_option maxHeartbeats 6000000 in
theorem result : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro W size G tri q support maximal _ _ _ _ _ _ _ profile
  obtain ⟨four,free,mass,types,twins,fives,col,count⟩ := profile
  exact Order22Four.closeProfile G W size tri
    (OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1.saturate G W tri support maximal)
    four free mass types twins fives col count

end Child1

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.H3 :=
  OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1.main Child0.result Child1.result
