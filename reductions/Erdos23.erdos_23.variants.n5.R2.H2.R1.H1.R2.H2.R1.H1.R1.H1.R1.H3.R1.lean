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
