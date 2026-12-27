import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1
import Mathlib
-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H2.R1.H1.R1.H1.R1.H3.R1
-- Credit: @Digital-ZEL
/-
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
h = 4 with D ≥ 32. The two remaining hypotheses concern at most
three high vertices, or four with total degree at least 123.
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
    H.card ≤ 3 ∨ H.card = 4 ∧ 123 ≤ ∑ j ∈ W, (W.filter (G.Adj j)).card := by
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
  exact Or.inr ⟨a,show 123 ≤ ∑ j ∈ W, q j by omega⟩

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
     H.card = 4 ∧ 123 ≤ (∑ j ∈ W, (W.filter (K.Adj j)).card) ∧ ∀ x ∈ H, ∀ y ∈ H, ¬ K.Adj x y) →
    ∃ c : (Fin 25) → Bool, (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.H3 := by
  intro few four W n K tri support maximal low avoid high cap mass pivots score prior
  by_cases good : ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34
  · exact good
  rcases reduceHigh K W n tri (saturate K W tri support maximal) low cap score good
      prior.1 prior.2 with small|⟨eq,lb⟩
  · exact few W n K tri support maximal low avoid high cap mass pivots score ⟨small,prior.2⟩
  exact four W n K tri support maximal low avoid high cap mass pivots score ⟨eq,lb,prior.2⟩
end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1
