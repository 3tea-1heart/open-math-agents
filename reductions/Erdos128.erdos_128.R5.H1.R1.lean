import OMAReductions.R_Erdos128_erdos_128_R5

/-
# Max-cut normalization and greedy heavy-shore thinning for `Erdos128.erdos_128.R5.H1`

Reduces the 3%–4% bipartite-deletion band (`Erdos128.erdos_128.R5.H1`) by choosing a cut
`(A, Aᶜ)` minimizing internal edges `e(A) + e(Aᶜ)` with `|A| ≥ |Aᶜ|`.

We prove unconditionally:
1. **Small orders (`n ≤ 3`)**: an empty or singleton set of size `⌊n/2⌋` has 0 edges.
2. **Balanced cuts (`|Aᶜ| ≥ ⌊n/2⌋`)**: both sides have size at least `⌊n/2⌋`, and since
   `25 * (e(A) + e(Aᶜ)) ≤ n²`, the sparser side has at most `n² / 50` edges.
3. **Greedy heavy-shore thinning**: repeatedly deleting a vertex of maximum internal degree
   inside `A` down to size `k = ⌊n/2⌋` yields `T ⊆ A` with
   `|A| (|A| - 1) e(T) ≤ k (k - 1) e(A)`.
   Whenever `25 * e(A) ≤ 2 |A|²`—which holds automatically whenever `2 |A|² ≥ n²`
   (i.e. `|A| ≥ n / √2`)—this gives `50 * e(T) ≤ n²`.
4. **Max-cut degree dominance**: minimality of `e(A) + e(Aᶜ)` forces every vertex in `A`
   (resp. `Aᶜ`) to have at most as many neighbors on its own side as across the cut.

This eliminates all balanced cuts, all cuts with `|A| ≥ n / √2`, and all cuts with
`25 * e(A) ≤ 2 |A|²`, splitting the remaining unbalanced max-cut window
`(n/2 < |A| < n/√2, 2 |A|² < 25 e(A))` into:
- `H1`: one-sided light shore (`e(Aᶜ) = 0`, so `Aᶜ` is an independent set, as in the `C₅` blow-up).
- `H2`: two-sided unbalanced max-cut (`0 < e(Aᶜ)` and `25 e(Aᶜ) < n² - 2 |A|²`).
-/

namespace OMA.R_Erdos128_erdos_128_R5_H1_R1

open Finset SimpleGraph
open scoped Classical

/-- Unbalanced max-cut with an independent light shore (`e(Aᶜ) = 0`), `n/2 < |A| < n/√2`,
and heavy-shore density `2 |A|² < 25 e(A) ≤ n²`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ≤ Fintype.card V →
    (∃ A : Finset V,
      Fintype.card V + 2 ≤ 2 * A.card ∧
      2 * A.card ^ 2 < Fintype.card V ^ 2 ∧
      2 * A.card ^ 2 < 25 * (G.induce (A : Set V)).edgeSet.ncard ∧
      3 * Fintype.card V ^ 2 < 100 * (G.induce (A : Set V)).edgeSet.ncard ∧
      25 * (G.induce (A : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2 ∧
      (G.induce ((Aᶜ : Finset V) : Set V)).edgeSet.ncard = 0 ∧
      (∀ v ∈ A, (A.filter (G.Adj v)).card ≤ (Aᶜ.filter (G.Adj v)).card)) →
    ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2

/-- Unbalanced max-cut with edges on both sides (`0 < e(Aᶜ)`), `n/2 < |A| < n/√2`,
`2 |A|² < 25 e(A)`, and `3 n² < 100 (e(A) + e(Aᶜ)) ≤ 4 n²`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ≤ Fintype.card V →
    (∃ A : Finset V,
      Fintype.card V + 2 ≤ 2 * A.card ∧
      2 * A.card ^ 2 < Fintype.card V ^ 2 ∧
      2 * A.card ^ 2 < 25 * (G.induce (A : Set V)).edgeSet.ncard ∧
      0 < (G.induce ((Aᶜ : Finset V) : Set V)).edgeSet.ncard ∧
      3 * Fintype.card V ^ 2 <
        100 * ((G.induce (A : Set V)).edgeSet.ncard +
          (G.induce ((Aᶜ : Finset V) : Set V)).edgeSet.ncard) ∧
      25 * ((G.induce (A : Set V)).edgeSet.ncard +
          (G.induce ((Aᶜ : Finset V) : Set V)).edgeSet.ncard) ≤ Fintype.card V ^ 2 ∧
      (∀ v ∈ A, (A.filter (G.Adj v)).card ≤ (Aᶜ.filter (G.Adj v)).card) ∧
      (∀ w ∈ Aᶜ, (Aᶜ.filter (G.Adj w)).card ≤ (A.filter (G.Adj w)).card)) →
    ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma induce_edges_mono {S T : Finset V} (hST : S ⊆ T) :
    (G.induce (S : Set V)).edgeSet.ncard ≤ (G.induce (T : Set V)).edgeSet.ncard := by
  have hS := OMA.R_Erdos128_erdos_128_R5.two_mul_induce G S
  have hT := OMA.R_Erdos128_erdos_128_R5.two_mul_induce G T
  have hsum : ∑ v ∈ S, (S.filter (G.Adj v)).card ≤ ∑ v ∈ T, (T.filter (G.Adj v)).card :=
    (Finset.sum_le_sum fun v _ => Finset.card_le_card (Finset.filter_subset_filter _ hST)).trans
      (Finset.sum_le_sum_of_subset hST)
  omega

private lemma induce_edges_erase (S : Finset V) {v : V} (hv : v ∈ S) :
    (G.induce ((S.erase v : Finset V) : Set V)).edgeSet.ncard + (S.filter (G.Adj v)).card =
      (G.induce (S : Set V)).edgeSet.ncard := by
  have hS := OMA.R_Erdos128_erdos_128_R5.two_mul_induce G S
  have hE := OMA.R_Erdos128_erdos_128_R5.two_mul_induce G (S.erase v)
  have hsplit : ∑ u ∈ S, (S.filter (G.Adj u)).card =
      (∑ u ∈ S.erase v, ((S.erase v).filter (G.Adj u)).card) + 2 * (S.filter (G.Adj v)).card := by
    rw [← Finset.add_sum_erase S _ hv]
    have h1 : ∀ u ∈ S.erase v, (S.filter (G.Adj u)).card =
        ((S.erase v).filter (G.Adj u)).card + if G.Adj u v then 1 else 0 := by
      intro u _
      conv_lhs => rw [← Finset.insert_erase hv]
      rw [Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_boole]
    have h2 : ((S.erase v).filter (fun u => G.Adj u v)).card = (S.filter (G.Adj v)).card := by
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, huS⟩, huv⟩
        exact ⟨huS, huv.symm⟩
      · rintro ⟨huS, hvu⟩
        exact ⟨⟨G.ne_of_adj hvu.symm, huS⟩, hvu.symm⟩
    simp only [Nat.cast_id]
    omega
  omega

private lemma induce_edges_insert (S : Finset V) {v : V} (hv : v ∉ S) :
    (G.induce ((insert v S : Finset V) : Set V)).edgeSet.ncard =
      (G.induce (S : Set V)).edgeSet.ncard + (S.filter (G.Adj v)).card := by
  have h := induce_edges_erase G (insert v S) (Finset.mem_insert_self v S)
  rw [Finset.erase_insert hv] at h
  have hfilt : ((insert v S).filter (G.Adj v)).card = (S.filter (G.Adj v)).card := by
    rw [Finset.filter_insert, if_neg (G.loopless.irrefl v)]
  omega

private lemma greedy_thin (S : Finset V) (k : ℕ) (hk2 : 2 ≤ k) (hkS : k ≤ S.card) :
    ∃ T : Finset V, T ⊆ S ∧ T.card = k ∧
      S.card * (S.card - 1) * (G.induce (T : Set V)).edgeSet.ncard ≤
        k * (k - 1) * (G.induce (S : Set V)).edgeSet.ncard := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkS
  induction d generalizing S with
  | zero =>
    refine ⟨S, Finset.Subset.refl S, by omega, ?_⟩
    have hcard : S.card = k := by omega
    rw [hcard]
  | succ d ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S (fun u => (S.filter (G.Adj u)).card) hne
    have hdeg_bound : 2 * (G.induce (S : Set V)).edgeSet.ncard ≤
        S.card * (S.filter (G.Adj v)).card := by
      rw [OMA.R_Erdos128_erdos_128_R5.two_mul_induce G S]
      calc ∑ u ∈ S, (S.filter (G.Adj u)).card
          ≤ ∑ _u ∈ S, (S.filter (G.Adj v)).card := Finset.sum_le_sum fun u hu => hvmax u hu
        _ = S.card * (S.filter (G.Adj v)).card := by simp
    set S' := S.erase v
    have hS'card : S'.card = k + d := by
      rw [Finset.card_erase_of_mem hvS]
      omega
    have hstep : S.card * (G.induce (S' : Set V)).edgeSet.ncard ≤
        (S.card - 2) * (G.induce (S : Set V)).edgeSet.ncard := by
      have her := induce_edges_erase G S hvS
      have hmul : S.card * (G.induce (S' : Set V)).edgeSet.ncard +
          S.card * (S.filter (G.Adj v)).card =
          S.card * (G.induce (S : Set V)).edgeSet.ncard := by
        rw [← Nat.mul_add, her]
      have hsub : (S.card - 2) * (G.induce (S : Set V)).edgeSet.ncard +
          2 * (G.induce (S : Set V)).edgeSet.ncard =
          S.card * (G.induce (S : Set V)).edgeSet.ncard := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    obtain ⟨T, hTS', hTcard, hTbound⟩ := ih S' (by omega) hS'card
    refine ⟨T, hTS'.trans (Finset.erase_subset v S), hTcard, ?_⟩
    have h1 : S.card * (S'.card * (S'.card - 1) * (G.induce (T : Set V)).edgeSet.ncard) ≤
        S.card * (k * (k - 1) * (G.induce (S' : Set V)).edgeSet.ncard) :=
      Nat.mul_le_mul_left S.card hTbound
    have h2 : S.card * (k * (k - 1) * (G.induce (S' : Set V)).edgeSet.ncard) =
        k * (k - 1) * (S.card * (G.induce (S' : Set V)).edgeSet.ncard) := by ring
    have h3 : k * (k - 1) * (S.card * (G.induce (S' : Set V)).edgeSet.ncard) ≤
        k * (k - 1) * ((S.card - 2) * (G.induce (S : Set V)).edgeSet.ncard) :=
      Nat.mul_le_mul_left (k * (k - 1)) hstep
    have hcomb : S.card * (S'.card * (S'.card - 1) * (G.induce (T : Set V)).edgeSet.ncard) ≤
        k * (k - 1) * ((S.card - 2) * (G.induce (S : Set V)).edgeSet.ncard) :=
      h1.trans (h2 ▸ h3)
    have hS'1 : S'.card = S.card - 1 := by omega
    have hS'2 : S'.card - 1 = S.card - 2 := by omega
    have hpos : 0 < S.card - 2 := by omega
    rw [hS'2, hS'1] at hcomb
    have hcancel : (S.card - 2) * (S.card * (S.card - 1) * (G.induce (T : Set V)).edgeSet.ncard) ≤
        (S.card - 2) * (k * (k - 1) * (G.induce (S : Set V)).edgeSet.ncard) := by
      calc (S.card - 2) * (S.card * (S.card - 1) * (G.induce (T : Set V)).edgeSet.ncard)
          = S.card * ((S.card - 1) * (S.card - 2) * (G.induce (T : Set V)).edgeSet.ncard) := by ring
        _ ≤ k * (k - 1) * ((S.card - 2) * (G.induce (S : Set V)).edgeSet.ncard) := hcomb
        _ = (S.card - 2) * (k * (k - 1) * (G.induce (S : Set V)).edgeSet.ncard) := by ring
    exact Nat.le_of_mul_le_mul_left hcancel hpos

private lemma small_n_sparse (hn : Fintype.card V ≤ 3) :
    ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_cases h1 : Fintype.card V ≤ 1
  · refine ⟨∅, by simp; omega, ?_⟩
    have h0 := OMA.R_Erdos128_erdos_128_R5.two_mul_induce G ∅
    simp at h0
    omega
  · have hne : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by simp; omega)
    obtain ⟨v, _⟩ := hne
    refine ⟨{v}, by simp; omega, ?_⟩
    have h0 := OMA.R_Erdos128_erdos_128_R5.two_mul_induce G {v}
    have hfilt : ({v} : Finset V).filter (G.Adj v) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact G.loopless.irrefl _
    simp [hfilt] at h0
    omega

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R5.H1 := by
  intro h1 h2 V _ G hTF hex hnot3
  classical
  set n := Fintype.card V
  by_cases hn4 : n ≤ 3
  · exact small_n_sparse G hn4
  have hn_ge4 : 4 ≤ n := by omega
  let cost : Finset V → ℕ := fun B =>
    (G.induce (B : Set V)).edgeSet.ncard + (G.induce ((Bᶜ : Finset V) : Set V)).edgeSet.ncard
  have huniv_ne : (Finset.univ : Finset (Finset V)).Nonempty := ⟨∅, Finset.mem_univ _⟩
  obtain ⟨A₀, _, hA₀min⟩ := Finset.exists_min_image (Finset.univ : Finset (Finset V)) cost huniv_ne
  -- Choose the larger side of the optimal cut (A₀, A₀ᶜ)
  let A : Finset V := if A₀ᶜ.card ≤ A₀.card then A₀ else A₀ᶜ
  have hAc_le_A : Aᶜ.card ≤ A.card := by
    dsimp only [A]
    split_ifs with h
    · exact h
    · rw [compl_compl]; omega
  have hAmin : ∀ B : Finset V, cost A ≤ cost B := by
    intro B
    have hAeq : cost A = cost A₀ := by
      by_cases h : A₀ᶜ.card ≤ A₀.card
      · dsimp only [A, cost]; rw [if_pos h]
      · dsimp only [A, cost]; rw [if_neg h, compl_compl, Nat.add_comm]
    rw [hAeq]
    exact hA₀min B (Finset.mem_univ B)
  have hcost_le : 25 * cost A ≤ n ^ 2 := by
    obtain ⟨B, hB⟩ := hex
    have hle : cost A ≤ cost B := hAmin B
    dsimp only [cost] at hle ⊢
    omega
  have hcost_gt : 3 * n ^ 2 < 100 * cost A := by
    have hnot := hnot3
    push Not at hnot
    exact hnot A
  -- Max-cut local optimality: every vertex has at most as many neighbors on its own side
  have hdegA : ∀ v ∈ A, (A.filter (G.Adj v)).card ≤ (Aᶜ.filter (G.Adj v)).card := by
    intro v hvA
    have hle : cost A ≤ cost (A.erase v) := hAmin (A.erase v)
    have her := induce_edges_erase G A hvA
    have hcompl : (A.erase v)ᶜ = insert v Aᶜ := by
      ext u
      simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
      tauto
    have hvnot : v ∉ Aᶜ := by simp [hvA]
    have hins := induce_edges_insert G Aᶜ hvnot
    dsimp only [cost] at hle
    rw [hcompl, hins] at hle
    omega
  have hdegAc : ∀ w ∈ Aᶜ, (Aᶜ.filter (G.Adj w)).card ≤ (A.filter (G.Adj w)).card := by
    intro w hwAc
    have hle : cost A ≤ cost (insert w A) := hAmin (insert w A)
    have hwA : w ∉ A := by simpa using hwAc
    have hins := induce_edges_insert G A hwA
    have hcompl : (insert w A)ᶜ = Aᶜ.erase w := by
      ext u
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]
      tauto
    have her := induce_edges_erase G Aᶜ hwAc
    dsimp only [cost] at hle
    rw [hcompl, hins] at hle
    omega
  have hcard_sum : A.card + Aᶜ.card = n := by
    simp [n]
  -- Case 1: balanced cut (|Aᶜ| ≥ ⌊n/2⌋), so both sides have size ≥ ⌊n/2⌋
  by_cases hbal : n / 2 ≤ Aᶜ.card
  · by_cases hA_sparse : 50 * (G.induce (A : Set V)).edgeSet.ncard ≤ n ^ 2
    · obtain ⟨T, hTA, hTcard⟩ := Finset.exists_subset_card_eq (by omega : n / 2 ≤ A.card)
      exact ⟨T, hTcard, le_trans (Nat.mul_le_mul_left 50 (induce_edges_mono G hTA)) hA_sparse⟩
    · have hAc_sparse : 50 * (G.induce ((Aᶜ : Finset V) : Set V)).edgeSet.ncard ≤ n ^ 2 := by
        dsimp only [cost] at hcost_le; omega
      obtain ⟨T, hTAc, hTcard⟩ := Finset.exists_subset_card_eq hbal
      exact ⟨T, hTcard, le_trans (Nat.mul_le_mul_left 50 (induce_edges_mono G hTAc)) hAc_sparse⟩
  have hA_big : n + 2 ≤ 2 * A.card := by omega
  -- Case 2: heavy shore has low enough internal density (25 * e(A) ≤ 2 * |A|²)
  by_cases hthin : 25 * (G.induce (A : Set V)).edgeSet.ncard ≤ 2 * A.card ^ 2
  · set k := n / 2
    have hk2 : 2 ≤ k := by omega
    have hkA : k ≤ A.card := by omega
    obtain ⟨T, _, hTcard, hTbound⟩ := greedy_thin G A k hk2 hkA
    refine ⟨T, hTcard, ?_⟩
    have h1 : A.card * (A.card - 1) * (50 * (G.induce (T : Set V)).edgeSet.ncard) ≤
        50 * (k * (k - 1) * (G.induce (A : Set V)).edgeSet.ncard) := by
      have hm := Nat.mul_le_mul_left 50 hTbound
      linarith
    have h2 : 50 * (k * (k - 1) * (G.induce (A : Set V)).edgeSet.ncard) ≤
        4 * k * (k - 1) * A.card ^ 2 := by
      have hm := Nat.mul_le_mul_left (2 * (k * (k - 1))) hthin
      linarith
    have h3 : (k - 1) * A.card ≤ k * (A.card - 1) := by
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      have hA1 : A.card - 1 + 1 = A.card := Nat.sub_add_cancel (by omega)
      nlinarith
    have h4 : 4 * k * (k - 1) * A.card ^ 2 ≤ 4 * k ^ 2 * (A.card * (A.card - 1)) := by
      have hm := Nat.mul_le_mul_left (4 * k * A.card) h3
      linarith
    have h5 : 4 * k ^ 2 ≤ n ^ 2 := by
      have h2k : 2 * k ≤ n := by omega
      nlinarith
    have h6 : 4 * k ^ 2 * (A.card * (A.card - 1)) ≤ n ^ 2 * (A.card * (A.card - 1)) :=
      Nat.mul_le_mul_right _ h5
    have hfinal : A.card * (A.card - 1) * (50 * (G.induce (T : Set V)).edgeSet.ncard) ≤
        A.card * (A.card - 1) * n ^ 2 := by
      calc A.card * (A.card - 1) * (50 * (G.induce (T : Set V)).edgeSet.ncard)
          ≤ 50 * (k * (k - 1) * (G.induce (A : Set V)).edgeSet.ncard) := h1
        _ ≤ 4 * k * (k - 1) * A.card ^ 2 := h2
        _ ≤ 4 * k ^ 2 * (A.card * (A.card - 1)) := h4
        _ ≤ n ^ 2 * (A.card * (A.card - 1)) := h6
        _ = A.card * (A.card - 1) * n ^ 2 := by ring
    have hpos : 0 < A.card * (A.card - 1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.le_of_mul_le_mul_left hfinal hpos
  -- Now 2 * |A|² < 25 * e(A) ≤ 25 * cost A ≤ n², which forces 2 * |A|² < n²
  have hA_dense : 2 * A.card ^ 2 < 25 * (G.induce (A : Set V)).edgeSet.ncard := by omega
  have hA_upper : 2 * A.card ^ 2 < n ^ 2 := by
    dsimp only [cost] at hcost_le; omega
  -- Split on whether the light shore Aᶜ is independent (e(Aᶜ) = 0) or has edges (0 < e(Aᶜ))
  by_cases hAc0 : (G.induce ((Aᶜ : Finset V) : Set V)).edgeSet.ncard = 0
  · refine h1 V G hTF hn_ge4 ⟨A, hA_big, hA_upper, hA_dense, ?_, ?_, hAc0, hdegA⟩
    · change 3 * n ^ 2 < 100 * (G.induce (A : Set V)).edgeSet.ncard
      dsimp only [cost] at hcost_gt; omega
    · change 25 * (G.induce (A : Set V)).edgeSet.ncard ≤ n ^ 2
      dsimp only [cost] at hcost_le; omega
  · refine h2 V G hTF hn_ge4 ⟨A, hA_big, hA_upper, hA_dense, by omega, hcost_gt, hcost_le, hdegA, hdegAc⟩

end OMA.R_Erdos128_erdos_128_R5_H1_R1
