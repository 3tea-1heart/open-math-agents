import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R1

-- Credit: @JJYYY-JJY
-- Uses the imported degree-sum and independence lemmas of @ashnewmanjones.
-- Earlier independence-bound plan by @Genbox in notes #3261468 and #3261568.

/-
# Sparse halves through order eleven

Start with a maximum-degree vertex's neighbourhood. This is independent.
Keep the centre out while adding one vertex at a time. If the selected set has
size s and degree sum D, its unused neighbours account for at most sd-D-d
incidences, where d is the maximum degree. The last d subtracts the centre.
There are at least s+1 other choices while the selection is short of half.
The cheapest one keeps the degree sum at most 2 max(s-3,0) through size five.
-/

open SimpleGraph Finset
open OMA.R_Erdos128_erdos_128_R1
open OMA.R_Erdos128_erdos_128_R1_H2_R1
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1

namespace SmallSparseHalf

variable {V : Type} [Fintype V]

private lemma budget (s d D c : ℕ) (hs : s ≤ 4) (hd : d ≤ s)
    (hD : D ≤ 2 * (s - 3)) (hbase : s = d → D = 0)
    (avg : (s + 1) * c + (d + D) ≤ s * d) :
    D + 2 * c ≤ 2 * (s + 1 - 3) := by
  interval_cases s <;> norm_num at * <;> omega

private lemma cheapest [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (S : Finset V) (small : S.card < Fintype.card V / 2)
    (out : v ∉ S) (sub : univ.filter (G.Adj v) ⊆ S)
    (hi : ∀ u, (univ.filter (G.Adj u)).card ≤ (univ.filter (G.Adj v)).card) :
    ∃ x, x ≠ v ∧ x ∉ S ∧
      (S.card + 1) * (S.filter (G.Adj x)).card +
        ((univ.filter (G.Adj v)).card + ∑ u ∈ S, (S.filter (G.Adj u)).card) ≤
        S.card * (univ.filter (G.Adj v)).card := by
  let C := (insert v S)ᶜ
  have lower : S.card + 1 ≤ C.card := by
    unfold C
    rw [card_compl, card_insert_of_notMem out]
    omega
  have pos : C.Nonempty := card_pos.mp (by omega)
  let cost := fun x => (S.filter (G.Adj x)).card
  obtain ⟨x, hx, min⟩ := exists_min_image C cost pos
  have htotal : ∑ u, cost u ≤ S.card * (univ.filter (G.Adj v)).card := by
    calc
      ∑ u, cost u = ∑ u ∈ S, (univ.filter (G.Adj u)).card := by
        simp only [cost, card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
        simp only [G.adj_comm]
      _ ≤ ∑ _ ∈ S, (univ.filter (G.Adj v)).card := sum_le_sum fun i _ => hi i
      _ = _ := by rw [sum_const, smul_eq_mul]
  have eq : S.filter (G.Adj v) = univ.filter (G.Adj v) := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨sub (mem_filter.mpr ⟨mem_univ _, h⟩), h⟩⟩
  have center : cost v = (univ.filter (G.Adj v)).card := congrArg Finset.card eq
  have minSum : (S.card + 1) * cost x ≤ ∑ u ∈ C, cost u := by
    calc
      _ ≤ C.card * cost x := Nat.mul_le_mul_right _ lower
      _ = ∑ _ ∈ C, cost x := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum min
  rw [← sum_compl_add_sum (insert v S), sum_insert out, center] at htotal
  have hnot : x ∉ insert v S := mem_compl.mp hx
  exact ⟨x, fun h => hnot (h ▸ mem_insert_self _ _),
    fun h => hnot (mem_insert_of_mem h), (Nat.add_le_add_right minSum _).trans htotal⟩

private lemma grow [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (v : V)
    (hi : ∀ u, (univ.filter (G.Adj u)).card ≤ (univ.filter (G.Adj v)).card) :
    ∀ t : ℕ, (univ.filter (G.Adj v)).card + t ≤ Fintype.card V / 2 →
      (univ.filter (G.Adj v)).card + t ≤ 5 →
      ∃ S : Finset V, v ∉ S ∧ univ.filter (G.Adj v) ⊆ S ∧
        S.card = (univ.filter (G.Adj v)).card + t ∧
        (∑ u ∈ S, (S.filter (G.Adj u)).card) ≤ 2 * (S.card - 3) := by
  intro t
  induction t with
  | zero =>
    intro _ _
    refine ⟨univ.filter (G.Adj v), ?_, Subset.rfl, by simp, ?_⟩
    · exact fun h => (mem_filter.mp h).2.ne rfl
    · rw [D_indep G _ (nbhd_indep G tri v)]
      exact Nat.zero_le _
  | succ t ih =>
    intro size bound
    obtain ⟨S, out, sub, card, hD⟩ := ih (by omega) (by omega)
    obtain ⟨x, xv, hx, hcost⟩ := cheapest G v S (by omega) out sub hi
    have hd := card_le_card sub
    have base : S.card = (univ.filter (G.Adj v)).card →
        (∑ u ∈ S, (S.filter (G.Adj u)).card) = 0 := by
      intro h
      have eq : univ.filter (G.Adj v) = S := eq_of_subset_of_card_le sub h.le
      rw [← eq]
      exact D_indep G _ (nbhd_indep G tri v)
    refine ⟨insert x S, by simp [out, xv.symm], sub.trans (subset_insert x S), ?_, ?_⟩
    · rw [card_insert_of_notMem hx, card, Nat.add_assoc]
    · rw [deg_sum_erase G _ (mem_insert_self x S), erase_insert hx, card_insert_of_notMem hx,
          filter_insert, if_neg (show ¬ G.Adj x x from fun h => h.ne rfl)]
      exact budget S.card _ _ _ (by omega) hd hD base hcost

/-- Every triangle-free simple graph on at most eleven vertices has a sparse half.
No extra bounds on density, independence number or minimum degree are needed. -/
theorem sparse_half (G : SimpleGraph V) (size : Fintype.card V ≤ 11) (tri : G.CliqueFree 3) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧ 50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  by_cases hempty : Fintype.card V = 0
  · exact sparse_of_indep_ge_half G ∅ (by simp) (by simp [hempty])
  have hn : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  obtain ⟨v, _, max⟩ := exists_max_image univ (fun u => (univ.filter (G.Adj u)).card) hn
  by_cases big : Fintype.card V / 2 ≤ (univ.filter (G.Adj v)).card
  · exact sparse_of_indep_ge_half G _ (nbhd_indep G tri v) big
  have hi : ∀ u, (univ.filter (G.Adj u)).card ≤ (univ.filter (G.Adj v)).card :=
    fun u => max u (mem_univ _)
  obtain ⟨S, _, _, card, small⟩ := grow G tri v hi
    (Fintype.card V / 2 - (univ.filter (G.Adj v)).card) (by omega) (by omega)
  have eq : S.card = Fintype.card V / 2 := by omega
  refine sparse_of_finset G S eq ?_
  have numeric : ∀ n : Fin 12, 25 * (2 * (n.val / 2 - 3)) ≤ n.val ^ 2 := by decide
  rw [eq] at small
  exact (Nat.mul_le_mul_left 25 small).trans (numeric ⟨Fintype.card V, by omega⟩)

end SmallSparseHalf

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro V inst G small tri _ _ _ _
  exact SmallSparseHalf.sparse_half G (by omega) tri

