import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R2_H1_R1

/-!
# Prime orders up to ten in the oriented regular reduction

Source: https://www.openproblemgarden.org/op/caccetta_haggkvist_conjecture
Credit: L. Caccetta and R. Häggkvist for the conjecture.

The prime order is seven. In fact the argument works whenever n ≤ 2r+1.
Take a vertex v with at least r predecessors and a successor a. Without a
triangle, the predecessors of v and successors of a are disjoint, with
neither v nor a in their union. This would require at least 2r+2 vertices.
-/

namespace PrimeOrder

open Finset OMA.S_opg_caccetta_haggkvist_conjecture

theorem high {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    {r : ℕ} (deg : ∀ v, outdegree G v = r) :
    ∃ v, r ≤ (univ.filter (fun w => G.Adj w v)).card := by
  have count :
      (∑ v : V, (univ.filter (fun w => G.Adj w v)).card) = ∑ _v : V, r := by
    calc
      _ = ∑ v : V, outdegree G v := by
        simp only [outdegree, Finset.card_filter]
        exact Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun v _ => deg v)
  by_contra h
  have less (v : V) (_ : v ∈ univ) :
      (univ.filter (fun w => G.Adj w v)).card < r := lt_of_not_ge (fun e => h ⟨v, e⟩)
  exact (Finset.sum_lt_sum_of_nonempty univ_nonempty less).ne count

theorem ceil_ge {n r m : ℕ} (hr : 0 < r) (h : m * r < n) :
    m + 1 ≤ ⌈(n : ℚ) / r⌉₊ := by
  apply Nat.lt_ceil.mpr
  rw [lt_div_iff₀ (by exact_mod_cast hr : (0 : ℚ) < r)]
  exact_mod_cast h

theorem cycle_three {V : Type} {G : Digraph V} (ori : ∀ u w, G.Adj u w → ¬ G.Adj w u)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    HasDirectedCycleOfLength G 3 := by
  have ne {x y : V} (h : G.Adj x y) : x ≠ y := fun e => ori x y h (e ▸ h)
  let f : Fin 3 → V := ![a,b,c]
  refine ⟨by decide, f, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [f, ne hab, ne hbc, ne hca, (ne hab).symm, (ne hbc).symm, (ne hca).symm] at h ⊢
  · intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hca

end PrimeOrder

open Finset PrimeOrder OMA.S_opg_caccetta_haggkvist_conjecture

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R2_H1_R1.H1 := by
  intro V _ _ G _ r hn hr ori _ deg size prime _
  have bound (n : ℕ) (lo : 7 ≤ n) (hi : n ≤ 10) (hp : Nat.Prime n) : n = 7 := by
    interval_cases n <;> norm_num at *
  have seven := bound _ (by omega) hn prime
  have tri : ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x := by
    classical
    by_contra no
    obtain ⟨v, hv⟩ := high G deg
    have pos : 0 < outdegree G v := by rw [deg]; omega
    obtain ⟨a, ha⟩ := card_pos.mp pos
    have va := (mem_filter.mp ha).2
    have loop (x : V) : ¬ G.Adj x x := fun h => ori x x h h
    have ne : v ≠ a := fun e => loop a (e ▸ va)
    let P := univ.filter (fun w => G.Adj w v)
    let Q := univ.filter (G.Adj a)
    have ds : Disjoint P Q := disjoint_left.mpr fun t ht hu =>
      no ⟨v, a, t, va, (mem_filter.mp hu).2, (mem_filter.mp ht).2⟩
    have ma : a ∉ P ∪ Q := by simp [P, Q, ori v a va, loop]
    have mv : v ∉ insert a (P ∪ Q) := by simp [P, Q, ne, ori v a va, loop]
    have up := (insert v (insert a (P ∪ Q))).card_le_univ
    rw [card_insert_of_notMem mv, card_insert_of_notMem ma, card_union_of_disjoint ds] at up
    change r ≤ P.card at hv
    have da : Q.card = r := deg a
    omega
  obtain ⟨x, y, z, xy, yz, zx⟩ := tri
  exact ⟨3, ceil_ge (by omega : 0 < r) size, cycle_three ori xy yz zx⟩
