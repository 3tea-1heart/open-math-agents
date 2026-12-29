import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H1_R2_H1_R1_H1_R1
import Mathlib

/-
This step covers at most ten vertices only. Let G be a simple graph with
three marked vertices of degree two and all other vertices of degree three.
Suppose G has a proper two-coloring with all marks of one color and has
no cycle of length four. For every proper vertex subset of size at least
two, assume the number of edges leaving it plus the number of marks in it
is at least four. Suppose no two distinct marks have a common neighbor.
The conclusion is that G has a cycle of length 2^k for some natural
number k at least two. The hypotheses contradict each other, so this step only
shows that this small case is empty. Erdos Problem 64 stays open.
This text was written by an AI model (GPT-6.3 Astra).
-/

namespace SmallMarkedBipartite

open SimpleGraph

theorem impossible {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (T : Finset V) (hn : Fintype.card V ≤ 10) (ht : T.card = 3)
    (hd : ∀ x, G.degree x = if x ∈ T then 2 else 3)
    (hc : ∃ f : V → Bool, (∀ x y, G.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ T, ∀ y ∈ T, f x = f y))
    (hs : ¬ ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length = 4) : False := by
  obtain ⟨f, proper, same⟩ := hc
  obtain ⟨t, htm⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  let A := Finset.univ.filter fun x => f x = f t
  let B := Aᶜ
  have memA (x : V) : x ∈ A ↔ f x = f t := by simp [A]
  have memB (x : V) : x ∈ B ↔ x ∉ A := Finset.mem_compl
  have sub : T ⊆ A := fun x hx => (memA x).mpr (same x hx t htm)
  have bip : G.IsBipartiteWith A B := by
    constructor
    · exact Set.disjoint_left.mpr fun {x} hx hy => (memB x).mp hy hx
    · intro x y hxy
      have ne := proper x y hxy
      by_cases hx : x ∈ A
      · exact Or.inl ⟨hx, (memB y).mpr fun hy =>
          ne (((memA x).mp hx).trans ((memA y).mp hy).symm)⟩
      · have two : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide
        exact Or.inr ⟨(memB x).mpr hx, (memA y).mpr
          (two _ _ _ ne fun he => hx ((memA x).mpr he))⟩

  -- Adding one at each mark makes the adjusted degree sum on A equal to 3a.
  have degB (x : V) (hx : x ∈ B) : G.degree x = 3 := by
    rw [hd, if_neg (fun h => (memB x).mp hx (sub h))]
  have balance : B.card * 3 + T.card = A.card * 3 := by
    rw [← Finset.sum_const_nat degB, ← isBipartiteWith_sum_degrees_eq bip,
      Finset.card_eq_sum_ite sub, ← Finset.sum_add_distrib]
    apply Finset.sum_const_nat
    intro x _
    rw [hd]
    split <;> rfl
  have total : A.card + B.card = Fintype.card V := Finset.card_add_card_compl A
  have lower := Finset.card_le_card sub
  have size : A.card = B.card + 1 := by omega
  have small : A.card ≤ 5 := by omega
  have pos : 0 < B.card := by omega

  -- An ordered pair of distinct neighbors determines its center uniquely.
  let pairs := fun x => (G.neighborFinset x).offDiag
  have disj : (B : Set V).PairwiseDisjoint pairs := by
    intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    rintro ⟨u, v⟩ hx hy
    simp only [pairs, Finset.mem_offDiag, mem_neighborFinset] at hx hy
    obtain ⟨xu, xv, huv⟩ := hx
    obtain ⟨yu, yv, _⟩ := hy
    apply hs
    refine ⟨x, .cons xu (.cons yu.symm (.cons yv (.cons xv.symm .nil))), ?_, rfl⟩
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, (by decide : 3 ≤ 4)⟩
    rw [Walk.isPath_def]
    change [u, y, v, x].Nodup
    simp [yu.ne.symm, huv, xu.ne.symm, yv.ne, hxy.symm, xv.ne.symm]
  have inside : B.biUnion pairs ⊆ A.offDiag := by
    apply Finset.biUnion_subset.mpr
    intro x hx
    exact Finset.offDiag_mono (isBipartiteWith_neighborFinset_subset' bip hx)
  have six (x : V) (hx : x ∈ B) : (pairs x).card = 6 := by
    dsimp [pairs]
    rw [Finset.offDiag_card, card_neighborFinset_eq_degree, degB x hx]
  have bound : B.card * 6 ≤ 5 * B.card := calc
    B.card * 6 = (B.biUnion pairs).card := by
      rw [Finset.card_biUnion disj, Finset.sum_const_nat six]
    _ ≤ A.offDiag.card := Finset.card_le_card inside
    _ = A.card * B.card := by
      rw [Finset.offDiag_card, size, Nat.mul_succ, Nat.add_sub_cancel]
    _ ≤ 5 * B.card := Nat.mul_le_mul_right B.card small
  omega

end SmallMarkedBipartite

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro V G _ _ _ T hn ht hd _ hc hs _
  exact (SmallMarkedBipartite.impossible G T hn ht hd hc hs).elim
