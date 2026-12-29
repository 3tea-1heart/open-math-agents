import OMAReductions.R_arxiv_2405_09134_R1
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of `arxiv-2405.09134.R1.H1`

We exhaust `ℤ²` by rectangles `B m`, adding one side at a time, vertex by vertex: each new vertex
is dominated, at distance at most `2`, by a vertex of the adjacent side of the old rectangle. Then
`contractibleSpace_of_block_dismantling` from the reduction applies.
-/

open OMA.S_arxiv_2405_09134 OMA.R_arxiv_2405_09134_R1 in
theorem OMA.solution : OMA.R_arxiv_2405_09134_R1.H1 := by
  intro r hr
  let B (m : ℕ) : Set (Lattice 2) :=
    {p | -4 * p 0 ≤ m + 1 ∧ 4 * p 0 ≤ m ∧ -4 * p 1 ≤ m + 3 ∧ 4 * p 1 ≤ m + 2}
  refine contractibleSpace_of_block_dismantling (by linarith) 0 B ?_
    (fun p => ⟨4 * ((p 0).natAbs + (p 1).natAbs), by dsimp [B]; omega⟩) fun m => ?_
  · ext p
    simp [B, funext_iff, Fin.forall_fin_two]
    omega
  -- the side added at step `m`: coordinate `i` moves from `d` to `c`
  obtain ⟨i, c, d, lo, L, hB, hR, hc, hin⟩ : ∃ (i : Fin 2) (c d lo : ℤ) (L : ℕ),
      (∀ p, p ∈ B (m+1) ↔ p ∈ B m ∨ p i = c ∧ lo ≤ p (i+1) ∧ p (i+1) < lo + L) ∧
      (∀ y ∈ B m, (c - y i).natAbs = (d - y i).natAbs + 1) ∧ (d - c).natAbs = 1 ∧
      ∀ t, lo ≤ t → t < lo + L → (fun n => if n = i then d else t) ∈ B m := by
    obtain ⟨q, rfl | rfl | rfl | rfl⟩ : ∃ q : ℕ, m = 4*q ∨ m = 4*q+1 ∨ m = 4*q+2 ∨ m = 4*q+3 :=
      ⟨m/4, by omega⟩
    on_goal 1 => refine ⟨1, -q-1, -q, -q, 2*q+1, ?_⟩
    on_goal 2 => refine ⟨1, q+1, q, -q, 2*q+1, ?_⟩
    on_goal 3 => refine ⟨0, -q-1, -q, -q-1, 2*q+3, ?_⟩
    on_goal 4 => refine ⟨0, q+1, q, -q-1, 2*q+3, ?_⟩
    all_goals
      refine ⟨fun p => ?_, fun y hy => ?_, ?_, fun t _ _ => ?_⟩ <;> simp [B] at * <;> omega
  refine ⟨L, fun k => B m ∪ {p | p i = c ∧ lo ≤ p (i+1) ∧ p (i+1) < lo + k.val},
    fun k n => if n = i then c else lo + k.val,
    fun k n => if n = i then d else lo + (k.val - 1 : ℕ), ?_, Set.ext fun p => (hB p).symm,
    fun k p => Or.imp_right fun h => ⟨h.1, h.2.1, h.2.2.trans (by simp)⟩,
    fun k x hx => ?_, fun k => .inl (hin _ (by omega) (by omega)), fun k y hy h => ?_⟩
  · ext p
    simp [B]
  · rcases hx with hx | ⟨h1, h2, h3⟩
    · exact .inl (.inl hx)
    by_cases h : x (i+1) < lo + k.val
    · exact .inl (.inr ⟨h1, h2, h⟩)
    right
    funext n
    obtain rfl | rfl : n = i ∨ n = i+1 := by omega
    all_goals simp at *
    all_goals omega
  have e (x z : Lattice 2) :
      l1Distance x z = (x i - z i).natAbs + (x (i+1) - z (i+1)).natAbs := by
    fin_cases i <;> simp [l1Distance, add_comm]
  refine (Nat.cast_le.2 (?_ : _ ≤ max (l1Distance (fun n => if n = i then c else lo + k.val) y) 2)).trans
    (by simp [h, hr])
  simp [e]
  rcases hy with hy | ⟨h1, h2, h3⟩
  · have := hR y hy
    omega
  · simp at h3
    omega
