import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Spiders S(1^a, 2^b, 3^c, 4^d) with b odd and d = 2c - 1 are graceful

Credit: @mht77

Write b = 2r+1 and number the vertices breadth-first as in the reduction. The label `lab` of a
position is affine on twelve ranges of positions whose ranges of values tile 0..m, so it is a
bijection with the centre at 0. Every block of labels is an interval read up or down. The edges
from the centre take 1..r and the top values (the leaves take the very top). Each other family of
edges takes every second value of an interval: with the relation d + 1 = 2c these runs fit together
into the even and the odd values from r+1 to 3r+2c+3d+1. The labeling is moved to the tree along
the numbering, and the tree has m edges because it has m+1 vertices.
-/

/-- The label of position p, for b = 2r+1. -/
def OMA.SpiderGraceful4A.lab (a r c d p : ℕ) : ℕ :=
  if p ≤ a + 2 * r + 1 + c + d then
    if p ≤ a + r + 1 then
      if p = 0 then 0
      else if p ≤ a then 4 * r + 2 + 3 * c + 4 * d + p
      else a + 4 * r + 3 * c + 3 * d + 3 - p
    else if p ≤ a + 2 * r + 1 then p - (a + r + 1)
    else if p ≤ a + 2 * r + 1 + c then p + r + 2 * c + 3 * d - a
    else a + 6 * r + 4 * c + 4 * d + 4 - p
  else if p ≤ a + 4 * r + 2 + 2 * c + 2 * d then
    if p ≤ a + 3 * r + 2 + c + d then p + d - (a + r + 1)
    else if p ≤ a + 4 * r + 2 + 2 * c + d then a + 6 * r + 3 * c + 4 * d + 4 - p
    else p - (a + 3 * r + c + 2)
  else if p ≤ a + 4 * r + 2 + 3 * c + 2 * d then p - (a + 3 * r + 2 * c + 2 * d + 2)
  else if p ≤ a + 4 * r + 2 + 3 * c + 3 * d then a + 6 * r + 4 * c + 5 * d + 4 - p
  else p - (a + 3 * r + 2 * c + 3 * d + 2)

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ T _ hT hclass
  obtain ⟨a, b, c, d, φ, ⟨⟨r, rfl⟩, hd⟩, hinj, hle, hsurj, hadj⟩ := hclass
  dsimp only at hadj
  have h1 := Fintype.card_of_bijective (f := fun v => (⟨φ v, Nat.lt_succ_of_le (hle v)⟩ : Fin _))
    ⟨fun u v h => hinj (Fin.val_eq_of_eq h), fun p => (hsurj p (Nat.le_of_lt_succ p.2)).imp fun _ => Fin.ext⟩
  rw [Fintype.card_fin] at h1
  have h2 := hT.card_edgeFinset
  refine ⟨fun v => SpiderGraceful4A.lab a r c d (φ v), fun u v h => hinj ?_, fun v => ?_, fun D hD => ?_⟩
  · have := hle u
    have := hle v
    simp only [SpiderGraceful4A.lab] at h
    split_ifs at h <;> omega
  · have := hle v
    simp only [SpiderGraceful4A.lab]
    split_ifs <;> omega
  rw [Finset.mem_Icc] at hD
  set j := (D - r) / 2 with hj
  suffices ∃ x s, x + s ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d ∧ ∀ u v, φ u = x → φ v = x + s → T.Adj u v ∧
      Nat.dist (SpiderGraceful4A.lab a r c d (φ u)) (SpiderGraceful4A.lab a r c d (φ v)) = D by
    obtain ⟨x, s, h, H⟩ := this
    obtain ⟨u, hu⟩ := hsurj x (by omega)
    obtain ⟨v, hv⟩ := hsurj _ h
    exact ⟨u, v, H u v hu hv⟩
  refine if _ : D ≤ r then ⟨0, a + r + 1 + D, ?_⟩
    else if _ : D ≤ 3 * r + 2 * c + 3 * d + 1 then
      if _ : D = r + 2 * j then
        if _ : D ≤ r + 2 * d then ⟨a + 4 * r + 3 + 2 * c + 2 * d - j, c + d, ?_⟩
        else if _ : D ≤ 3 * r + 2 * c + d + 1 then ⟨a + r + 1 + 2 * c - j, 2 * r + 1 + c + d, ?_⟩
        else ⟨a + 3 * r + 1 + 5 * c - j, 2 * r + 1 + c + d, ?_⟩
      else if _ : D ≤ r + d then ⟨a + 2 * r + 2 + j, 2 * r + 1 + c + d, ?_⟩
      else if _ : D ≤ r + 3 * d then ⟨a + 4 * r + 1 + 6 * c + 2 * d - j, d, ?_⟩
      else if _ : D ≤ r + 2 * c + 3 * d then ⟨a + 4 * r + 1 + 5 * c + d - j, c + d, ?_⟩
      else ⟨a + 2 * r + 4 * c - j, 2 * r + 1 + c + d, ?_⟩
    else if _ : D ≤ 3 * r + 3 * c + 3 * d + 1 then ⟨0, D + a - (r + 2 * c + 3 * d), ?_⟩
    else if _ : D ≤ 4 * r + 3 * c + 3 * d + 2 then ⟨0, a + 4 * r + 3 * c + 3 * d + 3 - D, ?_⟩
    else if _ : D ≤ 4 * r + 2 + 3 * c + 4 * d then ⟨0, a + 6 * r + 4 * c + 4 * d + 4 - D, ?_⟩
    else ⟨0, D - (4 * r + 2 + 3 * c + 4 * d), ?_⟩
  all_goals
    refine ⟨by omega, fun u v _ _ => ⟨(hadj u v).mpr (.inl (by omega)), ?_⟩⟩
    simp (disch := omega) only [Nat.dist, SpiderGraceful4A.lab, if_pos, if_neg]
    omega
