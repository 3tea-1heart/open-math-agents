import OMAReductions.R_oeis_a245569_R1_H2_R1

-- Step oeis-a245569.R1.H2.R1.H1: finite 50001 through 50300.
-- The finite-cover pattern is adapted from @Furanmai's accepted sibling
-- proofs/oeis-a245569.R1.H1.R1.H1.lean (Apache-2.0).
-- New independently computed cover: 80 eligible integers by (7,4,5),
-- four by (3,3,7), and two by (17,2,4). Only the second alternative is needed.

private def choices : List (ℕ × ℕ × ℕ) := [(7,4,5), (3,3,7), (17,2,4)]

private def hit (n : ℕ) (z : ℕ × ℕ × ℕ) : Bool :=
  let v := 2 ^ n - 1
  let a := z.1 ^ z.2.1
  let b := z.1 ^ z.2.2
  decide (v % a < n % a ∧ v % b < n % b)

private def cover (d : ℕ) : Bool :=
  let n := 50001 + d
  !(decide (n % 6 = 3 ∨ (n % 6 = 1 ∧ 2 ≤ n % 7))) || choices.any (hit n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem cover_ok : (List.range 300).all cover = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a245569_R1_H2_R1.H1 := by
  intro n lo hi residue _ _ _ _ _
  right
  have h := List.all_eq_true.mp cover_ok (n - 50001) (List.mem_range.mpr (by omega))
  unfold cover at h
  have hadd : 50001 + (n - 50001) = n := by omega
  simp only [hadd, decide_eq_true residue, Bool.not_true, Bool.false_or] at h
  obtain ⟨z, hz, hzHit⟩ := List.any_eq_true.mp h
  have good : ∀ t ∈ choices, t.1.Prime ∧ 1 ≤ t.2.1 ∧ t.2.1 < t.2.2 := by decide
  obtain ⟨hp, hi', hij⟩ := good z hz
  exact ⟨z.1, z.2.1, z.2.2, hp, hi', hij, of_decide_eq_true hzHit⟩

