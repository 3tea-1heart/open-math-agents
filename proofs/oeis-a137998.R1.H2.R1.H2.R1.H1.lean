import OMAReductions.R_oeis_a137998_R1_H2_R1_H2_R1

-- Credit: @StarrySky123123
-- Source: https://oeis.org/A137998
-- Source: https://lefttosolve.com/r/149622#reductions/oeis-a137998.R1.H2.R1.H2.R1.lean

namespace SixteenPlaces

def hit (n k : ℕ) : Bool :=
  let d := 16^n / 10^k % 10
  d == 1 || d == 2 || d == 4 || d == 8

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem test : ∀ i : Fin 1251, i.val ≠ 4 →
    (List.range 19).any (hit i.val) = true := by decide +kernel

theorem bounded (n : ℕ) (hn : n ≤ 1250) (h : n ≠ 4) :
    ∃ k < 19, hit n k = true := by
  obtain ⟨k,hk,e⟩ := List.any_eq_true.mp (test ⟨n,by omega⟩ h)
  exact ⟨k,List.mem_range.mp hk,e⟩

theorem sharp : hit 679 18 = true ∧ ∀ k : Fin 18, hit 679 k.val = false := by
  decide +kernel

end SixteenPlaces

theorem OMA.solution : OMA.R_oeis_a137998_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn hres _
  have he : n ≠ 4 := by
    intro e
    subst n
    exact (by decide : 4 % 625 ∉ ([162,164,168,172,179,185,200,210,214,225,229,243,247,
      250,259,262,265,268,275,299,303,304,305,310,314,318,322] : List ℕ)) hres
  obtain ⟨k,_,hk⟩ := SixteenPlaces.bounded n (by omega) he
  exact ⟨k,by simpa [SixteenPlaces.hit,or_assoc] using hk⟩
