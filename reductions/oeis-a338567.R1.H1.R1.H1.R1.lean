import OMAReductions.R_oeis_a338567_R1_H1_R1

/-!
Bisect H1 band (199, 9180687667393523448] at p = 4590343833696761823.
-/

namespace OMA.R_oeis_a338567_R1_H1_R1_H1_R1

open OMA.S_oeis_a338567

def H1 : Prop :=
  ∀ p : ℕ, 199 < p → p ≤ 4590343833696761823 → p ≤ 18361375334787046697 → p.Prime →
    (nextPrime p - p) * (nextPrime (nextPrime p) - p) < p

def H2 : Prop :=
  ∀ p : ℕ, 4590343833696761823 < p → p ≤ 9180687667393523448 → p ≤ 18361375334787046697 → p.Prime →
    (nextPrime p - p) * (nextPrime (nextPrime p) - p) < p

theorem main : H1 → H2 → OMA.R_oeis_a338567_R1_H1_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 4590343833696761823
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a338567_R1_H1_R1_H1_R1
