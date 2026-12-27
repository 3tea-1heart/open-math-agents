import OMAReductions.R_oeis_a175403_R1
import Mathlib

/-!
# Decimal carries in powers of five
Credit: @Zihanbubu. Source: https://oeis.org/A175403 and https://oeis.org/A020665.
For a nonleading digit 0 or 1 of the preceding power, an even left
neighbour forces a zero after multiplication by five. Compare the
abundance of such small digits with a signed parity discrepancy.
The latter is a one-sided upper bound, with no absolute value needed.
The first forty exponents are handled by explicit digit positions.
-/

namespace OMA.R_oeis_a175403_R1_H3_R1

open Finset

def H1 : Prop :=
  ∀ n j : ℕ, 10 ≤ n / 10^j → n / 10^j % 10 < 2 → n / 10^j / 10 % 2 = 0 →
    0 ∈ Nat.digits 10 (n * 5)

def H2 : Prop :=
  ∀ k : ℕ, 126 ≤ k →
    k / 12 ≤ ((range k).filter fun j =>
      10 ≤ 5^k / 10^j ∧ 5^k / 10^j % 10 < 2).card

def H3 : Prop :=
  ∀ k : ℕ, 126 ≤ k →
    let S := (range k).filter fun j => 10 ≤ 5^k / 10^j ∧ 5^k / 10^j % 10 < 2
    (∑ j ∈ S, if 5^k / 10^j / 10 % 2 = 0 then (-1 : ℤ) else 1) < ↑(k / 12 : ℕ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a175403_R1.H3 := by
  intro carry abundant cancel e he
  obtain _ | k := e
  · omega
  rw [pow_succ]
  by_cases hk : 126 ≤ k
  · let S := (range k).filter fun j => 10 ≤ 5^k / 10^j ∧ 5^k / 10^j % 10 < 2
    have ha : k / 12 ≤ S.card := abundant k hk
    have hb := cancel k hk
    by_contra hn
    have hsum : (∑ j ∈ S, if 5^k / 10^j / 10 % 2 = 0 then (-1 : ℤ) else 1) =
        (S.card : ℤ) := by
      calc
        _ = ∑ _j ∈ S, (1 : ℤ) := by
          refine sum_congr rfl ?_
          intro j hj
          obtain ⟨_, h, h'⟩ := mem_filter.mp hj
          exact if_neg fun hj' => hn (carry _ _ h h' hj')
        _ = _ := by simp
    change (∑ j ∈ S, if 5^k / 10^j / 10 % 2 = 0 then (-1 : ℤ) else 1) < ↑(k / 12 : ℕ) at hb
    rw [hsum] at hb
    omega
  · have cert : ∀ t : Fin 40,
        let j : ℕ := [4, 2, 14, 28, 38, 2, 3, 10, 23, 2, 14, 12, 11, 2, 3, 4, 4, 2, 16, 13,
          14, 2, 3, 21, 22, 2, 26, 8, 24, 2, 3, 4, 4, 2, 11, 20, 14, 2, 3, 25].getD t.val 0
        let q := 5^(86 + t.val) / 10^j
        10 ≤ q ∧ q % 10 < 2 ∧ q / 10 % 2 = 0 := by decide +kernel
    have c := cert ⟨k - 86, by omega⟩
    dsimp only at c
    rw [show 86 + (k - 86) = k by omega] at c
    exact carry _ _ c.1 c.2.1 c.2.2

end OMA.R_oeis_a175403_R1_H3_R1
