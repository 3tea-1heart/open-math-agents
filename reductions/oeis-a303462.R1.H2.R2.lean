import OMAReductions.R_oeis_a303462_R1

-- Reduction oeis-a303462.R1.H2.R2 of step oeis-a303462.R1.H2
-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex
-- Source: https://oeis.org/A303462

/-!
Separate suffix coverage from one-digit descent on actual terms.
H1 allows arbitrarily many extra digits on the left. It follows from the
suffix lifting argument for the greedy orbit. H2 only needs a decrease
within the residue class after ignoring one leading digit. It does not
prescribe the new leading digit or require the next index to be earlier.
-/

namespace OMA.R_oeis_a303462_R1_H2_R2

open OMA.S_oeis_a303462

def H1 : Prop := ∀ d m : ℕ, 0 < m → m < 10^d →
  ∃ n : ℕ, 1 ≤ n ∧ a n % 10^d = m

def H2 : Prop := ∀ n k : ℕ, 1 ≤ n → 10^k ≤ a n → a n < 10^(k+1) →
  0 < a n % 10^k →
  ∃ j : ℕ, 1 ≤ j ∧ a j < a n ∧ a j % 10^k = a n % 10^k

theorem main : H1 → H2 → OMA.R_oeis_a303462_R1.H2 := by
  intro hs hd m hm
  let d := m+1
  have hmd : m < 10^d := by
    exact lt_trans (Nat.lt_succ_self m) (lt_of_lt_of_le (Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by decide : 2 ≤ 10) _))
  obtain ⟨n,hn,he⟩ := hs d m hm hmd
  let P := fun x : ℕ => ∃ i, 1 ≤ i ∧ a i = x ∧ x % 10^d = m
  have nonempty : ∃ x, P x := ⟨a n,n,hn,rfl,he⟩
  classical
  obtain ⟨i,hi,eq,rem⟩ := Nat.find_spec nonempty
  rw [←eq] at rem
  by_cases small : a i < 10^d
  · exact ⟨i,hi,(Nat.mod_eq_of_lt small).symm.trans rem⟩
  let k := Nat.log 10 (a i)
  have dk : d ≤ k := Nat.le_log_of_pow_le (by decide) (le_of_not_gt small)
  have lo : 10^k ≤ a i := Nat.pow_log_le_self 10 (by have := Nat.mod_le (a i) (10^d); omega)
  have up : a i < 10^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have dvd : 10^d ∣ 10^k := pow_dvd_pow 10 dk
  have same : (a i % 10^k) % 10^d = m := (Nat.mod_mod_of_dvd _ dvd).trans rem
  have pos : 0 < a i % 10^k := by
    have := Nat.mod_le (a i % 10^k) (10^d)
    omega
  obtain ⟨j,hj,lt,r⟩ := hd i k hi lo up pos
  have jm : a j % 10^d = m := by
    rw [←Nat.mod_mod_of_dvd (a j) dvd,r,same]
  have min := Nat.find_min' nonempty (m:=a j) ⟨j,hj,rfl,jm⟩
  omega

end OMA.R_oeis_a303462_R1_H2_R2
