import OMAReductions.R_oeis_a241927_R2

-- Reduction oeis-a241927.R2.H2.R2 of step oeis-a241927.R2.H2
-- Credit: @AI-Simulations

namespace OMA.R_oeis_a241927_R2_H2_R2

open OMA.S_oeis_a241927

-- Adapted to the local cube threshold.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6726f79df78d459298508dbe57daec0167d4ab77/reductions/oeis-a127329.R1.H1.R1.lean#L61-L82 (via LTS Wiki)
theorem rough_prime_or_semiprime {n : ℕ} (hn : 2 ≤ n)
    (rough : n < n.minFac ^ 3) :
    n.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a * b := by
  by_cases hp : n.Prime
  · exact Or.inl hp
  let a := n.minFac
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hdvd : a ∣ n := Nat.minFac_dvd n
  let b := n / a
  have hab : a * b = n := Nat.mul_div_cancel' hdvd
  have hb : 2 ≤ b := ha.two_le.trans (Nat.minFac_le_div (by omega) hp)
  refine Or.inr ⟨a, b, ha, ?_, hab.symm⟩
  by_contra hbprime
  have hbn : b ∣ n := hab ▸ dvd_mul_left b a
  have hc : b.minFac.Prime := Nat.minFac_prime (by omega)
  have hac : a ≤ b.minFac := Nat.minFac_le_of_dvd hc.two_le ((Nat.minFac_dvd b).trans hbn)
  have hb2 := Nat.minFac_sq_le_self (by omega : 0 < b) hbprime
  have bound : a ^ 3 ≤ n := calc
    a ^ 3 = a * a ^ 2 := by ring
    _ ≤ a * b := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hac 2).trans hb2)
    _ = n := hab
  exact rough.not_ge bound
-- R sieves the complementary summand at its own cube root. Each
-- hypothesis bounds one residue class of distinct semiprime survivors.
open scoped Classical

def H1 : Prop := ∀ n : ℕ, Even n → 4 ≤ n → n % 3 = 0 →
  (¬ ∃ k t : ℕ, IsFermiDiracPrime t ∧ n = 3^(2^k) + t) →
  let R := ((Finset.range n).filter fun p =>
    p.Prime ∧ p % 3 = 2 ∧ 2 ≤ n - p ∧ n - p < (n - p).minFac ^ 3)
  2 * (R.filter fun p => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧
    a % 3 = 1 ∧ b % 3 = 1 ∧ n - p = a * b).card < R.card

def H2 : Prop := ∀ n : ℕ, Even n → 4 ≤ n → n % 3 = 0 →
  (¬ ∃ k t : ℕ, IsFermiDiracPrime t ∧ n = 3^(2^k) + t) →
  let R := ((Finset.range n).filter fun p =>
    p.Prime ∧ p % 3 = 2 ∧ 2 ≤ n - p ∧ n - p < (n - p).minFac ^ 3)
  2 * (R.filter fun p => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧
    a % 3 = 2 ∧ b % 3 = 2 ∧ n - p = a * b).card < R.card

theorem main : H1 → H2 → OMA.R_oeis_a241927_R2.H2 := by
  intro h1 h2 n he hn hm hs
  classical
  let R := ((Finset.range n).filter fun p =>
    p.Prime ∧ p % 3 = 2 ∧ 2 ≤ n - p ∧ n - p < (n - p).minFac ^ 3)
  let B := fun i : ℕ => R.filter fun p => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧
    a % 3 = i ∧ b % 3 = i ∧ n - p = a * b
  have h₁ : 2 * (B 1).card < R.card := h1 n he hn hm hs
  have h₂ : 2 * (B 2).card < R.card := h2 n he hn hm hs
  by_contra h
  have cover : R ⊆ B 1 ∪ B 2 := by
    intro p hp
    obtain ⟨hlt, hprime, hpmod, hmin, hr⟩ := Finset.mem_filter.mp hp
    have hpn := Finset.mem_range.mp hlt
    have hm' : (n - p) % 3 = 1 := by omega
    have bad : ¬ IsFermiDiracPrime (n - p) := by
      intro hf
      exact h ⟨p, n - p, hprime, hpmod, hf, hm', by omega⟩
    rcases rough_prime_or_semiprime hmin hr with hq | ⟨a,b,ha,hb,hab⟩
    · exact (bad ⟨_,0,hq,by simp⟩).elim
    have hne : a ≠ b := by
      intro e
      subst b
      exact bad ⟨a,1,ha,by simpa [pow_two] using hab⟩
    rw [hab, Nat.mul_mod] at hm'
    have split : (a % 3 = 1 ∧ b % 3 = 1) ∨ (a % 3 = 2 ∧ b % 3 = 2) := by
      have aux : ∀ x y : ℕ, x < 3 → y < 3 → x * y % 3 = 1 →
          (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 2) := by
        intro x y hx hy
        interval_cases x <;> interval_cases y <;> decide
      exact aux (a % 3) (b % 3) (Nat.mod_lt a (by decide : 0 < 3)) (Nat.mod_lt b (by decide : 0 < 3)) hm'
    rcases split with ⟨ha3,hb3⟩ | ⟨ha3,hb3⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨hp,a,b,ha,hb,hne,ha3,hb3,hab⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨hp,a,b,ha,hb,hne,ha3,hb3,hab⟩))
  have hle := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  omega

end OMA.R_oeis_a241927_R2_H2_R2
