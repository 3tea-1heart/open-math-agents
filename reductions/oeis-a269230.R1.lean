import OMAStatements.S_oeis_a269230
import Mathlib

-- Reduction oeis-a269230.R1 of Hasler's conjecture (OEIS A269230)
-- Credit: @TheBeems
-- The length bound allows every leading digit. A second, independent
-- comparison only concerns the boundary patterns ab00...0c.
-- For each n these involve at most 729 candidates, regardless of n.
-- For example, 1103 has one zero but loses to 101.

namespace OMA.R_oeis_a269230_R1
open OMA.S_oeis_a269230

theorem shapes (x n : ℕ) (hx : 0 < x) (hc : (Nat.digits 10 x).count 0 = n) :
    10^n ≤ x ∧
    (x < 10^(n+1) → ∃ a : ℕ, nonzeroDigit a ∧ x = a * 10^n) ∧
    (x < 10^(n+2) →
      (∃ a : ℕ, nonzeroDigit a ∧ x = a * 10^n) ∨
      ∃ a b j : ℕ, nonzeroDigit a ∧ nonzeroDigit b ∧ j ≤ n ∧
        x = a * 10^(n+1) + b * 10^j) := by
  induction x using Nat.strong_induction_on generalizing n with
  | h x ih =>
    by_cases hsmall : x < 10
    · rw [Nat.digits_of_lt 10 x (by omega) hsmall] at hc
      have h0 : x ≠ 0 := by omega
      have hn : n = 0 := by simpa [List.count_cons, h0, Ne.symm h0] using hc.symm
      rw [hn]
      have one : ∃ a : ℕ, nonzeroDigit a ∧ x = a * 10^0 :=
        ⟨x, by unfold nonzeroDigit; omega, by simp⟩
      exact ⟨by rw [pow_zero]; omega, fun _ => one, fun _ => Or.inl one⟩
    have hpos : 0 < x / 10 := by omega
    have cut := ih (x/10) (by omega)
    rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) hx] at hc
    by_cases hzero : x % 10 = 0
    · let m := (Nat.digits 10 (x / 10)).count 0
      have hn : n = m + 1 := by simpa [m, List.count_cons, hzero] using hc.symm
      rw [hn]
      obtain ⟨lb, short, long⟩ := cut m hpos rfl
      have hx' : x = x / 10 * 10 := by omega
      refine ⟨by rw [pow_succ]; omega, ?_, ?_⟩
      · intro h
        rw [pow_succ] at h
        obtain ⟨a, ha, ea⟩ := short (by omega)
        exact ⟨a, ha, by rw [hx', ea, pow_succ, mul_assoc]⟩
      · intro h
        rw [pow_succ] at h
        rcases long (by omega) with ⟨a, ha, ea⟩ | ⟨a, b, j, ha, hb, hj, e⟩
        · exact Or.inl ⟨a, ha, by rw [hx', ea, pow_succ, mul_assoc]⟩
        · refine Or.inr ⟨a,b,j+1,ha,hb,Nat.succ_le_succ hj,?_⟩
          rw [hx', e, pow_succ 10 (m+1), pow_succ 10 j]
          ring
    · have hc' : (Nat.digits 10 (x/10)).count 0 = n := by simpa [List.count_cons, hzero, Ne.symm hzero] using hc
      obtain ⟨lb, short, _⟩ := cut n hpos hc'
      refine ⟨by omega, ?_, ?_⟩
      · intro h
        rw [pow_succ] at h
        omega
      · intro h
        rw [pow_succ] at h
        have hu : nonzeroDigit (x%10) := ⟨Nat.pos_of_ne_zero hzero, Nat.le_of_lt_succ (Nat.mod_lt x (by decide : 0 < 10))⟩
        have ex : x = x/10*10 + x%10 := by rw [Nat.mul_comm, Nat.div_add_mod]
        obtain ⟨a, ha, ea⟩ := short (by omega)
        refine Or.inr ⟨a,x%10,0,ha,hu,Nat.zero_le _,ex.trans ?_⟩
        rw [ea, pow_succ, mul_assoc, pow_zero, mul_one]

def H1 : Prop := ∀ n : ℕ, 0 < n →
  ∃ q : ℕ, q.Prime ∧ (Nat.digits 10 q).count 0 = n ∧ q < 10^(n+3)

def H2 : Prop := ∀ n a b c : ℕ, 0 < n →
  nonzeroDigit a → nonzeroDigit b → nonzeroDigit c →
  (a * 10^(n+2) + b * 10^(n+1) + c).Prime →
  ∃ q : ℕ, q.Prime ∧ (Nat.digits 10 q).count 0 = n ∧
    q < a * 10^(n+2) + b * 10^(n+1) + c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269230.main := by
  intro cap boundary n p hn least
  obtain ⟨q,hq,zeros,small⟩ := cap n hn
  have hp : p.Prime := least.1.1
  have count : (Nat.digits 10 p).count 0 = n := least.1.2
  have bound : p < 10^(n+3) := lt_of_le_of_lt (least.2 (show q ∈
    {r : ℕ | r.Prime ∧ (Nat.digits 10 r).count 0 = n} from ⟨hq,zeros⟩)) small
  have unit : p % 10 ≠ 0 := by
    intro hz
    have hd : 2 ∣ p := (show 2 ∣ 10 by decide).trans (Nat.dvd_of_mod_eq_zero hz)
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have hd : nonzeroDigit (p%10) := by unfold nonzeroDigit; omega
  rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) hp.pos] at count
  have prefixZeros : (Nat.digits 10 (p/10)).count 0 = n := by
    simpa [List.count_cons, unit, Ne.symm unit] using count
  have prefixPos : 0 < p/10 := by
    by_contra! h
    have e : p/10 = 0 := by omega
    rw [e, Nat.digits_zero, List.count_nil] at prefixZeros
    omega
  have prefixLt : p/10 < 10^(n+2) := by
    rw [pow_succ 10 (n+2)] at bound
    omega
  have splitP : p = (p/10)*10 + p%10 := by omega
  rcases (shapes _ _ prefixPos prefixZeros).2.2 prefixLt with
    ⟨a,ha,ea⟩ | ⟨a,b,j,ha,hb,hj,e⟩
  · left
    refine ⟨a,p%10,ha,hd,splitP.trans ?_⟩
    rw [ea, pow_succ, mul_assoc]
  · have eq : p = a * 10^(n+2) + b * 10^(j+1) + p%10 := by
      refine splitP.trans ?_
      rw [e, pow_succ 10 (n+1), pow_succ 10 j]
      ring
    rcases lt_or_eq_of_le hj with hlt | he
    · exact Or.inr ⟨a,b,p%10,j+1,ha,hb,hd,by omega,by omega,eq⟩
    · subst j
      have prime : (a * 10^(n+2) + b * 10^(n+1) + p%10).Prime := eq ▸ hp
      obtain ⟨r,hr,hrz,hrp⟩ := boundary n a b (p%10) hn ha hb hd prime
      have low : p ≤ r := least.2 (show r ∈
        {t : ℕ | t.Prime ∧ (Nat.digits 10 t).count 0 = n} from ⟨hr,hrz⟩)
      exact (hrp.not_ge (eq ▸ low : a * 10^(n+2) + b * 10^(n+1) + p%10 ≤ r)).elim

end OMA.R_oeis_a269230_R1
