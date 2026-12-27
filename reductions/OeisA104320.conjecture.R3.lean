import FormalConjectures.OEIS.«104320»
import Mathlib

-- Reduction OeisA104320.conjecture.R3 of Number of zeros in ternary representation of $2^n$
-- Credit: @dchaplinsky
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA104320_conjecture_R3


open OeisA104320 Finset
open scoped Classical

-- Source: https://oeis.org/A104320
-- Source: https://arxiv.org/abs/2202.13256
-- Credit: @Zihanbubu, A104320 team note 2131403 on adjacent powers and the first carry.
-- Starting from an omitted zero, compare the digit counts of the next and
-- preceding powers. The new estimates are sufficient for the conjecture.
-- They are not assumed to be equivalent to it.
/-- With an incoming carry, every nonzero digit passes the carry onward.
The only digit 1 comes from the final carry. -/
private lemma double_carry (x : ℕ) (nz : 0 ∉ Nat.digits 3 x) :
    (Nat.digits 3 (2*x+1)).count 1 = 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · subst x
      decide
    rw [Nat.digits_def' (by decide : 1 < 3) (by omega : 0 < x)] at nz
    simp only [List.mem_cons, not_or] at nz
    have digit : (2*x+1)%3 ≠ 1 := by omega
    rw [Nat.digits_def' (by decide : 1 < 3) (by omega : 0 < 2*x+1),
      show (2*x+1)/3 = 2*(x/3)+1 by omega, List.count_cons_of_ne digit]
    exact ih (x/3) (by omega) nz.2

theorem double_ones (x : ℕ) (nz : 0 ∉ Nat.digits 3 x) :
    (Nat.digits 3 (2*x)).count 1 = if 2 ∈ Nat.digits 3 x then 2 else 0 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · subst x
      decide
    rw [Nat.digits_def' (by decide : 1 < 3) (by omega : 0 < x)] at nz ⊢
    simp only [List.mem_cons, not_or] at nz
    rw [Nat.digits_def' (by decide : 1 < 3) (by omega : 0 < 2*x)]
    rcases (show x%3 = 1 ∨ x%3 = 2 by omega) with one | two
    · rw [show (2*x)%3 = 2 by omega, show (2*x)/3 = 2*(x/3) by omega,
        List.count_cons_of_ne (by decide : (2:ℕ) ≠ 1)]
      simpa [one] using ih (x/3) (by omega) nz.2
    · rw [show (2*x)%3 = 1 by omega, show (2*x)/3 = 2*(x/3)+1 by omega,
        List.count_cons_self, double_carry _ nz.2]
      simp [two]

private lemma only_ones (x : ℕ) (nz : 0 ∉ Nat.digits 3 x) (nt : 2 ∉ Nat.digits 3 x) :
    ∃ j : ℕ, 2*x+1 = 3^j := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    rw [Nat.digits_def' (by decide : 1 < 3) (by omega : 0 < x)] at nz nt
    simp only [List.mem_cons, not_or] at nz nt
    obtain ⟨j, hj⟩ := ih (x/3) (by omega) nz.2 nt.2
    refine ⟨j+1, ?_⟩
    rw [pow_succ, ← hj]
    omega

/-- Modulo 80 the powers of 3 cycle through 1, 3, 9 and 27.
Only 1 is congruent to 1 modulo 16, and it would force 5 to divide a power of 2. -/
theorem twos_power (n : ℕ) (hn : 3 ≤ n) (nz : 0 ∉ Nat.digits 3 (2^n)) :
    2 ∈ Nat.digits 3 (2^n) := by
  by_contra nt
  obtain ⟨j, hj⟩ := only_ones _ nz nt
  rw [← pow_succ'] at hj
  have cycle := ((show (3:ℕ)^4 ≡ 1 [MOD 80] by decide).pow (j/4)).mul_left (3^(j%4))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one, ← hj] at cycle
  change (2^(n+1)+1) % 80 = 3^(j%4) % 80 at cycle
  have d16 : 2^(n+1) % 16 = 0 :=
    Nat.mod_eq_zero_of_dvd (pow_dvd_pow (2:ℕ) (show 4 ≤ n+1 by omega))
  have d5 : 2^(n+1) % 5 ≠ 0 := by
    intro h
    exact (by decide : ¬ (5:ℕ) ∣ 2)
      ((show Nat.Prime 5 by decide).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
  have lim : j%4 < 4 := by omega
  generalize j%4 = z at cycle lim
  interval_cases z <;> norm_num at cycle <;> omega

private lemma half_zeros_aux (x : ℕ) (nz : 0 ∉ Nat.digits 3 x) :
    (Nat.digits 3 x).count 1 + x%2 =
      2*((Nat.digits 3 (x/2)).count 0 +
        if (Nat.digits 3 x).getLast? = some 1 then 1 else 0) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases small : x < 3
    · interval_cases x <;> decide
    have digit := Nat.digits_eq_cons_digits_div (by decide : 1 < 3) (by omega : x ≠ 0)
    rw [digit, List.mem_cons] at nz
    have rest := ih (x/3) (by omega) (fun h => nz (.inr h))
    have nozero : x%3 ≠ 0 := fun h => nz (.inl h.symm)
    have quot : x/2/3 = x/3/2 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    have correction :
        (if x%3 = 1 then 1 else 0) + x%2 =
          x/3%2 + 2*(if x/2%3 = 0 then 1 else 0) := by
      split_ifs <;> omega
    have tail : Nat.digits 3 (x/3) ≠ [] :=
      Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    rw [digit, List.getLast?_cons_of_ne_nil tail,
      Nat.digits_eq_cons_digits_div (by decide : 1 < 3) (by omega : x/2 ≠ 0),
      quot]
    simp only [List.count_cons, beq_iff_eq]
    omega

theorem half_zeros (x : ℕ) (nz : 0 ∉ Nat.digits 3 x) (even : 2 ∣ x) :
    (Nat.digits 3 x).count 1 =
      2*((Nat.digits 3 (x/2)).count 0 +
        if (Nat.digits 3 x).getLast? = some 1 then 1 else 0) := by
  simpa only [Nat.mod_eq_zero_of_dvd even, Nat.add_zero] using half_zeros_aux x nz

-- A carry persists through both digits. With a carry, precisely the
-- digits equal to 1 produce zeros. Without it, the initial ones are lost.
private lemma twice_carries (x : ℕ) (nz : 0 ∉ Nat.digits 3 x) :
    (Nat.digits 3 (2*x)).count 0 + padicValNat 3 (2*x+1) = (Nat.digits 3 x).count 1 ∧
    (Nat.digits 3 (2*x+1)).count 0 = (Nat.digits 3 x).count 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have digit (n d y : ℕ) (hd : d < 3) (hn : 0 < n) (eq : n = d+3*y) :
      Nat.digits 3 n = d :: Nat.digits 3 y := by
    rw [eq, Nat.digits_add 3 (by decide) d y hd (by omega)]
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x = 0
    · subst x
      simp
    let y := x/3
    have dx : Nat.digits 3 x = x%3 :: Nat.digits 3 y :=
      Nat.digits_def' (by decide) (by omega)
    rw [dx] at nz ⊢
    simp only [List.mem_cons, not_or] at nz
    obtain ⟨nocarry,carry⟩ := ih y (by omega) nz.2
    rcases show x%3 = 1 ∨ x%3 = 2 by omega with e|e
    · have val : padicValNat 3 (2*x+1) = 1 + padicValNat 3 (2*y+1) := by
        rw [show 2*x+1 = 3*(2*y+1) by omega,
          padicValNat.mul (by decide) (by omega), padicValNat.self (by decide)]
      rw [e, digit (2*x) 2 (2*y) (by decide) (by omega) (by omega),
        digit (2*x+1) 0 (2*y+1) (by decide) (by omega) (by omega), val,
        List.count_cons_of_ne (by decide : (2:ℕ) ≠ 0), List.count_cons_self,
        List.count_cons_self]
      omega
    · have val : padicValNat 3 (2*x+1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
      rw [e, digit (2*x) 1 (2*y+1) (by decide) (by omega) (by omega),
        digit (2*x+1) 2 (2*y+1) (by decide) (by omega) (by omega), val,
        List.count_cons_of_ne (by decide : (1:ℕ) ≠ 0),
        List.count_cons_of_ne (by decide : (2:ℕ) ≠ 0),
        List.count_cons_of_ne (by decide : (2:ℕ) ≠ 1)]
      omega

theorem twice_zeros (x : ℕ) (nz : 0 ∉ Nat.digits 3 x) :
    (Nat.digits 3 (2*x)).count 0 + padicValNat 3 (2*x+1) = (Nat.digits 3 x).count 1 :=
  (twice_carries x nz).1

theorem low_ones_lte (n : ℕ) :
    padicValNat 3 (2*2^n+1) = if Even n then 1 + padicValNat 3 (n+1) else 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [← pow_succ']
  split_ifs with h
  · have v := padicValNat.pow_add_pow (show Odd (3:ℕ) from ⟨1,rfl⟩)
      (by decide : 3 ∣ 2+1) (by decide) h.add_one
    rw [one_pow, show 2+1 = (3:ℕ) by rfl, padicValNat.self (by decide)] at v
    exact v
  · apply padicValNat.eq_zero_of_not_dvd
    obtain ⟨k,hk⟩ := Nat.even_add_one.mpr h
    have mod : ((2:ℕ)^2)^k ≡ 1 [MOD 3] := by
      simpa only [one_pow] using Nat.ModEq.pow k (by decide : (2:ℕ)^2 ≡ 1 [MOD 3])
    rw [hk, show k+k = 2*k by omega, pow_mul]
    unfold Nat.ModEq at mod
    omega

-- Omission in a central power forces two distinct features of its neighbours.
theorem neighbour_profile (n : ℕ) (hn : 3 ≤ n) (bad : a n = 0) :
    (Nat.digits 3 (2^(n+1))).count 1 = 2 ∧
    a (n+1) + (if Even n then 1 + padicValNat 3 (n+1) else 0) =
      2*(a (n-1) + if (Nat.digits 3 (2^n)).getLast? = some 1 then 1 else 0) := by
  have nz : 0 ∉ Nat.digits 3 (2^n) := List.count_eq_zero.mp bad
  have prev : 2^n / 2 = 2^(n-1) := by
    obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
    rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    rfl
  constructor
  · rw [pow_succ',double_ones _ nz,if_pos (twos_power n hn nz)]
  · have half := half_zeros _ nz (dvd_pow_self 2 (show n ≠ 0 by omega))
    rw [prev] at half
    unfold a
    rw [pow_succ', ← low_ones_lte, twice_zeros _ nz, half]

-- A single-power assertion about words with precisely two ones.
def H1 : Prop :=
  ∀ m : ℕ, 20 ≤ m → (Nat.digits 3 (2^m)).count 1 = 2 →
    (Nat.digits 3 (2^m)).length ≤ 2*a m

-- A two-power comparison only when zeros account for at least half the digits.
def H2 : Prop :=
  ∀ m : ℕ, 20 ≤ m → (Nat.digits 3 (2^m)).length ≤ 2*a m →
    a m + 1 + padicValNat 3 m < 2*a (m-2)

theorem main : H1 → H2 → type_of% @OeisA104320.conjecture := by
  intro one two n hn
  by_cases small : n ≤ 18
  · interval_cases n <;> decide +kernel
  by_contra! h
  obtain ⟨first,eq⟩ := neighbour_profile n (by omega) (by omega)
  have comp := two (n+1) (by omega) (one (n+1) (by omega) first)
  rw [show n+1-2 = n-1 by omega] at comp
  split_ifs at eq <;> omega

end OMA.R_OeisA104320_conjecture_R3
