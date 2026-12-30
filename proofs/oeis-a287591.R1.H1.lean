import OMAReductions.R_oeis_a287591_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Proof of `oeis-a287591.R1.H1`: Chernick's 3-prime Carmichael criterion

For any `k ≥ 1` such that `p = 6k + 1`, `q = 12k + 1`, and `r = 18k + 1` are all prime,
their product `n = p * q * r` satisfies `n - 1 = 36k * (36k^2 + 11k + 1)`, which is divisible by
`p - 1 = 6k`, `q - 1 = 12k`, and `r - 1 = 18k`. Since `p`, `q`, `r` are pairwise distinct primes,
Fermat's little theorem and the Chinese remainder theorem yield `a ^ (n - 1) ≡ 1 [MOD n]` for every
`a` coprime to `n`, establishing `IsCarmichael n`.
-/

namespace A287591H1

private lemma fermat_dvd_modEq {p a m : ℕ} (hp : p.Prime) (ha : a.Coprime p) (hd : p - 1 ∣ m) :
    Nat.ModEq p (a ^ m) 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hnd : ¬ p ∣ a := (hp.coprime_iff_not_dvd.mp ha.symm)
  have hne : (a : ZMod p) ≠ 0 := by
    intro h
    exact hnd ((ZMod.natCast_eq_zero_iff a p).mp h)
  have hflt : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
  have hmod1 : Nat.ModEq p (a ^ (p - 1)) 1 := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact hflt
  obtain ⟨c, rfl⟩ := hd
  rw [pow_mul]
  simpa only [one_pow] using hmod1.pow c

end A287591H1

theorem OMA.solution : OMA.R_oeis_a287591_R1.H1 := by
  intro k hk hp hq hr
  set p := 6 * k + 1
  set q := 12 * k + 1
  set r := 18 * k + 1
  set n := p * q * r
  have hp7 : 7 ≤ p := by omega
  have hq13 : 13 ≤ q := by omega
  have hr19 : 19 ≤ r := by omega
  have hpq_ge : 7 * 13 ≤ p * q := Nat.mul_le_mul hp7 hq13
  have hgt1 : 1 < n := by
    have : 7 * 13 * 19 ≤ n := Nat.mul_le_mul hpq_ge hr19
    omega
  have hnotp : ¬ n.Prime :=
    Nat.not_prime_mul (by omega : p * q ≠ 1) (by omega : r ≠ 1)
  have hn1 : n - 1 = 36 * k * (36 * k ^ 2 + 11 * k + 1) := by
    have heq : n = 36 * k * (36 * k ^ 2 + 11 * k + 1) + 1 := by
      dsimp only [n, p, q, r]
      ring
    omega
  have hdp : p - 1 ∣ n - 1 :=
    ⟨6 * (36 * k ^ 2 + 11 * k + 1), by rw [hn1, show p - 1 = 6 * k by omega]; ring⟩
  have hdq : q - 1 ∣ n - 1 :=
    ⟨3 * (36 * k ^ 2 + 11 * k + 1), by rw [hn1, show q - 1 = 12 * k by omega]; ring⟩
  have hdr : r - 1 ∣ n - 1 :=
    ⟨2 * (36 * k ^ 2 + 11 * k + 1), by rw [hn1, show r - 1 = 18 * k by omega]; ring⟩
  have hpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
  have hpr : p.Coprime r := (Nat.coprime_primes hp hr).mpr (by omega)
  have hqr : q.Coprime r := (Nat.coprime_primes hq hr).mpr (by omega)
  have hpq_r : (p * q).Coprime r := hpr.mul_left hqr
  refine ⟨hgt1, hnotp, ?_⟩
  intro a ha
  have hap : a.Coprime p := (ha.coprime_mul_right_right).coprime_mul_right_right
  have haq : a.Coprime q := (ha.coprime_mul_right_right).coprime_mul_left_right
  have har : a.Coprime r := ha.coprime_mul_left_right
  have hmp : Nat.ModEq p (a ^ (n - 1)) 1 := A287591H1.fermat_dvd_modEq hp hap hdp
  have hmq : Nat.ModEq q (a ^ (n - 1)) 1 := A287591H1.fermat_dvd_modEq hq haq hdq
  have hmr : Nat.ModEq r (a ^ (n - 1)) 1 := A287591H1.fermat_dvd_modEq hr har hdr
  have hmpq : Nat.ModEq (p * q) (a ^ (n - 1)) 1 :=
    (Nat.modEq_and_modEq_iff_modEq_mul hpq).mp ⟨hmp, hmq⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul hpq_r).mp ⟨hmpq, hmr⟩
