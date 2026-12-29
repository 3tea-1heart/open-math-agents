import OMAReductions.R_OeisA233544_conjecture_1_R1_H2_R1

/-!
# OeisA233544.conjecture_1.R1.H2.R1.H1

The single case `n = 10 ^ 8 + 1`. Take `k = 2`: `2 k ^ 2 ≤ n`, `m = n - 4 = 99999997 = 1297 * 77101`
(two distinct primes), so `φ m = 1296 * 77100 = 99921600`, and `σ(4) = 7`.
Then `σ(k ^ 2) + φ m = 99921607` is prime, the summand at `k = 2` is 1, and a(10 ^ 8 + 1) ≥ 1.

The primality of `99921607` is checked by the kernel with trial division in blocks
(`nd`, `nd2` below; `prime_of_nd2` proves the check sound).
-/

namespace OeisA233544Step

/-- Trial division: `nd x f d = true` means no `m` with `d ≤ m < d + f` divides `x`. -/
def nd (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => if x % d = 0 then false else nd x f (d + 1)

theorem nd_sound (x : ℕ) : ∀ f d, nd x f d = true → ∀ m, d ≤ m → m < d + f → ¬ m ∣ x := by
  intro f
  induction f with
  | zero => intro d _ m h1 h2; omega
  | succ f ih =>
    intro d h m h1 h2 hdvd
    simp only [nd] at h
    split at h
    · exact Bool.false_ne_true h
    · rename_i hne
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h m hlt (by omega) hdvd

/-- Blocks of 256 trial divisors, so that the kernel's recursion stays shallow. -/
def nd2 (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | b + 1, d => nd x 256 d && nd2 x b (d + 256)

theorem nd2_sound (x : ℕ) : ∀ b d, nd2 x b d = true → ∀ m, d ≤ m → m < d + 256 * b → ¬ m ∣ x := by
  intro b
  induction b with
  | zero => intro d _ m h1 h2; omega
  | succ b ih =>
    intro d h m h1 h2
    simp only [nd2, Bool.and_eq_true] at h
    by_cases hm : m < d + 256
    · exact nd_sound x 256 d h.1 m h1 hm
    · exact ih (d + 256) h.2 m (by omega) (by omega)

/-- No divisor in `[2, 2 + 256 b)` and `x < (2 + 256 b) ^ 2` make `x` prime. -/
theorem prime_of_nd2 (x b : ℕ) (hx : 2 ≤ x) (hb : x < (2 + 256 * b) * (2 + 256 * b))
    (h : nd2 x b 2 = true) : Nat.Prime x := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨hx, fun m hm1 hm2 hdvd => nd2_sound x b 2 h m hm1 ?_ hdvd⟩
  have hmm : m * m ≤ x := Nat.le_sqrt.mp hm2
  by_contra hc
  have h3 : 2 + 256 * b ≤ m := Nat.le_of_not_lt hc
  have h4 : (2 + 256 * b) * (2 + 256 * b) ≤ m * m := Nat.mul_le_mul h3 h3
  exact absurd (lt_of_lt_of_le hb h4) (not_lt.mpr hmm)

end OeisA233544Step

open ArithmeticFunction in
theorem OMA.solution : OMA.R_OeisA233544_conjecture_1_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  have hk : (2 : ℕ) ∈ (Finset.Icc 1 (10 ^ 8 + 1)).filter (fun k => 2 * k ^ 2 ≤ 10 ^ 8 + 1) := by
    rw [Finset.mem_filter, Finset.mem_Icc]; norm_num
  unfold OeisA233544.a
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk)
  have hs : sigma 1 4 = 7 := by
    simp only [sigma_apply, pow_one]; decide
  have ht : Nat.totient 99999997 = 99921600 := by
    rw [show (99999997 : ℕ) = 1297 * 77101 by norm_num,
      Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num)]
  have hP : Nat.Prime 99921607 :=
    OeisA233544Step.prime_of_nd2 _ 40 (by norm_num) (by norm_num) (by decide +kernel)
  simp only [Nat.reducePow, Nat.reduceAdd, Nat.reduceSub, hs, ht, hP, ↓reduceIte, Nat.zero_lt_one]

