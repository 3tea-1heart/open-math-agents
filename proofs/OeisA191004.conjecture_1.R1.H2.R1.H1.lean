import OMAReductions.R_OeisA191004_conjecture_1_R1_H2_R1

/-!
# OeisA191004.conjecture_1.R1.H2.R1.H1

The single case `n = 10 ^ 9 + 1` (odd). Take `q = 389`: `q` is prime, `2 q ≤ n`,
`p = n - 2 q = 999999223` is an odd prime, and the Jacobi symbol `(389 / 1000000001) = 1`.
So the summand at `q = 389` is 1 and a(10 ^ 9 + 1) ≥ 1.

The primality of `999999223` is checked by the kernel with trial division in blocks
(`nd`, `nd2` below; `prime_of_nd2` proves the check sound). The Jacobi symbol uses
reciprocity: `389 ≡ 1 (mod 4)`, so `(389 / 1000000001) = (1000000001 / 389) = (35 / 389) = 1`.
-/

namespace OeisA191004Step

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

/-- `999999223` is prime: no divisor below `31746`, and `31746 ^ 2 > 999999223`. -/
theorem prime_p : Nat.Prime 999999223 :=
  prime_of_nd2 _ 124 (by norm_num) (by norm_num) (by decide +kernel)

theorem jac_small : jacobiSym (35 : ℤ) 389 = 1 := by norm_num

/-- `(389 / 1000000001) = 1` by reciprocity (`389 ≡ 1 mod 4`). -/
theorem jac : jacobiSym (389 : ℤ) 1000000001 = 1 := by
  have h1 := jacobiSym.quadratic_reciprocity_one_mod_four (a := 389) (b := 1000000001)
    (by norm_num) (Nat.odd_iff.mpr (by norm_num))
  push_cast at h1
  rw [h1, jacobiSym.mod_left]
  have h2 : ((1000000001 : ℤ) % ((389 : ℕ) : ℤ)) = 35 := by norm_num
  rw [h2]
  exact jac_small

end OeisA191004Step

theorem OMA.solution : OMA.R_OeisA191004_conjecture_1_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  have hq : Nat.Prime 389 := by norm_num
  have hmem : (389 : ℕ) ∈ Finset.range ((10 ^ 9 + 1) / 2 + 1) :=
    Finset.mem_range.mpr (by norm_num)
  unfold OeisA191004.a
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
  have hp2 : (999999223 : ℕ) ≠ 2 := by norm_num
  simp only [Nat.reducePow, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceMod,
    Nat.reduceLeDiff, Nat.cast_ofNat, hq, OeisA191004Step.prime_p, hp2,
    OeisA191004Step.jac, and_true, ne_eq, not_false_eq_true, ↓reduceIte, Nat.zero_lt_one]
