import OMAReductions.R_OeisA233566_conjecture_1_R1_H2_R1_H2_R1

-- Step OeisA233566.conjecture_1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA233566.conjecture_1.R1.H2.R1.H2.R1
-- Credit: @yidakra
-- H1 := ∀ n : ℕ, 10000 < n → n ≤ 10300 → Odd n →     ¬ Nat.Prime (2 * (n - 2).totient - 1) →     ¬ (Nat.Prime (n - 4) ∧ Nat.Prime (2 * (n - 4) - 1)) →     ∃ p k m : ℕ, p.Prime ∧ Odd m ∧ 4 < 2 ^ (k + 1) * m ∧       n = p + 2 ^ (k + 1) * m ∧ Nat.Prime (p * (2 ^ k * m.totient) - 1)

namespace OMA.A233566ag
/-- `n` is below `(K + 1) ^ 2` and coprime to `K !`. -/
def g (K n : ℕ) : Bool :=
  Nat.blt n ((K + 1) ^ 2) && Nat.beq (n.gcd K.factorial) 1
lemma G {K n : ℕ} (h1 : 1 < n) (h : g K n = true) : n.Prime := by
  simp only [g, Bool.and_eq_true, Nat.blt_eq] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h1, fun m a b d => ?_⟩
  have hb := Nat.le_sqrt.1 b
  have h3 := Nat.dvd_gcd d (Nat.dvd_factorial (by omega) (by nlinarith [h.1] : m ≤ K))
  rw [Nat.eq_of_beq_eq_true h.2, Nat.dvd_one] at h3
  omega
/-- A sound primality test; it finds the primes below 2835856. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 1683 n || g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with (((h | h) | h) | h) | h <;> exact G h1 h
/-- Witness test with `m` an odd prime, so that `m.totient = m - 1`. -/
def w (n p k m : ℕ) : Bool :=
  Nat.beq (p + 2 ^ (k + 1) * m) n && pb p && pb m && Nat.beq (m % 2) 1 &&
    Nat.blt 4 (2 ^ (k + 1) * m) && pb (p * (2 ^ k * (m - 1)) - 1)
lemma Wl {n p k m : ℕ} (h : w n p k m = true) :
    ∃ p k m : ℕ, p.Prime ∧ Odd m ∧ 4 < 2 ^ (k + 1) * m ∧
      n = p + 2 ^ (k + 1) * m ∧ Nat.Prime (p * (2 ^ k * m.totient) - 1) := by
  simp only [w, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨he, hp⟩, hm⟩, ho⟩, h4⟩, hq⟩ := h
  exact ⟨p, k, m, L hp, Nat.odd_iff.2 ho, h4, he.symm, by
    rw [Nat.totient_prime (L hm)]
    exact L hq⟩
/-- Witness data by `n - 10001` (zero for even `n`). -/
def Pl : List ℕ := [9397, 0, 5, 0, 19, 0, 139, 0, 107, 0, 19, 0, 9769, 0, 9929, 0, 11, 0, 7, 0, 10007, 0, 37, 0, 9833, 0, 29, 0, 7, 0, 223, 0, 11, 0, 13, 0, 9433, 0, 41, 0, 19, 0, 9967, 0, 9923, 0, 10009, 0, 9973, 0, 29, 0, 7, 0, 9787, 0, 9923, 0, 37, 0, 9949, 0, 89, 0, 23, 0, 19, 0, 173, 0, 10037, 0, 61, 0, 29, 0, 10037, 0, 9931, 0, 83, 0, 5, 0, 10037, 0, 113, 0, 10067, 0, 7, 0, 10007, 0, 11, 0, 13, 0, 101, 0, 23, 0, 7, 0, 3, 0, 11, 0, 13, 0, 9689, 0, 10079, 0, 10067, 0, 10103, 0, 10079, 0, 3, 0, 131, 0, 41, 0, 10079, 0, 10067, 0, 7, 0, 37, 0, 10039, 0, 41, 0, 43, 0, 9923, 0, 10133, 0, 10133, 0, 29, 0, 31, 0, 9907, 0, 239, 0, 10111, 0, 3, 0, 3, 0, 7, 0, 7, 0, 10103, 0, 43, 0, 157, 0, 17, 0, 10159, 0, 19, 0, 23, 0, 23, 0, 97, 0, 10177, 0, 10103, 0, 103, 0, 10037, 0, 17, 0, 97, 0, 10169, 0, 10169, 0, 3, 0, 10163, 0, 7, 0, 3, 0, 3, 0, 10169, 0, 10099, 0, 11, 0, 11, 0, 10169, 0, 10163, 0, 10069, 0, 9931, 0, 10139, 0, 13, 0, 10177, 0, 10193, 0, 17, 0, 10111, 0, 23, 0, 10007, 0, 337, 0, 5, 0, 5, 0, 19, 0, 10211, 0, 13, 0, 10141, 0, 53, 0, 19, 0, 3, 0, 10223, 0, 7, 0, 10253, 0, 3, 0, 5, 0, 10223, 0, 10267, 0, 10247, 0, 73, 0, 41, 0, 10223, 0, 271, 0, 10223, 0, 10273, 0, 9973, 0, 10253, 0, 5, 0, 7, 0, 10273, 0, 59, 0]
def Kl : List ℕ := [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 2, 0, 1, 0, 3, 0, 0, 0, 1, 0, 3, 0, 4, 0, 3, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 3, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 0, 1, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 0, 0, 2, 0, 3, 0, 0, 0, 10, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 3, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 3, 0, 2, 0, 10, 0]
def Ml : List ℕ := [151, 0, 4999, 0, 4993, 0, 2467, 0, 4951, 0, 1249, 0, 61, 0, 43, 0, 5003, 0, 2503, 0, 7, 0, 4993, 0, 3, 0, 4999, 0, 5011, 0, 613, 0, 5011, 0, 5011, 0, 151, 0, 4999, 0, 5011, 0, 19, 0, 61, 0, 19, 0, 19, 0, 5011, 0, 5023, 0, 67, 0, 67, 0, 5011, 0, 7, 0, 4987, 0, 5021, 0, 157, 0, 1237, 0, 17, 0, 2503, 0, 5023, 0, 5, 0, 37, 0, 4999, 0, 5039, 0, 3, 0, 4987, 0, 11, 0, 2521, 0, 43, 0, 2521, 0, 2521, 0, 4999, 0, 5039, 0, 631, 0, 5051, 0, 631, 0, 631, 0, 211, 0, 17, 0, 3, 0, 7, 0, 5, 0, 5059, 0, 1249, 0, 2521, 0, 3, 0, 31, 0, 2531, 0, 631, 0, 3, 0, 631, 0, 631, 0, 109, 0, 5, 0, 3, 0, 5059, 0, 5059, 0, 61, 0, 4957, 0, 11, 0, 5077, 0, 2539, 0, 5077, 0, 2539, 0, 31, 0, 2531, 0, 2503, 0, 5077, 0, 7, 0, 2539, 0, 5077, 0, 2539, 0, 2521, 0, 3, 0, 41, 0, 2521, 0, 19, 0, 5087, 0, 631, 0, 13, 0, 7, 0, 2549, 0, 19, 0, 2549, 0, 5101, 0, 2551, 0, 5, 0, 7, 0, 5101, 0, 2551, 0, 3, 0, 7, 0, 19, 0, 73, 0, 43, 0, 5107, 0, 13, 0, 19, 0, 1277, 0, 31, 0, 5107, 0, 29, 0, 619, 0, 5119, 0, 5, 0, 2557, 0, 19, 0, 5119, 0, 7, 0, 5101, 0, 5119, 0, 641, 0, 19, 0, 641, 0, 3, 0, 1283, 0, 1283, 0, 3, 0, 3, 0, 7, 0, 2551, 0, 5119, 0, 29, 0, 2503, 0, 31, 0, 7, 0, 79, 0, 19, 0, 643, 0, 643, 0, 3, 0, 5, 0]
/-- Row test: `n` is even, or the stored witness passes. -/
def r (n : ℕ) : Bool :=
  n % 2 != 1 || w n (Pl.getD (n - 10001) 0) (Kl.getD (n - 10001) 0) (Ml.getD (n - 10001) 0)

lemma T0 : ((List.range 300).all fun k => r (10001 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 10001 ≤ n) (h2 : n < 10301) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  exact key _ _ T0 (by omega) (by omega)

end OMA.A233566ag

open OMA.A233566ag in
theorem OMA.solution : OMA.R_OeisA233566_conjecture_1_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 h3 h4 h5
  have hr := T n (by omega) (by omega)
  simp only [r, Bool.or_eq_true, bne_iff_ne, ne_eq] at hr
  rcases hr with h | h
  · exact absurd (Nat.odd_iff.1 h3) h
  · exact Wl h
