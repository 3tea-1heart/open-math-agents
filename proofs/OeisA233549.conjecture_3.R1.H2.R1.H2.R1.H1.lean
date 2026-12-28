import OMAReductions.R_OeisA233549_conjecture_3_R1_H2_R1_H2_R1

-- Step OeisA233549.conjecture_3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA233549.conjecture_3.R1.H2.R1.H2.R1
-- Credit: @yidakra
-- H1 := ∀ n : ℕ, 403 < n → n ≤ 703 → Odd n →     ¬ Nat.Prime ((3 * (n - 2).totient) ^ 2 + 1) →     ∃ p k m : ℕ, p.Prime ∧ Odd m ∧ p + 2 ^ (k + 1) * m = n ∧       Nat.Prime (((p + 1) * (2 ^ k * m.totient)) ^ 2 + 1)

namespace OMA.A233549g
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
/-- A sound primality test; it finds the primes below 2070432004. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 45501 n || g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with (((h | h) | h) | h) | h <;> exact G h1 h
/-- Witness test with `m` an odd prime, so that `m.totient = m - 1`. -/
def w (n p k m : ℕ) : Bool :=
  Nat.beq (p + 2 ^ (k + 1) * m) n && pb p && pb m && Nat.beq (m % 2) 1 &&
    pb (((p + 1) * (2 ^ k * (m - 1))) ^ 2 + 1)
lemma Wl {n p k m : ℕ} (h : w n p k m = true) :
    ∃ p k m : ℕ, p.Prime ∧ Odd m ∧ p + 2 ^ (k + 1) * m = n ∧
      Nat.Prime (((p + 1) * (2 ^ k * m.totient)) ^ 2 + 1) := by
  simp only [w, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨he, hp⟩, hm⟩, ho⟩, hq⟩ := h
  exact ⟨p, k, m, L hp, Nat.odd_iff.2 ho, he, by
    rw [Nat.totient_prime (L hm)]
    exact L hq⟩
/-- Witness data by `n - 404` (zero for even `n`). -/
def Pl : List ℕ := [0, 347, 0, 359, 0, 89, 0, 389, 0, 373, 0, 3, 0, 397, 0, 409, 0, 409, 0, 409, 0, 373, 0, 11, 0, 409, 0, 7, 0, 409, 0, 11, 0, 431, 0, 3, 0, 29, 0, 433, 0, 433, 0, 433, 0, 67, 0, 47, 0, 29, 0, 433, 0, 11, 0, 11, 0, 109, 0, 449, 0, 7, 0, 433, 0, 11, 0, 409, 0, 467, 0, 59, 0, 13, 0, 421, 0, 433, 0, 17, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 103, 0, 3, 0, 5, 0, 7, 0, 23, 0, 479, 0, 13, 0, 23, 0, 491, 0, 487, 0, 53, 0, 23, 0, 439, 0, 479, 0, 487, 0, 439, 0, 509, 0, 7, 0, 7, 0, 523, 0, 509, 0, 31, 0, 521, 0, 17, 0, 3, 0, 23, 0, 47, 0, 503, 0, 547, 0, 499, 0, 19, 0, 503, 0, 541, 0, 19, 0, 541, 0, 547, 0, 31, 0, 547, 0, 11, 0, 569, 0, 571, 0, 11, 0, 109, 0, 577, 0, 541, 0, 541, 0, 521, 0, 7, 0, 587, 0, 47, 0, 11, 0, 3, 0, 521, 0, 17, 0, 37, 0, 587, 0, 587, 0, 587, 0, 569, 0, 7, 0, 569, 0, 557, 0, 577, 0, 613, 0, 613, 0, 5, 0, 487, 0, 509, 0, 7, 0, 7, 0, 617, 0, 7, 0, 617, 0, 29, 0, 19, 0, 19, 0, 41, 0, 631, 0, 643, 0, 643, 0, 89, 0, 19, 0, 5, 0, 641, 0, 3, 0, 661, 0, 647, 0, 7, 0, 17, 0, 19, 0, 571, 0, 11, 0, 59, 0, 181, 0, 29, 0, 13, 0, 661, 0, 29, 0, 683, 0, 3, 0, 5, 0, 677, 0, 13, 0, 137]
def Kl : List ℕ := [0, 0, 0, 3, 0, 5, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 4, 0, 1, 0, 2, 0, 2, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 5, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 1, 0, 3, 0, 2, 0, 0, 0, 1, 0, 3, 0, 3, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 2, 0, 1, 0, 4, 0, 2, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 2, 0, 1, 0, 4, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 1, 0, 2, 0, 6, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0]
def Ml : List ℕ := [0, 29, 0, 3, 0, 5, 0, 11, 0, 5, 0, 103, 0, 5, 0, 5, 0, 3, 0, 7, 0, 13, 0, 13, 0, 5, 0, 53, 0, 3, 0, 53, 0, 3, 0, 109, 0, 103, 0, 5, 0, 3, 0, 7, 0, 191, 0, 101, 0, 53, 0, 11, 0, 223, 0, 7, 0, 11, 0, 7, 0, 229, 0, 17, 0, 229, 0, 31, 0, 3, 0, 13, 0, 29, 0, 29, 0, 3, 0, 233, 0, 241, 0, 241, 0, 241, 0, 61, 0, 61, 0, 61, 0, 197, 0, 31, 0, 31, 0, 31, 0, 241, 0, 7, 0, 31, 0, 61, 0, 11, 0, 7, 0, 29, 0, 31, 0, 41, 0, 11, 0, 19, 0, 11, 0, 5, 0, 131, 0, 263, 0, 3, 0, 7, 0, 127, 0, 5, 0, 263, 0, 271, 0, 131, 0, 251, 0, 3, 0, 3, 0, 7, 0, 269, 0, 7, 0, 5, 0, 17, 0, 3, 0, 5, 0, 269, 0, 3, 0, 281, 0, 3, 0, 3, 0, 71, 0, 59, 0, 3, 0, 11, 0, 23, 0, 17, 0, 73, 0, 3, 0, 137, 0, 293, 0, 149, 0, 5, 0, 293, 0, 71, 0, 5, 0, 11, 0, 3, 0, 11, 0, 19, 0, 3, 0, 31, 0, 11, 0, 5, 0, 3, 0, 311, 0, 71, 0, 61, 0, 313, 0, 157, 0, 5, 0, 79, 0, 3, 0, 307, 0, 313, 0, 157, 0, 19, 0, 5, 0, 5, 0, 3, 0, 71, 0, 5, 0, 41, 0, 11, 0, 331, 0, 3, 0, 11, 0, 83, 0, 41, 0, 41, 0, 53, 0, 167, 0, 311, 0, 251, 0, 41, 0, 337, 0, 7, 0, 331, 0, 5, 0, 173, 0, 173, 0, 11, 0, 43, 0, 283]
/-- Row test: `n` is even, or the stored witness passes. -/
def r (n : ℕ) : Bool :=
  n % 2 != 1 || w n (Pl.getD (n - 404) 0) (Kl.getD (n - 404) 0) (Ml.getD (n - 404) 0)

lemma T0 : ((List.range 300).all fun k => r (404 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 404 ≤ n) (h2 : n < 704) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  exact key _ _ T0 (by omega) (by omega)

end OMA.A233549g

open OMA.A233549g in
theorem OMA.solution : OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 h3 h4
  have hr := T n (by omega) (by omega)
  simp only [r, Bool.or_eq_true, bne_iff_ne, ne_eq] at hr
  rcases hr with h | h
  · exact absurd (Nat.odd_iff.1 h3) h
  · exact Wl h
