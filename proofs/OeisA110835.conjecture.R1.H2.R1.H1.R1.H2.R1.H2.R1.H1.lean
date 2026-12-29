import OMAReductions.R_OeisA110835_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step OeisA110835.conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA110835.conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- H1 := ∀ k : ℕ, 500 < k → k ≤ 800 → (∃ p : ℕ, p.Prime ∧ k * (k - 1) < p ∧ p < k * k) ∧ (∃ p : ℕ, p.Prime ∧ k * k < p ∧ p < k * (k + 1))
namespace OMA.OeisA110835qc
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
/-- A sound primality test; it finds the primes below 641601. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 800 n || g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with (((h | h) | h) | h) | h <;> exact G h1 h
/-- Row test: a prime `k * k - 1 - d` and a prime `k * k + 1 + d` with `d + 1 < k`, `d < 58`. -/
def r (k : ℕ) : Bool :=
  ((List.range 58).any fun d => Nat.blt (d + 1) k && pb (k * k - 1 - d)) &&
    (List.range 58).any fun d => Nat.blt (d + 1) k && pb (k * k + 1 + d)

lemma T0 : ((List.range 300).all fun k => r (501 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 501 ≤ n) (h2 : n < 801) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  exact key _ _ T0 (by omega) (by omega)

end OMA.OeisA110835qc

open OMA.OeisA110835qc in
theorem OMA.solution : OMA.R_OeisA110835_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k h1 h2
  have h := T k (by omega) (by omega)
  simp only [r, Bool.and_eq_true, List.any_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨d, -, a, b⟩, e, -, a', b'⟩ := h
  have e1 : k * k = k * (k - 1) + k := by
    rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_self k)]
  have e2 : k * (k + 1) = k * k + k := Nat.mul_succ k k
  exact ⟨⟨_, L b, by omega, by omega⟩, _, L b', by omega, by omega⟩
