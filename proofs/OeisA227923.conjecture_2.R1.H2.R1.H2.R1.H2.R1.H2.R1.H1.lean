import OMAReductions.R_OeisA227923_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step OeisA227923.conjecture_2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA227923.conjecture_2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- H1 := ∀ n : ℕ, 1604 < n → n ≤ 1904 → n > 4 → n ≠ 13 → ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime
namespace OMA.OeisA227923w38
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
/-- A sound primality test; it finds the primes below 390625. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with ((h | h) | h) | h <;> exact G h1 h
/-- Row test: a bounded search for the witness. -/
def r (n : ℕ) : Bool :=
  (List.range 1028).any fun d =>
    Nat.blt (1) ((d + 2)) && Nat.blt (1) ((n - (d + 2))) && ((d + 2)) != ((n - (d + 2))) && Nat.beq ((d + 2) + (n - (d + 2))) (n) && pb (6 * (d + 2) - 1) && pb (12 * (d + 2) - 1) && pb (6 * (n - (d + 2)) - 1) && pb (6 * (n - (d + 2)) + 1)

lemma T0 : ((List.range 300).all fun k => r (1605 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 1605 ≤ n) (h2 : n < 1905) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  exact key _ _ T0 (by omega) (by omega)

end OMA.OeisA227923w38

open OMA.OeisA227923w38 in
theorem OMA.solution : OMA.R_OeisA227923_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 h3 h4
  have hr := T n (by omega) (by omega)
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, bne_iff_ne, ne_eq] at hr
  obtain ⟨d, -, ⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩⟩ := hr
  exact ⟨d + 2, n - (d + 2), c0, c1, c2, c3, L c4, L c5, L c6, L c7⟩
