import OMAReductions.R_oeis_a254688_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a254688.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a254688.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- H1 := ∀ m : ℕ, 1024 < m → m ≤ 1324 → Odd m → ∃ d : ℕ, Even d ∧ 0 < d ∧ d < m ∧ (m - d).Prime ∧ (m + d).Prime ∧ (2 * d + 1).Prime
namespace OMA.Oa254688c13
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
def r (m : ℕ) : Bool :=
  m % 2 != 1 || (List.range 135).any fun e =>
    Nat.beq (((2 * (e + 1))) % 2) 0 && Nat.blt (0) ((2 * (e + 1))) && Nat.blt ((2 * (e + 1))) (m) && pb (m - (2 * (e + 1))) && pb (m + (2 * (e + 1))) && pb (2 * (2 * (e + 1)) + 1)

lemma T0 : ((List.range 300).all fun k => r (1025 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 1025 ≤ n) (h2 : n < 1325) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  exact key _ _ T0 (by omega) (by omega)

end OMA.Oa254688c13

open OMA.Oa254688c13 in
theorem OMA.solution : OMA.R_oeis_a254688_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m h1 h2 h3
  have hr := T m (by omega) (by omega)
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, bne_iff_ne, ne_eq, Bool.or_eq_true] at hr
  rcases hr with h | ⟨e, -, ⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩⟩
  · exact absurd (Nat.odd_iff.1 h3) h
  · exact ⟨2 * (e + 1), Nat.even_iff.2 c0, c1, c2, L c3, L c4, L c5⟩
