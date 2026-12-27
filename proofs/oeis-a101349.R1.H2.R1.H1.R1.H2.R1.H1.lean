import OMAReductions.R_oeis_a101349_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a101349.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a101349.R1.H2.R1.H1.R1.H2.R1
-- H1 := ∀ k : ℕ, 150 < k → k ≤ 450 → k ^ 3 ≤ 1649 * 10 ^ 37 → ∃ p : ℕ, p.Prime ∧ k ^ 3 < p ∧ p < (k + 1) ^ 3
namespace OMA.Oa101349u7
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
/-- A sound primality test; it finds the primes below 91145209. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 9546 n || g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with (((h | h) | h) | h) | h <;> exact G h1 h
/-- Row test: a bounded search for the witness. -/
def r (k : ℕ) : Bool :=
  (List.range 80).any fun d =>
    pb (k ^ 3 + 1 + d) && Nat.blt (k ^ 3) ((k ^ 3 + 1 + d)) && Nat.blt ((k ^ 3 + 1 + d)) ((k + 1) ^ 3)

lemma T0 : ((List.range 300).all fun k => r (151 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 151 ≤ n) (h2 : n < 451) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  exact key _ _ T0 (by omega) (by omega)

end OMA.Oa101349u7

open OMA.Oa101349u7 in
theorem OMA.solution : OMA.R_oeis_a101349_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k h1 h2 h3
  have hr := T k (by omega) (by omega)
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hr
  obtain ⟨d, -, ⟨⟨c0, c1⟩, c2⟩⟩ := hr
  exact ⟨k ^ 3 + 1 + d, L c0, c1, c2⟩
