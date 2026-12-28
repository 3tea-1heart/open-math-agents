import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1_H2_R1_H2_R1

-- Step OeisA34693.exists_k.R1.H2.R2.H2.R1.H4.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA34693.exists_k.R1.H2.R2.H2.R1.H4.R1.H2.R1.H2.R1
-- H1 := ∀ m : ℕ, 3950 < m → m ≤ 4250 → ∃ k < 4 * m, (4 * m * k + 1).Prime
namespace OMA.OeisA34693c3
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
  (List.range 23).any fun d =>
    Nat.blt ((d + 1)) (4 * m) && pb (4 * m * (d + 1) + 1)

lemma T0 : ((List.range 300).all fun k => r (3951 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 3951 ≤ n) (h2 : n < 4251) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  exact key _ _ T0 (by omega) (by omega)

end OMA.OeisA34693c3

open OMA.OeisA34693c3 in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro m h1 h2
  have hr := T m (by omega) (by omega)
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at hr
  obtain ⟨d, -, ⟨c0, c1⟩⟩ := hr
  exact ⟨d + 1, c0, L c1⟩
