import OMAReductions.R_oeis_a076768_R1_H1_R1

-- Step oeis-a076768.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a076768.R1.H1.R1
-- H1 := ∀ n : ℕ, 1000001 ≤ n → n ≤ 1032768 → (∃ k : ℕ, n = k * (k + 1) / 2) ∨ (∃ k p : ℕ, Nat.Prime p ∧ n = k * (k + 1) / 2 + p)
namespace OMA.Oa076768s4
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
/-- A sound primality test; it finds the primes below 1036324. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 1017 n || g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with (((h | h) | h) | h) | h <;> exact G h1 h
/-- Row test: a `k < 1437` with `n` equal to `k * (k + 1) / 2` or `n - k * (k + 1) / 2` prime. -/
def r (n : ℕ) : Bool := (List.range 1437).any fun k =>
  Nat.ble (k * (k + 1) / 2) n && (Nat.beq (k * (k + 1) / 2) n || pb (n - k * (k + 1) / 2))

lemma T0 : ((List.range 4096).all fun k => r (1000001 + k)) = true := by
  decide +kernel
lemma T1 : ((List.range 4096).all fun k => r (1004097 + k)) = true := by
  decide +kernel
lemma T2 : ((List.range 4096).all fun k => r (1008193 + k)) = true := by
  decide +kernel
lemma T3 : ((List.range 4096).all fun k => r (1012289 + k)) = true := by
  decide +kernel
lemma T4 : ((List.range 4096).all fun k => r (1016385 + k)) = true := by
  decide +kernel
lemma T5 : ((List.range 4096).all fun k => r (1020481 + k)) = true := by
  decide +kernel
lemma T6 : ((List.range 4096).all fun k => r (1024577 + k)) = true := by
  decide +kernel
lemma T7 : ((List.range 4096).all fun k => r (1028673 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 1000001 ≤ n) (h2 : n < 1032769) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  rcases Nat.lt_or_ge n 1004097 with g0 | g0
  · exact key _ _ T0 (by omega) (by omega)
  rcases Nat.lt_or_ge n 1008193 with g1 | g1
  · exact key _ _ T1 (by omega) (by omega)
  rcases Nat.lt_or_ge n 1012289 with g2 | g2
  · exact key _ _ T2 (by omega) (by omega)
  rcases Nat.lt_or_ge n 1016385 with g3 | g3
  · exact key _ _ T3 (by omega) (by omega)
  rcases Nat.lt_or_ge n 1020481 with g4 | g4
  · exact key _ _ T4 (by omega) (by omega)
  rcases Nat.lt_or_ge n 1024577 with g5 | g5
  · exact key _ _ T5 (by omega) (by omega)
  rcases Nat.lt_or_ge n 1028673 with g6 | g6
  · exact key _ _ T6 (by omega) (by omega)
  exact key _ _ T7 (by omega) (by omega)

end OMA.Oa076768s4

open OMA.Oa076768s4 in
theorem OMA.solution : OMA.R_oeis_a076768_R1_H1_R1.H1 := by
  intro n h1 h2
  have h := T n (by omega) (by omega)
  simp only [r, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨k, -, a, b | b⟩ := h
  · exact Or.inl ⟨k, b.symm⟩
  · exact Or.inr ⟨k, _, L b, by omega⟩
