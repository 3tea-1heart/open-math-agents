import OMAReductions.R_oeis_a127441_R1_H2_R1_H2_R1_H4_R1

-- Step oeis-a127441.R1.H2.R1.H2.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a127441.R1.H2.R1.H2.R1.H4.R1
-- H1 := ∀ n : ℕ, 9001 ≤ n → n ≤ 41768 → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n) ^ 2 ≤ n
namespace OMA.Oa127441s1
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
/-- Row test: a prime `n + 1 + d` with `(d + 1) ^ 2 ≤ n`, `d < 72`. -/
def r (n : ℕ) : Bool := (List.range 72).any fun d => Nat.ble ((d + 1) ^ 2) n && pb (n + 1 + d)

lemma T0 : ((List.range 4096).all fun k => r (9001 + k)) = true := by
  decide +kernel
lemma T1 : ((List.range 4096).all fun k => r (13097 + k)) = true := by
  decide +kernel
lemma T2 : ((List.range 4096).all fun k => r (17193 + k)) = true := by
  decide +kernel
lemma T3 : ((List.range 4096).all fun k => r (21289 + k)) = true := by
  decide +kernel
lemma T4 : ((List.range 4096).all fun k => r (25385 + k)) = true := by
  decide +kernel
lemma T5 : ((List.range 4096).all fun k => r (29481 + k)) = true := by
  decide +kernel
lemma T6 : ((List.range 4096).all fun k => r (33577 + k)) = true := by
  decide +kernel
lemma T7 : ((List.range 4096).all fun k => r (37673 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 9001 ≤ n) (h2 : n < 41769) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  rcases Nat.lt_or_ge n 13097 with g0 | g0
  · exact key _ _ T0 (by omega) (by omega)
  rcases Nat.lt_or_ge n 17193 with g1 | g1
  · exact key _ _ T1 (by omega) (by omega)
  rcases Nat.lt_or_ge n 21289 with g2 | g2
  · exact key _ _ T2 (by omega) (by omega)
  rcases Nat.lt_or_ge n 25385 with g3 | g3
  · exact key _ _ T3 (by omega) (by omega)
  rcases Nat.lt_or_ge n 29481 with g4 | g4
  · exact key _ _ T4 (by omega) (by omega)
  rcases Nat.lt_or_ge n 33577 with g5 | g5
  · exact key _ _ T5 (by omega) (by omega)
  rcases Nat.lt_or_ge n 37673 with g6 | g6
  · exact key _ _ T6 (by omega) (by omega)
  exact key _ _ T7 (by omega) (by omega)

end OMA.Oa127441s1

open OMA.Oa127441s1 in
theorem OMA.solution : OMA.R_oeis_a127441_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n h1 h2
  have h := T n (by omega) (by omega)
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨d, -, a, b⟩ := h
  refine ⟨_, L b, by omega, ?_⟩
  rwa [show n + 1 + d - n = d + 1 by omega]
