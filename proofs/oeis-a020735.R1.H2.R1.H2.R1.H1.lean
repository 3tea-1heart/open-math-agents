import OMAReductions.R_oeis_a020735_R1_H2_R1_H2_R1

-- Step oeis-a020735.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a020735.R1.H2.R1.H2.R1
-- H1 := ∀ n : ℕ, 1155 ≤ n → n ≤ 33921 → n % 2 = 1 → ∃ m p : ℕ, Nat.Prime p ∧ n = m ^ 2 + m + p
namespace OMA.Oa020735s10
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
/-- Row test: `n` is even, or an `m < 71` with `n - (m ^ 2 + m)` prime. -/
def r (n : ℕ) : Bool :=
  n % 2 != 1 || (List.range 71).any fun m => Nat.blt (m ^ 2 + m) n && pb (n - (m ^ 2 + m))

lemma T0 : ((List.range 4096).all fun k => r (1155 + k)) = true := by
  decide +kernel
lemma T1 : ((List.range 4096).all fun k => r (5251 + k)) = true := by
  decide +kernel
lemma T2 : ((List.range 4096).all fun k => r (9347 + k)) = true := by
  decide +kernel
lemma T3 : ((List.range 4096).all fun k => r (13443 + k)) = true := by
  decide +kernel
lemma T4 : ((List.range 4096).all fun k => r (17539 + k)) = true := by
  decide +kernel
lemma T5 : ((List.range 4096).all fun k => r (21635 + k)) = true := by
  decide +kernel
lemma T6 : ((List.range 4096).all fun k => r (25731 + k)) = true := by
  decide +kernel
lemma T7 : ((List.range 4095).all fun k => r (29827 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 1155 ≤ n) (h2 : n < 33922) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  rcases Nat.lt_or_ge n 5251 with g0 | g0
  · exact key _ _ T0 (by omega) (by omega)
  rcases Nat.lt_or_ge n 9347 with g1 | g1
  · exact key _ _ T1 (by omega) (by omega)
  rcases Nat.lt_or_ge n 13443 with g2 | g2
  · exact key _ _ T2 (by omega) (by omega)
  rcases Nat.lt_or_ge n 17539 with g3 | g3
  · exact key _ _ T3 (by omega) (by omega)
  rcases Nat.lt_or_ge n 21635 with g4 | g4
  · exact key _ _ T4 (by omega) (by omega)
  rcases Nat.lt_or_ge n 25731 with g5 | g5
  · exact key _ _ T5 (by omega) (by omega)
  rcases Nat.lt_or_ge n 29827 with g6 | g6
  · exact key _ _ T6 (by omega) (by omega)
  exact key _ _ T7 (by omega) (by omega)

end OMA.Oa020735s10

open OMA.Oa020735s10 in
theorem OMA.solution : OMA.R_oeis_a020735_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 h3
  have hr := T n (by omega) (by omega)
  simp only [r, Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at hr
  rcases hr with h | ⟨m, -, a, b⟩
  · exact absurd h3 h
  · exact ⟨m, _, L b, by omega⟩
