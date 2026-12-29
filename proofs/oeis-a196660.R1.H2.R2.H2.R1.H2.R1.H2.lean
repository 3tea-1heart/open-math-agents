import OMAReductions.R_oeis_a196660_R1_H2_R2_H2_R1_H2_R1

-- Step oeis-a196660.R1.H2.R2.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a196660.R1.H2.R2.H2.R1.H2.R1
-- Credit: @bigdegenenergy
-- H2 := ∀ n : ℕ, 5151 < n → n ≤ 20000 → Even n → (4 ∣ n ∨ n ≤ 2002) → ¬ Nat.Prime (n - 1) → ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n
namespace OMA.Oa196660v10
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
/-- A sound primality test; it finds the primes below 802816. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 895 n || g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with (((h | h) | h) | h) | h <;> exact G h1 h
/-- Row test: a bounded search for the witness. -/
def r (n : ℕ) : Bool :=
  n % 2 != 0 || (List.range 44).any fun d =>
    pb (n * (d + 1) - 1) && Nat.beq (((n * (d + 1) - 1) + 1) % (n)) 0 && Nat.blt ((n * (d + 1) - 1)) (n * n)

lemma T0 : ((List.range 4096).all fun k => r (5152 + k)) = true := by
  decide +kernel
lemma T1 : ((List.range 4096).all fun k => r (9248 + k)) = true := by
  decide +kernel
lemma T2 : ((List.range 4096).all fun k => r (13344 + k)) = true := by
  decide +kernel
lemma T3 : ((List.range 2561).all fun k => r (17440 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 5152 ≤ n) (h2 : n < 20001) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  rcases Nat.lt_or_ge n 9248 with g0 | g0
  · exact key _ _ T0 (by omega) (by omega)
  rcases Nat.lt_or_ge n 13344 with g1 | g1
  · exact key _ _ T1 (by omega) (by omega)
  rcases Nat.lt_or_ge n 17440 with g2 | g2
  · exact key _ _ T2 (by omega) (by omega)
  exact key _ _ T3 (by omega) (by omega)

end OMA.Oa196660v10

open OMA.Oa196660v10 in
theorem OMA.solution : OMA.R_oeis_a196660_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro n h1 h2 h3 h4 h5
  have hr := T n (by omega) (by omega)
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, bne_iff_ne, ne_eq, Bool.or_eq_true] at hr
  rcases hr with h | ⟨d, -, ⟨⟨c0, c1⟩, c2⟩⟩
  · exact absurd (Nat.even_iff.1 h3) h
  · exact ⟨n * (d + 1) - 1, L c0, Nat.dvd_of_mod_eq_zero c1, c2⟩
