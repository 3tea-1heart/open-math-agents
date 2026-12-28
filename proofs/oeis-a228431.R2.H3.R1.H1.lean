import OMAReductions.R_oeis_a228431_R2_H3_R1

-- Step oeis-a228431.R2.H3.R1.H1: hypothesis H1 of reduction oeis-a228431.R2.H3.R1
-- Credit: @yidakra
-- H1 := ∀ n : ℕ, 2000 < n → n ≤ 2300 → n % 3 = 2 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x * (x + 1) / 2 + y * (2 * y - 1)).Prime
namespace OMA.Oa228431n97h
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
/-- A sound primality test; it finds the primes below 2157961. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 1468 n || g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with (((h | h) | h) | h) | h <;> exact G h1 h
/-- Row test: a bounded search for the witness. -/
def r (n : ℕ) : Bool :=
  n % 3 != 2 || (List.range 269).any fun d =>
    Nat.blt (0) ((n - (n / 5 + d))) && Nat.blt (0) ((n / 5 + d)) && Nat.beq (n) ((n - (n / 5 + d)) + (n / 5 + d)) && pb ((n - (n / 5 + d)) * ((n - (n / 5 + d)) + 1) / 2 + (n / 5 + d) * (2 * (n / 5 + d) - 1))

lemma T0 : ((List.range 300).all fun k => r (2001 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 2001 ≤ n) (h2 : n < 2301) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  exact key _ _ T0 (by omega) (by omega)

end OMA.Oa228431n97h

open OMA.Oa228431n97h in
theorem OMA.solution : OMA.R_oeis_a228431_R2_H3_R1.H1 := by
  intro n h1 h2 h3
  have hr := T n (by omega) (by omega)
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, bne_iff_ne, ne_eq, Bool.or_eq_true] at hr
  rcases hr with h | ⟨d, -, ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩⟩
  · exact absurd h3 h
  · exact ⟨n - (n / 5 + d), n / 5 + d, c0, c1, c2, L c3⟩
