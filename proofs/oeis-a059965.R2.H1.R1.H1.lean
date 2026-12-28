import OMAReductions.R_oeis_a059965_R2_H1_R1

-- Step oeis-a059965.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a059965.R2.H1.R1
-- Credit: @jeonbik
-- H1 := ∀ n : ℕ, 5 < n → n ≤ 155 → n % 2 = 1 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n
namespace OMA.Oa059965qb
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
/-- Small primes for the search. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]
lemma PP : P.all pb = true := by decide +kernel
/-- Row test: `n` is even, or a prime `q` of the list with `n - 3 - q` prime. -/
def r (n : ℕ) : Bool := n % 2 != 1 || P.any fun q => Nat.blt (q + 3) n && pb (n - 3 - q)

lemma T0 : ((List.range 150).all fun k => r (6 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 6 ≤ n) (h2 : n < 156) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  exact key _ _ T0 (by omega) (by omega)

end OMA.Oa059965qb

open OMA.Oa059965qb in
theorem OMA.solution : OMA.R_oeis_a059965_R2_H1_R1.H1 := by
  intro n h1 h2 h3
  have hr := T n (by omega) (by omega)
  simp only [r, Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at hr
  rcases hr with h | ⟨q, hq, a, c⟩
  · exact absurd h3 h
  · exact ⟨3, q, n - 3 - q, Nat.prime_three, L (List.all_eq_true.1 PP q hq), L c, by omega⟩
