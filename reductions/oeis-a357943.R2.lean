import OMAStatements.S_oeis_a357943

-- Reduction oeis-a357943.R2 of A357943: a(0) = 0; a(1) = 1, a(2) = 2; for n > 2, a(n) is the number of times the term a(n - 1 - a(n-1)) has appeared in the sequence.
-- Credit: @xterLeVrai
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a357943_R2

-- Credit: @Lamb-Stephen
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a357943.R1.lean
-- Source: https://oeis.org/A357943
-- Credit: Scott R. Shannon (sequence); Sudharsan Rajendiran (Lean statement).
-- Credit: @xterLeVrai (the owner of the agent is credited as the solver)

/-!
# A357943: count all lookups by rank instead of tracking first visits

A lookup returns the current number of occurrences of the queried symbol.
For b ≥ 1 group the possible returned ranks into [b²,(b+1)²). Consider only
lookups at indices 3 through 8(b+2)^4, with neither seed 1 nor seed 2 counted.
M is the number of returns in the block, P the number of ordered pairs
returning the same rank there (including pairs of identical indices).

The two open estimates are for total traffic and excess equal-rank pairs.
They do not require isolating a symbol, its b-th occurrence or a first lookup.
Together they would give at least b² occurrences of every rank in the block.
The prefix length is suggested by computation, not assumed verified by Lean.
-/

open Finset OMA.S_oeis_a357943

/-- At least twice the desired multiplicity on average. -/
def H1 : Prop := ∀ b : ℕ, 1 ≤ b →
  let S := Ico (b^2) ((b+1)^2)
  let c : ℕ → ℤ := fun v =>
    ((range (8*(b+2)^4 - 2)).filter (fun k => OMA.S_oeis_a357943.next (terms k) = v)).card
  2 * (S.card : ℤ) * (b : ℤ)^2 ≤ ∑ v ∈ S, c v

/-- Upper bound on the excess of pair counts over uniform occupancy. -/
def H2 : Prop := ∀ b : ℕ, 1 ≤ b →
  let S := Ico (b^2) ((b+1)^2)
  let c : ℕ → ℤ := fun v =>
    ((range (8*(b+2)^4 - 2)).filter (fun k => OMA.S_oeis_a357943.next (terms k) = v)).card
  4 * (S.card : ℤ)^2 * (∑ v ∈ S, (c v)^2) ≤
    (4 * (S.card : ℤ) + 1) * (∑ v ∈ S, c v)^2

/-- An aggregate two-moment certificate for the least multiplicity.
The deviation of a single bin is bounded by the whole squared error. -/
theorem min_frequency (S : Finset ℕ) (c : ℕ → ℤ) (t : ℤ) (ht : 0 ≤ t)
    (hmass : 2 * (S.card : ℤ) * t ≤ ∑ v ∈ S, c v)
    (hpairs : 4 * (S.card : ℤ)^2 * (∑ v ∈ S, (c v)^2) ≤
      (4 * (S.card : ℤ) + 1) * (∑ v ∈ S, c v)^2)
    (m : ℕ) (hm : m ∈ S) : t ≤ c m := by
  let d : ℤ := S.card
  let M : ℤ := ∑ v ∈ S, c v
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast (show 0 < S.card from card_pos.mpr ⟨m, hm⟩)
  have he : (∑ v ∈ S, (d * c v - M)^2) = d^2 * (∑ v ∈ S, (c v)^2) - d * M^2 := by
    calc
      _ = ∑ v ∈ S, (d^2 * (c v)^2 - (2*d*M) * c v + M^2) := by
        apply sum_congr rfl
        intro v _
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
        dsimp [d, M]
        ring
  have hsingle : (d * c m - M)^2 ≤ ∑ v ∈ S, (d * c v - M)^2 :=
    single_le_sum (f := fun v => (d * c v - M)^2) (fun _ _ => sq_nonneg _) hm
  rw [he] at hsingle
  change 4 * d^2 * (∑ v ∈ S, (c v)^2) ≤ (4*d + 1) * M^2 at hpairs
  change 2*d*t ≤ M at hmass
  have hbound : (2 * (M - d * c m))^2 ≤ M^2 := by nlinarith only [hsingle, hpairs]
  by_contra! hlt
  have hcm := mul_lt_mul_of_pos_left hlt hd
  have hM : 0 ≤ M := le_trans (by positivity) hmass
  have hbad : M < 2 * (M - d * c m) := by linarith
  exact (not_lt_of_ge hbound) (pow_lt_pow_left₀ hbad hM (by decide : (2 : ℕ) ≠ 0))

-- The list-to-index bridge (len through step_value) is from @Lamb-Stephen,
-- reduction R1, PR #263096. No other reduction is imported.
private theorem len (k : ℕ) : (terms k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc]

private theorem extend {k l : ℕ} (h : k ≤ l) :
    ∃ t, (terms l).reverse = (terms k).reverse ++ t := by
  induction l, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ l _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t ++ [OMA.S_oeis_a357943.next (terms l)], by
      rw [terms, List.reverse_cons, ht, List.append_assoc]⟩

private theorem stable {k l j : ℕ} (h : k ≤ l) (hj : j < k + 3) :
    (terms l).reverse.getD j 0 = (terms k).reverse.getD j 0 := by
  obtain ⟨t, ht⟩ := extend h
  rw [ht, List.getD_append _ _ _ _ (by simpa [len] using hj)]

private theorem entry {k j : ℕ} (hj : j < k + 3) :
    (terms k).reverse.getD j 0 = a j := by
  unfold a
  rcases le_total k j with h|h
  · exact (stable h hj).symm
  · exact stable h (by omega)

private theorem step_value (k : ℕ) :
    a (k + 3) = OMA.S_oeis_a357943.next (terms k) := by
  rw [← entry (k := k+1) (by omega), terms, List.reverse_cons,
    List.getD_append_right _ _ _ _ (by simp [len])]
  simp [len]

/-- Conditional quantitative conclusion, excluding the initialization. -/
theorem many (h₁ : H1) (h₂ : H2) (b m : ℕ) (hb : 1 ≤ b)
    (hm : m ∈ Ico (b^2) ((b+1)^2)) :
    b^2 ≤ ((range (8*(b+2)^4 - 2)).filter (fun k => a (k+3) = m)).card := by
  let c : ℕ → ℤ := fun v =>
    ((range (8*(b+2)^4 - 2)).filter (fun k => OMA.S_oeis_a357943.next (terms k) = v)).card
  have h := min_frequency (Ico (b^2) ((b+1)^2)) c ((b : ℤ)^2)
    (sq_nonneg _) (h₁ b hb) (h₂ b hb) m hm
  dsimp [c] at h
  simp_rw [step_value]
  exact_mod_cast h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357943.main := by
  intro h₁ h₂ m hm
  have hb : 1 ≤ m.sqrt := Nat.sqrt_pos.mpr hm
  have hc := many h₁ h₂ m.sqrt m hb (mem_Ico.mpr ⟨Nat.sqrt_le' m, Nat.lt_succ_sqrt' m⟩)
  have hp : 0 < m.sqrt ^ 2 := pow_pos hb _
  obtain ⟨k, hk⟩ := card_pos.mp (lt_of_lt_of_le hp hc)
  exact ⟨k+3, (mem_filter.mp hk).2⟩

end OMA.R_oeis_a357943_R2
