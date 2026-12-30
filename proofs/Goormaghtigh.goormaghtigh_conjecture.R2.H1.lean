import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R2

-- Proof of step Goormaghtigh.goormaghtigh_conjecture.R2.H1:
-- Monotonicity and canonical ordering of Goormaghtigh representations, geometric-series
-- Diophantine identities, sharp lower bound 31 ≤ N, parity obstructions, and base congruences.

section

open Goormaghtigh

-- repunits are monotone in both the base and the number of digits
private lemma repunit_mono {a b c d : ℕ} (h : a ≤ b) (h' : c ≤ d) : repunit a c ≤ repunit b d :=
  (Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left h i).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono h'))

-- geometric identity, base congruence, and the two parity facts for one representation
private lemma repunit_facts {N b d : ℕ} (hb : 1 < b) (hd : 2 < d) (e : repunit b d = N) :
    (b - 1) * N + 1 = b ^ d ∧ N ≡ d [MOD (b - 1)] ∧
      (N % 2 = 0 → b % 2 = 1) ∧ (b % 2 = 1 → N % 2 = d % 2) := by
  subst e
  have g : (b - 1) * repunit b d + 1 = b ^ d := by
    have := geom_sum_mul_add (b - 1) d
    rwa [Nat.sub_add_cancel hb.le, mul_comm] at this
  have m : repunit b d ≡ d [MOD (b - 1)] := by
    simpa [repunit] using Nat.ModEq.sum (s := .range d) fun i _ => (Nat.modEq_sub hb.le).pow i
  refine ⟨g, m, fun h => ?_, fun h => m.of_dvd (by omega)⟩
  rw [← Nat.odd_iff, ← Nat.odd_pow_iff (by omega : d ≠ 0), ← g]
  exact ((Nat.even_iff.2 h).mul_left _).add_one

theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R2.H1 := by
  intro N ⟨b₁, b₂, d₁, d₂, hb₁, hb₂, hne, hd₁, hd₂, e₁, e₂⟩
  -- order the two representations so that b₁ < b₂
  wlog hlt : b₁ < b₂ generalizing b₁ b₂ d₁ d₂
  · exact this b₂ b₁ d₂ d₁ hb₂ hb₁ hne.symm hd₂ hd₁ e₂ e₁ (by omega)
  -- the larger base uses fewer digits
  have hd : d₂ < d₁ := by
    by_contra! h
    have : repunit b₁ d₂ < repunit b₂ d₂ :=
      Finset.sum_lt_sum (fun i _ => Nat.pow_le_pow_left hlt.le i) ⟨1, by simp; omega, by simpa⟩
    have := repunit_mono (le_refl b₁) h
    omega
  -- only d₁ = 4, b₁ = 2 gives a value below 31, namely 15, which is no three-digit repunit
  have h31 : 31 ≤ N := by
    obtain h | rfl : 5 ≤ d₁ ∨ d₁ = 4 := by omega
    · exact e₁ ▸ repunit_mono hb₁ h
    obtain rfl : d₂ = 3 := by omega
    obtain h | rfl : 3 ≤ b₁ ∨ b₁ = 2 := by omega
    · have : 40 ≤ N := e₁ ▸ repunit_mono h (le_refl 4)
      omega
    simp [repunit, Finset.sum_range_succ] at e₁ e₂
    obtain rfl | h : b₂ = 3 ∨ 4 ≤ b₂ := by omega
    all_goals nlinarith
  obtain ⟨g₁, m₁, o₁, p₁⟩ := repunit_facts hb₁ hd₁ e₁
  obtain ⟨g₂, m₂, o₂, p₂⟩ := repunit_facts hb₂ hd₂ e₂
  refine ⟨b₁, b₂, d₁, d₂, hb₁, hlt, hd₂, hd, h31, g₁, g₂, fun h => ?_, fun h => ?_, m₁, m₂⟩ <;>
    simp only [Nat.even_iff, Nat.odd_iff] at h ⊢ <;> omega

end
