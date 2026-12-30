import OMAStatements.S_oeis_a227286

-- Reduction oeis-a227286.R1 of A227286: for k > 7 the least common difference of an arithmetic
-- progression of k primes is the primorial k#.
-- Credit: @djinyus
-- Proved here: in a progression of k primes with difference d > 0, every prime q <= k divides d,
-- unless q = k and the progression starts at k. So k# divides d, except that for a prime k a
-- progression that starts at k only needs (k-1)# to divide d.
-- Left as steps: a progression with difference exactly k# exists (H1), and for a prime k no
-- progression of k primes starts at k with difference j * (k-1)#, 0 < j < k (H2).

namespace OMA.R_oeis_a227286_R1

/-- H1: for every k > 7 some progression of k primes has common difference exactly k#. -/
def H1 : Prop := ∀ k : ℕ, 7 < k → ∃ p : ℕ, ∀ i : ℕ, i < k → (p + i * primorial k).Prime

/-- H2: for a prime k > 7 and 0 < j < k, the progression of length k that starts at k
with common difference j * (k-1)# has a composite term. -/
def H2 : Prop := ∀ k : ℕ, k.Prime → 7 < k → ∀ j : ℕ, 0 < j → j < k →
    ∃ i : ℕ, i < k ∧ ¬ (k + i * (j * primorial (k - 1))).Prime

/-- In a progression of k primes with common difference d > 0, every prime q ≤ k divides d,
unless q = k and the progression starts at k. -/
theorem dvd_or_start (k p d q : ℕ) (hd : 0 < d) (hp : ∀ i : ℕ, i < k → (p + i * d).Prime)
    (hq : q.Prime) (hqk : q ≤ k) : q ∣ d ∨ (q = k ∧ p = k) := by
  by_cases hqd : q ∣ d
  · exact Or.inl hqd
  right
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hk0 : 0 < k := lt_of_lt_of_le hq.pos hqk
  have hp0 : p.Prime := by simpa using hp 0 hk0
  have hd0 : (d : ZMod q) ≠ 0 := fun h => hqd ((ZMod.natCast_eq_zero_iff d q).1 h)
  obtain ⟨i, hiq, hdvd⟩ : ∃ i : ℕ, i < q ∧ q ∣ p + i * d := by
    refine ⟨(-(p : ZMod q) / (d : ZMod q)).val, ZMod.val_lt _, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      div_mul_cancel₀ _ hd0, add_neg_cancel]
  have heq : q = p + i * d :=
    (Nat.prime_dvd_prime_iff_eq hq (hp i (lt_of_lt_of_le hiq hqk))).1 hdvd
  have key : ¬ p < k := by
    intro hpk
    have h := hp p hpk
    have e : p + p * d = p * (1 + d) := by ring
    rw [e] at h
    exact Nat.not_prime_mul hp0.ne_one (by omega) h
  have hpq : p ≤ q := by
    rw [heq]
    exact Nat.le_add_right _ _
  exact ⟨by omega, by omega⟩

/-- If every prime q ≤ n divides d, then n# divides d. -/
theorem primorial_dvd (n d : ℕ) (h : ∀ q : ℕ, q.Prime → q ≤ n → q ∣ d) : primorial n ∣ d := by
  unfold primorial
  refine Finset.prod_primes_dvd d ?_ ?_
  · intro a ha
    exact (Finset.mem_filter.1 ha).2.prime
  · intro a ha
    have ha' := Finset.mem_filter.1 ha
    exact h a ha'.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha'.1))

/-- For a prime k, k# = k * (k-1)#. -/
theorem primorial_prime (k : ℕ) (hk : k.Prime) : primorial k = k * primorial (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by have := hk.pos; omega⟩
  simp only [Nat.add_sub_cancel]
  unfold primorial
  rw [Finset.range_add_one, Finset.filter_insert, if_pos hk, Finset.prod_insert (by simp)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227286.main := by
  intro h1 h2 k hk
  constructor
  · obtain ⟨p, hp⟩ := h1 k hk
    refine ⟨primorial_pos k, p, ?_, hp⟩
    simpa using hp 0 (by omega)
  · rintro d ⟨hd, p, -, hp⟩
    by_contra hlt
    have hlt' : d < primorial k := not_le.1 hlt
    by_cases hall : ∀ q : ℕ, q.Prime → q ≤ k → q ∣ d
    · exact hlt (Nat.le_of_dvd hd (primorial_dvd k d hall))
    · push Not at hall
      obtain ⟨q, hq, hqk, hqd⟩ := hall
      rcases dvd_or_start k p d q hd hp hq hqk with h | ⟨hqk', hpk⟩
      · exact hqd h
      · have hkp : k.Prime := hqk' ▸ hq
        have hlow : ∀ r : ℕ, r.Prime → r ≤ k - 1 → r ∣ d := by
          intro r hr hrk
          rcases dvd_or_start k p d r hd hp hr (by omega) with h | ⟨h, -⟩
          · exact h
          · have := hkp.two_le
            omega
        obtain ⟨j, hj⟩ := primorial_dvd (k - 1) d hlow
        have hj0 : 0 < j := by
          rcases Nat.eq_zero_or_pos j with h0 | h0
          · rw [h0, Nat.mul_zero] at hj
            omega
          · exact h0
        have hjk : j < k := by
          by_contra hge
          have hle : k * primorial (k - 1) ≤ j * primorial (k - 1) :=
            Nat.mul_le_mul_right _ (not_lt.1 hge)
          rw [primorial_prime k hkp, hj, Nat.mul_comm (primorial (k - 1)) j] at hlt'
          exact absurd hlt' (not_lt.2 hle)
        obtain ⟨i, hi, hni⟩ := h2 k hkp hk j hj0 hjk
        apply hni
        have hi' := hp i hi
        rw [hpk, hj, Nat.mul_comm (primorial (k - 1)) j] at hi'
        exact hi'

end OMA.R_oeis_a227286_R1
