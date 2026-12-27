import FormalConjectures.ErdosProblems.«470»

/-
# Small-excess criteria: a narrowed witness search for Erdős Problem 470.i

`erdos_470.parts.i` asks for an odd weird number.  Writing the excess
`E = σ(n) - 2n`, `n` is weird iff `E > 0` and `E` is not a subset sum of
the proper divisors (`weird_iff_exists_excess`).  For odd `n` this gives
elementary sufficient criteria at small excess, all proved below:
`E = 2`; `E = 4` with `3 ∤ n`; `E = 6` with `5 ∤ n`;
`E = 8` with `7 ∤ n` and not both `3 ∣ n` and `5 ∣ n`.

- `H1`: those criteria (proved in-file, so this step is attainable).
- `H2`: an odd `n` meeting one of them, stated via the proper-divisor sum
  (`∑ d ∈ n.properDivisors, d = n + E` is `σ(n) = 2n + E` for `n > 0`).
-/

namespace OMA.R_Erdos470_erdos_470_parts_i_R7

open Finset Nat


/-- Excess characterization: `n` is weird iff the proper divisors sum to
`n + E` for some `E > 0` that is not a subset sum of the proper divisors.
(Pseudoperfectness is complementation: a subset summing to `n` exists iff
the complementary subset sums to `E`.) -/
theorem weird_iff_exists_excess {n : ℕ} (hn : 0 < n) :
    n.Weird ↔ ∃ E : ℕ, 0 < E ∧
      (∑ d ∈ n.properDivisors, d) = n + E ∧
      ∀ s ⊆ n.properDivisors, (∑ d ∈ s, d) ≠ E := by
  constructor
  · rintro ⟨hab, hnp⟩
    refine ⟨(∑ d ∈ n.properDivisors, d) - n, by
      unfold Nat.Abundant at hab; omega, by
      unfold Nat.Abundant at hab; omega, ?_⟩
    intro s hs hsum
    apply hnp
    refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
    have h := Finset.sum_sdiff hs (f := fun d => d)
    unfold Nat.Abundant at hab
    omega
  · rintro ⟨E, hE, hsum, hno⟩
    constructor
    · unfold Nat.Abundant; omega
    · rintro ⟨-, s, hs, hsumn⟩
      apply hno (n.properDivisors \ s) Finset.sdiff_subset
      have h := Finset.sum_sdiff hs (f := fun d => d)
      omega

/-- An odd `n` whose proper divisors sum to `n + 2` (i.e. `σ(n) = 2n + 2`)
is weird: a subset of odd proper divisors cannot sum to `2`. -/
theorem weird_of_odd_excess_two {n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (hsum : (∑ d ∈ n.properDivisors, d) = n + 2) : n.Weird ∧ Odd n := by
  refine ⟨(weird_iff_exists_excess hn).2 ⟨2, by norm_num, hsum, ?_⟩, hodd⟩
  intro s hs h2
  have hsub : s ⊆ {1} := by
    intro d hd
    have hdvd : d ∣ n := (Nat.mem_properDivisors.1 (hs hd)).1
    have hdpos : 0 < d := Nat.pos_of_mem_properDivisors (hs hd)
    have hdle : d ≤ 2 := by
      calc d ≤ ∑ x ∈ s, x := Finset.single_le_sum (fun x _ => Nat.zero_le x) hd
      _ = 2 := h2
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat hdvd
    simp only [Finset.mem_singleton]
    omega
  have : (∑ d ∈ s, d) ≤ 1 := by
    calc (∑ d ∈ s, d) ≤ ∑ d ∈ ({1} : Finset ℕ), d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le x)
    _ = 1 := by simp
  omega

/-- An odd `n` not divisible by `3` whose proper divisors sum to `n + 4`
(i.e. `σ(n) = 2n + 4`) is weird: the only subset of odd positives summing
to `4` is `{1, 3}`, forcing `3 ∣ n`. -/
theorem weird_of_odd_excess_four {n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (h3 : ¬ 3 ∣ n)
    (hsum : (∑ d ∈ n.properDivisors, d) = n + 4) : n.Weird ∧ Odd n := by
  refine ⟨(weird_iff_exists_excess hn).2 ⟨4, by norm_num, hsum, ?_⟩, hodd⟩
  intro s hs h4
  have hsub : s ⊆ {1, 3} := by
    intro d hd
    have hdvd : d ∣ n := (Nat.mem_properDivisors.1 (hs hd)).1
    have hdpos : 0 < d := Nat.pos_of_mem_properDivisors (hs hd)
    have hdle : d ≤ 4 := by
      calc d ≤ ∑ x ∈ s, x := Finset.single_le_sum (fun x _ => Nat.zero_le x) hd
      _ = 4 := h4
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat hdvd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  by_cases h3s : 3 ∈ s
  · exact h3 ((Nat.mem_properDivisors.1 (hs h3s)).1)
  · have hsub1 : s ⊆ {1} := by
      intro d hd
      have := hsub hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl
      · rfl
      · exact absurd hd h3s
    have hle : (∑ d ∈ s, d) ≤ 1 := by
      calc (∑ d ∈ s, d) ≤ ∑ d ∈ ({1} : Finset ℕ), d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun x _ _ => Nat.zero_le x)
      _ = 1 := by simp
    omega

/-- Odd `n` not divisible by `5`, excess `6`: weird
(only subset of odd positives summing to `6` is `{1, 5}`). -/
theorem weird_of_odd_excess_six {n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (h5 : ¬ 5 ∣ n)
    (hsum : (∑ d ∈ n.properDivisors, d) = n + 6) : n.Weird ∧ Odd n := by
  refine ⟨(weird_iff_exists_excess hn).2 ⟨6, by norm_num, hsum, ?_⟩, hodd⟩
  intro s hs h6
  have hsub : s ⊆ {1, 3, 5} := by
    intro d hd
    have hdvd : d ∣ n := (Nat.mem_properDivisors.1 (hs hd)).1
    have hdpos : 0 < d := Nat.pos_of_mem_properDivisors (hs hd)
    have hdle : d ≤ 6 := by
      calc d ≤ ∑ x ∈ s, x := Finset.single_le_sum (fun x _ => Nat.zero_le x) hd
      _ = 6 := h6
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat hdvd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  by_cases h5s : 5 ∈ s
  · exact h5 ((Nat.mem_properDivisors.1 (hs h5s)).1)
  · have hsub1 : s ⊆ {1, 3} := by
      intro d hd
      have := hsub hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hd h5s
    have hle : (∑ d ∈ s, d) ≤ 4 := by
      calc (∑ d ∈ s, d) ≤ ∑ d ∈ ({1, 3} : Finset ℕ), d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun x _ _ => Nat.zero_le x)
      _ = 4 := by simp
    omega

/-- Odd `n`, excess `8`, `7 ∤ n` and not both `3 ∣ n` and `5 ∣ n`: weird
(subsets of odd positives summing to `8` are `{1, 7}` and `{3, 5}`). -/
theorem weird_of_odd_excess_eight {n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (h7 : ¬ 7 ∣ n) (h35 : ¬ (3 ∣ n ∧ 5 ∣ n))
    (hsum : (∑ d ∈ n.properDivisors, d) = n + 8) : n.Weird ∧ Odd n := by
  refine ⟨(weird_iff_exists_excess hn).2 ⟨8, by norm_num, hsum, ?_⟩, hodd⟩
  intro s hs h8
  have hsub : s ⊆ {1, 3, 5, 7} := by
    intro d hd
    have hdvd : d ∣ n := (Nat.mem_properDivisors.1 (hs hd)).1
    have hdpos : 0 < d := Nat.pos_of_mem_properDivisors (hs hd)
    have hdle : d ≤ 8 := by
      calc d ≤ ∑ x ∈ s, x := Finset.single_le_sum (fun x _ => Nat.zero_le x) hd
      _ = 8 := h8
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat hdvd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  by_cases h7s : 7 ∈ s
  · exact h7 ((Nat.mem_properDivisors.1 (hs h7s)).1)
  by_cases h3s : 3 ∈ s
  · by_cases h5s : 5 ∈ s
    · exact h35 ⟨(Nat.mem_properDivisors.1 (hs h3s)).1,
        (Nat.mem_properDivisors.1 (hs h5s)).1⟩
    · have hsub1 : s ⊆ {1, 3} := by
        intro d hd
        have := hsub hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hd h5s
        · exact absurd hd h7s
      have hle : (∑ d ∈ s, d) ≤ 4 := by
        calc (∑ d ∈ s, d) ≤ ∑ d ∈ ({1, 3} : Finset ℕ), d :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun x _ _ => Nat.zero_le x)
        _ = 4 := by simp
      omega
  · have hsub1 : s ⊆ {1, 5} := by
      intro d hd
      have := hsub hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hd h3s
      · exact Or.inr rfl
      · exact absurd hd h7s
    have hle : (∑ d ∈ s, d) ≤ 6 := by
      calc (∑ d ∈ s, d) ≤ ∑ d ∈ ({1, 5} : Finset ℕ), d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun x _ _ => Nat.zero_le x)
      _ = 6 := by simp
    omega


def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n →
    ((∑ d ∈ n.properDivisors, d) = n + 2 ∨
     ((∑ d ∈ n.properDivisors, d) = n + 4 ∧ ¬ 3 ∣ n) ∨
     ((∑ d ∈ n.properDivisors, d) = n + 6 ∧ ¬ 5 ∣ n) ∨
     ((∑ d ∈ n.properDivisors, d) = n + 8 ∧ ¬ 7 ∣ n ∧ ¬ (3 ∣ n ∧ 5 ∣ n))) →
    n.Weird ∧ Odd n

def H2 : Prop :=
  ∃ n : ℕ, 0 < n ∧ Odd n ∧
    ((∑ d ∈ n.properDivisors, d) = n + 2 ∨
     ((∑ d ∈ n.properDivisors, d) = n + 4 ∧ ¬ 3 ∣ n) ∨
     ((∑ d ∈ n.properDivisors, d) = n + 6 ∧ ¬ 5 ∣ n) ∨
     ((∑ d ∈ n.properDivisors, d) = n + 8 ∧ ¬ 7 ∣ n ∧ ¬ (3 ∣ n ∧ 5 ∣ n)))

theorem h1_proved : H1 := by
  intro n hn hodd h
  rcases h with h | ⟨h, h3⟩ | ⟨h, h5⟩ | ⟨h, h7, h35⟩
  · exact weird_of_odd_excess_two hn hodd h
  · exact weird_of_odd_excess_four hn hodd h3 h
  · exact weird_of_odd_excess_six hn hodd h5 h
  · exact weird_of_odd_excess_eight hn hodd h7 h35 h

theorem main : H1 → H2 → type_of% @Erdos470.erdos_470.parts.i := by
  intro h1 ⟨n, hn, hodd, h⟩
  exact ⟨n, h1 n hn hodd h⟩

end OMA.R_Erdos470_erdos_470_parts_i_R7
