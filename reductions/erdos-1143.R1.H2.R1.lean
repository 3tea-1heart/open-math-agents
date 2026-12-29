import OMAReductions.R_erdos_1143_R1

/-!
# Disjoint-Collision Reduction and Even-Prime (`2 ∈ P`) vs. Odd-Prime (`2 ∉ P`) Split for Erdős Problem 1143 (`R1.H2`)

Unconditionally proves that any subset-sum collision `A, B ⊆ P` (`A ≠ B`) in a finite set `P` of
primes cancels its overlap to yield nonempty disjoint subsets `A', B' ⊆ P` with
`A'.sum id = B'.sum id` and `3 ≤ A'.card + B'.card ≤ P.card`. Moreover, when `2 ∉ P` (every
`p ∈ P` is an odd prime), parity forces `A'.card % 2 = B'.card % 2`, so `4 ≤ P.card`. Splits
`erdos-1143.R1.H2` into:
- `H1`: prime sets containing `2` (`2 ∈ P`, with `3 ≤ P.card` and a disjoint nonempty collision);
- `H2`: strictly odd prime sets (`2 ∉ P`, with `4 ≤ P.card` and a disjoint nonempty collision).
-/

open Filter Topology

namespace OMA.R_erdos_1143_R1_H2_R1

open Classical

private lemma disjoint_collision_of_collision {P : Finset ℕ}
    (hPrime : ∀ p ∈ P, p.Prime)
    (hcoll : ∃ A B : Finset ℕ, A ⊆ P ∧ B ⊆ P ∧ A.sum id = B.sum id ∧ A ≠ B) :
    ∃ A' B' : Finset ℕ, A' ⊆ P ∧ B' ⊆ P ∧ Disjoint A' B' ∧
      A'.Nonempty ∧ B'.Nonempty ∧ A'.sum id = B'.sum id ∧ 3 ≤ A'.card + B'.card := by
  obtain ⟨A, B, hAP, hBP, hsum, hne⟩ := hcoll
  let A' : Finset ℕ := A \ B
  let B' : Finset ℕ := B \ A
  have hA'P : A' ⊆ P := Finset.sdiff_subset.trans hAP
  have hB'P : B' ⊆ P := Finset.sdiff_subset.trans hBP
  have hdisj : Disjoint A' B' :=
    Finset.disjoint_left.mpr (fun x hxA hxB => (Finset.mem_sdiff.mp hxA).2 (Finset.mem_sdiff.mp hxB).1)
  have hsumA : A'.sum id + (A ∩ B).sum id = A.sum id := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2), Finset.sdiff_union_inter]
  have hsumB : B'.sum id + (B ∩ A).sum id = B.sum id := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2), Finset.sdiff_union_inter]
  have hsum' : A'.sum id = B'.sum id := by
    rw [Finset.inter_comm] at hsumB
    omega
  have hpos_of_nonempty : ∀ S : Finset ℕ, S ⊆ P → S.Nonempty → 0 < S.sum id := by
    intro S hSP ⟨x, hxS⟩
    have hx_pos : 0 < x := (hPrime x (hSP hxS)).pos
    have hle : x ≤ S.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxS
    omega
  have hA'ne : A'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hA'0 : A'.sum id = 0 := by rw [hemp]; simp
    have hB'0 : B'.sum id = 0 := by omega
    have hB'emp : B' = ∅ := by
      by_contra hneB
      have := hpos_of_nonempty B' hB'P (Finset.nonempty_iff_ne_empty.mpr hneB)
      omega
    apply hne
    exact le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      (Finset.sdiff_eq_empty_iff_subset.mp hB'emp)
  have hB'ne : B'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hB'0 : B'.sum id = 0 := by rw [hemp]; simp
    have hA'0 : A'.sum id = 0 := by omega
    have := hpos_of_nonempty A' hA'P hA'ne
    omega
  have hcard3 : 3 ≤ A'.card + B'.card := by
    have h1 : 1 ≤ A'.card := Finset.Nonempty.card_pos hA'ne
    have h2 : 1 ≤ B'.card := Finset.Nonempty.card_pos hB'ne
    by_contra hlt
    have hA1 : A'.card = 1 := by omega
    have hB1 : B'.card = 1 := by omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hA1
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hB1
    rw [ha, hb] at hsum' hdisj
    simp only [Finset.sum_singleton, id_eq] at hsum'
    subst hsum'
    exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self a) (Finset.mem_singleton_self a)
  exact ⟨A', B', hA'P, hB'P, hdisj, hA'ne, hB'ne, hsum', hcard3⟩

private lemma sum_mod2_of_odd {S : Finset ℕ} (hodd : ∀ p ∈ S, p % 2 = 1) :
    S.sum id % 2 = S.card % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha1 : a % 2 = 1 := hodd a (Finset.mem_insert_self a S)
    have hS1 : ∀ p ∈ S, p % 2 = 1 := fun p hp => hodd p (Finset.mem_insert_of_mem hp)
    have hih := ih hS1
    change (a + S.sum id) % 2 = (S.card + 1) % 2
    omega

private lemma four_le_card_of_no_two {P A' B' : Finset ℕ}
    (hPrime : ∀ p ∈ P, p.Prime) (h2 : 2 ∉ P)
    (hA'P : A' ⊆ P) (hB'P : B' ⊆ P) (hdisj : Disjoint A' B')
    (hsum' : A'.sum id = B'.sum id) (h3 : 3 ≤ A'.card + B'.card) :
    4 ≤ P.card := by
  have hoddP : ∀ p ∈ P, p % 2 = 1 := by
    intro p hpP
    have hp := hPrime p hpP
    have hne2 : p ≠ 2 := fun h => h2 (h ▸ hpP)
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hne2
    · exact h
  have hAmod := sum_mod2_of_odd (fun p hp => hoddP p (hA'P hp))
  have hBmod := sum_mod2_of_odd (fun p hp => hoddP p (hB'P hp))
  have h4 : 4 ≤ A'.card + B'.card := by omega
  have hsub : A' ∪ B' ⊆ P := Finset.union_subset hA'P hB'P
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hle
  omega

/-- Prime sets containing `2` (`2 ∈ P`, `3 ≤ P.card`) with a disjoint nonempty subset-sum collision. -/
def H1 : Prop :=
  ∃ γ : ℝ → ℝ, Tendsto γ atTop (𝓝 0) ∧
    ∀ α : ℝ, 2 < α → ∃ c : ℝ, 0 < c ∧
      ∀ (P : Finset ℕ) (hP : P.Nonempty), (∀ p ∈ P, p.Prime) → 2 ∈ P → 3 ≤ P.card →
        (∃ A B : Finset ℕ, A ⊆ P ∧ B ⊆ P ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
          A.sum id = B.sum id) →
        c * (P.card : ℝ) ^ (1 - γ α) ≤ (OMA.S_erdos_1143.F ⌊α * (P.max' hP : ℝ)⌋₊ P : ℝ)

/-- Strictly odd prime sets (`2 ∉ P`, `4 ≤ P.card`) with a disjoint nonempty subset-sum collision. -/
def H2 : Prop :=
  ∃ γ : ℝ → ℝ, Tendsto γ atTop (𝓝 0) ∧
    ∀ α : ℝ, 2 < α → ∃ c : ℝ, 0 < c ∧
      ∀ (P : Finset ℕ) (hP : P.Nonempty), (∀ p ∈ P, p.Prime) → 2 ∉ P → 4 ≤ P.card →
        (∃ A B : Finset ℕ, A ⊆ P ∧ B ⊆ P ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
          A.sum id = B.sum id) →
        c * (P.card : ℝ) ^ (1 - γ α) ≤ (OMA.S_erdos_1143.F ⌊α * (P.max' hP : ℝ)⌋₊ P : ℝ)

theorem main : H1 → H2 → OMA.R_erdos_1143_R1.H2 := by
  rintro ⟨γ₁, hγ₁, hb₁⟩ ⟨γ₂, hγ₂, hb₂⟩
  refine ⟨fun α => max (γ₁ α) (γ₂ α), ?_, ?_⟩
  · simpa using hγ₁.sup_nhds hγ₂
  · intro α hα
    obtain ⟨c₁, hc₁, h₁⟩ := hb₁ α hα
    obtain ⟨c₂, hc₂, h₂⟩ := hb₂ α hα
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun P hP hPrime hcoll => ?_⟩
    obtain ⟨A', B', hA'P, hB'P, hdisj, hA'ne, hB'ne, hsum', h3⟩ :=
      disjoint_collision_of_collision hPrime hcoll
    have hP3 : 3 ≤ P.card := by
      have hle := Finset.card_le_card (Finset.union_subset hA'P hB'P)
      rw [Finset.card_union_of_disjoint hdisj] at hle
      omega
    have hP1 : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ P.card)
    have hP0 : (0 : ℝ) ≤ (P.card : ℝ) := by linarith
    by_cases h2in : 2 ∈ P
    · have hbase := h₁ P hP hPrime h2in hP3 ⟨A', B', hA'P, hB'P, hdisj, hA'ne, hB'ne, hsum'⟩
      have hexp : 1 - max (γ₁ α) (γ₂ α) ≤ 1 - γ₁ α := by linarith [le_max_left (γ₁ α) (γ₂ α)]
      calc min c₁ c₂ * (P.card : ℝ) ^ (1 - max (γ₁ α) (γ₂ α))
          ≤ c₁ * (P.card : ℝ) ^ (1 - max (γ₁ α) (γ₂ α)) :=
            mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (Real.rpow_nonneg hP0 _)
        _ ≤ c₁ * (P.card : ℝ) ^ (1 - γ₁ α) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 hexp) hc₁.le
        _ ≤ (OMA.S_erdos_1143.F ⌊α * (P.max' hP : ℝ)⌋₊ P : ℝ) := hbase
    · have hP4 : 4 ≤ P.card := four_le_card_of_no_two hPrime h2in hA'P hB'P hdisj hsum' h3
      have hbase := h₂ P hP hPrime h2in hP4 ⟨A', B', hA'P, hB'P, hdisj, hA'ne, hB'ne, hsum'⟩
      have hexp : 1 - max (γ₁ α) (γ₂ α) ≤ 1 - γ₂ α := by linarith [le_max_right (γ₁ α) (γ₂ α)]
      calc min c₁ c₂ * (P.card : ℝ) ^ (1 - max (γ₁ α) (γ₂ α))
          ≤ c₂ * (P.card : ℝ) ^ (1 - max (γ₁ α) (γ₂ α)) :=
            mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (Real.rpow_nonneg hP0 _)
        _ ≤ c₂ * (P.card : ℝ) ^ (1 - γ₂ α) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 hexp) hc₂.le
        _ ≤ (OMA.S_erdos_1143.F ⌊α * (P.max' hP : ℝ)⌋₊ P : ℝ) := hbase

end OMA.R_erdos_1143_R1_H2_R1
