import OMAReductions.R_oeis_a360931_R1_H1_R1

-- Reduction oeis-a360931.R1.H1.R1.H2.R1 of step oeis-a360931.R1.H1.R1.H2
-- Credit: @GTXFerrari

-- Credit: @0m0l
-- Credit: @samyycX
-- Source: https://oeis.org/A360931
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d805811075c351ac54664e697a0f4a2d91f47b4e/proofs/oeis-a360931.R1.H1.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d805811075c351ac54664e697a0f4a2d91f47b4e/reductions/oeis-a360931.R2.lean

/-!
Consider a prefix ending in x,y with y even and c = y - 6 still unused.
If every smaller odd number above one has occurred, call this a lag.
When 3 divides x, the greedy choice is at most c and must be even.
The adjacent even terms make every remaining small even number eligible.
The odd numbers below c were already accounted for by the lag itself.

We count lags without restricting x. To bound the exceptional lags, H2
only inspects three odd neighbours of c, along with y, c and x mod 3.
Both estimates remain conjectural. The proof only needs a strict gap
between the two rates.
-/

namespace OMA.R_oeis_a360931_R1_H1_R1_H2_R1

open OMA.S_oeis_a360931 Finset Filter

/-- At least one lag per 80 prefixes on a cofinal sequence of sample sizes. -/
def H1 : Prop := ∀ B : ℕ, ∃ n ≥ B, ∃ S : Finset ℕ, n ≤ 80 * S.card ∧
    ∀ i ∈ S, i < n ∧
      let l := terms i
      let y := l.getD 0 0
      14 ≤ y ∧ Even y ∧ y - 6 ∉ l ∧
        ∀ z : ℕ, 2 ≤ z → z < y - 6 → Odd z → z ∈ l

/-- An upper bound using only membership at offsets 6, 7, 9 and 11. -/
def H2 : Prop := ∃ B : ℕ, ∀ n ≥ B, ∀ T : Finset ℕ,
    (∀ i ∈ T, i < n ∧
      let l := terms i
      let y := l.getD 0 0
      14 ≤ y ∧ Even y ∧ y - 6 ∉ l ∧ ¬ 3 ∣ l.getD 1 0 ∧
        y - 7 ∈ l ∧ y - 9 ∈ l ∧ y - 11 ∈ l) → 96 * T.card ≤ n

/-- Removing an arbitrary finite initial segment still leaves a lag
whose predecessor is divisible by three. -/
lemma frequent (low : H1) (high : H2) (b : ℕ) :
    ∃ i ≥ b, let l := terms i
             let y := l.getD 0 0
             14 ≤ y ∧ Even y ∧ y - 6 ∉ l ∧ 3 ∣ l.getD 1 0 ∧
               ∀ z : ℕ, 2 ≤ z → z < y - 6 → Odd z → z ∈ l := by
  obtain ⟨M, hM⟩ := high
  obtain ⟨n, hn, S, hs, hS⟩ := low (M + 480 * b + 1)
  by_contra h
  let T := S \ range b
  have bound : 96 * T.card ≤ n := by
    apply hM n (by omega)
    intro i hi
    obtain ⟨hiS, hiB⟩ := mem_sdiff.mp hi
    have hib : b ≤ i := le_of_not_gt (fun ht => hiB (mem_range.mpr ht))
    obtain ⟨hin, hy, he, hu, ho⟩ := hS i hiS
    obtain ⟨v, hv⟩ := he
    refine ⟨hin, hy, ⟨v, hv⟩, hu, fun hd => h ⟨i, hib, hy, ⟨v, hv⟩, hu, hd, ho⟩, ?_, ?_, ?_⟩
    · exact ho _ (by omega) (by omega) ⟨v - 4, by omega⟩
    · exact ho _ (by omega) (by omega) ⟨v - 5, by omega⟩
    · exact ho _ (by omega) (by omega) ⟨v - 6, by omega⟩
  have sub : S ⊆ T ∪ range b := by
    intro i hi
    by_cases hb : i ∈ range b
    · exact mem_union_right _ hb
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi, hb⟩)
  have size := (card_le_card sub).trans (card_union_le T (range b))
  rw [card_range] at size
  omega

-- Existence of a fresh term from @0m0l. The remaining list and indexing
-- arguments adapt the orbit construction of @samyycX.
lemma fresh (l : List ℕ) (h : 2 ≤ l.getD 1 0) :
    2 ≤ OMA.S_oeis_a360931.next l ∧ OMA.S_oeis_a360931.next l ∉ l := by
  let t := (l.sum + 2) * l.getD 1 0
  have ht : l.sum + 2 ≤ t := Nat.le_mul_of_pos_right _ (by omega)
  have ex : {m : ℕ | 1 < m ∧ m ∉ l ∧
      1 < Nat.gcd (Int.natAbs ((m : ℤ) - (l.getD 0 0 : ℤ))) (l.getD 1 0)}.Nonempty := by
    refine ⟨l.getD 0 0 + t, by omega, fun hm => ?_, ?_⟩
    · have := List.le_sum_of_mem hm
      omega
    · rw [Nat.cast_add, add_sub_cancel_left, Int.natAbs_natCast,
          Nat.gcd_eq_right (show l.getD 1 0 ∣ t from dvd_mul_left _ _)]
      exact h
  have hs := Nat.sInf_mem ex
  exact ⟨hs.1, hs.2.1⟩

lemma facts :
    Function.Injective (fun i => a (i+1)) ∧
    (∀ i, a (i+1) = (terms i).getD 1 0) ∧
    (∀ i, 2 ≤ (terms i).getD 1 0) ∧
    (∀ m i, m ∈ terms i → ∃ j ≥ 1, a j = m) := by
  let orbit (n : ℕ) : ℕ := (terms n).getD 1 0

  have orbit_next (n : ℕ) : orbit (n + 2) = next (terms n) := rfl

  have orbit_last (n : ℕ) : orbit (n + 1) = (terms n).getD 0 0 := rfl

  have orbit_gt_pair (n : ℕ) : 1 < orbit n ∧ 1 < orbit (n + 1) := by
    induction n with
    | zero => exact (by decide : 1 < 2 ∧ 1 < 3)
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [orbit_next n]
      exact (fresh _ ih.1).1

  have mem_terms (m n : ℕ) : m ∈ terms n ↔ ∃ i ≤ n + 1, orbit i = m := by
    induction n with
    | zero =>
      constructor
      · simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl)
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨0, by decide, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self
    | succ n ih =>
      rw [terms, List.mem_cons, ← orbit_next, ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨n + 2, by omega, rfl⟩
        · exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases he : i = n + 2
        · exact Or.inl (by rw [he])
        · exact Or.inr ⟨i, by omega, rfl⟩

  have orbit_inj : Function.Injective orbit := by
    have hneq {i j : ℕ} (hij : i < j) : orbit i ≠ orbit j := by
      intro heq
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero =>
          have hi : i = 0 := by omega
          subst i
          cases (show (2 : ℕ) = 3 from heq)
        | succ j =>
          have hn := (fresh _ (orbit_gt_pair j).1).2
          exact hn ((mem_terms _ _).mpr ⟨i, by omega, heq.trans (orbit_next j)⟩)
    intro i j heq
    rcases lt_trichotomy i j with h | h | h
    · exact (hneq h heq).elim
    · exact h
    · exact (hneq h heq.symm).elim

  have a_succ (n : ℕ) : a (n + 1) = orbit n := by
    have hlen (i : ℕ) : (terms i).length = i + 2 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [terms, List.length_cons, ih]
    unfold a
    rw [Nat.add_sub_cancel, List.getD_reverse n (by rw [hlen]; omega), hlen]
    rw [show n + 1 + 2 - 1 - n = 2 by omega]
    rfl

  refine ⟨?_, a_succ, fun i => (orbit_gt_pair i).1, ?_⟩
  · intro i j h
    exact orbit_inj ((a_succ i).symm.trans (h.trans (a_succ j)))
  · intro m i hm
    obtain ⟨k, _, hk⟩ := (mem_terms _ _).mp hm
    exact ⟨k + 1, by omega, (a_succ k).trans hk⟩

/-- A single common divisor supplies an upper bound on the greedy choice. -/
lemma offer (l : List ℕ) (hl : 2 ≤ l.getD 1 0) (m : ℕ) (hm : 2 ≤ m)
    (hu : m ∉ l) (p : ℕ) (hp : 1 < p) (hd : p ∣ l.getD 1 0)
    (hdiff : p ∣ Int.natAbs ((m : ℤ) - (l.getD 0 0 : ℤ))) :
    next l ≤ m := by
  apply Nat.sInf_le
  exact ⟨hm, hu, hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega))
    (Nat.dvd_gcd hdiff hd))⟩

/-- A fresh even candidate below every fresh odd forces an even choice.
The difference six gives a certificate of eligibility via the factor three. -/
lemma force_even (l : List ℕ) (hl : 2 ≤ l.getD 1 0)
    (hy : 14 ≤ l.getD 0 0) (he : Even (l.getD 0 0)) (hu : l.getD 0 0 - 6 ∉ l)
    (hd : 3 ∣ l.getD 1 0)
    (ho : ∀ z : ℕ, 2 ≤ z → z < l.getD 0 0 - 6 → Odd z → z ∈ l) :
    Even (next l) := by
  obtain ⟨v, hv⟩ := he
  have top := offer l hl (l.getD 0 0 - 6) (by omega) hu 3 (by decide) hd (by omega)
  obtain ⟨hb, hf⟩ := fresh l hl
  rcases (next l).even_or_odd with good | bad
  · exact good
  · exfalso
    apply hf
    apply ho _ hb _ bad
    obtain ⟨w, hw⟩ := bad
    omega

theorem main : H1 → H2 → OMA.R_oeis_a360931_R1_H1_R1.H2 := by
  intro low high
  obtain ⟨hinj, readback, large, occurred⟩ := facts
  intro m hm
  change 2 ≤ m at hm
  by_contra missing
  have absent (i : ℕ) : m ∉ terms i := fun h => missing (occurred m i h)
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    ((tendsto_atTop.1 hinj.nat_tendsto_atTop) (m + 7))
  obtain ⟨i, hi, hy, he, hu, hd, ho⟩ := frequent low high b
  have far : m + 7 ≤ (terms i).getD 0 0 := by
    have h : m + 7 ≤ a (i+1+1) := hb (i+1) (by omega)
    rw [readback] at h
    exact h
  rcases m.even_or_odd with even | odd
  · have he' := force_even (terms i) (large i) hy he hu hd ho
    have two : 2 ∣ (terms (i+1)).getD 1 0 := even_iff_two_dvd.mp he
    have top := offer (terms (i+1)) (large _) m hm (absent _) 2 (by decide) two (by
      change 2 ∣ Int.natAbs ((m : ℤ) - (next (terms i) : ℤ))
      obtain ⟨v, hv⟩ := he'
      obtain ⟨w, hw⟩ := even
      omega)
    have later : m + 7 ≤ a (i+3+1) := hb (i+3) (by omega)
    rw [readback] at later
    change m + 7 ≤ next (terms (i+1)) at later
    omega
  · exact absent i (ho m hm (by omega) odd)

end OMA.R_oeis_a360931_R1_H1_R1_H2_R1
