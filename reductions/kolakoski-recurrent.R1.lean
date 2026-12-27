import OMAStatements.S_kolakoski_recurrent

-- Credit: @winsid96
-- Source: https://arxiv.org/abs/2611.06878 (question 1)
-- Related: https://arxiv.org/abs/2002.08306 (Della Corte, regular prefixes)

/- A shortest prefix with no positive return would lose its last letter
to give a prefix of length n. All positive copies of that shorter prefix
would have the same next letter, different from the one at the origin.
Its last two letters must differ, since no run has length three.

In both cases below it suffices to find an even return of only the
first n - floor(n/4) letters. At an even index the run symbols have
the original phase, so expanding the copy through the run boundaries
recovers at least n + 1 letters. No bound on the return time is needed. -/

namespace OMA.R_kolakoski_recurrent_R1

open OMA.S_kolakoski_recurrent

/-- The parity question for prefixes ending in 12. -/
def H1 : Prop :=
  ∀ K : ℕ → ℕ, IsKolakoski K → ∀ n : ℕ, 2 ≤ n → K (n-2) = 1 → K (n-1) = 2 →
    (∃ p > 0, ∀ t < n, K (p+t) = K t) →
    (∃ d : ℕ, ∀ p > 0, (∀ t < n, K (p+t) = K t) → K (p+n) = d) →
    ∃ q > 0, q % 2 = 0 ∧ ∀ t < n - n/4, K (q+t) = K t

/-- The parity question for prefixes ending in 21. -/
def H2 : Prop :=
  ∀ K : ℕ → ℕ, IsKolakoski K → ∀ n : ℕ, 2 ≤ n → K (n-2) = 2 → K (n-1) = 1 →
    (∃ p > 0, ∀ t < n, K (p+t) = K t) →
    (∃ d : ℕ, ∀ p > 0, (∀ t < n, K (p+t) = K t) → K (p+n) = d) →
    ∃ q > 0, q % 2 = 0 ∧ ∀ t < n - n/4, K (q+t) = K t

/-- Expanding equal blocks from indices of the same parity preserves
both their total length and every symbol of the expanded blocks. -/
lemma lift_prefix {K s : ℕ → ℕ} (h0 : s 0 = 0)
    (hs : ∀ j, s (j+1) = s j + K j)
    (hr : ∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2)
    {p m : ℕ} (hp : p % 2 = 0) (h : ∀ t < m, K (p+t) = K t) :
    s (p+m) = s p + s m ∧ ∀ i < s m, K (s p+i) = K i := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    obtain ⟨len, eq⟩ := ih (fun t ht => h t (by omega))
    have last := h m (by omega)
    have next : s (p+m+1) = s p + s (m+1) := by
      rw [hs, len, last, hs, Nat.add_assoc]
    refine ⟨next, fun i hi => ?_⟩
    by_cases small : i < s m
    · exact eq i small
    rw [hr (p+m) (s p+i) (by omega) (by omega), hr m i (by omega) hi,
      show (p+m) % 2 = m % 2 by omega]

theorem main : H1 → H2 → type_of% @OMA.S_kolakoski_recurrent.main := by
  intro h12 h21 K hK
  obtain ⟨values, first, s, h0, hs, hr⟩ := hK
  have hk : IsKolakoski K := ⟨values, first, s, h0, hs, hr⟩
  have inc (j : ℕ) : s j < s (j+1) := by
    have := values j
    rw [hs]
    omega
  have cover (i : ℕ) : ∃ j, s j ≤ i ∧ i < s (j+1) := by
    induction i with
    | zero => exact ⟨0, h0.le, by have := inc 0; omega⟩
    | succ i ih =>
      obtain ⟨j, lo, hi⟩ := ih
      by_cases h : i+1 < s (j+1)
      · exact ⟨j, by omega, h⟩
      · exact ⟨j+1, by omega, by have := inc (j+1); omega⟩
  have triple (i : ℕ) : K i ≠ K (i+1) ∨ K (i+1) ≠ K (i+2) := by
    obtain ⟨j, lo, hi⟩ := cover i
    have change : K i ≠ K (s (j+1)) := by
      rw [hr j i lo hi, hr (j+1) _ le_rfl (inc _)]
      split_ifs <;> omega
    have := hs j
    have := values j
    rcases (show s (j+1) = i+1 ∨ s (j+1) = i+2 by omega) with e | e <;>
      rw [e] at change <;> omega
  have s1 : s 1 = 1 := by rw [hs 0, h0, first]
  have k1 : K 1 = 2 := hr 1 1 s1.le (by have := inc 1; omega)
  have s2 : s 2 = 3 := by rw [hs 1, s1, k1]
  have k2 : K 2 = 2 := hr 1 2 (by omega) (show 2 < s 2 by omega)
  have s3 : s 3 = 5 := by rw [hs 2, s2, k2]
  -- Every three letters contribute at least four. The initial 122
  -- gives strict inequality, including when m is divisible by three.
  have growth (m : ℕ) (hm : 2 ≤ m) : 4*m < 3*s m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have : s 3 < s 4 := inc 3
      by_cases h : m < 5
      · interval_cases m <;> omega
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
      rw [Nat.add_comm 3 j]
      have base := ih j (by omega) (by omega)
      have := triple j
      have := values j
      have := values (j+1)
      have := values (j+2)
      rw [hs (j+2), hs (j+1), hs j]
      omega
  -- A single noninitial copy of each prefix suffices.
  have positive (n : ℕ) : ∃ p > 0, ∀ t < n, K (p+t) = K t := by
    induction n with
    | zero => exact ⟨1, by decide, fun t ht => by omega⟩
    | succ n ih =>
      by_cases small : n < 2
      · refine ⟨4, by decide, fun t ht => ?_⟩
        rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
        · exact (hr 2 4 (by omega) (show 4 < s 3 by omega)).trans first.symm
        · exact (hr 3 5 s3.le (by have := inc 3; omega)).trans k1.symm
      by_contra missing
      have wrong (a : ℕ) (ha : a > 0) (h : ∀ t < n, K (a+t) = K t) :
          K (a+n) ≠ K n := by
        intro eq
        apply missing
        refine ⟨a, ha, fun t ht => ?_⟩
        rcases (show t < n ∨ t = n by omega) with lt | rfl
        · exact h t lt
        · exact eq
      obtain ⟨p, hp, matchp⟩ := ih
      have forced : ∃ d : ℕ, ∀ a > 0, (∀ t < n, K (a+t) = K t) → K (a+n) = d := by
        refine ⟨3 - K n, fun a ha h => ?_⟩
        have := wrong a ha h
        have := values (a+n)
        have := values n
        omega
      have mixed : K (n-2) ≠ K (n-1) := by
        have orig := triple (n-2)
        have copy := triple (p+(n-2))
        rw [show n-2+1 = n-1 by omega, show n-2+2 = n by omega] at orig
        rw [show p+(n-2)+1 = p+(n-1) by omega, show p+(n-2)+2 = p+n by omega,
            matchp _ (by omega : n-2 < n), matchp _ (by omega : n-1 < n)] at copy
        have := wrong p hp matchp
        have := values (n-1)
        have := values n
        have := values (p+n)
        omega
      have evenCopy : ∃ q > 0, q % 2 = 0 ∧ ∀ t < n - n/4, K (q+t) = K t := by
        have := values (n-1)
        rcases values (n-2) with one | two
        · exact h12 K hk n (by omega) one (by omega) ⟨p, hp, matchp⟩ forced
        · exact h21 K hk n (by omega) two (by omega) ⟨p, hp, matchp⟩ forced
      obtain ⟨q, hq, parity, matchq⟩ := evenCopy
      have longer := (lift_prefix h0 hs hr parity matchq).2
      have := growth (n - n/4) (by omega)
      have pos : 0 < s q := by
        have := strictMono_nat_of_lt_succ inc hq
        omega
      exact missing ⟨s q, pos, fun t ht => longer t (by omega)⟩
  -- Compose positive shifts to place a copy beyond any requested cutoff.
  have far (N n : ℕ) : ∃ p ≥ N, ∀ t < n, K (p+t) = K t := by
    induction N generalizing n with
    | zero => exact ⟨0, le_rfl, by simp⟩
    | succ N ih =>
      obtain ⟨p, hp, matchp⟩ := ih n
      obtain ⟨q, hq, matchq⟩ := positive (p+n)
      refine ⟨q+p, by omega, fun t ht => ?_⟩
      rw [Nat.add_assoc, matchq _ (by omega), matchp _ ht]
  intro i n N
  obtain ⟨p, hp, copy⟩ := far N (i+n)
  exact ⟨p+i, by omega, fun t ht => by rw [Nat.add_assoc, copy _ (by omega)]⟩

end OMA.R_kolakoski_recurrent_R1
