import OMAReductions.R_oeis_a100571_R1_H1_R1

-- Credit: @vavo

-- Trial division and consecutive prime checks adapted from @jmillertasirio (#380839).
namespace PrimeBlocks

def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => if n < d * d then true else (n % d != 0) && td n f (d + 1)

def pc (n : ℕ) : Bool := decide (2 ≤ n) && td n n 2

theorem td_sound (n : ℕ) : ∀ f d, td n f d = true →
    ∀ m, d ≤ m → m < d + f → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d _ m h1 h2; omega
  | succ f ih =>
    intro d h m hdm hm hmm hdvd
    simp only [td] at h
    split_ifs at h with hlt
    · exact lt_irrefl _ (lt_of_lt_of_le hlt ((Nat.mul_le_mul hdm hdm).trans hmm))
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt'
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 m hlt' (by omega) hmm hdvd

theorem td_complete (n : ℕ) : ∀ f d, (∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) → td n f d = true := by
  intro f
  induction f with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d h
    simp only [td]
    split_ifs with hlt
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨fun h0 => h d le_rfl (not_lt.1 hlt) (Nat.dvd_of_mod_eq_zero h0),
        ih (d + 1) (fun m hm => h m (by omega))⟩

theorem pc_iff (n : ℕ) : pc n = true ↔ Nat.Prime n := by
  unfold pc
  rw [Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨h2, ht⟩
    by_contra hnp
    have hmf := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hle := Nat.minFac_le (by omega : 0 < n)
    rw [pow_two] at hsq
    exact td_sound n n 2 ht n.minFac hmf.two_le (by omega) hsq (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, td_complete n n 2 (fun m hm hmm hdvd => ?_)⟩
    rcases (Nat.dvd_prime hp).1 hdvd with rfl | rfl
    · omega
    · have := hp.two_le
      nlinarith

def gc (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | g + 1 => gc a g + if pc (a + g) then 1 else 0

theorem gc_eq (a : ℕ) : ∀ g, Nat.count (fun k => Nat.Prime (a + k)) g = gc a g := by
  intro g
  induction g with
  | zero => simp [gc]
  | succ g ih =>
    rw [Nat.count_succ, ih, gc]
    have e : (pc (a + g) = true) ↔ Nat.Prime (a + g) := pc_iff _
    by_cases h : Nat.Prime (a + g) <;> simp [h, e]

def ok : List ℕ → Bool
  | [] => true
  | [a] => pc a
  | a :: b :: rest => pc a && decide (a < b) && (gc a (b - a) == 1) && ok (b :: rest)

theorem ok_sound : ∀ (L : List ℕ) (c a : ℕ), ok (a :: L) = true → Nat.count Nat.Prime a = c →
    ∀ i, i < L.length + 1 →
      Nat.count Nat.Prime ((a :: L).getD i 0) = c + i ∧ Nat.Prime ((a :: L).getD i 0) := by
  intro L
  induction L with
  | nil =>
    intro c a hok hc i hi
    simp only [ok] at hok
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact ⟨by simpa using hc, by simpa using (pc_iff a).1 hok⟩
  | cons b rest ih =>
    intro c a hok hc i hi
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨hpa, hab⟩, hg⟩, hrest⟩ := hok
    have hcb : Nat.count Nat.Prime b = c + 1 := by
      have e : b = a + (b - a) := by omega
      rw [e, Nat.count_add, gc_eq, hg, hc]
    cases i with
    | zero => exact ⟨by simpa using hc, by simpa using (pc_iff a).1 hpa⟩
    | succ i =>
      obtain ⟨h1, h2⟩ := ih (c + 1) b hrest hcb i (by simp at hi; omega)
      refine ⟨?_, ?_⟩
      · rw [List.getD_cons_succ, h1]
        ring
      · rw [List.getD_cons_succ]
        exact h2

def LT : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263]

set_option maxRecDepth 8000 in
theorem okL : ok (2 :: LT) = true := by decide +kernel

set_option maxRecDepth 8000 in
theorem lenL : LT.length = 55 := by decide +kernel

theorem nthL (j : ℕ) (hj : j < 56) : Nat.nth Nat.Prime j = (2 :: LT).getD j 0 := by
  have hc0 : Nat.count Nat.Prime 2 = 0 := by
    rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, Nat.count_succ, Nat.count_succ, Nat.count_zero]
    simp [Nat.not_prime_zero, Nat.not_prime_one]
  obtain ⟨h1, h2⟩ := ok_sound LT 0 2 okL hc0 j (by rw [lenL]; omega)
  have := Nat.nth_count h2
  rw [h1, zero_add] at this
  exact this


def total (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => total i n + (2 :: LT).getD (i+n) 0

theorem total_eq (i n : ℕ) (h : i+n ≤ 56) :
    ∑ j ∈ Finset.range n, Nat.nth Nat.Prime (i+j) = total i n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (by omega), nthL _ (by omega), total]

def test (m i : ℕ) : Bool :=
  decide (i + (m-1) ≤ 56) &&
  decide (total i (m-1) + (2 :: LT).getD (i+m-2) 0 < m^3) &&
  pc (m^3 - total i (m-1))

private theorem valid (m i : ℕ) (hm : 2 ≤ m) (h : test m i = true) :
    let s := ∑ j ∈ Finset.range (m-1), Nat.nth Nat.Prime (i+j)
    s + Nat.nth Nat.Prime (i+m-2) < m^3 ∧ (m^3-s).Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨bound, small⟩, prime⟩ := h
  dsimp only
  rw [total_eq _ _ bound, nthL _ (by omega)]
  exact ⟨small, (pc_iff _).mp prime⟩

end PrimeBlocks

open PrimeBlocks in
set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_oeis_a100571_R1_H1_R1.H1 := by
  intro m lo hi even
  have cases : m = 26 ∨ m = 28 ∨ m = 30 ∨ m = 32 ∨ m = 34 ∨ m = 36 ∨ m = 38 ∨ m = 40 ∨ m = 42 ∨ m = 44 ∨ m = 46 ∨ m = 48 ∨ m = 50 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, valid 26 1 (by decide) (by decide +kernel)⟩
  · exact ⟨2, valid 28 2 (by decide) (by decide +kernel)⟩
  · exact ⟨1, valid 30 1 (by decide) (by decide +kernel)⟩
  · exact ⟨4, valid 32 4 (by decide) (by decide +kernel)⟩
  · exact ⟨3, valid 34 3 (by decide) (by decide +kernel)⟩
  · exact ⟨4, valid 36 4 (by decide) (by decide +kernel)⟩
  · exact ⟨1, valid 38 1 (by decide) (by decide +kernel)⟩
  · exact ⟨6, valid 40 6 (by decide) (by decide +kernel)⟩
  · exact ⟨6, valid 42 6 (by decide) (by decide +kernel)⟩
  · exact ⟨12, valid 44 12 (by decide) (by decide +kernel)⟩
  · exact ⟨8, valid 46 8 (by decide) (by decide +kernel)⟩
  · exact ⟨5, valid 48 5 (by decide) (by decide +kernel)⟩
  · exact ⟨7, valid 50 7 (by decide) (by decide +kernel)⟩
