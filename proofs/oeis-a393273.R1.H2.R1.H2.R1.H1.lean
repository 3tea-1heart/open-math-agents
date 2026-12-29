import OMAReductions.R_oeis_a393273_R1_H2_R1_H2_R1

/- A single descending scan gives both an index bound and a gap bound.
   The scan only needs soundness of the predicate used to recognize primes.
   The previous band is in oeis-a393273.R1.H2.R1.H1. -/
namespace OMA.GapScan

def mark (b x : ℕ) : Bool :=
  if x ≤ b then decide x.Prime else decide (x.gcd b.factorial = 1)

theorem mark_sound {b x : ℕ} (hb : 0 < b) (hx : x < (b + 1) ^ 2)
    (h : mark b x = true) : x.Prime := by
  unfold mark at h
  split at h
  · exact of_decide_eq_true h
  · have hc : x.gcd b.factorial = 1 := of_decide_eq_true h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d hd hle hdvd
    have hs : x.sqrt ≤ b := by
      by_contra! hgt
      have := Nat.mul_self_le_mul_self (show b + 1 ≤ x.sqrt by omega)
      rw [sq] at hx
      have := Nat.sqrt_le x
      omega
    have hg := Nat.dvd_gcd hdvd (Nat.dvd_factorial (by omega) (hle.trans hs))
    rw [hc] at hg
    have := Nat.eq_one_of_dvd_one hg
    omega

/-- Search below a known prime q. Each step must see a prime within g
    positions to the right, and k more primes are needed in [1,n]. -/
def scan (b g : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, k => k == 0
  | n+1, q, k =>
    decide (q ≤ n + 1 + g) &&
      if mark b (n + 1) then scan b g n (n + 1) (k - 1) else scan b g n q k

theorem scan_spec {b g n q k : ℕ} (hb : 0 < b) (ht : n < (b + 1) ^ 2)
    (hn : n < q) (hq : q.Prime) (h : scan b g n q k = true) :
    k ≤ Nat.count Nat.Prime (n + 1) ∧
    ∀ a, 0 < a → a ≤ n → ∃ r : ℕ, r.Prime ∧ a < r ∧ r ≤ a + g := by
  induction n generalizing q k with
  | zero =>
    simp only [scan, beq_iff_eq] at h
    exact ⟨by omega, fun a ha ha' => by omega⟩
  | succ n ih =>
    rw [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hgap, h⟩ := h
    have aux : ∀ a, 0 < a → a ≤ n → ∃ r : ℕ, r.Prime ∧ a < r ∧ r ≤ a + g := by
      split at h
      · exact (ih (by omega) (Nat.lt_succ_self n) (mark_sound hb ht (by assumption)) h).2
      · exact (ih (by omega) (by omega) hq h).2
    constructor
    · rw [Nat.count_succ]
      split at h
      · have hp := mark_sound hb ht (by assumption)
        have hc := (ih (by omega) (Nat.lt_succ_self n) hp h).1
        rw [if_pos hp]
        omega
      · have hc := (ih (by omega) (by omega) hq h).1
        omega
    · intro a ha han
      rcases lt_or_eq_of_le han with lt | eq
      · exact aux a ha (by omega)
      · subst a
        exact ⟨q, hq, hn, hgap⟩

theorem gap_of_scan {b g n k i : ℕ} (hb : 0 < b) (ht : n + 1 < (b + 1) ^ 2)
    (endmark : mark b (n + 1) = true) (hs : scan b g n (n + 1) k = true)
    (hi : i < k) : Nat.nth Nat.Prime (i + 1) ≤ Nat.nth Nat.Prime i + g := by
  obtain ⟨hc, hu⟩ := scan_spec hb (by omega) (Nat.lt_succ_self n) (mark_sound hb ht endmark) hs
  have hn := Nat.nth_lt_of_lt_count (p := Nat.Prime) (hi.trans_le hc)
  obtain ⟨r, hr, har, hrb⟩ := hu _ (Nat.prime_nth_prime i).pos (Nat.le_of_lt_succ hn)
  by_contra! h
  exact har.not_ge (Nat.le_nth_of_lt_nth_succ (hrb.trans_lt h) hr)

set_option maxRecDepth 30000 in
theorem run : scan 81 34 6660 6661 858 = true := by
  decide +kernel

theorem gap (i : ℕ) (hi : i < 858) :
    Nat.nth Nat.Prime (i + 1) ≤ Nat.nth Nat.Prime i + 34 :=
  gap_of_scan (by decide) (by decide) (by decide +kernel) run hi

end OMA.GapScan

theorem OMA.solution : OMA.R_oeis_a393273_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu j hj
  have hg := OMA.GapScan.gap (j + 1) (by omega)
  change Nat.nth Nat.Prime (j + 2) ≤ Nat.nth Nat.Prime (j + 1) + 34 at hg
  have hs : (n.sqrt).sqrt ≤ 5 := by
    by_contra! h
    have h36 : 36 ≤ n.sqrt :=
      (Nat.mul_self_le_mul_self (show 6 ≤ n.sqrt.sqrt from h)).trans (Nat.sqrt_le _)
    have h1296 : 1296 ≤ n := (Nat.mul_self_le_mul_self h36).trans (Nat.sqrt_le _)
    omega
  have hpos : 0 < (n.sqrt).sqrt := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  have h17 : 17 ≤ n / (n.sqrt).sqrt := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  omega
