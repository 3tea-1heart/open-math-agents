import OMAReductions.R_oeis_a072220_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The parent reduction cites @jwiedeman's finite check (note 1272414).
Here we stop scanning as soon as twelve nines have been seen. If the fuel
runs out first with digits remaining, the test gives no certificate. -/

private def good : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | t+1, n, c =>
      if c > 11 then true else if n = 0 then decide (c ≠ 11)
      else good t (n / 10) (if n % 10 = 9 then c + 1 else c)

private theorem sound (t n c : ℕ) (h : good t n c = true) :
    c + (Nat.digits 10 n).count 9 ≠ 11 := by
  induction t generalizing n c with
  | zero => simp [good] at h
  | succ t ih =>
    by_cases hc : c > 11
    · omega
    by_cases hn : n = 0
    · subst n
      simpa [good, hc] using h
    rw [good, if_neg hc, if_neg hn] at h
    specialize ih _ _ h
    rw [Nat.digits_eq_cons_digits_div (by decide) hn, List.count_cons]
    by_cases he : n % 10 = 9
    · simp [he] at ih ⊢
      omega
    · simpa [he] using ih

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem checked : ∀ k : Fin 500, good 342 k.val.factorial 0 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a072220_R1.H1 := by
  intro k hk
  simpa using sound _ _ _ (checked ⟨k, hk⟩)
