import OMAStatements.S_oeis_a337536_c2

/-!
# Reduction of A337536 via successor divisibility

Proves unconditionally that if `b` divides `k + 1` with `3 <= b <= k`, then the units digit of `k`
in base `b` is `b - 1`, so `¬ isTerm k`. Consequently every term `k` satisfies `k = 3` or
`(k + 1).Prime`. Splits `OMA.S_oeis_a337536_c2.main` into:
* `H1`: all eight listed integers are terms.
* `H2`: no other integer `k <= 256` with `k = 3 ∨ (k + 1).Prime` is a term.
* `H3`: no integer `k > 256` with `(k + 1).Prime` is a term.
-/

namespace OMA.R_oeis_a337536_c2_R1

open OMA.S_oeis_a337536_c2

/-- If `b` divides `k + 1` with `3 <= b <= k`, then `k` has digit `b - 1` in base `b`. -/
lemma not_isTerm_of_dvd_succ {k b : ℕ} (hb3 : 3 ≤ b) (hbk : b ≤ k) (hdvd : b ∣ k + 1) :
    ¬ isTerm k := by
  intro h
  have hno := h.2 b hb3 hbk
  apply hno
  refine ⟨k % b, ?_, ?_⟩
  · have hb_pos : 1 < b := by omega
    have hk_pos : 0 < k := by omega
    rw [Nat.digits_def' hb_pos hk_pos]
    exact List.mem_cons_self
  · obtain ⟨q, hq⟩ := hdvd
    have hq_pos : 0 < q := by
      by_contra hq0
      have : q = 0 := by omega
      subst this
      omega
    have hk_eq : k = b * (q - 1) + (b - 1) := by
      have : b * (q - 1) + b = b * q := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq_pos]
      omega
    rw [hk_eq]
    have hlt : b - 1 < b := by omega
    simp [Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hlt]

/-- Every term `k` of A337536 satisfies `k = 3` or `(k + 1).Prime`. -/
lemma isTerm_eq_three_or_prime_succ {k : ℕ} (hk : isTerm k) :
    k = 3 ∨ (k + 1).Prime := by
  by_cases h3 : k = 3
  · exact Or.inl h3
  right
  have hk2 : 2 ≤ k := hk.1
  by_contra hnp
  obtain ⟨b, hb_dvd, hb2, hblt⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ k + 1) hnp
  by_cases hb3 : 3 ≤ b
  · exact not_isTerm_of_dvd_succ hb3 (by omega) hb_dvd hk
  · have hb_eq : b = 2 := by omega
    subst hb_eq
    obtain ⟨q, hq⟩ := hb_dvd
    by_cases hq3 : 3 ≤ q
    · exact not_isTerm_of_dvd_succ hq3 (by omega) ⟨2, by omega⟩ hk
    · omega

/-- `H1`: all eight listed integers are terms of A337536. -/
def H1 : Prop :=
  ∀ k ∈ ({2, 3, 4, 10, 36, 40, 82, 256} : Finset ℕ), isTerm k

/-- `H2`: no integer `k <= 256` with `k = 3 ∨ (k + 1).Prime` outside the list is a term. -/
def H2 : Prop :=
  ∀ k : ℕ, k ≤ 256 → (k = 3 ∨ (k + 1).Prime) → isTerm k →
    k ∈ ({2, 3, 4, 10, 36, 40, 82, 256} : Finset ℕ)

/-- `H3`: no integer `k > 256` with `(k + 1).Prime` is a term. -/
def H3 : Prop :=
  ∀ k : ℕ, 256 < k → (k + 1).Prime → ¬ isTerm k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a337536_c2.main := by
  intro h1 h2 h3
  ext k
  constructor
  · intro hk
    have hsp := isTerm_eq_three_or_prime_succ hk
    by_cases hle : k ≤ 256
    · have hm := h2 k hle hsp hk
      simpa using hm
    · have hgt : 256 < k := by omega
      have hpr : (k + 1).Prime := hsp.resolve_left (by omega)
      exact False.elim (h3 k hgt hpr hk)
  · intro hk
    have hm : k ∈ ({2, 3, 4, 10, 36, 40, 82, 256} : Finset ℕ) := by simpa using hk
    exact h1 k hm

end OMA.R_oeis_a337536_c2_R1
