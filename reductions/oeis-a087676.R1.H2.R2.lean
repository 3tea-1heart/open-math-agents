import OMAReductions.R_oeis_a087676_R1
import Mathlib

namespace OMA.R_oeis_a087676_R1_H2_R2

open OMA.S_oeis_a087676

-- Compare the trajectory with its shift by two. If the discarded remainders
-- agree forever, a positive difference must contain every power of three.
private theorem noPeriod (n K : ℕ) (c : ℕ → ℕ) (h3 : ¬ 3 ∣ n)
    (mono : StrictMono c) (step : ∀ k : ℕ, c (k+1) = n * c k / 3)
    (period : ∀ k : ℕ, K ≤ k → n * c (k+2) % 3 = n * c k % 3) : False := by
  let gap (k : ℕ) := c (k+2) - c k
  have transfer (k : ℕ) (hk : K ≤ k) : 3 * gap (k+1) = n * gap k := by
    have x := Nat.div_add_mod (n * c k) 3
    have y := Nat.div_add_mod (n * c (k+2)) 3
    rw [← step k] at x
    rw [← step (k+2), period k hk] at y
    change 3 * (c (k+2+1) - c (k+1)) = n * (c (k+2) - c k)
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    omega
  have cp : Nat.Coprime 3 n := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3
  have powers (j : ℕ) : ∀ k ≥ K, 3 ^ j ∣ gap k := by
    induction j with
    | zero => intro k hk; simp
    | succ j ih =>
      intro k hk
      apply (cp.pow_left (j+1)).dvd_of_dvd_mul_left
      rw [← transfer k hk, pow_succ']
      exact mul_dvd_mul_left 3 (ih (k+1) (by omega))
  have pos : 0 < gap K := Nat.sub_pos_of_lt (mono (by omega : K < K+2))
  have big : gap K < 3 ^ gap K :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  exact big.not_ge (Nat.le_of_dvd pos (powers (gap K) K le_rfl))

/-- Recurrence of the doublet 11 among the discarded remainders forces a hit. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
    n % 729 ∈ ({5, 23, 167, 248, 275, 293, 356, 374, 428, 509, 518, 536, 599, 617, 653, 671} : Finset ℕ) →
    let c := fun k : ℕ => (fun x : ℕ => n * x / 3)^[k] 1
    let d := fun k : ℕ => n * c k % 3
    (∀ K : ℕ, ∃ k ≥ K, d k = 1 ∧ d (k+1) = 1) → ∃ k, d k = 0

/-- Recurrence of the doublet 22 among the discarded remainders forces a hit. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
    n % 729 ∈ ({5, 23, 167, 248, 275, 293, 356, 374, 428, 509, 518, 536, 599, 617, 653, 671} : Finset ℕ) →
    let c := fun k : ℕ => (fun x : ℕ => n * x / 3)^[k] 1
    let d := fun k : ℕ => n * c k % 3
    (∀ K : ℕ, ∃ k ≥ K, d k = 2 ∧ d (k+1) = 2) → ∃ k, d k = 0

theorem main : H1 → H2 → OMA.R_oeis_a087676_R1.H2 := by
  intro ones twos n hn hr
  let c := fun k : ℕ => (fun x : ℕ => n * x / 3)^[k] 1
  let d := fun k : ℕ => n * c k % 3
  have step (k : ℕ) : c (k+1) = n * c k / 3 := by
    simp only [c, Function.iterate_succ_apply']
  have growth (k : ℕ) : 0 < c k ∧ c k < c (k+1) := by
    induction k with
    | zero =>
      rw [step]
      change 0 < 1 ∧ 1 < n * 1 / 3
      omega
    | succ k ih =>
      have h := Nat.mul_le_mul_right (c (k+1)) hn
      rw [step (k+1)]
      omega
  suffices hit : ∃ k, d k = 0 by
    obtain ⟨k, hk⟩ := hit
    exact OMA.R_oeis_a087676_R1.reach_of_iter n k 0 1 (by simp [b]) (Nat.dvd_of_mod_eq_zero hk)
  by_contra miss
  have nz (k : ℕ) : d k ≠ 0 := fun e => miss ⟨k,e⟩
  have cop : ¬ 3 ∣ n := by
    intro h
    exact nz 0 (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h (c 0)))
  have avoid (j : ℕ) (hj : j = 1 ∨ j = 2) :
      ∃ K : ℕ, ∀ k ≥ K, d k = j → d (k+1) ≠ j := by
    by_contra! hf
    rcases hj with rfl | rfl
    · exact miss (ones n hn hr hf)
    · exact miss (twos n hn hr hf)
  obtain ⟨a, ha⟩ := avoid 1 (Or.inl rfl)
  obtain ⟨b₀, hb⟩ := avoid 2 (Or.inr rfl)
  have flip (k : ℕ) (hk : max a b₀ ≤ k) : d k + d (k+1) = 3 := by
    have h0 := nz k
    have h1 := nz (k+1)
    have h2 : d k < 3 := Nat.mod_lt _ (by decide)
    have h3 : d (k+1) < 3 := Nat.mod_lt _ (by decide)
    have h4 := ha k (by omega)
    have h5 := hb k (by omega)
    have cases_d : d k = 1 ∨ d k = 2 := by omega
    rcases cases_d with hd | hd
    · have h6 := h4 hd
      omega
    · have h6 := h5 hd
      omega
  apply noPeriod n (max a b₀) c cop (strictMono_nat_of_lt_succ fun k => (growth k).2) step
  intro k hk
  change d (k+2) = d k
  have h := flip k hk
  have h' := flip (k+1) (by omega)
  exact Nat.add_left_cancel (h'.trans ((Nat.add_comm (d (k+1)) (d k)).trans h).symm)

end OMA.R_oeis_a087676_R1_H2_R2
