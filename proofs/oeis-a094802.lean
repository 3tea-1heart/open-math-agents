import OMAStatements.S_oeis_a094802
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith

open OMA.S_oeis_a094802

-- Two distinct factors occur separately in the factorial.
lemma pair {i j q : ℕ} (hi : 0 < i) (h : i < j) (hj : j≤q) : i*j ∣ q.factorial := by
  apply dvd_trans _ (Nat.factorial_dvd_factorial hj)
  cases j with
  | zero => omega
  | succ j =>
    rw [Nat.factorial_succ,mul_comm]
    exact Nat.mul_dvd_mul (dvd_refl _) (Nat.dvd_factorial hi (by omega))

theorem OMA.solution : type_of% @OMA.S_oeis_a094802.main := by
  intro n hn
  let q := largestPrimeLe n
  let primes : Set ℕ := {p | p≤n ∧ p.Prime}
  have b : BddAbove primes := ⟨n,fun _ h => h.1⟩
  have top (p) (h : p≤n) (hp : p.Prime) : p≤q := le_csSup b ⟨h,hp⟩
  have hq : q ∈ primes := Nat.sSup_mem ⟨5,by omega,by decide⟩ b
  have five := top 5 (by omega) (by decide)
  obtain ⟨p,hp,h,h'⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  have half := top p (by omega) hp
  have bound : n<2*q := by omega
  let S : Set ℕ := {k | ∀ m, 1≤m → m≤n → m ∣ k.factorial}
  have ok : q ∈ S := by
    intro m hm le
    by_cases small : m≤q
    · exact Nat.dvd_factorial hm small
    obtain ⟨x,y,u,v,e⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2≤m)).mp
      (fun H => small (top m le H))
    have hx : 2≤x := by by_contra! c; nlinarith
    have hy : 2≤y := by by_contra! c; nlinarith
    rw [←e]
    rcases lt_trichotomy x y with lt|rfl|gt
    · exact pair (by omega) lt (by nlinarith)
    · -- For a square use x and 2x. Only 2 and 3 need special care.
      have bound : 2*x≤q := by
        by_cases h4 : 4≤x
        · nlinarith
        by_cases h3 : x=3
        · have := top 7 (by nlinarith) (by decide)
          omega
        omega
      exact (Nat.mul_dvd_mul_left x (dvd_mul_left x 2)).trans (pair (by omega) (by omega) bound)
    · rw [mul_comm]
      exact pair (by omega) gt (by nlinarith)
  have lower := hq.2.dvd_factorial.mp ((Nat.sInf_mem (show S.Nonempty from ⟨q,ok⟩)) q hq.2.one_le hq.1)
  have eq : a n=q := le_antisymm (Nat.sInf_le ok) lower
  exact ⟨eq.symm ▸ hq.2,eq⟩
