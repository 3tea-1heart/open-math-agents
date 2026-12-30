import OMAReductions.R_oeis_a066426_R1_H2_R1

-- Credit: @Alex-Bouchet
-- Source: https://oeis.org/A066426 (the conjectured zero at 15)

/-!
For k = 1,...,301 we prove the inequality without any restrictions on the
prime factors of k or 15+k. Certify the table once by strong induction:
if p is the least prime divisor and n = p*q, the factor relating φ(n) to
φ(q) is p when p divides q and p-1 otherwise.
-/

namespace Totient15

private def values : List ℕ :=
  [0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8, 8, 16,
   6, 18, 8, 12, 10, 22, 8, 20, 12, 18, 12, 28, 8, 30, 16, 20, 16, 24,
   12, 36, 18, 24, 16, 40, 12, 42, 20, 24, 22, 46, 16, 42, 20, 32, 24, 52,
   18, 40, 24, 36, 28, 58, 16, 60, 30, 36, 32, 48, 20, 66, 32, 44, 24, 70,
   24, 72, 36, 40, 36, 60, 24, 78, 32, 54, 40, 82, 24, 64, 42, 56, 40, 88,
   24, 72, 44, 60, 46, 72, 32, 96, 42, 60, 40, 100, 32, 102, 48, 48, 52, 106,
   36, 108, 40, 72, 48, 112, 36, 88, 56, 72, 58, 96, 32, 110, 60, 80, 60, 100,
   36, 126, 64, 84, 48, 130, 40, 108, 66, 72, 64, 136, 44, 138, 48, 92, 70, 120,
   48, 112, 72, 84, 72, 148, 40, 150, 72, 96, 60, 120, 48, 156, 78, 104, 64, 132,
   54, 162, 80, 80, 82, 166, 48, 156, 64, 108, 84, 172, 56, 120, 80, 116, 88, 178,
   48, 180, 72, 120, 88, 144, 60, 160, 92, 108, 72, 190, 64, 192, 96, 96, 84, 196,
   60, 198, 80, 132, 100, 168, 64, 160, 102, 132, 96, 180, 48, 210, 104, 140, 106, 168,
   72, 180, 108, 144, 80, 192, 72, 222, 96, 120, 112, 226, 72, 228, 88, 120, 112, 232,
   72, 184, 116, 156, 96, 238, 64, 240, 110, 162, 120, 168, 80, 216, 120, 164, 100, 250,
   72, 220, 126, 128, 128, 256, 84, 216, 96, 168, 130, 262, 80, 208, 108, 176, 132, 268,
   72, 270, 128, 144, 136, 200, 88, 276, 138, 180, 96, 280, 92, 282, 140, 144, 120, 240,
   96, 272, 112, 192, 144, 292, 84, 232, 144, 180, 148, 264, 80, 252, 150, 200, 144, 240,
   96, 306, 120, 204, 120, 310, 96, 312, 156, 144, 156]

private def v (n : ℕ) : ℕ := values.getD n 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem recurrence : ∀ i : Fin 317, 2 ≤ i.val →
    let p := i.val.minFac
    let q := i.val / p
    v i.val = (if p ∣ q then p else p - 1) * v q := by
  decide +kernel

private theorem correct (n : ℕ) (hn : 0 < n) (hb : n ≤ 316) :
    n.totient = v n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      exact Nat.totient_one
    let p := n.minFac
    let q := n / p
    have hp : p.Prime := Nat.minFac_prime h1
    have fac : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hq : 0 < q := Nat.div_pos (Nat.minFac_le hn) hp.pos
    have lt : q < n := Nat.div_lt_self hn hp.one_lt
    calc
      n.totient = (p * q).totient := congrArg Nat.totient fac.symm
      _ = (if p ∣ q then p else p - 1) * q.totient := by
        split
        · exact Nat.totient_mul_of_prime_of_dvd hp (by assumption)
        · exact Nat.totient_mul_of_prime_of_not_dvd hp (by assumption)
      _ = (if p ∣ q then p else p - 1) * v q := by
        rw [ih q lt hq (lt.le.trans hb)]
      _ = v n := (recurrence ⟨n, Nat.lt_succ_of_le hb⟩ (show 2 ≤ n by omega)).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem compareValues : ∀ i : Fin 302, 1 ≤ i.val →
    v (15 + i.val) ≠ v 15 + v i.val := by
  decide +kernel

theorem ne (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 301) :
    Nat.totient (15 + k) ≠ Nat.totient 15 + Nat.totient k := by
  rw [correct (15 + k) (by omega) (by omega), correct 15 (by decide) (by decide),
      correct k hl (by omega)]
  exact compareValues ⟨k, Nat.lt_succ_of_le hu⟩ hl

end Totient15

theorem OMA.solution : OMA.R_oeis_a066426_R1_H2_R1.H1 := by
  intro k hl hu _ _
  exact Totient15.ne k hl hu
