import OMAReductions.R_oeis_a034878_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Problem: oeis-a034878.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @walterreade, reduction in receipt 157021.
-- Uses: @damred for the factorial obstruction used on the earlier interval.
-- Source: https://oeis.org/A034878
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6606fccf1fd748f059901e5a163b6b9b09f4150a/proofs/oeis-a034878.R1.H1.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)

-- Uses: @josephabickel for the earlier split into divisors of k and k-1.
-- A prime in the last fourteen positions bounds the prime-free tail by 13.
-- Only the four endpoints 537 through 540 require the longer bound of 17.
set_option maxHeartbeats 2500000 in
private theorem recent (k : ℕ) (hl : 300 < k) (hu : k ≤ 600)
    (out : k ≤ 536 ∨ 541 ≤ k) :
    ∃ r : ℕ, r.Prime ∧ r ≤ k ∧ k ≤ r + 13 := by
  by_cases h293 : k ≤ 306
  · exact ⟨293, by decide +kernel, by omega, h293⟩
  by_cases h307 : k ≤ 320
  · exact ⟨307, by decide +kernel, by omega, h307⟩
  by_cases h317 : k ≤ 330
  · exact ⟨317, by decide +kernel, by omega, h317⟩
  by_cases h331 : k ≤ 344
  · exact ⟨331, by decide +kernel, by omega, h331⟩
  by_cases h337 : k ≤ 350
  · exact ⟨337, by decide +kernel, by omega, h337⟩
  by_cases h349 : k ≤ 362
  · exact ⟨349, by decide +kernel, by omega, h349⟩
  by_cases h359 : k ≤ 372
  · exact ⟨359, by decide +kernel, by omega, h359⟩
  by_cases h373 : k ≤ 386
  · exact ⟨373, by decide +kernel, by omega, h373⟩
  by_cases h383 : k ≤ 396
  · exact ⟨383, by decide +kernel, by omega, h383⟩
  by_cases h397 : k ≤ 410
  · exact ⟨397, by decide +kernel, by omega, h397⟩
  by_cases h409 : k ≤ 422
  · exact ⟨409, by decide +kernel, by omega, h409⟩
  by_cases h421 : k ≤ 434
  · exact ⟨421, by decide +kernel, by omega, h421⟩
  by_cases h433 : k ≤ 446
  · exact ⟨433, by decide +kernel, by omega, h433⟩
  by_cases h443 : k ≤ 456
  · exact ⟨443, by decide +kernel, by omega, h443⟩
  by_cases h457 : k ≤ 470
  · exact ⟨457, by decide +kernel, by omega, h457⟩
  by_cases h467 : k ≤ 480
  · exact ⟨467, by decide +kernel, by omega, h467⟩
  by_cases h479 : k ≤ 492
  · exact ⟨479, by decide +kernel, by omega, h479⟩
  by_cases h491 : k ≤ 504
  · exact ⟨491, by decide +kernel, by omega, h491⟩
  by_cases h503 : k ≤ 516
  · exact ⟨503, by decide +kernel, by omega, h503⟩
  by_cases h509 : k ≤ 522
  · exact ⟨509, by decide +kernel, by omega, h509⟩
  by_cases h523 : k ≤ 536
  · exact ⟨523, by decide +kernel, by omega, h523⟩
  by_cases h541 : k ≤ 554
  · exact ⟨541, by decide +kernel, by omega, h541⟩
  by_cases h547 : k ≤ 560
  · exact ⟨547, by decide +kernel, by omega, h547⟩
  by_cases h557 : k ≤ 570
  · exact ⟨557, by decide +kernel, by omega, h557⟩
  by_cases h571 : k ≤ 584
  · exact ⟨571, by decide +kernel, by omega, h571⟩
  by_cases h577 : k ≤ 590
  · exact ⟨577, by decide +kernel, by omega, h577⟩
  exact ⟨587, by decide +kernel, by omega, by omega⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem normal : ∀ i : Fin 300,
    ¬ Nat.factorial 20 ∣ (i.val + 301).descFactorial 13 := by decide +kernel

private theorem extended : ∀ i : Fin 4,
    ¬ Nat.factorial 20 ∣ (i.val + 537).descFactorial 17 := by decide +kernel

-- This excludes all factorial products with at least one factor m! for m ≥ 20.
private theorem short_tail {k d m : ℕ} (hl : 300 < k) (hu : k ≤ 600)
    (gap : ∀ q : ℕ, k - d < q → q ≤ k → ¬ q.Prime)
    (hm : 20 ≤ m) (hv : m.factorial ∣ k.descFactorial d) : False := by
  have stop (w r : ℕ) (hr : r.Prime) (hle : r ≤ k) (hb : k ≤ r+w)
      (hbad : ¬ Nat.factorial 20 ∣ k.descFactorial w) : False := by
    have len : d ≤ w := by
      by_contra h
      have hr0 := hr.pos
      exact gap r (by omega) hle hr
    apply hbad
    rw [← Nat.descFactorial_mul_descFactorial len]
    exact dvd_mul_of_dvd_right (dvd_trans (Nat.factorial_dvd_factorial hm) hv) _
  by_cases out : k ≤ 536 ∨ 541 ≤ k
  · obtain ⟨r, hr, hle, hb⟩ := recent k hl hu out
    apply stop 13 r hr hle hb
    have t := normal ⟨k-301, by omega⟩
    change ¬ Nat.factorial 20 ∣ (k-301+301).descFactorial 13 at t
    rwa [show k-301+301 = k by omega] at t
  · apply stop 17 523 (by decide +kernel) (by omega) (by omega)
    have t := extended ⟨k-537, by omega⟩
    change ¬ Nat.factorial 20 ∣ (k-537+537).descFactorial 17 at t
    rwa [show k-537+537 = k by omega] at t

theorem OMA.solution : OMA.R_oeis_a034878_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k d p m hl hu _ _ _ _ gap _ hp _ _ hpm _ hprod
  obtain ⟨l,hlst⟩ := hprod
  exfalso
  apply short_tail (m := m) (d := d) hl hu gap (by omega)
  rw [hlst]
  exact dvd_mul_right _ _
