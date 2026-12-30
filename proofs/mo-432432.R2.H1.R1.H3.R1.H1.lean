import OMAReductions.R_mo_432432_R2_H1_R1_H3_R1

-- Credit: @ErwinTxp
-- Source: https://mathoverflow.net/questions/432432, positive cubic branch.
-- The factorial gcd test is adapted from my proof in PR #388236.

private theorem test_iff {p r : ℕ} (hp : 1 < p) (hr : r < p)
    (hle : p ≤ r ^ 2) : (Nat.gcd p r.factorial == 1) = true ↔ p.Prime := by
  rw [beq_iff_eq]
  change p.Coprime r.factorial ↔ p.Prime
  rw [Nat.coprime_factorial_iff hp.ne']
  constructor
  · intro h
    by_contra hn
    exact (not_lt.mpr ((Nat.minFac_sq_le_self (by omega) hn).trans hle))
      (Nat.pow_lt_pow_left h (by decide : (2 : ℕ) ≠ 0))
  · intro h
    rwa [h.minFac_eq]

private def primeCheck (q : ℕ) : Bool :=
  if q ≤ 20 then decide q.Prime
  else if q ≤ 300 then Nat.gcd q (Nat.factorial 20) == 1
  else decide (q ≤ 90000) && Nat.gcd q (Nat.factorial 300) == 1

private lemma primeCheck_sound {q : ℕ} (hq : primeCheck q = true) : q.Prime := by
  unfold primeCheck at hq
  split at hq
  · exact of_decide_eq_true hq
  · split at hq
    · exact (test_iff (p := q) (r := 20) (by omega) (by omega) (by omega)).mp hq
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hq
      exact (test_iff (p := q) (r := 300) (by omega) (by omega) (by omega)).mp hq.2

-- Try small witnesses, then the cofactor after removing gcd(m, 300!).
-- The list need not be exhaustive since every returned witness is tested.
private def pickFactor (m : ℕ) : ℕ :=
  let candidates : List ℕ :=
    [3, 7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 151, 163, 211, 271, 277]
  (candidates.find? fun q => m % q == 0 && m % (q*q) != 0).getD
    (m / Nat.gcd m (Nat.factorial 300))

private abbrev simpleAt (m : ℕ) : Prop :=
  primeCheck (pickFactor m) = true ∧ pickFactor m ∣ m ∧ ¬ (pickFactor m)^2 ∣ m

set_option maxRecDepth 4096 in
private lemma simple_cofactor {z d M : ℕ} (hi : z ≤ 300) (lo : 24 < z)
    (hd : d = 1 ∨ d = 3) (hm : M*d+z = z^2+1) : simpleAt M := by
  have table : (List.range' 25 276).all (fun z =>
      let u := z^2 + 1 - z
      decide (simpleAt u ∧ (3 ∣ u → simpleAt (u / 3)))) = true := by
    decide +kernel
  have mem : z ∈ List.range' 25 276 := List.mem_range'.mpr ⟨z - 25, by omega, by omega⟩
  have row : simpleAt (z^2 + 1 - z) ∧ (3 ∣ z^2 + 1 - z → simpleAt ((z^2 + 1 - z) / 3)) :=
    of_decide_eq_true (List.all_eq_true.mp table z mem)
  rcases hd with rfl | rfl
  · have h : z^2 + 1 - z = M := by omega
    exact h ▸ row.1
  · have h : z^2 + 1 - z = M * 3 := by omega
    rw [h] at row
    simpa using row.2 (by omega)

theorem OMA.solution : OMA.R_mo_432432_R2_H1_R1_H3_R1.H1 := by
  intro z d a b M hi lo hd _ _ _ _ hm _ s p _ h _ _
  obtain ⟨hcheck, hdiv, honce⟩ := simple_cofactor hi lo hd hm
  have hq := primeCheck_sound hcheck
  have dvdM : s * p^3 ∣ M := dvd_of_eq h.symm
  refine ⟨pickFactor M, hq, ?_, ?_⟩
  · rcases hq.dvd_mul.mp (show pickFactor M ∣ s * p^3 by rwa [← h]) with hs | hp
    · exact hs
    · have hd2 := pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow hp) 2
      exact (honce (hd2.trans ((pow_dvd_pow p (by decide : 2 ≤ 3)).trans
        ((dvd_mul_left (p^3) s).trans dvdM)))).elim
  · intro hs
    exact honce (hs.trans ((dvd_mul_right s (p^3)).trans dvdM))
