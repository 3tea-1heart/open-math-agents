import OMAReductions.R_oeis_a262922_R3_H2_R2_H1_R1
-- Credit: @cubeysoft
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R3.H2.R2.H1.R1.H1.R1.lean
-- Credit: @Deathtr0yer for no_even_div2_odd_add
open OMA.S_oeis_a262922

/-- No tail can have every even index divide by `2` and every odd index add:
`2 * e(k+1) = e(k)` forces `a(2*k) = 4*k + 2*R - 2` eventually, giving `a(2*k+1) = 2*k + 3`
for `R = 4` and `2*(R-3) ∣ gcd(a(2*k), 2*k+2)` when `(R-3) ∣ (k+1)` for `R ≥ 5`. -/
private theorem no_even_div2_odd_add {R u M : ℕ} (hR : 4 ≤ R)
    (heven : ∀ k ≥ M, (sequence R u (2 * k)).gcd (2 * k + 2) = 2)
    (hodd : ∀ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) :
    False := by
  have hstep1 : ∀ k ≥ M, 2 * sequence R u (2 * k + 1) = sequence R u (2 * k) := by
    intro k hk
    have hg : Nat.gcd (sequence R u (2 * k)) (2 * k + 2) = 2 := heven k hk
    have hdvd : 2 ∣ sequence R u (2 * k) := by
      have h := Nat.gcd_dvd_left (sequence R u (2 * k)) (2 * k + 2)
      rwa [hg] at h
    have hval : sequence R u (2 * k + 1) = sequence R u (2 * k) / 2 := by
      rw [OMA.S_oeis_a262922.sequence.eq_2 R u (2 * k)]
      rw [if_neg (by omega), hg]
    rw [hval]
    exact Nat.mul_div_cancel' hdvd
  have hstep2 : ∀ k ≥ M,
      sequence R u (2 * k + 2) = sequence R u (2 * k + 1) + (2 * k + 3) + R := by
    intro k hk
    have hg : Nat.gcd (sequence R u (2 * k + 1)) (2 * k + 3) = 1 := hodd k hk
    have hidx : 2 * k + 2 = (2 * k + 1) + 1 := by omega
    have hmod : (2 * k + 1) + 2 = 2 * k + 3 := by omega
    rw [hidx, OMA.S_oeis_a262922.sequence.eq_2 R u (2 * k + 1)]
    rw [hmod, if_pos hg]
  let e : ℕ → ℤ := fun k => (sequence R u (2 * k) : ℤ) - (4 * (k : ℤ) + 2 * (R : ℤ) - 2)
  have hrec : ∀ k ≥ M, 2 * e (k + 1) = e k := by
    intro k hk
    have h1 := hstep1 k hk
    have h2 := hstep2 k hk
    have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
    dsimp only [e]
    rw [hidx]
    omega
  have hpow : ∀ t : ℕ, (2 : ℤ) ^ t * e (M + t) = e M := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc (2 : ℤ) ^ (t + 1) * e (M + (t + 1))
          = (2 : ℤ) ^ t * (2 * e ((M + t) + 1)) := by
            rw [show M + (t + 1) = (M + t) + 1 by omega]; ring
        _ = (2 : ℤ) ^ t * e (M + t) := by rw [hrec (M + t) (by omega)]
        _ = e M := ih
  let K : ℕ := M + (e M).natAbs + 1
  have hge_K : ∀ k ≥ K, sequence R u (2 * k) = 4 * k + 2 * R - 2 := by
    intro k hk
    have hzero : e k = 0 := by
      by_contra hne
      have hpos : 1 ≤ (e k).natAbs := Nat.pos_of_ne_zero (fun h => hne (Int.natAbs_eq_zero.mp h))
      have hp := hpow (k - M)
      rw [show M + (k - M) = k by omega] at hp
      have habs : 2 ^ (k - M) * (e k).natAbs = (e M).natAbs := by
        have := congrArg Int.natAbs hp
        simpa [Int.natAbs_mul, Int.natAbs_pow] using this
      have hle : 2 ^ (k - M) ≤ (e M).natAbs := by
        calc 2 ^ (k - M) = 2 ^ (k - M) * 1 := by ring
          _ ≤ 2 ^ (k - M) * (e k).natAbs := Nat.mul_le_mul_left _ hpos
          _ = (e M).natAbs := habs
      have hlt : k - M < 2 ^ (k - M) := Nat.lt_pow_self (by norm_num : 1 < 2)
      omega
    dsimp only [e] at hzero
    omega
  by_cases hR4 : R = 4
  · have h1 := hstep1 K (by dsimp [K]; omega)
    have haK := hge_K K le_rfl
    have hg := hodd K (by dsimp [K]; omega)
    have hval : sequence R u (2 * K + 1) = 2 * K + 3 := by omega
    rw [hval, Nat.gcd_self] at hg
    omega
  · let r : ℕ := (K + 1) % (R - 3)
    let k : ℕ := K + ((R - 3) - r)
    have hk_ge : K ≤ k := by dsimp [k]; omega
    have hdvdk : R - 3 ∣ k + 1 := by
      have hdm : K + 1 = (R - 3) * ((K + 1) / (R - 3)) + r := (Nat.div_add_mod (K + 1) (R - 3)).symm
      have hr_le : r ≤ R - 3 := le_of_lt (Nat.mod_lt _ (by omega))
      refine ⟨(K + 1) / (R - 3) + 1, ?_⟩
      dsimp only [k]
      calc K + (R - 3 - r) + 1 = K + 1 + (R - 3 - r) := by omega
        _ = (R - 3) * ((K + 1) / (R - 3)) + r + (R - 3 - r) := by congr 1
        _ = (R - 3) * ((K + 1) / (R - 3)) + (r + (R - 3 - r)) := by omega
        _ = (R - 3) * ((K + 1) / (R - 3)) + (R - 3) := by rw [Nat.add_sub_of_le hr_le]
        _ = (R - 3) * ((K + 1) / (R - 3) + 1) := by ring
    have hdm : 2 * (R - 3) ∣ 2 * k + 2 := by
      have : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [this]
      exact Nat.mul_dvd_mul_left 2 hdvdk
    have hda : 2 * (R - 3) ∣ sequence R u (2 * k) := by
      rw [hge_K k hk_ge, show 4 * k + 2 * R - 2 = 2 * (2 * k + 2) + 2 * (R - 3) by omega]
      exact dvd_add (dvd_mul_of_dvd_right hdm 2) (dvd_refl _)
    have hdg : 2 * (R - 3) ∣ Nat.gcd (sequence R u (2 * k)) (2 * k + 2) := Nat.dvd_gcd hda hdm
    have hg : Nat.gcd (sequence R u (2 * k)) (2 * k + 2) = 2 := heven k (by dsimp [K] at hk_ge; omega)
    rw [hg] at hdg
    have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hdg
    omega
private theorem odd_tail {R u N : ℕ} (hr : 4 ≤ R)
    (h : ∀ k ≥ N,
      ((sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1 ∧
          sequence R u (2 * k + 2) < sequence R u (2 * k + 4)) ∧
        ((sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1 ∨
          sequence R u (2 * k + 3) ≤ sequence R u (2 * k + 1))) :
    ∃ K ≥ N, ∀ k ≥ K, (sequence R u (2*k)).gcd (2*k+2) = 2 := by
  let y := fun k => sequence R u (2*k+1)
  let x := fun k => sequence R u (2*k)
  let d := fun k => (x k).gcd (2*k+2)
  have oddstep (k : ℕ) (hk : N ≤ k) : x (k+1) = y k + (2*k+3) + R := by
    dsimp [x,y]
    rw [show 2*(k+1) = 2*k+1+1 by omega, OMA.S_oeis_a262922.sequence.eq_2,
        show 2*k+1+2 = 2*k+3 by omega, if_pos (h k hk).1.1]
  have near (k : ℕ) (hk : N ≤ k) : y k ≤ y (k+1)+1 := by
    have z := (h k hk).1.2
    rw [show 2*k+2 = 2*(k+1) by omega, show 2*k+4 = 2*(k+1+1) by omega] at z
    change x (k+1) < x (k+1+1) at z
    rw [oddstep k hk, oddstep (k+1) (by omega)] at z
    omega
  have step (k : ℕ) :
      (d k = 1 ∧ y k = x k + (2*k+2) + R) ∨
      (2 ≤ d k ∧ x k = d k * y k ∧ 2*y k ≤ x k) := by
    have eq : y k = if d k = 1 then x k + (2*k+2) + R else x k / d k :=
      OMA.S_oeis_a262922.sequence.eq_2 R u (2*k)
    split at eq
    · exact Or.inl ⟨by assumption, eq⟩
    · have hpos : 0 < d k := Nat.gcd_pos_of_pos_right _ (by omega)
      have dv : d k ∣ x k := Nat.gcd_dvd_left _ _
      have e : d k * y k = x k := by rw [eq, Nat.mul_div_cancel' dv]
      exact Or.inr ⟨by omega, e.symm, (Nat.mul_le_mul_right _ (by omega : 2 ≤ d k)).trans e.le⟩
  have div (k : ℕ) (hk : N ≤ k) :
      2 ≤ d (k+1) ∧ x (k+1) = d (k+1) * y (k+1) ∧ 2*y (k+1) ≤ x (k+1) := by
    rcases step (k+1) with ⟨he,ha⟩|hd
    · have hu := (h (k+1) (by omega)).2.resolve_left (not_not.mpr he)
      rw [show 2*(k+1)+3 = 2*(k+1+1)+1 by omega] at hu
      change y (k+1+1) ≤ y (k+1) at hu
      have := near (k+1) (by omega)
      have e := oddstep k hk
      have e' := oddstep (k+1) (by omega)
      rcases step (k+1+1) with hh | hh <;> omega
    · exact hd
  have large (k : ℕ) (hk : N ≤ k) (hl : 10*(R+10) ≤ k) : 10 ≤ y (k+1) := by
    by_contra! hy
    have de := (div k hk).2.1
    have z := near k hk
    have e := oddstep k hk
    have dv : d (k+1) ∣ x (k+1) - (2*(k+1)+2) :=
      Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have le := Nat.le_of_dvd (show 0 < x (k+1) - (2*(k+1)+2) by omega) dv
    have b := Nat.mul_le_mul (show d (k+1) ≤ R+10 by omega) hy.le
    omega
  obtain ⟨p, hpl, hp⟩ := Nat.exists_infinite_primes (N+10*(R+10)+3)
  let k := p-2
  have hk : N ≤ k := by dsimp [k]; omega
  have ep : 2*(k+1)+2 = 2*p := by dsimp [k]; omega
  have hi := large k hk (by dsimp [k]; omega)
  have hi' : 10 ≤ y k := by
    have := large (k-1) (by dsimp [k]; omega) (by dsimp [k]; omega)
    rwa [show k-1+1 = k by dsimp [k]; omega] at this
  have hd := div k hk
  have e := oddstep k hk
  have z := near k hk
  have np : ¬ p ∣ d (k+1) := by
    intro pd
    have ge := Nat.le_of_dvd (by omega : 0 < d (k+1)) pd
    have b := Nat.mul_le_mul ge hi
    omega
  have dt : d (k+1) = 2 := by
    have dv : d (k+1) ∣ 2*p := by rw [← ep]; exact Nat.gcd_dvd_right _ _
    have dl : d (k+1) ∣ 2 := (hp.coprime_iff_not_dvd.mpr np).symm.dvd_mul_right.mp dv
    have := Nat.le_of_dvd (by decide : 0 < 2) dl
    omega
  refine ⟨k+1, by omega, ?_⟩
  intro j hj
  change d j = 2
  have aux : d j = 2 ∧ 2*y j > 2*j+R+6 := by
    induction j, hj using Nat.le_induction with
    | base =>
      have eq := hd.2.1
      rw [dt] at eq
      exact ⟨dt, by omega⟩
    | succ j hj ih =>
      have hh := div j (by omega)
      have ez := oddstep j (by omega)
      have zn := near j (by omega)
      have dt' : d (j+1) = 2 := by
        by_contra! ne
        have b := Nat.mul_le_mul_right (y (j+1)) (show 3 ≤ d (j+1) by omega)
        omega
      have eq := hh.2.1
      rw [dt'] at eq
      exact ⟨dt', by omega⟩
  exact aux.1

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H1_R1.H1 := by
  intro R u N hr _ h
  obtain ⟨K, hk, he⟩ := odd_tail hr h
  exact no_even_div2_odd_add hr he (fun k hK => (h k (hk.trans hK)).1.1)
