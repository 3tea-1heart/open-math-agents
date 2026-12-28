import OMAReductions.R_mo_299705_R1_H1_R1_H2_R1
open ZMod (val)

open OMA.S_mo_299705

-- Binary powering, keeping the residue in ℕ for kernel evaluation.
private def calcPow (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    let y := calcPow m k (n/2)
    (y*y*(if n%2=1 then 2 else 1)) % m

private theorem power (m k n : ℕ) (h : n < 2^k) :
    (calcPow m k n : ZMod m) = 2^n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this,calcPow]
  | succ k ih =>
    rw [pow_succ] at h
    rw [calcPow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih _ (by omega), ← pow_add]
    split
    · rw [show n/2+n/2 = n-1 by omega,Nat.cast_ofNat,← pow_succ]
      congr 1
      omega
    · rw [show n/2+n/2 = n by omega, Nat.cast_one,mul_one]

private theorem composite (m k : ℕ) (h : m < 2^k) (hm : 2 < m)
    (hne : calcPow m k m % m ≠ 2) : ¬ m.Prime := by
  intro hp
  let _ : Fact m.Prime := ⟨hp⟩
  have e := power m k m h
  rw [ZMod.pow_card] at e
  apply hne
  have he := congrArg val e
  rw [← Nat.cast_ofNat (R := ZMod m) (n := 2), ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt hm] at he
  exact he

private theorem factor (m d : ℕ) (h : m % d = 0 ∧ 1 < d ∧ d < m := by decide +kernel) : ¬ m.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h.1) with e|e <;> omega

set_option maxRecDepth 30000 in
section
set_option maxHeartbeats 16000000 in
section
private theorem case12 : ¬ (f 12).Prime :=
  factor (f 12) 251

private theorem case20 : ¬ (f 20).Prime :=
  factor (f 20) 239

private theorem case36 : ¬ (f 36).Prime :=
  factor (f 36) 569

private theorem case52 : ¬ (f 52).Prime :=
  factor (f 52) 20183

private theorem case60 : ¬ (f 60).Prime :=
  factor (f 60) 19

private theorem case76 : ¬ (f 76).Prime :=
  composite (f 76) 2200 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem case84 : ¬ (f 84).Prime :=
  factor (f 84) 2371

private theorem case92 : ¬ (f 92).Prime :=
  factor (f 92) 127

private theorem case116 : ¬ (f 116).Prime :=
  factor (f 116) 23

private theorem case124 : ¬ (f 124).Prime :=
  factor (f 124) 73

private theorem case132 : ¬ (f 132).Prime :=
  composite (f 132) 3700 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem case140 : ¬ (f 140).Prime :=
  factor (f 140) 37

private theorem case164 : ¬ (f 164).Prime :=
  composite (f 164) 4500 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem case180 : ¬ (f 180).Prime :=
  factor (f 180) 397

private theorem case196 : ¬ (f 196).Prime :=
  factor (f 196) 19993

private theorem case204 : ¬ (f 204).Prime :=
  composite (f 204) 5600 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem case212 : ¬ (f 212).Prime :=
  composite (f 212) 5800 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem case220 : ¬ (f 220).Prime :=
  factor (f 220) 73

private theorem case236 : ¬ (f 236).Prime :=
  factor (f 236) 2897

private theorem case276 : ¬ (f 276).Prime :=
  factor (f 276) 12007

private theorem case292 : ¬ (f 292).Prime :=
  composite (f 292) 7800 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem case300 : ¬ (f 300).Prime :=
  composite (f 300) 8000 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
private theorem candidates : ∀ i : Fin 301, let m := i.val;
    0 < m → m ≤ 300 → m % 4 = 0 → m % 20 ≠ 8 → m % 42 ≠ 4 → m % 42 ≠ 16 → m % 42 ≠ 22 → m % 42 ≠ 30 → m % 110 ≠ 40 → m % 110 ≠ 64 → m % 156 ≠ 30 → m % 156 ≠ 44 → m % 156 ≠ 108 → m % 272 ≠ 96 → m % 272 ≠ 108 → m % 272 ≠ 244 → m % 272 ≠ 252 → m % 8 = 4 →
    m = 12 ∨ m = 20 ∨ m = 36 ∨ m = 52 ∨ m = 60 ∨ m = 76 ∨ m = 84 ∨ m = 92 ∨ m = 116 ∨ m = 124 ∨ m = 132 ∨ m = 140 ∨ m = 164 ∨ m = 180 ∨ m = 196 ∨ m = 204 ∨ m = 212 ∨ m = 220 ∨ m = 236 ∨ m = 276 ∨ m = 292 ∨ m = 300 := by decide +kernel
end
end

theorem OMA.solution : OMA.R_mo_299705_R1_H1_R1_H2_R1.H1 := by
  intro m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have h := candidates ⟨m,by omega⟩ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  change m = 12 ∨ m = 20 ∨ m = 36 ∨ m = 52 ∨ m = 60 ∨ m = 76 ∨ m = 84 ∨ m = 92 ∨ m = 116 ∨ m = 124 ∨ m = 132 ∨ m = 140 ∨ m = 164 ∨ m = 180 ∨ m = 196 ∨ m = 204 ∨ m = 212 ∨ m = 220 ∨ m = 236 ∨ m = 276 ∨ m = 292 ∨ m = 300 at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [case12, case20, case36, case52, case60, case76, case84, case92, case116, case124, case132, case140, case164, case180, case196, case204, case212, case220, case236, case276, case292, case300]
