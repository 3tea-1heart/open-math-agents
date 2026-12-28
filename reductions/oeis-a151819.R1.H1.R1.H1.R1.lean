import OMAReductions.R_oeis_a151819_R1_H1_R1

-- Credit: @kumagi
namespace OMA.R_oeis_a151819_R1_H1_R1_H1_R1
open OMA.R_oeis_a151819_R1_H1_R1.BrWilson

/-- In a determinant-one interval any strictly intermediate fraction needs
at least the sum of the two denominators. -/
theorem between {a b c d k q : ℕ}
    (hdet : k*q = a*b + 1) (hl : a*d < c*q) (hu : c*b < k*d) : q+b ≤ d := by
  have h := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hl)
  have g := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hu)
  have e := congrArg (fun n : ℕ => n*d) hdet
  linarith only [h, g, e]

/-- For every q in the indicated range with kq = ab + 1, a/q is strictly
below sqrt(N)/(pb), and is optimal from below up to order q+b-1. -/
theorem sweep {N p k b q a : ℕ} (hp : 0 < p)
    (hN : N+1 = (p*k)^2) (hq : 1 < q) (hqN : q^2 ≤ p^2*N)
    (hdet : k*q = a*b+1) :
    (a*(p*b))^2 < N*q^2 ∧
    ∀ c d : ℕ, 0 < d → (c*(p*b))^2 < N*d^2 → a*d < c*q → q+b ≤ d := by
  have hpk : 0 < p*k := Nat.pos_of_ne_zero (by intro h; rw [h] at hN; simp at hN)
  have hqle : q ≤ p*(p*k) := by
    by_contra! h
    have h' := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    rw [mul_pow p (p*k), ← hN] at h'
    nlinarith
  have hab : a*(p*b)+p = p*k*q := by
    linarith only [congrArg (fun n : ℕ => p*n) hdet]
  constructor
  · have ha : 0 < a*(p*b) := by
      have hi := Nat.mul_lt_mul_of_pos_left hq hpk
      have hk : 1 ≤ k := Nat.pos_of_ne_zero (by intro e; simp [e] at hpk)
      have hle := Nat.mul_le_mul_left p hk
      nlinarith only [hi, hle, hab]
    have h1 := Nat.mul_le_mul_right q hqle
    have h2 : (a*(p*b)+p)^2 = (N+1)*q^2 := by rw [hab, mul_pow (p*k), hN]
    nlinarith only [h1, h2, Nat.mul_pos hp ha, congrArg (fun n : ℕ => p*n) hab]
  · intro c d hd hc hl
    apply between hdet hl
    by_contra! he
    have h := Nat.pow_le_pow_left (Nat.mul_le_mul_left p he) 2
    have heq : (p*(k*d))^2 = (N+1)*d^2 := by rw [← mul_assoc, mul_pow (p*k), hN]
    have hd2 := Nat.pow_pos hd (n := 2)
    linarith only [hc, h, heq, hd2]

/-- A residue of px which agrees everywhere with one of the two obvious
signs would lift to a divisibility too large for x. -/
theorem mixed {N p x b : ℕ} (hp : 0 < p) (hx : 1 < x) (hN : N+1 = x^2)
    (hd : b^2 ∣ N) (hs : 16*p^4*(N+1) < b^4) :
    ¬ p*x ≡ p [MOD b] ∧ ¬ b ∣ p*x+p := by
  have bound (y : ℕ) (h1 : 0 < y) (h2 : y ≤ x+1) (h3 : b^2 ∣ 2*p^2*y) : False := by
    have hle := Nat.le_of_dvd (by positivity) h3
    have hle' : b^2 ≤ 4*p^2*x := hle.trans (by
      have hh := Nat.mul_le_mul_left (2*p^2) (show y ≤ 2*x by omega)
      linarith)
    have hh := Nat.pow_le_pow_left hle' 2
    rw [hN] at hs
    linarith only [hs, hh]
  have hbase : b^2 ∣ p^2*N := dvd_mul_of_dvd_right hd _
  constructor
  · intro h
    have hle : p ≤ p*x := by simpa using Nat.mul_le_mul_left p hx.le
    have hd' := (Nat.modEq_iff_dvd' hle).mp h.symm
    have he : (p*x-p)^2 + 2*p^2*(x-1) = p^2*N := by
      rw [← Nat.mul_sub_one]
      have hxx : x = (x-1)+1 := by omega
      have hnn : (x-1)^2 + 2*(x-1) = N := by nlinarith [congrArg (fun n : ℕ => n^2) hxx]
      rw [← hnn]
      ring
    apply bound (x-1) (by omega) (by omega)
    exact (Nat.dvd_add_iff_right (pow_dvd_pow_of_dvd hd' 2)).mpr (he.symm ▸ hbase)
  · intro h
    have he : p^2*N + 2*p^2*(x+1) = (p*x+p)^2 := by
      linarith only [congrArg (fun n : ℕ => p^2*n) hN]
    apply bound (x+1) (by omega) le_rfl
    apply (Nat.dvd_add_iff_right hbase).mpr
    rw [he]
    exact pow_dvd_pow_of_dvd h 2

/-- A uniform factorial growth estimate independent of primality. -/
def H1 : Prop := ∀ m : ℕ, 512 ≤ m →
    16*(2*m+1)^4*((2*m).factorial+1) < m.factorial^4

/-- Break a run of optimal lower approximations to sqrt(N)/(pb).
For each mixed root r, at some order q+b-1 with q = tb+r the best
strict lower approximation cannot have denominator q. All tests use
integer comparisons, and the range of t is bounded without a square root. -/
def H2 : Prop := ∀ p : ℕ, 1024 < p → p.Prime → p^2 ∣ (p-1).factorial+1 →
    let N := (p-1).factorial
    let b := ((p-1)/2).factorial
    ∀ r : ℕ, r < b → r^2 ≡ p^2 [MOD b] → ¬ r ≡ p [MOD b] → ¬ b ∣ r+p →
      ∃ t : ℕ, 0 < t ∧
        let q := t*b+r
        q^2 ≤ p^2*N ∧ ∀ a : ℕ, (a*(p*b))^2 < N*q^2 →
          ∃ c d : ℕ, 0 < d ∧ d < q+b ∧ (c*(p*b))^2 < N*d^2 ∧ a*d < c*q

theorem main : H1 → H2 → OMA.R_oeis_a151819_R1_H1_R1.H1 := by
  intro growth gap p hlarge hp hw k hk
  let m := (p-1)/2
  let b := m.factorial
  let N := (p-1).factorial
  let x := p*k
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨u, hu⟩ := hodd
  have hm : 512 ≤ m := by dsimp [m]; omega
  have hpm : 2*m = p-1 := by dsimp [m]; omega
  have hb : 1 < b := lt_of_lt_of_le (by omega : 1 < m) (Nat.self_le_factorial m)
  have hN : N+1 = x^2 := by
    have hd : p ∣ N+1 := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hw
    change (N+1)/p = p*k^2 at hk
    rw [← Nat.div_mul_cancel hd, hk]
    dsimp [x]
    ring
  have hx : 1 < x := by
    have hn : 0 < N := Nat.factorial_pos _
    by_contra! h
    nlinarith
  have hbN : b^2 ∣ N := by
    have he := Nat.choose_mul_factorial_mul_factorial (show m ≤ p-1 by omega)
    rw [show p-1-m = m by omega] at he
    exact ⟨(p-1).choose m, by dsimp [N, b]; rw [← he]; ring⟩
  have hs : 16*p^4*(N+1) < b^4 := by
    have g := growth m hm
    rw [show 2*m+1 = p by omega, hpm] at g
    exact g
  obtain ⟨hplus,hminus⟩ := mixed hp.pos hx hN hbN hs
  let r := (p*x)%b
  have hr : r ≡ p*x [MOD b] := Nat.mod_mod _ _
  have hmod : x^2 ≡ 1 [MOD b] := by
    rw [← hN]
    have hbn : b ∣ N := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hbN
    simpa using (Nat.modEq_zero_iff_dvd.mpr hbn).add_right 1
  have hr2 : r^2 ≡ p^2 [MOD b] := by
    apply (hr.pow 2).trans
    rw [mul_pow]
    simpa using hmod.mul_left (p^2)
  have hrp : ¬ r ≡ p [MOD b] := fun h => hplus (hr.symm.trans h)
  have hrn : ¬ b ∣ r+p := by
    intro h
    exact hminus (Nat.modEq_zero_iff_dvd.mp
      ((hr.symm.add_right p).trans (Nat.modEq_zero_iff_dvd.mpr h)))
  obtain ⟨t,ht,hqN,breaks⟩ := gap p hlarge hp hw r (Nat.mod_lt _ (by omega : 0 < b))
    hr2 hrp hrn
  let q := t*b+r
  have hq : 1 < q := by
    have hle : b ≤ t*b := by simpa using Nat.mul_le_mul_right b ht
    dsimp [q]; omega
  have hqr : q ≡ r [MOD b] := by
    simp [Nat.ModEq, q]
  have hkr : k*q ≡ 1 [MOD b] := by
    apply ((hqr.trans hr).mul_left k).trans
    rw [show k*(p*x) = x^2 by dsimp [x]; ring]
    exact hmod
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [x, h] at hx)
  have hkq : 0 < k*q := Nat.mul_pos hk0 (by omega)
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' hkq).mp hkr.symm
  have hdet : k*q = a*b+1 := by rw [mul_comm a b]; omega
  obtain ⟨low,optimal⟩ := sweep hp.pos hN hq hqN hdet
  obtain ⟨c,d,hd,hsmall,hc,hbetter⟩ := breaks a low
  exact (not_lt_of_ge (optimal c d hd hc hbetter)) hsmall

end OMA.R_oeis_a151819_R1_H1_R1_H1_R1
