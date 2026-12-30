import OMAReductions.R_OeisA212844_conjecture_R1_H2_R1
import Mathlib

/-
# A212844: certifying even values and lifting along stable odd parts

Credit: @retiredrats
Source: https://oeis.org/A212844
The parent of @AlfredMelson deals with the even targets through 300.
We extend the finite interval, then remove a family at every dyadic
valuation. No assumption on the location of primes is needed in this
family. The prime extension below adapts our half-value argument in
OeisA212844.conjecture.R2.H2.R2, inspired by the stable-base idea of
@GonShiba-sketch. The files are independent. See also @anywheredoor
(notes 792207 and 793396) for distinct constructions at fixed v.
-/
namespace OMA.R_OeisA212844_conjecture_R1_H2_R1_H1_R2
open OeisA212844

/-- Peeling one copy of p off an index preserves its power residue
modulo the entire p-primary component, including repeated primes. -/
theorem peel {p : ℕ} (hp : p.Prime) (ho : Odd p) (e t : ℕ) :
    2^(p^(e+1)*t+2) ≡ 2^(p^e*t+2) [MOD p^(e+1)] := by
  have phi := Nat.ModEq.pow_totient (ho.coprime_two_left.pow_right (e+1))
  rw [Nat.totient_prime_pow_succ hp] at phi
  have add : p^(e+1)*t+2 = p^e*t+2 + p^e*(p-1)*t := by
    have q := hp.one_lt
    calc
      _ = p^e*((p-1)+1)*t+2 := by rw [Nat.sub_add_cancel q.le, pow_succ]
      _ = _ := by ring
  rw [add, pow_add 2 (p^e*t+2), pow_mul 2 (p^e*(p-1))]
  simpa only [one_pow, mul_one] using (phi.pow t).mul_left (2^(p^e*t+2))

/-- A residue stable at the third multiple is stable at every odd
multiple, still modulo the original index. -/
theorem stable {m : ℕ} (hs : 2^(3*m+2) ≡ 2^(m+2) [MOD m]) (j : ℕ) :
    2^((2*j+1)*m+2) ≡ 2^(m+2) [MOD m] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [show (2*(j+1)+1)*m+2 = 2*m+((2*j+1)*m+2) by ring, pow_add]
    apply (ih.mul_left (2^(2*m))).trans
    rw [← pow_add, show 2*m+(m+2) = 3*m+2 by ring]
    exact hs

/-- The new prime need not be coprime to the old modulus. -/
theorem transfer {m p : ℕ} (hm : 0 < m) (hs : 2^(3*m+2) ≡ 2^(m+2) [MOD m])
    (hp : p.Prime) (ho : Odd p) :
    2^(m*p+2) ≡ 2^(m+2) [MOD m*p] := by
  have base : 2^(m*p+2) ≡ 2^(m+2) [MOD m] := by
    obtain ⟨j,hj⟩ := ho
    rw [mul_comm m p,hj]
    exact stable hs j
  obtain ⟨e,t,ht,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have prod : m*p = p^(e+1)*t := by rw [he,pow_succ]; ring
  rw [prod]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((hp.coprime_iff_not_dvd.mpr ht).pow_left _)).mp
  constructor
  · rw [he]
    exact peel hp ho e t
  · rw [← prod]
    exact base.of_dvd (he.symm ▸ dvd_mul_left _ _ : t ∣ m)

theorem lift_prime {m p k : ℕ} (hm : 0 < m) (hs : 2^(3*m+2) ≡ 2^(m+2) [MOD m])
    (hp : p.Prime) (ho : Odd p) (lt : k < m*p)
    (cong : 2^(m+2) ≡ k [MOD m*p]) : a (m*p) = k :=
  Nat.mod_eq_of_modEq ((transfer hm hs hp ho).trans cong) lt

/-- A finite test at an odd part d. Only primes p with p*d ≤ h
can prevent the quotient argument from giving a large enough index. -/
theorem realize {h v d : ℕ} (odd : Odd h) (fits : (
    let m := 2^v*d
    Odd d ∧ 4^m ≡ 1 [MOD d] ∧ 2^(m+2) ≡ 2^v*h [MOD d] ∧
      2^v*h + m < 2^(m+2) ∧
      ∀ p : ℕ, p.Prime → Odd p → p*d ≤ h → ¬ 2^(m+2) ≡ 2^v*h [MOD m*p])) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = 2^v*h := by
  let m := 2^v*d
  obtain ⟨od,per,hit,big,clear⟩ := fits
  have dp : 0 < d := od.pos
  have mp : 0 < m := Nat.mul_pos (by positivity) dp
  have vp : v < m :=
    lt_of_lt_of_le (Nat.lt_two_pow_self (n:=v)) (Nat.le_mul_of_pos_right _ dp)
  have div2 : 2^(v+1) ∣ 2^(m+2) := pow_dvd_pow _ (by omega)
  have zd : 2^(m+2) ≡ 0 [MOD 2^v] :=
    Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow _ (Nat.le_succ v)).trans div2)
  have cp : Nat.Coprime (2^v) d := od.coprime_two_left.pow_left v
  have stableM : 2^(3*m+2) ≡ 2^(m+2) [MOD m] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
    constructor
    · exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))).trans zd.symm
    · rw [show 3*m+2 = 2*m+(m+2) by ring,pow_add,pow_mul]
      change 4^m * 2^(m+2) ≡ 2^(m+2) [MOD d]
      have e : 4^m ≡ 1 [MOD d] := per
      simpa only [one_mul] using e.mul_right (2^(m+2))
  have hitM : 2^(m+2) ≡ 2^v*h [MOD m] := by
    exact (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
      ⟨zd.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm,hit⟩
  change 2^v*h + m < 2^(m+2) at big
  obtain ⟨Q,q⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 2^v*h ≤ 2^(m+2))).mp hitM.symm
  have gt : 1 < Q := by
    by_contra! bad
    have := Nat.mul_le_mul_left m bad
    omega
  have parity : Odd Q := by
    have dv : 2 ∣ h+d*Q := by
      have d2 : 2^v*2 ∣ 2^v*(h+d*Q) := by
        rw [←pow_succ,mul_add,←mul_assoc]
        exact q ▸ div2
      exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^v) d2
    rcases Nat.even_or_odd Q with he|ho
    · have v2 : 2 ∣ d*Q := dvd_mul_of_dvd_right (even_iff_two_dvd.mp he) _
      have u := (Nat.dvd_add_left v2).mp dv
      rw [Nat.odd_iff] at odd
      omega
    · exact ho
  obtain ⟨p,prime,div⟩ := Nat.exists_prime_and_dvd gt.ne'
  have op : Odd p := parity.of_dvd_nat div
  have c : 2^(m+2) ≡ 2^v*h [MOD m*p] := by
    rw [q]
    exact Nat.add_modEq_left_iff.mpr (Nat.mul_dvd_mul_left _ div)
  have larger : h < p*d := by
    by_contra! bad
    exact clear p prime op bad c
  have lt := Nat.mul_lt_mul_of_pos_left larger (by positivity : 0 < 2^v)
  rw [Nat.mul_comm p d,←Nat.mul_assoc] at lt
  exact ⟨m*p,Nat.mul_pos mp prime.pos,lift_prime mp stableM prime op lt c⟩

/-- If h < 3d there is no prime to test. An even period suffices,
and h is allowed to be either smaller or larger than d. -/
theorem short_interval {h v d : ℕ} (odd : Odd h) (od : Odd d)
    (small : h < 3*d) (per : 4^(2^v*d) ≡ 1 [MOD d])
    (hit : 2^(2^v*d+2) ≡ 2^v*h [MOD d]) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = 2^v*h := by
  apply realize odd (d:=d)
  refine ⟨od,per,hit,?_,?_⟩
  · have a := Nat.mul_lt_mul_of_pos_left small (by positivity : 0 < 2^v)
    have b := Nat.lt_two_pow_self (n:=2^v*d)
    rw [pow_add _ _ 2]
    nlinarith
  · intro p prime op le
    have lb : 3 ≤ p := by have := prime.two_le; rw [Nat.odd_iff] at op; omega
    have := Nat.mul_le_mul_right d lb
    omega

/-- Every odd d > 1 with d dividing 4^d - 1 gives the value 8d+4. -/
theorem eight_plus_four {d : ℕ} (od : Odd d) (big : 1 < d)
    (period : 4^d ≡ 1 [MOD d]) : ∃ n : ℕ, 1 ≤ n ∧ a n = 8*d+4 := by
  rw [show 8*d+4 = 2^2*(2*d+1) by ring]
  apply short_interval (show Odd (2*d+1) from ⟨d,rfl⟩) od (by omega)
  · rw [mul_comm (2^2) d,pow_mul]
    simpa only [one_pow] using period.pow (2^2)
  · have base : 2^(2^2*d) ≡ 1 [MOD d] := by
      rw [show 2^2*d=2*(d*2) by ring,pow_mul, pow_mul]
      simpa using period.pow 2
    rw [pow_add]
    have tail : 2*d+1 ≡ 1 [MOD d] := by simp [Nat.ModEq,Nat.add_mod]
    exact (base.mul_right _).trans (by simpa only [one_mul,mul_one] using (tail.symm.mul_left (2^2)))

theorem three_tower (j : ℕ) : 4^(3^j) ≡ 1 [MOD 3^j] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    have p : 1 ≤ 4^(3^j) := Nat.succ_le_of_lt (by positivity)
    obtain ⟨q,hq⟩ := (Nat.modEq_iff_exists_eq_add p).mp ih.symm
    have per : 4^(3^j) ≡ 1 [MOD 3] := by
      simpa using (show 4 ≡ 1 [MOD 3] by decide).pow (3^j)
    have dvd : 3 ∣ (4^(3^j))^2+4^(3^j)+1 := by
      apply Nat.modEq_zero_iff_dvd.mp
      exact (((per.pow 2).add per).add_right 1).trans (by decide)
    obtain ⟨w,hw⟩ := dvd
    rw [pow_succ,pow_mul]
    have eq : (4^(3^j))^3=1+3^j*3*(q*w) := by
      calc
        _ = 1+3^j*q*((4^(3^j))^2+4^(3^j)+1) := by rw [hq]; ring
        _ = _ := by rw [hw]; ring
    rw [eq]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)

theorem explicit_family (j : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = 8*3^(j+1)+4 :=
  eight_plus_four ((show Odd 3 by decide).pow) (by
    rw [pow_succ]
    have : 0 < 3^j := by positivity
    omega) (three_tower _)

/-- At each positive dyadic valuation we hit some target whose
odd part belongs to [d,3d). Taking d = 3^j makes these
intervals disjoint for a fixed v. The chosen index strictly extends
the base index 2^v*d, which is itself too small. -/
theorem one_in_each_interval {v d : ℕ} (hv : 0 < v) (od : Odd d)
    (per : 4^d ≡ 1 [MOD d]) :
    ∃ h : ℕ, Odd h ∧ d ≤ h ∧ h < 3*d ∧
      2^v*h ≡ 4 [MOD d] ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = 2^v*h := by
  have dp : 0 < d := od.pos
  have tot := Nat.totient_pos.mpr dp
  have large : v ≤ v*d.totient := Nat.le_mul_of_pos_right _ tot
  let x := 2^(v*d.totient-v)*4
  have inv : 2^v*x ≡ 4 [MOD d] := by
    dsimp [x]
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le large,mul_comm v d.totient,pow_mul]
    simpa only [one_pow,one_mul] using
      ((Nat.ModEq.pow_totient od.coprime_two_left).pow v).mul_right 4
  let r := x%d
  have lt : r < d := Nat.mod_lt _ dp
  have rep : ∃ h : ℕ, Odd h ∧ d ≤ h ∧ h < 3*d ∧ h ≡ x [MOD d] := by
    rcases Nat.even_or_odd r with ev|ov
    · exact ⟨d+r,od.add_even ev,by omega,by omega,
        (Nat.add_modEq_left).trans (Nat.mod_modEq _ _)⟩
    · have e : 2*d+r ≡ r [MOD d] := by simp [Nat.ModEq,Nat.add_mod]
      exact ⟨2*d+r,(even_two.mul_right d).add_odd ov,by omega,by omega,
        e.trans (Nat.mod_modEq _ _)⟩
  obtain ⟨h,oh,le,small,rh⟩ := rep
  have h4 := (rh.mul_left (2^v)).trans inv
  refine ⟨h,oh,le,small,h4,short_interval oh od small ?_ ?_⟩
  · rw [mul_comm (2^v) d,pow_mul]
    simpa only [one_pow] using per.pow (2^v)
  · have e : 2^v*d = 2*(d*2^(v-1)) := by
      conv_lhs => rw [show v=v-1+1 by omega,pow_succ]
      ring
    rw [pow_add,e,pow_mul,pow_mul]
    have z : (4^d)^(2^(v-1)) ≡ 1 [MOD d] := by
      simpa only [one_pow] using per.pow (2^(v-1))
    exact (z.mul_right 4).trans (by rw [one_mul]; exact h4.symm)

theorem tower_intervals (v j : ℕ) (hv : 0 < v) :
    ∃ h : ℕ, Odd h ∧ 3^j ≤ h ∧ h < 3^(j+1) ∧
      2^v*h ≡ 4 [MOD 3^j] ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = 2^v*h := by
  rw [pow_succ, mul_comm (3^j) 3]
  exact one_in_each_interval hv ((show Odd 3 by decide).pow) (three_tower _)

/-- Finite window, including the small cases from the parent. -/
def H1 : Prop := ∀ k : ℕ, 2 ∣ k → k ≤ 10000 →
    k ≠ 4794 →
    ∃ n : ℕ, 1 ≤ n ∧ a n = k

/-- The single outstanding target of the finite window. -/
def H2 : Prop := ∃ n : ℕ, 1 ≤ n ∧ a n = 4794

/-- Large odd parts above the threshold for which no stable base
passes the small-prime exclusion test. -/
def H3 : Prop := ∀ h v : ℕ, Odd h → 13 ≤ h → 0 < v → 10000 < 2^v*h →
    2^(2^v+2-v) ≤ h →
    ¬ (v = 1 ∧ ∃ t : ℕ, 2 ≤ t ∧ h = 5^t-2) →
    ¬ (v = 3 ∧ ∃ t : ℕ, 3 ≤ t ∧ h = (9^t+1)/2) →
    (∀ d : ℕ, ¬ (
      let m := 2^v*d
      Odd d ∧ 4^m ≡ 1 [MOD d] ∧ 2^(m+2) ≡ 2^v*h [MOD d] ∧
        2^v*h + m < 2^(m+2) ∧
        ∀ p : ℕ, p.Prime → Odd p → p*d ≤ h → ¬ 2^(m+2) ≡ 2^v*h [MOD m*p])) →
    ∃ n : ℕ, 1 ≤ n ∧ a n = 2^v*h

theorem main : H1 → H2 → H3 → OMA.R_OeisA212844_conjecture_R1_H2_R1.H1 := by
  intro table few tail h v oh lo pos _ threshold ex1 ex3
  by_cases small : 2^v*h ≤ 10000
  · have even : 2 ∣ 2^v*h := dvd_mul_of_dvd_left (dvd_pow_self _ pos.ne') _
    by_cases listed : 2^v*h = 4794
    · rw [listed]
      exact few
    · exact table _ even small (by omega)
  by_cases fits : ∃ d : ℕ, (
    let m := 2^v*d
    Odd d ∧ 4^m ≡ 1 [MOD d] ∧ 2^(m+2) ≡ 2^v*h [MOD d] ∧
      2^v*h + m < 2^(m+2) ∧
      ∀ p : ℕ, p.Prime → Odd p → p*d ≤ h → ¬ 2^(m+2) ≡ 2^v*h [MOD m*p])
  · obtain ⟨d,good⟩ := fits
    exact realize oh good
  exact tail h v oh lo pos (by omega) threshold ex1 ex3 fun d hd => fits ⟨d,hd⟩

end OMA.R_OeisA212844_conjecture_R1_H2_R1_H1_R2
