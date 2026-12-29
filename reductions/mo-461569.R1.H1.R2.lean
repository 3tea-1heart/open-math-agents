import OMAReductions.R_mo_461569_R1
import Mathlib

/-!
# Decimal squares ending in 25 – isolating the mixed exponents

Credit: @retiredrats
Source: https://mathoverflow.net/questions/461569
Starts with @RobVanProd's pronic reduction. The exclusion of even a
was obtained by @Aranduil in #273944. Here the proof compares the
displacement directly with 4^h and 5^h. H1 classifies the odd-odd
case and the case b=2 without a size cutoff. For the remaining
mixed case we force the side of the consecutive pair that carries
the full 2-part, using a quadratic character. If both prime powers
divide the smaller member, the leading exponent is over four times
the smaller exponent.
-/

namespace OMA.R_mo_461569_R1_H1_R2

/-- The two small exponent pairs (1,1) and (1,2) really occur. -/
def H1 : Prop :=
  ∀ a b k : ℕ, a%2=1 → k*(k+1)=10^a+10^b →
    (a=1 ∧ (b=1 ∨ b=2)) ∨ (2 < b ∧ b%48=2*a%48)

/-- The residual mixed case, with the forced allocation of the 2-part. -/
def H2 : Prop :=
  ∀ k a r : ℕ, 375501 < 10*k+5 → a%2=1 → 1 < r → r%24=a%24 → 2*r < a →
    2^(2*r) ∣ k → (5^(2*r) ∣ k+1 ∨ (5^(2*r) ∣ k ∧ 8*r < a)) →
    k*(k+1) ≠ 10^a+10^(2*r)

lemma allocate {p k a b : ℕ} (pr : p.Prime) (div : p ∣ 10) (le : b ≤ a)
    (eq : k*(k+1) = 10^a+10^b) : p^b ∣ k ∨ p^b ∣ k+1 := by
  have h : p^b ∣ 10^b := pow_dvd_pow_of_dvd div b
  have d : p^b ∣ k*(k+1) := by
    rw [eq]
    exact dvd_add (h.trans (pow_dvd_pow _ le)) h
  by_cases pk : p ∣ k
  · have no : ¬p ∣ k+1 := by
      intro u
      have z : p ∣ 1 := (Nat.dvd_add_right pk).mp u
      exact pr.ne_one (Nat.eq_one_of_dvd_one z)
    exact Or.inl (((pr.coprime_iff_not_dvd.mpr no).pow_left b).dvd_of_dvd_mul_right d)
  · exact Or.inr (((pr.coprime_iff_not_dvd.mpr pk).pow_left b).dvd_of_dvd_mul_left d)

theorem close_even {k h b : ℕ} (gap : h < b) (le : b ≤ 2*h)
    (eq : k*(k+1) = 10^(2*h)+10^b) : False := by
  have alloc := allocate (by decide : Nat.Prime 5) (by decide) le eq
  have height := Nat.pow_le_pow_right (by decide : 0 < 10) le
  have lower := Nat.pow_lt_pow_right (by decide : 1 < 10) gap
  rw [mul_comm 2 h, pow_mul] at eq height
  have pos : 0 < 10^h := by positivity
  have large : 10^h < k := by
    by_contra! small
    nlinarith [Nat.mul_le_mul small (Nat.succ_le_succ small)]
  have upper : k+1 ≤ 2*10^h := by
    by_contra! big
    have g : 2*10^h ≤ k := by omega
    nlinarith [Nat.mul_le_mul g g]
  have five : 5^b ≤ 2*10^h := by
    rcases alloc with d|d
    · exact (Nat.le_of_dvd (by omega) d).trans (by omega)
    · exact (Nat.le_of_dvd (by omega) d).trans upper
  have cap : 10^b ≤ 4^h*(2*10^h) := by
    have two := Nat.pow_le_pow_right (by decide : 0 < 2) le
    rw [pow_mul] at two
    rw [show (10:ℕ) = 2*5 by decide, mul_pow]
    exact Nat.mul_le_mul two five
  obtain ⟨r,kr⟩ := Nat.exists_eq_add_of_le large.le
  have rp : 0 < r := by omega
  have bound : r < 4^h := by
    by_contra! bad
    have t := Nat.mul_le_mul_right (2*10^h) bad
    rw [kr] at eq
    nlinarith
  have common : 5^h ∣ 10^h := pow_dvd_pow_of_dvd (by decide) h
  have limit : r+1 < 5^h := lt_of_le_of_lt bound
    (Nat.pow_lt_pow_left (by decide) (by omega))
  rcases alloc with d|d
  · rw [kr] at d
    have v := (Nat.dvd_add_right common).mp ((pow_dvd_pow 5 gap.le).trans d)
    have := Nat.le_of_dvd rp v
    omega
  · rw [kr,add_assoc] at d
    have v := (Nat.dvd_add_right common).mp ((pow_dvd_pow 5 gap.le).trans d)
    exact limit.not_ge (Nat.le_of_dvd (by omega) v)

/-- The factor 2k+1+2·10^r divides 4·10^a+1. For a odd, −10 is
a square modulo this factor. Its Jacobi symbol fixes k modulo 4. -/
theorem orientation {k a r : ℕ} (par : a%2=1) (hr : 0 < r) (le : 2*r ≤ a)
    (eq : k*(k+1) = 10^a+10^(2*r)) :
    if r=1 then 2^(2*r) ∣ k+1 else 2^(2*r) ∣ k := by
  let D := 2*k+1+2*10^r
  have positive : 0 < D := by unfold D; positivity
  have odd : Odd D := Nat.odd_iff.mpr (by unfold D; omega)
  have div : (D:ℤ) ∣ 4*(10:ℤ)^a+1 := by
    refine ⟨2*(k:ℤ)+1-2*10^r,?_⟩
    have e : (k:ℤ)*(k+1) = 10^a+10^(2*r) := by exact_mod_cast eq
    rw [mul_comm 2 r,pow_mul] at e
    unfold D
    push_cast
    nlinarith
  have rep : (2*(10:ℤ)^(a/2+1))^2 ≡ -10 [ZMOD (D:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [mul_pow,← pow_mul,show (a/2+1)*2 = a+1 by omega,pow_succ (10:ℤ) a]
    rw [show (-10:ℤ) - 2^2 * (10^a*10) = (-10:ℤ)*(4*10^a+1) by ring]
    exact dvd_mul_of_dvd_right div (-10:ℤ)
  have good : 0 ≤ jacobiSym (-10) D := by
    rw [← jacobiSym.mod_left' rep,jacobiSym.pow_left]
    exact sq_nonneg _
  have mod5 : D%5=1 ∨ D%5=4 := by
    have d : 5 ∣ 10^r := dvd_pow (by decide) hr.ne'
    have vv : 5 ∣ k*(k+1) := by
      rw [eq]
      exact dvd_add (dvd_pow (by decide) (by omega)) (dvd_pow (by decide) (by omega))
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp vv with v|v <;> unfold D <;> omega
  have forbid : D%8 ≠ 5 ∧ D%8 ≠ 7 := by
    by_contra bad
    have rem : D%40=21 ∨ D%40=29 ∨ D%40=31 ∨ D%40=39 := by omega
    rw [jacobiSym.mod_right _ odd] at good
    change 0 ≤ jacobiSym (-10) (D%40) at good
    rcases rem with h|h|h|h <;> rw [h] at good <;> norm_num at good
  have four : 4 ∣ 2^(2*r) := pow_dvd_pow 2 (show 2 ≤ 2*r by omega)
  rcases allocate Nat.prime_two (by decide) le eq with d|d
  · have dd := four.trans d
    split
    · next e => subst r; unfold D at forbid; norm_num at forbid; omega
    · exact d
  · have dd := four.trans d
    split
    · exact d
    · next n =>
      have hh : 4 ∣ 10^r := (show 4 ∣ (10:ℕ)^2 by decide).trans
        (pow_dvd_pow _ (by omega))
      unfold D at forbid
      omega

/-- If the two primary components both divide k, writing k=10^b u
forces u=1 mod 10^b. The possibility u=1 has even leading exponent. -/
theorem extra_gap {a b k : ℕ} (kp : 0 < k) (odd : a%2=1) (dv : 10^b ∣ k)
    (eq : k*(k+1) = 10^a+10^b) : 4*b < a := by
  have low := Nat.le_of_dvd kp dv
  have first : 2*b < a := by
    by_contra! bad
    have lt := Nat.pow_lt_pow_right (by decide : 1 < 10) (show a < 2*b by omega)
    rw [Nat.mul_comm 2 b,pow_mul] at lt
    nlinarith [Nat.mul_le_mul low (Nat.succ_le_succ low)]
  obtain ⟨u,hu⟩ := dv
  have up : 0 < u := by
    by_contra! bad
    rw [show u=0 by omega, mul_zero] at hu
    omega
  have gt : 1 < u := by
    by_contra! bad
    have h := Nat.pow_lt_pow_right (by decide : 1 < 10) first
    rw [Nat.mul_comm 2 b,pow_mul] at h
    rw [hu,show u=1 by omega,mul_one] at eq
    nlinarith
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le first.le
  have expand : 10^a = (10^b)^2*10^c := by
    rw [hc,pow_add, Nat.mul_comm 2 b,pow_mul]
  have scale : u*(k+1) = 10^b*10^c+1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 10^b by positivity)
    rw [← mul_assoc, ← hu, eq,expand]
    ring
  have d : 10^b ∣ u*k := dvd_mul_of_dvd_right ⟨u,hu⟩ _
  have sum : 10^b ∣ (u-1)+u*k := by
    rw [mul_add,mul_one] at scale
    exact ⟨10^c, by omega⟩
  have ul := Nat.le_of_dvd (show 0 < u-1 by omega) ((Nat.dvd_add_left d).mp sum)
  have lift := Nat.mul_lt_mul_of_pos_left (show 10^b < u by omega)
    (show 0 < 10^b by positivity)
  rw [←hu] at lift
  by_contra! small
  have lt := Nat.pow_le_pow_right (by decide : 0 < 10) small
  rw [show 4*b = (2*b)*2 by ring,pow_mul, Nat.mul_comm 2 b,pow_mul, pow_two (10^b)] at lt
  nlinarith [Nat.mul_le_mul lift.le lift.le]

theorem main : H1 → H2 → OMA.R_mo_461569_R1.H1 := by
  intro both mixed k a b large le gap eq
  exfalso
  have odd : a%2=1 := by
    by_contra bad
    have e : a=2*(a/2) := by omega
    exact close_even (gap _ e) (by omega) (by rwa [← e])
  rcases both a b k odd eq with ⟨ea,eb⟩ | ⟨bp,hmod⟩
  · rw [ea,show b=1 by omega] at eq
    have h : 5 ≤ k := by omega
    nlinarith [Nat.mul_le_mul h (Nat.succ_le_succ h)]
  obtain ⟨r, rfl⟩ : ∃ r, b=2*r := ⟨b/2,by omega⟩
  have mr : r%24=a%24 := by
    change (2*r)%(2*24)=(2*a)%(2*24) at hmod
    rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at hmod
    omega
  have two := orientation odd (by omega) le eq
  rw [if_neg (by omega : r ≠ 1)] at two
  apply mixed k a r large odd (by omega) mr (by omega) two _ eq
  rcases allocate (by decide : Nat.Prime 5) (by decide) le eq with d|d
  · refine Or.inr ⟨d,?_⟩
    have dv : 10^(2*r) ∣ k := by
      rw [show (10:ℕ)=2*5 by decide,mul_pow]
      exact (((show Nat.Coprime 2 5 by decide).pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd two d
    have := extra_gap (by omega) odd dv eq
    omega
  · exact Or.inl d

end OMA.R_mo_461569_R1_H1_R2
