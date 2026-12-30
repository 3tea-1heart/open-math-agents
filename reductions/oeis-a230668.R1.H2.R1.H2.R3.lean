import OMAReductions.R_oeis_a230668_R1_H2_R1

/-!
For @josephabickel's 19 mod 20 branch put x = m+6. Strip off 5, and
also 3 when present. The remaining factor must be composite and have
no prime factors below 7. In particular the 15p family is completely
excluded: p must divide 32766, and the only possible p after sieving
are 43 and 127. Both make x-6 a multiple of 9.

At each remaining index s > 1 the prime candidates p come from a finite
divisor list for 2^(c*s)-2. Every prime q dividing s must also satisfy
the complementary test with exponent c*p*(s/q).
-/
namespace OMA.R_oeis_a230668_R1_H2_R1_H2_R3
open OMA.S_oeis_a230668

def H1 : Prop :=
  ∀ s p : ℕ, 1 < s → ¬ 2 ∣ s → ¬ 3 ∣ s → ¬ 5 ∣ s →
    p.Prime → 7 ≤ p → p ∣ 2^(5*s)-2 →
    (∀ q : ℕ, q.Prime → q ∣ s → q ∣ 2^(5*p*(s/q))-2) →
    (5*p*s)%20 = 5 → ¬ ∀ i : ℕ, i < 5 → Good (5*p*s-6+2*i)

def H2 : Prop :=
  ∀ s p : ℕ, 1 < s → ¬ 2 ∣ s → ¬ 3 ∣ s → ¬ 5 ∣ s →
    p.Prime → 7 ≤ p → p ∣ 2^(15*s)-2 →
    (∀ q : ℕ, q.Prime → q ∣ s → q ∣ 2^(15*p*(s/q))-2) →
    (15*p*s)%20 = 5 → ¬ ∀ i : ℕ, i < 5 → Good (15*p*s-6+2*i)

theorem fermat {x : ℕ} (g : Good x) : 2^x ≡ 2 [MOD x] := by
  rcases g with h | ⟨h,e⟩
  · let _ : Fact x.Prime := ⟨h⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow, ZMod.pow_card]
  · have a : 2^(x-1) ≡ 1 [MOD x] := e.trans (Nat.mod_eq_of_lt h).symm
    simpa only [← pow_succ, Nat.sub_add_cancel h.le, one_mul] using a.mul_right 2

theorem sieve {x b t : ℕ} (g : Good x) (ht : 0 < t)
    (per : (2^b)^t ≡ 1 [MOD b]) (bad : ∀ j < t, ¬ (2^b)^j ≡ 2 [MOD b]) :
    ¬ b ∣ x := by
  rintro ⟨k,rfl⟩
  have h := (fermat g).of_dvd (dvd_mul_right b k)
  rw [pow_mul] at h
  apply bad (k%t) (Nat.mod_lt _ ht)
  have c : (2^b)^k ≡ (2^b)^(k%t) [MOD b] := by
    calc
      _ = (2^b)^(k%t+t*(k/t)) := by rw [Nat.mod_add_div]
      _ ≡ (2^b)^(k%t) * 1^(k/t) [MOD b] := by
        rw [pow_add,pow_mul]
        exact (per.pow _).mul_left _
      _ = _ := by simp
  exact c.symm.trans h

theorem nine {x : ℕ} (g : Good x) : ¬ 9 ∣ x :=
  sieve (t:=2) g (by decide) (by decide) (by intro j hj; interval_cases j <;> decide)

theorem quarter {x : ℕ} (g : Good x) : ¬ 25 ∣ x :=
  sieve (t:=4) g (by decide) (by decide) (by intro j hj; interval_cases j <;> decide)

theorem strip {x p a : ℕ} (g : Good x) (hp : p.Prime) (ha : 0 < a)
    (e : x = p*a) : p ∣ 2^a-2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := (fermat g).of_dvd (show p ∣ x from ⟨a,e⟩)
  rw [e,pow_mul] at h
  have c := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [Nat.cast_pow, Nat.cast_pow, ZMod.pow_card] at c
  have le : 2 ≤ 2^a := by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha
  rw [← Nat.cast_pow] at c
  exact (Nat.modEq_iff_dvd' le).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp c.symm)

theorem splitFactor {c t : ℕ} (hc : 0 < c) (ht : 1 < t)
    (h2 : ¬ 2 ∣ t) (h3 : ¬ 3 ∣ t) (h5 : ¬ 5 ∣ t) (g : Good (c*t)) :
    ∃ p s : ℕ, t = p*s ∧ p.Prime ∧ 7 ≤ p ∧ p ∣ 2^(c*s)-2 ∧
    (∀ q : ℕ, q.Prime → q ∣ s → q ∣ 2^(c*p*(s/q))-2) := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd ht.ne'
  have big : 7 ≤ p := by
    by_contra! lt
    interval_cases p <;> first | exact absurd hp (by decide) | contradiction
  obtain ⟨s,rfl⟩ := d
  have hs : 0 < s := Nat.pos_of_mul_pos_left (by omega : 0 < p*s)
  refine ⟨p,s,rfl,hp,big,strip g hp (by positivity) (by ring),?_⟩
  intro q hq dq
  apply strip g hq (by have := Nat.div_pos (Nat.le_of_dvd hs dq) hq.pos; positivity)
  calc
    _ = c*p*(q*(s/q)) := by rw [Nat.mul_div_cancel' dq]; ring
    _ = _ := by ring

theorem largePrime {p : ℕ} (hp : p.Prime) (big : 7 ≤ p) (d : p ∣ 32766) :
    p = 43 ∨ p = 127 := by
  rw [show 32766 = 2*3*43*127 by decide] at d
  rcases hp.dvd_mul.mp d with d|d
  · rcases hp.dvd_mul.mp d with d|d
    · have := Nat.le_of_dvd (by decide : 0 < 2*3) d
      omega
    · have h := (by decide : Nat.Prime 43).eq_one_or_self_of_dvd p d
      omega
  · have h := (by decide : Nat.Prime 127).eq_one_or_self_of_dvd p d
    omega

theorem main : H1 → H2 → OMA.R_oeis_a230668_R1_H2_R1.H2 := by
  intro five fifteen m lo res g all
  have a := nine g
  have b := quarter g
  have u := nine (show Good m by simpa using all 0 (by decide))
  by_cases h : 3 ∣ m+6
  · obtain ⟨t,eq⟩ := (show 15 ∣ m+6 by omega)
    have g' : Good (15*t) := eq ▸ g
    obtain ⟨p,s,rfl,hp,big,dp,dq⟩ := splitFactor (by decide : 0 < 15)
      (show 1 < t by omega) (by omega) (by omega) (by omega) g'
    have pos : 0 < s := Nat.pos_of_mul_pos_left (by omega : 0 < p*s)
    have hs : 1 < s := by
      by_contra! le
      have e : s = 1 := by omega
      subst s
      simp only [mul_one] at eq dp
      have := largePrime hp big dp
      omega
    have sd := dvd_mul_left s p
    have h2 : ¬ 2 ∣ s := fun z => (show ¬ 2 ∣ p*s by omega) (dvd_trans z sd)
    have h3 : ¬ 3 ∣ s := fun z => (show ¬ 3 ∣ p*s by omega) (dvd_trans z sd)
    have h5 : ¬ 5 ∣ s := fun z => (show ¬ 5 ∣ p*s by omega) (dvd_trans z sd)
    apply fifteen s p hs h2 h3 h5 hp big dp dq
    · rw [mul_assoc, ← eq]; omega
    · rw [mul_assoc, ← eq, Nat.add_sub_cancel]
      exact all
  · obtain ⟨t,eq⟩ := (show 5 ∣ m+6 by omega)
    have g' : Good (5*t) := eq ▸ g
    obtain ⟨p,s,rfl,hp,big,dp,dq⟩ := splitFactor (by decide : 0 < 5)
      (show 1 < t by omega) (by omega) (by omega) (by omega) g'
    have pos : 0 < s := Nat.pos_of_mul_pos_left (by omega : 0 < p*s)
    have hs : 1 < s := by
      by_contra! le
      have e : s = 1 := by omega
      subst s
      simp only [mul_one] at eq dp
      have fac : p ∣ 2*3*5 := dp
      rcases hp.dvd_mul.mp fac with d|d
      · have := Nat.le_of_dvd (by decide : 0 < 2*3) d
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 5) d
        omega
    have sd := dvd_mul_left s p
    have h2 : ¬ 2 ∣ s := fun z => (show ¬ 2 ∣ p*s by omega) (dvd_trans z sd)
    have h3 : ¬ 3 ∣ s := fun z => (show ¬ 3 ∣ p*s by omega) (dvd_trans z sd)
    have h5 : ¬ 5 ∣ s := fun z => (show ¬ 5 ∣ p*s by omega) (dvd_trans z sd)
    apply five s p hs h2 h3 h5 hp big dp dq
    · rw [mul_assoc, ← eq]; omega
    · rw [mul_assoc, ← eq, Nat.add_sub_cancel]
      exact all

end OMA.R_oeis_a230668_R1_H2_R1_H2_R3

