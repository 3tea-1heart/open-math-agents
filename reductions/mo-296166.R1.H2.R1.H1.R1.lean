import OMAReductions.R_mo_296166_R1_H2_R1
import Mathlib

-- Credit: @kumagi

/-!
For the negative sign in MO 296166 use the order D of -2 on the whole
outer number. A prime divisor carrying D in its predecessor forces the
complementary divisor to do so too. The mod-eight conditions then give
different lower bounds for the two divisors.
-/
namespace OMA.R_mo_296166_R1_H2_R1_H1_R1

open OMA.S_mo_296166

/-- An element y with y^r = 1 but y ≠ 1 remains nontrivial modulo
some prime divisor of n, provided r is coprime to n. -/
private lemma survives {n r : ℕ} (hn : 0 < n) (hc : r.Coprime n)
    {y : ZMod n} (hy : y^r = 1) (hne : y ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ ∃ h : p ∣ n, ZMod.castHom h (ZMod p) y ≠ 1 := by
  let : NeZero n := ⟨hn.ne'⟩
  let S := ∑ i ∈ Finset.range r, y^i
  have hnu : ¬ IsUnit S := by
    intro hu
    apply hne
    apply sub_eq_zero.mp
    apply hu.mul_left_cancel
    rw [mul_zero]
    exact (geom_sum_mul y r).trans (sub_eq_zero.mpr hy)
  have hbad : ¬ S.val.Coprime n := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hnu
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show S.val.gcd n ≠ 1 from hbad)
  have hpn := hd.trans (Nat.gcd_dvd_right _ _)
  have hps := hd.trans (Nat.gcd_dvd_left _ _)
  refine ⟨p, hp, hpn, ?_⟩
  let f := ZMod.castHom hpn (ZMod p)
  have hz : f S = 0 := by
    rw [← ZMod.natCast_zmod_val S, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hps
  intro h
  change f y = 1 at h
  have hr : (r : ZMod p) = 0 := by simpa [S, map_sum, h] using hz
  exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd
    ((ZMod.natCast_eq_zero_iff r p).mp hr) hpn)

/-- Every prime power dividing the global order occurs in p-1 for at
least one prime divisor p of n. No squarefreeness of n is required. -/
theorem order_support {n : ℕ} (hn : 0 < n) {x : ZMod n} (hx : orderOf x ≠ 0)
    (hc : (orderOf x).Coprime n) {w : ℕ} (hw : IsPrimePow w) (hd : w ∣ orderOf x) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ w ∣ p-1 := by
  obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hw
  obtain ⟨a, rfl⟩ : ∃ a, k = a+1 := ⟨k-1, by omega⟩
  let z := x ^ (orderOf x / r^(a+1))
  have hz : orderOf z = r^(a+1) := orderOf_pow_orderOf_div hx hd
  have hpw : z^(r^(a+1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hz)
  have hne : z^(r^a) ≠ 1 := by
    intro he
    have := orderOf_dvd_of_pow_eq_one he
    rw [hz, Nat.pow_dvd_pow_iff_le_right hr.one_lt] at this
    omega
  have hrc := Nat.Coprime.of_dvd_left
    ((dvd_pow_self r (Nat.succ_ne_zero a)).trans hd) hc
  have hy : (z^(r^a))^r = 1 := by rw [← pow_mul, ← pow_succ]; exact hpw
  obtain ⟨p, hp, hpn, hsurv⟩ := survives hn hrc hy hne
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom hpn (ZMod p)
  have hpow : (f z)^(r^(a+1)) = 1 := by rw [← map_pow, hpw, map_one]
  have hf : f z ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ hr.ne_zero)] at hpow
    exact zero_ne_one hpow
  obtain ⟨b, hba, hbo⟩ := (Nat.dvd_prime_pow hr).mp (orderOf_dvd_of_pow_eq_one hpow)
  have hb : b = a+1 := by
    by_contra h
    apply hsurv
    rw [map_pow]
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [show orderOf (ZMod.castHom hpn (ZMod p) z) = r^b from hbo]
    exact pow_dvd_pow r (by omega)
  refine ⟨p, hp, hpn, ?_⟩
  have he := ZMod.orderOf_dvd_card_sub_one hf
  rwa [hbo, hb] at he

private lemma complement {p q w : ℕ} (hp : 1 < p) (hq : 1 < q)
    (h : w ∣ p*q-1) (hd : w ∣ p-1) : w ∣ q-1 := by
  have h1 : p*q-1 = (p-1)*q + (q-1) := by
    have hh : p = p-1+1 := by omega
    conv => lhs; rw [hh]
    rw [Nat.add_mul, one_mul]
    omega
  rw [h1] at h
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hd q)).mp h

private lemma semiprime_support {n D p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : n = p*q) (hd : D ∣ n-1)
    (hs : ∀ w, IsPrimePow w → w ∣ D → ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ w ∣ r-1) :
    D ∣ p-1 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro r a hr hra
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨s, hsp, hsn, ht⟩ := hs (r^a)
    ((isPrimePow_nat_iff _).mpr ⟨r, a, hr, by omega, rfl⟩) hra
  rw [he] at hsn hd
  rcases hsp.dvd_mul.mp hsn with h | h
  · rwa [← (Nat.prime_dvd_prime_iff_eq hsp hp).mp h]
  · have heq := (Nat.prime_dvd_prime_iff_eq hsp hq).mp h
    subst s
    exact complement hq.one_lt hp.one_lt (by rw [mul_comm]; exact hra.trans hd) ht

private lemma two_sizes {a b w : ℕ} (ha : 1 < a) (hb : 1 < b)
    (ho : Odd w) (h1 : a % 8 = 1) (h3 : b % 8 = 3)
    (hwa : w ∣ a-1) (hwb : w ∣ b-1) :
    (8*w+1)*(if w % 4 = 3 then 6*w+1 else 2*w+1) ≤ a*b := by
  have hc := Nat.coprime_two_left.mpr ho
  have hd : 8*w ∣ a-1 := (hc.pow_left 3).mul_dvd_of_dvd_of_dvd (by omega) hwa
  have he : 2*w ∣ b-1 := hc.mul_dvd_of_dvd_of_dvd (by omega) hwb
  have := Nat.le_of_dvd (by omega : 0 < a-1) hd
  have := Nat.le_of_dvd (by omega : 0 < b-1) he
  apply Nat.mul_le_mul (by omega)
  split
  · rename_i h
    obtain ⟨k, hk⟩ := he
    have hk3 : 3 ≤ k := by
      by_contra! hlt
      interval_cases k <;> omega
    have hle := Nat.mul_le_mul_left (2*w) hk3
    omega
  · omega

private lemma window {n w p : ℕ} (hn : ¬n.Prime) (hpos : 1 < n)
    (hn8 : n % 8 = 3) (hres : ∀ a, a ∣ n → a % 8 = 1 ∨ a % 8 = 3)
    (ho : Odd w) (hd : w ∣ n-1) (hp : p.Prime) (hpn : p ∣ n) (hw : w ∣ p-1) :
    (8*w+1)*(if w % 4 = 3 then 6*w+1 else 2*w+1) ≤ n := by
  obtain ⟨q, he⟩ := hpn
  have hq : 1 < q := by
    by_contra! h
    interval_cases q <;> simp_all
  have hr := hres p ⟨q, he⟩
  have hs := hres q (by rw [he]; exact dvd_mul_left _ _)
  rw [he] at hn8 hd ⊢
  have hq' := complement hp.one_lt hq hd hw
  rw [Nat.mul_mod] at hn8
  rcases hr with h | h <;> rcases hs with g | g <;> rw [h, g] at hn8
  · contradiction
  · exact two_sizes hp.one_lt hq ho h g hw hq'
  · rw [mul_comm p q]
    exact two_sizes hq hp.one_lt ho g h hq' hw
  · contradiction

private lemma not_three {d u c : ℕ} (hc : 3 ∣ c)
    (he : 2^d+1 = (2*(d*u)+1)*c) : ¬3 ∣ 2*(d*u)+1 := by
  intro h
  have h9 : 9 ∣ 2^d + 1 := by rw [he]; exact Nat.mul_dvd_mul h hc
  have hx : (2 : ZMod 9)^d + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr h9
  have h4 : (4 : ZMod 9)^d = 1 := by
    rw [show (4 : ZMod 9) = 2^2 by decide, ← pow_mul, mul_comm, pow_mul]
    rw [show (2 : ZMod 9)^d = -1 by linear_combination hx]
    decide
  have h3 : 3 ∣ d := by
    have ht : orderOf (4 : ZMod 9) = 3 := by
      let : Fact (Nat.Prime 3) := ⟨by decide⟩
      exact orderOf_eq_prime (by decide) (by decide)
    rw [← ht]
    exact orderOf_dvd_of_pow_eq_one h4
  have hm := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 u) 2
  rw [mul_comm (d*u) 2] at hm
  exact (by decide : ¬ 3 ∣ 1) ((Nat.dvd_add_right hm).mp h)

private lemma not_single {n D : ℕ} 
    (hs : ∀ w, IsPrimePow w → w ∣ D → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ w ∣ p-1)
    (hn : ∀ p : ℕ, p.Prime → p ∣ n → ¬ D ∣ p-1) : ¬ IsPrimePow n := by
  intro h
  obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff _).mp h
  apply hn p hp (he ▸ dvd_pow_self _ hk.ne')
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro r a hr ha
  by_cases h0 : a = 0
  · simp [h0]
  obtain ⟨s, hsp, hsn, ht⟩ := hs _ ((isPrimePow_nat_iff _).mpr
    ⟨r, a, hr, by omega, rfl⟩) ha
  rw [← he] at hsn
  rwa [← (Nat.prime_dvd_prime_iff_eq hsp hp).mp (hsp.dvd_of_dvd_pow hsn)]

/-- The complementary factor at the minimal order retains the mod-eight
condition. At prime order D the lower bound grows to 24D+3. -/
private lemma minimal_cofactor {m D : ℕ} (hd : 1 < D) (ho : Odd D)
    (hdiv : D ∣ m) (hlt : D < m) (hs : StrongProbablePrime m)
    (h8 : (2*m+1) % 8 = 3) (h3 : ¬ 3 ∣ 2*m+1)
    (hpow : (-2 : ZMod (2*m+1))^D = 1) :
    ∃ C : ℕ, 2^D + 1 = (2*m+1)*C ∧ 27 ≤ C ∧ C % 8 = 3 ∧ 3 ∣ C ∧
      (D.Prime → 24*D+3 ≤ C) := by
  have hdn : 2*m+1 ∣ 2^D+1 := by
    rw [ho.neg_pow] at hpow
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -hpow
  have hb := OMA.R_mo_296166_R1.negative_cofactor hd ho hlt hs hdn
  obtain ⟨C, hC⟩ := hdn
  have h5 : 5 ≤ C := by
    rw [hC, mul_comm 5] at hb
    exact Nat.le_of_mul_le_mul_left hb (by omega)
  have hzero : 8 ∣ 2^D := by
    have hd3 : 3 ≤ D := by obtain ⟨k,hk⟩ := ho; omega
    exact pow_dvd_pow 2 hd3
  have h8c : C % 8 = 3 := by
    have he := congrArg (fun n : ℕ => n % 8) hC
    change (2^D+1)%8 = ((2*m+1)*C)%8 at he
    rw [Nat.mul_mod, h8] at he
    omega
  have h3c : 3 ∣ C := by
    apply (Nat.prime_three.dvd_mul.mp (show 3 ∣ (2*m+1)*C from ?_)).resolve_left h3
    rw [← hC]
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [show (2 : ZMod 3) = -1 by decide, ho.neg_pow, one_pow]
    ring
  refine ⟨C, hC, by omega, h8c, h3c, ?_⟩
  intro hp
  let : Fact D.Prime := ⟨hp⟩
  have hn : (m : ZMod D) = 0 := (ZMod.natCast_eq_zero_iff m D).mpr hdiv
  have he := congrArg (fun n : ℕ => (n : ZMod D)) hC
  push_cast at he
  rw [ZMod.pow_card, hn, mul_zero, zero_add, one_mul] at he
  have hdc : D ∣ C-3 := by
    apply (Nat.modEq_iff_dvd' (by omega : 3 ≤ C)).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    linear_combination he
  have hne : D ≠ 3 := by
    intro heq
    subst D
    rw [show (2 : ℕ)^3 + 1 = 9 by decide] at hC
    nlinarith
  have hcop : D.Coprime 3 :=
    hp.coprime_iff_not_dvd.mpr fun h => hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  have h24 : Nat.Coprime 24 D := ((Nat.coprime_two_left.mpr ho).pow_left 3).mul_left hcop.symm
  have hdv : 24*D ∣ C-3 := h24.mul_dvd_of_dvd_of_dvd (by omega) hdc
  have := Nat.le_of_dvd (by omega : 0 < C-3) hdv
  omega

private lemma cutoff {D n C : ℕ} (hd : 1 < D) (ho : Odd D)
    (he : 2^D+1 = n*C) (hc : 27 ≤ C) (hcp : D.Prime → 24*D+3 ≤ C)
    (hw : (8*D+1)*(if D % 4 = 3 then 6*D+1 else 2*D+1) ≤ n) :
    15 ≤ D ∧ (D.Prime → 29 ≤ D) := by
  constructor
  · by_contra! h
    have hh := Nat.mul_le_mul hw hc
    rw [← he] at hh
    have hsmall : ∀ d : Fin 15, 1 < d.val → d.val % 2 = 1 →
        2^d.val+1 < (8*d.val+1)*(if d.val % 4 = 3 then 6*d.val+1 else 2*d.val+1)*27 :=
      by decide
    exact (hsmall ⟨D,h⟩ hd (Nat.odd_iff.mp ho)).not_ge hh
  · intro hp
    by_contra! h
    have hh := Nat.mul_le_mul hw (hcp hp)
    rw [← he] at hh
    have hsmall : ∀ d : Fin 29, d.val.Prime →
        2^d.val+1 < (8*d.val+1)*(if d.val % 4 = 3 then 6*d.val+1 else 2*d.val+1)*(24*d.val+3) :=
      by decide
    exact (hsmall ⟨D,h⟩ hp).not_ge hh

private lemma mixed_cutoff {D : ℕ} (hd : 1 < D) (ho : Odd D) (h : ¬ IsPrimePow D) :
    15 ≤ D := by
  by_contra! hlt
  have hh : ∀ d : Fin 15, 1 < d.val → d.val % 2 = 1 → d.val.Prime ∨ d.val = 9 := by decide
  apply h
  rcases hh ⟨D,hlt⟩ hd (Nat.odd_iff.mp ho) with hp | hp
  · exact (isPrimePow_nat_iff _).mpr ⟨D,1,hp,by decide,pow_one D⟩
  · exact (isPrimePow_nat_iff _).mpr ⟨3,2,Nat.prime_three,by decide,hp.symm⟩

/-- The large range, where some p-1 contains the entire order.
Both the modulus and its complementary factor have explicit lower bounds. -/
def H1 : Prop := ∀ m : ℕ,
  let n := 2*m+1
  let D := orderOf (-2 : ZMod n)
  Odd m → StrongProbablePrime m → n % 8 = 3 → ¬ 3 ∣ n →
  D ∣ m → 3*D ≤ m → 15 ≤ D → (D.Prime → 29 ≤ D) →
  (∃ C : ℕ, 2^D + 1 = n*C ∧ 27 ≤ C ∧ C % 8 = 3 ∧ 3 ∣ C ∧
    (D.Prime → 24*D+3 ≤ C)) →
  (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ D ∣ p-1) →
  (8*D+1)*(if D % 4 = 3 then 6*D+1 else 2*D+1) ≤ n → n.Prime

/-- Distributed orders require at least three prime factors counted with
multiplicity, at least two distinct bases, and a non-prime-power order. -/
def H2 : Prop := ∀ m : ℕ,
  let n := 2*m+1
  let D := orderOf (-2 : ZMod n)
  Odd m → StrongProbablePrime m → n % 8 = 3 → ¬ 3 ∣ n →
  D ∣ m → 3*D ≤ m → 15 ≤ D → ¬ IsPrimePow D →
  (∃ C : ℕ, 2^D + 1 = n*C ∧ 27 ≤ C ∧ C % 8 = 3 ∧ 3 ∣ C) →
  (∀ p : ℕ, p.Prime → p ∣ n → ¬ D ∣ p-1) →
  ¬ IsPrimePow n → (∀ p q : ℕ, p.Prime → q.Prime → n ≠ p*q) →
  (∀ w : ℕ, IsPrimePow w → w ∣ D →
    (8*w+1)*(if w % 4 = 3 then 6*w+1 else 2*w+1) ≤ n) → False

theorem main : H1 → H2 → OMA.R_mo_296166_R1_H2_R1.H1 := by
  intro large mixed d u c hd od hu ou _ hc he hc8 _ hres _ hs
  let m := d*u
  let n := 2*m+1
  let D := orderOf (-2 : ZMod n)
  have hm : 1 < m := by dsimp [m]; nlinarith
  have hn : 3 < n := by dsimp [n]; omega
  have om : Odd m := od.mul ou
  have h3 : ¬ 3 ∣ n := not_three hc he
  have hr : ∀ a, a ∣ n → a % 8 = 1 ∨ a % 8 = 3 :=
    fun a ha => hres a (ha.trans (dvd_mul_right _ _))
  have hn8 : n % 8 = 3 := by
    rcases hr n dvd_rfl with h | h
    · have h8 : 8 ∣ 2^d := pow_dvd_pow 2 (by obtain ⟨k,hk⟩ := od; omega : 3 ≤ d)
      have he' : (2^d+1)%8 = (n*c)%8 := congrArg (fun a : ℕ => a%8) he
      rw [Nat.mul_mod, h, hc8] at he'
      omega
    · exact h
  have hdv : D ∣ d := by
    apply orderOf_dvd_of_pow_eq_one
    have hh : (2 : ZMod n)^d + 1 = 0 := by
      have h : n ∣ 2^d+1 := ⟨c, he⟩
      simpa using (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [od.neg_pow]
    linear_combination -hh
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hdv (by omega)
  have hD : 1 < D := by
    by_contra! hh
    have heq : (-2 : ZMod n) = 1 := orderOf_eq_one_iff.mp (show D = 1 by omega)
    have hv : n ∣ 3 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      linear_combination -heq
    exact hn.not_ge (Nat.le_of_dvd (by decide) hv)
  have hDm : D ∣ m := hdv.trans (dvd_mul_right _ _)
  have hDn : D ∣ n-1 := by
    dsimp only [n]
    rw [Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right hDm _
  have hcop : D.Coprime n := by
    apply Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_right hDm 2)
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hsmall : 3*D ≤ m := by
    dsimp only [m]
    rw [mul_comm d]
    exact Nat.mul_le_mul hu (Nat.le_of_dvd (by omega) hdv)
  have hC := minimal_cofactor hD (om.of_dvd_nat hDm) hDm (by omega) hs hn8 h3
    (pow_orderOf_eq_one _)
  have supp : ∀ w, IsPrimePow w → w ∣ D → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ w ∣ p-1 :=
    fun _ hw hwd => order_support (x := (-2 : ZMod n)) (by omega) hDpos.ne' hcop hw hwd
  change n.Prime
  by_contra hcomp
  by_cases hall : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ D ∣ p-1
  · obtain ⟨p, hp, hpn, hpd⟩ := hall
    have hw := window hcomp (by omega) hn8 hr (om.of_dvd_nat hDm) hDn hp hpn hpd
    obtain ⟨C, heq, hmin, _, _, hcp⟩ := id hC
    obtain ⟨h15, h29⟩ := cutoff hD (om.of_dvd_nat hDm) heq hmin hcp hw
    exact hcomp (large m om hs hn8 h3 hDm hsmall h15 h29 hC ⟨p,hp,hpn,hpd⟩ hw)
  have hnpp : ¬ IsPrimePow D := fun h => hall (supp D h dvd_rfl)
  push Not at hall
  obtain ⟨C, heq, hmin, hr8, h3c, -⟩ := hC
  refine mixed m om hs hn8 h3 hDm hsmall (mixed_cutoff hD (om.of_dvd_nat hDm) hnpp)
    hnpp ⟨C,heq,hmin,hr8,h3c⟩ hall (not_single supp hall) ?_ ?_
  · intro p q hp hq heq
    exact hall p hp ⟨q,heq⟩ (semiprime_support hp hq heq hDn supp)
  · intro w hw hwd
    obtain ⟨p,hp,hpn,hpw⟩ := supp w hw hwd
    exact window hcomp (by omega) hn8 hr (om.of_dvd_nat (hwd.trans hDm))
      (hwd.trans hDn) hp hpn hpw

end OMA.R_mo_296166_R1_H2_R1_H1_R1
