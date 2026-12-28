import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1_H1_R1

-- Credit: @ErwinTxp
-- Source: OEIS A056777, bounded p and endpoint pattern (2,1) versus (3,1,1).
-- Compare sigma(n)+phi(n)-2n at the two endpoints to force r > p.
-- The common divisor r^2 then divides one of p^2*(p-1) ± 12.
-- Only the complementary divisor needs enumeration. No bound on q, s or t.

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace ThreeOneOne

-- For p < r a square divisor r² has a complementary factor at most p.
-- Gate the square-root test on divisibility to keep kernel reduction small.
private def test (p N k : ℕ) : Bool :=
  if N % k = 0 then
    let y := N / k
    let u := Nat.sqrt y
    decide (u^2 ≠ y ∨ u ≤ p ∨ ¬ u.Prime)
  else true

private def row (p : ℕ) : Bool :=
  if p.Prime ∧ 3 ≤ p then
    let x := p^2 * (p-1)
    (List.range (p+1)).all fun k => test p (x+12) k && test p (x-12) k
  else true

set_option maxHeartbeats 1800000 in
private theorem allRows : (List.range 301).all row = true := by
  decide +kernel

private theorem sound {p r N : ℕ} (hr : r.Prime) (hp : 3 ≤ p) (hpr : p < r)
    (hN : 0 < N) (hu : N ≤ p^2 * (p-1) + 12)
    (good : ∀ k ≤ p, test p N k = true) : ¬ r^2 ∣ N := by
  rintro ⟨k,hk⟩
  have hkpos : k ≠ 0 := by
    intro he
    rw [he, mul_zero] at hk
    omega
  have hkbound : k ≤ p := by
    by_contra! h
    have he : p-1+2 = p+1 := by omega
    have hsq : 9 ≤ p^2 := Nat.pow_le_pow_left hp 2
    have hbot : p^2*(p+1) ≤ N :=
      hk.symm ▸ Nat.mul_le_mul (Nat.pow_le_pow_left hpr.le 2) h
    rw [← he, Nat.mul_add] at hbot
    omega
  have hd : k ∣ N := ⟨r^2, by rw [hk, mul_comm]⟩
  have hdiv : N / k = r^2 := (Nat.eq_div_of_mul_eq_left hkpos hk.symm).symm
  have hc := good k hkbound
  simp only [test, Nat.mod_eq_zero_of_dvd hd, if_true, hdiv, Nat.sqrt_eq',
    decide_eq_true_eq] at hc
  rcases hc with h|h|h
  · exact h rfl
  · exact hpr.not_ge h
  · exact h hr

private theorem obstruction {p r : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hb : p ≤ 300)
    (hr : r.Prime) (hpr : p < r) :
    ¬ r^2 ∣ (p^2*(p-1)+12) * (p^2*(p-1)-12) := by
  let x := p^2 * (p-1)
  have hx : 18 ≤ x :=
    Nat.mul_le_mul (Nat.pow_le_pow_left h3 2) (by omega : 2 ≤ p-1)
  have hw := List.all_eq_true.mp allRows p (List.mem_range.mpr (by omega))
  rw [row, if_pos ⟨hp,h3⟩] at hw
  have hw' (k : ℕ) (hk : k ≤ p) : test p (x+12) k = true ∧ test p (x-12) k = true :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp hw k (List.mem_range.mpr (by omega)))
  have hp1 : ¬ r^2 ∣ x+12 :=
    sound hr h3 hpr (by omega) le_rfl (fun k hk => (hw' k hk).1)
  have hp2 : ¬ r^2 ∣ x-12 :=
    sound hr h3 hpr (by omega) (Nat.le_trans (Nat.sub_le x 12) (Nat.le_add_right x 12))
      (fun k hk => (hw' k hk).2)
  intro hd
  by_cases h : r ∣ x+12
  · have h' : ¬r ∣ x-12 := by
      intro he
      have h24 := Nat.dvd_sub h he
      rw [show x+12-(x-12) = 24 by omega] at h24
      have h4 := (hr.dvd_factorial (n := 4)).mp (by rw [show Nat.factorial 4 = 24 by decide]; exact h24)
      have hne : r ≠ 4 := by
        intro eq
        exact (by decide : ¬ Nat.Prime 4) (eq ▸ hr)
      omega
    exact hp1 (((hr.coprime_iff_not_dvd.mpr h').pow_left 2).dvd_of_dvd_mul_right hd)
  · exact hp2 (((hr.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left hd)

private theorem compareSums {p q r s t : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (ht : 2 ≤ t) (hgap : p^2*q ≤ r^3*s*t+12)
    (he : 2*p+q = (r+1)*s*t + (2*r^2+r+1)*(s+t) + 2*r^3+r) :
    p < r := by
  by_contra! h
  have hr4 : 4 ≤ r^2 := Nat.pow_le_pow_left hr 2
  have haux : r^2*(2*p+q) ≤ p^2*q + r^2*(2*r^3) := by
    by_cases hl : p ≤ r^3
    · have ha := Nat.mul_le_mul_left (r^2) hl
      have hb := Nat.mul_le_mul_right q (Nat.pow_le_pow_left h 2)
      linarith only [ha,hb]
    · have hrr : 2*r^2 ≤ p := calc
        2*r^2 ≤ r*r^2 := Nat.mul_le_mul_right _ hr
        _ = r^3 := by ring
        _ ≤ p := Nat.le_of_not_ge hl
      have h2 : 2*r^2 ≤ p^2 := hrr.trans (by rw [pow_two]; exact Nat.le_mul_self p)
      have ha := Nat.mul_le_mul_left p hrr
      have hb := Nat.mul_le_mul_right q h2
      have hc := Nat.mul_le_mul_left (p^2) hq
      linarith only [ha,hb,hc, Nat.zero_le (r^2*(2*r^3))]
  have hst : 4 ≤ s*t := Nat.mul_le_mul hs ht
  have hlo : r*s*t + 4 + 2*r^3 ≤ 2*p+q := by
    rw [he]
    linarith only [hst, Nat.zero_le ((2*r^2+r+1)*(s+t)), Nat.zero_le r]
  linarith only [hgap, hr4, haux, Nat.mul_le_mul_left (r^2) hlo]

private theorem sigmaP {q : ℕ} (hq : q.Prime) : σ 1 q = 1+q := by
  simpa [Finset.sum_range_succ] using sigma_one_apply_prime_pow (i := 1) hq

private theorem twoOne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    σ 1 (p^2*q) + (p^2*q).totient = 2*(p^2*q) + (2*p+q+1) := by
  have hc := ((Nat.coprime_primes hp hq).mpr hne).pow_left 2
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, Nat.totient_mul hc,
    Nat.totient_prime hq, Nat.totient_prime_pow_succ hp 1, sigmaP hq,
    sigma_one_apply_prime_pow hp]
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
  simp [ha, hb, Finset.sum_range_succ]
  ring

private theorem threeOneOne {r s t : ℕ} (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    r^2 ∣ (r^3*s*t).totient ∧
    σ 1 (r^3*s*t) + (r^3*s*t).totient =
      2*(r^3*s*t) + ((r+1)*s*t + (2*r^2+r+1)*(s+t) + 2*r^3+r+1) := by
  have ha := ((Nat.coprime_primes hr hs).mpr hrs).pow_left 3
  have hb := (((Nat.coprime_primes hr ht).mpr hrt).pow_left 3).mul_left
    ((Nat.coprime_primes hs ht).mpr hst)
  rw [Nat.totient_mul hb, Nat.totient_mul ha, Nat.totient_prime_pow_succ hr 2,
    Nat.totient_prime hs, Nat.totient_prime ht]
  constructor
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  · rw [isMultiplicative_sigma.map_mul_of_coprime hb,
      isMultiplicative_sigma.map_mul_of_coprime ha, sigmaP hs, sigmaP ht,
      sigma_one_apply_prime_pow hr]
    obtain ⟨a,ha'⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne_zero
    obtain ⟨b,hb'⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne_zero
    obtain ⟨c,hc'⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne_zero
    simp [ha', hb', hc', Finset.sum_range_succ]
    ring

end ThreeOneOne

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1_H1_R1.H1 := by
  intro p q m hb hp hq ho _ hpq _ _ _ hgap hφ hσ _ _ hd hm
  obtain ⟨r,s,t,hr,hs,ht,hrs,hrt,hst,rfl⟩ := hm
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rw [Nat.odd_iff] at ho
    omega
  have hl := ThreeOneOne.twoOne hp hq hpq
  obtain ⟨hrφ,hm'⟩ := ThreeOneOne.threeOneOne hr hs ht hrs hrt hst
  have hle : p^2*q ≤ r^3*s*t+12 := by omega
  have hpr : p < r :=
    ThreeOneOne.compareSums hq.two_le hr.two_le hs.two_le ht.two_le hle (by omega)
  have hrm : r^2 ∣ r^3*s*t :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow r (by decide : 2 ≤ 3)) s) t
  exact ThreeOneOne.obstruction hp hp3 hb hr hpr (hd _ hrm hrφ).2
