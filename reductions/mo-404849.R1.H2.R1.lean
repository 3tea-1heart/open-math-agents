import OMAReductions.R_mo_404849_R1

-- Reduction mo-404849.R1.H2.R1 of step mo-404849.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_404849_R1_H2_R1

open ArithmeticFunction

/-!
Suppose divisibility fails at p and write n = p^a m with p not dividing m.
Set h = (k+1)/2. The two factors of the special sum are q^h+1 and
sigma(q^(h-1)). Exactly one factor E absorbs p^(a+1). Call the other T.

In either case q^h cannot divide sigma(p^(2a)), so q^h divides sigma(m^2).
Also T divides 2m^2. Cancelling q^h T gives X sigma(p^(2a)) = Y p^(2a).
Ordinary division of X by Y-X recovers p-1. The remainder must be the
part of X prime to p. This leaves two tests on the smaller cofactor m.
For fixed m the prime powers q^h to test are divisors of sigma(m^2).

The transfer uses the equivalence in desk note 3140652 by @sbkoth.
The product formula and ratio argument build on R1 by @bigdegenenergy.
-/

/-- The repeated prime power lies in q^h+1. -/
def H1 : Prop := ∀ m q h : ℕ, 0 < m → Odd m → m.primeFactors.Nontrivial →
    Nat.Prime q → q % 4 = 1 → Nat.Coprime q m → 0 < h → h % 2 = 1 →
    q ^ h ∣ sigma 1 (m ^ 2) →
    let E := q ^ h + 1
    let T := sigma 1 (q ^ (h - 1))
    T ∣ 2 * m ^ 2 →
    let X := E * (sigma 1 (m ^ 2) / q ^ h)
    let Y := q ^ (h-1) * (2 * m ^ 2 / T)
    let p := X / (Y-X) + 1
    let e := X.factorization p
    X < Y → p.Prime → 3 ≤ p → p.Coprime m → 2 ≤ e → e % 2 = 0 →
    p ^ (e / 2 + 1) ∣ E → X % (Y-X) ≠ X / p ^ e

/-- The repeated prime power lies in the shorter geometric sum. -/
def H2 : Prop := ∀ m q h : ℕ, 0 < m → Odd m → m.primeFactors.Nontrivial →
    Nat.Prime q → q % 4 = 1 → Nat.Coprime q m → 0 < h → h % 2 = 1 →
    q ^ h ∣ sigma 1 (m ^ 2) →
    let E := sigma 1 (q ^ (h - 1))
    let T := q ^ h + 1
    T ∣ 2 * m ^ 2 →
    let X := E * (sigma 1 (m ^ 2) / q ^ h)
    let Y := q ^ (h-1) * (2 * m ^ 2 / T)
    let p := X / (Y-X) + 1
    let e := X.factorization p
    X < Y → p.Prime → 3 ≤ p → p.Coprime m → 2 ≤ e → e % 2 = 0 →
    p ^ (e / 2 + 1) ∣ E → X % (Y-X) ≠ X / p ^ e

lemma special_coprime {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    Nat.Coprime (sigma 1 (q ^ k)) (q ^ k) := by
  apply Nat.Coprime.symm
  apply Nat.Coprime.pow_left
  rw [hq.coprime_iff_not_dvd, sigma_one_apply_prime_pow hq, Finset.sum_range_succ']
  have hd : q ∣ ∑ i ∈ Finset.range k, q ^ (i + 1) :=
    Finset.dvd_sum fun i _ => dvd_pow_self _ (Nat.succ_ne_zero i)
  rw [← Nat.dvd_add_iff_right hd, pow_zero]
  exact hq.not_dvd_one

lemma perfect_product {q k n : ℕ} (hq : Nat.Prime q) (hn : 0 < n)
    (hc : Nat.Coprime q n) (hp : Nat.Perfect (q ^ k * n ^ 2)) :
    sigma 1 (q ^ k) * sigma 1 (n ^ 2) = 2 * (q ^ k * n ^ 2) := by
  rw [← isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left k).pow_right 2),
    sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul
    (Nat.mul_pos (pow_pos hq.pos _) (pow_pos hn _))).mp hp

lemma transfer {A B Q n : ℕ} (hn : 0 < n) (hq : 0 < Q) (hc : Nat.Coprime A Q)
    (he : A * B = 2 * (Q * n ^ 2)) :
    n ∣ B ↔ A ∣ 2 * n := by
  have hA : 0 < A := Nat.pos_of_mul_pos_right (he.symm ▸ (by positivity : 0 < 2 * (Q * n ^ 2)))
  constructor
  · intro h
    apply hc.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_right hn
    rw [show Q * (2 * n) * n = A * B by rw [he]; ring]
    exact Nat.mul_dvd_mul_left A h
  · intro h
    apply Nat.dvd_of_mul_dvd_mul_left hA
    rw [he, show 2 * (Q * n ^ 2) = 2 * n * n * Q by ring]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right h n) _

lemma special_dvd {A B Q n : ℕ} (hc : Nat.Coprime A Q)
    (he : A * B = 2 * (Q * n ^ 2)) : A ∣ 2 * n ^ 2 := by
  apply hc.dvd_of_dvd_mul_left
  rw [show Q * (2 * n ^ 2) = A * B by rw [he]; ring]
  exact dvd_mul_right A B

lemma squarefree_case {q k n : ℕ} (hq : q.Prime) (hn : 0 < n)
    (hc : q.Coprime n) (hp : (q ^ k * n ^ 2).Perfect)
    (hs : Squarefree (sigma 1 (q ^ k))) : n ∣ sigma 1 (n ^ 2) := by
  have he := perfect_product hq hn hc hp
  have ht := special_coprime hq k
  apply (transfer hn (pow_pos hq.pos _) ht he).mpr
  apply (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
  exact (special_dvd ht he).trans ⟨2, by ring⟩

/-- A failed division forces more copies of an odd prime than occur in n. -/
lemma obstruction {A n : ℕ} (hn : 0 < n) (ho : Odd n) (hd : A ∣ 2 * n ^ 2)
    (hbad : ¬ A ∣ 2 * n) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ^ (n.factorization p + 1) ∣ A := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hbad
  push Not at hbad
  obtain ⟨p,k,hp,hk,hnk⟩ := hbad
  have hpk := hk.trans hd
  have hpn : ¬p ^ k ∣ n := fun h => hnk (dvd_mul_of_dvd_right h _)
  have hk' : n.factorization p + 1 ≤ k := by
    rw [hp.pow_dvd_iff_le_factorization hn.ne'] at hpn
    omega
  have hm : p ∣ n := by
    by_contra hh
    have hcop := ((hp.coprime_iff_not_dvd.mpr hh).pow_left k).pow_right 2
    exact hnk (dvd_mul_of_dvd_left (hcop.dvd_of_dvd_mul_right hpk) _)
  have hodd : p ≠ 2 := ho.ne_two_of_dvd_nat hm
  exact ⟨p, hp, hodd, hm, (pow_dvd_pow p hk').trans hk⟩

lemma product_sum {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  have r := geom_sum_mul_add (p - 1) (e + 1)
  rw [Nat.sub_add_cancel hp.one_le] at r
  rwa [sigma_one_apply_prime_pow hp]

/-- If q divides the sum, write q u + 1 = p^(2a+1). The congruence forces u = 1. -/
lemma nonreciprocal {p q a : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (hd : p ^ (a + 1) ∣ q + 1) : ¬ q ∣ sigma 1 (p ^ (2 * a)) := by
  rintro ⟨t, ht⟩
  have hq : p ^ a < q + 1 := by
    apply lt_of_lt_of_le _ (Nat.le_of_dvd (by omega) hd)
    exact pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self a)
  have hq' : p ^ a ≤ q := by omega
  let u := t * (p - 1)
  have he : q * u + 1 = p ^ a * p ^ (a + 1) := by
    rw [← pow_add, show a + (a + 1) = 2 * a + 1 by omega]
    rw [← product_sum hp (2*a), ht, mul_assoc]
  have hu : u < p ^ (a + 1) := by
    by_contra! h
    have := Nat.mul_le_mul hq' h
    omega
  have hh : p ^ (a + 1) ∣ (q + 1) * u - (q * u + 1) := by
    exact Nat.dvd_sub (dvd_mul_of_dvd_left hd _) (he.symm ▸ dvd_mul_left _ _)
  rw [add_mul, one_mul, show q * u + u - (q * u + 1) = u - 1 by omega] at hh
  have hone : 1 < p ^ (a + 1) :=
    one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero a)
  have ut : 1 < u := by
    have ut0 : u ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_add] at he
      have := Nat.le_mul_of_pos_left (p ^ (a + 1)) (pow_pos hp.pos a)
      omega
    have ht0 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr fun h => ut0 (by simp [u,h])
    exact lt_of_lt_of_le (by omega : 1 < p - 1) (Nat.le_mul_of_pos_left _ ht0)
  exact (not_le_of_gt (lt_of_le_of_lt (Nat.sub_le u 1) hu))
    (Nat.le_of_dvd (by omega) hh)

/-- For the other sign the same size estimate would force u + 1 to vanish. -/
lemma nonreciprocal_sub {p v a : ℕ} (hp : p.Prime) (hv : 1 < v)
    (hd : p ^ (a + 1) ∣ v - 1) : ¬ v ∣ sigma 1 (p ^ (2 * a)) := by
  rintro ⟨t, ht⟩
  have hv' : p ^ (a + 1) ≤ v - 1 := Nat.le_of_dvd (by omega) hd
  let u := t * (p - 1)
  have he : v * u + 1 = p ^ (a + 1) * p ^ a := by
    rw [← pow_add, show a + 1 + a = 2 * a + 1 by omega]
    rw [← product_sum hp (2*a), ht, mul_assoc]
  have hu : u < p ^ a := by
    by_contra! h
    have := Nat.mul_le_mul (show p ^ (a + 1) ≤ v by omega) h
    omega
  have hh : p ^ (a + 1) ∣ (v * u + 1) - (v - 1) * u := by
    apply Nat.dvd_sub _ (dvd_mul_of_dvd_left hd _)
    rw [he]
    exact dvd_mul_right _ _
  have ez : (v - 1) * u + u = v * u := by
    rw [← Nat.succ_mul, show (v - 1).succ = v by omega]
  rw [show v * u + 1 - (v - 1) * u = u + 1 by omega] at hh
  exact (not_le_of_gt (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self a)))
    ((Nat.le_of_dvd (by omega) hh).trans hu)

lemma sum_split {q h : ℕ} (hq : q.Prime) (hh : 0 < h) :
    sigma 1 (q ^ (2 * h - 1)) = (q ^ h + 1) * sigma 1 (q ^ (h - 1)) := by
  have hu := product_sum hq (2 * h - 1)
  have hv := product_sum hq (h - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*h), show q ^ (2*h) = q ^ h * q ^ h by rw [two_mul, pow_add]] at hu
  rw [Nat.sub_add_cancel hh] at hv
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq.one_lt)
  rw [mul_assoc (q ^ h + 1)]
  nlinarith only [hu, hv, congrArg (fun t => (q ^ h + 1) * t) hv]

lemma split_coprime {q h p : ℕ} (hq : q.Prime) (hh : 0 < h)
    (h3 : 3 ≤ p) (hx : p ∣ q ^ h + 1) (hy : p ∣ sigma 1 (q ^ (h - 1))) : False := by
  have hv := product_sum hq (h - 1)
  rw [Nat.sub_add_cancel hh] at hv
  have ht := Nat.dvd_sub hx (dvd_mul_of_dvd_left hy (q - 1))
  rw [show q ^ h + 1 - sigma 1 (q ^ (h - 1)) * (q - 1) = 2 by omega] at ht
  have := Nat.le_of_dvd (by decide : 0 < 2) ht
  omega

lemma local_split {q h p r : ℕ} (hq : q.Prime) (hh : 0 < h)
    (hp : p.Prime) (h3 : 3 ≤ p) (hd : p ^ r ∣ sigma 1 (q ^ (2 * h - 1))) :
    p ^ r ∣ q ^ h + 1 ∨ p ^ r ∣ sigma 1 (q ^ (h - 1)) := by
  rw [sum_split hq hh] at hd
  by_cases hx : p ∣ q ^ h + 1
  · have hm := split_coprime hq hh h3 hx
    exact Or.inl (((hp.coprime_iff_not_dvd.mpr hm).pow_left r).dvd_of_dvd_mul_right hd)
  exact Or.inr (((hp.coprime_iff_not_dvd.mpr hx).pow_left r).dvd_of_dvd_mul_left hd)

/-- Of 2h-1 copies of q, at least h must come from one factor. -/
lemma majority {h q s t : ℕ} (hq : q.Prime) (hh : 0 < h)
    (hd : q ^ (2 * h - 1) ∣ s * t) (hs : ¬q ^ h ∣ s) : q ^ h ∣ t := by
  by_contra ht
  have hs0 : s ≠ 0 := by rintro rfl; exact hs (dvd_zero _)
  have ht0 : t ≠ 0 := by rintro rfl; exact ht (dvd_zero _)
  rw [hq.pow_dvd_iff_le_factorization hs0] at hs
  rw [hq.pow_dvd_iff_le_factorization ht0] at ht
  rw [hq.pow_dvd_iff_le_factorization (mul_ne_zero hs0 ht0),
    Nat.factorization_mul hs0 ht0, Finsupp.add_apply] at hd
  omega

lemma missing_contributor {p q a h : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (hq : q.Prime) (hh : 0 < h)
    (hd : p ^ (a+1) ∣ sigma 1 (q ^ (2*h - 1))) :
    ¬ q ^ h ∣ sigma 1 (p ^ (2*a)) := by
  rcases local_split hq hh hp h3 hd with hx | hx
  · exact nonreciprocal hp h3 hx
  have he := product_sum hq (h - 1)
  rw [Nat.sub_add_cancel hh] at he
  have hv : 1 < q ^ h := one_lt_pow₀ hq.one_lt hh.ne'
  apply nonreciprocal_sub hp hv
  rw [← he, Nat.add_sub_cancel]
  exact dvd_mul_of_dvd_left hx _

lemma cofactor_source {p q a h m : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (hq : q.Prime) (hh : 0 < h) (hpm : p.Coprime m)
    (hd : p ^ (a+1) ∣ sigma 1 (q ^ (2*h - 1)))
    (he : sigma 1 (q ^ (2*h - 1)) * sigma 1 ((p ^ a * m) ^ 2) =
      2 * (q ^ (2*h - 1) * (p ^ a * m) ^ 2)) :
    q ^ h ∣ sigma 1 (m ^ 2) := by
  have hqq : q ^ (2*h - 1) ∣ sigma 1 ((p ^ a * m) ^ 2) := by
    apply (special_coprime hq _).symm.dvd_of_dvd_mul_left
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [mul_pow, ← pow_mul, mul_comm a 2,
    isMultiplicative_sigma.map_mul_of_coprime ((hpm.pow_left (2*a)).pow_right 2)] at hqq
  exact majority hq hh hqq (missing_contributor hp h3 hq hh hd)

/-- After cancellation the two terms are t times p^(2a) and its divisor sum. -/
lemma reconstruct {p a X Y : ℕ} (hp : p.Prime) (ha : 0 < a) (hY : 0 < Y)
    (he : X * sigma 1 (p ^ (2*a)) = Y * p ^ (2*a)) :
    X < Y ∧ X / (Y-X) + 1 = p ∧ 0 < X % (Y-X) ∧
      X = X % (Y-X) * p ^ (2*a) := by
  have hdiv : p ^ (2*a) ∣ X := by
    apply (special_coprime hp (2*a)).symm.dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_left _ _
  obtain ⟨t, hXt⟩ := hdiv
  have hX : X = t * p ^ (2*a) := hXt.trans (mul_comm _ _)
  have hYt : Y = t * sigma 1 (p ^ (2*a)) := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (2*a))
    rw [← he, hX]
    ring
  have ht : 0 < t := Nat.pos_of_mul_pos_right (hYt ▸ hY)
  let G := ∑ i ∈ Finset.range (2*a), p ^ i
  have hG : G * (p-1) + 1 = p ^ (2*a) := by
    have hw := geom_sum_mul_add (p - 1) (2*a)
    rw [Nat.sub_add_cancel hp.one_le] at hw
    exact hw
  have hG1 : 1 < G := by
    by_contra! h
    have hsmall := Nat.mul_le_mul_right (p-1) h
    have hpow : p ^ 1 < p ^ (2*a) := Nat.pow_lt_pow_right hp.one_lt (by omega)
    rw [pow_one] at hpow
    have := hp.one_lt
    omega
  have hD : Y - X = t * G := by
    rw [hYt, hX, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, mul_add,
      Nat.add_sub_cancel]
  have hsize : t < Y - X := by
    rw [hD]
    simpa using Nat.mul_lt_mul_of_pos_left hG1 ht
  have hsmall : X = t + (Y-X) * (p-1) := by
    rw [hD, hX, ← hG]
    ring
  have hq : X / (Y-X) = p-1 := by
    conv => lhs; lhs; rw [hsmall]
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hsize, zero_add]
  have hr : X % (Y-X) = t := by
    rw [Nat.mod_eq_sub_mul_div, hq]
    omega
  rw [hr, hq, Nat.sub_add_cancel hp.one_le]
  exact ⟨by omega, rfl, ht, hX⟩

lemma after_strip {p q a k m : ℕ} (hpm : p.Coprime m)
    (he : sigma 1 (q ^ k) * sigma 1 ((p ^ a * m) ^ 2) =
      2 * (q ^ k * (p ^ a * m) ^ 2)) :
    (sigma 1 (q ^ k) * sigma 1 (m ^ 2)) * sigma 1 (p ^ (2*a)) =
      2 * (q ^ k * m ^ 2) * p ^ (2*a) := by
  rw [mul_pow, ← pow_mul, mul_comm a 2,
    isMultiplicative_sigma.map_mul_of_coprime ((hpm.pow_left (2*a)).pow_right 2)] at he
  calc
    _ = sigma 1 (q^k) * (sigma 1 (p^(2*a)) * sigma 1 (m^2)) := by ring
    _ = _ := he.trans (by ring)

lemma normalize {q h p a m E T : ℕ} (hp : p.Prime) (hq : q.Prime) (hh : 0 < h)
    (ht : ¬p ∣ T) (hF : q ^ h ∣ sigma 1 (m ^ 2))
    (hs : sigma 1 (q ^ (2*h-1)) = E*T)
    (hd : sigma 1 (q ^ (2*h-1)) ∣ 2 * (p ^ a * m) ^ 2)
    (he : (sigma 1 (q ^ (2*h-1)) * sigma 1 (m ^ 2)) * sigma 1 (p ^ (2*a)) =
      2 * (q ^ (2*h-1) * m ^ 2) * p ^ (2*a)) :
    T ∣ 2 * m ^ 2 ∧
      (E * (sigma 1 (m ^ 2) / q ^ h)) * sigma 1 (p ^ (2*a)) =
      (q ^ (h-1) * (2 * m ^ 2 / T)) * p ^ (2*a) := by
  have hT : 0 < T := Nat.pos_of_ne_zero (fun t => ht (t.symm ▸ dvd_zero p))
  have hc := (hp.coprime_iff_not_dvd.mpr ht).symm
  have hTdiv : T ∣ 2 * m ^ 2 := by
    apply ((hc.pow_right a).pow_right 2).dvd_of_dvd_mul_left
    rw [show (p ^ a) ^ 2 * (2 * m ^ 2) = 2 * (p ^ a * m) ^ 2 by ring]
    rw [hs] at hd
    exact (dvd_mul_left T E).trans hd
  refine ⟨hTdiv, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hT (pow_pos hq.pos h))
  calc
    _ = (E*T * (q ^ h * (sigma 1 (m ^ 2) / q ^ h))) * sigma 1 (p ^ (2*a)) := by ring
    _ = 2 * (q ^ (2*h-1) * m ^ 2) * p ^ (2*a) := by
      rw [Nat.mul_div_cancel' hF, ← hs, he]
    _ = q ^ (2*h-1) * (2 * m ^ 2) * p ^ (2*a) := by ring
    _ = (q ^ h * q ^ (h-1)) * (T * (2 * m ^ 2 / T)) * p ^ (2*a) := by
      rw [Nat.mul_div_cancel' hTdiv, ← pow_add, show h + (h-1) = 2*h-1 by omega]
    _ = _ := by ring

lemma read_power {p a X Y : ℕ} (hp : p.Prime) (ha : 0 < a) (hY : 0 < Y)
    (hcop : p.Coprime Y) (he : X * sigma 1 (p ^ (2*a)) = Y * p ^ (2*a)) :
    X < Y ∧ X / (Y-X) + 1 = p ∧ X.factorization p = 2*a ∧
      X % (Y-X) = X / p ^ (2*a) := by
  obtain ⟨hxy, hdiv, hr, hex⟩ := reconstruct hp ha hY he
  have hy : Y = X % (Y-X) * sigma 1 (p ^ (2*a)) := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (2*a))
    rw [← he, mul_right_comm _ (sigma 1 (p ^ (2*a))), ← hex]
  have hn : ¬ p ∣ X % (Y-X) := by
    intro he'
    apply (hp.coprime_iff_not_dvd.mp hcop)
    rw [hy]
    exact dvd_mul_of_dvd_left he' _
  refine ⟨hxy,hdiv,?_,(Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _) hex).symm⟩
  calc
    X.factorization p = (X % (Y-X) * p ^ (2*a)).factorization p :=
      congrArg (fun z : ℕ => z.factorization p) hex
    _ = 2*a := by
      rw [Nat.factorization_mul hr.ne' (pow_pos hp.pos _).ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hn, zero_add, Nat.factorization_pow_self hp]

lemma candidate {q h p a m E T : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hq : q.Prime)
    (hh : 0 < h) (ha : 0 < a) (hm : 0 < m) (hpq : p.Coprime q)
    (hpm : p.Coprime m) (ht : ¬p ∣ T) (hF : q ^ h ∣ sigma 1 (m ^ 2))
    (hs : sigma 1 (q ^ (2*h-1)) = E*T)
    (hd : sigma 1 (q ^ (2*h-1)) ∣ 2 * (p ^ a * m) ^ 2)
    (he : (sigma 1 (q ^ (2*h-1)) * sigma 1 (m ^ 2)) * sigma 1 (p ^ (2*a)) =
      2 * (q ^ (2*h-1) * m ^ 2) * p ^ (2*a)) :
    T ∣ 2 * m ^ 2 ∧
      let X := E * (sigma 1 (m ^ 2) / q ^ h)
      let Y := q ^ (h-1) * (2 * m ^ 2 / T)
      X < Y ∧ X / (Y-X) + 1 = p ∧ X.factorization p = 2*a ∧
      X % (Y-X) = X / p ^ (2*a) := by
  obtain ⟨htm,hu⟩ := normalize hp hq hh ht hF hs hd he
  refine ⟨htm, read_power hp ha ?_ ?_ hu⟩
  · have hy : 0 < 2 * m ^ 2 := by positivity
    have ht' : 0 < T := Nat.pos_of_ne_zero (fun t => ht (t.symm ▸ dvd_zero p))
    exact Nat.mul_pos (pow_pos hq.pos _) (Nat.div_pos (Nat.le_of_dvd hy htm) ht')
  · have hp2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun x => by
      have := Nat.le_of_dvd (by decide : 0 < 2) x
      omega
    exact (hpq.pow_right _).mul_right
      (Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd htm) (hp2.mul_right (hpm.pow_right 2)))

lemma no_five (b : ℕ) : ¬ 5 ∣ sigma 1 (3 ^ (2*b)) := by
  intro hd
  have he := product_sum (by decide : Nat.Prime 3) (2*b)
  rw [pow_succ 3 (2*b), pow_mul 3 2 b] at he
  have hd5 : (3 ^ 2) ^ b % 5 = 1 ∨ (3 ^ 2) ^ b % 5 = 4 := by
    clear hd he
    induction b with
    | zero => norm_num
    | succ b ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h|h <;> rw [h] <;> decide
  rw [Nat.dvd_iff_mod_eq_zero, pow_mul 3 2 b] at hd
  norm_num at he hd5 hd
  omega

lemma nine_thirtyone (h : ℕ) (hh : 0 < h)
    (hd : 9 ∣ sigma 1 (5 ^ (2*h - 1))) : 31 ∣ sigma 1 (5 ^ (2*h - 1)) := by
  have he := product_sum (by decide : Nat.Prime 5) (2*h-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*h), pow_mul] at he
  have step (m : ℕ) (hm : (5 ^ 2) ^ 3 % m = 1 % m) :
      (5 ^ 2) ^ h % m = (5 ^ 2) ^ (h % 3) % m := by
    have ha : (5 ^ 2) ^ 3 ≡ 1 [MOD m] := hm
    have hb := ((ha.pow (h / 3)).mul_left ((5 ^ 2) ^ (h % 3)))
    rw [← pow_mul (5^2) 3, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at hb
    exact hb
  have h9 := step 9 (by decide)
  have h31 := step 31 (by decide)
  rw [Nat.dvd_iff_mod_eq_zero] at *
  norm_num at he
  have hu : h % 3 = 0 ∨ h % 3 = 1 ∨ h % 3 = 2 := by omega
  rcases hu with hu|hu|hu <;> rw [hu] at h9 h31 <;> norm_num at h9 h31 <;> omega

lemma sigma53 {h : ℕ} (hh : 0 < h) : 3 ∣ sigma 1 (5 ^ (2*h-1)) := by
  have he := product_sum (by decide : Nat.Prime 5) (2*h-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*h), pow_mul] at he
  have ha : (5 ^ 2) ^ h ≡ 1 ^ h [MOD 3] :=
    Nat.ModEq.pow h (by decide : 5^2 ≡ 1 [MOD 3])
  rw [one_pow] at ha
  change (5^2)^h % 3 = 1 % 3 at ha
  rw [Nat.dvd_iff_mod_eq_zero]
  norm_num at ha he
  omega

lemma sigma137 {h : ℕ} (hh : 0 < h) : 7 ∣ sigma 1 (13 ^ (2*h-1)) := by
  have he := product_sum (by decide : Nat.Prime 13) (2*h-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*h), pow_mul] at he
  have ha : (13 ^ 2) ^ h ≡ 1 ^ h [MOD 7] :=
    Nat.ModEq.pow h (by decide : 13^2 ≡ 1 [MOD 7])
  rw [one_pow] at ha
  change (13^2)^h % 7 = 1 % 7 at ha
  rw [Nat.dvd_iff_mod_eq_zero]
  norm_num at ha he
  omega

lemma bound {p b : ℕ} (hp : p.Prime) (hb : b + 1 ≤ p) (a : ℕ) :
    b * sigma 1 (p ^ a) < (b+1) * p ^ a := by
  have hx : b * sigma 1 (p ^ a) ≤ (p-1) * sigma 1 (p ^ a) :=
    Nat.mul_le_mul_right _ (by omega)
  have hy := product_sum hp a
  rw [pow_succ,mul_comm (sigma 1 (p ^ a))] at hy
  have hw : p ^ a ≤ sigma 1 (p ^ a) := by
    rw [sigma_one_apply_prime_pow hp,Finset.sum_range_succ]
    omega
  have hz := Nat.mul_le_mul_left (p - 1 - b) hw
  rw [Nat.sub_mul (p-1) b (p ^ a), Nat.sub_mul (p-1) b (sigma 1 (p ^ a))] at hz
  have hc : b * p ^ a ≤ (p-1) * p ^ a := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul,one_mul]
  have hq : (p-1) * p ^ a + p ^ a = p ^ a * p := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le, mul_comm]
  omega

lemma three_bound {q p r : ℕ} (hq : q.Prime) (hp : p.Prime) (hr : r.Prime)
    {k i j : ℕ} (he : sigma 1 (q ^ k) * (sigma 1 (p ^ i) * sigma 1 (r ^ j)) =
      2 * (q ^ k * (p ^ i * r ^ j)))
    (u v w : ℕ) (hu : u + 1 ≤ q) (hv : v + 1 ≤ p) (hw : w + 1 ≤ r)
    (hc : (u+1)*(v+1)*(w+1) ≤ 2*u*v*w) : False := by
  have hlt :
      (u * sigma 1 (q ^ k)) * (v * sigma 1 (p ^ i)) * (w * sigma 1 (r ^ j)) <
        ((u+1) * q ^ k) * ((v+1) * p ^ i) * ((w+1) * r ^ j) := by
    have := hq.pos
    have := hp.pos
    exact lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (bound hq hu k).le (bound hp hv i).le))
      (Nat.mul_lt_mul_of_pos_left (bound hr hw j) (by positivity))
  apply (not_le_of_gt hlt)
  calc
    _ = ((u+1)*(v+1)*(w+1)) * (q ^ k * (p ^ i * r ^ j)) := by ring
    _ ≤ (2*u*v*w) * (q ^ k * (p ^ i * r ^ j)) := Nat.mul_le_mul_right _ hc
    _ = (u*v*w) * (2 * (q ^ k * (p ^ i * r ^ j))) := by ring
    _ = _ := by rw [← he]; ring

lemma forced {A t p r a b : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (hp : p.Prime)
    (hr : r.Prime) (hd : A ∣ 2 * (p ^ a * r ^ b) ^ 2) (hA : t ∣ A) :
    t = p ∨ t = r := by
  have hprod := ht.dvd_mul.mp (hA.trans hd)
  have hx : t ∣ p ^ a * r ^ b := by
    apply ht.dvd_of_dvd_pow (n := 2)
    exact hprod.resolve_left (fun h => ((Nat.dvd_prime Nat.prime_two).mp h).elim ht.ne_one ht2)
  rcases ht.dvd_mul.mp hx with hl|hr'
  · exact Or.inl (((Nat.dvd_prime hp).mp (ht.dvd_of_dvd_pow hl)).resolve_left ht.ne_one)
  · exact Or.inr (((Nat.dvd_prime hr).mp (ht.dvd_of_dvd_pow hr')).resolve_left ht.ne_one)

/-- A single prime in m would force three primes in the odd perfect number. The ratio bound and two small congruences exclude this obstruction. -/
lemma many_primes {q h p a m : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hq : q.Prime)
    (hq4 : q % 4 = 1) (hh : 0 < h) (ha : 0 < a) (hm : 0 < m) (ho : Odd m)
    (hpm : p.Coprime m) (hF : q ^ h ∣ sigma 1 (m ^ 2))
    (hd : sigma 1 (q ^ (2*h-1)) ∣ 2 * (p ^ a * m) ^ 2)
    (hbad : p ^ (a+1) ∣ sigma 1 (q ^ (2*h-1)))
    (he : sigma 1 (q ^ (2*h - 1)) * sigma 1 ((p ^ a * m) ^ 2) =
      2 * (q ^ (2*h - 1) * (p ^ a * m) ^ 2)) :
    m.primeFactors.Nontrivial := by
  have hm2 : 2 ≤ m := by
    by_contra! hn
    have h1 : m = 1 := by omega
    have hdiv := (dvd_pow_self q hh.ne').trans hF
    rw [h1, one_pow, isMultiplicative_sigma.map_one] at hdiv
    exact hq.not_dvd_one hdiv
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le hm2).mp
  intro hg
  obtain ⟨r,b,hr,hb,hrb⟩ := (isPrimePow_nat_iff m).mp hg
  subst m
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    have := ho.ne_two_of_dvd_nat (dvd_pow_self r hb.ne')
    omega
  have hne : p ≠ r := fun e =>
    (hp.coprime_iff_not_dvd.mp hpm) (by rw [e]; exact dvd_pow_self _ hb.ne')
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (((hpm.pow_left a).pow_left 2).pow_right 2),
    ← pow_mul, ← pow_mul] at he
  have hbound := three_bound hq hp hr he
  have hqsmall : q < 17 := by
    by_contra! h
    by_cases hb' : p ≥ 5
    · exact hbound 16 4 2 h hb' hr3 (by decide)
    have hpn4 : p ≠ 4 := fun hp4 => (by decide : ¬Nat.Prime 4) (hp4 ▸ hp)
    have hrn4 : r ≠ 4 := fun hr4 => (by decide : ¬Nat.Prime 4) (hr4 ▸ hr)
    exact hbound 16 2 4 h h3 (by omega) (by decide)
  have hq9 : q ≠ 9 := fun e => (by decide : ¬Nat.Prime 9) (e ▸ hq)
  have hq2 := hq.two_le
  rcases (show q = 13 ∨ q = 5 by omega) with rfl|rfl
  · rcases forced (by decide : Nat.Prime 7) (by decide) hp hr hd (sigma137 hh) with hx|hx
    · exact hbound 12 6 2 (by decide) (by omega) hr3 (by decide)
    · exact hbound 12 2 6 (by decide) h3 (by omega) (by decide)
  · have hrn : r ≠ 3 := by
      intro hr'
      subst r
      rw [← pow_mul, mul_comm b 2] at hF
      exact no_five b ((dvd_pow_self 5 hh.ne').trans hF)
    have hp3 : p = 3 := (forced (by decide : Nat.Prime 3) (by decide) hp hr hd
      (sigma53 hh)).resolve_right (Ne.symm hrn) |>.symm
    have h9 : 9 ∣ sigma 1 (5 ^ (2*h-1)) := by
      rw [hp3] at hbad
      exact (pow_dvd_pow 3 (show 2 ≤ a+1 by omega)).trans hbad
    have hr31 := (forced (by decide : Nat.Prime 31) (by decide) hp hr hd
      (nine_thirtyone h hh h9)).resolve_left (by omega)
    exact hbound 4 2 30 (by decide) h3 (by omega) (by decide)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_mo_404849_R1.H2 := by
  intro hp1 hp2 q k n hq hq4 hk4 hn hc ho hperf _
  by_cases sf : Squarefree (sigma 1 (q ^ k))
  · exact squarefree_case hq hn hc hperf sf
  let h := (k + 1) / 2
  have hh : 0 < h := by unfold h; omega
  have hh2 : h % 2 = 1 := by unfold h; omega
  have hk : k = 2*h-1 := by unfold h; omega
  have he := perfect_product hq hn hc hperf
  rw [hk] at he
  have hcq := special_coprime hq (2*h-1)
  have hd := special_dvd hcq he
  have hnodd : Odd n := by
    have hn2 := Nat.Odd.of_mul_right ho
    rw [pow_two] at hn2
    exact Nat.Odd.of_mul_right hn2
  by_contra hfail
  have hx := mt (transfer hn (pow_pos hq.pos _) hcq he).mpr hfail
  obtain ⟨p,hp,hp_ne_two,hpn,hbad⟩ := obstruction hn hnodd hd hx
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  let a := n.factorization p
  let m := n / p ^ a
  have ha : 0 < a := hp.factorization_pos_of_dvd hn.ne' hpn
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hn (Nat.ordProj_dvd n p)) (pow_pos hp.pos _)
  have hpm : p.Coprime m := Nat.coprime_ordCompl hp hn.ne'
  have hpq : p.Coprime q := Nat.Coprime.of_dvd_left hpn hc.symm
  have hqm : q.Coprime m := Nat.Coprime.of_dvd_right
    (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n p)) hc
  have hnm : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  rw [← hnm] at he hd hnodd
  have hmo : Odd m := Nat.Odd.of_mul_right hnodd
  have hF := cofactor_source hp h3 hq hh hpm hbad he
  have hmany := many_primes hp h3 hq hq4 hh ha hm hmo hpm hF hd hbad he
  have hs := after_strip hpm he
  specialize hp1 m q h hm hmo hmany hq hq4 hqm hh hh2 hF
  specialize hp2 m q h hm hmo hmany hq hq4 hqm hh hh2 hF
  have finish : ∀ E T : ℕ,
      ((E = q ^ h + 1 ∧ T = sigma 1 (q ^ (h-1))) ∨
       (E = sigma 1 (q ^ (h-1)) ∧ T = q ^ h + 1)) →
      sigma 1 (q ^ (2*h-1)) = E * T → p ^ (a+1) ∣ E → ¬ p ∣ T → False := by
    intro E T hcase hprod hE ht
    obtain ⟨hT,hxy,hP,htwice,hrem⟩ := candidate hp h3 hq hh ha hm hpq hpm ht hF hprod hd hs
    have htest :
        let X := E * (sigma 1 (m ^ 2) / q ^ h)
        let Y := q ^ (h-1) * (2 * m ^ 2 / T)
        let p := X / (Y-X) + 1
        let e := X.factorization p
        X < Y → p.Prime → 3 ≤ p → p.Coprime m → 2 ≤ e → e % 2 = 0 →
        p ^ (e / 2 + 1) ∣ E → X % (Y-X) ≠ X / p ^ e := by
      rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hp1 hT
      · exact hp2 hT
    dsimp only at htest
    rw [hP, htwice, show 2*a / 2 = a by omega] at htest
    exact htest hxy hp h3 hpm (by omega) (by omega) hE hrem
  rcases local_split hq hh hp h3 hbad with ha' | hb'
  · exact finish _ _ (Or.inl ⟨rfl,rfl⟩) (sum_split hq hh) ha'
      (split_coprime hq hh h3 ((dvd_pow_self p (Nat.succ_ne_zero a)).trans ha'))
  · exact finish _ _ (Or.inr ⟨rfl,rfl⟩) ((sum_split hq hh).trans (mul_comm _ _)) hb'
      (fun ht => split_coprime hq hh h3 ht ((dvd_pow_self p (Nat.succ_ne_zero a)).trans hb'))

end OMA.R_mo_404849_R1_H2_R1
