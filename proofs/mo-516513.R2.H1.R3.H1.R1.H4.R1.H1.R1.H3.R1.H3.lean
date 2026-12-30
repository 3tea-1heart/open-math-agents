import OMAReductions.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1_H3_R1
import Mathlib

/-!
The case where the prime 5 has exact exponent two and 31 divides n.
The cyclotomic 3-adic valuation bound forces an odd-exponent prime p with
p = 485 (mod 972), hence p >= 4373. Lower and upper abundancy bounds then
restrict the remaining two primes to a few tiny intervals and eliminate
all possibilities.
-/

namespace SixPrimeFiveTwo

open Finset ArithmeticFunction

private def geom (p e : ℕ) : ℕ := ∑ i ∈ range (e + 1), p ^ i

private theorem sigma_geom {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d = ∏ p ∈ n.primeFactors, geom p (n.factorization p) := by
  simpa [geom, sigma_one_apply] using
    (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn)

private theorem factor_from_geom {n p q : ℕ} (perf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ geom p (n.factorization p)) : q ∣ n := by
  have h := hd.trans (Finset.dvd_prod_of_mem (fun r => geom r (n.factorization r)) hp)
  rw [← sigma_geom perf.2.ne', (Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf] at h
  exact (hq.dvd_mul.mp h).resolve_left (fun d => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d))

private theorem geom_parity {p : ℕ} (po : p % 2 = 1) (k : ℕ) :
    (∑ i ∈ range k, p ^ i) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, po, one_pow]
    omega

private theorem geom_pos (p e : ℕ) : 0 < geom p e := by
  have h : p ^ (0 : ℕ) ≤ ∑ i ∈ range (e + 1), p ^ i :=
    Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) (by simp)
  exact Nat.succ_le_iff.mp (by simpa [geom] using h)

private theorem geom_three (e : ℕ) : geom 3 e % 3 = 1 := by
  induction e with
  | zero => decide
  | succ e ih =>
    have hg : geom 3 (e + 1) = geom 3 e + 3 ^ (e + 1) :=
      Finset.sum_range_succ _ _
    rw [hg, Nat.add_mod, ih, Nat.pow_mod]
    simp

private theorem geom_neg_one (p : ℕ) (hp : p % 3 = 2) (k : ℕ) :
    geom p (2 * k) % 3 = 1 := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    have hs : geom p (2 * (k + 1)) =
        geom p (2 * k) + p ^ (2 * k + 1) * (1 + p) := by
      unfold geom
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
        sum_range_succ, sum_range_succ, add_assoc, pow_succ p (2 * k + 1), ← mul_one_add]
    rw [hs, Nat.add_mod, ih, Nat.mul_mod]
    have h : (1 + p) % 3 = 0 := by omega
    simp [h]

private theorem val_geom_one {p e : ℕ} (p2 : 2 ≤ p) (h : p % 3 = 1) :
    padicValNat 3 (geom p e) = padicValNat 3 (e + 1) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have va := padicValNat.pow_sub_pow (p := 3) (x := p) (y := 1)
    (by decide) (show 1 < p by omega) (show 3 ∣ p - 1 by omega)
    (show ¬ 3 ∣ p by omega) (n := e + 1) (by omega)
  rw [one_pow, ← geom_sum_mul_of_one_le (by omega : 1 ≤ p)] at va
  change padicValNat 3 (geom p e * (p - 1)) = _ at va
  rw [padicValNat.mul (geom_pos p e).ne' (by omega)] at va
  omega

private def cyclo (p i : ℕ) : ℕ :=
  (p ^ (3 ^ i)) ^ 2 + p ^ (3 ^ i) + 1

private theorem cyclo_prime {p : ℕ} (p2 : 2 ≤ p) (h : p % 3 = 1) (i : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ p ∧ q ∣ cyclo p i := by
  let x := p ^ (3 ^ i)
  have hx : 1 < x := one_lt_pow₀ (by omega : 1 < p) (by positivity)
  have h3x : x % 3 = 1 := by simp [x, Nat.pow_mod p, h]
  have h9 : (x ^ 2 + x + 1) % 9 = 3 := by
    have mod9 : x % 9 % 3 = 1 := by
      simpa [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 9)] using h3x
    have xx : (x ^ 2 + x + 1) % 9 = ((x % 9) ^ 2 + x % 9 + 1) % 9 := by
      exact (show x ≡ x % 9 [MOD 9] from (Nat.mod_modEq x 9).symm).pow 2 |>.add
        ((Nat.mod_modEq x 9).symm) |>.add_right 1
    rw [xx]
    have hlt := Nat.mod_lt x (by decide : 0 < 9)
    interval_cases (x % 9) <;> norm_num at mod9 <;> decide +kernel
  have hx1 : 1 < x ^ 2 + x + 1 := by omega
  have hquot : (x ^ 2 + x + 1) / 3 ≠ 1 := by
    have hxx : 2 ≤ x ^ 2 := by nlinarith
    omega
  obtain ⟨q, pp, hd⟩ := Nat.exists_prime_and_dvd hquot
  have div : q ∣ x ^ 2 + x + 1 := by
    have three : 3 ∣ x ^ 2 + x + 1 := by omega
    exact hd.trans (Nat.div_dvd_of_dvd three)
  have ne3 : q ≠ 3 := by
    intro eq
    subst q
    omega
  have ne2 : q ≠ 2 := by
    intro eq
    subst q
    have hmod : (x ^ 2 + x + 1) % 2 = ((x % 2) ^ 2 + x % 2 + 1) % 2 := by
      exact (show x ≡ x % 2 [MOD 2] from (Nat.mod_modEq x 2).symm).pow 2 |>.add
        ((Nat.mod_modEq x 2).symm) |>.add_right 1
    have hlt := Nat.mod_lt x (by decide : 0 < 2)
    interval_cases (x % 2) <;> norm_num at hmod <;> omega
  have ne5 : q ≠ 5 := by
    intro eq
    subst q
    have hmod : (x ^ 2 + x + 1) % 5 = ((x % 5) ^ 2 + x % 5 + 1) % 5 := by
      exact (show x ≡ x % 5 [MOD 5] from (Nat.mod_modEq x 5).symm).pow 2 |>.add
        ((Nat.mod_modEq x 5).symm) |>.add_right 1
    have hlt := Nat.mod_lt x (by decide : 0 < 5)
    interval_cases (x % 5) <;> norm_num at hmod <;> omega
  have nep : q ≠ p := by
    intro eq
    subst q
    have hxdiv : p ∣ x := dvd_pow_self p (by positivity)
    have hmod : (x ^ 2 + x + 1) % p = 1 := by
      have hxzero : x ≡ 0 [MOD p] := hxdiv.modEq_zero_nat
      have hh := ((hxzero.pow 2).add hxzero).add_right 1
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p)] using hh
    omega
  exact ⟨q, pp, ne2, ne3, ne5, nep, div⟩

private theorem cyclo_pow_one {p q i : ℕ} (div : q ∣ cyclo p i) :
    (p : ZMod q) ^ (3 ^ (i + 1)) = 1 := by
  have hz : (↑(cyclo p i) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr div
  simp only [cyclo, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hz
  rw [pow_succ, pow_mul]
  calc
    _ = ((p : ZMod q) ^ (3 ^ i) - 1) * (((p : ZMod q) ^ (3 ^ i)) ^ 2 +
        (p : ZMod q) ^ (3 ^ i) + 1) + 1 := by ring
    _ = 1 := by rw [hz]; simp

private theorem cyclo_index_ne {p q i j : ℕ} (pp : q.Prime) (ne3 : q ≠ 3)
    (hi : i < j) (di : q ∣ cyclo p i) (dj : q ∣ cyclo p j) : False := by
  have hd : 3 ^ (i + 1) ∣ 3 ^ j := pow_dvd_pow 3 (by omega)
  obtain ⟨a, ha⟩ := hd
  have hz := cyclo_pow_one di
  have eq : (p : ZMod q) ^ (3 ^ j) = 1 := by rw [ha, pow_mul, hz, one_pow]
  have zero : (↑(cyclo p j) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr dj
  simp only [cyclo, Nat.cast_add, Nat.cast_pow, Nat.cast_one, eq, one_pow] at zero
  have h3 : (↑(3 : ℕ) : ZMod q) = 0 := by convert zero using 1; norm_num
  exact ne3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp h3))

private theorem force_small {p q e : ℕ} (pp : q.Prime) (hp : (p : ZMod q) ≠ 1)
    (hpow : (p : ZMod q) ^ (e + 1) = 1) : q ∣ geom p e := by
  let _ : Fact q.Prime := ⟨pp⟩
  have hm := geom_sum_mul (p : ZMod q) (e + 1)
  rw [hpow, sub_self] at hm
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa [geom, Nat.cast_sum] using (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hp)

private theorem cyclo_val_ne_one {p q i : ℕ} (pp : q.Prime) (ne3 : q ≠ 3)
    (div : q ∣ cyclo p i) : (p : ZMod q) ^ (3 ^ i) ≠ 1 := by
  intro h
  have zero : (↑(cyclo p i) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr div
  simp only [cyclo, Nat.cast_add, Nat.cast_pow, Nat.cast_one, h, one_pow] at zero
  have h3 : (↑(3 : ℕ) : ZMod q) = 0 := by convert zero using 1; norm_num
  exact ne3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp h3))

private theorem cyclo_residue {p q i : ℕ} (pp : q.Prime) (ne3 : q ≠ 3)
    (div : q ∣ cyclo p i) : q % 3 = 1 := by
  let _ : Fact q.Prime := ⟨pp⟩
  let a : ZMod q := (p : ZMod q) ^ (3 ^ i)
  have h3 : a ^ 3 = 1 := by
    simpa only [a, ← pow_mul, ← pow_succ] using cyclo_pow_one div
  have h0 : a ≠ 0 := by
    intro eq
    simp [eq] at h3
  have h1 : a ≠ 1 := cyclo_val_ne_one pp ne3 div
  have ho : orderOf a = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h3)).resolve_left
      (fun he => h1 (orderOf_eq_one_iff.mp he))
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
  rw [ho] at hd
  have := pp.two_le
  omega

private theorem cyclo_forces_prime {n p m k q i : ℕ} (perf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) (hm : 0 < m) (he : n.factorization p + 1 = m * k)
    (pp : q.Prime) (q2 : q ≠ 2) (q3 : q ≠ 3)
    (hd : 3 ^ (i + 1) ∣ k) (div : q ∣ cyclo (p ^ m) i) :
    q ∈ n.primeFactors ∧ q ≠ p := by
  have h1 := cyclo_val_ne_one pp q3 div
  have np : (p : ZMod q) ≠ 1 := by
    intro h
    exact h1 (by simp [h])
  have ne : q ≠ p := by
    intro eq
    subst q
    let _ : Fact p.Prime := ⟨pp⟩
    have hz := cyclo_pow_one div
    rw [Nat.cast_pow, ZMod.natCast_self, zero_pow hm.ne', zero_pow (by positivity)] at hz
    exact zero_ne_one hz
  obtain ⟨j, hj⟩ := hd
  have hpow : (p : ZMod q) ^ (n.factorization p + 1) = 1 := by
    rw [he, hj, ← mul_assoc, pow_mul, pow_mul]
    have hh := cyclo_pow_one div
    push_cast at hh
    rw [hh, one_pow]
  have qn := factor_from_geom perf hp pp q2 (force_small pp np hpow)
  exact ⟨Nat.mem_primeFactors.mpr ⟨pp, qn, perf.2.ne'⟩, ne⟩

private theorem cap_cyclo {n p m k : ℕ} (perf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) (hm : 0 < m) (he : n.factorization p + 1 = m * k)
    (base : 2 ≤ p ^ m) (res : p ^ m % 3 = 1)
    (s : Finset ℕ)
    (inside : ∀ q i, q.Prime → q ≠ 3 → q ≠ 5 → q ∈ n.primeFactors → q ≠ p →
      q ∣ cyclo (p ^ m) i → q ∈ s) :
    padicValNat 3 k ≤ s.card := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_contra! bad
  have kpos : k ≠ 0 := by rintro rfl; simp at he
  have dvd : 3 ^ (s.card + 1) ∣ k := (padicValNat_dvd_iff_le kpos).mpr (by omega)
  choose q hq using fun i : Fin (s.card + 1) => cyclo_prime base res i
  have inj : Function.Injective q := by
    intro i j eq
    rcases lt_trichotomy i j with lt | eq' | gt
    · exact False.elim (cyclo_index_ne (hq i).1 (hq i).2.2.1 lt
        (hq i).2.2.2.2.2 (eq.symm ▸ (hq j).2.2.2.2.2))
    · exact eq'
    · exact False.elim (cyclo_index_ne (hq j).1 (hq j).2.2.1 gt
        (hq j).2.2.2.2.2 (eq ▸ (hq i).2.2.2.2.2))
  have sub : Finset.univ.image q ⊆ s := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨pp, q2, q3, q5, _, qd⟩ := hq i
    have dd : 3 ^ (i.val + 1) ∣ k := (pow_dvd_pow 3 (by have := i.isLt; omega)).trans dvd
    obtain ⟨qm, qp⟩ := cyclo_forces_prime perf hp hm he pp q2 q3 dd qd
    exact inside (q i) i pp q3 q5 qm qp qd
  have hb := card_le_card sub
  rw [card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at hb
  omega

private theorem prime_residue_ne_zero {n p : ℕ} (hp : p ∈ n.primeFactors) (ne : p ≠ 3) :
    p % 3 ≠ 0 := fun e =>
  ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors hp)).mp
    (Nat.dvd_of_mod_eq_zero e)).symm

private theorem exponent_even_of_special {n p q : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q)
    (eq : Odd (n.factorization q)) : Even (n.factorization p) := by
  let g : ℕ → ℕ := fun r => geom r (n.factorization r)
  have hd (r : ℕ) (hr : r ∈ n.primeFactors) (hodd : Odd (n.factorization r)) : 2 ∣ g r := by
    have nr : r ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hr))
    have rmod := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hr).odd_of_ne_two nr)
    have hmod := geom_parity rmod (n.factorization r + 1)
    have := Nat.odd_iff.mp hodd
    change 2 ∣ ∑ i ∈ range (n.factorization r + 1), r ^ i
    omega
  by_contra ne
  have dp := hd p hp (Nat.not_even_iff_odd.mp ne)
  have dq := hd q hq eq
  have hp' : p ∈ n.primeFactors.erase q := mem_erase.mpr ⟨hne, hp⟩
  have all := Nat.mul_dvd_mul dq (dp.trans (Finset.dvd_prod_of_mem g hp'))
  rw [Finset.mul_prod_erase n.primeFactors g hq] at all
  change 4 ∣ ∏ r ∈ n.primeFactors, geom r (n.factorization r) at all
  rw [← sigma_geom perf.2.ne', (Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf] at all
  have := Nat.odd_iff.mp odd
  omega

private theorem val_neg_one_odd {p e : ℕ} (pp : 2 ≤ p) (res : p % 3 = 2) (odd : Odd e) :
    padicValNat 3 (geom p e) = padicValNat 3 (p + 1) + padicValNat 3 ((e + 1) / 2) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let k := (e + 1) / 2
  have ho := Nat.odd_iff.mp odd
  have hk : e + 1 = 2 * k := by dsimp [k]; omega
  have kpos : k ≠ 0 := by omega
  have non : ¬ 3 ∣ p := by omega
  have non2 : ¬ 3 ∣ p ^ 2 := fun h => non (Nat.prime_three.dvd_of_dvd_pow h)
  have hd : 3 ∣ p ^ 2 - 1 := by
    have hm : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, res]
    have hle : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have va := padicValNat.pow_sub_pow (p := 3) (x := p ^ 2) (y := 1)
    (by decide) (by nlinarith) hd non2 kpos
  rw [one_pow, ← pow_mul, ← hk, ← geom_sum_mul_of_one_le (by omega : 1 ≤ p)] at va
  change padicValNat 3 (geom p e * (p - 1)) = padicValNat 3 (p ^ 2 - 1) + padicValNat 3 k at va
  rw [Nat.pow_two_sub_pow_two p 1,
    padicValNat.mul (by omega : p + 1 ≠ 0) (by omega : p - 1 ≠ 0),
    padicValNat.mul (geom_pos p e).ne' (by omega)] at va
  change padicValNat 3 (geom p e) = padicValNat 3 (p + 1) + padicValNat 3 k
  omega

private theorem sum_val_three {n : ℕ} (perf : Nat.Perfect n) :
    (∑ p ∈ n.primeFactors, padicValNat 3 (geom p (n.factorization p))) = n.factorization 3 := by
  let g : ℕ → ℕ := fun p => geom p (n.factorization p)
  have eq : ∏ p ∈ n.primeFactors, g p = 2 * n :=
    (sigma_geom perf.2.ne').symm.trans ((Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf)
  have eqv := congrArg (fun a : ℕ => a.factorization 3) eq
  rw [Nat.factorization_prod_apply (fun p _ => (geom_pos p (n.factorization p)).ne'),
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) perf.2.ne', Finsupp.add_apply,
    show (2 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at eqv
  simpa [g, Nat.factorization_def, Nat.prime_three] using eqv

private theorem high_special {n : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (card : n.primeFactors.card = 6) (e3 : 14 ≤ n.factorization 3)
    (five : 2 ≤ n.factorization 5) (e5 : Even (n.factorization 5)) :
    ∃ p ∈ n.primeFactors, p ≠ 3 ∧ p ≠ 5 ∧ p % 3 = 2 ∧
      Odd (n.factorization p) ∧ 3 ^ (n.factorization 3 - 9) ∣ p + 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let v := fun p => padicValNat 3 (geom p (n.factorization p))
  have h3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have h5 : 5 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have h5' : 5 ∈ n.primeFactors.erase 3 := mem_erase.mpr ⟨by decide, h5⟩
  let s := (n.primeFactors.erase 3).erase 5
  have hs : s.card = 4 := by
    simp [s, card_erase_of_mem h5', card_erase_of_mem h3, card]
  have v3 : v 3 = 0 := by
    have hh := geom_three (n.factorization 3)
    apply padicValNat.eq_zero_of_not_dvd
    omega
  have zero_if_even (r : ℕ) (re : r % 3 = 2) (ev : Even (n.factorization r)) : v r = 0 := by
    obtain ⟨k, hk⟩ := ev
    dsimp [v]
    rw [hk, ← two_mul]
    have hh := geom_neg_one r re k
    exact padicValNat.eq_zero_of_not_dvd (by omega)
  have eqv := sum_val_three perf
  change (∑ p ∈ n.primeFactors, v p) = n.factorization 3 at eqv
  rw [← Finset.add_sum_erase _ _ h3, ← Finset.add_sum_erase _ _ h5',
    v3, zero_if_even 5 (by decide) e5, zero_add, zero_add] at eqv
  change (∑ p ∈ s, v p) = n.factorization 3 at eqv
  have split : ∃ p ∈ s, p % 3 = 2 ∧ Odd (n.factorization p) := by
    by_contra! absent
    have bound : (∑ p ∈ s, v p) ≤ ∑ _p ∈ s, 3 := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨ne5, ne3, pm⟩ := (show p ≠ 5 ∧ p ≠ 3 ∧ p ∈ n.primeFactors by simpa [s] using hp)
      have nz := prime_residue_ne_zero pm ne3
      by_cases e : p % 3 = 1
      · have p2 := (Nat.prime_of_mem_primeFactors pm).two_le
        let t := s.erase p
        have hc : t.card = 3 := by simp [t, card_erase_of_mem hp, hs]
        have cap := cap_cyclo perf pm (m := 1) (k := n.factorization p + 1)
          (by decide) (by simp) (by simpa) (by simpa) t
          (fun q _ _ q3 q5 qm qp _ => mem_erase.mpr ⟨qp,
            mem_erase.mpr ⟨q5, mem_erase.mpr ⟨q3, qm⟩⟩⟩)
        simpa [v, val_geom_one p2 e, hc] using cap
      · have p2 : p % 3 = 2 := by omega
        rw [zero_if_even p p2 (Nat.not_odd_iff_even.mp (absent p hp p2))]
        decide
    simp [hs] at bound
    omega
  obtain ⟨p, pm, rp, po⟩ := split
  obtain ⟨np5, np3, pn⟩ := (show p ≠ 5 ∧ p ≠ 3 ∧ p ∈ n.primeFactors by simpa [s] using pm)
  refine ⟨p, pn, np3, np5, rp, po, ?_⟩
  let t := s.erase p
  have ht : t.card = 3 := by simp [t, card_erase_of_mem pm, hs]
  have bound : (∑ q ∈ t, v q) ≤ ∑ _q ∈ t, 2 := by
    apply Finset.sum_le_sum
    intro q qt
    have ⟨qp, qs⟩ := mem_erase.mp qt
    obtain ⟨nq5, nq3, qn⟩ := (show q ≠ 5 ∧ q ≠ 3 ∧ q ∈ n.primeFactors by simpa [s] using qs)
    have nz := prime_residue_ne_zero qn nq3
    by_cases e : q % 3 = 1
    · have q2 := (Nat.prime_of_mem_primeFactors qn).two_le
      let u := t.erase q
      have hu : u.card = 2 := by simp [u, card_erase_of_mem qt, ht]
      have cap := cap_cyclo perf qn (m := 1) (k := n.factorization q + 1)
        (by decide) (by simp) (by simpa) (by simpa) u (by
          intro r i pp r3 r5 rn rq hd
          have res := cyclo_residue pp r3 hd
          have rnp : r ≠ p := by omega
          exact mem_erase.mpr ⟨rq, mem_erase.mpr ⟨rnp,
            mem_erase.mpr ⟨r5, mem_erase.mpr ⟨r3, rn⟩⟩⟩⟩)
      simpa [v, val_geom_one q2 e, hu] using cap
    · have q2 : q % 3 = 2 := by omega
      rw [zero_if_even q q2 (exponent_even_of_special perf odd qn pn qp po)]
      decide
  simp [ht] at bound
  let k := (n.factorization p + 1) / 2
  have hk : n.factorization p + 1 = 2 * k := by
    have := Nat.odd_iff.mp po
    dsimp [k]
    omega
  have p2 := (Nat.prime_of_mem_primeFactors pn).two_le
  have st : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, rp]
  have cap := cap_cyclo perf pn (m := 2) (by decide) hk (by nlinarith) st t
    (fun q _ _ q3 q5 qn qp _ => mem_erase.mpr ⟨qp,
      mem_erase.mpr ⟨q5, mem_erase.mpr ⟨q3, qn⟩⟩⟩)
  rw [ht] at cap
  have hv : v p = padicValNat 3 (p + 1) + padicValNat 3 k := val_neg_one_odd p2 rp po
  rw [← Finset.add_sum_erase _ _ pm] at eqv
  change v p + (∑ q ∈ t, v q) = n.factorization 3 at eqv
  apply (padicValNat_dvd_iff_le (by omega)).mpr
  omega

private theorem special_four {n p : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (hp : p ∈ n.primeFactors) (e : Odd (n.factorization p)) : p % 4 = 1 := by
  have p2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  have po := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two p2)
  by_contra ne
  have p4 : p % 4 = 3 := by omega
  have blocks (k : ℕ) : 4 ∣ ∑ i ∈ range (2 * k), p ^ i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, show 2 * k + 2 = (2 * k + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, add_assoc, pow_succ, ← mul_one_add]
      exact dvd_add ih (Dvd.dvd.mul_left (by omega : 4 ∣ 1 + p) _)
  have eo := Nat.odd_iff.mp e
  have len : n.factorization p + 1 = 2 * ((n.factorization p + 1) / 2) := by omega
  have hd : 4 ∣ geom p (n.factorization p) := by
    unfold geom
    rw [len]
    exact blocks _
  have dv := hd.trans (Finset.dvd_prod_of_mem (fun r => geom r (n.factorization r)) hp)
  rw [← sigma_geom perf.2.ne', (Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf] at dv
  have hn := Nat.odd_iff.mp odd
  omega

private def primeRatio (p e : ℕ) : ℚ :=
  ((p : ℚ) - ((p : ℚ) ^ e)⁻¹) / ((p : ℚ) - 1)

private def primeLimit (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem primeRatio_pos {p e : ℕ} (hp : 2 ≤ p) : 0 < primeRatio p e := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpow : (1 : ℚ) ≤ (p : ℚ) ^ e := one_le_pow₀ (by linarith)
  have hinv : ((p : ℚ) ^ e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow
  exact div_pos (by linarith) (by linarith)

private theorem primeRatio_nonneg {p e : ℕ} (hp : 2 ≤ p) : 0 ≤ primeRatio p e :=
  (primeRatio_pos hp).le

private theorem primeRatio_mono {p a b : ℕ} (hp : 2 ≤ p) (h : a ≤ b) :
    primeRatio p a ≤ primeRatio p b := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have lePow : (p : ℚ) ^ a ≤ (p : ℚ) ^ b := pow_le_pow_right₀ (by linarith) h
  have hinv : ((p : ℚ) ^ b)⁻¹ ≤ ((p : ℚ) ^ a)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr lePow
  exact div_le_div_of_nonneg_right (sub_le_sub_left hinv _) (by linarith)

private theorem primeRatio_lt_limit {p e : ℕ} (hp : 2 ≤ p) : primeRatio p e < primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold primeRatio primeLimit
  exact div_lt_div_of_pos_right (sub_lt_self _ (by positivity)) (by linarith)

private theorem primeLimit_pos {p : ℕ} (hp : 2 ≤ p) : 0 < primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_pos (by positivity) (by linarith)

private theorem primeLimit_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    primeLimit q ≤ primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold primeLimit
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

private theorem primeRatio_one_eq {p : ℕ} (hp : 2 ≤ p) :
    primeRatio p 1 = 1 + 1 / (p : ℚ) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold primeRatio
  rw [pow_one]
  have h1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℚ) ≠ 0 := by linarith
  field_simp
  ring

private theorem primeRatio_two_eq {p : ℕ} (hp : 2 ≤ p) :
    primeRatio p 2 = 1 + 1 / (p : ℚ) + 1 / (p : ℚ) ^ 2 := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold primeRatio
  have h1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℚ) ≠ 0 := by linarith
  field_simp
  ring

private theorem primeRatio_antitone_one {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    primeRatio b 1 ≤ primeRatio a 1 := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [primeRatio_one_eq ha, primeRatio_one_eq (ha.trans hab)]
  have := one_div_le_one_div_of_le ha' hab'
  linarith

private theorem primeRatio_antitone_two {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    primeRatio b 2 ≤ primeRatio a 2 := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [primeRatio_two_eq ha, primeRatio_two_eq (ha.trans hab)]
  have h1 := one_div_le_one_div_of_le ha' hab'
  have h2 := one_div_le_one_div_of_le (sq_pos_of_pos ha') (pow_le_pow_left₀ ha'.le hab' 2)
  linarith

private theorem sigma_primeRatio {p e : ℕ} (hp : p.Prime) :
    (sigma 1 (p ^ e) : ℚ) / (p : ℚ) ^ e = primeRatio p e := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have geo := geom_sum_mul (p : ℚ) (e + 1)
  rw [pow_succ] at geo
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  unfold primeRatio
  field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ) - 1 ≠ 0 by linarith]
  linear_combination geo

private theorem one_le_primeRatio {p e : ℕ} (hp : 2 ≤ p) : 1 ≤ primeRatio p e := by
  exact (show primeRatio p 0 = 1 by
    have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
    simp [primeRatio, div_self (show (p : ℚ) - 1 ≠ 0 by linarith)]) ▸
    primeRatio_mono hp (Nat.zero_le e)

private theorem perfect_ratio {n : ℕ} (perf : Nat.Perfect n) :
    (∏ p ∈ n.primeFactors, primeRatio p (n.factorization p)) = 2 := by
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) :
      primeRatio p (n.factorization p) =
          (geom p (n.factorization p) : ℚ) / (p : ℚ) ^ n.factorization p := by
    rw [← sigma_primeRatio (Nat.prime_of_mem_primeFactors hp)]
    simp [sigma_one_apply, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp), geom]
  calc
    _ = ∏ p ∈ n.primeFactors, (geom p (n.factorization p) : ℚ) / (p : ℚ) ^ n.factorization p :=
      Finset.prod_congr rfl hs
    _ = (∑ d ∈ n.divisors, d : ℕ) / (n : ℚ) := by
      rw [Finset.prod_div_distrib, sigma_geom perf.2.ne', Nat.cast_prod]
      congr 1
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization perf.2.ne').symm
    _ = 2 := by
      rw [(Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf]
      push_cast
      have hn : (n : ℚ) ≠ 0 := by exact_mod_cast perf.2.ne'
      field_simp

private theorem ratio_subset {n : ℕ} (perf : Nat.Perfect n) {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors) (a : ℕ → ℕ) (ha : ∀ p ∈ s, a p ≤ n.factorization p) :
    (∏ p ∈ s, primeRatio p (a p)) ≤ 2 := by
  have primes (p : ℕ) (h : p ∈ n.primeFactors) := (Nat.prime_of_mem_primeFactors h).two_le
  calc
    _ ≤ ∏ p ∈ s, primeRatio p (n.factorization p) :=
      Finset.prod_le_prod (fun p hp => primeRatio_nonneg (primes p (hs hp)))
        (fun p hp => primeRatio_mono (primes p (hs hp)) (ha p hp))
    _ ≤ ∏ p ∈ n.primeFactors, primeRatio p (n.factorization p) :=
      Finset.prod_le_prod_of_subset_of_one_le hs
        (fun p hp => primeRatio_nonneg (primes p (hs hp)))
        (fun p hp _ => one_le_primeRatio (primes p hp))
    _ = 2 := perfect_ratio perf

private theorem member_of_exp {n p : ℕ} (hp : 0 < n.factorization p) :
    p ∈ n.primeFactors := by
  rwa [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero]

private theorem member_of_dvd {n p : ℕ} (perf : Nat.Perfect n)
    (pp : p.Prime) (pd : p ∣ n) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨pp, pd, perf.2.ne'⟩

private theorem exponent_pos_of_dvd {n p : ℕ} (perf : Nat.Perfect n)
    (pp : p.Prime) (pd : p ∣ n) : 0 < n.factorization p :=
  pp.factorization_pos_of_dvd perf.2.ne' pd

private theorem force_exact {n p q a : ℕ} (perf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (eq : n.factorization p = a) (dv : q ∣ geom p a) : q ∣ n :=
  factor_from_geom perf hp hq hq2 (eq.symm ▸ dv)

private lemma upper_six {n p q r : ℕ} (perf : Nat.Perfect n)
    (h5 : n.factorization 5 = 2)
    (decomp : n.primeFactors = {3, 5, 31, p, q, r})
    (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hp31 : p ≠ 31)
    (hq3 : q ≠ 3) (hq5 : q ≠ 5) (hq31 : q ≠ 31)
    (hr3 : r ≠ 3) (hr5 : r ≠ 5) (hr31 : r ≠ 31)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {P Q R : ℕ} (hP2 : 2 ≤ P) (hQ2 : 2 ≤ Q) (hR2 : 2 ≤ R)
    (hP : P ≤ p) (hQ : Q ≤ q) (hR : R ≤ r)
    (hbad : primeLimit 3 * primeRatio 5 2 * primeLimit 31 *
      primeLimit P * primeLimit Q * primeLimit R ≤ 2) : False := by
  have hperf := perfect_ratio perf
  rw [decomp] at hperf
  simp only [prod_insert, mem_insert, mem_singleton, not_or,
    hp3.symm, hp5.symm, hp31.symm, hq3.symm, hq5.symm, hq31.symm,
    hr3.symm, hr5.symm, hr31.symm, hpq, hpr, hqr, prod_singleton,
    show (3 : ℕ) ≠ 5 by decide, show (3 : ℕ) ≠ 31 by decide,
    show (5 : ℕ) ≠ 31 by decide, not_false_eq_true, and_self] at hperf
  rw [h5] at hperf
  have h3lt := primeRatio_lt_limit (p := 3) (e := n.factorization 3) (by decide)
  have h31le := (primeRatio_lt_limit (p := 31) (e := n.factorization 31) (by decide)).le
  have hple := (primeRatio_lt_limit (p := p) (e := n.factorization p) (by omega)).le.trans
    (primeLimit_antitone hP2 hP)
  have hqle := (primeRatio_lt_limit (p := q) (e := n.factorization q) (by omega)).le.trans
    (primeLimit_antitone hQ2 hQ)
  have hrle := (primeRatio_lt_limit (p := r) (e := n.factorization r) (by omega)).le.trans
    (primeLimit_antitone hR2 hR)
  have h3pos : 0 < primeRatio 3 (n.factorization 3) := primeRatio_pos (by decide)
  have h5pos : 0 < primeRatio 5 2 := primeRatio_pos (by decide)
  have h31pos : 0 < primeRatio 31 (n.factorization 31) := primeRatio_pos (by decide)
  have hppos : 0 < primeRatio p (n.factorization p) := primeRatio_pos (by omega)
  have hqpos : 0 < primeRatio q (n.factorization q) := primeRatio_pos (by omega)
  have hrpos : 0 < primeRatio r (n.factorization r) := primeRatio_pos (by omega)
  have hPpos : 0 < primeLimit P := primeLimit_pos hP2
  have hQpos : 0 < primeLimit Q := primeLimit_pos hQ2
  have hRpos : 0 < primeLimit R := primeLimit_pos hR2
  have h31L : 0 < primeLimit 31 := primeLimit_pos (by decide)
  have h3L : 0 < primeLimit 3 := primeLimit_pos (by decide)
  have hstep1 : primeRatio 3 (n.factorization 3) * primeRatio 5 2 <
      primeLimit 3 * primeRatio 5 2 := mul_lt_mul_of_pos_right h3lt h5pos
  have hstep2 : primeRatio 31 (n.factorization 31) * primeRatio p (n.factorization p) ≤
      primeLimit 31 * primeLimit P := mul_le_mul h31le hple hppos.le h31L.le
  have hstep3 : primeRatio q (n.factorization q) * primeRatio r (n.factorization r) ≤
      primeLimit Q * primeLimit R := mul_le_mul hqle hrle hrpos.le hQpos.le
  have hstep4 :
      (primeRatio 3 (n.factorization 3) * primeRatio 5 2) *
        (primeRatio 31 (n.factorization 31) * primeRatio p (n.factorization p)) <
      (primeLimit 3 * primeRatio 5 2) * (primeLimit 31 * primeLimit P) := by
    calc
      _ < (primeLimit 3 * primeRatio 5 2) *
          (primeRatio 31 (n.factorization 31) * primeRatio p (n.factorization p)) :=
        mul_lt_mul_of_pos_right hstep1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hstep2 (by positivity)
  have hlt_all :
      ((primeRatio 3 (n.factorization 3) * primeRatio 5 2) *
        (primeRatio 31 (n.factorization 31) * primeRatio p (n.factorization p))) *
        (primeRatio q (n.factorization q) * primeRatio r (n.factorization r)) <
      ((primeLimit 3 * primeRatio 5 2) * (primeLimit 31 * primeLimit P)) *
        (primeLimit Q * primeLimit R) := by
    calc
      _ < ((primeLimit 3 * primeRatio 5 2) * (primeLimit 31 * primeLimit P)) *
          (primeRatio q (n.factorization q) * primeRatio r (n.factorization r)) :=
        mul_lt_mul_of_pos_right hstep4 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hstep3 (by positivity)
  have hprod :
      primeRatio 3 (n.factorization 3) * (primeRatio 5 2 * (primeRatio 31 (n.factorization 31) *
        (primeRatio p (n.factorization p) * (primeRatio q (n.factorization q) *
          primeRatio r (n.factorization r))))) <
      primeLimit 3 * primeRatio 5 2 * primeLimit 31 *
        primeLimit P * primeLimit Q * primeLimit R := by
    linarith [hlt_all]
  linarith

private lemma lower_four {n x : ℕ} (perf : Nat.Perfect n)
    (m3 : 3 ∈ n.primeFactors) (m5 : 5 ∈ n.primeFactors) (m31 : 31 ∈ n.primeFactors)
    (mx : x ∈ n.primeFactors) (hx3 : x ≠ 3) (hx5 : x ≠ 5) (hx31 : x ≠ 31)
    (h3 : 14 ≤ n.factorization 3) (h5 : 2 ≤ n.factorization 5) (h31 : 2 ≤ n.factorization 31)
    (hx : x ≤ 23) : False := by
  have xp := Nat.prime_of_mem_primeFactors mx
  have posx := exponent_pos_of_dvd perf xp (Nat.dvd_of_mem_primeFactors mx)
  have sub : ({3, 5, 31, x} : Finset ℕ) ⊆ n.primeFactors := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  have h := ratio_subset perf sub
    (fun y => if y = 3 then 14 else if y = 5 then 2 else if y = 31 then 2 else 1) (by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp [hx3, hx5, hx31] <;> omega)
  simp only [prod_insert, mem_insert, mem_singleton, not_or, prod_singleton,
    hx3.symm, hx5.symm, hx31.symm, hx3, hx5, hx31,
    show (3 : ℕ) ≠ 5 by decide, show (3 : ℕ) ≠ 31 by decide,
    show (5 : ℕ) ≠ 31 by decide, not_false_eq_true, and_self, ite_true, ite_false] at h
  have ha := primeRatio_antitone_one xp.two_le hx
  have h3pos : 0 ≤ primeRatio 3 14 := primeRatio_nonneg (by decide)
  have h5pos : 0 ≤ primeRatio 5 2 := primeRatio_nonneg (by decide)
  have h31pos : 0 ≤ primeRatio 31 2 := primeRatio_nonneg (by decide)
  have hle : primeRatio 3 14 * (primeRatio 5 2 * (primeRatio 31 2 * primeRatio 23 1)) ≤ 2 := by
    calc
      _ ≤ primeRatio 3 14 * (primeRatio 5 2 * (primeRatio 31 2 * primeRatio x 1)) := by
        gcongr
      _ ≤ 2 := h
  norm_num [primeRatio] at hle

private lemma lower_five {n q r : ℕ} (perf : Nat.Perfect n)
    (m3 : 3 ∈ n.primeFactors) (m5 : 5 ∈ n.primeFactors) (m31 : 31 ∈ n.primeFactors)
    (mq : q ∈ n.primeFactors) (mr : r ∈ n.primeFactors)
    (hq3 : q ≠ 3) (hq5 : q ≠ 5) (hq31 : q ≠ 31)
    (hr3 : r ≠ 3) (hr5 : r ≠ 5) (hr31 : r ≠ 31) (hqr : q ≠ r)
    {e31 eq R : ℕ}
    (h3 : 14 ≤ n.factorization 3) (h5 : 2 ≤ n.factorization 5)
    (h31 : e31 ≤ n.factorization 31) (heq : eq ≤ n.factorization q) (her : 2 ≤ n.factorization r)
    (hrR : r ≤ R)
    (hbad : 2 < primeRatio 3 14 * (primeRatio 5 2 * (primeRatio 31 e31 *
      (primeRatio q eq * primeRatio R 2)))) : False := by
  have rp := Nat.prime_of_mem_primeFactors mr
  have qp := Nat.prime_of_mem_primeFactors mq
  have sub : ({3, 5, 31, q, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h := ratio_subset perf sub
    (fun y => if y = 3 then 14 else if y = 5 then 2 else if y = 31 then e31 else if y = q then eq else 2) (by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;>
        simp [hq3, hq5, hq31, hr3, hr5, hr31, hqr.symm] <;> omega)
  simp only [prod_insert, mem_insert, mem_singleton, not_or, prod_singleton,
    hq3.symm, hq5.symm, hq31.symm, hr3.symm, hr5.symm, hr31.symm,
    hq3, hq5, hq31, hr3, hr5, hr31, hqr, hqr.symm,
    show (3 : ℕ) ≠ 5 by decide, show (3 : ℕ) ≠ 31 by decide,
    show (5 : ℕ) ≠ 31 by decide, not_false_eq_true, and_self, ite_true, ite_false] at h
  have ha := primeRatio_antitone_two rp.two_le hrR
  have h3pos : 0 ≤ primeRatio 3 14 := primeRatio_nonneg (by decide)
  have h5pos : 0 ≤ primeRatio 5 2 := primeRatio_nonneg (by decide)
  have h31pos : 0 ≤ primeRatio 31 e31 := primeRatio_nonneg (by decide)
  have hqpos : 0 ≤ primeRatio q eq := primeRatio_nonneg qp.two_le
  have hle : primeRatio 3 14 * (primeRatio 5 2 * (primeRatio 31 e31 *
      (primeRatio q eq * primeRatio R 2))) ≤ 2 := by
    calc
      _ ≤ primeRatio 3 14 * (primeRatio 5 2 * (primeRatio 31 e31 *
          (primeRatio q eq * primeRatio r 2))) := by
        gcongr
      _ ≤ 2 := h
  linarith

private lemma lower_six {n p q r : ℕ} (perf : Nat.Perfect n)
    (m3 : 3 ∈ n.primeFactors) (m5 : 5 ∈ n.primeFactors) (m31 : 31 ∈ n.primeFactors)
    (mp : p ∈ n.primeFactors) (mq : q ∈ n.primeFactors) (mr : r ∈ n.primeFactors)
    (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hp31 : p ≠ 31)
    (hq3 : q ≠ 3) (hq5 : q ≠ 5) (hq31 : q ≠ 31)
    (hr3 : r ≠ 3) (hr5 : r ≠ 5) (hr31 : r ≠ 31)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {e31 eq er P : ℕ}
    (h3 : 14 ≤ n.factorization 3) (h5 : 2 ≤ n.factorization 5)
    (h31 : e31 ≤ n.factorization 31) (heq : eq ≤ n.factorization q) (her : er ≤ n.factorization r)
    (hpP : p ≤ P)
    (hbad : 2 < primeRatio 3 14 * (primeRatio 5 2 * (primeRatio 31 e31 *
      (primeRatio q eq * (primeRatio r er * primeRatio P 1))))) : False := by
  have pp := Nat.prime_of_mem_primeFactors mp
  have qp := Nat.prime_of_mem_primeFactors mq
  have rp := Nat.prime_of_mem_primeFactors mr
  have posp := exponent_pos_of_dvd perf pp (Nat.dvd_of_mem_primeFactors mp)
  have sub : ({3, 5, 31, q, r, p} : Finset ℕ) ⊆ n.primeFactors := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have h := ratio_subset perf sub
    (fun y => if y = 3 then 14 else if y = 5 then 2 else if y = 31 then e31 else
      if y = q then eq else if y = r then er else 1) (by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hp3, hp5, hp31, hq3, hq5, hq31, hr3, hr5, hr31, hpq, hpr, hqr.symm] <;> omega)
  simp only [prod_insert, mem_insert, mem_singleton, not_or, prod_singleton,
    hp3.symm, hp5.symm, hp31.symm, hq3.symm, hq5.symm, hq31.symm,
    hr3.symm, hr5.symm, hr31.symm, hp3, hp5, hp31, hq3, hq5, hq31, hr3, hr5, hr31,
    hpq, hpq.symm, hpr, hpr.symm, hqr, hqr.symm,
    show (3 : ℕ) ≠ 5 by decide, show (3 : ℕ) ≠ 31 by decide,
    show (5 : ℕ) ≠ 31 by decide, not_false_eq_true, and_self, ite_true, ite_false] at h
  have ha := primeRatio_antitone_one pp.two_le hpP
  have h3pos : 0 ≤ primeRatio 3 14 := primeRatio_nonneg (by decide)
  have h5pos : 0 ≤ primeRatio 5 2 := primeRatio_nonneg (by decide)
  have h31pos : 0 ≤ primeRatio 31 e31 := primeRatio_nonneg (by decide)
  have hqpos : 0 ≤ primeRatio q eq := primeRatio_nonneg qp.two_le
  have hrpos : 0 ≤ primeRatio r er := primeRatio_nonneg rp.two_le
  have hle : primeRatio 3 14 * (primeRatio 5 2 * (primeRatio 31 e31 *
      (primeRatio q eq * (primeRatio r er * primeRatio P 1)))) ≤ 2 := by
    calc
      _ ≤ primeRatio 3 14 * (primeRatio 5 2 * (primeRatio 31 e31 *
          (primeRatio q eq * (primeRatio r er * primeRatio p 1)))) := by
        gcongr
      _ ≤ 2 := h
  linarith

end SixPrimeFiveTwo

open SixPrimeFiveTwo Finset

theorem OMA.solution : OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro n odd card no7 no11 no13 h3 h5 d31 perf
  have m3 := member_of_exp (p := 3) (show 0 < n.factorization 3 by omega)
  have m5 := member_of_exp (p := 5) (show 0 < n.factorization 5 by omega)
  have m31 := member_of_dvd perf (by decide) d31
  have e5 : Even (n.factorization 5) := by rw [h5]; decide
  have ev31 : Even (n.factorization 31) := by
    apply Nat.not_odd_iff_even.mp
    intro h
    have := special_four perf odd m31 h
    omega
  have h31_ge2 : 2 ≤ n.factorization 31 := by
    have := exponent_pos_of_dvd perf (by decide) d31
    have := Nat.even_iff.mp ev31
    omega
  obtain ⟨p, mp, hp3, hp5, hpmod3, hpodd, hpdiv⟩ :=
    high_special perf odd card h3 (by omega) e5
  have pp := Nat.prime_of_mem_primeFactors mp
  have hpmod4 := special_four perf odd mp hpodd
  have h243 : 243 ∣ p + 1 :=
    (show 243 ∣ 3 ^ (n.factorization 3 - 9) from
      (show (243 : ℕ) = 3 ^ 5 by decide) ▸ pow_dvd_pow 3 (by omega)).trans hpdiv
  have hp972 : p % 972 = 485 := by omega
  have hp_ge : 4373 ≤ p := by
    by_contra! hlt
    have hcases : p = 485 ∨ p = 1457 ∨ p = 2429 ∨ p = 3401 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> exact (by norm_num : ¬ Nat.Prime _) pp
  have hp31 : p ≠ 31 := by omega
  let s : Finset ℕ := {3, 5, 31, p}
  have sub : s ⊆ n.primeFactors := by
    intro x hx
    simp only [s, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hs_card : s.card = 4 := by
    simp [s, hp3.symm, hp5.symm, hp31.symm]
  have rem : (n.primeFactors \ s).card = 2 := by
    rw [card_sdiff_of_subset sub, card, hs_card]
  obtain ⟨q0, r0, hne0, hrem0⟩ := card_eq_two.mp rem
  have ⟨q, r, hqr_lt, hrem⟩ : ∃ q r : ℕ, q < r ∧ n.primeFactors \ s = {q, r} := by
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · exact ⟨q0, r0, hlt, hrem0⟩
    · exact ⟨r0, q0, hgt, by rw [hrem0, pair_comm]⟩
  have hqr : q ≠ r := hqr_lt.ne
  have hq_info : q ∈ n.primeFactors ∧ q ∉ s := mem_sdiff.mp (by rw [hrem]; simp)
  have hr_info : r ∈ n.primeFactors ∧ r ∉ s := mem_sdiff.mp (by rw [hrem]; simp)
  simp only [s, mem_insert, mem_singleton, not_or] at hq_info hr_info
  obtain ⟨mq, hq3, hq5, hq31, hqp⟩ := hq_info
  obtain ⟨mr, hr3, hr5, hr31, hrp⟩ := hr_info
  have hpq : p ≠ q := Ne.symm hqp
  have hpr : p ≠ r := Ne.symm hrp
  have qp := Nat.prime_of_mem_primeFactors mq
  have rp := Nat.prime_of_mem_primeFactors mr
  have decomp : n.primeFactors = {3, 5, 31, p, q, r} := by
    calc
      _ = s ∪ (n.primeFactors \ s) := (union_sdiff_of_subset sub).symm
      _ = _ := by rw [hrem]; ext x; simp [s, or_assoc, or_left_comm, or_comm]
  have evq : Even (n.factorization q) := exponent_even_of_special perf odd mq mp hqp hpodd
  have evr : Even (n.factorization r) := exponent_even_of_special perf odd mr mp hrp hpodd
  have hq_exp2 : 2 ≤ n.factorization q := by
    have := exponent_pos_of_dvd perf qp (Nat.dvd_of_mem_primeFactors mq)
    have := Nat.even_iff.mp evq
    omega
  have hr_exp2 : 2 ≤ n.factorization r := by
    have := exponent_pos_of_dvd perf rp (Nat.dvd_of_mem_primeFactors mr)
    have := Nat.even_iff.mp evr
    omega
  have hq_ge29 : 29 ≤ q := by
    have hq_gt23 : 23 < q := by
      by_contra! hle
      exact lower_four perf m3 m5 m31 mq hq3 hq5 hq31 h3 (by omega) h31_ge2 hle
    by_contra! hlt
    interval_cases q <;> norm_num at qp
  have hq_le47 : q ≤ 47 := by
    have hq_lt53 : q < 53 := by
      by_contra! hge
      exact upper_six perf h5 decomp hp3 hp5 hp31 hq3 hq5 hq31 hr3 hr5 hr31 hpq hpr hqr
        (by decide) (by decide) (by decide) hp_ge hge (by omega : 54 ≤ r)
        (by norm_num [primeLimit, primeRatio])
    by_contra! hgt
    interval_cases q <;> norm_num at qp
  have hr_le224 : r ≤ 224 := by
    by_contra! hge
    exact upper_six perf h5 decomp hp3 hp5 hp31 hq3 hq5 hq31 hr3 hr5 hr31 hpq hpr hqr
      (by decide) (by decide) (by decide) hp_ge hq_ge29 hge
      (by norm_num [primeLimit, primeRatio])
  have h31_ge4 : 4 ≤ n.factorization 31 := by
    have hne2 : n.factorization 31 ≠ 2 := by
      intro heq
      have d331 := force_exact perf m31 (by norm_num : Nat.Prime 331) (by decide)
        heq (by norm_num [geom, Finset.sum_range_succ])
      have m331 := member_of_dvd perf (by norm_num : Nat.Prime 331) d331
      rw [decomp] at m331
      simp only [mem_insert, mem_singleton] at m331
      omega
    have := Nat.even_iff.mp ev31
    omega
  have hq_cases : q = 29 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 := by
    interval_cases q
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | exact (hq31 rfl).elim
      | exact ((by norm_num : ¬ Nat.Prime _) qp).elim
  rcases hq_cases with rfl | rfl | rfl | rfl | rfl
  · -- q = 29
    have h29_ge4 : 4 ≤ n.factorization 29 := by
      have hne2 : n.factorization 29 ≠ 2 := by
        intro heq
        exact no13 (force_exact perf mq (by decide : Nat.Prime 13) (by decide)
          heq (by norm_num [geom, Finset.sum_range_succ]))
      have := Nat.even_iff.mp evq
      omega
    have hr_ge214 : 214 ≤ r := by
      by_contra! hle
      exact lower_five perf m3 m5 m31 mq mr hq3 hq5 hq31 hr3 hr5 hr31 hqr
        h3 (by omega) h31_ge4 h29_ge4 hr_exp2 (by omega : r ≤ 213)
        (by norm_num [primeRatio])
    have hr_eq : r = 223 := by
      interval_cases r <;> try exact rfl
      all_goals exact ((by norm_num : ¬ Nat.Prime _) rp).elim
    subst hr_eq
    have hp_ge5118 : 5118 ≤ p := by
      by_contra! hle
      exact lower_six perf m3 m5 m31 mp mq mr hp3 hp5 hp31 hq3 hq5 hq31 hr3 hr5 hr31
        hpq hpr hqr h3 (by omega) h31_ge4 h29_ge4 hr_exp2 (by omega : p ≤ 5117)
        (by norm_num [primeRatio])
    have hp_le5124 : p ≤ 5124 := by
      by_contra! hge
      exact upper_six perf h5 decomp hp3 hp5 hp31 hq3 hq5 hq31 hr3 hr5 hr31 hpq hpr hqr
        (by decide) (by decide) (by decide) hge le_rfl le_rfl
        (by norm_num [primeLimit, primeRatio])
    omega
  · -- q = 37
    have hr_ge82 : 82 ≤ r := by
      by_contra! hle
      exact lower_five perf m3 m5 m31 mq mr hq3 hq5 hq31 hr3 hr5 hr31 hqr
        h3 (by omega) h31_ge4 hq_exp2 hr_exp2 (by omega : r ≤ 81)
        (by norm_num [primeRatio])
    have hr_le82 : r ≤ 82 := by
      by_contra! hge
      exact upper_six perf h5 decomp hp3 hp5 hp31 hq3 hq5 hq31 hr3 hr5 hr31 hpq hpr hqr
        (by decide) (by decide) (by decide) hp_ge le_rfl hge
        (by norm_num [primeLimit, primeRatio])
    have hr_eq : r = 82 := by omega
    subst hr_eq
    exact (by norm_num : ¬ Nat.Prime 82) rp
  · -- q = 41
    have hr_ge67 : 67 ≤ r := by
      by_contra! hle
      exact lower_five perf m3 m5 m31 mq mr hq3 hq5 hq31 hr3 hr5 hr31 hqr
        h3 (by omega) h31_ge4 hq_exp2 hr_exp2 (by omega : r ≤ 66)
        (by norm_num [primeRatio])
    have hr_le67 : r ≤ 67 := by
      by_contra! hge
      exact upper_six perf h5 decomp hp3 hp5 hp31 hq3 hq5 hq31 hr3 hr5 hr31 hpq hpr hqr
        (by decide) (by decide) (by decide) hp_ge le_rfl hge
        (by norm_num [primeLimit, primeRatio])
    have hr_eq : r = 67 := by omega
    subst hr_eq
    have h41_ge4 : 4 ≤ n.factorization 41 := by
      have hne2 : n.factorization 41 ≠ 2 := by
        intro heq
        have d1723 := force_exact perf mq (by norm_num : Nat.Prime 1723) (by decide)
          heq (by norm_num [geom, Finset.sum_range_succ])
        have m1723 := member_of_dvd perf (by norm_num : Nat.Prime 1723) d1723
        rw [decomp] at m1723
        simp only [mem_insert, mem_singleton] at m1723
        omega
      have := Nat.even_iff.mp evq
      omega
    have h67_ge4 : 4 ≤ n.factorization 67 := by
      have hne2 : n.factorization 67 ≠ 2 := by
        intro heq
        exact no7 (force_exact perf mr (by decide : Nat.Prime 7) (by decide)
          heq (by norm_num [geom, Finset.sum_range_succ]))
      have := Nat.even_iff.mp evr
      omega
    have hp_ge19804 : 19804 ≤ p := by
      by_contra! hle
      exact lower_six perf m3 m5 m31 mp mq mr hp3 hp5 hp31 hq3 hq5 hq31 hr3 hr5 hr31
        hpq hpr hqr h3 (by omega) h31_ge4 h41_ge4 h67_ge4 (by omega : p ≤ 19803)
        (by norm_num [primeRatio])
    have hp_le19849 : p ≤ 19849 := by
      by_contra! hge
      exact upper_six perf h5 decomp hp3 hp5 hp31 hq3 hq5 hq31 hr3 hr5 hr31 hpq hpr hqr
        (by decide) (by decide) (by decide) hge le_rfl le_rfl
        (by norm_num [primeLimit, primeRatio])
    omega
  · -- q = 43
    have hr_ge62 : 62 ≤ r := by
      by_contra! hle
      exact lower_five perf m3 m5 m31 mq mr hq3 hq5 hq31 hr3 hr5 hr31 hqr
        h3 (by omega) h31_ge4 hq_exp2 hr_exp2 (by omega : r ≤ 61)
        (by norm_num [primeRatio])
    have hr_le62 : r ≤ 62 := by
      by_contra! hge
      exact upper_six perf h5 decomp hp3 hp5 hp31 hq3 hq5 hq31 hr3 hr5 hr31 hpq hpr hqr
        (by decide) (by decide) (by decide) hp_ge le_rfl hge
        (by norm_num [primeLimit, primeRatio])
    have hr_eq : r = 62 := by omega
    subst hr_eq
    exact (by norm_num : ¬ Nat.Prime 62) rp
  · -- q = 47
    have hr_ge56 : 56 ≤ r := by
      by_contra! hle
      exact lower_five perf m3 m5 m31 mq mr hq3 hq5 hq31 hr3 hr5 hr31 hqr
        h3 (by omega) h31_ge4 hq_exp2 hr_exp2 (by omega : r ≤ 55)
        (by norm_num [primeRatio])
    have hr_le55 : r ≤ 55 := by
      by_contra! hge
      exact upper_six perf h5 decomp hp3 hp5 hp31 hq3 hq5 hq31 hr3 hr5 hr31 hpq hpr hqr
        (by decide) (by decide) (by decide) hp_ge le_rfl hge
        (by norm_num [primeLimit, primeRatio])
    omega
