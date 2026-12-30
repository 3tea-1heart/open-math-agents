import OMAReductions.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1_H3_R1
import Mathlib

/-!
The exponent-twelve case (`H2`). Three prime divisors `3`, `5`, and `797161` are fixed,
with `n.factorization 3 = 12` and `2 ≤ n.factorization 5`.
First, `797161^2 + 797161 + 1 = 3 * 61 * 151 * 22996651` forces `v_3(sigma(797161^e)) = 0`
by abundancy. The remaining `3`-adic valuation `12` then forces a special prime `p`
among the three remaining primes with `p % 3 = 2`, `p % 4 = 1`, `Odd (n.factorization p)`,
and `3^5 ∣ p + 1` (hence `4373 ≤ p`, with sharper bounds `19682 ≤ p` and `177146 ≤ p`
depending on the residues modulo `3` of the other two primes `q < r`).
Abundancy bounds eliminate `n.factorization 5 = 2`, `n.factorization 5 = 4`, and every
remaining pair `(q, r)`.
-/

namespace SixPrimeTwelve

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
  exact (hq.dvd_mul.mp h).resolve_left
    (fun d => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d))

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
    have hs : geom p (2 * (k + 1)) = geom p (2 * k) + p ^ (2 * k + 1) * (1 + p) := by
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
    have xx : (x ^ 2 + x + 1) % 9 = ((x % 9) ^ 2 + x % 9 + 1) % 9 :=
      (show x ≡ x % 9 [MOD 9] from (Nat.mod_modEq x 9).symm).pow 2 |>.add
        (Nat.mod_modEq x 9).symm |>.add_right 1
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
    have hmod : (x ^ 2 + x + 1) % 2 = ((x % 2) ^ 2 + x % 2 + 1) % 2 :=
      (show x ≡ x % 2 [MOD 2] from (Nat.mod_modEq x 2).symm).pow 2 |>.add
        (Nat.mod_modEq x 2).symm |>.add_right 1
    have hlt := Nat.mod_lt x (by decide : 0 < 2)
    interval_cases (x % 2) <;> norm_num at hmod <;> omega
  have ne5 : q ≠ 5 := by
    intro eq
    subst q
    have hmod : (x ^ 2 + x + 1) % 5 = ((x % 5) ^ 2 + x % 5 + 1) % 5 :=
      (show x ≡ x % 5 [MOD 5] from (Nat.mod_modEq x 5).symm).pow 2 |>.add
        (Nat.mod_modEq x 5).symm |>.add_right 1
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

private theorem geom_five_limit {n : ℕ} (perf : Nat.Perfect n) (no7 : ¬ 7 ∣ n)
    (mem : 5 ∈ n.primeFactors) (e5 : Odd (n.factorization 5)) :
    padicValNat 3 (geom 5 (n.factorization 5)) ≤ 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let k := (n.factorization 5 + 1) / 2
  have ho := Nat.odd_iff.mp e5
  have hk : n.factorization 5 + 1 = 2 * k := by dsimp [k]; omega
  have kp : k ≠ 0 := by omega
  have va := padicValNat.pow_sub_pow (p := 3) (x := 25) (y := 1)
    (by decide) (by decide) (by decide) (by decide) (n := k) kp
  rw [one_pow, ← show (5 : ℕ) ^ 2 = 25 by decide, ← pow_mul, ← hk,
    ← geom_sum_mul_of_one_le (by decide : 1 ≤ (5 : ℕ))] at va
  change padicValNat 3 (geom 5 (n.factorization 5) * 4) =
    padicValNat 3 24 + padicValNat 3 k at va
  rw [padicValNat.mul (geom_pos 5 _).ne' (by decide),
    show padicValNat 3 4 = 0 by decide +kernel,
    show padicValNat 3 24 = 1 by decide +kernel] at va
  have nk : ¬ 3 ∣ k := by
    intro hdiv
    have h6 : 6 ∣ n.factorization 5 + 1 := by omega
    obtain ⟨j, hj⟩ := h6
    have hpow : (5 : ZMod 7) ^ (n.factorization 5 + 1) = 1 := by
      rw [hj, pow_mul, show (5 : ZMod 7) ^ 6 = 1 by decide +kernel, one_pow]
    exact no7 (factor_from_geom perf mem (by decide) (by decide)
      (force_small (p := 5) (by decide) (by decide) hpow))
  have zero := padicValNat.eq_zero_of_not_dvd nk
  omega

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

private def primeRatio (p e : ℕ) : ℚ :=
  ((p : ℚ) - ((p : ℚ) ^ e)⁻¹) / ((p : ℚ) - 1)

private def primeLimit (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem primeRatio_nonneg {p e : ℕ} (hp : 2 ≤ p) : 0 ≤ primeRatio p e := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpow : (1 : ℚ) ≤ (p : ℚ) ^ e := one_le_pow₀ (by linarith)
  have hinv : ((p : ℚ) ^ e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow
  exact div_nonneg (by linarith) (by linarith)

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

private theorem primeLimit_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (by linarith)

private theorem primeLimit_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    primeLimit q ≤ primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold primeLimit
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

private theorem primeRatio_two_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    primeRatio q 2 ≤ primeRatio p 2 := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast (hp.trans hpq)
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have eq (x : ℚ) (hx : 2 ≤ x) :
      (x - (x ^ 2)⁻¹) / (x - 1) = 1 + 1 / x + 1 / x ^ 2 := by
    have h1 : x - 1 ≠ 0 := by linarith
    have h0 : x ≠ 0 := by linarith
    field_simp
    ring
  unfold primeRatio
  rw [eq p hp', eq q hq']
  have h1 : 1 / (q : ℚ) ≤ 1 / (p : ℚ) :=
    one_div_le_one_div_of_le (by linarith) hpq'
  have h2 : 1 / (q : ℚ) ^ 2 ≤ 1 / (p : ℚ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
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

private theorem exponent_pos_of_dvd {n p : ℕ} (perf : Nat.Perfect n)
    (pp : p.Prime) (pd : p ∣ n) : 0 < n.factorization p :=
  pp.factorization_pos_of_dvd perf.2.ne' pd

private theorem member_of_dvd {n p : ℕ} (perf : Nat.Perfect n)
    (pp : p.Prime) (pd : p ∣ n) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨pp, pd, perf.2.ne'⟩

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

private theorem force_exact {n p q a : ℕ} (perf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (eq : n.factorization p = a) (dv : q ∣ geom p a) : q ∣ n :=
  factor_from_geom perf hp hq hq2 (eq.symm ▸ dv)

private theorem force_period {n p q k : ℕ} (perf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) (qp : q.Prime) (q2 : q ≠ 2)
    (ne : (p : ZMod q) ≠ 1) (pw : (p : ZMod q) ^ k = 1)
    (dvd : k ∣ n.factorization p + 1) : q ∣ n := by
  obtain ⟨m, hm⟩ := dvd
  have hpow : (p : ZMod q) ^ (n.factorization p + 1) = 1 := by
    rw [hm, pow_mul, pw, one_pow]
  exact factor_from_geom perf hp qp q2 (force_small qp ne hpow)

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

private def val3 (n p : ℕ) : ℕ := padicValNat 3 (geom p (n.factorization p))

private lemma val_zero {n p : ℕ} (hp : p % 3 = 2) (he : Even (n.factorization p)) :
    val3 n p = 0 := by
  obtain ⟨k, hk⟩ := he
  unfold val3
  rw [hk, ← two_mul]
  have h := geom_neg_one p hp k
  exact padicValNat.eq_zero_of_not_dvd (by omega)

private theorem prime_797161 : Nat.Prime 797161 := by norm_num

private theorem prime_22996651 : Nat.Prime 22996651 := by norm_num

private theorem val3_797161_eq_zero {n : ℕ} (perf : Nat.Perfect n)
    (card : n.primeFactors.card = 6) (h3 : n.factorization 3 = 12)
    (m3 : 3 ∈ n.primeFactors) (m5 : 5 ∈ n.primeFactors) (m79 : 797161 ∈ n.primeFactors) :
    val3 n 797161 = 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_contra hne
  have hv : 1 ≤ padicValNat 3 (n.factorization 797161 + 1) := by
    have := val_geom_one (p := 797161) (e := n.factorization 797161) (by decide) (by decide)
    unfold val3 at hne
    omega
  have hd3 : 3 ∣ n.factorization 797161 + 1 := by
    simpa using (padicValNat_dvd_iff_le (by omega : n.factorization 797161 + 1 ≠ 0)).mpr hv
  have d61 : 61 ∣ n := force_period perf m79 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hd3
  have d151 : 151 ∣ n := force_period perf m79 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hd3
  have dbig : 22996651 ∣ n := force_period perf m79 prime_22996651 (by decide)
    (by decide +kernel) (by decide +kernel) hd3
  let s : Finset ℕ := {3, 5, 61, 151, 797161, 22996651}
  have sub : s ⊆ n.primeFactors := by
    intro x hx
    simp only [s, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact member_of_dvd perf (by decide) d61
    · exact member_of_dvd perf (by decide) d151
    · exact m79
    · exact member_of_dvd perf prime_22996651 dbig
  have eqs : n.primeFactors = s :=
    (Finset.eq_of_subset_of_card_le sub (by rw [card]; decide)).symm
  have top : 2 ≤ ∏ x ∈ n.primeFactors, (if x = 3 then primeRatio 3 12 else primeLimit x) := by
    rw [← perfect_ratio perf]
    refine prod_le_prod ?_ ?_
    · exact fun x hx => primeRatio_nonneg (Nat.prime_of_mem_primeFactors hx).two_le
    · intro x hx
      by_cases hx3 : x = 3
      · subst hx3; simp [h3]
      · simp [hx3, (primeRatio_lt_limit (Nat.prime_of_mem_primeFactors hx).two_le).le]
  rw [eqs] at top
  norm_num [s, prod_insert, primeRatio, primeLimit] at top

private theorem prime_ge_17 {n x : ℕ} (odd : Odd n)
    (no7 : ¬ 7 ∣ n) (no11 : ¬ 11 ∣ n) (no13 : ¬ 13 ∣ n)
    (hx : x ∈ n.primeFactors) (x3 : x ≠ 3) (x5 : x ≠ 5) : 17 ≤ x := by
  have xp := Nat.prime_of_mem_primeFactors hx
  have xd := Nat.dvd_of_mem_primeFactors hx
  have x2 : x ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr xd)
  have x7 : x ≠ 7 := by rintro rfl; exact no7 xd
  have x11 : x ≠ 11 := by rintro rfl; exact no11 xd
  have x13 : x ≠ 13 := by rintro rfl; exact no13 xd
  by_contra! hlt
  interval_cases x <;> norm_num at xp <;> contradiction

private theorem special_prime_ge_4373 {p : ℕ} (hp : p.Prime) (p4 : p % 4 = 1)
    (h243 : 3 ^ 5 ∣ p + 1) : 4373 ≤ p := by
  have hmod : (p + 1) % 972 = 486 := by
    have h1 : 243 ∣ p + 1 := by simpa using h243
    omega
  by_contra! hlt
  have hcases : p = 485 ∨ p = 1457 ∨ p = 2429 ∨ p = 3401 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> norm_num at hp

private theorem upper_bound_six {n p q r : ℕ} (perf : Nat.Perfect n)
    (h3 : n.factorization 3 = 12)
    (decomp : n.primeFactors = {3, 5, 797161, p, q, r})
    (h5_ne : (5 : ℕ) ≠ 797161 ∧ 5 ≠ p ∧ 5 ≠ q ∧ 5 ≠ r)
    (h3_ne : (3 : ℕ) ≠ p ∧ 3 ≠ q ∧ 3 ≠ r)
    (h79_ne : (797161 : ℕ) ≠ p ∧ 797161 ≠ q ∧ 797161 ≠ r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {p0 q0 r0 : ℕ} (hp0 : 2 ≤ p0) (hq0 : 2 ≤ q0) (hr0 : 2 ≤ r0)
    (hp_le : p0 ≤ p) (hq_le : q0 ≤ q) (hr_le : r0 ≤ r) :
    2 ≤ primeRatio 3 12 * primeLimit 5 * primeLimit 797161 *
        primeLimit p0 * primeLimit q0 * primeLimit r0 := by
  have top : 2 ≤ ∏ x ∈ n.primeFactors, (if x = 3 then primeRatio 3 12 else primeLimit x) := by
    rw [← perfect_ratio perf]
    refine prod_le_prod ?_ ?_
    · exact fun x hx => primeRatio_nonneg (Nat.prime_of_mem_primeFactors hx).two_le
    · intro x hx
      by_cases hx3 : x = 3
      · subst hx3; simp [h3]
      · simp [hx3, (primeRatio_lt_limit (Nat.prime_of_mem_primeFactors hx).two_le).le]
  rw [decomp] at top
  simp only [prod_insert, mem_insert, mem_singleton, not_or,
    h3_ne.1, h3_ne.2.1, h3_ne.2.2, h5_ne.1, h5_ne.2.1, h5_ne.2.2.1, h5_ne.2.2.2,
    h79_ne.1, h79_ne.2.1, h79_ne.2.2, hpq, hpr, hqr, prod_singleton,
    show (3 : ℕ) ≠ 5 by decide, show (3 : ℕ) ≠ 797161 by decide,
    ↓reduceIte, not_false_eq_true, and_self, Ne.symm h3_ne.1, Ne.symm h3_ne.2.1,
    Ne.symm h3_ne.2.2, show (5 : ℕ) ≠ 3 by decide, show (797161 : ℕ) ≠ 3 by decide] at top
  have ap := primeLimit_antitone hp0 hp_le
  have aq := primeLimit_antitone hq0 hq_le
  have ar := primeLimit_antitone hr0 hr_le
  have c0 : 0 ≤ primeRatio 3 12 * primeLimit 5 * primeLimit 797161 :=
    mul_nonneg (mul_nonneg (primeRatio_nonneg (by decide)) (primeLimit_nonneg (by decide)))
      (primeLimit_nonneg (by decide))
  have hmul : primeLimit p * (primeLimit q * primeLimit r) ≤
      primeLimit p0 * (primeLimit q0 * primeLimit r0) :=
    mul_le_mul ap (mul_le_mul aq ar (primeLimit_nonneg (by omega)) (primeLimit_nonneg hq0))
      (mul_nonneg (primeLimit_nonneg (by omega)) (primeLimit_nonneg (by omega)))
      (primeLimit_nonneg hp0)
  have hstep := mul_le_mul_of_nonneg_left hmul c0
  linarith

private theorem upper_bound_six_e5_2 {n p q r : ℕ} (perf : Nat.Perfect n)
    (h3 : n.factorization 3 = 12) (h5 : n.factorization 5 = 2)
    (decomp : n.primeFactors = {3, 5, 797161, p, q, r})
    (h5_ne : (5 : ℕ) ≠ 797161 ∧ 5 ≠ p ∧ 5 ≠ q ∧ 5 ≠ r)
    (h3_ne : (3 : ℕ) ≠ p ∧ 3 ≠ q ∧ 3 ≠ r)
    (h79_ne : (797161 : ℕ) ≠ p ∧ 797161 ≠ q ∧ 797161 ≠ r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {p0 q0 r0 : ℕ} (hp0 : 2 ≤ p0) (hq0 : 2 ≤ q0) (hr0 : 2 ≤ r0)
    (hp_le : p0 ≤ p) (hq_le : q0 ≤ q) (hr_le : r0 ≤ r) :
    2 ≤ primeRatio 3 12 * primeRatio 5 2 * primeLimit 797161 *
        primeLimit p0 * primeLimit q0 * primeLimit r0 := by
  have top : 2 ≤ ∏ x ∈ n.primeFactors,
      (if x = 3 then primeRatio 3 12 else if x = 5 then primeRatio 5 2 else primeLimit x) := by
    rw [← perfect_ratio perf]
    refine prod_le_prod ?_ ?_
    · exact fun x hx => primeRatio_nonneg (Nat.prime_of_mem_primeFactors hx).two_le
    · intro x hx
      by_cases hx3 : x = 3
      · subst hx3; simp [h3]
      · by_cases hx5 : x = 5
        · subst hx5; simp [h5]
        · simp [hx3, hx5, (primeRatio_lt_limit (Nat.prime_of_mem_primeFactors hx).two_le).le]
  rw [decomp] at top
  simp only [prod_insert, mem_insert, mem_singleton, not_or,
    h3_ne.1, h3_ne.2.1, h3_ne.2.2, h5_ne.1, h5_ne.2.1, h5_ne.2.2.1, h5_ne.2.2.2,
    h79_ne.1, h79_ne.2.1, h79_ne.2.2, hpq, hpr, hqr, prod_singleton,
    show (3 : ℕ) ≠ 5 by decide, show (3 : ℕ) ≠ 797161 by decide,
    ↓reduceIte, not_false_eq_true, and_self, Ne.symm h3_ne.1, Ne.symm h3_ne.2.1,
    Ne.symm h3_ne.2.2, show (5 : ℕ) ≠ 3 by decide, show (797161 : ℕ) ≠ 3 by decide,
    Ne.symm h5_ne.1, Ne.symm h5_ne.2.1, Ne.symm h5_ne.2.2.1, Ne.symm h5_ne.2.2.2] at top
  have ap := primeLimit_antitone hp0 hp_le
  have aq := primeLimit_antitone hq0 hq_le
  have ar := primeLimit_antitone hr0 hr_le
  have c0 : 0 ≤ primeRatio 3 12 * primeRatio 5 2 * primeLimit 797161 :=
    mul_nonneg (mul_nonneg (primeRatio_nonneg (by decide)) (primeRatio_nonneg (by decide)))
      (primeLimit_nonneg (by decide))
  have hmul : primeLimit p * (primeLimit q * primeLimit r) ≤
      primeLimit p0 * (primeLimit q0 * primeLimit r0) :=
    mul_le_mul ap (mul_le_mul aq ar (primeLimit_nonneg (by omega)) (primeLimit_nonneg hq0))
      (mul_nonneg (primeLimit_nonneg (by omega)) (primeLimit_nonneg (by omega)))
      (primeLimit_nonneg hp0)
  have hstep := mul_le_mul_of_nonneg_left hmul c0
  linarith

private theorem lower_bound_four {n q r : ℕ} (perf : Nat.Perfect n)
    (h3 : n.factorization 3 = 12)
    (m3 : 3 ∈ n.primeFactors) (m5 : 5 ∈ n.primeFactors)
    (mq : q ∈ n.primeFactors) (mr : r ∈ n.primeFactors)
    (q3 : q ≠ 3) (q5 : q ≠ 5) (r3 : r ≠ 3) (r5 : r ≠ 5) (hqr : q ≠ r)
    {a5 aq ar : ℕ} (ha5 : a5 ≤ n.factorization 5)
    (haq : aq ≤ n.factorization q) (har : ar ≤ n.factorization r) :
    primeRatio 3 12 * primeRatio 5 a5 * primeRatio q aq * primeRatio r ar ≤ 2 := by
  have sub : ({3, 5, q, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h := ratio_subset perf sub
    (fun x => if x = 3 then 12 else if x = 5 then a5 else if x = q then aq else ar) (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [h3]
      · simp [ha5]
      · simp [q3, q5, haq]
      · simp [r3, r5, hqr.symm, har])
  simp only [prod_insert, mem_insert, mem_singleton, not_or,
    show (3 : ℕ) ≠ 5 by decide, show (5 : ℕ) ≠ 3 by decide,
    Ne.symm q3, Ne.symm r3, Ne.symm q5, Ne.symm r5, hqr,
    q3, q5, r3, r5, Ne.symm hqr, prod_singleton, ↓reduceIte, not_false_eq_true, and_self] at h
  linarith [mul_assoc (primeRatio 3 12) (primeRatio 5 a5) (primeRatio q aq),
    mul_assoc (primeRatio 3 12 * primeRatio 5 a5) (primeRatio q aq) (primeRatio r ar)]

private theorem lower_bound_four_r_le {n q r r0 : ℕ} (perf : Nat.Perfect n)
    (h3 : n.factorization 3 = 12)
    (m3 : 3 ∈ n.primeFactors) (m5 : 5 ∈ n.primeFactors)
    (mq : q ∈ n.primeFactors) (mr : r ∈ n.primeFactors)
    (q3 : q ≠ 3) (q5 : q ≠ 5) (r3 : r ≠ 3) (r5 : r ≠ 5) (hqr : q ≠ r)
    {a5 aq : ℕ} (ha5 : a5 ≤ n.factorization 5)
    (haq : aq ≤ n.factorization q) (har : 2 ≤ n.factorization r)
    (hr_le : r ≤ r0) :
    primeRatio 3 12 * primeRatio 5 a5 * primeRatio q aq * primeRatio r0 2 ≤ 2 := by
  have h := lower_bound_four perf h3 m3 m5 mq mr q3 q5 r3 r5 hqr ha5 haq har
  have hr2 := (Nat.prime_of_mem_primeFactors mr).two_le
  have hq2 := (Nat.prime_of_mem_primeFactors mq).two_le
  have hanti := primeRatio_two_antitone hr2 hr_le
  have c0 : 0 ≤ primeRatio 3 12 * primeRatio 5 a5 * primeRatio q aq :=
    mul_nonneg (mul_nonneg (primeRatio_nonneg (by decide)) (primeRatio_nonneg (by decide)))
      (primeRatio_nonneg hq2)
  have hstep := mul_le_mul_of_nonneg_left hanti c0
  linarith

private theorem dvd_pow3_ge {p k m : ℕ} (hk : k ≤ padicValNat 3 (p + 1)) (hm : m + 1 = 3 ^ k) :
    m ≤ p := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : 3 ^ k ∣ p + 1 := (padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mpr hk
  have hle : 3 ^ k ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hd
  omega

private theorem case_q17 {n p r : ℕ} (perf : Nat.Perfect n)
    (h3 : n.factorization 3 = 12) (h5_ge6 : 6 ≤ n.factorization 5)
    (m3 : 3 ∈ n.primeFactors) (m5 : 5 ∈ n.primeFactors)
    (qm : 17 ∈ n.primeFactors) (rm : r ∈ n.primeFactors)
    (decomp : n.primeFactors = {3, 5, 797161, p, 17, r})
    (p3 : p ≠ 3) (p5 : p ≠ 5) (p79 : p ≠ 797161)
    (r3 : r ≠ 3) (r5 : r ≠ 5) (r79 : r ≠ 797161)
    (qp : (17 : ℕ) ≠ p) (rp_ne : r ≠ p) (hqr : (17 : ℕ) ≠ r)
    (evq : Even (n.factorization 17)) (hq2 : 2 ≤ n.factorization 17)
    (hr2 : 2 ≤ n.factorization r) (hp19 : 19682 ≤ p)
    (hp177_of : r % 3 = 2 → 177146 ≤ p) : False := by
  have rp_prime := Nat.prime_of_mem_primeFactors rm
  rcases le_or_gt r 242 with hr_le | hr_gt
  · have hlo := lower_bound_four_r_le perf h3 m3 m5 qm rm
      (by decide) (by decide) r3 r5 hqr h5_ge6 hq2 hr2 hr_le
    norm_num [primeRatio] at hlo
  · rcases le_or_gt 260 r with hr_ge | hr_lt
    · have hhi := upper_bound_six perf h3 decomp
        ⟨by decide, p5.symm, by decide, r5.symm⟩
        ⟨p3.symm, by decide, r3.symm⟩
        ⟨p79.symm, by decide, r79.symm⟩
        qp.symm rp_ne.symm hqr
        (by decide : 2 ≤ 19682) (by decide : 2 ≤ 17) (by decide : 2 ≤ 260)
        hp19 le_rfl hr_ge
      norm_num [primeRatio, primeLimit] at hhi
    · have hr_cases : r = 251 ∨ r = 257 := by
        interval_cases r <;> norm_num at rp_prime <;> simp
      rcases hr_cases with rfl | rfl
      · have hp177 : 177146 ≤ p := hp177_of (by decide)
        have h17_ne2 : n.factorization 17 ≠ 2 := by
          intro h172
          have d307 : 307 ∣ n :=
            force_exact perf qm (by norm_num) (by decide) h172 (by decide +kernel)
          have m307 := member_of_dvd perf (by norm_num) d307
          rw [decomp] at m307
          simp only [mem_insert, mem_singleton] at m307
          omega
        have h17_ge4 : 4 ≤ n.factorization 17 := by
          have := Nat.even_iff.mp evq
          omega
        have hlo := lower_bound_four perf h3 m3 m5 qm rm
          (by decide) (by decide) r3 r5 hqr h5_ge6 h17_ge4 hr2
        norm_num [primeRatio] at hlo
      · have hp177 : 177146 ≤ p := hp177_of (by decide)
        have hhi := upper_bound_six perf h3 decomp
          ⟨by decide, p5.symm, by decide, r5.symm⟩
          ⟨p3.symm, by decide, r3.symm⟩
          ⟨p79.symm, by decide, r79.symm⟩
          qp.symm rp_ne.symm hqr
          (by decide : 2 ≤ 177146) (by decide : 2 ≤ 17) (by decide : 2 ≤ 257)
          hp177 le_rfl le_rfl
        norm_num [primeRatio, primeLimit] at hhi

private theorem case_q19 {n p r : ℕ} (perf : Nat.Perfect n)
    (h3 : n.factorization 3 = 12) (h5_ge6 : 6 ≤ n.factorization 5)
    (m3 : 3 ∈ n.primeFactors) (m5 : 5 ∈ n.primeFactors)
    (qm : 19 ∈ n.primeFactors) (rm : r ∈ n.primeFactors)
    (decomp : n.primeFactors = {3, 5, 797161, p, 19, r})
    (p3 : p ≠ 3) (p5 : p ≠ 5) (p79 : p ≠ 797161)
    (r3 : r ≠ 3) (r5 : r ≠ 5) (r79 : r ≠ 797161)
    (qp : (19 : ℕ) ≠ p) (rp_ne : r ≠ p) (hqr : (19 : ℕ) ≠ r)
    (hq2 : 2 ≤ n.factorization 19) (hr2 : 2 ≤ n.factorization r)
    (p_ge_4373 : 4373 ≤ p)
    (sum_all : val3 n p + (val3 n 19 + val3 n r) = 12)
    (vp_eq : val3 n p = padicValNat 3 (p + 1) + padicValNat 3 ((n.factorization p + 1) / 2))
    (cap_k : padicValNat 3 ((n.factorization p + 1) / 2) ≤
      (if (19 : ℕ) % 3 = 1 then 1 else 0) + (if r % 3 = 1 then 1 else 0) + 1) : False := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have rp_prime := Nat.prime_of_mem_primeFactors rm
  rcases le_or_gt r 94 with hr_le | hr_gt
  · have hlo := lower_bound_four_r_le perf h3 m3 m5 qm rm
      (by decide) (by decide) r3 r5 hqr h5_ge6 hq2 hr2 hr_le
    norm_num [primeRatio] at hlo
  · rcases le_or_gt 99 r with hr_ge | hr_lt
    · have hhi := upper_bound_six perf h3 decomp
        ⟨by decide, p5.symm, by decide, r5.symm⟩
        ⟨p3.symm, by decide, r3.symm⟩
        ⟨p79.symm, by decide, r79.symm⟩
        qp.symm rp_ne.symm hqr
        (by decide : 2 ≤ 4373) (by decide : 2 ≤ 19) (by decide : 2 ≤ 99)
        p_ge_4373 le_rfl hr_ge
      norm_num [primeRatio, primeLimit] at hhi
    · have hr97 : r = 97 := by
        interval_cases r <;> norm_num at rp_prime
        rfl
      subst hr97
      have v19_0 : val3 n 19 = 0 := by
        by_contra hne
        have hv : 1 ≤ padicValNat 3 (n.factorization 19 + 1) := by
          have := val_geom_one (p := 19) (e := n.factorization 19) (by decide) (by decide)
          unfold val3 at hne
          omega
        have hd3 : 3 ∣ n.factorization 19 + 1 := by
          simpa using (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr hv
        have d127 : 127 ∣ n := force_period perf qm (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hd3
        have m127 := member_of_dvd perf (by decide) d127
        rw [decomp] at m127
        simp only [mem_insert, mem_singleton] at m127
        omega
      have v97_0 : val3 n 97 = 0 := by
        by_contra hne
        have hv : 1 ≤ padicValNat 3 (n.factorization 97 + 1) := by
          have := val_geom_one (p := 97) (e := n.factorization 97) (by decide) (by decide)
          unfold val3 at hne
          omega
        have hd3 : 3 ∣ n.factorization 97 + 1 := by
          simpa using (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr hv
        have d3169 : 3169 ∣ n := force_period perf rm (by norm_num) (by decide)
          (by decide +kernel) (by decide +kernel) hd3
        have m3169 := member_of_dvd perf (by norm_num) d3169
        rw [decomp] at m3169
        simp only [mem_insert, mem_singleton] at m3169
        omega
      have vp_9 : 9 ≤ padicValNat 3 (p + 1) := by
        norm_num at cap_k
        omega
      have hp19 : 19682 ≤ p := dvd_pow3_ge vp_9 (by norm_num)
      have hhi := upper_bound_six perf h3 decomp
        ⟨by decide, p5.symm, by decide, r5.symm⟩
        ⟨p3.symm, by decide, r3.symm⟩
        ⟨p79.symm, by decide, r79.symm⟩
        qp.symm rp_ne.symm hqr
        (by decide : 2 ≤ 19682) (by decide : 2 ≤ 19) (by decide : 2 ≤ 97)
        hp19 le_rfl le_rfl
      norm_num [primeRatio, primeLimit] at hhi

end SixPrimeTwelve

open SixPrimeTwelve Finset

theorem OMA.solution : OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro n odd card no7 no11 no13 h3 h5 d79 perf
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have m3 := member_of_exp (show 0 < n.factorization 3 by omega)
  have m5 := member_of_exp (show 0 < n.factorization 5 by omega)
  have m79 := member_of_dvd perf prime_797161 d79
  have v3_3 : val3 n 3 = 0 := by
    unfold val3
    rw [h3]
    decide +kernel
  have v3_79 : val3 n 797161 = 0 := val3_797161_eq_zero perf card h3 m3 m5 m79
  have v3_5_le : val3 n 5 ≤ 1 := by
    rcases Nat.even_or_odd (n.factorization 5) with ev | od
    · rw [val_zero (by decide) ev]; decide
    · exact geom_five_limit perf no7 m5 od
  let s := ((n.primeFactors.erase 3).erase 5).erase 797161
  have m5' : 5 ∈ n.primeFactors.erase 3 := mem_erase.mpr ⟨by decide, m5⟩
  have m79' : 797161 ∈ (n.primeFactors.erase 3).erase 5 :=
    mem_erase.mpr ⟨by decide, mem_erase.mpr ⟨by decide, m79⟩⟩
  have hs : s.card = 3 := by
    simp [s, card_erase_of_mem m79', card_erase_of_mem m5', card_erase_of_mem m3, card]
  have sum_all : (∑ x ∈ n.primeFactors, val3 n x) = 12 := (sum_val_three perf).trans h3
  rw [← Finset.add_sum_erase _ _ m3, ← Finset.add_sum_erase _ _ m5',
    ← Finset.add_sum_erase _ _ m79', v3_3, v3_79, zero_add, zero_add] at sum_all
  change val3 n 5 + ∑ x ∈ s, val3 n x = 12 at sum_all
  -- Step 1: There is a special prime p ∈ s with p % 3 = 2 and Odd (n.factorization p).
  have hspec : ∃ p ∈ s, p % 3 = 2 ∧ Odd (n.factorization p) := by
    by_contra! absent
    have hbound : (∑ x ∈ s, val3 n x) ≤ ∑ _x ∈ s, 3 := by
      apply Finset.sum_le_sum
      intro x hx
      have ⟨x79, x5, x3, xm⟩ : x ≠ 797161 ∧ x ≠ 5 ∧ x ≠ 3 ∧ x ∈ n.primeFactors := by
        simpa [s] using hx
      have nz := prime_residue_ne_zero xm x3
      by_cases rx : x % 3 = 1
      · have x2 := (Nat.prime_of_mem_primeFactors xm).two_le
        let u := ((n.primeFactors.erase 3).erase 5).erase x
        have xm' : x ∈ (n.primeFactors.erase 3).erase 5 :=
          mem_erase.mpr ⟨x5, mem_erase.mpr ⟨x3, xm⟩⟩
        have hu : u.card = 3 := by
          simp [u, card_erase_of_mem xm', card_erase_of_mem m5', card_erase_of_mem m3, card]
        have cap := cap_cyclo perf xm (m := 1) (k := n.factorization x + 1)
          (by decide) (by simp) (by simpa) (by simpa) u
          (fun w _ _ w3 w5 wm wx _ => mem_erase.mpr ⟨wx, mem_erase.mpr ⟨w5, mem_erase.mpr ⟨w3, wm⟩⟩⟩)
        simpa [val3, val_geom_one x2 rx, hu] using cap
      · have rx2 : x % 3 = 2 := by omega
        rw [val_zero rx2 (Nat.not_odd_iff_even.mp (absent x hx rx2))]
        decide
    simp [hs] at hbound
    omega
  obtain ⟨p, ps, rp, po⟩ := hspec
  have ⟨p79, p5, p3, pm⟩ : p ≠ 797161 ∧ p ≠ 5 ∧ p ≠ 3 ∧ p ∈ n.primeFactors := by
    simpa [s] using ps
  have pp : p.Prime := Nat.prime_of_mem_primeFactors pm
  have p4 : p % 4 = 1 := special_four perf odd pm po
  have ev5 : Even (n.factorization 5) := exponent_even_of_special perf odd m5 pm p5.symm po
  have v3_5 : val3 n 5 = 0 := val_zero (by decide) ev5
  rw [v3_5, zero_add] at sum_all
  -- Decompose s.erase p = {q, r} with q < r.
  let t := s.erase p
  have ht : t.card = 2 := by simp [t, card_erase_of_mem ps, hs]
  obtain ⟨q', r', hne', ht'⟩ := card_eq_two.mp ht
  have ⟨q, r, hqr_lt, ht_eq⟩ : ∃ q r, q < r ∧ t = {q, r} := by
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact ⟨q', r', hlt, ht'⟩
    · exact ⟨r', q', hgt, by rw [ht', pair_comm]⟩
  have hqr : q ≠ r := hqr_lt.ne
  have qt : q ∈ t := by rw [ht_eq]; simp
  have rt : r ∈ t := by rw [ht_eq]; simp
  have ⟨qp, q79, q5, q3, qm⟩ : q ≠ p ∧ q ≠ 797161 ∧ q ≠ 5 ∧ q ≠ 3 ∧ q ∈ n.primeFactors := by
    simpa [t, s] using qt
  have ⟨rp_ne, r79, r5, r3, rm⟩ : r ≠ p ∧ r ≠ 797161 ∧ r ≠ 5 ∧ r ≠ 3 ∧ r ∈ n.primeFactors := by
    simpa [t, s] using rt
  have qp_prime := Nat.prime_of_mem_primeFactors qm
  have rp_prime := Nat.prime_of_mem_primeFactors rm
  have q_ge17 : 17 ≤ q := prime_ge_17 odd no7 no11 no13 qm q3 q5
  have r_ge17 : 17 ≤ r := prime_ge_17 odd no7 no11 no13 rm r3 r5
  have evq : Even (n.factorization q) := exponent_even_of_special perf odd qm pm qp po
  have evr : Even (n.factorization r) := exponent_even_of_special perf odd rm pm rp_ne po
  have hq2 : 2 ≤ n.factorization q := by
    have := exponent_pos_of_dvd perf qp_prime (Nat.dvd_of_mem_primeFactors qm)
    have := Nat.even_iff.mp evq
    omega
  have hr2 : 2 ≤ n.factorization r := by
    have := exponent_pos_of_dvd perf rp_prime (Nat.dvd_of_mem_primeFactors rm)
    have := Nat.even_iff.mp evr
    omega
  have decomp : n.primeFactors = {3, 5, 797161, p, q, r} := by
    ext x
    constructor
    · intro hx
      by_cases h1 : x = 3; · simp [h1]
      by_cases h2 : x = 5; · simp [h2]
      by_cases h3' : x = 797161; · simp [h3']
      by_cases h4 : x = p; · simp [h4]
      have hxt : x ∈ t := mem_erase.mpr ⟨h4, mem_erase.mpr ⟨h3', mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hx⟩⟩⟩⟩
      rw [ht_eq] at hxt
      simp only [mem_insert, mem_singleton] at hxt ⊢
      rcases hxt with rfl | rfl <;> simp
    · intro hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  -- Step 2: 3-adic valuation bounds on p, q, r.
  rw [← Finset.add_sum_erase _ _ ps] at sum_all
  change val3 n p + ∑ x ∈ t, val3 n x = 12 at sum_all
  rw [ht_eq, sum_pair hqr] at sum_all
  have cap_k : padicValNat 3 ((n.factorization p + 1) / 2) ≤
      (if q % 3 = 1 then 1 else 0) + (if r % 3 = 1 then 1 else 0) + 1 := by
    let kp := (n.factorization p + 1) / 2
    have hkp : n.factorization p + 1 = 2 * kp := by
      have := Nat.odd_iff.mp po; dsimp [kp]; omega
    let sp : Finset ℕ := ({797161, q, r} : Finset ℕ).filter (fun w => w % 3 = 1)
    have hcap := cap_cyclo perf pm (m := 2) (k := kp) (by decide) hkp
      (by have := pp.two_le; nlinarith) (by rw [Nat.pow_mod, rp]) sp (by
        intro w i wp w3 w5 wm wne hd
        have wres := cyclo_residue wp w3 hd
        rw [decomp] at wm
        simp only [mem_insert, mem_singleton] at wm
        have : w = 797161 ∨ w = q ∨ w = r := by omega
        simp [sp, wres, this])
    have hcard : sp.card ≤ (if q % 3 = 1 then 1 else 0) + (if r % 3 = 1 then 1 else 0) + 1 := by
      have hsub : sp ⊆ ({797161} : Finset ℕ) ∪
          (if q % 3 = 1 then {q} else ∅) ∪ (if r % 3 = 1 then {r} else ∅) := by
        intro w hw
        simp only [sp, mem_filter, mem_insert, mem_singleton] at hw
        rcases hw.1 with rfl | rfl | rfl
        · simp
        · simp [hw.2]
        · simp [hw.2]
      calc sp.card
          ≤ (({797161} : Finset ℕ) ∪ (if q % 3 = 1 then {q} else ∅) ∪
              (if r % 3 = 1 then {r} else ∅)).card := card_le_card hsub
        _ ≤ (({797161} : Finset ℕ) ∪ (if q % 3 = 1 then {q} else ∅)).card +
              (if r % 3 = 1 then ({r} : Finset ℕ) else ∅).card := card_union_le _ _
        _ ≤ ({797161} : Finset ℕ).card + (if q % 3 = 1 then ({q} : Finset ℕ) else ∅).card +
              (if r % 3 = 1 then ({r} : Finset ℕ) else ∅).card :=
            Nat.add_le_add_right (card_union_le _ _) _
        _ = (if q % 3 = 1 then 1 else 0) + (if r % 3 = 1 then 1 else 0) + 1 := by
            split_ifs <;> simp
    exact hcap.trans hcard
  have val_even_bound (x y : ℕ) (xm : x ∈ n.primeFactors) (x3 : x ≠ 3)
      (evx : Even (n.factorization x))
      (hcov : ∀ w ∈ n.primeFactors, w = 3 ∨ w = 5 ∨ w = 797161 ∨ w = p ∨ w = x ∨ w = y) :
      val3 n x ≤ if x % 3 = 1 then (if y % 3 = 1 then 2 else 1) else 0 := by
    have nz := prime_residue_ne_zero xm x3
    by_cases rx : x % 3 = 1
    · simp only [rx, ↓reduceIte]
      have x2 := (Nat.prime_of_mem_primeFactors xm).two_le
      let sx : Finset ℕ := ({797161, y} : Finset ℕ).filter (fun w => w % 3 = 1)
      have hcap := cap_cyclo perf xm (m := 1) (k := n.factorization x + 1)
        (by decide) (by simp) (by simpa) (by simpa) sx (by
          intro w i wp w3 w5 wm wne hd
          have wres := cyclo_residue wp w3 hd
          have hw := hcov w wm
          have : w = 797161 ∨ w = y := by omega
          simp [sx, wres, this])
      have hcard : sx.card ≤ if y % 3 = 1 then 2 else 1 := by
        split_ifs with ry
        · exact (card_filter_le _ _).trans (card_le_two)
        · have : sx ⊆ {797161} := by
            intro w hw
            simp only [sx, mem_filter, mem_insert, mem_singleton] at hw
            rcases hw.1 with rfl | rfl
            · simp
            · exact False.elim (ry hw.2)
          exact (card_le_card this).trans (by simp)
      unfold val3
      rw [val_geom_one x2 rx]
      exact hcap.trans hcard
    · have rx2 : x % 3 = 2 := by omega
      simp only [rx, ↓reduceIte]
      rw [val_zero rx2 evx]
  have vq_le : val3 n q ≤ if q % 3 = 1 then (if r % 3 = 1 then 2 else 1) else 0 :=
    val_even_bound q r qm q3 evq (by
      intro w hw; rw [decomp] at hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have vr_le : val3 n r ≤ if r % 3 = 1 then (if q % 3 = 1 then 2 else 1) else 0 :=
    val_even_bound r q rm r3 evr (by
      intro w hw; rw [decomp] at hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have vp_eq : val3 n p = padicValNat 3 (p + 1) + padicValNat 3 ((n.factorization p + 1) / 2) :=
    val_neg_one_odd pp.two_le rp po
  have vp_5 : 5 ≤ padicValNat 3 (p + 1) := by
    split_ifs at cap_k vq_le vr_le <;> omega
  have p_ge_4373 : 4373 ≤ p :=
    special_prime_ge_4373 pp p4 ((padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mpr vp_5)
  have p_ge_19682 (h2 : q % 3 = 2 ∨ r % 3 = 2) : 19682 ≤ p := by
    have vp_9 : 9 ≤ padicValNat 3 (p + 1) := by
      split_ifs at cap_k vq_le vr_le <;> omega
    exact dvd_pow3_ge vp_9 (by norm_num)
  have p_ge_177146 (hq2' : q % 3 = 2) (hr2' : r % 3 = 2) : 177146 ≤ p := by
    have vp_11 : 11 ≤ padicValNat 3 (p + 1) := by
      split_ifs at cap_k vq_le vr_le <;> omega
    exact dvd_pow3_ge vp_11 (by norm_num)
  -- Step 3: Rule out n.factorization 5 = 4 and n.factorization 5 = 2, hence 6 ≤ n.factorization 5.
  have h5_ne4 : n.factorization 5 ≠ 4 := by
    intro h54
    exact no11 (force_exact perf m5 (by decide) (by decide) h54 (by decide +kernel))
  have h5_ne2 : n.factorization 5 ≠ 2 := by
    intro h52
    have d31 : 31 ∣ n := force_exact perf m5 (by decide) (by decide) h52 (by decide +kernel)
    have m31 : 31 ∈ n.primeFactors := member_of_dvd perf (by decide) d31
    rw [decomp] at m31
    simp only [mem_insert, mem_singleton] at m31
    have h31_qr : q = 31 ∨ r = 31 := by omega
    have ⟨x, xm, x3, x5, x31, x2, hdecomp_x⟩ :
        ∃ x, x ∈ n.primeFactors ∧ x ≠ 3 ∧ x ≠ 5 ∧ x ≠ 31 ∧ 2 ≤ n.factorization x ∧
          n.primeFactors = {3, 5, 797161, p, 31, x} ∧ x ≠ p ∧ x ≠ 797161 := by
      rcases h31_qr with rfl | rfl
      · exact ⟨r, rm, r3, r5, hqr.symm, hr2, decomp, rp_ne, r79⟩
      · exact ⟨q, qm, q3, q5, hqr, hq2,
          by rw [decomp]; ext w; simp only [mem_insert, mem_singleton]; exact
            ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
             fun h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp⟩,
          qp, q79⟩
    rcases le_or_gt x 23 with hx_le | hx_gt
    · have hlo := lower_bound_four_r_le perf h3 m3 m5 (member_of_dvd perf (by decide) d31) xm
        (by decide) (by decide) x3 x5 x31.symm (by omega : 2 ≤ n.factorization 5)
        (by rcases h31_qr with rfl | rfl <;> assumption) x2 hx_le
      norm_num [primeRatio] at hlo
    · have xp := Nat.prime_of_mem_primeFactors xm
      have hx29 : 29 ≤ x := by
        by_contra! hlt
        interval_cases x <;> norm_num at xp
      have hhi := upper_bound_six_e5_2 perf h3 h52 hdecomp_x.1
        ⟨by decide, p5.symm, by decide, x5.symm⟩
        ⟨p3.symm, by decide, x3.symm⟩
        ⟨p79.symm, by decide, hdecomp_x.2.2.symm⟩
        (by omega) hdecomp_x.2.1.symm x31.symm
        (by decide : 2 ≤ 4373) (by decide : 2 ≤ 31) (by decide : 2 ≤ 29)
        p_ge_4373 le_rfl hx29
      norm_num [primeRatio, primeLimit] at hhi
  have h5_ge6 : 6 ≤ n.factorization 5 := by
    have := Nat.even_iff.mp ev5
    omega
  -- Step 4: Eliminate q ≥ 31 by upper bound.
  have hq_lt31 : q < 31 := by
    by_contra! hq31
    have hr37 : 37 ≤ r := by
      by_contra! hlt
      interval_cases r <;> norm_num at rp_prime <;> omega
    have hhi := upper_bound_six perf h3 decomp
      ⟨by decide, p5.symm, q5.symm, r5.symm⟩
      ⟨p3.symm, q3.symm, r3.symm⟩
      ⟨p79.symm, q79.symm, r79.symm⟩
      qp.symm rp_ne.symm hqr
      (by decide : 2 ≤ 4373) (by decide : 2 ≤ 31) (by decide : 2 ≤ 37)
      p_ge_4373 hq31 hr37
    norm_num [primeRatio, primeLimit] at hhi
  -- Step 5: q ∈ {17, 19, 23, 29}.
  have hq_cases : q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 := by
    interval_cases q <;> norm_num at qp_prime <;> simp
  rcases hq_cases with rfl | rfl | rfl | rfl
  · exact case_q17 perf h3 h5_ge6 m3 m5 qm rm decomp p3 p5 p79 r3 r5 r79
      qp rp_ne hqr evq hq2 hr2 (p_ge_19682 (Or.inl (by decide)))
      (fun hr2' => p_ge_177146 (by decide) hr2')
  · exact case_q19 perf h3 h5_ge6 m3 m5 qm rm decomp p3 p5 p79 r3 r5 r79
      qp rp_ne hqr hq2 hr2 p_ge_4373 sum_all vp_eq cap_k
  · -- Case q = 23 (23 % 3 = 2, so 19682 ≤ p).
    have hp19 : 19682 ≤ p := p_ge_19682 (Or.inl (by decide))
    rcases le_or_gt r 50 with hr_le | hr_gt
    · have hlo := lower_bound_four_r_le perf h3 m3 m5 qm rm
        q3 q5 r3 r5 hqr h5_ge6 hq2 hr2 hr_le
      norm_num [primeRatio] at hlo
    · have hhi := upper_bound_six perf h3 decomp
        ⟨by decide, p5.symm, q5.symm, r5.symm⟩
        ⟨p3.symm, q3.symm, r3.symm⟩
        ⟨p79.symm, q79.symm, r79.symm⟩
        qp.symm rp_ne.symm hqr
        (by decide : 2 ≤ 19682) (by decide : 2 ≤ 23) (by decide : 2 ≤ 51)
        hp19 le_rfl hr_gt
      norm_num [primeRatio, primeLimit] at hhi
  · -- Case q = 29 (29 % 3 = 2, so 19682 ≤ p).
    have hp19 : 19682 ≤ p := p_ge_19682 (Or.inl (by decide))
    rcases le_or_gt r 34 with hr_le | hr_gt
    · have hlo := lower_bound_four_r_le perf h3 m3 m5 qm rm
        q3 q5 r3 r5 hqr h5_ge6 hq2 hr2 hr_le
      norm_num [primeRatio] at hlo
    · have hhi := upper_bound_six perf h3 decomp
        ⟨by decide, p5.symm, q5.symm, r5.symm⟩
        ⟨p3.symm, q3.symm, r3.symm⟩
        ⟨p79.symm, q79.symm, r79.symm⟩
        qp.symm rp_ne.symm hqr
        (by decide : 2 ≤ 19682) (by decide : 2 ≤ 29) (by decide : 2 ≤ 35)
        hp19 le_rfl hr_gt
      norm_num [primeRatio, primeLimit] at hhi
