import OMAReductions.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1
import Mathlib

-- Reduction WieferichPrime.exists_isWieferichPrimeBase_47.R1.H1.R2 of step WieferichPrime.exists_isWieferichPrimeBase_47.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R2

open Finset

-- It suffices to find one length and one square divisor per indicated base.
-- No primality or relative primality conditions are imposed on the pair.
def H1 : Prop :=
  ∀ y : ℕ, 1 < y → Even y → Squarefree (y^2+1) → Squarefree (y^4+y^2+1) →
    ∃ n d : ℕ, d^2 ∣ (∑ i ∈ range n, (y^2)^i) ∧ ¬ d ∣ n

def H2 : Prop :=
  ∀ y : ℕ, 1 < y → Odd y → Squarefree (y^2+1) → Squarefree (y^4+y^2+1) →
    ∃ n d : ℕ, d^2 ∣ (∑ i ∈ range n, (y^2)^i) ∧ ¬ d ∣ n

variable {a n p x m : ℕ}

-- A repunit in base x is the geometric sum of length n.
private lemma row_mul (hx : 1 < x) (n : ℕ) : (∑ j ∈ range n, x^j) * (x-1) = x^n - 1 :=
  geom_sum_mul_of_one_le hx.le n

private lemma row_pos (hx : 1 < x) (hn : 0 < n) : 0 < (∑ j ∈ range n, x^j) := by
  have h := row_mul hx n
  have := one_lt_pow₀ hx hn.ne'
  exact Nat.pos_of_mul_pos_right (show 0 < (∑ j ∈ range n, x^j) * (x-1) by omega)

private lemma row_mod (hx : 1 < x) (hd : p ∣ x-1) (n : ℕ) : (((∑ j ∈ range n, x^j) : ℕ) : ZMod p) = n := by
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_sub hx.le,Nat.cast_one,sub_eq_zero] at he
  simp [he]

private lemma not_base (hp : p.Prime) (hx : 1 < x) (hd : p ∣ x-1) : ¬ p ∣ x := by
  intro h
  have he := Nat.dvd_sub h hd
  rw [Nat.sub_sub_self hx.le] at he
  exact hp.not_dvd_one he

-- A prime of x-1 contributes exactly as much to the repunit as to n.
-- At 2 this uses x congruent to 1 modulo 4, automatic for odd squares.
private lemma row_val_odd (hp : p.Prime) (ho : Odd p) (hx : 1 < x)
    (hn : 0 < n) (hd : p ∣ x-1) :
    ((∑ j ∈ range n, x^j)).factorization p = n.factorization p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := padicValNat.pow_sub_pow ho hx hd (not_base hp hx hd) hn.ne'
  rw [one_pow,←row_mul hx,←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,
    ←Nat.factorization_def _ hp,Nat.factorization_mul (row_pos hx hn).ne'
      (Nat.sub_pos_of_lt hx).ne',Finsupp.add_apply] at h
  omega

private lemma row_val_two (hx : 1 < x) (hn : 0 < n) (h4 : 4 ∣ x-1) :
    ((∑ j ∈ range n, x^j)).factorization 2 = n.factorization 2 := by
  have hd : 2 ∣ x-1 := dvd_trans (by decide : 2 ∣ 4) h4
  by_cases he : Even n
  · have h := Nat.two_pow_sub_pow hd (not_base Nat.prime_two hx hd) he
    rw [one_pow,←row_mul hx] at h
    have hx' : (x+1).factorization 2 = 1 := by
      have h1 : 2 ∣ x+1 := by omega
      have h2 : ¬ 2^2 ∣ x+1 := by norm_num;omega
      have hv := Nat.prime_two.factorization_pos_of_dvd (by omega : x+1 ≠ 0) h1
      rw [Nat.prime_two.pow_dvd_iff_le_factorization (by omega : x+1 ≠ 0)] at h2
      omega
    have conv {m : ℕ} (hm : m ≠ 0) :
        emultiplicity 2 m = ↑(m.factorization 2) := by
      rw [Nat.factorization_def _ Nat.prime_two,padicValNat_eq_emultiplicity_of_ne_one (by decide) hm]
    have hx1 := (Nat.sub_pos_of_lt hx).ne'
    have hr := (row_pos hx hn).ne'
    rw [conv (mul_ne_zero hr hx1),conv (by omega : x+1 ≠ 0),conv hx1,conv hn.ne',
      Nat.factorization_mul hr hx1,Finsupp.add_apply,hx'] at h
    norm_cast at h
    omega
  · have h2 : ¬ 2 ∣ n := fun h => he (even_iff_two_dvd.mpr h)
    have hr : ¬ 2 ∣ (∑ j ∈ range n, x^j) := by
      rw [← ZMod.natCast_eq_zero_iff,row_mod hx hd]
      exact mt (ZMod.natCast_eq_zero_iff _ _).mp h2
    rw [Nat.factorization_eq_zero_of_not_dvd hr,Nat.factorization_eq_zero_of_not_dvd h2]

private lemma square_control (hp : p.Prime) (hx : 1 < x) (hn : 0 < n)
    (hd : p ∣ x-1) (h4 : p = 2 → 4 ∣ x-1) :
    (x^n-1).factorization p = (x-1).factorization p + n.factorization p := by
  rw [←row_mul hx,Nat.factorization_mul (row_pos hx hn).ne' (Nat.sub_pos_of_lt hx).ne',
    Finsupp.add_apply,add_comm]
  by_cases ht : p = 2
  · subst p
    rw [row_val_two hx hn (h4 rfl)]
  · rw [row_val_odd hp (hp.odd_of_ne_two ht) hx hn hd]

-- Compare the square divisor with valuations at a multiple of the exponent.
private lemma lift_to_multiple {d t : ℕ} (ha : 1 < a) (hn : 0 < n) (hd : d^2 ∣ a^n-1)
    (hp : p.Prime) (ht : 0 < t) (hf : p ∣ a^t-1) (h4 : p = 2 → 4 ∣ a^t-1) :
    2 * d.factorization p ≤ (a^t-1).factorization p + n.factorization p := by
  have ht' := one_lt_pow₀ ha ht.ne'
  have hd0 := Nat.pos_of_dvd_of_pos hd (Nat.sub_pos_of_lt (one_lt_pow₀ ha hn.ne'))
  have hdiv : d^2 ∣ (a^t)^n-1 := by
    rw [←pow_mul]
    exact hd.trans (Nat.pow_sub_one_dvd_pow_sub_one a (dvd_mul_left n t))
  have h := (Nat.factorization_le_iff_dvd hd0.ne'
    (Nat.sub_pos_of_lt (one_lt_pow₀ ht' hn.ne')).ne').mpr hdiv p
  rw [square_control hp ht' hn hf h4,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h
  exact h

private lemma factor_order {d : ℕ} (hd : 0 < d) (hn : 0 < n) (h : ¬d ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ n.factorization p < d.factorization p := by
  rw [← Nat.factorization_le_iff_dvd hd.ne' hn.ne'] at h
  change ¬∀ p, d.factorization p ≤ n.factorization p at h
  push Not at h
  obtain ⟨p,hp⟩ := h
  have hpr : p.Prime := by
    by_contra he
    rw [Nat.factorization_eq_zero_of_not_prime d he] at hp
    omega
  exact ⟨p,hpr,(hpr.dvd_iff_one_le_factorization hd.ne').mpr (by omega),hp⟩

-- Select a prime at which the square root exceeds the length in valuation.
-- The valuation formulas exclude every prime dividing x-1.
private lemma rep_prime {d : ℕ} (hx : 1 < x) (h4 : 2 ∣ x ∨ 4 ∣ x-1)
    (hd : d^2 ∣ (∑ j ∈ range n, x^j)) (hbad : ¬d ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ n.factorization p < d.factorization p ∧ ¬p ∣ x-1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => hbad (by rw [h];exact dvd_zero _))
  have hpos := Nat.pos_of_dvd_of_pos hd (row_pos hx hn)
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => by subst d; simp at hpos)
  obtain ⟨p,hp,hpd,hlt⟩ := factor_order hd0 hn hbad
  refine ⟨p,hp,hpd,hlt,?_⟩
  intro he
  have hv : ((∑ j ∈ range n, x^j)).factorization p = n.factorization p := by
    by_cases ht : p = 2
    · subst p
      exact row_val_two hx hn (h4.resolve_left (not_base Nat.prime_two hx he))
    · exact row_val_odd hp (hp.odd_of_ne_two ht) hx hn he
  have hdiv := (Nat.factorization_le_iff_dvd hd0.ne' (row_pos hx hn).ne').mpr
    ((dvd_pow (dvd_refl d) (by decide : 2 ≠ 0)).trans hd) p
  omega

private lemma parity_power (a : ℕ) (hm : 2 ≤ m) :
    2 ∣ a^m.factorial ∨ 4 ∣ a^m.factorial-1 := by
  by_cases h : 2 ∣ a
  · exact Or.inl (dvd_pow h (Nat.factorial_pos m).ne')
  · have hc : a.Coprime 4 := (Nat.prime_two.coprime_iff_not_dvd.mpr h).symm.pow_right 2
    have he := Nat.ModEq.pow_totient hc
    rw [show Nat.totient 4 = 2 by decide] at he
    exact Or.inr (he.symm.dvd'.trans (Nat.pow_sub_one_dvd_pow_sub_one a
      (Nat.dvd_factorial (by decide) hm)))

-- Specialize to x = a^(m!). Fermat excludes every prime through m.
-- Lifting at exponent p-1 then gives at least two copies of p there.
private lemma rep_large {d : ℕ} (ha : 1 < a) (hm : 2 ≤ m)
    (hd : d^2 ∣ (∑ j ∈ range n, (a^m.factorial)^j)) (hbad : ¬ d ∣ n) :
    ∃ p : ℕ, m < p ∧ p.Prime ∧ p^2 ∣ a^(p-1)-1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => hbad (by rw [h];exact dvd_zero _))
  have hx := one_lt_pow₀ ha (Nat.factorial_pos m).ne'
  obtain ⟨p,hp,hpd,hlt,hnew⟩ := rep_prime hx (parity_power a hm) hd hbad
  have hd' : d^2 ∣ a^(m.factorial*n)-1 := by
    rw [pow_mul,←row_mul hx]
    exact hd.trans (dvd_mul_right _ _)
  have hsub := Nat.sub_pos_of_lt hp.one_lt
  have hmn := Nat.mul_pos (Nat.factorial_pos m) hn
  have hcop : a.Coprime p := by
    apply (hp.coprime_iff_not_dvd.mpr _).symm
    have he := (dvd_pow hpd (by decide : 2 ≠ 0)).trans hd'
    exact fun h => not_base hp (one_lt_pow₀ ha hmn.ne') he (dvd_pow h hmn.ne')
  have hF := (Nat.ModEq.pow_card_sub_one_eq_one hp hcop).symm.dvd'
  have hbig : m < p := by
    by_contra! hpm
    exact hnew (hF.trans (Nat.pow_sub_one_dvd_pow_sub_one a
      (Nat.dvd_factorial hsub (by omega : p-1 ≤ m))))
  refine ⟨p,hbig,hp,?_⟩
  have h := lift_to_multiple ha hmn hd' hp hsub hF (by omega)
  have hpf : ¬p ∣ m.factorial := mt hp.dvd_factorial.mp hbig.not_ge
  rw [Nat.factorization_mul (Nat.factorial_pos m).ne' hn.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpf] at h
  rw [hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt (one_lt_pow₀ ha hsub.ne')).ne']
  omega

private lemma easy_square {q : ℕ} (hq : q.Prime) (h : ¬ q^2 ∣ (∑ j ∈ range q, x^j))
    (hs : ¬ Squarefree ((∑ j ∈ range q, x^j))) :
    ∃ d : ℕ, d^2 ∣ (∑ j ∈ range q, x^j) ∧ ¬ d ∣ q := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hd⟩ := hs
  rw [←sq] at hd
  refine ⟨p,hd,fun hdiv => ?_⟩
  have he : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdiv
  exact h (by rwa [he] at hd)

-- A repeated prime in either short sum automatically beats the length.
-- The residue tables rule out 4 dividing the first or 9 dividing the second.
private lemma short_cases (y : ℕ)
    (h : ¬ Squarefree (y^2+1) ∨ ¬ Squarefree (y^4+y^2+1)) :
    ∃ n d : ℕ, d^2 ∣ (∑ j ∈ range n, (y^2)^j) ∧ ¬ d ∣ n := by
  rcases h with h|h
  · have hr : (∑ j ∈ range 2, (y^2)^j) = y^2+1 := by simp [sum_range_succ,add_comm]
    refine ⟨2,easy_square Nat.prime_two ?_ (by rwa [hr])⟩
    rw [hr,show 2^2 = (4:ℕ) by decide,← ZMod.natCast_eq_zero_iff]
    push_cast
    exact (by decide : ∀ z : ZMod 4, z^2+1 ≠ 0) y
  · have hr : (∑ j ∈ range 3, (y^2)^j) = y^4+y^2+1 := by
      simp [sum_range_succ]
      ring
    refine ⟨3,easy_square Nat.prime_three ?_ (by rwa [hr])⟩
    rw [hr,show 3^2 = (9:ℕ) by decide,← ZMod.natCast_eq_zero_iff]
    push_cast
    exact (by decide : ∀ z : ZMod 9, z^4+z^2+1 ≠ 0) y

private lemma one_pair (h1 : H1) (h2 : H2) (ha : 1 < a) (hm : 2 ≤ m) :
    ∃ n d : ℕ, d^2 ∣ (∑ j ∈ range n, (a^m.factorial)^j) ∧ ¬ d ∣ n := by
  obtain ⟨k,hk⟩ := Nat.dvd_factorial (by decide : 0 < 2) hm
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => by
    have := Nat.factorial_pos m
    rw [hk,h,mul_zero] at this
    omega)
  rw [hk,mul_comm 2,pow_mul]
  let y := a^k
  have hy : 1 < y := one_lt_pow₀ ha hk0.ne'
  by_cases he : ¬ Squarefree (y^2+1) ∨ ¬ Squarefree (y^4+y^2+1)
  · exact short_cases y he
  push Not at he
  rcases Nat.even_or_odd y with h|h
  · exact h1 y hy h he.1 he.2
  · exact h2 y hy h he.1 he.2

private lemma all_bases (h1 : H1) (h2 : H2) (a b : ℕ) :
    ∃ p : ℕ, b < p ∧ p.Prime ∧ p^2 ∣ a^(p-1)-1 := by
  by_cases ha : 1 < a
  · obtain ⟨n,d,hd,hfail⟩ := one_pair h1 h2 ha (le_max_right b 2)
    obtain ⟨p,hp,hpr,hw⟩ := rep_large ha (le_max_right b 2) hd hfail
    exact ⟨p,lt_of_le_of_lt (le_max_left _ _) hp,hpr,hw⟩
  · obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (b+1)
    refine ⟨p,hp,hpr,?_⟩
    have hpos := Nat.sub_pos_of_lt hpr.one_lt
    rcases show a = 0 ∨ a = 1 by omega with rfl|rfl
    · simp [zero_pow hpos.ne']
    · simp

theorem main : H1 → H2 → OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1.H1 := by
  intro h1 h2 a
  rw [Set.infinite_iff_exists_gt]
  intro b
  obtain ⟨p,hb,hp,hd⟩ := all_bases h1 h2 a b
  exact ⟨p,⟨hp,hd⟩,hb⟩

end OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R2
