import OMAReductions.R_oeis_a349093_R2
import Mathlib

-- Credit: @kumagi
/-!
# A prime-power sieve for the signed Pell ranks in A349093

For an odd prime q and k > 0 the first minus hit s modulo 2q^k
satisfies 2s ∣ (q ± 1) q^⌊k/2⌋ for one choice of sign.
An odd-index square factorization gains two powers even at the first lift. The dyadic case is separate.
-/

namespace OMA.R_oeis_a349093_R2_H1_R1
open OMA.S_oeis_a349093 OMA.R_oeis_a349093_R2 Pell Zsqrtd

section
variable {D : ℤ} {q : ℕ}

private theorem frob (u : Solution₁ D) (hq : q.Prime) (ho : q ≠ 2) :
    (u^q).x ≡ u.x [ZMOD (q : ℤ)] := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨z, hz⟩ := exists_add_pow_prime_eq hq (u : ℤ√D) (↑(u⁻¹) : ℤ√D)
  have trace : (u : ℤ√D) + (↑(u⁻¹) : ℤ√D) = ((2 * u.x : ℤ) : ℤ√D) := by
    ext
    · rw [re_add, re_intCast]
      change u.x + u⁻¹.x = _
      rw [Solution₁.x_inv]; ring
    · rw [im_add, im_intCast]
      change u.y + u⁻¹.y = _
      simp
  rw [trace, ← Int.cast_pow, mul_assoc (q : ℤ√D), mul_assoc (q : ℤ√D)] at hz
  have hr := congrArg Zsqrtd.re hz
  simp only [re_intCast, re_add, re_mul, re_natCast, im_natCast, mul_zero, zero_mul, add_zero] at hr
  have inv : ((↑(u⁻¹) : ℤ√D)^q).re = (u^q).x := by
    change (u⁻¹ ^ q).x = _
    rw [inv_pow, Solution₁.x_inv]
  rw [inv] at hr
  have f : (2 * u.x)^q ≡ 2 * u.x [ZMOD (q : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, ZMod.pow_card]
  have h : (q : ℤ) ∣ 2 * (u.x - (u^q).x) := by
    have h' := f.dvd
    rw [hr] at h'
    change (q : ℤ) ∣ 2 * u.x - ((u^q).x + (u^q).x + (q : ℤ) * _) at h'
    obtain ⟨r, he⟩ := h'
    refine ⟨r + (((u : ℤ√D) * (↑(u⁻¹) : ℤ√D) * z).re), ?_⟩
    simp only [re_mul] at *
    linarith
  apply Int.modEq_iff_dvd.mpr
  refine (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd h |>.resolve_left ?_
  intro bad
  have div : q ∣ 2 := by exact_mod_cast bad
  exact ho ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp div)

private theorem period_mod_prime (u : Solution₁ D) (hq : q.Prime) (ho : q ≠ 2) :
    (u^(q-1)).x ≡ 1 [ZMOD (q : ℤ)] ∨ (u^(q+1)).x ≡ 1 [ZMOD (q : ℤ)] := by
  have id : (1 - (u^(q-1)).x) * (1 - (u^(q+1)).x) = (u.x - (u^q).x)^2 := by
    rw [pow_sub u (show 1 ≤ q from hq.pos), pow_one, pow_succ, Solution₁.x_mul,
      Solution₁.x_mul, Solution₁.x_inv, Solution₁.y_inv]
    linear_combination ((u^q).x ^ 2 - 1) * u.prop + (D*u.y^2) * (u^q).prop
  have h : (q : ℤ) ∣ (1 - (u^(q-1)).x) * (1 - (u^(q+1)).x) := by
    rw [id, sq]
    exact dvd_mul_of_dvd_left (frob u hq ho).dvd _
  simpa only [Int.modEq_iff_dvd] using (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd h

-- At an index where x ≡ 1, the y-coordinate multiplier reduces to the index.
private theorem multiplier (v : Solution₁ D) (base : v.x ≡ 1 [ZMOD (q : ℤ)]) (i : ℕ) :
    ∃ c : ℤ, (v^i).y = v.y*c ∧ c ≡ (i : ℤ) [ZMOD (q : ℤ)] ∧
      (v^i).x ≡ 1 [ZMOD (q : ℤ)] := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨c, hc, hm, hx⟩ := ih
    refine ⟨(v^i).x + v.x*c, ?_, ?_, ?_⟩
    · rw [pow_succ, Solution₁.y_mul, hc]
      ring
    · simpa [add_comm] using hx.add (base.mul hm)
    · rw [pow_succ]
      simpa using mul_sign (v^i) v (by decide) (by decide) hx base

-- Squaring after an odd half-index gives an exact identity, including at q = 3.
private theorem gain (v : Solution₁ D) (odd : q % 2 = 1) (base : v.x ≡ 1 [ZMOD (q : ℤ)]) :
    ∃ z : ℤ, (v^q).x - 1 = (v.x - 1)*z^2 ∧ (q : ℤ) ∣ z := by
  obtain ⟨i, hi⟩ : ∃ i, q = 2*i + 1 := ⟨q/2, by omega⟩
  obtain ⟨c, hc, hm, hx⟩ := multiplier v base i
  refine ⟨(v^i).x + (v.x+1)*c, ?_, ?_⟩
  · have he : (v^i).x^2 = 1 + (v.x^2 - 1)*c^2 := by
      rw [(v^i).prop_x, hc, ← v.prop_y]
      ring
    rw [hi, pow_succ, two_mul, pow_add, Solution₁.x_mul, Solution₁.x_mul, Solution₁.y_mul, hc]
    linear_combination he - (2 * (v^i).x * c + v.x*c^2) * v.prop
  · have eq := hx.add ((base.add (Int.ModEq.refl (1 : ℤ))).mul hm)
    have he : (1 : ℤ) + (1 + 1)*i = q := by omega
    rw [he] at eq
    exact Int.modEq_zero_iff_dvd.mp (eq.trans (Int.modEq_zero_iff_dvd.mpr (dvd_refl _)))

private theorem gain_pow (v : Solution₁ D) (hq : q.Prime) (k : ℕ) (hk : 0 < k)
    (h : (q : ℤ)^k ∣ v.x - 1) : (q : ℤ)^(k+2) ∣ (v^q).x - 1 := by
  have base : v.x ≡ 1 [ZMOD (q : ℤ)] :=
    (Int.modEq_iff_dvd.mpr ((dvd_pow_self (q : ℤ) hk.ne').trans h)).symm
  rcases hq.eq_two_or_odd with rfl | odd
  · have h' : (2 : ℤ) ∣ v.x + 1 := by
      have hh := base.symm.dvd
      norm_num at hh
      omega
    rw [pow_two, Solution₁.x_mul, show v.y*v.y = v.y^2 by ring, v.prop_y,
      show v.x*v.x + (v.x^2 - 1) - 1 = (v.x-1)*(2*(v.x+1)) by ring, pow_add]
    exact mul_dvd_mul h (by norm_num; omega)
  obtain ⟨z, hz, hd⟩ := gain v odd base
  rw [hz, pow_add]
  exact mul_dvd_mul h (pow_dvd_pow_of_dvd hd _)

private theorem raise_period (v : Solution₁ D) (hq : q.Prime) (base : v.x ≡ 1 [ZMOD (q : ℤ)])
    (k : ℕ) : (v^(q^(k/2))).x ≡ 1 [ZMOD (q : ℤ)^k] := by
  have twice (j : ℕ) : (q : ℤ)^(1+2*j) ∣ (v^(q^j)).x - 1 := by
    induction j with
    | zero => simpa using base.symm.dvd
    | succ j ih =>
      rw [pow_succ, pow_mul, show 1+2*(j+1) = 1+2*j+2 by omega]
      exact gain_pow _ hq _ (by omega) ih
  exact (Int.modEq_iff_dvd.mpr ((pow_dvd_pow (q : ℤ)
    (show k ≤ 1+2*(k/2) by omega)).trans (twice (k/2)))).symm

private theorem x_odd {d : ℕ} (v : Solution₁ (4*(d:ℤ))) : v.x ≡ 1 [ZMOD 2] := by
  have h := v.prop
  have hs : (2 : ℤ) ∣ (v.x - 1)^2 :=
    ⟨1 - v.x + 2*(d:ℤ)*v.y^2, by linear_combination h⟩
  have hd := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow hs
  exact (Int.modEq_iff_dvd.mpr hd).symm

private theorem period_odd {d : ℕ} (u : Solution₁ (4*(d:ℤ)))
    (hq : q.Prime) (ho : q ≠ 2) (k : ℕ) :
    ∃ b ∈ ({q-1,q+1} : Finset ℕ),
      (u^(b * q^(k/2))).x ≡ 1 [ZMOD (↑(2*q^k : ℕ) : ℤ)] := by
  obtain ⟨b,hb,hx⟩ : ∃ b ∈ ({q-1,q+1} : Finset ℕ), (u^b).x ≡ 1 [ZMOD (q : ℤ)] := by
    rcases period_mod_prime u hq ho with h | h
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩
  refine ⟨b, hb, ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, pow_mul]
  apply (Int.modEq_and_modEq_iff_modEq_mul ?_).mp
  · exact ⟨x_odd _, raise_period _ hq hx _⟩
  · simpa using (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left ho))).pow_right k

private theorem period_two {d : ℕ} (u : Solution₁ (4*(d:ℤ))) (k : ℕ) :
    (u^(2^((k+1)/2))).x ≡ 1 [ZMOD (↑(2*2^k : ℕ) : ℤ)] := by
  simpa [pow_succ, mul_comm] using raise_period u Nat.prime_two (x_odd _) (k+1)

private theorem minus_dvd {M : ℤ} {u : Solution₁ D} {s : ℕ}
    (away : ¬(1:ℤ) ≡ -1 [ZMOD M])
    (hs : IsLeast {i : ℕ | 0 < i ∧ (u^i).x ≡ -1 [ZMOD M]} s)
    (b : ℕ) (hb : (u^b).x ≡ 1 [ZMOD M]) : 2*s ∣ b := by
  have h : (u^(s+b)).x ≡ -1 [ZMOD M] := by
    rw [pow_add]
    simpa using mul_sign _ _ (by decide) (by decide) hs.1.2 hb
  obtain ⟨j, hj⟩ := minus_rank away hs _ h
  exact ⟨j, by nlinarith⟩

private theorem away {k : ℕ} (hq : q.Prime) (hk : 0 < k) :
    ¬(1:ℤ) ≡ -1 [ZMOD (↑(2*q^k : ℕ) : ℤ)] := by
  intro h
  have hd : (2*q^k : ℕ) ∣ 2 := by
    have := h.symm.dvd
    norm_num at this
    exact_mod_cast this
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  have := one_lt_pow₀ hq.one_lt hk.ne'
  omega

private theorem lift_period_twofold {d : ℕ} (u : Solution₁ (4*(d:ℤ)))
    (hq : q.Prime) {k : ℕ} {t : ℕ}
    (h : (u^t).x ≡ -1 [ZMOD (↑(2*q : ℕ) : ℤ)]) :
    (u^(2*t*q^(k/2))).x ≡ 1 [ZMOD (↑(2*q^k : ℕ) : ℤ)] := by
  have h0 : (u^(2*t)).x ≡ 1 [ZMOD (↑(2*q : ℕ) : ℤ)] := by
    rw [two_mul t, pow_add]
    simpa using mul_sign _ _ (by decide) (by decide) h h
  rw [pow_mul]
  by_cases h2 : q = 2
  · subst q
    have lift (j : ℕ) : (2 : ℤ)^(2+2*j) ∣ ((u^(2*t))^(2^j)).x - 1 := by
      induction j with
      | zero => simpa using h0.symm.dvd
      | succ j ih =>
        rw [pow_succ, pow_mul, show 2+2*(j+1) = 2+2*j+2 by omega]
        exact gain_pow _ Nat.prime_two _ (by omega) ih
    rw [Nat.cast_mul, Nat.cast_pow, ← pow_succ']
    exact (Int.modEq_iff_dvd.mpr ((pow_dvd_pow _ (show k+1 ≤ 2+2*(k/2) by omega)).trans
      (lift (k/2)))).symm
  have hq1 : (u^(2*t)).x ≡ 1 [ZMOD (q : ℤ)] :=
    Int.ModEq.of_dvd (by exact_mod_cast dvd_mul_left q 2) h0
  rw [Nat.cast_mul, Nat.cast_pow]
  apply (Int.modEq_and_modEq_iff_modEq_mul ?_).mp
  · exact ⟨x_odd _, raise_period _ hq hq1 _⟩
  · simpa using (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left h2))).pow_right k

private theorem base_index {d : ℕ} (u : Solution₁ (4*(d:ℤ))) (hq : q.Prime) {t : ℕ}
    (ht : IsLeast {i : ℕ | 0 < i ∧ (u^i).x ≡ -1 [ZMOD (↑(2*q : ℕ) : ℤ)]} t) :
    (q = 2 ∧ t = 1) ∨ (q ≠ 2 ∧ (2*t ∣ q-1 ∨ 2*t ∣ q+1)) := by
  have aw : ¬(1:ℤ) ≡ -1 [ZMOD (↑(2*q : ℕ) : ℤ)] := by
    simpa using away hq (show 0 < 1 by decide)
  by_cases h2 : q = 2
  · subst q
    have dv := minus_dvd aw ht 2 (by simpa using period_two u 1)
    have := Nat.le_of_dvd (by decide : 0 < 2) dv
    have := ht.1.1
    exact Or.inl ⟨rfl, by omega⟩
  obtain ⟨b,hb,v⟩ := period_odd u hq h2 1
  have dv := minus_dvd aw ht b (by simpa using v)
  refine Or.inr ⟨h2, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> simp [dv]

private theorem short_list {d : ℕ} (u : Solution₁ (4*(d:ℤ))) (hq : q.Prime)
    {k s : ℕ} (hk : 0 < k)
    (hs : IsLeast {i : ℕ | 0 < i ∧ (u^i).x ≡ -1 [ZMOD (↑(2*q^k : ℕ) : ℤ)]} s) :
    ∃ t j : ℕ, IsLeast {i : ℕ | 0 < i ∧ (u^i).x ≡ -1 [ZMOD (↑(2*q : ℕ) : ℤ)]} t ∧
      j ≤ k/2 ∧ s = t*q^j ∧ (q = 2 → j = 0) := by
  have hm : (u^s).x ≡ -1 [ZMOD (↑(2*q : ℕ) : ℤ)] := Int.ModEq.of_dvd
    (by exact_mod_cast mul_dvd_mul_left 2 (dvd_pow_self q hk.ne')) hs.1.2
  obtain ⟨t, ht⟩ := first_hit u (-1) s hs.1.1 hm
  have aw : ¬(1:ℤ) ≡ -1 [ZMOD (↑(2*q : ℕ) : ℤ)] := by
    simpa using away hq (show 0 < 1 by decide)
  obtain ⟨l,hl⟩ := minus_rank aw ht _ hm
  have dv := minus_dvd (away hq hk) hs _ (lift_period_twofold (k := k) u hq ht.1.2)
  rw [hl, ← mul_assoc] at dv
  have tp := ht.1.1
  have mdiv := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2*t) dv
  obtain ⟨j,hj,hqj⟩ := (Nat.dvd_prime_pow hq).mp mdiv
  refine ⟨t,j,ht,hj,by rw [hl,hqj],?_⟩
  intro he
  subst q
  by_contra hj0
  have h2 := dvd_pow_self 2 hj0
  rw [← hqj] at h2
  omega

private theorem plus_multiples {u : Solution₁ D} {M : ℤ} {r s : ℕ}
    (h : (u^r).x ≡ 1 [ZMOD M]) (dv : r ∣ s) : (u^s).x ≡ 1 [ZMOD M] := by
  obtain ⟨l,rfl⟩ := dv
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ, pow_add]
    simpa using mul_sign _ _ (by decide) (by decide) ih h

-- The plus test can be made at a gcd, without searching for the original rank r.
private theorem compress {d p k r s : ℕ} (u : Solution₁ (4*(d:ℤ))) (hp : p.Prime)
    (hr : IsLeast {j : ℕ | 0 < j ∧ (u^j).x ≡ 1 [ZMOD (↑(2*p^k : ℕ) : ℤ)]} r)
    (div : r ∣ s) :
    (u^(Nat.gcd s (if p = 2 then 2^((k+1)/2) else (p-1)*(p+1)*p^(k/2)))).x ≡
      1 [ZMOD (↑(2*p^k : ℕ) : ℤ)] := by
  apply plus_multiples hr.1.2
  refine Nat.dvd_gcd div ?_
  split
  · subst p
    exact plus_rank hr _ (period_two u k)
  next hp2 =>
    obtain ⟨b,hb,h⟩ := period_odd u hp hp2 k
    apply (plus_rank hr _ h).trans
    apply mul_dvd_mul_right
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _

end

/-- The base index already gives the negative residue modulo the full prime power.
This includes every dyadic negative test, for which only t = 1 is possible. -/
def H1 : Prop :=
  ∀ m p q d : ℕ, 1 < m → p.Prime → q.Prime → p ≠ q → p ∣ m → q ∣ m →
    0 < d → Squarefree d → d ∣ primorial (m/2) → ∀ u : Solution₁ (4*(d:ℤ)),
    IsFundamental u →
    let a := (m-1).factorial.factorization p
    let k := (m-1).factorial.factorization q
    let B := if p = 2 then 2^((a+1)/2) else (p-1)*(p+1)*p^(a/2)
    ∀ t : ℕ, IsLeast {i : ℕ | 0 < i ∧ (u^i).x ≡ -1 [ZMOD (↑(2*q : ℕ) : ℤ)]} t →
    ((q = 2 ∧ t = 1) ∨ (q ≠ 2 ∧ (2*t ∣ q-1 ∨ 2*t ∣ q+1))) →
    (u^t).x ≡ -1 [ZMOD (↑(2*q^k : ℕ) : ℤ)] →
    (u^(Nat.gcd t B)).x ≡ 1 [ZMOD (↑(2*p^a : ℕ) : ℤ)] →
    3^(2*t) ≤ 4*P m+1 → ¬ d * (u^t).y.natAbs^2 ∣ P m

/-- Only odd primes require a lift. At each candidate test a single preceding
index instead of checking all the indices below s. -/
def H2 : Prop :=
  ∀ m p q d : ℕ, 1 < m → p.Prime → q.Prime → p ≠ q → p ∣ m → q ∣ m →
    0 < d → Squarefree d → d ∣ primorial (m/2) → ∀ u : Solution₁ (4*(d:ℤ)),
    IsFundamental u →
    let a := (m-1).factorial.factorization p
    let k := (m-1).factorial.factorization q
    let B := if p = 2 then 2^((a+1)/2) else (p-1)*(p+1)*p^(a/2)
    ∀ t : ℕ, IsLeast {i : ℕ | 0 < i ∧ (u^i).x ≡ -1 [ZMOD (↑(2*q : ℕ) : ℤ)]} t →
    q ≠ 2 → (2*t ∣ q-1 ∨ 2*t ∣ q+1) →
    ∀ j : ℕ, j+1 ≤ k/2 →
    let s := t*q^(j+1)
    ¬ (u^(t*q^j)).x ≡ -1 [ZMOD (↑(2*q^k : ℕ) : ℤ)] →
    (u^s).x ≡ -1 [ZMOD (↑(2*q^k : ℕ) : ℤ)] →
    (u^(Nat.gcd s B)).x ≡ 1 [ZMOD (↑(2*p^a : ℕ) : ℤ)] →
    3^(2*s) ≤ 4*P m+1 → ¬ d * (u^s).y.natAbs^2 ∣ P m

theorem main : H1 → H2 → OMA.R_oeis_a349093_R2.H1 := by
  intro h₁ h₂ m p q d hm hp hq ne pm qm hd sf dm u hu r s hr hs dv size
  have qm' : q ≤ m-1 := by
    have h := Nat.le_of_dvd (by omega : 0 < m) qm
    have qne : q ≠ m := by
      rintro rfl
      exact ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp pm)
    omega
  have hk := hq.factorization_pos_of_dvd (Nat.factorial_ne_zero _)
    (hq.dvd_factorial.mpr qm')
  have test := compress u hp hr dv
  obtain ⟨t,j,ht,hj,eq,two⟩ := short_list u hq hk hs
  have bnd := base_index u hq ht
  subst s
  cases j with
  | zero =>
    simp only [pow_zero, mul_one] at hs size test ⊢
    exact h₁ m p q d hm hp hq ne pm qm hd sf dm u hu t ht bnd hs.1.2 test size
  | succ j =>
    have qne : q ≠ 2 := by intro he; exact Nat.succ_ne_zero j (two he)
    have div := (bnd.resolve_left (fun h => qne h.1)).2
    refine h₂ m p q d hm hp hq ne pm qm hd sf dm u hu t ht qne div j hj ?_ hs.1.2 test size
    intro prev
    have tp := ht.1.1
    have qp := hq.pos
    have lt : t*q^j < t*q^(j+1) := by
      rw [pow_succ, ← mul_assoc]
      exact lt_mul_of_one_lt_right (by positivity) hq.one_lt
    exact lt.not_ge (hs.2 ⟨by positivity, prev⟩)

end OMA.R_oeis_a349093_R2_H1_R1
