import OMAStatements.S_oeis_a275298

-- Reduction oeis-a275298.R2 of A275298, part (i)
-- Credit: @winsid96

/-!
Write x = w + t². For a fixed shift (w,t), put R = n − w³ − x².
Requiring R > 2w² forces z > w for every ordered pair y ≤ z with
y² + z² = R. This is a sufficient restriction on the original count.

In this range the existence test uses only valuations at primes
congruent to 3 modulo 4. There are two different pairs exactly when
two primes congruent to 1 modulo 4 divide R, counted with multiplicity.
Thus even an isolated shift can suffice, as for n = 215. The restricted
singleton list includes 59, whose second tuple is checked separately.

H1 and H2 are sufficient for the OEIS conjecture. We do not claim that
an arbitrary representation can be moved into the restricted range.
-/

namespace OMA.R_oeis_a275298_R2

open OMA.S_oeis_a275298

/-- The first sieve asks for a shift with a large enough remainder
and even valuations at all primes congruent to 3 modulo 4. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    let R := fun w t : ℕ => n - (w^3 + (w + t^2)^2)
    let good := fun w t : ℕ => 2*w^2 < R w t ∧
      ∀ l ∈ (R w t).primeFactors, l % 4 = 3 → Even (padicValNat l (R w t))
    ∃ w t, good w t

/-- The second sieve classifies isolated shifts with at most one
prime factor congruent to 1 modulo 4, counted with multiplicity. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    let R := fun w t : ℕ => n - (w^3 + (w + t^2)^2)
    let good := fun w t : ℕ => 2*w^2 < R w t ∧
      ∀ l ∈ (R w t).primeFactors, l % 4 = 3 → Even (padicValNat l (R w t))
    ∀ w t, good w t → (∀ i j, good i j → i = w ∧ j = t) →
      ¬ (∃ p q : ℕ, p.Prime ∧ p % 4 = 1 ∧ q.Prime ∧ q % 4 = 1 ∧ p*q ∣ R w t) →
      n ∈ ({1, 3, 4, 7, 8, 12, 16, 23, 24, 40, 47, 59, 71, 167, 311, 599} : Finset ℕ)

section

/-- Both signs of the product give ordered sums of squares. The largest
coordinate of the first pair exceeds both coordinates of the second. -/
theorem two_products {a b c d : ℕ} (hb : 0 < b) (ha : b < a) (hd : 0 < d) (hc : d < c) :
    ∃ x y u v : ℕ, x ≤ y ∧ u ≤ v ∧ v < y ∧
      (a^2 + b^2) * (c^2 + d^2) = x^2 + y^2 ∧
      (a^2 + b^2) * (c^2 + d^2) = u^2 + v^2 := by
  have h₁ : b*d < a*c :=
    (Nat.mul_lt_mul_of_pos_right ha hd).trans (Nat.mul_lt_mul_of_pos_left hc (hb.trans ha))
  have h₂ : a*d + b*c < a*c + b*d := by
    zify at ha hc ⊢
    linarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hc)]
  have h₃ : a*c - b*d < a*c + b*d := by have := Nat.mul_pos hb hd; omega
  have first : ∃ x : ℕ, x ≤ a*c + b*d ∧
      (a^2 + b^2) * (c^2 + d^2) = x^2 + (a*c + b*d)^2 := by
    rcases le_total (b*c) (a*d) with h | h
    · refine ⟨a*d - b*c, by omega, ?_⟩
      zify [h]
      ring
    · refine ⟨b*c - a*d, by omega, ?_⟩
      zify [h]
      ring
  have second : (a^2 + b^2) * (c^2 + d^2) = (a*c - b*d)^2 + (a*d + b*c)^2 := by
    zify [h₁.le]
    ring
  obtain ⟨x, hx, ex⟩ := first
  rcases le_total (a*c - b*d) (a*d + b*c) with h | h
  · exact ⟨x, _, _, _, hx, h, h₂, ex, second⟩
  · exact ⟨x, _, _, _, hx, h, h₃, ex, second.trans (add_comm ..)⟩

end

section

/-- A prime congruent to 1 modulo 4 supplies a nondegenerate Pythagorean
triangle of hypotenuse p. -/
theorem triangle {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) :
    ∃ a b : ℕ, 0 < b ∧ b < a ∧ p^2 = a^2 + b^2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, heq⟩ := Nat.Prime.sq_add_sq (show p % 4 ≠ 3 by omega)
  have e := heq.symm
  have pos (x y : ℕ) (h : p = x^2 + y^2) : 0 < x := by
    by_contra! hz
    rw [show x = 0 by omega, zero_pow (by decide : 2 ≠ 0), zero_add] at h
    have hy := hp.dvd_of_dvd_pow (show p ∣ y ^ 2 from dvd_of_eq h)
    have hypos : 0 < y := by
      by_contra! hh
      simp [show y = 0 by omega] at h
      exact hp.ne_zero h
    have hy' := Nat.le_of_dvd hypos hy
    nlinarith [hp.two_le]
  have hx := pos x y e
  have hy := pos y x (e.trans (add_comm ..))
  have make (u v : ℕ) (hv : 0 < v) (hu : v ≤ u) (he : p = u^2 + v^2) :
      ∃ a b : ℕ, 0 < b ∧ b < a ∧ p^2 = a^2 + b^2 := by
    have le : v^2 ≤ u^2 := Nat.pow_le_pow_left hu _
    have hh : 0 < u^2 - v^2 := by omega
    have hp' : 0 < 2*(u*v) := by have := hv.trans_le hu; positivity
    have h₁ : p^2 = (u^2 - v^2)^2 + (2*(u*v))^2 := by
      rw [he]
      zify [le]
      ring
    rcases lt_or_ge (u^2 - v^2) (2*(u*v)) with h | h
    · exact ⟨_, _, hh, h, h₁.trans (add_comm ..)⟩
    · exact ⟨_, _, hp', show 2*(u*v) < u^2-v^2 by omega, h₁⟩
  rcases le_total x y with h | h
  · exact make y x hx h (e.trans (add_comm ..))
  · exact make x y hy h e

/-- A positive, unequal pair of legs forces a split prime in the norm. -/
theorem split_factor {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ∣ a^2 + b^2 := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨g, x, y, _, cop, ea, eb⟩ := Nat.exists_coprime' hg
  have hx : 0 < x := Nat.pos_of_ne_zero (fun h => by simp [h] at ea; omega)
  have hxy : x < y := by
    by_contra! h
    have := Nat.mul_le_mul_right g h
    omega
  have hlt : 2 < x^2 + y^2 := by nlinarith
  have hfour : ¬ 4 ∣ x^2 + y^2 := by
    intro h
    have hh := ZMod.isSquare_neg_one_of_dvd h
      (ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl cop)
    obtain ⟨z, hz⟩ := hh
    exact (show ∀ z : ZMod 4, (-1 : ZMod 4) ≠ z*z by decide) z hz
  have odd : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ x^2 + y^2 := by
    by_cases even : 2 ∣ x^2 + y^2
    · obtain ⟨r, hr⟩ := even
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
      have hne : p ≠ 2 := by
        rintro rfl
        omega
      exact ⟨p, hp, hne, hd.trans (by rw [hr]; exact dvd_mul_left r 2)⟩
    · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show x^2 + y^2 ≠ 1 by omega)
      exact ⟨p, hp, fun e => even (e ▸ hd), hd⟩
  obtain ⟨p, hp, hne, hd⟩ := odd
  have hn := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
    (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)
    (ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl cop)
  refine ⟨p, hp, by have := hp.eq_two_or_odd; omega, ?_⟩
  rw [ea, eb, show (x*g)^2 + (y*g)^2 = g^2*(x^2+y^2) by ring]
  exact dvd_mul_of_dvd_right hd _

end

section

/-- If a split prime divides a representable number, even a representation
on an axis or diagonal can be moved off both. -/
theorem off_axis {n p : ℕ} (hn : 0 < n)
    (rep : ∃ x y : ℕ, n = x^2 + y^2) (hp : p.Prime) (hm : p % 4 = 1) (hd : p ∣ n) :
    ∃ a b : ℕ, 0 < b ∧ b < a ∧ n = a^2 + b^2 := by
  have axis (k : ℕ) (hk : 0 < k) (hd' : p ∣ k^2) :
      ∃ a b : ℕ, 0 < b ∧ b < a ∧ k^2 = a^2 + b^2 := by
    obtain ⟨u, v, hv, hu, eq⟩ := triangle hp hm
    obtain ⟨s, rfl⟩ := hp.dvd_of_dvd_pow hd'
    have hs : 0 < s := Nat.pos_of_ne_zero (fun h => by simp [h] at hk)
    refine ⟨u*s, v*s, Nat.mul_pos hv hs, Nat.mul_lt_mul_of_pos_right hu hs, ?_⟩
    rw [mul_pow, eq]
    ring
  obtain ⟨x, y, le, e⟩ : ∃ x y : ℕ, x ≤ y ∧ n = x^2 + y^2 := by
    obtain ⟨x, y, e⟩ := rep
    rcases le_total x y with h | h
    · exact ⟨x, y, h, e⟩
    · exact ⟨y, x, h, e.trans (add_comm ..)⟩
  rcases eq_or_lt_of_le le with he | hl
  · subst y
    have em : n = 2*x^2 := by omega
    have pd := (hp.dvd_mul.mp (em ▸ hd : p ∣ 2*x^2)).resolve_left
      (fun h => by have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h; omega)
    obtain ⟨a, b, hb, ha, ab⟩ := axis x (by by_contra! h; simp [show x = 0 by omega] at e; omega) pd
    refine ⟨a+b, a-b, by omega, by omega, ?_⟩
    rw [em, ab]
    zify [ha.le]
    ring
  · rcases Nat.eq_zero_or_pos x with h | h
    · subst x
      simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at e
      subst n
      exact axis y hl hd
    · exact ⟨y, x, h, hl, e.trans (add_comm ..)⟩

theorem split_pair_suffices {n : ℕ} (hn : 0 < n)
    (norm : ∀ l ∈ n.primeFactors, l % 4 = 3 → Even (padicValNat l n))
    (rich : ∃ p q : ℕ, p.Prime ∧ p % 4 = 1 ∧ q.Prime ∧ q % 4 = 1 ∧ p*q ∣ n) :
    ∃ x y u v : ℕ, x ≤ y ∧ u ≤ v ∧ v < y ∧ n = x^2 + y^2 ∧ n = u^2 + v^2 := by
  obtain ⟨p, q, hp, mp, hq, mq, r, hr⟩ := rich
  rw [mul_assoc] at hr
  let m := q*r
  have e : n = p*m := hr
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at e; omega)
  have rep : ∃ u v, m = u^2 + v^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro l hl hmod
    have hlp := Nat.prime_of_mem_primeFactors hl
    have : Fact l.Prime := ⟨hlp⟩
    have he := norm l (Nat.primeFactors_mono
      (show m ∣ n from ⟨p, e.trans (mul_comm ..)⟩) hn.ne' hl) hmod
    have hnd : ¬ l ∣ p := by
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq hlp hp).mp hd
      omega
    rw [e, padicValNat.mul hp.ne_zero hm.ne', padicValNat.eq_zero_of_not_dvd hnd, zero_add] at he
    exact he
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (show p % 4 ≠ 3 by omega)
  obtain ⟨a, b, hb, ha, h₁⟩ := off_axis hp.pos ⟨u, v, huv.symm⟩ hp mp (dvd_refl _)
  obtain ⟨c, d, hd, hc, h₂⟩ := off_axis hm rep hq mq (dvd_mul_right q r)
  rw [e, h₁, h₂]
  exact two_products hb ha hd hc

end

section

/-- Factoring both differences of squares gives the converse to the
two-product construction, with only a factor four to discard. -/
theorem two_pairs_factor {x y u v n : ℕ} (hu : u ≤ v) (hv : v < y)
    (e₁ : n = x^2 + y^2) (e₂ : n = u^2 + v^2) :
    ∃ s t g h : ℕ, 0 < t ∧ t < s ∧ 0 < g ∧ g < h ∧
      4*n = (t^2 + s^2)*(g^2 + h^2) := by
  have hxu : x < u := by nlinarith
  have cross : (u-x)*(u+x) = (y-v)*(y+v) := by
    zify [hxu.le, hv.le] at *
    linarith
  have lt : y-v < u-x := by
    by_contra! h
    have h' := Nat.mul_le_mul_right (u+x) h
    have h'' := Nat.mul_lt_mul_of_pos_left (show u+x < y+v by omega)
      (show 0 < y-v by omega)
    omega
  obtain ⟨g, s, t, hg, cop, eu, ey⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left (y-v) (show 0 < u-x by omega))
  have ht : 0 < t := Nat.pos_of_ne_zero (fun h => by simp [h] at ey; omega)
  have hts : t < s := by
    by_contra! h
    have := Nat.mul_le_mul_right g h
    omega
  have core : s*(u+x) = t*(y+v) := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [mul_right_comm s, mul_right_comm t, ← eu, ← ey]
    exact cross
  obtain ⟨h, eh⟩ := cop.symm.dvd_of_dvd_mul_left
    (show t ∣ s*(u+x) from ⟨_, core⟩)
  have eh' : y+v = s*h := by
    apply Nat.eq_of_mul_eq_mul_left ht
    rw [← core, eh, mul_left_comm]
  have hgh : g < h := by
    by_contra! h'
    have := Nat.mul_le_mul_left t h'
    omega
  refine ⟨s, t, g, h, ht, hts, hg, hgh, ?_⟩
  have E : (t^2+s^2)*(g^2+h^2) =
      (u-x)^2 + (u+x)^2 + (y-v)^2 + (y+v)^2 := by
    rw [eu, ey, eh, eh']
    ring
  rw [E]
  zify [hxu.le, hv.le] at e₁ e₂ ⊢
  linarith

/-- An exact multiplicity test for a positive sum of two squares. The
two primes may coincide, so a repeated prime factor also counts. -/
theorem two_pairs_iff {n : ℕ} (hn : 0 < n)
    (norm : ∀ l ∈ n.primeFactors, l % 4 = 3 → Even (padicValNat l n)) :
    (∃ x y u v : ℕ, x ≤ y ∧ u ≤ v ∧ v < y ∧ n = x^2 + y^2 ∧ n = u^2 + v^2) ↔
    ∃ p q : ℕ, p.Prime ∧ p % 4 = 1 ∧ q.Prime ∧ q % 4 = 1 ∧ p*q ∣ n := by
  refine ⟨?_, split_pair_suffices hn norm⟩
  rintro ⟨x, y, u, v, _, hu, hv, e₁, e₂⟩
  obtain ⟨s, t, g, h, ht, hs, hg, hh, he⟩ := two_pairs_factor hu hv e₁ e₂
  obtain ⟨p, hp, mp, dp⟩ := split_factor ht hs
  obtain ⟨q, hq, mq, dq⟩ := split_factor hg hh
  have odd (l : ℕ) (hl : l.Prime) (ml : l % 4 = 1) : l.Coprime 4 := by
    apply hl.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 4) hd
    have := hl.two_le
    omega
  refine ⟨p, q, hp, mp, hq, mq, ?_⟩
  apply ((odd p hp mp).mul_left (odd q hq mq)).dvd_of_dvd_mul_left
  rw [he]
  exact Nat.mul_dvd_mul dp dq

end

section

theorem from_pair (n w t y z : ℕ) (hy : y ≤ z)
    (h : 2*w^2 < n - (w^3 + (w + t^2)^2))
    (e : n - (w^3 + (w + t^2)^2) = y^2 + z^2) :
    P n w (w + t^2) y z := by
  refine ⟨hy, ?_, ?_, by omega⟩
  · by_contra! hz
    have := Nat.pow_le_pow_left (hy.trans hz) 2
    have := Nat.pow_le_pow_left hz 2
    omega
  · exact ⟨(t : ℤ), by push_cast; ring⟩

theorem good_iff (n w t : ℕ) :
    let R := fun w t : ℕ => n - (w^3 + (w + t^2)^2)
    let good := fun w t : ℕ => 2*w^2 < R w t ∧
      ∀ l ∈ (R w t).primeFactors, l % 4 = 3 → Even (padicValNat l (R w t))
    good w t ↔ ∃ y z, P n w (w+t^2) y z ∧ 2*w^2 < y^2+z^2 := by
  constructor
  · rintro ⟨h, val⟩
    obtain ⟨x, y, e⟩ := Nat.eq_sq_add_sq_iff.mpr val
    rcases le_total x y with hxy | hxy
    · exact ⟨x, y, from_pair n w t x y hxy h e, e ▸ h⟩
    · have e' := e.trans (add_comm ..)
      exact ⟨y, x, from_pair n w t y x hxy h e', e' ▸ h⟩
  · rintro ⟨y, z, ⟨_, _, _, e⟩, h⟩
    have he : n - (w^3 + (w + t^2)^2) = y^2 + z^2 := by omega
    exact ⟨by dsimp only; omega, Nat.eq_sq_add_sq_iff.mp ⟨y, z, he⟩⟩

theorem shift_of_square {x w : ℕ} (h : IsSquare ((x : ℤ) - (w : ℤ))) :
    ∃ t : ℕ, x = w + t^2 := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a.natAbs, ?_⟩
  zify
  rw [sq_abs]
  linarith

end

section

/-- For the large-remainder part of the sequence, the prime test and
isolation of the shift characterize uniqueness in both directions. -/
theorem isolated_iff (n w t : ℕ) :
    let R := fun w t : ℕ => n - (w^3 + (w + t^2)^2)
    let good := fun w t : ℕ => 2*w^2 < R w t ∧
      ∀ l ∈ (R w t).primeFactors, l % 4 = 3 → Even (padicValNat l (R w t))
    let Q := fun i x y z : ℕ => P n i x y z ∧ 2*i^2 < y^2+z^2
    good w t →
    (((∀ i j, good i j → i = w ∧ j = t) ∧
      ¬ (∃ p q : ℕ, p.Prime ∧ p % 4 = 1 ∧ q.Prime ∧ q % 4 = 1 ∧ p*q ∣ R w t)) ↔
      ∀ i x y z a b, Q i x y z → Q w (w+t^2) a b →
        i = w ∧ x = w+t^2 ∧ y = a ∧ z = b) := by
  intro R good Q hw
  have pos : 0 < R w t := lt_of_le_of_lt (Nat.zero_le _) hw.1
  have iff := two_pairs_iff pos hw.2
  constructor
  · rintro ⟨one, few⟩ i x y z a b qi qw
    obtain ⟨j, rfl⟩ := shift_of_square qi.1.2.2.1
    obtain ⟨hi, hj⟩ := one i j ((good_iff n i j).mpr ⟨y, z, qi⟩)
    subst i j
    have e : R w t = y^2 + z^2 := by
      have := qi.1.2.2.2
      dsimp only [R]
      omega
    have f : R w t = a^2 + b^2 := by
      have := qw.1.2.2.2
      dsimp only [R]
      omega
    have hz : z = b := by
      rcases lt_trichotomy z b with h | h | h
      · exact (few (iff.mp ⟨a, b, y, z, qw.1.1, qi.1.1, h, f, e⟩)).elim
      · exact h
      · exact (few (iff.mp ⟨y, z, a, b, qi.1.1, qw.1.1, h, e, f⟩)).elim
    refine ⟨rfl, rfl, ?_, hz⟩
    subst z
    rcases lt_trichotomy y a with h | h | h <;> nlinarith
  · intro one
    constructor
    · intro i j hi
      obtain ⟨y, z, h⟩ := (good_iff n i j).mp hi
      obtain ⟨a, b, k⟩ := (good_iff n w t).mp hw
      obtain ⟨h₁, h₂, _⟩ := one i _ y z a b h k
      refine ⟨h₁, ?_⟩
      rcases lt_trichotomy j t with h | h | h <;> nlinarith
    · intro many
      obtain ⟨x, y, u, v, hx, hu, hv, e, f⟩ := iff.mpr many
      have first : Q w (w+t^2) x y :=
        ⟨from_pair n w t x y hx hw.1 e, e ▸ hw.1⟩
      have second : Q w (w+t^2) u v :=
        ⟨from_pair n w t u v hu hw.1 f, f ▸ hw.1⟩
      exact hv.ne (one w _ u v x y second first).2.2.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07e64ce3b1ea1531ebd4de9fc830b21326d80434/proofs/oeis-a275298.R1.H1.lean#L122-L135 (via LTS Wiki)
lemma finite_reps (n : ℕ) :
    ({t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} : Set _).Finite := by
  let B : Finset (ℕ × ℕ × ℕ × ℕ) :=
    Finset.range (n + 1) ×ˢ (Finset.range (n + 1) ×ˢ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)))
  refine B.finite_toSet.subset ?_
  rintro ⟨w, x, y, z⟩ ht
  obtain ⟨_, _, _, heq⟩ := ht
  dsimp only at heq
  simp only [Finset.mem_coe, B, Finset.mem_product, Finset.mem_range]
  have hw : w ≤ w ^ 3 := Nat.le_self_pow (by decide) w
  have hx : x ≤ x ^ 2 := Nat.le_self_pow (by decide) x
  have hy : y ≤ y ^ 2 := Nat.le_self_pow (by decide) y
  have hz : z ≤ z ^ 2 := Nat.le_self_pow (by decide) z
  omega

/-- One shift alone can certify multiplicity. -/
theorem rich_shift (n w t : ℕ) :
    let R := fun w t : ℕ => n - (w^3 + (w + t^2)^2)
    let good := fun w t : ℕ => 2*w^2 < R w t ∧
      ∀ l ∈ (R w t).primeFactors, l % 4 = 3 → Even (padicValNat l (R w t))
    good w t → (∃ p q : ℕ, p.Prime ∧ p % 4 = 1 ∧ q.Prime ∧ q % 4 = 1 ∧ p*q ∣ R w t) → 1 < a n := by
  intro R good h rich
  have pos : 0 < R w t := lt_of_le_of_lt (Nat.zero_le _) h.1
  obtain ⟨x, y, u, v, hx, hu, hv, e, f⟩ := (two_pairs_iff pos h.2).mpr rich
  apply (Set.one_lt_ncard (finite_reps n)).mpr
  refine ⟨(w, w+t^2, x, y), from_pair n w t x y hx h.1 e,
    (w, w+t^2, u, v), from_pair n w t u v hu h.1 f, ?_⟩
  intro eq
  exact hv.ne (congrArg (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2.2) eq.symm)

/-- Both pairs come from the remainder 65 = 5 × 13. -/
theorem example_215 : 1 < a 215 := by
  apply rich_shift 215 5 0
  · exact ⟨by decide, Nat.eq_sq_add_sq_iff.mp ⟨1, 8, by decide⟩⟩
  · exact ⟨5, 13, by decide, by decide, by decide, by decide, by decide⟩

/-- The second tuple has remainder 16 ≤ 2·3² but still has z > w. -/
theorem boundary_59 : 1 < a 59 := by
  apply (Set.one_lt_ncard (finite_reps 59)).mpr
  refine ⟨(0, 1, 3, 7), ?_, (3, 4, 0, 4), ?_, by decide⟩
  · exact ⟨by decide, by decide, ⟨1, by decide⟩, by decide⟩
  · exact ⟨by decide, by decide, ⟨1, by decide⟩, by decide⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275298.main := by
  intro first isolated n hn
  obtain ⟨w, t, hw⟩ := first n hn
  obtain ⟨y, z, hp, _⟩ := (good_iff n w t).mp hw
  refine ⟨(Set.ncard_pos (finite_reps n)).mpr ⟨(w, w+t^2, y, z), hp⟩, ?_⟩
  intro one
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp one
  have eq (i x y z : ℕ) (hi : P n i x y z) : (i, x, y, z) = c := by
    apply Set.mem_singleton_iff.mp
    rw [← hc]
    exact hi
  have hs := (isolated_iff n w t hw).mpr (by
    intro i x y z a b hi hj
    have e := (eq i x y z hi.1).trans (eq w (w+t^2) a b hj.1).symm
    simpa only [Prod.mk.injEq] using e)
  have hmem := isolated n hn w t hw hs.1 hs.2
  have hne : n ≠ 59 := by
    rintro rfl
    exact boundary_59.ne one.symm
  simpa only [Finset.mem_insert, Finset.mem_singleton, hne, false_or] using hmem

end OMA.R_oeis_a275298_R2
