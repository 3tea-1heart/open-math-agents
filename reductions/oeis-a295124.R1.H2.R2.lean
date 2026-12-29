import OMAReductions.R_oeis_a295124_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LSeries.PrimesInAP

-- Reduction oeis-a295124.R1.H2.R2 of step oeis-a295124.R1.H2
-- Credit: @winsid96
-- Source: https://oeis.org/A295124

/-!
Combine the two lists of forms into aq+b with ab=n=2k. If a prime p
divides aq+b, then −nq is a square modulo p. For p not dividing n,
choose q to make it a nonsquare. At primes dividing n use squarefreeness.
The Chinese remainder theorem and Dirichlet's theorem now give arbitrarily
large primes q avoiding every prescribed finite set of prime divisors
across the entire list.

To pass from powers of primes to primes, encode a proper power r^(j+2)
with prime base r > 3 by 2^j r. This is injective and never exceeds the
square root of the power. The resulting bound on exceptional indices is
uniform in the exponent. H1 is checked below. The growth needed in H2
is still open and is stronger than the existence of a single prime tuple.
-/

namespace OMA.R_oeis_a295124_R1_H2_R2

open Finset
section

/-- Every forbidden nonzero t forces −nt to be a square. -/
theorem square_obstruction {p n a b : ℕ} {t : ZMod p}
    (h : n = a * b) (hz : (a : ZMod p) * t + b = 0) :
    IsSquare (-(n : ZMod p) * t) := by
  refine ⟨b, ?_⟩
  rw [h, Nat.cast_mul]
  calc
    -((a : ZMod p) * b) * t = -((a : ZMod p) * t) * b := by ring
    _ = b * b := by rw [eq_neg_of_add_eq_zero_left hz, neg_neg]

/-- For every even squarefree n, all the forms aq+b with ab=n and q
itself are simultaneously nonzero somewhere modulo each prime. -/
theorem admissible {n : ℕ} (hn : Squarefree n) (hev : 2 ∣ n)
    (p : ℕ) (hp : p.Prime) :
    ∃ t : ℕ, ¬ p ∣ t ∧ ∀ a b : ℕ, n = a * b → ¬ p ∣ a * t + b := by
  by_cases hd : p ∣ n
  · refine ⟨1, hp.not_dvd_one, ?_⟩
    intro a b hab h
    rw [mul_one] at h
    have hpair : p ∣ a ∧ p ∣ b := by
      rw [hab, hp.dvd_mul] at hd
      rcases hd with ha|hb
      · exact ⟨ha, (Nat.dvd_add_right ha).mp h⟩
      · exact ⟨(Nat.dvd_add_left hb).mp h, hb⟩
    have h1 := Nat.isUnit_iff.mp (hn p (hab.symm ▸ Nat.mul_dvd_mul hpair.1 hpair.2))
    exact hp.ne_one h1
  · let _ : Fact p.Prime := ⟨hp⟩
    have hchar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact fun h => hd (h.symm ▸ hev)
    obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare hchar
    have hnz : -(n : ZMod p) ≠ 0 := neg_ne_zero.mpr
      (mt (ZMod.natCast_eq_zero_iff n p).mp hd)
    let t := u / (-(n : ZMod p))
    have ht : ¬ IsSquare (-(n : ZMod p) * t) := by
      unfold t
      rwa [mul_div_cancel₀ _ hnz]
    refine ⟨t.val, ?_, ?_⟩
    · intro h
      have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
      rw [ZMod.natCast_zmod_val] at h0
      apply ht
      rw [h0, mul_zero]
      exact ⟨0, by simp⟩
    · intro a b hab h
      apply ht
      apply square_obstruction hab
      have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
      rwa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at h0

end

section

/-- Find a reduced progression on which every factor pair avoids
every prime in the chosen finite set. -/
theorem wheel {n : ℕ} (hn : Squarefree n) (hev : 2 ∣ n)
    (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    ∃ r : ℕ, r.Coprime (∏ p ∈ S, p) ∧ ∀ q : ℕ, q ≡ r [MOD ∏ p ∈ S, p] →
      ∀ a b : ℕ, n = a * b → ∀ p ∈ S, ¬ p ∣ a * q + b := by
  have hloc : ∀ p : ℕ, ∃ t : ℕ, p ∈ S →
      ¬ p ∣ t ∧ ∀ a b : ℕ, n = a * b → ¬ p ∣ a * t + b := by
    intro p
    by_cases h : p ∈ S
    · obtain ⟨t, ht⟩ := admissible hn hev p (hs p h)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose t ht using hloc
  obtain ⟨r, hr⟩ := Nat.chineseRemainderOfFinset t (fun p => p) S
    (fun p h => (hs p h).ne_zero)
    (fun _ hp _ hl hne => (Nat.coprime_primes (hs _ hp) (hs _ hl)).mpr hne)
  refine ⟨r, Nat.coprime_prod_right_iff.mpr ?_, ?_⟩
  · intro p hp
    apply Nat.Coprime.symm
    exact (hs p hp).coprime_iff_not_dvd.mpr fun hd =>
      (ht p hp).1 (((hr p hp).dvd_iff (dvd_refl p)).mp hd)
  · intro q hq a b hab p hp
    have hqt : q ≡ t p [MOD p] :=
      (hq.of_dvd (dvd_prod_of_mem (fun x => x) hp)).trans (hr p hp)
    have he := (hqt.mul_left a).add_right b
    exact fun hd => (ht p hp).2 a b hab ((he.dvd_iff (dvd_refl p)).mp hd)

end

section

/-- Index a composite prime power r^(j+2), r ≥ 5, by 2^j r.
No logarithmic allowance for the exponent is needed. -/
theorem code_le {r j Y : ℕ} (hr : 3 < r) (hy : r ^ (j + 2) ≤ Y) :
    2 ^ j * r ≤ Nat.sqrt Y := by
  apply Nat.le_sqrt'.mpr
  rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
  rw [pow_add] at hy
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ^ 2 ≤ r by omega) j)).trans hy

theorem code_injective {r s i j : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hr3 : 3 < r) (h : 2 ^ i * r = 2 ^ j * s) : r = s ∧ i = j := by
  have hd : r ∣ 2 ^ j * s := h ▸ dvd_mul_left r (2 ^ i)
  have he : r = s := by
    rcases hr.dvd_mul.mp hd with h2|hd'
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hr.dvd_of_dvd_pow h2)
      omega
    · exact (Nat.prime_dvd_prime_iff_eq hr hs).mp hd'
  subst s
  exact ⟨rfl, Nat.pow_right_injective (by decide : 1 < 2) (Nat.eq_of_mul_eq_mul_right hr.pos h)⟩

/-- A set of indices in [1,X] on which some affine form with coefficient
product n takes a proper prime power with base at least five. -/
theorem exceptional_bound {n X : ℕ} (hn : 0 < n) (E : Finset ℕ)
    (hE : ∀ q ∈ E, q ≤ X ∧ ∃ a b r j : ℕ,
      n = a * b ∧ r.Prime ∧ 3 < r ∧ a * q + b = r ^ (j + 2)) :
    E.card ≤ n.divisors.card * Nat.sqrt (n * (X + 1)) := by
  classical
  have hex (q : ℕ) (hq : q ∈ E) := (hE q hq).2
  choose! a b r j hw using hex
  let T := n.divisors ×ˢ Icc 1 (Nat.sqrt (n * (X + 1)))
  suffices E.card ≤ T.card by simpa [T, card_product, Nat.card_Icc] using this
  apply card_le_card_of_injOn (fun q => (a q, 2 ^ j q * r q))
  · intro q hq
    obtain ⟨hab, hr, h3, he⟩ := hw q hq
    have ha : a q ∣ n := ⟨b q, hab⟩
    have hb : b q ∣ n := ⟨a q, hab.trans (mul_comm _ _)⟩
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha, hn.ne'⟩,
      mem_Icc.mpr ⟨Nat.mul_pos (Nat.pow_pos (by decide)) hr.pos, code_le h3 ?_⟩⟩
    rw [← he, mul_add, mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_of_dvd hn ha) (hE q hq).1)
      (Nat.le_of_dvd hn hb)
  · intro q hq u hu he
    obtain ⟨ha, hc⟩ := Prod.mk.inj he
    obtain ⟨hqf, hqr, h3, heq⟩ := hw q hq
    obtain ⟨huf, hur, _, heu⟩ := hw u hu
    obtain ⟨hr, hj⟩ := code_injective hqr hur h3 hc
    rw [ha] at hqf
    have hau : 0 < a u := Nat.pos_of_dvd_of_pos ⟨b u, huf⟩ hn
    have hb := Nat.eq_of_mul_eq_mul_left hau (hqf.symm.trans huf)
    rw [ha, hb, hr, hj, ← heu] at heq
    exact Nat.eq_of_mul_eq_mul_left hau (Nat.add_right_cancel heq)

end

section

/-- There is no local obstruction, even with q itself required to be prime.
The cutoff z and the lower bound L for q are independent. -/
theorem rough_prime {n : ℕ} (hn : Squarefree n) (hev : 2 ∣ n) (z L : ℕ) :
    ∃ q : ℕ, L < q ∧ q.Prime ∧
      ∀ a b : ℕ, n = a * b → ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ a * q + b := by
  let S := (range (z + 1)).filter Nat.Prime
  have hs : ∀ p ∈ S, p.Prime := fun _ hp => (mem_filter.mp hp).2
  obtain ⟨r, hr, ha⟩ := wheel hn hev S hs
  have hpos : (∏ p ∈ S, p) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero
  obtain ⟨q, hq, hprime, heq⟩ := Nat.forall_exists_prime_gt_and_modEq L hpos hr
  exact ⟨q, hq, hprime, fun a b hab p hp hle =>
    ha q heq a b hab p (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)⟩

end

section

/- One witness for each odd squarefree k below the first odd product
of three different primes. The kernel checks divisibility up to the
square root for q and for both forms at each divisor. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem small (k : ℕ) (hk : k ≤ 104) (ho : Odd k) (hs : Squarefree k) :
    ∃ q : ℕ, q.Prime ∧ k < q ∧ ∀ d e : ℕ, k = d * e →
      (2 * d + e * q).Prime ∧ (2 * d * q + e).Prime := by
  let tab : List ℕ :=
    [3, 5, 7, 47, 0, 109, 17, 4243, 223, 59, 1489, 43,
      0, 0, 1429, 4451, 397, 156157, 263, 179, 199, 107, 0, 73,
      0, 389, 127, 131, 67, 241, 89, 0, 1747, 743, 145549, 139,
      593, 0, 2203, 1289, 0, 97, 225257, 5927, 271, 239, 312083, 177433,
      2243, 0, 1861, 563]
  let test := fun v : ℕ => decide (2 ≤ v) &&
    (List.range (v.sqrt - 1)).all fun i => decide (v % (i + 2) ≠ 0)
  have sound : ∀ v : ℕ, test v = true → v.Prime := by
    intro v hv
    simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hv
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨hv.1, ?_⟩
    intro m hm hle hd
    have h := hv.2 (m - 2) (by omega)
    rw [Nat.sub_add_cancel hm] at h
    exact h (Nat.mod_eq_zero_of_dvd hd)
  let check := fun x : ℕ =>
    let q := tab.getD (x / 2) 0
    decide (2 ∣ x ∨ 9 ∣ x ∨ 25 ∣ x ∨ 49 ∣ x) ||
      (test q && decide (x < q) && (List.range (x + 1)).all fun d =>
        decide (¬ d ∣ x) || (test (2 * d + x / d * q) && test (2 * d * q + x / d)))
  have table : (List.range 105).all check = true := by
    dsimp only [check, tab, test]
    decide +kernel
  have row := List.all_eq_true.mp table k (List.mem_range.mpr (by omega))
  let q := tab.getD (k / 2) 0
  have hsq (r : ℕ) (h : r * r ∣ k) : r = 1 := Nat.isUnit_iff.mp (hs r h)
  have hgood : ¬ (2 ∣ k ∨ 9 ∣ k ∨ 25 ∣ k ∨ 49 ∣ k) := by
    rintro (h|h|h|h)
    · obtain ⟨i, hi⟩ := ho
      omega
    · have := hsq 3 h
      omega
    · have := hsq 5 h
      omega
    · have := hsq 7 h
      omega
  simp only [check, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hgood,
    false_or, List.all_eq_true, List.mem_range] at row
  refine ⟨q, sound _ row.1.1, row.1.2, ?_⟩
  intro d e hde
  have hp : 0 < k := by obtain ⟨i, hi⟩ := ho; omega
  have hd : d ∣ k := ⟨e, hde⟩
  have h := (row.2 d (Nat.lt_succ_of_le (Nat.le_of_dvd hp hd))).resolve_left
    (not_not.mpr hd)
  have he : k / d = e := by
    have hpos := Nat.pos_of_dvd_of_pos hd hp
    rw [hde, Nat.mul_div_cancel_left _ hpos]
  rw [he] at h
  exact ⟨sound _ h.1, sound _ h.2⟩

end

/-- The finite range ends just before k = 3·5·7. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 104 → Odd k → Squarefree k →
    ∃ q : ℕ, q.Prime ∧ k < q ∧ ∀ d e : ℕ, k = d * e →
      (2 * d + e * q).Prime ∧ (2 * d * q + e).Prime

/-- It suffices to exceed the square root bound in a single finite interval.
The hypothesis about avoiding small prime divisors is supplied by rough_prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 210 ≤ n → 2 ∣ n → Squarefree n →
    (∀ z L : ℕ, ∃ q : ℕ, L < q ∧ q.Prime ∧
      ∀ a b : ℕ, n = a * b → ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ a * q + b) →
    ∃ (X : ℕ) (A : Finset ℕ), n.divisors.card * Nat.sqrt (n * (X + 1)) < A.card ∧
      ∀ q ∈ A, q ≤ X ∧ q.Prime ∧ n < 2 * q ∧
        ∀ a b : ℕ, n = a * b → ∃ r e : ℕ, r.Prime ∧ 3 < r ∧ 0 < e ∧ a * q + b = r ^ e

theorem H1_holds : H1 := small

theorem prime_tuple (h : H2) {n : ℕ} (hl : 210 ≤ n) (hev : 2 ∣ n) (hn : Squarefree n) :
    ∃ q : ℕ, q.Prime ∧ n < 2 * q ∧ ∀ a b : ℕ, n = a * b → (a * q + b).Prime := by
  classical
  obtain ⟨X, A, hsize, hA⟩ := h n hl hev hn (rough_prime hn hev)
  by_contra hf
  apply hsize.not_ge
  apply exceptional_bound (by omega) A
  intro q hq
  obtain ⟨hx, hp, hlt, hall⟩ := hA q hq
  refine ⟨hx, ?_⟩
  by_contra hbad
  apply hf
  refine ⟨q, hp, hlt, ?_⟩
  intro a b hab
  obtain ⟨r, e, hr, h3, he, heq⟩ := hall a b hab
  by_cases he1 : e = 1
  · rwa [heq, he1, pow_one]
  · exact (hbad ⟨a, b, r, e - 2, hab, hr, h3, by rwa [Nat.sub_add_cancel (by omega : 2 ≤ e)]⟩).elim

theorem main : H1 → H2 → OMA.R_oeis_a295124_R1.H2 := by
  intro hs h k ho hk _
  by_cases hl : k ≤ 104
  · exact hs k hl ho hk
  have hn : Squarefree (2 * k) :=
    Nat.squarefree_mul_iff.mpr ⟨ho.coprime_two_left, Nat.squarefree_two, hk⟩
  obtain ⟨q, hp, hlt, hq⟩ := prime_tuple h (by omega) (dvd_mul_right 2 k) hn
  refine ⟨q, hp, by omega, ?_⟩
  intro d e hde
  constructor
  · rw [add_comm]
    exact hq e (2 * d) (by rw [hde]; ring)
  · exact hq (2 * d) e (by rw [hde]; ring)

end OMA.R_oeis_a295124_R1_H2_R2
