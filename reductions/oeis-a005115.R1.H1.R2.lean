import OMAReductions.R_oeis_a005115_R1
import Mathlib

-- Reduction oeis-a005115.R1.H1.R2 of step oeis-a005115.R1.H1
-- Credit: @kumagi

/-!
# Detecting prime progressions by Fourier sums of half-length blocks

For the factorial conjecture of Granville, *Prime Number Patterns*, §2.1,
https://dms.umontreal.ca/~andrew/PDF/PrimePattMonthly.1.pdf .

For X = n!+2, split a progression into even and odd positions. A and B
record starts of these two shorter progressions with common step 2d.
Let C count ordered matches b=a+d over all d, and K count all ordered
pairs of starts sharing d. The real sum in H2, omitting frequency zero,
is exactly M*C-K. The choice M=X³ prevents wraparound and gives K ≤ M.
Hence the sum is nonnegative exactly when the presence of any pair
forces a match. This uses the aggregate sign only.

The shorter block is a prefix of the longer one. At a first failure of
the composite-length bound, an earlier even length, obtained by rounding
the longer half up to an even number, supplies a pair. The earlier step
is divisible by two by the parent reduction. This proves sufficiency.
Conversely every full progression provides a match, proving necessity.

H1 is proved here for every length 3 through 27. The previous reduction
oeis-a005115.R1.H1.R1 by @mushfique-dgist already covers the composite
cases through 27. Here we include prime lengths too, using Granville's
19-term progression and Gahan / PrimeGrid's 2019 AP27
(https://www.primegrid.com/forum_thread.php?id=8833). All primalities
are checked by Lucas certificates as in our earlier work
https://github.com/lefttosolve2/open-math-agents/pull/382473 .
Neither minimality nor a new progression record is claimed.
The unbounded Fourier inequality remains open.
-/

open Finset

namespace OMA.R_oeis_a005115_R1_H1_R2

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 27 → ∃ a d : ℕ, 0 < d ∧ a + (n - 1)*d ≤ n.factorial + 1 ∧
    ∀ i : Fin n, (a + i.val*d).Prime

def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ¬ n.Prime →
    let X := n.factorial + 2
    let M := X^3
    let w := Complex.exp (2 * Real.pi * Complex.I / M)
    let A := fun r d : ℕ => (range X).filter fun a =>
      ∀ i : Fin r, a + i.val*(2*d) < X ∧ (a + i.val*(2*d)).Prime
    0 ≤ ∑ d ∈ Ico 1 X, ∑ j ∈ (range M).erase 0,
      ((∑ a ∈ A ((n+1)/2) d, (w^(a+d))^j) * (∑ b ∈ A (n/2) d, ((w^b)⁻¹)^j)).re

theorem kernel_sum {M a b : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w M) (hm : M ≠ 0)
    (ha : a < M) (hb : b < M) :
    ∑ j ∈ range M, ((w^a)^j * ((w^b)⁻¹)^j) = if a = b then (M : ℂ) else 0 := by
  have hwb : w^b ≠ 0 := pow_ne_zero _ (hw.ne_zero hm)
  simp_rw [← mul_pow]
  split_ifs with h
  · subst a
    simp [hwb]
  · have hne : w^a * (w^b)⁻¹ ≠ 1 := by
      rw [← div_eq_mul_inv, Ne, div_eq_one_iff_eq hwb]
      exact fun he => h (hw.pow_inj ha hb he)
    have he : (w^a * (w^b)⁻¹)^M = 1 := by
      rw [mul_pow, inv_pow, pow_right_comm w a M, pow_right_comm w b M, hw.pow_eq_one]
      simp
    exact (mul_eq_zero.mp ((geom_sum_mul _ M).trans (sub_eq_zero.mpr he))).resolve_right
      (sub_ne_zero.mpr hne)

theorem shifted (M d : ℕ) (w : ℂ) (hw : IsPrimitiveRoot w M) (hm : 0 < M)
    (A B : Finset ℕ) (ha : ∀ a ∈ A, a+d < M) (hb : ∀ b ∈ B, b < M) :
    (∑ j ∈ (range M).erase 0,
      ((∑ a ∈ A, (w^(a+d))^j) * (∑ b ∈ B, ((w^b)⁻¹)^j)).re) +
      (A.card : ℝ) * B.card = M * ((A.filter fun a => a+d ∈ B).card : ℝ) := by
  let f := fun j : ℕ => (∑ a ∈ A, (w^(a+d))^j) * (∑ b ∈ B, ((w^b)⁻¹)^j)
  have h : ∑ j ∈ range M, f j = (M : ℂ) * (A.filter fun a => a+d ∈ B).card := by
    unfold f
    simp_rw [Finset.sum_mul_sum]
    rw [sum_comm, ← Finset.sum_boole, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a hA => ?_
    rw [sum_comm]
    have eq (b : ℕ) (hB : b ∈ B) := kernel_sum hw hm.ne' (ha a hA) (hb b hB)
    rw [Finset.sum_congr rfl eq, Finset.sum_ite_eq]
    split <;> simp
  have hh := congrArg Complex.re h
  rw [Complex.re_sum, ← Finset.sum_erase_add _ _ (mem_range.mpr hm)] at hh
  have hf : (f 0).re = (A.card : ℝ) * B.card := by simp [f]
  rw [hf] at hh
  simpa only [f, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] using hh

set_option maxHeartbeats 650000 in
theorem spectral_test (X : ℕ) (hx : 2 ≤ X) (w : ℂ) (hw : IsPrimitiveRoot w (X^3))
    (A B : ℕ → Finset ℕ)
    (ha : ∀ d, A d ⊆ range X) (hb : ∀ d, B d ⊆ range X) :
    (0 ≤ ∑ d ∈ Ico 1 X, ∑ j ∈ (range (X^3)).erase 0,
      ((∑ a ∈ A d, (w^(a+d))^j) * (∑ b ∈ B d, ((w^b)⁻¹)^j)).re) ↔
    ((∃ d ∈ Ico 1 X, (A d).Nonempty ∧ (B d).Nonempty) →
      ∃ d ∈ Ico 1 X, ∃ a ∈ A d, a+d ∈ B d) := by
  let C := fun d => (A d).filter fun a => a+d ∈ B d
  let mass := ∑ d ∈ Ico 1 X, (A d).card * (B d).card
  let count := ∑ d ∈ Ico 1 X, (C d).card
  let s := fun d => ∑ j ∈ (range (X^3)).erase 0,
    ((∑ a ∈ A d, (w^(a+d))^j) * (∑ b ∈ B d, ((w^b)⁻¹)^j)).re
  have xl : X + X ≤ X^3 := by
    calc
      _ ≤ X * X := by nlinarith
      _ ≤ X^3 := by rw [show X^3 = X*X*X by ring]; exact Nat.le_mul_of_pos_right _ (by omega)
  have eq : (∑ d ∈ Ico 1 X, s d) + mass = ((X^3 : ℕ) : ℝ) * count := by
    unfold mass count
    push_cast
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hdx := (mem_Ico.mp hd).2
    have hs := shifted (X^3) d w hw (by omega) (A d) (B d)
      (fun a h => by have := mem_range.mp (ha d h); omega)
      (fun b h => by have := mem_range.mp (hb d h); omega)
    push_cast at hs
    exact hs
  have upper : mass ≤ X^3 := by
    calc
      _ ≤ ∑ _d ∈ Ico 1 X, X * X := Finset.sum_le_sum fun d _ => Nat.mul_le_mul
        ((card_le_card (ha d)).trans_eq (card_range _))
        ((card_le_card (hb d)).trans_eq (card_range _))
      _ = (X-1) * (X*X) := by simp
      _ ≤ X^3 := by rw [show X^3 = X*(X*X) by ring]; exact Nat.mul_le_mul_right _ (by omega)
  have hp : 0 < mass ↔ ∃ d ∈ Ico 1 X, (A d).Nonempty ∧ (B d).Nonempty := by
    unfold mass
    rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    have pos (m n : ℕ) : 0 < m*n ↔ 0 < m ∧ 0 < n := by
      constructor
      · intro h
        exact ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩
      · exact fun h => Nat.mul_pos h.1 h.2
    simp_rw [pos, Finset.card_pos]
  have hq : 0 < count ↔ ∃ d ∈ Ico 1 X, ∃ a ∈ A d, a + d ∈ B d := by
    unfold count
    rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    simp [C, Finset.card_pos, Finset.Nonempty]
  rw [← hp, ← hq]
  change 0 ≤ ∑ d ∈ Ico 1 X, s d ↔ _
  constructor
  · intro hs hpos
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, mul_zero] at eq
    linarith [show (0 : ℝ) < mass by exact_mod_cast hpos]
  · intro h
    by_cases hzero : mass = 0
    · rw [hzero, Nat.cast_zero, add_zero] at eq
      rw [eq]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hc : 1 ≤ count := h (by omega)
    have hm : mass ≤ X^3 * count := upper.trans (Nat.le_mul_of_pos_right _ hc)
    have hm' : (mass : ℝ) ≤ ((X^3 : ℕ) : ℝ) * count := by exact_mod_cast hm
    linarith

theorem interleave {X n : ℕ} (hn : 2 ≤ n) (A : ℕ → ℕ → Finset ℕ)
    (ha : ∀ r d a, a ∈ A r d ↔ a < X ∧
      ∀ i : Fin r, a + i.val*(2*d) < X ∧ (a + i.val*(2*d)).Prime) :
    (∃ d ∈ Ico 1 X, ∃ a ∈ A ((n+1)/2) d, a+d ∈ A (n/2) d) ↔
    ∃ a d : ℕ, 0 < d ∧ a+(n-1)*d < X ∧ ∀ i : Fin n, (a+i.val*d).Prime := by
  constructor
  · rintro ⟨d, hd, a, he, ho⟩
    have ev := ((ha _ _ _).mp he).2
    have od := ((ha _ _ _).mp ho).2
    have both (i : ℕ) (hi : i < n) : a+i*d < X ∧ (a+i*d).Prime := by
      rcases Nat.mod_two_eq_zero_or_one i with h|h
      · have e := ev ⟨i/2, by omega⟩
        rw [show a+i*d = a+(i/2)*(2*d) by rw [← mul_assoc, show i/2*2 = i by omega]]
        exact e
      · have e := od ⟨i/2, by omega⟩
        rw [show a+i*d = a+d+(i/2)*(2*d) by
          rw [← mul_assoc, add_assoc, ← one_add_mul, show 1 + i/2*2 = i by omega]]
        exact e
    exact ⟨a,d,(mem_Ico.mp hd).1,(both (n-1) (by omega)).1,fun i => (both i i.isLt).2⟩
  · rintro ⟨a,d,hd,hb,hp⟩
    have h (i : ℕ) (hi : i < n) : a+i*d < X ∧ (a+i*d).Prime :=
      ⟨lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : i ≤ n-1)) _) hb,
        hp ⟨i,hi⟩⟩
    have h1 : a+d < X := by simpa using (h 1 hn).1
    refine ⟨d, mem_Ico.mpr ⟨hd,by omega⟩, a, (ha _ _ _).mpr ⟨by omega,?_⟩,
      (ha _ _ _).mpr ⟨h1,?_⟩⟩
    · intro i
      rw [← mul_assoc]
      exact h _ (by omega)
    · intro i
      rw [← mul_assoc, add_assoc, ← one_add_mul]
      exact h _ (by omega)

theorem overlap_iff : H2 ↔
    ∀ n : ℕ, 28 ≤ n → ¬ n.Prime →
      (∃ a d : ℕ, 0 < d ∧ a + ((n+1)/2-1)*(2*d) < n.factorial+2 ∧
        ∀ i : Fin ((n+1)/2), (a + i.val*(2*d)).Prime) →
      ∃ a d : ℕ, 0 < d ∧ a + (n-1)*d < n.factorial+2 ∧
        ∀ i : Fin n, (a + i.val*d).Prime := by
  unfold H2
  refine forall_congr' fun n => forall_congr' fun hn => forall_congr' fun _ => ?_
  let X := n.factorial + 2
  let A := fun r d : ℕ => (range X).filter fun a =>
    ∀ i : Fin r, a + i.val*(2*d) < X ∧ (a + i.val*(2*d)).Prime
  have ha : ∀ r d a, a ∈ A r d ↔ a < X ∧
      ∀ i : Fin r, a + i.val*(2*d) < X ∧ (a + i.val*(2*d)).Prime := by
    intros
    simp only [A, mem_filter, mem_range]
  have sub (r d : ℕ) : A r d ⊆ range X := filter_subset _ _
  have hx : 2 ≤ X := by unfold X; omega
  have test := spectral_test X hx _ (Complex.isPrimitiveRoot_exp (X^3) (by positivity))
    (A ((n+1)/2)) (A (n/2)) (sub _) (sub _)
  refine test.trans (imp_congr ?_ (interleave (by omega : 2 ≤ n) A ha))
  constructor
  · rintro ⟨d,hd,⟨a,he⟩,_⟩
    have ev := ((ha _ _ _).mp he).2
    exact ⟨a,d,(mem_Ico.mp hd).1,(ev ⟨(n+1)/2-1,by omega⟩).1,fun i => (ev i).2⟩
  · rintro ⟨a,d,hd,hb,hp⟩
    change a + ((n+1)/2-1)*(2*d) < X at hb
    have hdx : 2*d ≤ ((n+1)/2-1)*(2*d) := Nat.le_mul_of_pos_left _ (by omega)
    have mem (r : ℕ) (hr : r ≤ (n+1)/2) : a ∈ A r d := by
      refine (ha _ _ _).mpr ⟨by omega, fun i => ⟨?_, hp ⟨i.val,by omega⟩⟩⟩
      exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right (2*d)
        (by omega : i.val ≤ (n+1)/2-1)) _) hb
    exact ⟨d,mem_Ico.mpr ⟨hd,by omega⟩, ⟨a,mem _ le_rfl⟩,⟨a,mem _ (by omega)⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378388
-- Credit: @kumagi
theorem power_correct (m a k e : ℕ) (he : e < 2^k) :
    ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m) (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else a)) % m) k e) : ZMod m) = (a : ZMod m)^e := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [h]
  | succ k ih =>
    have half : e/2 < 2^k := by rw [pow_succ] at he; omega
    have tail := ih (e/2) half
    by_cases parity : e%2 = 0
    · have de : e/2*2=e := by omega
      simp only [parity, if_true, mul_one, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, de]
    · have de : e/2*2+1=e := by omega
      simp only [parity, if_false, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, ← pow_succ, de]


private lemma certify {p : ℕ} (a k : ℕ) (fs : List (ℕ × ℕ))
    (hp : ∀ f ∈ fs, Nat.Prime f.1)
    (test :
      let run := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p)
        (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else a)) % p) k
      (fs.map (fun f => f.1 ^ f.2)).prod = p-1 ∧ p < 2^k ∧
      run (p-1) = 1 ∧
      (fs.all fun f => decide (run ((p-1)/f.1) % p ≠ 1 % p)) = true) :
    Nat.Prime p := by
  dsimp only at test
  obtain ⟨hprod,hk,hpow,hne⟩ := test
  apply lucas_primality p (a : ZMod p)
  · rw [← power_correct p a k _ (by omega : p-1 < 2^k),hpow,Nat.cast_one]
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨v,hv,hd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv
  have eq := (Nat.prime_dvd_prime_iff_eq hq (hp f hf)).mp (hq.dvd_of_dvd_pow hd)
  rw [eq,← power_correct p a k _ ((Nat.div_le_self (p-1) f.1).trans_lt (by omega))]
  intro h
  rw [← Nat.cast_one (R := ZMod p)] at h
  exact of_decide_eq_true (List.all_eq_true.mp hne f hf) ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)

private lemma consP {q e : ℕ} {fs : List (ℕ × ℕ)}
    (h : Nat.Prime q) (hs : ∀ f ∈ fs, Nat.Prime f.1) :
    ∀ f ∈ (q,e)::fs, Nat.Prime f.1 := by
  simp only [List.forall_mem_cons]
  exact ⟨h,hs⟩

private lemma nilP : ∀ f ∈ ([] : List (ℕ × ℕ)), Nat.Prime f.1 := by simp
private lemma c0 : Nat.Prime 2 := by norm_num
private lemma c1 : Nat.Prime 3 := by norm_num
private lemma c2 : Nat.Prime 5 := by norm_num
private lemma c3 : Nat.Prime 401 := by norm_num
private lemma c4 : Nat.Prime 11 := by norm_num
private lemma c5 : Nat.Prime 653 := by norm_num
private lemma c6 : Nat.Prime 3919 :=
  certify 3 12 [(2,1),(3,1),(653,1)] (consP c0 (consP c1 (consP c5 nilP))) (by decide +kernel)
private lemma c7 : Nat.Prime 344873 :=
  certify 3 19 [(2,3),(11,1),(3919,1)] (consP c0 (consP c4 (consP c6 nilP))) (by decide +kernel)
private lemma c8 : Nat.Prime 1382940731 :=
  certify 2 31 [(2,1),(5,1),(401,1),(344873,1)] (consP c0 (consP c2 (consP c3 (consP c7 nilP)))) (by decide +kernel)
private lemma c9 : Nat.Prime 8297644387 :=
  certify 2 33 [(2,1),(3,1),(1382940731,1)] (consP c0 (consP c1 (consP c8 nilP))) (by decide +kernel)
private lemma c10 : Nat.Prime 13 := by norm_num
private lemma c11 : Nat.Prime 17 := by norm_num
private lemma c12 : Nat.Prime 15913 :=
  certify 5 14 [(2,3),(3,2),(13,1),(17,1)] (consP c0 (consP c1 (consP c10 (consP c11 nilP)))) (by decide +kernel)
private lemma c13 : Nat.Prime 10891 :=
  certify 2 14 [(2,1),(3,2),(5,1),(11,2)] (consP c0 (consP c1 (consP c2 (consP c4 nilP)))) (by decide +kernel)
private lemma c14 : Nat.Prime 12478210777 :=
  certify 10 34 [(2,3),(3,2),(10891,1),(15913,1)] (consP c0 (consP c1 (consP c13 (consP c12 nilP)))) (by decide +kernel)
private lemma c15 : Nat.Prime 557 := by norm_num
private lemma c16 : Nat.Prime 7 := by norm_num
private lemma c17 : Nat.Prime 4984673 :=
  certify 3 23 [(2,5),(7,2),(11,1),(17,2)] (consP c0 (consP c16 (consP c4 (consP c11 nilP)))) (by decide +kernel)
private lemma c18 : Nat.Prime 16658777167 :=
  certify 3 34 [(2,1),(3,1),(557,1),(4984673,1)] (consP c0 (consP c1 (consP c15 (consP c17 nilP)))) (by decide +kernel)
private lemma c19 : Nat.Prime 109 := by norm_num
private lemma c20 : Nat.Prime 461 := by norm_num
private lemma c21 : Nat.Prime 401993 :=
  certify 3 19 [(2,3),(109,1),(461,1)] (consP c0 (consP c19 (consP c20 nilP))) (by decide +kernel)
private lemma c22 : Nat.Prime 803987 :=
  certify 2 20 [(2,1),(401993,1)] (consP c0 (consP c21 nilP)) (by decide +kernel)
private lemma c23 : Nat.Prime 48239221 :=
  certify 11 26 [(2,2),(3,1),(5,1),(803987,1)] (consP c0 (consP c1 (consP c2 (consP c22 nilP)))) (by decide +kernel)
private lemma c24 : Nat.Prime 289435327 :=
  certify 6 29 [(2,1),(3,1),(48239221,1)] (consP c0 (consP c1 (consP c23 nilP))) (by decide +kernel)
private lemma c25 : Nat.Prime 1736611963 :=
  certify 2 31 [(2,1),(3,1),(289435327,1)] (consP c0 (consP c1 (consP c24 nilP))) (by decide +kernel)
private lemma c26 : Nat.Prime 20839343557 :=
  certify 2 35 [(2,2),(3,1),(1736611963,1)] (consP c0 (consP c1 (consP c25 nilP))) (by decide +kernel)
private lemma c27 : Nat.Prime 41 := by norm_num
private lemma c28 : Nat.Prime 307 := by norm_num
private lemma c29 : Nat.Prime 409 := by norm_num
private lemma c30 : Nat.Prime 110431 :=
  certify 3 17 [(2,1),(3,3),(5,1),(409,1)] (consP c0 (consP c1 (consP c2 (consP c29 nilP)))) (by decide +kernel)
private lemma c31 : Nat.Prime 25019909947 :=
  certify 2 35 [(2,1),(3,2),(41,1),(307,1),(110431,1)] (consP c0 (consP c1 (consP c27 (consP c28 (consP c30 nilP))))) (by decide +kernel)
private lemma c32 : Nat.Prime 107 := by norm_num
private lemma c33 : Nat.Prime 29 := by norm_num
private lemma c34 : Nat.Prime 1307 := by norm_num
private lemma c35 : Nat.Prime 5685451 :=
  certify 3 23 [(2,1),(3,1),(5,2),(29,1),(1307,1)] (consP c0 (consP c1 (consP c2 (consP c33 (consP c34 nilP))))) (by decide +kernel)
private lemma c36 : Nat.Prime 29200476337 :=
  certify 5 35 [(2,4),(3,1),(107,1),(5685451,1)] (consP c0 (consP c1 (consP c32 (consP c35 nilP)))) (by decide +kernel)
private lemma c37 : Nat.Prime 131 := by norm_num
private lemma c38 : Nat.Prime 83 := by norm_num
private lemma c39 : Nat.Prime 530869 :=
  certify 2 20 [(2,2),(3,1),(13,1),(41,1),(83,1)] (consP c0 (consP c1 (consP c10 (consP c27 (consP c38 nilP))))) (by decide +kernel)
private lemma c40 : Nat.Prime 5563507121 :=
  certify 3 33 [(2,4),(5,1),(131,1),(530869,1)] (consP c0 (consP c2 (consP c37 (consP c39 nilP)))) (by decide +kernel)
private lemma c41 : Nat.Prime 33381042727 :=
  certify 5 35 [(2,1),(3,1),(5563507121,1)] (consP c0 (consP c1 (consP c40 nilP))) (by decide +kernel)
private lemma c42 : Nat.Prime 1531 :=
  certify 2 11 [(2,1),(3,2),(5,1),(17,1)] (consP c0 (consP c1 (consP c2 (consP c11 nilP)))) (by decide +kernel)
private lemma c43 : Nat.Prime 631 := by norm_num
private lemma c44 : Nat.Prime 37861 :=
  certify 2 16 [(2,2),(3,1),(5,1),(631,1)] (consP c0 (consP c1 (consP c2 (consP c43 nilP)))) (by decide +kernel)
private lemma c45 : Nat.Prime 227167 :=
  certify 3 18 [(2,1),(3,1),(37861,1)] (consP c0 (consP c1 (consP c44 nilP))) (by decide +kernel)
private lemma c46 : Nat.Prime 37561609117 :=
  certify 2 36 [(2,2),(3,3),(1531,1),(227167,1)] (consP c0 (consP c1 (consP c42 (consP c45 nilP)))) (by decide +kernel)
private lemma c47 : Nat.Prime 239 := by norm_num
private lemma c48 : Nat.Prime 127 := by norm_num
private lemma c49 : Nat.Prime 191 := by norm_num
private lemma c50 : Nat.Prime 57301 :=
  certify 6 16 [(2,2),(3,1),(5,2),(191,1)] (consP c0 (consP c1 (consP c2 (consP c49 nilP)))) (by decide +kernel)
private lemma c51 : Nat.Prime 29108909 :=
  certify 2 25 [(2,2),(127,1),(57301,1)] (consP c0 (consP c48 (consP c50 nilP))) (by decide +kernel)
private lemma c52 : Nat.Prime 41742175507 :=
  certify 2 36 [(2,1),(3,1),(239,1),(29108909,1)] (consP c0 (consP c1 (consP c47 (consP c51 nilP)))) (by decide +kernel)
private lemma c53 : Nat.Prime 23 := by norm_num
private lemma c54 : Nat.Prime 89 := by norm_num
private lemma c55 : Nat.Prime 79 := by norm_num
private lemma c56 : Nat.Prime 32233 :=
  certify 5 15 [(2,3),(3,1),(17,1),(79,1)] (consP c0 (consP c1 (consP c11 (consP c55 nilP)))) (by decide +kernel)
private lemma c57 : Nat.Prime 45922741897 :=
  certify 5 36 [(2,3),(3,1),(23,1),(29,1),(89,1),(32233,1)] (consP c0 (consP c1 (consP c53 (consP c33 (consP c54 (consP c56 nilP)))))) (by decide +kernel)
private lemma c58 : Nat.Prime 149 := by norm_num
private lemma c59 : Nat.Prime 139 := by norm_num
private lemma c60 : Nat.Prime 18681323 :=
  certify 2 25 [(2,1),(11,1),(41,1),(139,1),(149,1)] (consP c0 (consP c4 (consP c27 (consP c59 (consP c58 nilP))))) (by decide +kernel)
private lemma c61 : Nat.Prime 50103308287 :=
  certify 3 36 [(2,1),(3,2),(149,1),(18681323,1)] (consP c0 (consP c1 (consP c58 (consP c60 nilP)))) (by decide +kernel)
private lemma c62 : Nat.Prime 37 := by norm_num
private lemma c63 : Nat.Prime 8101 :=
  certify 6 13 [(2,2),(3,4),(5,2)] (consP c0 (consP c1 (consP c2 nilP))) (by decide +kernel)
private lemma c64 : Nat.Prime 178223 :=
  certify 5 18 [(2,1),(11,1),(8101,1)] (consP c0 (consP c4 (consP c63 nilP))) (by decide +kernel)
private lemma c65 : Nat.Prime 122260979 :=
  certify 2 27 [(2,1),(7,3),(178223,1)] (consP c0 (consP c16 (consP c64 nilP))) (by decide +kernel)
private lemma c66 : Nat.Prime 54283874677 :=
  certify 2 36 [(2,2),(3,1),(37,1),(122260979,1)] (consP c0 (consP c1 (consP c62 (consP c65 nilP)))) (by decide +kernel)
private lemma c67 : Nat.Prime 47 := by norm_num
private lemma c68 : Nat.Prime 67 := by norm_num
private lemma c69 : Nat.Prime 151 := by norm_num
private lemma c70 : Nat.Prime 65837 :=
  certify 2 17 [(2,2),(109,1),(151,1)] (consP c0 (consP c19 (consP c69 nilP))) (by decide +kernel)
private lemma c71 : Nat.Prime 58464441067 :=
  certify 2 36 [(2,1),(3,1),(47,2),(67,1),(65837,1)] (consP c0 (consP c1 (consP c67 (consP c68 (consP c70 nilP))))) (by decide +kernel)
private lemma c72 : Nat.Prime 751 := by norm_num
private lemma c73 : Nat.Prime 19 := by norm_num
private lemma c74 : Nat.Prime 103 := by norm_num
private lemma c75 : Nat.Prime 289637 :=
  certify 2 19 [(2,2),(19,1),(37,1),(103,1)] (consP c0 (consP c73 (consP c62 (consP c74 nilP)))) (by decide +kernel)
private lemma c76 : Nat.Prime 62645007457 :=
  certify 5 36 [(2,5),(3,2),(751,1),(289637,1)] (consP c0 (consP c1 (consP c72 (consP c75 nilP)))) (by decide +kernel)
private lemma c77 : Nat.Prime 251 := by norm_num
private lemma c78 : Nat.Prime 59 := by norm_num
private lemma c79 : Nat.Prime 261017 :=
  certify 3 18 [(2,3),(7,1),(59,1),(79,1)] (consP c0 (consP c16 (consP c78 (consP c55 nilP)))) (by decide +kernel)
private lemma c80 : Nat.Prime 44372891 :=
  certify 2 26 [(2,1),(5,1),(17,1),(261017,1)] (consP c0 (consP c2 (consP c11 (consP c79 nilP)))) (by decide +kernel)
private lemma c81 : Nat.Prime 66825573847 :=
  certify 3 36 [(2,1),(3,1),(251,1),(44372891,1)] (consP c0 (consP c1 (consP c77 (consP c80 nilP)))) (by decide +kernel)
private lemma c82 : Nat.Prime 347 := by norm_num
private lemma c83 : Nat.Prime 7723 :=
  certify 3 13 [(2,1),(3,3),(11,1),(13,1)] (consP c0 (consP c1 (consP c4 (consP c10 nilP)))) (by decide +kernel)
private lemma c84 : Nat.Prime 5359763 :=
  certify 2 23 [(2,1),(347,1),(7723,1)] (consP c0 (consP c82 (consP c83 nilP))) (by decide +kernel)
private lemma c85 : Nat.Prime 5917178353 :=
  certify 5 33 [(2,4),(3,1),(23,1),(5359763,1)] (consP c0 (consP c1 (consP c53 (consP c84 nilP)))) (by decide +kernel)
private lemma c86 : Nat.Prime 71006140237 :=
  certify 2 37 [(2,2),(3,1),(5917178353,1)] (consP c0 (consP c1 (consP c85 nilP))) (by decide +kernel)
private lemma c87 : Nat.Prime 1493 := by norm_num
private lemma c88 : Nat.Prime 157 := by norm_num
private lemma c89 : Nat.Prime 310861 :=
  certify 6 19 [(2,2),(3,2),(5,1),(11,1),(157,1)] (consP c0 (consP c1 (consP c2 (consP c4 (consP c88 nilP))))) (by decide +kernel)
private lemma c90 : Nat.Prime 75186706627 :=
  certify 3 37 [(2,1),(3,4),(1493,1),(310861,1)] (consP c0 (consP c1 (consP c87 (consP c89 nilP)))) (by decide +kernel)
private lemma c91 : Nat.Prime 2029 :=
  certify 2 11 [(2,2),(3,1),(13,2)] (consP c0 (consP c1 (consP c10 nilP))) (by decide +kernel)
private lemma c92 : Nat.Prime 19403 :=
  certify 2 15 [(2,1),(89,1),(109,1)] (consP c0 (consP c54 (consP c19 nilP))) (by decide +kernel)
private lemma c93 : Nat.Prime 3306969709 :=
  certify 2 32 [(2,2),(3,1),(7,1),(2029,1),(19403,1)] (consP c0 (consP c1 (consP c16 (consP c91 (consP c92 nilP))))) (by decide +kernel)
private lemma c94 : Nat.Prime 79367273017 :=
  certify 5 37 [(2,3),(3,1),(3306969709,1)] (consP c0 (consP c1 (consP c93 nilP))) (by decide +kernel)
private lemma c95 : Nat.Prime 449 := by norm_num
private lemma c96 : Nat.Prime 24247 :=
  certify 3 15 [(2,1),(3,3),(449,1)] (consP c0 (consP c1 (consP c95 nilP))) (by decide +kernel)
private lemma c97 : Nat.Prime 293 := by norm_num
private lemma c98 : Nat.Prime 287141 :=
  certify 2 19 [(2,2),(5,1),(7,2),(293,1)] (consP c0 (consP c2 (consP c16 (consP c97 nilP)))) (by decide +kernel)
private lemma c99 : Nat.Prime 574283 :=
  certify 2 20 [(2,1),(287141,1)] (consP c0 (consP c98 nilP)) (by decide +kernel)
private lemma c100 : Nat.Prime 83547839407 :=
  certify 6 37 [(2,1),(3,1),(24247,1),(574283,1)] (consP c0 (consP c1 (consP c96 (consP c99 nilP)))) (by decide +kernel)
private lemma c101 : Nat.Prime 2371 :=
  certify 2 12 [(2,1),(3,1),(5,1),(79,1)] (consP c0 (consP c1 (consP c2 (consP c55 nilP)))) (by decide +kernel)
private lemma c102 : Nat.Prime 5569 :=
  certify 13 13 [(2,6),(3,1),(29,1)] (consP c0 (consP c1 (consP c33 nilP))) (by decide +kernel)
private lemma c103 : Nat.Prime 5107 :=
  certify 2 13 [(2,1),(3,1),(23,1),(37,1)] (consP c0 (consP c1 (consP c53 (consP c62 nilP)))) (by decide +kernel)
private lemma c104 : Nat.Prime 30643 :=
  certify 2 15 [(2,1),(3,1),(5107,1)] (consP c0 (consP c1 (consP c103 nilP))) (by decide +kernel)
private lemma c105 : Nat.Prime 29693250859 :=
  certify 2 35 [(2,1),(3,1),(29,1),(5569,1),(30643,1)] (consP c0 (consP c1 (consP c33 (consP c102 (consP c104 nilP))))) (by decide +kernel)
private lemma c106 : Nat.Prime 224584605939537911 :=
  certify 7 58 [(2,1),(5,1),(11,1),(29,1),(2371,1),(29693250859,1)] (consP c0 (consP c2 (consP c4 (consP c33 (consP c101 (consP c105 nilP)))))) (by decide +kernel)
private lemma c107 : Nat.Prime 73 := by norm_num
private lemma c108 : Nat.Prime 463 := by norm_num
private lemma c109 : Nat.Prime 439 := by norm_num
private lemma c110 : Nat.Prime 51803 :=
  certify 2 16 [(2,1),(59,1),(439,1)] (consP c0 (consP c78 (consP c109 nilP))) (by decide +kernel)
private lemma c111 : Nat.Prime 310819 :=
  certify 2 19 [(2,1),(3,1),(51803,1)] (consP c0 (consP c1 (consP c110 nilP))) (by decide +kernel)
private lemma c112 : Nat.Prime 105053713811 :=
  certify 2 37 [(2,1),(5,1),(73,1),(463,1),(310819,1)] (consP c0 (consP c2 (consP c107 (consP c108 (consP c111 nilP))))) (by decide +kernel)
private lemma c113 : Nat.Prime 242720302537486841 :=
  certify 3 58 [(2,3),(5,1),(11,1),(59,1),(89,1),(105053713811,1)] (consP c0 (consP c2 (consP c4 (consP c78 (consP c54 (consP c112 nilP)))))) (by decide +kernel)
private lemma c114 : Nat.Prime 599 := by norm_num
private lemma c115 : Nat.Prime 4793 :=
  certify 3 13 [(2,3),(599,1)] (consP c0 (consP c114 nilP)) (by decide +kernel)
private lemma c116 : Nat.Prime 6701 :=
  certify 2 13 [(2,2),(5,2),(67,1)] (consP c0 (consP c2 (consP c68 nilP))) (by decide +kernel)
private lemma c117 : Nat.Prime 97151 :=
  certify 13 17 [(2,1),(5,2),(29,1),(67,1)] (consP c0 (consP c2 (consP c33 (consP c68 nilP)))) (by decide +kernel)
private lemma c118 : Nat.Prime 1943021 :=
  certify 2 21 [(2,2),(5,1),(97151,1)] (consP c0 (consP c2 (consP c117 nilP))) (by decide +kernel)
private lemma c119 : Nat.Prime 73834799 :=
  certify 11 27 [(2,1),(19,1),(1943021,1)] (consP c0 (consP c73 (consP c118 nilP))) (by decide +kernel)
private lemma c120 : Nat.Prime 260855999135435771 :=
  certify 2 58 [(2,1),(5,1),(11,1),(4793,1),(6701,1),(73834799,1)] (consP c0 (consP c2 (consP c4 (consP c115 (consP c116 (consP c119 nilP)))))) (by decide +kernel)
private lemma c121 : Nat.Prime 19559 :=
  certify 13 15 [(2,1),(7,1),(11,1),(127,1)] (consP c0 (consP c16 (consP c4 (consP c48 nilP)))) (by decide +kernel)
private lemma c122 : Nat.Prime 39119 :=
  certify 11 16 [(2,1),(19559,1)] (consP c0 (consP c121 nilP)) (by decide +kernel)
private lemma c123 : Nat.Prime 6483519883 :=
  certify 2 33 [(2,1),(3,3),(7,1),(89,1),(439,2)] (consP c0 (consP c1 (consP c16 (consP c54 (consP c109 nilP))))) (by decide +kernel)
private lemma c124 : Nat.Prime 278991695733384701 :=
  certify 2 58 [(2,2),(5,2),(11,1),(39119,1),(6483519883,1)] (consP c0 (consP c2 (consP c4 (consP c122 (consP c123 nilP))))) (by decide +kernel)
private lemma c125 : Nat.Prime 7481 :=
  certify 6 13 [(2,3),(5,1),(11,1),(17,1)] (consP c0 (consP c2 (consP c4 (consP c11 nilP)))) (by decide +kernel)
private lemma c126 : Nat.Prime 389 := by norm_num
private lemma c127 : Nat.Prime 2243 :=
  certify 2 12 [(2,1),(19,1),(59,1)] (consP c0 (consP c73 (consP c78 nilP))) (by decide +kernel)
private lemma c128 : Nat.Prime 1492021171 :=
  certify 11 31 [(2,1),(3,2),(5,1),(19,1),(389,1),(2243,1)] (consP c0 (consP c1 (consP c2 (consP c73 (consP c126 (consP c127 nilP)))))) (by decide +kernel)
private lemma c129 : Nat.Prime 32824465763 :=
  certify 2 35 [(2,1),(11,1),(1492021171,1)] (consP c0 (consP c4 (consP c128 nilP))) (by decide +kernel)
private lemma c130 : Nat.Prime 297127392331333631 :=
  certify 7 59 [(2,1),(5,1),(11,2),(7481,1),(32824465763,1)] (consP c0 (consP c2 (consP c4 (consP c125 (consP c129 nilP))))) (by decide +kernel)
private lemma c131 : Nat.Prime 9127 :=
  certify 3 14 [(2,1),(3,3),(13,2)] (consP c0 (consP c1 (consP c10 nilP))) (by decide +kernel)
private lemma c132 : Nat.Prime 383 := by norm_num
private lemma c133 : Nat.Prime 4597 :=
  certify 5 13 [(2,2),(3,1),(383,1)] (consP c0 (consP c1 (consP c132 nilP))) (by decide +kernel)
private lemma c134 : Nat.Prime 51109447 :=
  certify 5 26 [(2,1),(3,1),(17,1),(109,1),(4597,1)] (consP c0 (consP c1 (consP c11 (consP c19 (consP c133 nilP))))) (by decide +kernel)
private lemma c135 : Nat.Prime 306656683 :=
  certify 5 29 [(2,1),(3,1),(51109447,1)] (consP c0 (consP c1 (consP c134 nilP))) (by decide +kernel)
private lemma c136 : Nat.Prime 1226626733 :=
  certify 2 31 [(2,2),(306656683,1)] (consP c0 (consP c135 nilP)) (by decide +kernel)
private lemma c137 : Nat.Prime 315263088929282561 :=
  certify 6 59 [(2,9),(5,1),(11,1),(9127,1),(1226626733,1)] (consP c0 (consP c2 (consP c4 (consP c131 (consP c136 nilP))))) (by decide +kernel)
private lemma c138 : Nat.Prime 2069 :=
  certify 2 12 [(2,2),(11,1),(47,1)] (consP c0 (consP c4 (consP c67 nilP))) (by decide +kernel)
private lemma c139 : Nat.Prime 37243 :=
  certify 2 16 [(2,1),(3,2),(2069,1)] (consP c0 (consP c1 (consP c138 nilP))) (by decide +kernel)
private lemma c140 : Nat.Prime 337 := by norm_num
private lemma c141 : Nat.Prime 422183 :=
  certify 5 19 [(2,1),(29,2),(251,1)] (consP c0 (consP c33 (consP c77 nilP))) (by decide +kernel)
private lemma c142 : Nat.Prime 81381683813 :=
  certify 3 37 [(2,2),(11,1),(13,1),(337,1),(422183,1)] (consP c0 (consP c4 (consP c10 (consP c140 (consP c141 nilP))))) (by decide +kernel)
private lemma c143 : Nat.Prime 333398785527231491 :=
  certify 2 59 [(2,1),(5,1),(11,1),(37243,1),(81381683813,1)] (consP c0 (consP c2 (consP c4 (consP c139 (consP c142 nilP))))) (by decide +kernel)
private lemma c144 : Nat.Prime 223 := by norm_num
private lemma c145 : Nat.Prime 3593 :=
  certify 3 12 [(2,3),(449,1)] (consP c0 (consP c95 nilP)) (by decide +kernel)
private lemma c146 : Nat.Prime 433 := by norm_num
private lemma c147 : Nat.Prime 1999 :=
  certify 3 11 [(2,1),(3,3),(37,1)] (consP c0 (consP c1 (consP c62 nilP))) (by decide +kernel)
private lemma c148 : Nat.Prime 83094433 :=
  certify 5 27 [(2,5),(3,1),(433,1),(1999,1)] (consP c0 (consP c1 (consP c146 (consP c147 nilP)))) (by decide +kernel)
private lemma c149 : Nat.Prime 7165399146457 :=
  certify 7 43 [(2,3),(3,1),(3593,1),(83094433,1)] (consP c0 (consP c1 (consP c145 (consP c148 nilP)))) (by decide +kernel)
private lemma c150 : Nat.Prime 351534482125180421 :=
  certify 3 59 [(2,2),(5,1),(11,1),(223,1),(7165399146457,1)] (consP c0 (consP c2 (consP c4 (consP c144 (consP c149 nilP))))) (by decide +kernel)
private lemma c151 : Nat.Prime 601 := by norm_num
private lemma c152 : Nat.Prime 1559 :=
  certify 19 11 [(2,1),(19,1),(41,1)] (consP c0 (consP c73 (consP c27 nilP))) (by decide +kernel)
private lemma c153 : Nat.Prime 547 := by norm_num
private lemma c154 : Nat.Prime 1777 :=
  certify 5 11 [(2,4),(3,1),(37,1)] (consP c0 (consP c1 (consP c62 nilP))) (by decide +kernel)
private lemma c155 : Nat.Prime 17496343 :=
  certify 5 25 [(2,1),(3,2),(547,1),(1777,1)] (consP c0 (consP c1 (consP c153 (consP c154 nilP)))) (by decide +kernel)
private lemma c156 : Nat.Prime 369670178723129351 :=
  certify 7 59 [(2,1),(5,2),(11,1),(41,1),(601,1),(1559,1),(17496343,1)] (consP c0 (consP c2 (consP c4 (consP c27 (consP c151 (consP c152 (consP c155 nilP))))))) (by decide +kernel)
private lemma c157 : Nat.Prime 271 := by norm_num
private lemma c158 : Nat.Prime 607 := by norm_num
private lemma c159 : Nat.Prime 1113239 :=
  certify 7 21 [(2,1),(7,1),(131,1),(607,1)] (consP c0 (consP c16 (consP c37 (consP c158 nilP)))) (by decide +kernel)
private lemma c160 : Nat.Prime 2226479 :=
  certify 13 22 [(2,1),(1113239,1)] (consP c0 (consP c159 nilP)) (by decide +kernel)
private lemma c161 : Nat.Prime 179 := by norm_num
private lemma c162 : Nat.Prime 14321 :=
  certify 3 14 [(2,4),(5,1),(179,1)] (consP c0 (consP c2 (consP c161 nilP))) (by decide +kernel)
private lemma c163 : Nat.Prime 1460743 :=
  certify 3 21 [(2,1),(3,1),(17,1),(14321,1)] (consP c0 (consP c1 (consP c11 (consP c162 nilP)))) (by decide +kernel)
private lemma c164 : Nat.Prime 387805875321078281 :=
  certify 3 59 [(2,3),(5,1),(11,1),(271,1),(1460743,1),(2226479,1)] (consP c0 (consP c2 (consP c4 (consP c157 (consP c163 (consP c160 nilP)))))) (by decide +kernel)
private lemma c165 : Nat.Prime 3643 :=
  certify 2 12 [(2,1),(3,1),(607,1)] (consP c0 (consP c1 (consP c158 nilP))) (by decide +kernel)
private lemma c166 : Nat.Prime 145721 :=
  certify 3 18 [(2,3),(5,1),(3643,1)] (consP c0 (consP c2 (consP c165 nilP))) (by decide +kernel)
private lemma c167 : Nat.Prime 1093 := by norm_num
private lemma c168 : Nat.Prime 4373 :=
  certify 2 13 [(2,2),(1093,1)] (consP c0 (consP c167 nilP)) (by decide +kernel)
private lemma c169 : Nat.Prime 104953 :=
  certify 5 17 [(2,3),(3,1),(4373,1)] (consP c0 (consP c1 (consP c168 nilP))) (by decide +kernel)
private lemma c170 : Nat.Prime 3568403 :=
  certify 2 22 [(2,1),(17,1),(104953,1)] (consP c0 (consP c11 (consP c169 nilP))) (by decide +kernel)
private lemma c171 : Nat.Prime 405941571919027211 :=
  certify 2 59 [(2,1),(5,1),(11,1),(47,1),(151,1),(145721,1),(3568403,1)] (consP c0 (consP c2 (consP c4 (consP c67 (consP c69 (consP c166 (consP c170 nilP))))))) (by decide +kernel)
private lemma c172 : Nat.Prime 31 := by norm_num
private lemma c173 : Nat.Prime 59707 :=
  certify 3 16 [(2,1),(3,2),(31,1),(107,1)] (consP c0 (consP c1 (consP c172 (consP c32 nilP)))) (by decide +kernel)
private lemma c174 : Nat.Prime 2149453 :=
  certify 5 22 [(2,2),(3,2),(59707,1)] (consP c0 (consP c1 (consP c173 nilP))) (by decide +kernel)
private lemma c175 : Nat.Prime 478081336261 :=
  certify 2 39 [(2,2),(3,1),(5,1),(11,1),(337,1),(2149453,1)] (consP c0 (consP c1 (consP c2 (consP c4 (consP c140 (consP c174 nilP)))))) (by decide +kernel)
private lemma c176 : Nat.Prime 22947904140529 :=
  certify 41 45 [(2,4),(3,1),(478081336261,1)] (consP c0 (consP c1 (consP c175 nilP))) (by decide +kernel)
private lemma c177 : Nat.Prime 1927623947804437 :=
  certify 14 51 [(2,2),(3,1),(7,1),(22947904140529,1)] (consP c0 (consP c1 (consP c16 (consP c176 nilP)))) (by decide +kernel)
private lemma c178 : Nat.Prime 424077268516976141 :=
  certify 10 59 [(2,2),(5,1),(11,1),(1927623947804437,1)] (consP c0 (consP c2 (consP c4 (consP c177 nilP)))) (by decide +kernel)
private lemma c179 : Nat.Prime 1433 := by norm_num
private lemma c180 : Nat.Prime 1733 :=
  certify 2 11 [(2,2),(433,1)] (consP c0 (consP c146 nilP)) (by decide +kernel)
private lemma c181 : Nat.Prime 10399 :=
  certify 6 14 [(2,1),(3,1),(1733,1)] (consP c0 (consP c1 (consP c180 nilP))) (by decide +kernel)
private lemma c182 : Nat.Prime 1539053 :=
  certify 2 21 [(2,2),(37,1),(10399,1)] (consP c0 (consP c62 (consP c181 nilP))) (by decide +kernel)
private lemma c183 : Nat.Prime 3232011301 :=
  certify 2 32 [(2,2),(3,1),(5,2),(7,1),(1539053,1)] (consP c0 (consP c1 (consP c2 (consP c16 (consP c182 nilP))))) (by decide +kernel)
private lemma c184 : Nat.Prime 64840610720663 :=
  certify 5 46 [(2,1),(7,1),(1433,1),(3232011301,1)] (consP c0 (consP c16 (consP c179 (consP c183 nilP)))) (by decide +kernel)
private lemma c185 : Nat.Prime 129681221441327 :=
  certify 5 47 [(2,1),(64840610720663,1)] (consP c0 (consP c184 nilP)) (by decide +kernel)
private lemma c186 : Nat.Prime 442212965114925071 :=
  certify 7 59 [(2,1),(5,1),(11,1),(31,1),(129681221441327,1)] (consP c0 (consP c2 (consP c4 (consP c172 (consP c185 nilP))))) (by decide +kernel)
private lemma c187 : Nat.Prime 3067 :=
  certify 2 12 [(2,1),(3,1),(7,1),(73,1)] (consP c0 (consP c1 (consP c16 (consP c107 nilP)))) (by decide +kernel)
private lemma c188 : Nat.Prime 12269 :=
  certify 2 14 [(2,2),(3067,1)] (consP c0 (consP c187 nilP)) (by decide +kernel)
private lemma c189 : Nat.Prime 53171 :=
  certify 2 16 [(2,1),(5,1),(13,1),(409,1)] (consP c0 (consP c2 (consP c10 (consP c29 nilP)))) (by decide +kernel)
private lemma c190 : Nat.Prime 94750723 :=
  certify 3 27 [(2,1),(3,4),(11,1),(53171,1)] (consP c0 (consP c1 (consP c4 (consP c189 nilP)))) (by decide +kernel)
private lemma c191 : Nat.Prime 20924939168767 :=
  certify 3 45 [(2,1),(3,2),(12269,1),(94750723,1)] (consP c0 (consP c1 (consP c188 (consP c190 nilP)))) (by decide +kernel)
private lemma c192 : Nat.Prime 460348661712874001 :=
  certify 12 59 [(2,4),(5,3),(11,1),(20924939168767,1)] (consP c0 (consP c2 (consP c4 (consP c191 nilP)))) (by decide +kernel)
private lemma c193 : Nat.Prime 181 := by norm_num
private lemma c194 : Nat.Prime 2953 :=
  certify 13 12 [(2,3),(3,2),(41,1)] (consP c0 (consP c1 (consP c27 nilP))) (by decide +kernel)
private lemma c195 : Nat.Prime 7451 :=
  certify 2 13 [(2,1),(5,2),(149,1)] (consP c0 (consP c2 (consP c58 nilP))) (by decide +kernel)
private lemma c196 : Nat.Prime 1092241 :=
  certify 11 21 [(2,4),(3,2),(5,1),(37,1),(41,1)] (consP c0 (consP c1 (consP c2 (consP c62 (consP c27 nilP))))) (by decide +kernel)
private lemma c197 : Nat.Prime 478484358310822931 :=
  certify 6 59 [(2,1),(5,1),(11,1),(181,1),(2953,1),(7451,1),(1092241,1)] (consP c0 (consP c2 (consP c4 (consP c193 (consP c194 (consP c195 (consP c196 nilP))))))) (by decide +kernel)
private lemma c198 : Nat.Prime 277 := by norm_num
private lemma c199 : Nat.Prime 57731 :=
  certify 2 16 [(2,1),(5,1),(23,1),(251,1)] (consP c0 (consP c2 (consP c53 (consP c77 nilP)))) (by decide +kernel)
private lemma c200 : Nat.Prime 12832759 :=
  certify 3 24 [(2,1),(3,2),(23,1),(139,1),(223,1)] (consP c0 (consP c1 (consP c53 (consP c59 (consP c144 nilP))))) (by decide +kernel)
private lemma c201 : Nat.Prime 496620054908771861 :=
  certify 2 59 [(2,2),(5,1),(11,2),(277,1),(57731,1),(12832759,1)] (consP c0 (consP c2 (consP c4 (consP c198 (consP c199 (consP c200 nilP)))))) (by decide +kernel)
private lemma c202 : Nat.Prime 43 := by norm_num
private lemma c203 : Nat.Prime 77659 :=
  certify 2 17 [(2,1),(3,1),(7,1),(43,2)] (consP c0 (consP c1 (consP c16 (consP c202 nilP)))) (by decide +kernel)
private lemma c204 : Nat.Prime 773 := by norm_num
private lemma c205 : Nat.Prime 499 := by norm_num
private lemma c206 : Nat.Prime 7795379 :=
  certify 2 23 [(2,1),(73,1),(107,1),(499,1)] (consP c0 (consP c107 (consP c32 (consP c205 nilP)))) (by decide +kernel)
private lemma c207 : Nat.Prime 60258279671 :=
  certify 13 36 [(2,1),(5,1),(773,1),(7795379,1)] (consP c0 (consP c2 (consP c204 (consP c206 nilP)))) (by decide +kernel)
private lemma c208 : Nat.Prime 514755751506720791 :=
  certify 7 59 [(2,1),(5,1),(11,1),(77659,1),(60258279671,1)] (consP c0 (consP c2 (consP c4 (consP c203 (consP c207 nilP))))) (by decide +kernel)
private lemma c209 : Nat.Prime 443 := by norm_num
private lemma c210 : Nat.Prime 8861 :=
  certify 2 14 [(2,2),(5,1),(443,1)] (consP c0 (consP c2 (consP c209 nilP))) (by decide +kernel)
private lemma c211 : Nat.Prime 263 := by norm_num
private lemma c212 : Nat.Prime 1289 := by norm_num
private lemma c213 : Nat.Prime 136679486233 :=
  certify 5 37 [(2,3),(3,1),(107,1),(157,1),(263,1),(1289,1)] (consP c0 (consP c1 (consP c32 (consP c88 (consP c211 (consP c212 nilP)))))) (by decide +kernel)
private lemma c214 : Nat.Prime 532891448104669721 :=
  certify 3 59 [(2,3),(5,1),(11,1),(8861,1),(136679486233,1)] (consP c0 (consP c2 (consP c4 (consP c210 (consP c213 nilP))))) (by decide +kernel)
private lemma c215 : Nat.Prime 1181 := by norm_num
private lemma c216 : Nat.Prime 5653 :=
  certify 5 13 [(2,2),(3,2),(157,1)] (consP c0 (consP c1 (consP c88 nilP))) (by decide +kernel)
private lemma c217 : Nat.Prime 3209 :=
  certify 3 12 [(2,3),(401,1)] (consP c0 (consP c3 nilP)) (by decide +kernel)
private lemma c218 : Nat.Prime 8336983 :=
  certify 3 23 [(2,1),(3,1),(433,1),(3209,1)] (consP c0 (consP c1 (consP c146 (consP c217 nilP)))) (by decide +kernel)
private lemma c219 : Nat.Prime 1001867535822943 :=
  certify 3 50 [(2,1),(3,2),(1181,1),(5653,1),(8336983,1)] (consP c0 (consP c1 (consP c215 (consP c216 (consP c218 nilP))))) (by decide +kernel)
private lemma c220 : Nat.Prime 551027144702618651 :=
  certify 2 59 [(2,1),(5,2),(11,1),(1001867535822943,1)] (consP c0 (consP c2 (consP c4 (consP c219 nilP)))) (by decide +kernel)
private lemma c221 : Nat.Prime 241 := by norm_num
private lemma c222 : Nat.Prime 1409 := by norm_num
private lemma c223 : Nat.Prime 28523797 :=
  certify 2 25 [(2,2),(3,1),(7,1),(241,1),(1409,1)] (consP c0 (consP c1 (consP c16 (consP c221 (consP c222 nilP))))) (by decide +kernel)
private lemma c224 : Nat.Prime 2566571254061 :=
  certify 2 42 [(2,2),(5,1),(11,1),(409,1),(28523797,1)] (consP c0 (consP c2 (consP c4 (consP c29 (consP c223 nilP))))) (by decide +kernel)
private lemma c225 : Nat.Prime 2587103824093489 :=
  certify 11 52 [(2,4),(3,2),(7,1),(2566571254061,1)] (consP c0 (consP c1 (consP c16 (consP c224 nilP)))) (by decide +kernel)
private lemma c226 : Nat.Prime 569162841300567581 :=
  certify 3 59 [(2,2),(5,1),(11,1),(2587103824093489,1)] (consP c0 (consP c2 (consP c4 (consP c225 nilP)))) (by decide +kernel)
private lemma c227 : Nat.Prime 257 := by norm_num
private lemma c228 : Nat.Prime 2237 :=
  certify 2 12 [(2,2),(13,1),(43,1)] (consP c0 (consP c10 (consP c202 nilP))) (by decide +kernel)
private lemma c229 : Nat.Prime 2299637 :=
  certify 2 22 [(2,2),(257,1),(2237,1)] (consP c0 (consP c227 (consP c228 nilP))) (by decide +kernel)
private lemma c230 : Nat.Prime 487 := by norm_num
private lemma c231 : Nat.Prime 14510653 :=
  certify 2 24 [(2,2),(3,1),(13,1),(191,1),(487,1)] (consP c0 (consP c1 (consP c10 (consP c49 (consP c230 nilP))))) (by decide +kernel)
private lemma c232 : Nat.Prime 58042613 :=
  certify 2 26 [(2,2),(14510653,1)] (consP c0 (consP c231 nilP)) (by decide +kernel)
private lemma c233 : Nat.Prime 5339077617259241 :=
  certify 3 53 [(2,3),(5,1),(2299637,1),(58042613,1)] (consP c0 (consP c2 (consP c229 (consP c232 nilP)))) (by decide +kernel)
private lemma c234 : Nat.Prime 587298537898516511 :=
  certify 11 60 [(2,1),(5,1),(11,1),(5339077617259241,1)] (consP c0 (consP c2 (consP c4 (consP c233 nilP)))) (by decide +kernel)
private lemma c235 : Nat.Prime 2685217 :=
  certify 5 22 [(2,5),(3,1),(83,1),(337,1)] (consP c0 (consP c1 (consP c38 (consP c140 nilP)))) (by decide +kernel)
private lemma c236 : Nat.Prime 919 := by norm_num
private lemma c237 : Nat.Prime 20219 :=
  certify 2 15 [(2,1),(11,1),(919,1)] (consP c0 (consP c4 (consP c236 nilP))) (by decide +kernel)
private lemma c238 : Nat.Prime 5823073 :=
  certify 5 23 [(2,5),(3,2),(20219,1)] (consP c0 (consP c1 (consP c237 nilP))) (by decide +kernel)
private lemma c239 : Nat.Prime 128107607 :=
  certify 10 27 [(2,1),(11,1),(5823073,1)] (consP c0 (consP c4 (consP c238 nilP))) (by decide +kernel)
private lemma c240 : Nat.Prime 605434234496465441 :=
  certify 3 60 [(2,5),(5,1),(11,1),(2685217,1),(128107607,1)] (consP c0 (consP c2 (consP c4 (consP c235 (consP c239 nilP))))) (by decide +kernel)
private lemma c241 : Nat.Prime 619 := by norm_num
private lemma c242 : Nat.Prime 97 := by norm_num
private lemma c243 : Nat.Prime 1553 :=
  certify 3 11 [(2,4),(97,1)] (consP c0 (consP c242 nilP)) (by decide +kernel)
private lemma c244 : Nat.Prime 1861 :=
  certify 2 11 [(2,2),(3,1),(5,1),(31,1)] (consP c0 (consP c1 (consP c2 (consP c172 nilP)))) (by decide +kernel)
private lemma c245 : Nat.Prime 163 := by norm_num
private lemma c246 : Nat.Prime 3168721 :=
  certify 7 22 [(2,4),(3,5),(5,1),(163,1)] (consP c0 (consP c1 (consP c2 (consP c245 nilP)))) (by decide +kernel)
private lemma c247 : Nat.Prime 623569931094414371 :=
  certify 6 60 [(2,1),(5,1),(11,1),(619,1),(1553,1),(1861,1),(3168721,1)] (consP c0 (consP c2 (consP c4 (consP c241 (consP c243 (consP c244 (consP c246 nilP))))))) (by decide +kernel)
private lemma c248 : Nat.Prime 53 := by norm_num
private lemma c249 : Nat.Prime 4931 :=
  certify 6 13 [(2,1),(5,1),(17,1),(29,1)] (consP c0 (consP c2 (consP c11 (consP c33 nilP)))) (by decide +kernel)
private lemma c250 : Nat.Prime 229 := by norm_num
private lemma c251 : Nat.Prime 3271 :=
  certify 3 12 [(2,1),(3,1),(5,1),(109,1)] (consP c0 (consP c1 (consP c2 (consP c19 nilP)))) (by decide +kernel)
private lemma c252 : Nat.Prime 2232195821 :=
  certify 2 32 [(2,2),(5,1),(149,1),(229,1),(3271,1)] (consP c0 (consP c2 (consP c58 (consP c250 (consP c251 nilP))))) (by decide +kernel)
private lemma c253 : Nat.Prime 641705627692363301 :=
  certify 2 60 [(2,2),(5,2),(11,1),(53,1),(4931,1),(2232195821,1)] (consP c0 (consP c2 (consP c4 (consP c248 (consP c249 (consP c252 nilP)))))) (by decide +kernel)
private lemma c254 : Nat.Prime 1723 :=
  certify 3 11 [(2,1),(3,1),(7,1),(41,1)] (consP c0 (consP c1 (consP c16 (consP c27 nilP)))) (by decide +kernel)
private lemma c255 : Nat.Prime 71 := by norm_num
private lemma c256 : Nat.Prime 455537 :=
  certify 3 19 [(2,4),(71,1),(401,1)] (consP c0 (consP c255 (consP c3 nilP))) (by decide +kernel)
private lemma c257 : Nat.Prime 7237 :=
  certify 2 13 [(2,2),(3,3),(67,1)] (consP c0 (consP c1 (consP c68 nilP))) (by decide +kernel)
private lemma c258 : Nat.Prime 28949 :=
  certify 2 15 [(2,2),(7237,1)] (consP c0 (consP c257 nilP)) (by decide +kernel)
private lemma c259 : Nat.Prime 1273757 :=
  certify 2 21 [(2,2),(11,1),(28949,1)] (consP c0 (consP c4 (consP c258 nilP))) (by decide +kernel)
private lemma c260 : Nat.Prime 7642543 :=
  certify 3 23 [(2,1),(3,1),(1273757,1)] (consP c0 (consP c1 (consP c259 nilP))) (by decide +kernel)
private lemma c261 : Nat.Prime 659841324290312231 :=
  certify 7 60 [(2,1),(5,1),(11,1),(1723,1),(455537,1),(7642543,1)] (consP c0 (consP c2 (consP c4 (consP c254 (consP c256 (consP c260 nilP)))))) (by decide +kernel)
private lemma c262 : Nat.Prime 7919 :=
  certify 7 13 [(2,1),(37,1),(107,1)] (consP c0 (consP c62 (consP c32 nilP))) (by decide +kernel)
private lemma c263 : Nat.Prime 168851 :=
  certify 6 18 [(2,1),(5,2),(11,1),(307,1)] (consP c0 (consP c2 (consP c4 (consP c28 nilP)))) (by decide +kernel)
private lemma c264 : Nat.Prime 3039319 :=
  certify 15 22 [(2,1),(3,2),(168851,1)] (consP c0 (consP c1 (consP c263 nilP))) (by decide +kernel)
private lemma c265 : Nat.Prime 194577202381 :=
  certify 2 38 [(2,2),(3,1),(5,1),(11,1),(97,1),(3039319,1)] (consP c0 (consP c1 (consP c2 (consP c4 (consP c242 (consP c264 nilP)))))) (by decide +kernel)
private lemma c266 : Nat.Prime 677977020888261161 :=
  certify 6 60 [(2,3),(5,1),(11,1),(7919,1),(194577202381,1)] (consP c0 (consP c2 (consP c4 (consP c262 (consP c265 nilP))))) (by decide +kernel)
private lemma c267 : Nat.Prime 421 := by norm_num
private lemma c268 : Nat.Prime 211 := by norm_num
private lemma c269 : Nat.Prime 43889 :=
  certify 3 16 [(2,4),(13,1),(211,1)] (consP c0 (consP c10 (consP c268 nilP))) (by decide +kernel)
private lemma c270 : Nat.Prime 375127 :=
  certify 6 19 [(2,1),(3,1),(103,1),(607,1)] (consP c0 (consP c1 (consP c74 (consP c158 nilP)))) (by decide +kernel)
private lemma c271 : Nat.Prime 696112717486210091 :=
  certify 2 60 [(2,1),(5,1),(11,2),(83,1),(421,1),(43889,1),(375127,1)] (consP c0 (consP c2 (consP c4 (consP c38 (consP c267 (consP c269 (consP c270 nilP))))))) (by decide +kernel)

lemma ap19 : ∀ i : Fin 19, Nat.Prime (8297644387 + i.val * 4180566390) := by
  intro i
  fin_cases i
  · exact c9
  · exact c14
  · exact c18
  · exact c26
  · exact c31
  · exact c36
  · exact c41
  · exact c46
  · exact c52
  · exact c57
  · exact c61
  · exact c66
  · exact c71
  · exact c76
  · exact c81
  · exact c86
  · exact c90
  · exact c94
  · exact c100

lemma ap27 : ∀ i : Fin 27, Nat.Prime (224584605939537911 + i.val * 18135696597948930) := by
  intro i
  fin_cases i
  · exact c106
  · exact c113
  · exact c120
  · exact c124
  · exact c130
  · exact c137
  · exact c143
  · exact c150
  · exact c156
  · exact c164
  · exact c171
  · exact c178
  · exact c186
  · exact c192
  · exact c197
  · exact c201
  · exact c208
  · exact c214
  · exact c220
  · exact c226
  · exact c234
  · exact c240
  · exact c247
  · exact c253
  · exact c261
  · exact c266
  · exact c271

open OMA.R_oeis_a005115_R1 hiding H1 H2 main

/-- One bounded progression supplies a whole interval of lengths. -/
theorem truncate {a d m r n : ℕ} (hd : 0 < d) (hb : a + (m-1)*d ≤ r.factorial+1)
    (hp : ∀ i : Fin m, (a + i.val*d).Prime) (hr : r ≤ n) (hm : n ≤ m) :
    ∃ b t : ℕ, 0 < t ∧ b + (n-1)*t ≤ n.factorial+1 ∧
      ∀ i : Fin n, (b+i.val*t).Prime := by
  refine ⟨a,d,hd,?_,ap_of_longer hm hp⟩
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.sub_le_sub_right hm 1)) _).trans
    (hb.trans (Nat.add_le_add_right (Nat.factorial_le hr) _))

theorem H1_holds : H1 := by
  intro n hn hu
  by_cases hs : n ≤ 13
  · exact small_cases hn hs
  by_cases hm : n ≤ 19
  · exact truncate (r := 14) (by decide) (by decide +kernel) ap19 (by omega) hm
  · exact truncate (r := 20) (by decide) (by decide +kernel) ap27 (by omega) hu

/-- Strong induction supplies the even-step half block for free. Round
the required half length up to an even number so that it is composite. -/
theorem bootstrap (hf : H1)
    (ht : H2) (n : ℕ) (hn : 14 ≤ n) (hc : ¬ n.Prime) :
    ∃ a d : ℕ, 0 < d ∧ a + (n-1)*d ≤ n.factorial+1 ∧
      ∀ i : Fin n, (a+i.val*d).Prime := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 27
    · exact hf n (by omega) hs
    let m := 2*((n+3)/4)
    have hm : 14 ≤ m := by unfold m; omega
    have hl : m < n := by unfold m; omega
    have hr : (n+1)/2 ≤ m := by unfold m; omega
    have hmc : ¬ m.Prime := by
      intro hp
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (show 2 ∣ m from ⟨_,rfl⟩)
      omega
    obtain ⟨a,t,hpos,hb,hp⟩ := ih m hl hm hmc
    obtain ⟨d,rfl⟩ := prime_dvd_step_of_prime_ap hpos hp 2 (by omega) Nat.prime_two
    have hub : a + ((n+1)/2-1)*(2*d) < n.factorial+2 := by
      have hle := Nat.mul_le_mul_right (2*d) (Nat.sub_le_sub_right hr 1)
      have hfact := Nat.factorial_le hl.le
      omega
    obtain ⟨b,u,hu,he,ha⟩ := overlap_iff.mp ht n (by omega) hc
      ⟨a,d,by omega,hub,ap_of_longer hr hp⟩
    exact ⟨b,u,hu,by omega,ha⟩

theorem necessity (h : OMA.R_oeis_a005115_R1.H1) : H2 := by
  apply overlap_iff.mpr
  intro n hn hc _
  obtain ⟨a,k,_,hk,_,hb,hp⟩ := h n (by omega) hc
  exact ⟨a,_,Nat.mul_pos hk (OMA.R_oeis_a005115_R1.primorial_pos (n+1)),by omega,hp⟩

theorem main : H1 → H2 → OMA.R_oeis_a005115_R1.H1 := by
  intro hf ht n hn hc
  obtain ⟨a,d,hd,hb,hp⟩ := bootstrap hf ht n hn hc
  have hle := len_le_start_of_prime_ap (by omega) hd hp
  have hpa : a.Prime := by simpa using hp ⟨0,by omega⟩
  have hlt : n < a := lt_of_le_of_ne hle (fun e => hc (e.symm ▸ hpa))
  have cop := coprime_start_primorial (by omega) hd hp
  obtain ⟨k,hk⟩ := primorial_dvd_step hd hp
  have pos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hd)
  rw [primorial_succ_eq_of_not_prime hc]
  refine ⟨a,k,hlt,pos,cop,?_,?_⟩
  · rwa [mul_comm k, ← hk]
  · rwa [mul_comm k, ← hk]

end OMA.R_oeis_a005115_R1_H1_R2
