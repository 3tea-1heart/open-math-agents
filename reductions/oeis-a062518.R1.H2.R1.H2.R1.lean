import OMAReductions.R_oeis_a062518_R1_H2_R1

/-!
The A062518 tail via two quadratic digit statistics.

The 62 relevant bases reduce to 52 by taking powers. A complete suffix
suffices, and for every base its last 100 places repeat on progressions
after exponent 100. We certify two common phases below.

For powers missed by the suffix test, the open inputs concern the five
pairs (d, d+5). The first controls their totals, the second their internal
imbalances. Neither estimates individual digit frequencies directly.
-/

namespace OMA.R_oeis_a062518_R1_H2_R1_H2_R1
open OMA.S_oeis_a062518 Finset

/-- Squared deviations of the five residue counts from one fifth of the length. -/
def H1 : Prop :=
  ∀ b ∈ ([2, 3, 5, 6, 7, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 26, 28,
    29, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52,
    53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 65, 66, 67, 68, 69] : List ℕ),
  ∀ e : ℕ, 1000 < e → ¬ Pandigital (b^e % 10^100) →
    let L := Nat.digits 10 (b^e)
    4 * (∑ d ∈ range 5, (Nat.dist (5 * (L.count d + L.count (d+5))) L.length)^2)
      ≤ L.length^2

/-- Sum of squared differences within the same five pairs. -/
def H2 : Prop :=
  ∀ b ∈ ([2, 3, 5, 6, 7, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 26, 28,
    29, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52,
    53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 65, 66, 67, 68, 69] : List ℕ),
  ∀ e : ℕ, 1000 < e → ¬ Pandigital (b^e % 10^100) →
    let L := Nat.digits 10 (b^e)
    100 * (∑ d ∈ range 5, (Nat.dist (L.count d) (L.count (d+5)))^2)
      < L.length^2

lemma all_digits {n : ℕ} (cover : ∀ d < 10, d ∈ Nat.digits 10 n) : Pandigital n := by
  unfold Pandigital
  ext d
  rw [List.mem_toFinset, mem_range]
  exact ⟨Nat.digits_lt_base (by decide), cover d⟩

lemma suffix_mem (n k d : ℕ) (hd : d ∈ Nat.digits 10 (n % 10^k)) :
    d ∈ Nat.digits 10 n := by
  induction k generalizing n with
  | zero => simp [Nat.mod_one] at hd
  | succ k ih =>
    have nz : n % 10^(k+1) ≠ 0 := by intro e; simp [e] at hd
    have ne : n ≠ 0 := by intro e; simp [e] at nz
    rw [Nat.digits_eq_cons_digits_div (by decide) nz, pow_succ',
      Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, List.mem_cons] at hd
    rw [Nat.digits_eq_cons_digits_div (by decide) ne, List.mem_cons]
    exact hd.imp_right (ih _)

lemma from_suffix {n k : ℕ} (hp : Pandigital (n % 10^k)) : Pandigital n := by
  apply all_digits
  intro d hd
  apply suffix_mem _ k
  rw [← List.mem_toFinset, show (Nat.digits 10 (n % 10^k)).toFinset = _ from hp]
  exact mem_range.mpr hd

lemma component {b p e t k : ℕ} (hp : p.Prime) (he : k ≤ e)
    (per : (p^k).totient ∣ t) : b^(e+t) ≡ b^e [MOD p^k] := by
  by_cases dv : p ∣ b
  · have dd : p^k ∣ b^k := pow_dvd_pow_of_dvd dv _
    exact (Nat.modEq_zero_iff_dvd.mpr (dd.trans (Nat.pow_dvd_pow _ (by omega : k ≤ e+t)))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dd.trans (Nat.pow_dvd_pow _ he))).symm
  · have cp := (hp.coprime_iff_not_dvd.mpr dv).symm
    obtain ⟨j, rfl⟩ := per
    rw [pow_add, pow_mul]
    simpa using ((Nat.ModEq.pow_totient (cp.pow_right k)).pow j).mul_left (b^e)

/-- Universal suffix period, without assuming the base is a unit. -/
lemma periodic (b e j k : ℕ) (hk : 0 < k) (he : k ≤ e) :
    b^(e+4*10^k*j) % 10^k = b^e % 10^k := by
  have per (p : ℕ) (hp : p.Prime) (dv : p ∣ 10) (d4 : p-1 ∣ 4) :
      b^(e+4*10^k*j) ≡ b^e [MOD p^k] := by
    apply component hp he
    apply dvd_mul_of_dvd_left
    rw [Nat.totient_prime_pow hp hk, mul_comm]
    exact Nat.mul_dvd_mul d4 ((Nat.pow_dvd_pow p (Nat.sub_le k 1)).trans
      (pow_dvd_pow_of_dvd dv _))
  have h := (Nat.modEq_and_modEq_iff_modEq_mul
    ((by decide : Nat.Coprime 2 5).pow k k)).mp
    ⟨per 2 (by decide) (by decide) (by decide), per 5 (by decide) (by decide) (by decide)⟩
  rw [← mul_pow] at h
  exact h

lemma lift_suffix {b e k : ℕ} (hk : 0 < k) (he : k ≤ e)
    (phase : Pandigital (b^e % 10^k)) (j : ℕ) :
    Pandigital (b^(e+4*10^k*j)) := by
  apply from_suffix (k := k)
  rwa [periodic b e j k hk he]

lemma place (i n : ℕ) (h : 10^i ≤ n) : n / 10^i % 10 ∈ Nat.digits 10 n := by
  have ne : n ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 10^i) h).ne'
  induction i generalizing n with
  | zero =>
    rw [Nat.digits_eq_cons_digits_div (by decide) ne]
    simp
  | succ i ih =>
    rw [pow_succ'] at h ⊢
    have q : 10^i ≤ n / 10 := (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [mul_comm])
    rw [← Nat.div_div_eq_div_mul, Nat.digits_eq_cons_digits_div (by decide) ne]
    exact List.mem_cons_of_mem _ (ih _ q ((lt_of_lt_of_le (by positivity : 0 < 10^i) q).ne'))

/-- Both initial phases have all ten digits within the 100-digit suffix.
The lower bound at each position prevents counting artificial padding. -/
lemma phase_certificate :
    data.all (fun q => decide (q.1 % 10 = 0) ||
      [1001,1043].all (fun e =>
        let v := q.1 ^ (e : ℕ) % 10^100
        (List.range 10).all (fun d => (List.range 64).any (fun i =>
          decide (10^i ≤ v ∧ v / 10^i % 10 = d))))) = true := by
  decide +kernel

lemma phases (q : ℕ × ℕ) (hq : q ∈ data) (nd : q.1 % 10 ≠ 0)
    (e j : ℕ) (he : e ∈ [1001,1043]) : Pandigital (q.1 ^ (e+4*10^100*j)) := by
  have lo : 100 ≤ e := by simp at he; omega
  apply from_suffix (k := 100)
  rw [periodic q.1 e j 100 (by decide) lo]
  apply all_digits
  intro d hd
  have cert := List.all_eq_true.mp phase_certificate q hq
  rw [Bool.or_eq_true, decide_eq_true_eq] at cert
  have step := List.all_eq_true.mp (cert.resolve_left nd) e he
  obtain ⟨i, _, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp step d (List.mem_range.mpr hd))
  obtain ⟨ge, rfl⟩ := of_decide_eq_true h
  exact place i _ ge

lemma primitive :
    ∀ q ∈ data, q.1 % 10 ≠ 0 →
      ∃ b ∈ ([2, 3, 5, 6, 7, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 26, 28,
    29, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52,
    53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 65, 66, 67, 68, 69] : List ℕ), ∃ a ∈ [1,2,3,4,5,6], q.1 = b^(a : ℕ) := by
  decide +kernel

lemma both {a b n : ℕ}
    (pair : 4 * (Nat.dist (5 * (a + b)) n)^2 ≤ n^2)
    (gap : 100 * (Nat.dist a b)^2 < n^2) :
    0 < a ∧ 0 < b := by
  have one : 2 * Nat.dist (5 * (a+b)) n ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact pair
  have two : 10 * Nat.dist a b < n := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact gap
  unfold Nat.dist at one two
  omega

/-- The frequency argument works for every finite decimal word, independently
of how it was generated. -/
lemma cover (L : List ℕ)
    (pair : 4 * (∑ d ∈ range 5, (Nat.dist (5 * (L.count d + L.count (d+5))) L.length)^2)
      ≤ L.length^2)
    (gap : 100 * (∑ d ∈ range 5, (Nat.dist (L.count d) (L.count (d+5)))^2)
      < L.length^2) :
    ∀ d < 10, d ∈ L := by
  have paired (d : ℕ) (hd : d < 5) : d ∈ L ∧ d+5 ∈ L := by
    have h := mem_range.mpr hd
    rw [← List.count_pos_iff, ← List.count_pos_iff]
    apply both (n := L.length)
    · exact le_trans (Nat.mul_le_mul_left 4 (single_le_sum (f := fun j => (Nat.dist (5 * (L.count j + L.count (j+5))) L.length)^2)
        (fun _ _ => Nat.zero_le _) h)) pair
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left 100 (single_le_sum (f := fun j => (Nat.dist (L.count j) (L.count (j+5)))^2)
        (fun _ _ => Nat.zero_le _) h)) gap
  intro d hd
  by_cases small : d < 5
  · exact (paired d small).1
  · have := (paired (d-5) (by omega)).2
    rwa [Nat.sub_add_cancel (by omega : 5 ≤ d)] at this

theorem main : H1 → H2 → OMA.R_oeis_a062518_R1_H2_R1.H2 := by
  intro totals gaps q hq nd e he
  obtain ⟨b, hb, a, ha, eq⟩ := primitive q hq nd
  rw [eq, ← pow_mul]
  have ap : 0 < a := by simp at ha; omega
  have big : 1000 < a*e := he.trans_le (Nat.le_mul_of_pos_left _ ap)
  by_cases quick : Pandigital (b^(a*e) % 10^100)
  · exact from_suffix quick
  · apply all_digits
    exact cover _ (totals b hb (a*e) big quick) (gaps b hb (a*e) big quick)

end OMA.R_oeis_a062518_R1_H2_R1_H2_R1
