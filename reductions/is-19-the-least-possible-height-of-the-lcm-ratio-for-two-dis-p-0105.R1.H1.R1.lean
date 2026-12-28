import OMAReductions.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1_H1_R1

open OMA.S_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105
open OMA.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1 (L_pos)

private theorem defect_mem (t : ℕ) :
    (let defect (t : ℕ) : ℕ :=
      ((if t % 2 = 0 then 2 else if t % 4 = 1 then 4 else 8) : ℕ) *
        (if t % 3 = 0 then 1 else 3)
    defect t ∈ ({2, 4, 6, 8, 12, 24} : Finset ℕ)) := by
  dsimp only
  split <;> split <;> (try split) <;> decide

private theorem small_term (x : ℕ) (hx : 0 < x) (hlt : x ≤ 18)
    (hp : ∀ p : ℕ, p.Prime → 7 ≤ p → ¬ p ∣ x) : x ∈ ({1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18} : Finset ℕ) := by
  interval_cases x <;>
    first
    | decide
    | exact False.elim (hp 7 (by decide) (by decide) (by decide))
    | exact False.elim (hp 11 (by decide) (by decide) (by decide))
    | exact False.elim (hp 13 (by decide) (by decide) (by decide))
    | exact False.elim (hp 17 (by decide) (by decide) (by decide))

private theorem product_mono : StrictMono (fun t : ℕ => (t + 1) * (t + 2) * (t + 3) * (t + 4) * (t + 5)) := by
  intro x y hxy
  dsimp only
  gcongr

private theorem product_ne_scaled (n m : ℕ) :
    (let P (t : ℕ) : ℕ := (t + 1) * (t + 2) * (t + 3) * (t + 4) * (t + 5)
    P m ≠ 32 * P n) := by
  let P (t : ℕ) : ℕ := (t + 1) * (t + 2) * (t + 3) * (t + 4) * (t + 5)
  change P m ≠ 32 * P n
  have hlo : P (2 * n + 2) < 32 * P n := by
    have h : P (2 * n + 2) + 20 * (n + 3) * (n + 2) * (4 * n^2 + 18 * n + 11) =
        32 * P n := by unfold P; ring
    have hpos : 0 < 20 * (n + 3) * (n + 2) * (4 * n^2 + 18 * n + 11) := by positivity
    omega
  have hhi : 32 * P n < P (2 * n + 3) := by
    have h : 32 * P n + (120 * n^3 + 1080 * n^2 + 3120 * n + 2880) =
        P (2 * n + 3) := by unfold P; ring
    omega
  have hmono : StrictMono P := product_mono
  intro he
  by_cases hm : m ≤ 2 * n + 2
  · rw [← he] at hlo
    exact (not_lt_of_ge (hmono.monotone hm)) hlo
  · rw [← he] at hhi
    exact (not_lt_of_ge (hmono.monotone (show 2 * n + 3 ≤ m by omega))) hhi

private theorem no_large_factors {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (hc : a.Coprime b) (he : b * x = a * y)
    (hp : ∀ p : ℕ, p.Prime → 7 ≤ p → x.factorization p = y.factorization p) :
    (∀ p : ℕ, p.Prime → 7 ≤ p → ¬ p ∣ a) ∧
    (∀ p : ℕ, p.Prime → 7 ≤ p → ¬ p ∣ b) := by
  have eqf (p : ℕ) (prime : p.Prime) (large : 7 ≤ p) :
      a.factorization p = b.factorization p := by
    have h := DFunLike.congr_fun
      (congrArg Nat.factorization he) p
    rw [Nat.factorization_mul hb.ne' hx.ne', Nat.factorization_mul ha.ne' hy.ne',
      Finsupp.add_apply, Finsupp.add_apply, hp p prime large] at h
    omega
  have exclude (p : ℕ) (prime : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b) : False := by
    have hgcd := Nat.dvd_gcd hpa hpb
    rw [hc.gcd_eq_one] at hgcd
    exact prime.ne_one (Nat.dvd_one.mp hgcd)
  constructor
  · intro p hpp hlarge hpa
    apply exclude p hpp hpa
    have hpos := hpp.factorization_pos_of_dvd ha.ne' hpa
    rw [eqf p hpp hlarge] at hpos
    exact Nat.dvd_of_factorization_pos hpos.ne'
  · intro p hpp hlarge hpb
    apply exclude p hpp _ hpb
    have hpos := hpp.factorization_pos_of_dvd hb.ne' hpb
    rw [← eqf p hpp hlarge] at hpos
    exact Nat.dvd_of_factorization_pos hpos.ne'

def H1 : Prop :=
  let P (t : ℕ) : ℕ := (t + 1) * (t + 2) * (t + 3) * (t + 4) * (t + 5)
  let defect (t : ℕ) : ℕ :=
    ((if t % 2 = 0 then 2 else if t % 4 = 1 then 4 else 8) : ℕ) *
      (if t % 3 = 0 then 1 else 3)
  ∀ t : ℕ, L t * defect t = P t

-- This step concerns 93 fixed quintic equations. It has no LCM or prime factor conditions.
-- The exceptional product match can be checked directly against the original height.
def H2 : Prop :=
  let P (t : ℕ) : ℕ := (t + 1) * (t + 2) * (t + 3) * (t + 4) * (t + 5)
  let terms : Finset ℕ := {1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18}
  let defects : Finset ℕ := {2, 4, 6, 8, 12, 24}
  ∀ n m a b dn dm : ℕ, 1 ≤ n → n + 5 ≤ m →
    a ∈ terms → b ∈ terms → a.Coprime b → dn ∈ defects → dm ∈ defects →
    a * dm ≠ 32 * (b * dn) →
    (b * dn) * P m = (a * dm) * P n →
    n = 11 ∧ m = 23

theorem main : H1 → H2 → OMA.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1.H1 := by
  intro hdef harith n m hn hm hp
  let P (t : ℕ) : ℕ := (t + 1) * (t + 2) * (t + 3) * (t + 4) * (t + 5)
  let defect (t : ℕ) : ℕ :=
    ((if t % 2 = 0 then 2 else if t % 4 = 1 then 4 else 8) : ℕ) *
      (if t % 3 = 0 then 1 else 3)
  change ∀ t, L t * defect t = P t at hdef
  have hln := L_pos n
  have hlm := L_pos m
  let q : ℚ := (L m : ℚ) / (L n : ℚ)
  let a := q.num.natAbs
  let b := q.den
  have hq : 0 < q := div_pos (by exact_mod_cast hlm) (by exact_mod_cast hln)
  have hnum : (a : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le
  have ha : 0 < a := by have := Rat.num_pos.mpr hq; omega
  have hb : 0 < b := q.den_pos
  have hcop : a.Coprime b := q.reduced
  have hnumQ : (a : ℚ) = (q.num : ℚ) := by exact_mod_cast hnum
  have hratio : (a : ℚ) / (b : ℚ) = (L m : ℚ) / (L n : ℚ) := by
    rw [hnumQ, Rat.num_div_den]
  have cross : b * L m = a * L n := by
    have h := (div_eq_div_iff (show (b : ℚ) ≠ 0 by exact_mod_cast hb.ne')
      (show (L n : ℚ) ≠ 0 by exact_mod_cast hln.ne')).mp hratio
    rw [mul_comm (L m : ℚ) (b : ℚ)] at h
    exact_mod_cast h.symm
  by_contra h
  change ¬ 19 ≤ max a b at h
  obtain ⟨hna, hnb⟩ := no_large_factors ha hb hlm hln hcop cross hp
  have ham := small_term a ha (by omega) hna
  have hbm := small_term b hb (by omega) hnb
  have hd : 0 < defect n := by unfold defect; split <;> split <;> (try split) <;> decide
  have eqP : (b * defect n) * P m = (a * defect m) * P n := by
    calc
      _ = (b * L m) * (defect n * defect m) := by rw [← hdef m]; ac_rfl
      _ = (a * L n) * (defect n * defect m) := by rw [cross]
      _ = _ := by rw [← hdef n]; ac_rfl
  have ne32 : a * defect m ≠ 32 * (b * defect n) := by
    intro he
    have hscaled : (b * defect n) * P m = (b * defect n) * (32 * P n) := by
      rw [eqP, he]
      ac_rfl
    exact product_ne_scaled n m (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hb hd) hscaled)
  obtain ⟨rfl, rfl⟩ := harith n m a b (defect n) (defect m) hn hm ham hbm hcop
    (defect_mem n) (defect_mem m) ne32 eqP
  apply h
  change 19 ≤ height ((L 23 : ℚ) / (L 11 : ℚ))
  decide +kernel

end OMA.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1_H1_R1
