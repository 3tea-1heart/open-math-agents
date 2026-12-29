import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace RayMod

/-- A divisor of q^(2a) - 1 of size at least q^a forces the full period. -/
private theorem full_period {q m a k : ℕ} (hq : 1 < q) (ha : 0 < a)
    (hm : q ^ a ≤ m) (hM : m ∣ q ^ (a * 2) - 1) (hk : q ^ k ≡ 1 [MOD m]) :
    a * 2 ∣ k := by
  let d := Nat.gcd (a * 2) k
  have hd : d ∣ a * 2 := Nat.gcd_dvd_left _ _
  have hdk : d ∣ k := Nat.gcd_dvd_right _ _
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left k (by omega : 0 < a * 2)
  have hdv : m ∣ q ^ d - 1 := by
    have h := Nat.dvd_gcd hM hk.symm.dvd'
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at h
    exact h
  have had : a < d := by
    by_contra! h
    have hpow := (Nat.pow_le_pow_iff_right hq).mpr h
    have hpos := Nat.sub_pos_of_lt (Nat.one_lt_pow hd0.ne' hq)
    have hle := Nat.le_of_dvd hpos hdv
    omega
  obtain ⟨b, hb⟩ := hd
  have hb1 : b = 1 := by
    by_cases hz : b = 0
    · rw [hz, mul_zero] at hb
      omega
    by_contra h
    have hle := Nat.mul_le_mul_left d (show 2 ≤ b by omega)
    omega
  rw [hb1, mul_one] at hb
  rw [hb]
  exact hdk

/-- A modulus avoiding B on which every positive period of q is a multiple of n. -/
theorem large_order (q n B : ℕ) (hq : 1 < q) (hn : 0 < n) (hB : 0 < B) :
    ∃ m : ℕ, 1 < m ∧ m.Coprime B ∧ m.Coprime q ∧
      ∀ k : ℕ, q ^ k ≡ 1 [MOD m] → n ∣ k := by
  let r := 4 * n
  let a := 2 * n
  have hr : 0 < r := by unfold r; omega
  have ha : 0 < a := by unfold a; omega
  have hra : r = a * 2 := by unfold r a; omega
  have har : a + 1 < r := by unfold r a; omega
  let s := Nat.totient (r * B) * r
  have hrB : 0 < r * B := Nat.mul_pos hr hB
  have hrs : r ≤ s := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hrB)
  have hs : 0 < s := hr.trans_le hrs
  have hq0 : 0 < q := by omega
  have hqs : r ≤ q ^ s := hrs.trans (show s < q ^ s from Nat.lt_pow_self hq).le
  let M := ∑ j ∈ Finset.range r, (q ^ s) ^ j
  have hM : M ∣ q ^ (s * r) - 1 := by
    rw [pow_mul, ← geom_sum_mul_of_one_le (Nat.one_le_pow s q hq0)]
    exact dvd_mul_right M _
  have hcop : M.Coprime q := by
    have h : (q ^ (s * r) - 1).Coprime (q ^ (s * r)) :=
      (Nat.coprime_self_sub_left (Nat.one_le_pow (s * r) q hq0)).mpr (Nat.coprime_one_left _)
    exact (h.of_dvd_left hM).of_dvd_right (dvd_pow_self q (Nat.mul_pos hs hr).ne')
  -- Euler's theorem makes each summand congruent to one modulo g.
  let g := Nat.gcd M (r * B)
  have hgM : g ∣ M := Nat.gcd_dvd_left _ _
  have hgB : g ∣ r * B := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_right M hrB
  have hy : q ^ s ≡ 1 [MOD g] := by
    have hqg : q.Coprime g := (hcop.of_dvd_left hgM).symm
    have ht : Nat.totient g ∣ s :=
      (Nat.totient_dvd_of_dvd hgB).trans (dvd_mul_right _ _)
    obtain ⟨i, hi⟩ := ht
    rw [hi, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hqg).pow i
  have hgr : g ∣ r := by
    have h : M ≡ (∑ _j ∈ Finset.range r, (1 : ℕ)) [MOD g] := by
      unfold M
      apply Nat.ModEq.sum
      intro j _
      simpa only [one_pow] using hy.pow j
    have h' : M ≡ r [MOD g] := by simpa using h
    exact Nat.modEq_zero_iff_dvd.mp (h'.symm.trans (Nat.modEq_zero_iff_dvd.mpr hgM))
  -- The gcd removes every factor of B while costing at most a factor r.
  let m := M / g
  have hmB : m.Coprime B := by
    have h : m.Coprime (r * B / g) := Nat.coprime_div_gcd_div_gcd hg
    have hdivB : B ∣ r * B / g :=
      (Nat.dvd_div_iff_mul_dvd hgB).mpr (Nat.mul_dvd_mul hgr (dvd_refl B))
    exact h.of_dvd_right hdivB
  have hsize : q ^ (s * a) ≤ m := by
    apply (Nat.le_div_iff_mul_le hg).mpr
    calc
      q ^ (s * a) * g ≤ (q ^ s) ^ a * q ^ s := by
        rw [pow_mul]
        exact Nat.mul_le_mul_left _ ((Nat.le_of_dvd hr hgr).trans hqs)
      _ = (q ^ s) ^ (a + 1) := (pow_succ _ _).symm
      _ ≤ M := Finset.single_le_sum (f := fun j : ℕ => (q ^ s) ^ j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr har)
  have hdiv : m ∣ M := Nat.div_dvd_of_dvd hgM
  refine ⟨m, (Nat.one_lt_pow (Nat.mul_pos hs ha).ne' hq).trans_le hsize,
    hmB, hcop.of_dvd_left hdiv, ?_⟩
  intro k hk
  have hperiod : s * a * 2 ∣ k := by
    refine full_period hq (Nat.mul_pos hs ha) hsize ?_ hk
    rw [mul_assoc, ← hra]
    exact hdiv.trans hM
  rw [mul_assoc, ← hra] at hperiod
  exact dvd_trans (dvd_mul_of_dvd_right (show n ∣ r from dvd_mul_left n 4) s) hperiod

end RayMod

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  exact RayMod.large_order
