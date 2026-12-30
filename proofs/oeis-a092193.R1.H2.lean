import OMAReductions.R_oeis_a092193_R1
import Mathlib

namespace OMA.P_oeis_a092193_R1_H2

lemma not_dvd_den_add {p : ℕ} (hp : Nat.Prime p) {a b : ℚ}
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) : ¬ p ∣ (a + b).den := by
  intro h
  have hdvd : p ∣ a.den * b.den := dvd_trans h (Rat.add_den_dvd a b)
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · exact ha h1
  · exact hb h2

lemma not_dvd_den_sub {p : ℕ} (hp : Nat.Prime p) {a b : ℚ}
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) : ¬ p ∣ (a - b).den := by
  rw [sub_eq_add_neg]
  apply not_dvd_den_add hp ha
  simpa using hb

lemma not_dvd_den_sum {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : Nat.Prime p)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, ¬ p ∣ (f i).den) :
    ¬ p ∣ (∑ i ∈ s, f i).den := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hp.not_dvd_one
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact not_dvd_den_add hp (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma inv_natCast_den_dvd (i : ℕ) (hi : i ≠ 0) : ((1 : ℚ) / (i : ℚ)).den ∣ i := by
  set q : ℚ := (1 : ℚ) / (i : ℚ)
  have hq : (q.num : ℚ) / (q.den : ℚ) = 1 / (i : ℚ) := by
    rw [Rat.num_div_den]
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hiq : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hi
  have hmul : (q.num : ℚ) * (i : ℚ) = (q.den : ℚ) := by
    have := congrArg (fun x => x * (q.den : ℚ) * (i : ℚ)) hq
    field_simp at this
    linarith
  have hmulZ : q.num * (i : ℤ) = (q.den : ℤ) := by
    exact_mod_cast hmul
  have hdvd : (q.den : ℤ) ∣ q.num * (i : ℤ) := by
    rw [hmulZ]
  have hdvdN : q.den ∣ q.num.natAbs * i := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_mul] using this
  exact (q.reduced.symm).dvd_of_dvd_mul_left hdvdN

lemma harmonic_split (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    OMA.S_oeis_a092193.harmonic k =
      (1 / (p : ℚ)) * OMA.S_oeis_a092193.harmonic (k / p) +
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => ¬ p ∣ i), (1 : ℚ) / (i : ℚ) := by
  dsimp [OMA.S_oeis_a092193.harmonic]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 k) (fun i => p ∣ i)]
  congr 1
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_nbij (fun j => p * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢
    refine ⟨⟨?_, ?_⟩, dvd_mul_right p j⟩
    · exact le_trans hj.1 (Nat.le_mul_of_pos_left j hp.pos)
    · exact le_trans (Nat.mul_le_mul_left p hj.2) (Nat.mul_div_le k p)
  · intro j1 _ j2 _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi
    rcases hi.2 with ⟨j, rfl⟩
    refine ⟨j, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      omega
    · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith [hi.1.2])
  · intro j _
    push_cast
    ring

end OMA.P_oeis_a092193_R1_H2

open OMA.P_oeis_a092193_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a092193_R1.H2 := by
  intro p hp k _ hdvd
  set Hk := OMA.S_oeis_a092193.harmonic k
  set Hkp := OMA.S_oeis_a092193.harmonic (k / p)
  set R := ∑ i ∈ (Finset.Icc 1 k).filter (fun i => ¬ p ∣ i), (1 : ℚ) / (i : ℚ)
  have hHk_den : ¬ p ∣ Hk.den := by
    intro hden
    have hnum : p ∣ Hk.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using this
    have hgcd : p ∣ Nat.gcd Hk.num.natAbs Hk.den := Nat.dvd_gcd hnum hden
    rw [Hk.reduced.gcd_eq_one] at hgcd
    exact hp.not_dvd_one hgcd
  have hR_den : ¬ p ∣ R.den := by
    apply not_dvd_den_sum hp
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    intro hdiv
    exact hi.2 (dvd_trans hdiv (inv_natCast_den_dvd i (by omega)))
  have hc_den : ¬ p ∣ (Hk - R).den := not_dvd_den_sub hp hHk_den hR_den
  have hsplit : Hk = (1 / (p : ℚ)) * Hkp + R := harmonic_split p hp k
  have hqp : Hkp = (p : ℚ) * (Hk - R) := by
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    field_simp at hsplit ⊢
    linarith
  set c := Hk - R
  have hrat : (Hkp.num : ℚ) / (Hkp.den : ℚ) = (p : ℚ) * ((c.num : ℚ) / (c.den : ℚ)) := by
    rw [Rat.num_div_den, Rat.num_div_den]
    exact hqp
  have hmul : (Hkp.num : ℚ) * (c.den : ℚ) = (p : ℚ) * (c.num : ℚ) * (Hkp.den : ℚ) := by
    have h1 : (Hkp.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Hkp.den_nz
    have h2 : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
    have := congrArg (fun x => x * (Hkp.den : ℚ) * (c.den : ℚ)) hrat
    field_simp at this
    linarith
  have hmulZ : Hkp.num * (c.den : ℤ) = (p : ℤ) * c.num * (Hkp.den : ℤ) := by
    exact_mod_cast hmul
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd_prod : (p : ℤ) ∣ Hkp.num * (c.den : ℤ) := by
    refine ⟨c.num * (Hkp.den : ℤ), ?_⟩
    linarith
  rcases hpZ.dvd_or_dvd hdvd_prod with h1 | h2
  · exact h1
  · exfalso
    exact hc_den (Int.ofNat_dvd.mp h2)
