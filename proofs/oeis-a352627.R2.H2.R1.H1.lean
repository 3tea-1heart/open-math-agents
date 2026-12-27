import OMAReductions.R_oeis_a352627_R2_H2_R1

-- Step oeis-a352627.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a352627.R2.H2.R1
-- Credit: @benfavre

namespace OMA.S_oeis_a352627_R2_H2_R1_H1

open Nat

private lemma divisible_coords (p m : ℕ) (hp : p.Prime) (hbad : p % 8 = 5 ∨ p % 8 = 7)
    (a b : ℕ) (he : a ^ 2 + 2 * b ^ 2 = m) (hd : p ∣ m) :
    p ∣ a ∧ p ∣ b := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro h
    subst h
    omega
  have hcast : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hd
  have eqz : ((a : ZMod p) ^ 2 + 2 * (b : ZMod p) ^ 2) = 0 := by
    have h1 := congrArg (fun x : ℕ => (x : ZMod p)) he
    push_cast at h1
    rw [hcast] at h1
    exact h1
  have hzB : (b : ZMod p) = 0 := by
    by_contra hB
    have hf : ((a : ZMod p) / (b : ZMod p)) ^ 2 = -2 := by
      field_simp [hB]
      linear_combination eqz
    have hsq : IsSquare (-2 : ZMod p) :=
      ⟨(a : ZMod p) / (b : ZMod p), by simpa [pow_two] using hf.symm⟩
    have hg := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq
    omega
  have hzA : (a : ZMod p) = 0 := by
    simpa [hzB] using eqz
  exact ⟨(ZMod.natCast_eq_zero_iff a p).mp hzA, (ZMod.natCast_eq_zero_iff b p).mp hzB⟩

private lemma even_val_of_sq_add_two_sq (p : ℕ) (hp : p.Prime) (hbad : p % 8 = 5 ∨ p % 8 = 7) :
    ∀ m : ℕ, (∃ a b : ℕ, a ^ 2 + 2 * b ^ 2 = m) → Even (padicValNat p m) := by
  have : Fact p.Prime := ⟨hp⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hr
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    by_cases hd : p ∣ m
    · obtain ⟨a, b, he⟩ := hr
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := divisible_coords p m hp hbad a b he hd
      let m' := u ^ 2 + 2 * v ^ 2
      have en : m = p ^ 2 * m' := by
        dsimp [m']
        rw [← he, hu, hv]
        ring
      have hm' : 0 < m' := by
        by_contra h
        have hz : m' = 0 := by omega
        rw [hz, mul_zero] at en
        omega
      have hp2 : 2 ≤ p := hp.two_le
      have hpsq : 2 ≤ p ^ 2 := by nlinarith
      have hmul := Nat.mul_le_mul_right m' hpsq
      have hlt : m' < m := by omega
      have hev := ih m' hlt ⟨u, v, rfl⟩
      rw [en, padicValNat.mul (by positivity) hm'.ne', padicValNat.prime_pow]
      exact (by decide : Even 2).add hev
    · rw [padicValNat.eq_zero_of_not_dvd hd]
      simp

private def witnesses : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 0, 1000, 1), (0, 1, 1000, 1), (1, 1, 954, 212), (1, 1, 1000, 2), (0, 0, 1000, 3),
  (0, 0, 570, 581), (0, 1, 570, 581), (1, 1, 284, 678), (1, 0, 625, 552), (0, 2, 846, 377),
  (1, 0, 721, 490), (1, 2, 465, 626), (0, 0, 1000, 5), (0, 0, 998, 45), (0, 1, 998, 45),
  (1, 2, 985, 122), (0, 2, 1000, 1), (0, 4, 998, 39), (0, 5, 486, 617), (1, 1, 1000, 6),
  (0, 0, 108, 703), (0, 1, 108, 703), (0, 3, 478, 621), (2, 5, 954, 209), (0, 0, 1000, 7),
  (0, 1, 1000, 7), (0, 5, 982, 129), (1, 2, 721, 490), (0, 0, 536, 597), (0, 1, 536, 597),
  (0, 3, 946, 229), (3, 1, 1000, 4), (0, 4, 608, 561), (0, 0, 966, 183), (0, 1, 966, 183),
  (1, 1, 192, 694), (0, 2, 108, 703), (0, 0, 670, 525), (0, 1, 670, 525), (1, 2, 983, 130),
  (0, 0, 1000, 9), (0, 0, 654, 535), (0, 1, 654, 535), (1, 6, 959, 194), (0, 2, 536, 597),
  (0, 0, 958, 203), (0, 1, 958, 203), (1, 2, 57, 706), (1, 0, 639, 544), (0, 0, 746, 471),
  (0, 1, 746, 471), (1, 1, 1000, 10), (0, 4, 892, 319), (0, 0, 894, 317), (0, 1, 894, 317),
  (2, 1, 746, 471), (0, 0, 132, 701), (0, 1, 132, 701), (0, 5, 986, 113), (1, 6, 925, 264),
  (0, 0, 1000, 11), (0, 1, 1000, 11), (0, 7, 814, 405), (1, 5, 856, 364), (0, 4, 972, 165),
  (0, 2, 746, 471), (0, 3, 962, 193), (1, 1, 992, 90), (0, 0, 756, 463), (0, 1, 756, 463),
  (0, 3, 574, 579), (1, 3, 580, 576), (0, 2, 132, 701), (0, 0, 562, 585), (0, 1, 562, 585)
]

private def checkRow (m : ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (c, d, a, b) := r
  c ≤ 8 && d ≤ 8 &&
    a * a + 2 * (b * b) + (c * c * c * c + 4 * (d * d * d * d) + c * c * (d * d)) == m

private def checkFrom : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | m, r :: rest => checkRow m r && checkFrom (m + 4) rest

private lemma checkFrom_spec :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (m k : ℕ),
      checkFrom m L = true → k < L.length →
      ∃ c d a b : ℕ, c ≤ 8 ∧ d ≤ 8 ∧
        a ^ 2 + 2 * b ^ 2 + (c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2) = m + 4 * k
  | [], _, _, _, hk => by simp at hk
  | (c, d, a, b) :: rest, m, 0, h, _ => by
    simp only [checkFrom, checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    refine ⟨c, d, a, b, h.1.1.1, h.1.1.2, ?_⟩
    have heq := h.1.2
    nlinarith [sq a, sq b, sq c, sq d]
  | _ :: rest, m, k + 1, h, hk => by
    simp only [checkFrom, Bool.and_eq_true] at h
    have hk' : k < rest.length := by simpa using hk
    obtain ⟨c, d, a, b, hc, hd, heq⟩ := checkFrom_spec rest (m + 4) k h.2 hk'
    exact ⟨c, d, a, b, hc, hd, by omega⟩

private lemma checkWitnesses : checkFrom 1000002 witnesses = true := by decide

private lemma witnesses_length : witnesses.length = 75 := rfl

end OMA.S_oeis_a352627_R2_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a352627_R2_H2_R1.H1 := by
  intro n hgt hle hmod _hfree hbad
  let k := (n - 1000002) / 4
  have hk : k < OMA.S_oeis_a352627_R2_H2_R1_H1.witnesses.length := by
    rw [OMA.S_oeis_a352627_R2_H2_R1_H1.witnesses_length]
    omega
  obtain ⟨c, d, a, b, hc, hd, heq⟩ :=
    OMA.S_oeis_a352627_R2_H2_R1_H1.checkFrom_spec
      OMA.S_oeis_a352627_R2_H2_R1_H1.witnesses 1000002 k
      OMA.S_oeis_a352627_R2_H2_R1_H1.checkWitnesses hk
  have hn : 1000002 + 4 * k = n := by omega
  obtain ⟨p, hp, hpmod, hodd⟩ := hbad c d hc hd
  have hab : a ^ 2 + 2 * b ^ 2 = n - (c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2) := by omega
  exact False.elim (hodd (OMA.S_oeis_a352627_R2_H2_R1_H1.even_val_of_sq_add_two_sq
    p (Nat.prime_of_mem_primeFactors hp) hpmod _ ⟨a, b, hab⟩))
