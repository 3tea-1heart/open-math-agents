import OMAReductions.R_oeis_a352627_R2_H2_R1

/-! Adapted generic norm-parity certificate from accepted sibling proof
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a352627.R2.H1.R1.H1.lean (credit @ordinarybob).
All new finite quartic norm witnesses generated independently. -/

namespace OMA.P_oeis_a352627_R2_H2_R1_H1

open Nat

lemma legendreSym_neg_two_eq_neg_one {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) :
    legendreSym p (-2) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have hmul : legendreSym p (-2) = legendreSym p (-1) * legendreSym p 2 := by
    rw [show (-2 : ℤ) = (-1) * 2 by norm_num, legendreSym.mul]
  rw [hmul, legendreSym.at_neg_one hp2, legendreSym.at_two hp2]
  have hp4 : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := by
    rw [ZMod.natCast_mod]
  have hp8z : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := by
    rw [ZMod.natCast_mod]
  rcases hp8 with h5 | h7
  · have h4 : p % 4 = 1 := by omega
    rw [hp4, h4, hp8z, h5]
    decide
  · have h4 : p % 4 = 3 := by omega
    rw [hp4, h4, hp8z, h7]
    decide

lemma dvd_of_dvd_sq_add_two_mul_sq {p a b : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) (hdvd : p ∣ a ^ 2 + 2 * b ^ 2) :
    p ∣ a ∧ p ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  have hzero : ((a : ZMod p) ^ 2 + 2 * (b : ZMod p) ^ 2) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (a ^ 2 + 2 * b ^ 2) p).mpr hdvd
    push_cast at h
    exact h
  have hpb : p ∣ b := by
    by_contra hnb
    have hb0 : (b : ZMod p) ≠ 0 := by
      intro hb0
      exact hnb ((ZMod.natCast_eq_zero_iff b p).mp hb0)
    have hsq : IsSquare ((-2 : ℤ) : ZMod p) := by
      refine ⟨(a : ZMod p) * (b : ZMod p)⁻¹, ?_⟩
      have h1 : (a : ZMod p) ^ 2 = -2 * (b : ZMod p) ^ 2 := by
        linear_combination hzero
      have h2 : ((a : ZMod p) * (b : ZMod p)⁻¹) * ((a : ZMod p) * (b : ZMod p)⁻¹) =
          (a : ZMod p) ^ 2 * ((b : ZMod p) ^ 2)⁻¹ := by
        ring
      rw [h2, h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hb0), mul_one]
      push_cast
      rfl
    have hleg : legendreSym p (-2) = -1 := legendreSym_neg_two_eq_neg_one hp8
    have hnsq : ¬ IsSquare ((-2 : ℤ) : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hleg
    exact hnsq hsq
  have hpa : p ∣ a := by
    have h2b : p ∣ 2 * b ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpb (by norm_num)) 2
    have ha2 : p ∣ a ^ 2 := (Nat.dvd_add_left h2b).mp hdvd
    exact hp.dvd_of_dvd_pow ha2
  exact ⟨hpa, hpb⟩

lemma even_padicValNat_of_sq_add_two_mul_sq {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) :
    ∀ m a b : ℕ, a ^ 2 + 2 * b ^ 2 = m → Even (padicValNat p m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b hab
    have : Fact p.Prime := ⟨hp⟩
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · by_cases hdvd : p ∣ m
      · have hdv : p ∣ a ^ 2 + 2 * b ^ 2 := hab.symm ▸ hdvd
        obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := dvd_of_dvd_sq_add_two_mul_sq hp hp8 hdv
        set m' := a' ^ 2 + 2 * b' ^ 2
        have hm_eq : m = p ^ 2 * m' := by
          rw [← hab]
          dsimp [m']
          ring
        have hm'0 : m' ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hm_eq
          exact hm0 hm_eq
        have hp1 : 1 < p ^ 2 := by
          have := hp.two_le
          nlinarith
        have hm'_lt : m' < m := by
          rw [hm_eq]
          nlinarith [Nat.pos_of_ne_zero hm'0]
        have hev' : Even (padicValNat p m') := ih m' hm'_lt a' b' rfl
        rw [hm_eq, padicValNat.mul (pow_ne_zero 2 hp.ne_zero) hm'0, padicValNat.prime_pow]
        obtain ⟨r, hr⟩ := hev'
        exact ⟨r + 1, by omega⟩
      · rw [padicValNat.eq_zero_of_not_dvd hdvd]
        exact ⟨0, rfl⟩

def checkFrom : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, (a, b, c, d) :: rest =>
    (a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 == n) && checkFrom (n + 4) rest

lemma checkFrom_getD : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)) (base k : ℕ),
    k < l.length → checkFrom base l = true →
    let w := l.getD k (0, 0, 0, 0)
    w.1 ^ 2 + 2 * w.2.1 ^ 2 + w.2.2.1 ^ 4 + 4 * w.2.2.2 ^ 4 + w.2.2.1 ^ 2 * w.2.2.2 ^ 2 =
      base + 4 * k
  | [], _, _, hlt, _ => by simp at hlt
  | (a, b, c, d) :: rest, base, 0, _, h => by
    simp only [checkFrom, Bool.and_eq_true, beq_iff_eq] at h
    simpa using h.1
  | _ :: rest, base, k + 1, hlt, h => by
    simp only [checkFrom, Bool.and_eq_true] at h
    have ih := checkFrom_getD rest (base + 4) k (by simpa using hlt) h.2
    simpa [List.getD, show base + 4 + 4 * k = base + 4 * (k + 1) by omega] using ih

def w0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1000, 1, 0, 0),
  (1000, 1, 0, 1),
  (954, 212, 1, 1),
  (1000, 2, 1, 1),
  (1000, 3, 0, 0),
  (570, 581, 0, 0),
  (570, 581, 0, 1),
  (284, 678, 1, 1),
  (625, 552, 1, 0),
  (846, 377, 0, 2),
  (721, 490, 1, 0),
  (465, 626, 1, 2),
  (1000, 5, 0, 0),
  (998, 45, 0, 0),
  (998, 45, 0, 1),
  (985, 122, 1, 2),
  (1000, 1, 0, 2),
  (998, 45, 2, 0),
  (970, 172, 1, 1),
  (1000, 6, 1, 1),
  (108, 703, 0, 0),
  (108, 703, 0, 1),
  (983, 130, 1, 0),
  (1000, 0, 3, 1),
  (1000, 7, 0, 0)
]
theorem check_w0 : checkFrom 1000002 w0 = true := by decide +kernel
theorem len_w0 : w0.length = 25 := by decide +kernel

def w1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1000, 7, 0, 1),
  (990, 100, 1, 1),
  (721, 490, 1, 2),
  (536, 597, 0, 0),
  (536, 597, 0, 1),
  (57, 706, 1, 0),
  (1000, 4, 3, 1),
  (536, 597, 2, 0),
  (966, 183, 0, 0),
  (966, 183, 0, 1),
  (192, 694, 1, 1),
  (108, 703, 0, 2),
  (670, 525, 0, 0),
  (670, 525, 0, 1),
  (983, 130, 1, 2),
  (1000, 9, 0, 0),
  (654, 535, 0, 0),
  (654, 535, 0, 1),
  (670, 525, 2, 1),
  (536, 597, 0, 2),
  (958, 203, 0, 0),
  (958, 203, 0, 1),
  (57, 706, 1, 2),
  (639, 544, 1, 0),
  (746, 471, 0, 0)
]
theorem check_w1 : checkFrom 1000102 w1 = true := by decide +kernel
theorem len_w1 : w1.length = 25 := by decide +kernel

def w2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (746, 471, 0, 1),
  (1000, 10, 1, 1),
  (994, 78, 1, 1),
  (894, 317, 0, 0),
  (894, 317, 0, 1),
  (746, 471, 2, 1),
  (132, 701, 0, 0),
  (132, 701, 0, 1),
  (254, 684, 1, 1),
  (894, 317, 2, 1),
  (1000, 11, 0, 0),
  (1000, 11, 0, 1),
  (121, 702, 1, 0),
  (856, 364, 1, 5),
  (907, 298, 1, 0),
  (746, 471, 0, 2),
  (962, 193, 0, 3),
  (992, 90, 1, 1),
  (756, 463, 0, 0),
  (756, 463, 0, 1),
  (997, 56, 1, 0),
  (580, 576, 1, 3),
  (783, 440, 1, 0),
  (562, 585, 0, 0),
  (562, 585, 0, 1)
]
theorem check_w2 : checkFrom 1000202 w2 = true := by decide +kernel
theorem len_w2 : w2.length = 25 := by decide +kernel

lemma exists_of_eq {n a b c d : ℕ}
    (heq : a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n) :
    ∃ c d : ℕ, c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 ≤ n ∧
      (∀ p ∈ (n - (c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2)).primeFactors,
        p % 8 = 5 ∨ p % 8 = 7 →
        Even (padicValNat p (n - (c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2)))) := by
  refine ⟨c, d, by omega, fun p hp_mem hp8 => ?_⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hsub : n - (c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2) = a ^ 2 + 2 * b ^ 2 := by omega
  rw [hsub]
  exact even_padicValNat_of_sq_add_two_mul_sq hp hp8 (a ^ 2 + 2 * b ^ 2) a b rfl

theorem h1_proof : OMA.R_oeis_a352627_R2_H2_R1.H1 := by
  intro n hlo hhi hmod _ _
  set k := (n - 1000002) / 4
  have hk : k < 75 := by omega
  by_cases h0 : k < 25
  · have h := checkFrom_getD w0 1000002 k (by rw [len_w0]; exact h0) check_w0
    exact exists_of_eq (by rw [h]; omega)
  · by_cases h1 : k < 50
    · have h := checkFrom_getD w1 1000102 (k - 25) (by rw [len_w1]; omega) check_w1
      exact exists_of_eq (by rw [h]; omega)
    · have h := checkFrom_getD w2 1000202 (k - 50) (by rw [len_w2]; omega) check_w2
      exact exists_of_eq (by rw [h]; omega)

end OMA.P_oeis_a352627_R2_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a352627_R2_H2_R1.H1 :=
  OMA.P_oeis_a352627_R2_H2_R1_H1.h1_proof
