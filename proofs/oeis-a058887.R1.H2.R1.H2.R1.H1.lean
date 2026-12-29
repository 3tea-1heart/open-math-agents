import OMAReductions.R_oeis_a058887_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a058887.R1.H2.R1.H2.R1.H1
-- Credit: @SultanovIlnur
-- Every prime 37 ≤ p < 512 with p % 3 = 2 has an odd k ≥ 9 (found by search; the largest is
-- k = 6393 for p = 383) with 3^(p·2^(k-1)) ≡ -1 (mod p·2^k+1). The kernel checks each witness by
-- k-1 modular squarings of 3^p. Composite p in the window have a factor of at most 22.

namespace OMA.AuxA058887

/-- `x` squared `n` times modulo `m`; the match forces each intermediate value. -/
def sq (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % m
  | n + 1, x =>
    match x ^ 2 % m with
    | 0 => sq m n 0
    | y + 1 => sq m n (y + 1)

theorem sq_eq (m : ℕ) : ∀ n x, sq m n x = x ^ (2 ^ n) % m := by
  intro n
  induction n with
  | zero => intro x; simp [sq]
  | succ n ih =>
    intro x
    have h : sq m (n + 1) x = sq m n (x ^ 2 % m) := by
      rw [sq]
      generalize x ^ 2 % m = y
      cases y <;> rfl
    rw [h, ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ']

def tbl : List (ℕ × ℕ) := [(41, 11), (47, 583), (53, 17), (59, 11), (71, 9), (83, 157), (89, 9), (101, 9), (107, 23), (113, 13), (131, 9), (137, 27), (149, 9), (167, 103), (173, 13), (179, 11), (191, 15), (197, 15), (227, 11), (233, 9), (239, 17), (251, 11), (257, 279), (263, 29), (269, 15), (281, 9), (293, 181), (311, 9), (317, 11), (347, 15), (353, 21), (359, 9), (383, 6393), (389, 11), (401, 57), (419, 11), (431, 9), (443, 9), (449, 17), (461, 17), (467, 19), (479, 21), (491, 9), (503, 13), (509, 9)]

def W (p : ℕ) : ℕ := (List.lookup p tbl).getD 0

def wit (p k : ℕ) : Bool :=
  9 ≤ k && k % 2 == 1 && sq (p * 2 ^ k + 1) (k - 1) (3 ^ p % (p * 2 ^ k + 1)) == p * 2 ^ k

def fac (p : ℕ) : Bool := (List.range' 2 21).any (fun d => p % d == 0)

def good (p : ℕ) : Bool := p % 3 != 2 || fac p || wit p (W p)

theorem all_good : ∀ p < 512, 37 ≤ p → good p = true := by decide +kernel

theorem wit_sound (p k : ℕ) (h : wit p k = true) :
    9 ≤ k ∧ Odd k ∧ 3 ^ (p * 2 ^ (k - 1)) % (p * 2 ^ k + 1) = p * 2 ^ k := by
  simp only [wit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h9, hodd⟩, hsq⟩ := h
  refine ⟨h9, Nat.odd_iff.mpr hodd, ?_⟩
  rw [sq_eq, ← Nat.pow_mod, ← pow_mul] at hsq
  exact hsq

end OMA.AuxA058887

open OMA.AuxA058887 in
theorem OMA.solution : OMA.R_oeis_a058887_R1_H2_R1_H2_R1.H1 := by
  intro p h37 h512 hp h3 _
  have hg := all_good p h512 h37
  simp only [good, Bool.or_eq_true] at hg
  rcases hg with (hg | hg) | hg
  · simp only [bne_iff_ne, ne_eq] at hg
    exact absurd h3 hg
  · exfalso
    simp only [fac, List.any_eq_true, beq_iff_eq, List.mem_range'_1] at hg
    obtain ⟨d, ⟨hd1, hd2⟩, hd⟩ := hg
    have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd)
    omega
  · exact ⟨W p, wit_sound p (W p) hg⟩
