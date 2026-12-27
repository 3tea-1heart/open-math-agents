import OMAReductions.R_oeis_a176187_R4_H2_R1
import Mathlib

/-!
An invariant for the whole forward orbit, with no test on prime powers.
A return exponent k need not be minimal. Its divisors other than k and k/2
are at most k/3, so only two candidates can leave the initial interval.
-/

-- Credit: @qwe75983 with OpenAI Codex

namespace OMA.P_oeis_a176187_R4_H2_R1_H1

open OMA.S_oeis_a176187 hiding main
open OMA.R_oeis_a176187_R4 hiding main

private def extra : List ℕ :=
  [310, 316, 342, 346, 348, 364, 372, 378, 388, 406, 418, 420, 442, 460,
    466, 486, 490, 508, 522, 540, 546, 556, 562, 586, 756, 812]

private def inside (n : ℕ) : Prop := n ≤ 300 ∨ n ∈ extra

private def test (n k : ℕ) : Bool :=
  decide (0 < k ∧ k ≤ 812 ∧ (k ≤ 300 ∨ k ∈ extra) ∧
    (k/2 ≤ 300 ∨ k/2 ∈ extra) ∧ 2^k % (2*n+1) = 1 % (2*n+1))

private theorem test_sound {n k : ℕ} (ok : test n k = true) : inside (f n) := by
  unfold test at ok
  obtain ⟨pos,le,full,half,pow⟩ := of_decide_eq_true ok
  have ret : (2 : ZMod (2*n+1))^k = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff' (2^k) 1 (2*n+1)).mpr pow
  have dv : f n ∣ k := orderOf_dvd_of_pow_eq_one ret
  obtain ⟨d,eq⟩ := dv
  by_cases one : d = 1
  · rw [one,mul_one] at eq
    exact eq ▸ (show inside k from full)
  by_cases two : d = 2
  · rw [two] at eq
    have h : k/2 = f n := by omega
    exact h ▸ (show inside (k/2) from half)
  have hd : 3 ≤ d := by
    by_contra! bad
    rw [show d = 0 by omega,mul_zero] at eq
    omega
  have h := Nat.mul_le_mul_left (f n) hd
  exact Or.inl (by omega)

private def check : List ℕ → List ℕ → Bool
  | [], [] => true
  | n :: ns, k :: ks => test n k && check ns ks
  | _, _ => false

private theorem sound {ns ks : List ℕ} (ok : check ns ks = true) :
    ∀ n ∈ ns, inside (f n) := by
  induction ns generalizing ks with
  | nil => simp
  | cons a as ih =>
    cases ks with
    | nil => simp [check] at ok
    | cons k ks =>
      rw [check,Bool.and_eq_true] at ok
      intro n hn
      rcases List.mem_cons.mp hn with rfl|h
      · exact test_sound ok.1
      · exact ih ok.2 n h

-- Indexed by 151..300 followed by extra in the displayed order.
private def returns : List ℕ :=
  [300, 300, 204, 204, 155, 156, 300, 316, 280, 212, 288, 300, 288, 276,
    300, 288, 264, 294, 280, 300, 294, 264, 346, 348, 288, 264, 280, 288,
    179, 342, 220, 288, 183, 300, 156, 372, 300, 252, 378, 294, 191, 300,
    294, 388, 264, 260, 156, 264, 288, 200, 300, 216, 180, 204, 272, 174,
    164, 276, 418, 420, 276, 280, 300, 300, 258, 288, 280, 198, 292, 294,
    442, 264, 296, 224, 300, 300, 300, 228, 288, 460, 231, 300, 466, 264,
    260, 280, 180, 156, 239, 288, 264, 288, 243, 162, 490, 280, 300, 210,
    166, 166, 251, 300, 156, 508, 297, 288, 204, 230, 172, 260, 522, 300,
    280, 253, 174, 300, 212, 178, 210, 540, 180, 288, 546, 300, 252, 273,
    288, 556, 252, 280, 562, 280, 270, 284, 228, 190, 220, 288, 288, 246,
    260, 300, 586, 270, 196, 296, 288, 198, 299, 300, 198, 210, 272, 300,
    280, 486, 296, 756, 288, 270, 270, 812, 232, 204, 310, 276, 288, 252,
    180, 253, 364, 156, 300, 264, 264, 300]

private theorem checked : check (List.range' 151 150 ++ extra) returns = true := by
  decide +kernel

private theorem closed {n : ℕ} (h : inside n) : inside (f n) := by
  by_cases lo : n ≤ 150
  · left
    by_cases z : n = 0
    · subst n
      have := Nat.le_of_dvd (Nat.totient_pos.mpr (by decide : 0 < 2*0+1)) (f_dvd_totient 0)
      exact this.trans (show Nat.totient (2*0+1) ≤ 300 by simp)
    · have := f_le_two_mul (by omega : 1 ≤ n)
      omega
  apply sound checked n
  rw [List.mem_append]
  rcases h with le|mem
  · left
    exact List.mem_range'.mpr ⟨n-151,by omega,by omega⟩
  · exact Or.inr mem

theorem bound (n : ℕ) (hn : n ≤ 300) (m : ℕ) : f^[m] n ≤ 812 := by
  have inv : inside (f^[m] n) := by
    induction m with
    | zero => exact Or.inl hn
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact closed ih
  have small : ∀ u ∈ extra, u ≤ 812 := by decide +kernel
  exact inv.elim (fun h => le_trans h (by decide)) (small _)

end OMA.P_oeis_a176187_R4_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a176187_R4_H2_R1.H1 := by
  intro n hn
  refine ⟨812, fun m _ _ => ?_⟩
  simpa only [Function.iterate_succ_apply'] using
    OMA.P_oeis_a176187_R4_H2_R1_H1.bound n hn (m+1)
