import OMAReductions.R_arxiv_1801_04770_R2_H1_R3_H3_R1_H2_R1
import Mathlib

/-!
# A complete residue sieve for the coefficient 127

Work modulo one product and store consecutive values. The state returns
after 420 steps. For an odd prime p and a square a, the necessary test
a^((p+1)/2) = a in the prime field works even if a is zero.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386648
-- Source: https://arxiv.org/abs/2603.05809 (sieving odd Pell indices)

namespace Sieve127

def modulus : ℤ := 3*11*13*83*631*1381

def state : ℕ → ℤ × ℤ
  | 0 => (1,509)
  | j+1 =>
    let s := state j
    (s.2,(510*s.2-s.1)%modulus)

def passes (p : ℕ) (a : ℤ) : Bool :=
  decide ((a%(p:ℤ))^((p+1)/2)%(p:ℤ) = a%(p:ℤ))

def survives (a : ℤ) : Bool :=
  passes 3 a && passes 11 a && passes 13 a &&
    passes 83 a && passes 631 a && passes 1381 a

lemma passes_square {a y : ℤ} (h : y^2 ≡ a [ZMOD modulus]) (p : ℕ)
    (hp : p.Prime) (ho : p%2=1) (hd : (p:ℤ) ∣ modulus) : passes p a = true := by
  letI : Fact p.Prime := ⟨hp⟩
  have he : (a%(p:ℤ):ℤ) ≡ y^2 [ZMOD (p:ℤ)] :=
    (Int.mod_modEq _ _).trans (h.of_dvd hd).symm
  have h₁ := (ZMod.intCast_eq_intCast_iff _ _ p).mpr he
  have h₂ := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (h.of_dvd hd).symm
  simp only [passes,decide_eq_true_eq]
  apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
  rw [Int.cast_pow,h₁,h₂,Int.cast_pow,← pow_mul,
    show 2*((p+1)/2)=p+1 by omega,pow_succ,ZMod.pow_card,sq]

lemma survives_square {a y : ℤ} (h : y^2 ≡ a [ZMOD modulus]) : survives a = true := by
  simp only [survives,Bool.and_eq_true,and_self,
    passes_square h 3 (by norm_num) (by decide) (by decide),
    passes_square h 11 (by norm_num) (by decide) (by decide),
    passes_square h 13 (by norm_num) (by decide) (by decide),
    passes_square h 83 (by norm_num) (by decide) (by decide),
    passes_square h 631 (by norm_num) (by decide) (by decide),
    passes_square h 1381 (by norm_num) (by decide) (by decide)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma period : state 420=(1,509) := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 8000000 in
lemma sieve : ∀ j : Fin 420, survives (state j.val).1 = true →
    j.val=0 ∨ j.val=419 := by decide +kernel

lemma wrap (j : ℕ) : state ((j+1)%420) = state (j%420+1) := by
  rcases (by omega : j%420=419 ∨ j%420<419) with h|h
  · rw [show (j+1)%420=0 by omega,show j%420+1=420 by omega,period]
    rfl
  rw [show (j+1)%420=j%420+1 by omega]

lemma track (F : ℕ → ℤ) (h₀ : F 0=1) (h₁ : F 1=509)
    (h : ∀ j, F (j+2) = 510*F (j+1)-F j) (j : ℕ) :
    F j ≡ (state (j%420)).1 [ZMOD modulus] ∧
    F (j+1) ≡ (state (j%420)).2 [ZMOD modulus] := by
  induction j with
  | zero => norm_num [h₀,h₁,state,Int.ModEq]
  | succ j ih =>
    have hs : state (j%420+1) = ((state (j%420)).2,
        (510*(state (j%420)).2-(state (j%420)).1)%modulus) := by rw [state]
    rw [wrap,hs,h j]
    exact ⟨ih.2,((ih.2.mul_left 510).sub ih.1).trans (Int.mod_modEq _ _).symm⟩

end Sieve127

open Sieve127

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H1_R3_H3_R1_H2_R1.H1 := by
  intro F h₀ h₁ h j t ht
  have hm := (track F h₀ h₁ h j).1
  rw [ht] at hm
  have hs := sieve ⟨j%420,by omega⟩ (survives_square hm)
  change j%420=0 ∨ j%420=419 at hs
  omega
