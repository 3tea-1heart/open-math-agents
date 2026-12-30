import OMAReductions.R_oeis_a110456_R1_H2_R1
import Mathlib

/-!
# Short progression windows for two-part concatenations
Credit: @Zihanbubu. Source: https://oeis.org/A110456.
For D = 10^(k+1), a prime in the residue class n modulo D-1
in the given window yields a certificate with just two parts.
The progression assertion H2 is conjectural.
-/
namespace OMA.R_oeis_a110456_R1_H2_R1_H2_R1
open OMA.S_oeis_a110456

def H1 : Prop := ∀ l : List ℕ, concat l < 10^l.sum

def H2 : Prop :=
  ∀ n : ℕ, 16 < n → ¬ 3 ∣ n →
    ∃ k q : ℕ, let D := 10^(k+1)
               q.Prime ∧ n < q ∧ (D-1) ∣ (D*n-q) ∧
               q + 10^k*(D-1) ≤ D*n ∧ D*n < q + D*(D-1)

theorem decimal_bound : H1 := by
  let step := fun t x : ℕ => t * 10^(Nat.digits 10 x).length + x
  have bound (l : List ℕ) (a : ℕ) :
      l.foldl step a < (a+1)*10^l.sum := by
    induction l generalizing a with
    | nil => simp
    | cons x l ih =>
      have hd : (Nat.digits 10 x).length ≤ x :=
        (Nat.digits_length_le_iff (by decide : 1<10) x).mpr (Nat.lt_pow_self (by decide))
      have lt : x < 10^(Nat.digits 10 x).length :=
        Nat.lt_base_pow_length_digits (by decide)
      have up : step a x + 1 ≤ (a+1)*10^x := by
        calc
          _ ≤ (a+1)*10^(Nat.digits 10 x).length := by
            unfold step
            rw [Nat.add_mul,one_mul]
            omega
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd)
      rw [List.foldl_cons,List.sum_cons,pow_add,← mul_assoc]
      exact (ih _).trans_le (Nat.mul_le_mul_right _ up)
  intro l
  simpa [concat,step] using bound l 0

theorem main : H1 → H2 → OMA.R_oeis_a110456_R1_H2_R1.H2 := by
  intro bound window n hn ha
  by_cases h : 3 ∣ n
  · exact Or.inr ⟨h, by omega⟩
  obtain ⟨k,q,hq,hg,hd,hl,hu⟩ := window n hn h
  let D : ℕ := 10^(k+1)
  have big : 10 ≤ D := by
    unfold D
    exact Nat.le_self_pow (by omega) 10
  have pos : 0 < D-1 := by omega
  obtain ⟨b,hb⟩ := hd
  change D*n-q=(D-1)*b at hb
  change q + 10^k*(D-1) ≤ D*n at hl
  change D*n < q + D*(D-1) at hu
  rw [mul_comm (D-1) b] at hb
  have bl : 10^k ≤ b := Nat.le_of_mul_le_mul_right (by omega) pos
  have bu : b < D := Nat.lt_of_mul_lt_mul_right (a:=D-1) (by omega)
  have bn : b < n := by
    by_contra! he
    have := Nat.mul_le_mul_right (D-1) he
    rw [Nat.mul_sub,Nat.mul_one] at this
    rw [mul_comm n D] at this
    omega
  have eq : (n-b)*D + b = q := by
    have ht : b ≤ b*D := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_sub,Nat.mul_one] at hb
    rw [Nat.sub_mul,mul_comm n]
    have := Nat.mul_le_mul_right D bn.le
    rw [mul_comm n] at this
    omega
  have ne : n-b ≠ b := by
    intro he
    have bd : b ∣ q := ⟨D+1,by rw [he] at eq; rw [← eq,mul_add,mul_one]⟩
    have sm : b < q := by omega
    rcases (Nat.dvd_prime hq).mp bd with hh|hh <;> omega
  have len : (Nat.digits 10 b).length = k+1 :=
    le_antisymm ((Nat.digits_length_le_iff (by decide : 1<10) b).mpr bu)
      ((Nat.lt_digits_length_iff (by decide : 1<10) b).mpr bl)
  let S := {p : ℕ | p.Prime ∧ ∃ l : List ℕ, l.Nodup ∧
      (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧ concat l = p}
  have mem : q ∈ S := by
    refine ⟨hq,[n-b,b],by simp [ne],?_,by simp; omega,?_⟩
    · have : 0 < b := lt_of_lt_of_le (by positivity) bl
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with h|h <;> subst x <;> omega
    · simpa [concat,len,D] using eq
  have bounded : BddAbove S := by
    refine ⟨10^n,?_⟩
    rintro p ⟨_,l,_,_,he,rfl⟩
    exact (bound l).le.trans (by rw [he])
  have : q ≤ a n := le_csSup bounded mem
  omega

end OMA.R_oeis_a110456_R1_H2_R1_H2_R1
