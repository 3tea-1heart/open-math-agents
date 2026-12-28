import OMAReductions.R_oeis_a131389_R3
import Mathlib

/-!
# Counting available landing sites for Kimberling's walk
Credit: @Zihanbubu. Source: https://oeis.org/A131389.
The short-descent idea is from @amp2600, board notes 3228273 and 3228544.

For each m count all departures where subtracting m would lead to
a fresh site above one. Ignore the jump history in this count.
H1 charges these opportunities to distinct shorter descents if -m
is missing. H2 is an inverse moment estimate, using only the list
of sites. It allows isolated displacements with very few opportunities.
The floor in the inverse moment costs at most one unit per summand.
-/

namespace OMA.R_oeis_a131389_R3_H1_R1

open OMA.S_oeis_a131389 Finset

def H1 : Prop :=
  ∀ (a : ℕ) (m : ℤ), 0 < m → -m ∉ (state a).2 →
    ((range a).filter fun i => 1 < (state i).1.headD 0 - m ∧
      (state i).1.headD 0 - m ∉ (state i).1).card < m.toNat

def H2 : Prop :=
  ∃ C : ℕ, ∀ (a : ℕ) (r : ℤ), 0 < r → r*r ≤ (a : ℤ)+2 →
    (∑ m ∈ Icc (1 : ℤ) r, r.toNat^2 /
      (((range a).filter fun i => 1 < (state i).1.headD 0 - m ∧
        (state i).1.headD 0 - m ∉ (state i).1).card + 1)) ≤ C * r.toNat

theorem main : H1 → H2 → OMA.R_oeis_a131389_R3.H1 := by
  rintro h ⟨C,g⟩
  refine ⟨C, ?_⟩
  intro a L r hL hr hsq hcov
  by_cases hz : r = 0
  · subst r; simp
  have len : ∀ n, (state n).1.length = n+1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [(KimberlingWalk.state_facts n).1]
      simp [ih]
  have sub : Ioo (0 : ℤ) L ⊆ (state a).1.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (hcov x (mem_Ioo.mp hx).1 (mem_Ioo.mp hx).2)
  have size := (card_le_card sub).trans (List.toFinset_card_le _)
  rw [Int.card_Ioo, len] at size
  have hall := g a r (by omega) (by omega)
  let I := Icc (1 : ℤ) r
  let M := I.filter fun m => -m ∉ (state a).2
  let E := fun m : ℤ => ((range a).filter fun i =>
    1 < (state i).1.headD 0 - m ∧ (state i).1.headD 0 - m ∉ (state i).1).card
  have score : M.card * r.toNat ≤ C * r.toNat := by
    calc
      M.card * r.toNat = ∑ _m ∈ M, r.toNat := by simp
      _ ≤ ∑ m ∈ M, r.toNat^2 / (E m + 1) := by
        refine sum_le_sum ?_
        intro m hm
        obtain ⟨hi, hn⟩ := mem_filter.mp hm
        obtain ⟨hp,hb⟩ := mem_Icc.mp hi
        have he : E m < m.toNat := h a m (by omega) hn
        apply (Nat.le_div_iff_mul_le (by omega : 0 < E m + 1)).2
        rw [pow_two]
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ ∑ m ∈ I, r.toNat^2 / (E m + 1) :=
        sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ C * r.toNat := hall
  exact Nat.le_of_mul_le_mul_right score (by omega)

end OMA.R_oeis_a131389_R3_H1_R1
