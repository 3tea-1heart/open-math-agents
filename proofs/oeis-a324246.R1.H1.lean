import OMAReductions.R_oeis_a324246_R1
import Mathlib

namespace OMA.P_oeis_a324246_R1_H1

open OMA.S_oeis_a324246

def P (x : ℕ) : ℕ :=
  if x % 2 = 1 then (3 * x + 1) / 2 else if x % 4 = 0 then 3 * (x / 4) else x / 4

lemma inChild (x y : ℕ) (h : 0 < x) :
    y ∈ children x ↔ 0 < y ∧ P y = x := by
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hx with hx | hx | hx <;> simp [children, hx, P] <;> split_ifs <;> omega

lemma previous (y n : ℕ) :
    y ∈ row (n + 1) ↔ 0 < y ∧ P y ∈ row n := by
  induction n generalizing y with
  | zero =>
    simp only [row, P, List.mem_singleton]
    split_ifs <;> omega
  | succ n ih =>
    rw [row, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨a, b⟩ := (inChild x y ((ih x).mp hx).1).mp he
      exact ⟨a, b.symm ▸ hx⟩
    · rintro ⟨hy, hp⟩
      exact ⟨P y, hp, (inChild _ _ ((ih _).mp hp).1).mpr ⟨hy, rfl⟩⟩

lemma uniqueDepth {y n m : ℕ} (h : y ∈ row n) (e : y ∈ row m) : n = m := by
  induction n generalizing y m with
  | zero =>
    have hy : y = 0 := by simpa [row] using h
    cases m with
    | zero => rfl
    | succ m =>
      have := ((previous y m).mp e).1
      omega
  | succ n ih =>
    cases m with
    | zero =>
      have hy : y = 0 := by simpa [row] using e
      have := ((previous y n).mp h).1
      omega
    | succ m =>
      exact congrArg Nat.succ (ih ((previous y n).mp h).2 ((previous y m).mp e).2)

lemma rowNodup (n : ℕ) : (row n).Nodup := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    cases n with
    | zero => simp [row]
    | succ n =>
      rw [row]
      refine List.nodup_flatMap.mpr ⟨fun x _ => ?_, ?_⟩
      · unfold children
        split <;> simp <;> omega
      · exact List.Pairwise.imp_of_mem (fun {x y} hx hy h t h₁ h₂ =>
          h (((inChild _ _ ((previous _ _).mp hx).1).mp h₁).2.symm.trans
            ((inChild _ _ ((previous _ _).mp hy).1).mp h₂).2)) ih

end OMA.P_oeis_a324246_R1_H1

open OMA.P_oeis_a324246_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a324246_R1.H1 := by
  unfold OMA.R_oeis_a324246_R1.H1
  rintro ⟨n₁, i₁⟩ ⟨n₂, i₂⟩ h
  dsimp only at h
  have h₁ : (OMA.S_oeis_a324246.row n₁).get i₁ ∈ OMA.S_oeis_a324246.row n₁ := List.get_mem _ _
  have h₂ : (OMA.S_oeis_a324246.row n₁).get i₁ ∈ OMA.S_oeis_a324246.row n₂ := by
    rw [h]; exact List.get_mem _ _
  have hn : n₁ = n₂ := uniqueDepth h₁ h₂
  subst hn
  have hi : i₁ = i₂ := (rowNodup n₁).get_inj_iff.mp h
  subst hi
  rfl
