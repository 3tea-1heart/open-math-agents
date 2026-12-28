import OMAReductions.R_legendre_pair_115_R2

/-!
H2 of @adamtaheri's reduction. Count monochromatic triples along d
with weight four. Equality in the three-lag bound makes their combined
weight invariant under translation by d. Its first moment modulo 115
would then imply 108 d = 0, impossible even for non-generating d.
-/
namespace Triple115
open Finset OMA.R_legendre_pair_115_R2

private lemma four (x y z w : ℤ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hz : z = 1 ∨ z = -1) (hw : w = 1 ∨ w = -1) :
    0 ≤ 1 - y*w + x*y - x*w ∧
    (1+x*y+y*z+x*z) - (1+y*z+z*w+y*w) ≤ 1 - y*w + x*y - x*w := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;> decide

private lemma moment (W : Fin 115 → ℤ) (d : Fin 115)
    (total : ∑ i, W i = 108) (inv : ∀ i, W i = W (i+d)) : d = 0 := by
  have eq : (∑ i, W i • i) + (∑ i, W i) • d = ∑ i, W i • i := by
    rw [Finset.sum_smul, ← sum_add_distrib]
    calc
      _ = ∑ i, W (i+d) • (i+d) := by
        apply sum_congr rfl
        intro i _
        rw [← smul_add, ← inv i]
      _ = _ := Equiv.sum_comp (Equiv.addRight d) (fun i => W i • i)
  rw [total] at eq
  have hd : (108 : ℤ) • d = 0 := add_left_cancel (eq.trans (add_zero _).symm)
  exact (by decide +kernel : ∀ x : Fin 115, (108 : ℤ) • x = 0 → x = 0) d hd

theorem result : H2 := by
  intro a b d hd ha hb C h1 h2
  let A := fun i => a i * a (i+d) + b i * b (i+d)
  let B := fun i => a i * a (i+(d+d)) + b i * b (i+(d+d))
  let D := fun i => a i * a (i+(d+(d+d))) + b i * b (i+(d+(d+d)))
  let W := fun i => 2 + A i + A (i+d) + B i
  let S := fun i => 2 - B (i+d) + A i - D i
  have localBound (i : Fin 115) : 0 ≤ S i ∧ W i - W (i+d) ≤ S i := by
    have x := four _ _ _ _ (ha i) (ha (i+d)) (ha (i+(d+d))) (ha (i+(d+(d+d))))
    have y := four _ _ _ _ (hb i) (hb (i+d)) (hb (i+(d+d))) (hb (i+(d+(d+d))))
    simp only [W,S,A,B,D,add_assoc]
    constructor <;> linarith
  change ∑ i, A i = -118 at h1
  change ∑ i, B i = 114 at h2
  change ∑ i, D i < -2
  by_contra! h
  have total : ∑ i, W i = 108 := by
    simp only [W,sum_add_distrib,shiftSum,h1,h2]
    norm_num
  have zero : ∑ i, S i ≤ ∑ _i : Fin 115, (0 : ℤ) := by
    simp only [S,sum_sub_distrib,sum_add_distrib,shiftSum,h1,h2]
    norm_num
    linarith
  have sz := (sum_eq_sum_iff_of_le (s:=univ) (f:=fun _ => (0:ℤ)) (g:=S)
    (fun i _ => (localBound i).1)).mp (le_antisymm
      (sum_le_sum (fun i _ => (localBound i).1)) zero)
  apply hd
  apply moment W d total
  have le (i : Fin 115) : W i ≤ W (i+d) := by
    have := sz i (mem_univ i)
    have := (localBound i).2
    omega
  exact fun i => (sum_eq_sum_iff_of_le (s:=univ) (f:=W) (g:=fun j => W (j+d))
    (fun j _ => le j)).mp (shiftSum W d).symm i (mem_univ i)

end Triple115

theorem OMA.solution : OMA.R_legendre_pair_115_R2.H2 := Triple115.result

