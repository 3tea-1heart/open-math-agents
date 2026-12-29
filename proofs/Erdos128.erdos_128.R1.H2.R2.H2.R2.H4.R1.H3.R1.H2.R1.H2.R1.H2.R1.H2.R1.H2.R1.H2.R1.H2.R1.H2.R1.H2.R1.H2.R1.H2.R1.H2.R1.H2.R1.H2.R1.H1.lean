import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Apply the grouped-cut bound to two distinct color classes. -/

open scoped BigOperators Finset
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n A p C
  dsimp only
  intro hmass htotal hsmall hp hcut i j hij
  let b (j : Fin 3) := univ.filter fun x : Fin 3 × Fin 3 => x.1 = j
  change ∀ k, (∑ x ∈ b k, A x) = C k at hmass
  have hdisj : Disjoint (b i) (b j) := by
    refine Finset.disjoint_left.mpr fun x hx hy => hij ?_
    have hi : x.1 = i := by simpa [b] using hx
    have hj : x.1 = j := by simpa [b] using hy
    exact hi.symm.trans hj
  have sameColor (k : Fin 3) (x : Fin 3 × Fin 3) (hx : x ∈ b k)
      (y : Fin 3 × Fin 3) (hy : y ∈ b k) : p x y = 0 := by
    have hxc : x.1 = k := by simpa [b] using hx
    have hyc : y.1 = k := by simpa [b] using hy
    exact hp x y (hxc.trans hyc.symm)
  have hsum : C 0 + C 1 + C 2 = n := by
    simpa only [Fin.sum_univ_three, add_assoc] using htotal
  have hpair : n / 2 ≤ C i + C j := by
    have h0 := hsmall 0
    have h1 := hsmall 1
    have h2 := hsmall 2
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | (simp only [Fin.reduceFinMk, Fin.mk_zero]; omega)
  have hi : C i ≤ n / 2 := by have := hsmall i; omega
  have hj : 0 < C j := by
    have h0 := hsmall 0
    have h1 := hsmall 1
    have h2 := hsmall 2
    fin_cases j <;> simp only [Fin.reduceFinMk, Fin.mk_zero] <;> omega
  have hzero : (∑ x ∈ b i, ∑ y ∈ b i, p x y) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    exact Finset.sum_eq_zero fun y hy => sameColor i x hx y hy
  have h := hcut (b i) (b j) (n / 2 - C i) hdisj (sameColor j)
    (by rw [hmass]; exact hj) (by rw [hmass]; omega) (by rw [hmass]; omega)
  rw [hmass j, hzero, mul_zero, zero_add] at h
  exact h
