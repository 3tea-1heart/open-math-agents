import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1_H3_R1

/-!
# Proof of opg-caccetta-haggkvist-conjecture.R1.H2.R1.H2.R1.H3.R1.H1

Proves that any loopless digraph on `n <= 10` vertices with constant outdegree
`r >= 7` contains a directed 2-cycle (contradicting the girth > 3 hypothesis).
By double-counting arcs: `sum_x outdegree x = n * r`, while a digraph without
opposite arcs has at most `n * (n - 1) / 2` arcs, so `2 * n * r <= n * (n - 1)`,
impossible for `r >= 7` and `1 <= n <= 10`.
-/

namespace OMA.P_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1_H3_R1_H1

open Finset OMA.S_opg_caccetta_haggkvist_conjecture
open scoped BigOperators Classical

theorem main : OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro V _ hne G _ r hn hr _ hloop hreg _ _ hno3 _ _
  exfalso
  set n : ℕ := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr hne
  have hno2 : ∀ x y : V, G.Adj x y → ¬ G.Adj y x := by
    intro x y hxy hyx
    have hxy_ne : x ≠ y := by rintro rfl; exact hloop x hxy
    refine hno3 ⟨2, by omega, by omega, ![x, y], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i
      · exact hxy
      · exact hyx
  let A : Finset (V × V) := Finset.univ.filter fun p => G.Adj p.1 p.2
  let B : Finset (V × V) := Finset.univ.filter fun p => G.Adj p.2 p.1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    exact hno2 p.1 p.2 (Finset.mem_filter.mp hpA).2 (Finset.mem_filter.mp hpB).2
  have hsub : A ∪ B ⊆ (Finset.univ : Finset V).offDiag := by
    intro p hp
    rw [Finset.mem_offDiag]
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    intro heq
    rcases Finset.mem_union.mp hp with hA | hB
    · have h := (Finset.mem_filter.mp hA).2; rw [heq] at h; exact hloop _ h
    · have h := (Finset.mem_filter.mp hB).2; rw [heq] at h; exact hloop _ h
  have hBA : B.card = A.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro p _ q _ hpq; exact Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq)
    · intro p hp; exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
  have hAcard : A.card = n * r := by
    have hsum : ∑ x : V, outdegree G x = n * r := by
      simp_rw [hreg]; simp [n]
    have hbij : A.card = ∑ x : V, outdegree G x := by
      change (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).card = _
      rw [Finset.card_filter, Fintype.sum_prod_type]
      simp_rw [outdegree, Finset.card_filter]
    omega
  have hoff : (Finset.univ : Finset V).offDiag.card = n * n - n := by
    rw [Finset.offDiag_card, Finset.card_univ]
  have hineq : A.card + B.card ≤ n * n - n := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hoff]
    exact Finset.card_le_card hsub
  rw [hBA, hAcard] at hineq
  have hle2 : n * r + n * r ≤ n * n := by omega
  nlinarith

end OMA.P_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.P_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1_H3_R1_H1.main
