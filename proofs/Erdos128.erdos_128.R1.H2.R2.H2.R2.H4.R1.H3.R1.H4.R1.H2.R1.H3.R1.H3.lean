import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1

/-! With no cycle through the edge, the trimmed cut pays at most one edge per added vertex. -/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
  classical
  intro V _ G
  dsimp only
  intro hn hIsolate hDegree hShores u v huv
  by_contra! hNoCycle
  let n := Fintype.card V
  let A := G.neighborSet u
  let B := G.neighborSet v \ ({u} : Set V)
  let Z : Set V := {x | (G.neighborSet x).ncard = 0}
  let m := n / 2 - Z.ncard - A.ncard
  have hBsize : B.ncard + 1 = (G.neighborSet v).ncard := by
    have h := Set.ncard_sdiff_add_ncard_of_subset
      (Set.singleton_subset_iff.mpr (show u ∈ G.neighborSet v from huv.symm))
    simpa only [Set.ncard_singleton] using h
  have hDiff : (G.neighborSet v).ncard - 1 = B.ncard := by omega
  have hCross (x y : V) (hx : x ∈ A) (hy : y ∈ B) (hxy : G.Adj x y) : x = v := by
    by_contra hxv
    have hyu : y ≠ u := by simpa only [Set.mem_singleton_iff] using hy.2
    exact hNoCycle x y hxv hyu hx hxy (show G.Adj v y from hy.1).symm
  let cross : ℕ := ∑ x, ∑ y, if x ∈ A ∧ y ∈ B ∧ G.Adj x y then 1 else 0
  have hCount : cross ≤ B.ncard := by
    let hB : B.Finite := Set.toFinite _
    have hFilter : Finset.univ.filter (fun y : V => y ∈ B) = hB.toFinset := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
    calc
      cross ≤ ∑ x : V, ∑ y : V, if x = v ∧ y ∈ B then 1 else 0 := by
        unfold cross
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        change (if x ∈ A ∧ y ∈ B ∧ G.Adj x y then (1 : ℕ) else 0) ≤ _
        split_ifs with h h'
        · exact le_rfl
        · exact False.elim (h' ⟨hCross x y h.1 h.2.1 h.2.2, h.2.1⟩)
        all_goals omega
      _ = ∑ y : V, ∑ x : V, if x = v then (if y ∈ B then 1 else 0) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x = v <;> simp [hx]
      _ = B.ncard := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [Finset.sum_boole, hFilter, Set.ncard_eq_toFinset_card B hB]
        rfl
  have hZ : 0 < Z.ncard := (Set.ncard_pos (s := Z)).mpr hIsolate
  have hA : 1 < A.ncard := hDegree u v huv
  change 15 ≤ n at hn
  have hMass : 2 * m + 6 ≤ n := by
    dsimp only [m]
    omega
  have hSquare : 25 * n ≤ n ^ 2 + 150 := by
    zify at hn ⊢
    have h1 : (0 : ℤ) ≤ (n : ℤ) - 15 := by omega
    have h2 : (0 : ℤ) ≤ (n : ℤ) - 10 := by omega
    nlinarith only [mul_nonneg h1 h2]
  have hCoeff : 50 * m ≤ n ^ 2 := by omega
  have hCut := hShores u v huv
  change n ^ 2 * ((G.neighborSet v).ncard - 1) < 50 * m * cross at hCut
  rw [hDiff] at hCut
  exact (not_lt_of_ge (Nat.mul_le_mul hCoeff hCount)) hCut
