import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count common nonneighborhood edges on a set of ordered nonedges. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _
  dsimp only
  intro density P nonedge
  let C (x : V) := univ.filter fun z => ¬ G.Adj x z
  let F (p : V × V) := Fintype.card V - (G.neighborSet p.1 ∪ G.neighborSet p.2).ncard
  let E (p : V × V) := (G.induce (Set.univ \ (G.neighborSet p.1 ∪ G.neighborSet p.2))).edgeSet.ncard
  let I (p : V × V) (f : Sym2 V) : ℕ :=
    if f.toFinset ⊆ C p.1 ∧ f.toFinset ⊆ C p.2 then 1 else 0
  let J := 25 * (∑ f ∈ G.edgeFinset, ∑ p ∈ P, I p f)
  have count (p : V × V) : E p = ∑ f ∈ G.edgeFinset, I p f := by
    have hW : (↑(C p.1 ∩ C p.2) : Set V) =
        Set.univ \ (G.neighborSet p.1 ∪ G.neighborSet p.2) := by
      ext z
      simp [C]
    dsimp only [E]
    rw [← hW, Set.ncard_eq_toFinset_card']
    change (G.induce (↑(C p.1 ∩ C p.2) : Set V)).edgeFinset.card = _
    rw [← G.card_filter_edgeFinset_toFinset_subset, card_filter]
    simp only [subset_inter_iff, I]
  have budget : (∑ p ∈ P, 25 * (2 * F p ^ 2 / 25 + 1)) ≤ J := calc
    _ ≤ ∑ p ∈ P, 25 * E p := by
      apply sum_le_sum
      intro p hp
      have h : 2 * F p ^ 2 < 25 * E p := density p.1 p.2 (nonedge p hp)
      omega
    _ = J := by
      simp only [count, ← mul_sum, J]
      rw [sum_comm]
  have bound : (∑ p ∈ P, (2 * F p ^ 2 + 1)) ≤ J := by
    refine le_trans (sum_le_sum fun p _ => ?_) budget
    omega
  have moment :
      2 * (∑ p ∈ P, F p) ^ 2 + P.card ^ 2 ≤ P.card * J ∧
      ∀ t : ℕ, 2 * (2 * t + 1) * (∑ p ∈ P, F p) + P.card ≤ J + 2 * t * (t + 1) * P.card := by
    constructor
    · have square : (∑ p ∈ P, F p)^2 ≤ P.card*(∑ p ∈ P, F p^2) := by
        simpa using sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℕ)) F
      have twice := Nat.mul_le_mul_left 2 square
      have scaled := Nat.mul_le_mul_left P.card bound
      simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one] at scaled
      calc
        _ ≤ 2*(P.card*(∑ p ∈ P, F p^2))+P.card^2 := Nat.add_le_add_right twice _
        _ = P.card*(2*(∑ p ∈ P, F p^2)+P.card) := by ring
        _ ≤ _ := scaled
    · intro t
      have point (p : V × V) :
          2 * (2 * t + 1) * F p + 1 ≤ (2 * F p ^ 2 + 1) + 2 * t * (t + 1) := by
        have intBound :
            2 * (2 * (t : ℤ) + 1) * (F p : ℤ) + 1 ≤
              (2 * (F p : ℤ) ^ 2 + 1) + 2 * t * ((t : ℤ) + 1) := by
          rcases le_or_gt (F p : ℤ) (t : ℤ) with h | h
          · have hh : (F p : ℤ) ≤ (t : ℤ) + 1 := by omega
            nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hh)]
          · have hh : (t : ℤ) + 1 ≤ (F p : ℤ) := by omega
            nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hh)]
        exact_mod_cast intBound
      have summed := sum_le_sum (s := P) (fun p _ => point p)
      simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one] at summed
      calc
        _ ≤ 2 * (∑ p ∈ P, F p ^ 2) + P.card + 2 * t * (P.card * t + P.card) := summed
        _ = (∑ p ∈ P, (2 * F p ^ 2 + 1)) + 2 * t * (t + 1) * P.card := by
          simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one]
          ring
        _ ≤ _ := Nat.add_le_add_right bound _
  simpa only [J, I, C, F, card_filter, mem_filter, mem_univ, true_and] using ⟨budget, moment⟩
