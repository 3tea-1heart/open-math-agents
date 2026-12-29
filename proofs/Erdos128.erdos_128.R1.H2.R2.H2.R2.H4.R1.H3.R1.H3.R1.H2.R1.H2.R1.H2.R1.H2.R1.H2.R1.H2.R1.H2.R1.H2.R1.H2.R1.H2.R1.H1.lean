import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count weighted common-nonneighborhood edges in two orders and bound their moments. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _
  dsimp only
  intro density w supported
  let C (x : V) := univ.filter fun z => ¬ G.Adj x z
  let F (p : V × V) := Fintype.card V - (G.neighborSet p.1 ∪ G.neighborSet p.2).ncard
  let E (p : V × V) := (G.induce (Set.univ \ (G.neighborSet p.1 ∪ G.neighborSet p.2))).edgeSet.ncard
  let B (f : Sym2 V) := univ.filter fun x => f.toFinset ⊆ C x
  let I (p : V × V) (f : Sym2 V) : Prop := p.1 ∈ B f ∧ p.2 ∈ B f
  let (p : V × V) (f : Sym2 V) : Decidable (I p f) := by
    dsimp [I]
    infer_instance
  let J := 25 * (∑ f ∈ G.edgeFinset, ∑ p ∈ univ.filter (fun p => I p f), w p)
  let q := ∑ p, w p * F p
  let s := ∑ p, w p
  have count (p : V × V) : E p = ∑ f ∈ G.edgeFinset, if I p f then 1 else 0 := by
    have hW : (↑(C p.1 ∩ C p.2) : Set V) =
        Set.univ \ (G.neighborSet p.1 ∪ G.neighborSet p.2) := by
      ext z
      simp [C]
    dsimp only [E]
    rw [← hW, Set.ncard_eq_toFinset_card']
    change (G.induce (↑(C p.1 ∩ C p.2) : Set V)).edgeFinset.card = _
    rw [← G.card_filter_edgeFinset_toFinset_subset, card_filter]
    simp only [subset_inter_iff, I, B, mem_filter, mem_univ, true_and]
  have budget : (∑ p, w p * (25 * (2 * F p ^ 2 / 25 + 1))) ≤ J := calc
    _ ≤ ∑ p, w p * (25 * E p) := by
      apply sum_le_sum
      intro p _
      by_cases adj : G.Adj p.1 p.2
      · simp [supported p adj]
      · apply Nat.mul_le_mul_left
        have h : 2 * F p ^ 2 < 25 * E p := density p.1 p.2 adj
        omega
    _ = 25 * (∑ p, ∑ f ∈ G.edgeFinset, if I p f then w p else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [count, ← mul_assoc, mul_comm (w p) 25, mul_assoc, mul_sum]
      congr 1
      refine sum_congr rfl fun f _ => ?_
      by_cases h : I p f <;> simp [h]
    _ = J := by
      simp only [J, sum_filter]
      rw [sum_comm]
  have scale (a : ℕ) (g : V × V → ℕ) :
      (∑ p, w p * (a * g p)) = a * ∑ p, w p * g p := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by ac_rfl
  have bound : (∑ p, w p * (2 * F p ^ 2 + 1)) ≤ J := by
    refine le_trans (sum_le_sum fun p _ => Nat.mul_le_mul_left (w p) ?_) budget
    omega
  have normalized : 2 * (∑ p, w p * F p ^ 2) + s ≤ J := by
    simpa only [s, mul_add, mul_one, sum_add_distrib, scale] using bound
  have square : q ^ 2 ≤ s * (∑ p, w p * F p ^ 2) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun p => w p * F p)
      (f := w) (g := fun p => w p * F p ^ 2) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) ?_
    intro p _
    exact le_of_eq (by ring)
  have moment : 2 * q ^ 2 + s ^ 2 ≤ s * J := calc
    _ ≤ 2 * (s * (∑ p, w p * F p ^ 2)) + s ^ 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 square) _
    _ = s * (2 * (∑ p, w p * F p ^ 2) + s) := by ring
    _ ≤ _ := Nat.mul_le_mul_left s normalized
  have tangent (t : ℕ) : 2 * (2 * t + 1) * q + s ≤ J + 2 * t * (t + 1) * s := by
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
    let a := 2 * (2 * t + 1)
    let b := 2 * t * (t + 1)
    calc
      a * q + s = ∑ p, w p * (a * F p + 1) := by
        simp only [q, s, mul_add, mul_one, sum_add_distrib, scale]
      _ ≤ ∑ p, w p * ((2 * F p ^ 2 + 1) + b) :=
        sum_le_sum fun p _ => Nat.mul_le_mul_left (w p) (point p)
      _ = (∑ p, w p * (2 * F p ^ 2 + 1)) + b * s := by
        rw [mul_sum]
        simp only [← sum_add_distrib]
        exact sum_congr rfl fun p _ => by rw [mul_add, mul_comm b (w p)]
      _ ≤ J + b * s := Nat.add_le_add_right bound _
  exact ⟨budget, moment, tangent⟩
