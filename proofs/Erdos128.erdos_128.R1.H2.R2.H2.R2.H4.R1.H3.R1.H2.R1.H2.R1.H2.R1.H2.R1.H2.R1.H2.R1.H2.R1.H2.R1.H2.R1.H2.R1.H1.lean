import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count the edges on vertex triples drawn from three blocks. -/

open scoped BigOperators Finset
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G _ A B C
  dsimp only
  intro htf
  let b (x y : V) : ℕ := if G.Adj x y then 1 else 0
  have hb (x y z : V) : b x y + b y z + b z x ≤ 2 := by
    by_cases hxy : G.Adj x y
    · by_cases hyz : G.Adj y z
      · have hzx : ¬ G.Adj z x := fun h =>
          htf {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, h.symm, hyz⟩)
        simp [b, hxy, hyz, hzx]
      · have hzx : b z x ≤ 1 := by dsimp [b]; split <;> omega
        simp only [b, hxy, hyz, if_true, if_false] at hzx ⊢
        omega
    · have hyz : b y z ≤ 1 := by dsimp [b]; split <;> omega
      have hzx : b z x ≤ 1 := by dsimp [b]; split <;> omega
      simp only [b, hxy, if_false] at hyz hzx ⊢
      omega
  have hc (S T : Finset V) :
      (∑ y ∈ T, #(S.filter fun x => G.Adj x y)) = ∑ y ∈ T, ∑ x ∈ S, b x y := by
    apply sum_congr rfl
    intro y _
    simp only [b, card_filter]
  simp only [hc]
  have hAB :
      #C * (∑ y ∈ B, ∑ x ∈ A, b x y) =
        ∑ z ∈ C, ∑ y ∈ B, ∑ x ∈ A, b x y := by
    simp [sum_const]
  have hBC :
      #A * (∑ z ∈ C, ∑ y ∈ B, b y z) =
        ∑ z ∈ C, ∑ y ∈ B, ∑ x ∈ A, b y z := by
    simp [sum_const, mul_sum]
  have hCA :
      #B * (∑ x ∈ A, ∑ z ∈ C, b z x) =
        ∑ z ∈ C, ∑ y ∈ B, ∑ x ∈ A, b z x := by
    rw [sum_comm (s := A) (t := C)]
    simp [sum_const, mul_sum]
  rw [hAB, hBC, hCA, ← sum_add_distrib, ← sum_add_distrib]
  simp only [← sum_add_distrib]
  calc
    (∑ z ∈ C, ∑ y ∈ B, ∑ x ∈ A, (b x y + b y z + b z x))
        ≤ ∑ z ∈ C, ∑ y ∈ B, ∑ x ∈ A, (2 : ℕ) := by
          exact sum_le_sum fun z _ => sum_le_sum fun y _ => sum_le_sum fun x _ => hb x y z
    _ = 2 * (#A * #B * #C) := by
      simp only [sum_const, Nat.nsmul_eq_mul]
      ac_rfl
