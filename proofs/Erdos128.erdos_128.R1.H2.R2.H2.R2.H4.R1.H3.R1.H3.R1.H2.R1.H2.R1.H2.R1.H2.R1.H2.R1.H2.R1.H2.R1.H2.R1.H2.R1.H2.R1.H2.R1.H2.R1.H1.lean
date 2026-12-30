import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! The swap inequalities compare inside degrees with both endpoints of an outside edge. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ S
  dsimp only
  intro hTF hsize hAlpha hswap x hx
  let b (z : V) : ℕ := ∑ w ∈ S, if G.Adj z w then 1 else 0
  change 2 * b x ≤ S.card
  have hout : ∃ y ∉ S, ∃ z ∉ S, G.Adj y z := by
    by_contra! h
    have hind : G.IsIndepSet (↑(Sᶜ) : Set V) := by
      rw [G.isIndepSet_iff]
      intro y hy z hz _
      exact h y (mem_compl.mp hy) z (mem_compl.mp hz)
    have halpha := hAlpha _ hind
    rw [Set.ncard_coe_finset] at halpha
    have hsum := card_add_card_compl S
    omega
  obtain ⟨y, hy, z, hz, hyz⟩ := hout
  let N (v : V) := S.filter (G.Adj v)
  have hcard (v : V) : (N v).card = b v := card_filter _ _
  have hdisj : Disjoint (N y) (N z) := by
    rw [disjoint_left]
    intro w hwy hwz
    have hwy' := (mem_filter.mp hwy).2
    have hwz' := (mem_filter.mp hwz).2
    exact (G.isIndepSet_neighborSet_of_triangleFree hTF w) hwy'.symm hwz'.symm hyz.ne hyz
  have hneigh : b y + b z ≤ S.card := by
    rw [← hcard, ← hcard, ← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hy' : b x ≤ b y := le_trans (Nat.le_add_right _ _) (hswap x hx y hy)
  have hz' : b x ≤ b z := le_trans (Nat.le_add_right _ _) (hswap x hx z hz)
  omega
