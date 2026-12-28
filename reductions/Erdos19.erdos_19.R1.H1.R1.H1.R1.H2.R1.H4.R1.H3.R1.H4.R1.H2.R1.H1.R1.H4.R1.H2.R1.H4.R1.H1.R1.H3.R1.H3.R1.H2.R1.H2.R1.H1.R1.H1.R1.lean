import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-! Split the eight-block clique case by the number of quads. -/

open private Circumstances Circumstances.M Circumstances.labels colorSize
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private smallerCase largeCount quadCount
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
open private Triples from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1

private def QuadCase (counts : Nat → Prop) : Prop :=
  ∀ D : Circumstances, colorSize D = 2 → smallerCase D → largeCount D = 8 →
    (∀ a b : ↑(Triples (Circumstances.M D)), a ≠ SubA2Frame.Tx (Circumstances.labels D) →
      b ≠ SubA2Frame.Tx (Circumstances.labels D) → a ≠ b → (a.1 ∩ b.1).Nonempty) →
    counts (quadCount D) → False

def H1 : Prop := QuadCase (· = 0)
def H2 : Prop := QuadCase (· = 1)
def H3 : Prop := QuadCase (fun q => q = 2 ∨ q = 3)
def H4 : Prop := QuadCase (· = 4)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h0 h1 h23 h4 D hc hs h8 hclique
  have hb : quadCount D ≤ 4 := hs.2.2.2
  have hsplit : quadCount D = 0 ∨ quadCount D = 1 ∨ (quadCount D = 2 ∨ quadCount D = 3) ∨
      quadCount D = 4 := by omega
  rcases hsplit with h | h | h | h
  · exact h0 D hc hs h8 hclique h
  · exact h1 D hc hs h8 hclique h
  · exact h23 D hc hs h8 hclique h
  · exact h4 D hc hs h8 hclique h

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
