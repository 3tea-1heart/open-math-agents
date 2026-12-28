import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1

/-! Split `ExcludeSym 0 {0, 1, 2, 3}` into the four singleton cases `j ∈ {0}, {1}, {2}, {3}`. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1
-- Credit: @carsyng1979

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

open Finset
open scoped BigOperators
open scoped Classical

private abbrev Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
private abbrev P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
private def pt (i j : Fin 8) (h : i < j := by decide) : P := .inl (.inl ⟨(i,j),h⟩)
private def S : Finset P := ((univ : Finset Q).filter (fun e =>
    (0x3da1087 : ℕ).testBit (e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (Sum.inl (Sum.inl e) : P))
private def star (a : Fin 8) : Finset P := S.filter (fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false) p = true)
private def C : Finset (Finset P) :=
  S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
private abbrev Row := Fin 8 ⊕ ↥C
private abbrev Block := Finset Row
private def row : Row → Finset P := Sum.elim star Subtype.val
private def B : Finset P := {pt 0 4, pt 1 5}

private def Cover (F : Finset Block) : Prop :=
  F.card = 95 ∧
  (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
  (∀ t ∈ F, ∀ u ∈ F, t ≠ u → (t ∩ u).card ≤ 1) ∧
  (∀ l m, l ≠ m → Disjoint (row l) (row m) → ∃! t, t ∈ F ∧ l ∈ t ∧ m ∈ t) ∧
  (F.filter (fun t => t.card = 6)).card = 12 ∧
  (F.filter (fun t => t.card = 7)).card = 32 ∧
  (F.filter (fun t => t.card = 8)).card = 51

private def HasSix (F : Finset Block) (r : ↥C) : Prop :=
  ∃ t ∈ F, t.card = 6 ∧ Sum.inr r ∈ t

private def Chords (t : Block) : Finset (Finset P) := (t.filter (fun r => r.isRight)).image row

private def At (F : Finset Block) (a d : Fin 8) (cs : Finset (Finset P)) : Prop :=
  ∃ t ∈ F, Sum.inl a ∈ t ∧ Sum.inl d ∈ t ∧ Chords t = cs

private def moveP : Equiv.Perm P :=
  (((((Equiv.swap (pt 0 5) (pt 1 4)).trans (Equiv.swap (pt 0 6) (pt 2 4))).trans
    (Equiv.swap (pt 0 7) (pt 3 4))).trans (Equiv.swap (pt 1 3) (pt 5 7))).trans
    (Equiv.swap (pt 1 6) (pt 2 5))).trans (Equiv.swap (pt 2 3) (pt 6 7))

private def moveChords (cs : Finset (Finset P)) : Finset (Finset P) :=
  cs.image (fun c => c.map moveP.toEmbedding)

private def pattern (i : Fin 3) : Finset (Finset P) :=
  if i = 0 then
    {{pt 0 4, pt 3 7}, {pt 0 5, pt 6 7}, {pt 0 6, pt 5 7}, {pt 0 7, pt 3 4}}
  else if i = 1 then
    {{pt 0 4, pt 5 7}, {pt 0 5, pt 6 7}, {pt 0 6, pt 3 7}, {pt 0 7, pt 3 4}}
  else
    {{pt 0 4, pt 6 7}, {pt 0 5, pt 3 7}, {pt 0 6, pt 5 7}, {pt 0 7, pt 3 4}}

private def q27 (k : Fin 4) : Finset (Finset P) :=
  if k = 0 then
    {{pt 0 4, pt 1 3}, {pt 0 5, pt 1 4}, {pt 0 6, pt 1 5}, {pt 1 6, pt 3 4}}
  else if k = 1 then
    {{pt 0 4, pt 1 3}, {pt 0 5, pt 1 6}, {pt 0 6, pt 1 4}, {pt 1 5, pt 3 4}}
  else if k = 2 then
    {{pt 0 4, pt 1 6}, {pt 0 5, pt 1 3}, {pt 0 6, pt 1 4}, {pt 1 5, pt 3 4}}
  else
    {{pt 0 4, pt 1 6}, {pt 0 5, pt 1 4}, {pt 0 6, pt 1 3}, {pt 1 5, pt 3 4}}

private def ExcludeSym (i : Fin 4) (js : Finset (Fin 4)) : Prop :=
  ¬ ∃ b : ↥C, b.val = B ∧ ∃ F : Finset Block, Cover F ∧ (¬HasSix F b) ∧
    At F 1 2 (pattern 2) ∧ At F 5 6 (moveChords (pattern 2)) ∧
    At F 2 7 (q27 i) ∧ ∃ j ∈ js, At F 3 6 (moveChords (q27 j))

def H1 : Prop := ExcludeSym 0 {0}
def H2 : Prop := ExcludeSym 0 {1}
def H3 : Prop := ExcludeSym 0 {2}
def H4 : Prop := ExcludeSym 0 {3}

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  rintro ⟨b, hb, F, hcov, hno, ha, hd, he, j, hj, hf⟩
  change j ∈ ({0, 1, 2, 3} : Finset (Fin 4)) at hj
  simp only [mem_insert, mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact h1 ⟨b, hb, F, hcov, hno, ha, hd, he, 0, mem_singleton_self _, hf⟩
  · exact h2 ⟨b, hb, F, hcov, hno, ha, hd, he, 1, mem_singleton_self _, hf⟩
  · exact h3 ⟨b, hb, F, hcov, hno, ha, hd, he, 2, mem_singleton_self _, hf⟩
  · exact h4 ⟨b, hb, F, hcov, hno, ha, hd, he, 3, mem_singleton_self _, hf⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
