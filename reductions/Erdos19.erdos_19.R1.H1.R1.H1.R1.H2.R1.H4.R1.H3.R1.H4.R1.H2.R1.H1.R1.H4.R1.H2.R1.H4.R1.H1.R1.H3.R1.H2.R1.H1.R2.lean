import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

/-! Split the empty-neighborhood case by the number of quads through the central point. -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

open private E19H4Absorb7Pd9H3_H2.a1a0_Y5 from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R2

private def CentralCase (hits : Nat → Prop) : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x : V, pd M x = 9) →
    (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c →
    (∀ c' : Paint M 7, Proper c' →
      balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v ≤ 6) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 →
        td M v = 0 → False) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x = 6 →
      ac A x = 3 → td M x = 1 →
      ∀ p : Entry, p ∈ A → x ∈ p.1 →
        (∃ f : I, f ∉ used c A x ∧ ∃ w ∈ p.1, w ≠ x ∧ f ∉ used c A w) →
        (∀ q ∈ A, x ∈ q.1 → q ≠ p →
          ∀ w ∈ q.1, w ≠ x → ∀ f : I, f ∉ used c A x → f ∈ used c A w) →
        (E19H4Absorb7Pd9H3_H2.a1a0_Y5 M c A x p).card = 0 → hits (M.filter fun b => b.card = 4 ∧ x ∈ b).card → False

def H1 : Prop := CentralCase (· = 0)
def H2 : Prop := CentralCase (fun n => 1 ≤ n)

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro h0 hq L M hL hM h9 h6 c hc hbal hpos hres hno0 A hA hmin x hr ha ht p hp hx hw hcov hy
  by_cases hz : (M.filter fun b => b.card = 4 ∧ x ∈ b).card = 0
  · exact h0 L M hL hM h9 h6 c hc hbal hpos hres hno0 A hA hmin x hr ha ht p hp hx hw hcov hy hz
  · exact hq L M hL hM h9 h6 c hc hbal hpos hres hno0 A hA hmin x hr ha ht p hp hx hw hcov hy (by omega)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R2
