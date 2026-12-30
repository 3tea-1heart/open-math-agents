import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# At most six lines in E, reduced to two statements about three sets of seven numbers

The setting is that of H4 of R1.H3.R1.H2.R1.H2.R1: X is a GC_7 set with at most seven nodes on a line, K three
seven-node lines with no common node, F the four lines with five nodes off them, and E the lines that contain a node
on two lines of F and a node of each of the other two lines of F that is on no third.

If E has seven or more lines, coordinates on the carriers give three sets of seven numbers with many solutions of
a*b*c = 1 or of a+b+c = 0. Then either four points are each on five lines of solutions, or two points on five lines
and a third point on three lines have a solution in common. For a+b+c = 0 neither happens. So:

* H1: E has at most six lines, or there are three such sets of numbers for a*b*c = 1 with one of these two
  configurations.
* H2: such numbers have at most three points on five lines of solutions. This is the text of H2 of
  R1.H3.R1.H2.R1.H2.R1, which the proof of H4 uses.
* H3: such numbers have no two points on five lines and a third point on three lines with a solution in common.

The statement of the problem is by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1
open OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- At most six lines in E, or three sets of numbers for a*b*c = 1 that H2 or H3 excludes. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let on := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    let line := fun G : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ G = X.filter (on u)
    (∀ G, line G → G.card ≤ 7) →
    ∀ K : Fin 3 → ℝ × ℝ × ℝ, (∀ i, (K i).1 ≠ 0 ∨ (K i).2.1 ≠ 0) →
      (∀ i, (X.filter (on (K i))).card = 7) → (∀ i j, i ≠ j → ∀ p ∈ X, on (K i) p → ¬ on (K j) p) →
    ∀ F E : Finset (Finset (ℝ × ℝ)), F.card = 4 →
      (∀ G, G ∈ F ↔ line G ∧ (G.filter fun p => ∀ i, ¬ on (K i) p).card = 5) →
      (∀ M, M ∈ E ↔ line M ∧ ∃ G ∈ F, ∃ H ∈ F, G ≠ H ∧ (∃ p ∈ M, p ∈ G ∧ p ∈ H) ∧
        ∀ L ∈ F, L ≠ G → L ≠ H → ∃ p ∈ M, p ∈ L ∧ ∀ N ∈ F, p ∈ N → N = L) →
    E.card ≤ 6 ∨ ∃ A B C : Finset ℝ,
      let P := (∏ a ∈ A, a)*(∏ b ∈ B, b)*∏ c ∈ C, c
      let r := fun (B C : Finset ℝ) (a : ℝ) => (B.filter fun b => ∃ c ∈ C, a*b*c = 1).card
      let d := fun A B C : Finset ℝ =>
        A.card = 7 ∧ (∀ a ∈ A, 3 ≤ r B C a) ∧ ∑ a ∈ A, (6 + (if ∃ x ∈ A, a*P = x then 1 else 0) - r B C a) ≤ 9
      let S := fun p : ℝ × ℝ => (A ×ˢ B).filter fun t => (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2 + t.1*p.2 + p.1 = 0
      0 ∉ A ∧ 0 ∉ B ∧ 0 ∉ C ∧ P ≠ 1 ∧ d A B C ∧ d B C A ∧ d C A B ∧
      ((∃ Q : Finset (ℝ × ℝ), 4 ≤ Q.card ∧ ∀ p ∈ Q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 5 ≤ (S p).card) ∨
        ∃ p q v : ℝ × ℝ, p ≠ q ∧ p ≠ v ∧ q ≠ v ∧ p.1*p.2 ≠ 0 ∧ q.1*q.2 ≠ 0 ∧ v.1*v.2 ≠ 0 ∧
          5 ≤ (S p).card ∧ 5 ≤ (S q).card ∧ 3 ≤ (S v).card ∧ ∃ t, t ∈ S p ∧ t ∈ S q ∧ t ∈ S v)

/-- The equation a*b*c = 1: at most three points are on five lines of solutions. -/
def H2 : Prop :=
  ∀ (A B C : Finset ℝ) (Q : Finset (ℝ × ℝ)), 0 ∉ A → 0 ∉ B → 0 ∉ C →
    let P := (∏ a ∈ A, a)*(∏ b ∈ B, b)*∏ c ∈ C, c
    let r := fun (B C : Finset ℝ) (a : ℝ) => (B.filter fun b => ∃ c ∈ C, a*b*c = 1).card
    let d := fun A B C : Finset ℝ =>
      A.card = 7 ∧ (∀ a ∈ A, 3 ≤ r B C a) ∧ ∑ a ∈ A, (6 + (if ∃ x ∈ A, a*P = x then 1 else 0) - r B C a) ≤ 9
    P ≠ 1 → d A B C → d B C A → d C A B →
    (∀ p ∈ Q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
      (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2 + t.1*p.2 + p.1 = 0).card) → Q.card ≤ 3

/-- The equation a*b*c = 1: no solution is on two lines with five solutions and a third line with three. -/
def H3 : Prop :=
  ∀ A B C : Finset ℝ, 0 ∉ A → 0 ∉ B → 0 ∉ C →
    let P := (∏ a ∈ A, a)*(∏ b ∈ B, b)*∏ c ∈ C, c
    let r := fun (B C : Finset ℝ) (a : ℝ) => (B.filter fun b => ∃ c ∈ C, a*b*c = 1).card
    let d := fun A B C : Finset ℝ =>
      A.card = 7 ∧ (∀ a ∈ A, 3 ≤ r B C a) ∧ ∑ a ∈ A, (6 + (if ∃ x ∈ A, a*P = x then 1 else 0) - r B C a) ≤ 9
    let on := fun p : ℝ × ℝ => (A ×ˢ B).filter fun t => (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2 + t.1*p.2 + p.1 = 0
    P ≠ 1 → d A B C → d B C A → d C A B →
    ∀ p q v : ℝ × ℝ, p ≠ q → p ≠ v → q ≠ v → p.1*p.2 ≠ 0 → q.1*q.2 ≠ 0 → v.1*v.2 ≠ 0 →
      5 ≤ (on p).card → 5 ≤ (on q).card → 3 ≤ (on v).card → ¬ ∃ t, t ∈ on p ∧ t ∈ on q ∧ t ∈ on v

theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro geo mul meet X gc on ln cap K proper seven apart F E four hF hE
  rcases geo X gc cap K proper seven apart F E four hF hE with few | ⟨A,B,C,h⟩
  · exact few
  obtain ⟨a0,b0,c0,ne,x,y,z,⟨Q,q4,pts⟩ | ⟨p,q,v,pq,pv,qv,hp,hq,hv,p5,q5,v3,t,tp,tq,tv⟩⟩ := h
  · have := mul A B C Q a0 b0 c0 ne x y z pts
    omega
  · exact absurd ⟨t,tp,tq,tv⟩ (meet A B C a0 b0 c0 ne x y z p q v pq pv qv hp hq hv p5 q5 v3)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1
