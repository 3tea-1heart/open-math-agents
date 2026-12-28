import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
# Incidence budgets and coordinate transport on three carriers

For seven or more exceptional lines, separate the two geometric estimates from the
coordinate calculation. A transversal here is a line meeting all three carriers
in nodes. The numerical conclusion of the coordinate calculation allows both
the additive and the multiplicative charts. Only the additive exclusion remains
to obtain a multiplicative witness.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
open OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- Each carrier has defect at most nine, and each of its nodes lies on at least three transversals. -/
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
    7 ≤ E.card →
    let D := Finset.univ.image fun i => X.filter (on (K i))
    let T := fun p => X.powerset.filter fun M => line M ∧ p ∈ M ∧ ∀ L ∈ D, ¬ Disjoint M L
    ∃ S : ℝ × ℝ → Finset (Finset (ℝ × ℝ)),
      (∀ x ∈ X, (S x).card = 7 ∧ (∀ L ∈ S x, line L) ∧ (S x).biUnion id = X.erase x) ∧
      ∀ L ∈ D, (∀ y ∈ L, 3 ≤ (T y).card) ∧
        ∑ y ∈ L, (6+(if ∃ x ∈ L, x ≠ y ∧ 2 ≤ ((S x).filter (y ∈ ·)).card then 1 else 0)-(T y).card) ≤ 9

/-- Four off-carrier nodes have at least five transversals, or three on one transversal have at least five, five, three. -/
def H2 : Prop :=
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
    7 ≤ E.card →
    let D := Finset.univ.image fun i => X.filter (on (K i))
    let T := fun p => X.powerset.filter fun M => line M ∧ p ∈ M ∧ ∀ L ∈ D, ¬ Disjoint M L
    let W := X \ D.biUnion id
    let Z := W.filter fun p => 5 ≤ (T p).card
    4 ≤ Z.card ∨ ∃ p ∈ Z, ∃ q ∈ Z, ∃ v ∈ W, p ≠ q ∧ p ≠ v ∧ q ≠ v ∧ 3 ≤ (T v).card ∧
      ∃ M ∈ T p, q ∈ M ∧ v ∈ M

/-- Transfer these estimates to the product or sum equation. No restriction on the number of exceptional lines is needed here. -/
def H3 : Prop :=
  ∀ X : Finset (ℝ × ℝ),
    let line := fun G : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧
      G = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    ∀ D : Finset (Finset (ℝ × ℝ)), D.card = 3 → (∀ L ∈ D, line L ∧ L.card = 7) →
    (∀ L ∈ D, ∀ M ∈ D, L ≠ M → Disjoint L M) →
    let T := fun p => X.powerset.filter fun M => line M ∧ p ∈ M ∧ ∀ L ∈ D, ¬ Disjoint M L
    (∃ S : ℝ × ℝ → Finset (Finset (ℝ × ℝ)),
      (∀ x ∈ X, (S x).card = 7 ∧ (∀ L ∈ S x, line L) ∧ (S x).biUnion id = X.erase x) ∧
      ∀ L ∈ D, (∀ y ∈ L, 3 ≤ (T y).card) ∧
        ∑ y ∈ L, (6+(if ∃ x ∈ L, x ≠ y ∧ 2 ≤ ((S x).filter (y ∈ ·)).card then 1 else 0)-(T y).card) ≤ 9) →
    (let W := X \ D.biUnion id
    let Z := W.filter fun p => 5 ≤ (T p).card
    4 ≤ Z.card ∨ ∃ p ∈ Z, ∃ q ∈ Z, ∃ v ∈ W, p ≠ q ∧ p ≠ v ∧ q ≠ v ∧ 3 ≤ (T v).card ∧
      ∃ M ∈ T p, q ∈ M ∧ v ∈ M) →
    ∃ A B C : Finset ℝ,
    let ok := fun (R : ℝ → ℝ → ℝ → Prop) (s : ℝ → ℝ) (P : ℝ × ℝ → Prop) (f : ℝ → ℝ → ℝ × ℝ → ℝ) =>
      let d := fun A B C : Finset ℝ =>
        let n := fun a => (B.filter fun b => ∃ c ∈ C, R a b c).card
        A.card=7 ∧ (∀ a ∈ A, 3 ≤ n a) ∧ ∑ a ∈ A, (6+(if ∃ x ∈ A, s a=x then 1 else 0)-n a) ≤ 9
      let U := fun p => (A ×ˢ B).filter fun t => (∃ c ∈ C, R t.1 t.2 c) ∧ f t.1 t.2 p=0
      d A B C ∧ d B C A ∧ d C A B ∧
      ((∃ Q : Finset (ℝ × ℝ), 4 ≤ Q.card ∧ ∀ p ∈ Q, P p ∧ 5 ≤ (U p).card) ∨
        ∃ p q v, p ≠ q ∧ p ≠ v ∧ q ≠ v ∧ P p ∧ P q ∧ P v ∧
          5 ≤ (U p).card ∧ 5 ≤ (U q).card ∧ 3 ≤ (U v).card ∧ ∃ t, t ∈ U p ∧ t ∈ U q ∧ t ∈ U v)
    let m := (∏ a ∈ A, a)*(∏ b ∈ B, b)*∏ c ∈ C, c
    let u := (∑ a ∈ A, a)+(∑ b ∈ B, b)+∑ c ∈ C, c
    (0 ∉ A ∧ 0 ∉ B ∧ 0 ∉ C ∧ m ≠ 1 ∧ ok (fun a b c => a*b*c=1) (·*m) (fun p => p.1*p.2 ≠ 0)
      (fun a b p => a*b+a*p.2+p.1)) ∨
    (u ≠ 0 ∧ ok (fun a b c => a+b+c=0) (·+u) (fun p => p.1 ≠ 0 ∧ p.1 ≠ -1)
      (fun a b p => b-a*p.1+p.2))

/-- Exclude the two configurations in the sum chart. -/
def H4 : Prop :=
  ∀ A B C : Finset ℝ,
    let u := (∑ a ∈ A, a)+(∑ b ∈ B, b)+∑ c ∈ C, c
    let d := fun A B C : Finset ℝ =>
      let n := fun a => (B.filter fun b => ∃ c ∈ C, a+b+c=0).card
      A.card=7 ∧ (∀ a ∈ A, 3 ≤ n a) ∧ ∑ a ∈ A, (6+(if ∃ x ∈ A, a+u=x then 1 else 0)-n a) ≤ 9
    let U := fun p : ℝ × ℝ => (A ×ˢ B).filter fun t => (∃ c ∈ C, t.1+t.2+c=0) ∧ t.2-t.1*p.1+p.2=0
    let P := fun p : ℝ × ℝ => p.1 ≠ 0 ∧ p.1 ≠ -1
    u ≠ 0 → d A B C → d B C A → d C A B →
    ¬ ((∃ Q : Finset (ℝ × ℝ), 4 ≤ Q.card ∧ ∀ p ∈ Q, P p ∧ 5 ≤ (U p).card) ∨
      ∃ p q v, p ≠ q ∧ p ≠ v ∧ q ≠ v ∧ P p ∧ P q ∧ P v ∧
        5 ≤ (U p).card ∧ 5 ≤ (U q).card ∧ 3 ≤ (U v).card ∧ ∃ t, t ∈ U p ∧ t ∈ U q ∧ t ∈ U v)

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro bounds config chart exclude X h on line cap K good size apart F E four hF hE
  by_cases few : E.card ≤ 6
  · exact Or.inl few
  have many : 7 ≤ E.card := by omega
  let D := Finset.univ.image fun i => X.filter (on (K i))
  have dis (i j) (ne : i ≠ j) : Disjoint (X.filter (on (K i))) (X.filter (on (K j))) := by
    rw [Finset.disjoint_left]
    intro x a b
    exact apart i j ne x (Finset.mem_filter.mp a).1 (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2
  have inj : Function.Injective fun i => X.filter (on (K i)) := by
    intro i j eq
    by_contra ne
    have d := dis i j ne
    rw [show X.filter (on (K i)) = X.filter (on (K j)) from eq, disjoint_self] at d
    have := size j
    rw [d] at this
    simp at this
  have three : D.card = 3 := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  have lines : ∀ L ∈ D, line L ∧ L.card = 7 := by
    intro L hL
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hL
    exact ⟨⟨K i, good i, rfl⟩, size i⟩
  have pair : ∀ L ∈ D, ∀ M ∈ D, L ≠ M → Disjoint L M := by
    intro L hL M hM ne
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hM
    exact dis i j (fun e => ne (by rw [e]))
  obtain ⟨A,B,C,out⟩ := chart X D three lines pair
    (bounds X h cap K good size apart F E four hF hE many)
    (config X h cap K good size apart F E four hF hE many)
  rcases out with ⟨a,b,c,m,x,y,z,pts⟩ | ⟨u,x,y,z,pts⟩
  · refine Or.inr ⟨A,B,C,a,b,c,m,x,y,z,?_⟩
    rcases pts with ⟨Q,q4,all⟩ | shared
    · refine Or.inl ⟨Q,q4,fun p hp => ?_⟩
      obtain ⟨nz,n⟩ := all p hp
      exact ⟨left_ne_zero_of_mul nz,right_ne_zero_of_mul nz,n⟩
    · exact Or.inr shared
  · exact absurd pts (exclude A B C u x y z)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
