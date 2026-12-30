import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

-- Reduction Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1 of step Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2
-- Credit: @ThatServerGuy

/-
# Two-centre tests and the five-centre extension

First exclude a five-clique, using the size bound at degree nine and
the independent spoke choices at degree eight. For two adjacent centres,
a family of feasible projections at one end would force the same pair
at the other end. The second hypothesis excludes these rigid choices.

It remains to find two four-cliques sharing a triangle. The third
hypothesis states precisely the needed incidence and bipartiteness
conditions, using only restrictions at one and two centres. The last
hypothesis extends across all five vertices of this configuration.
The finite checks in these arguments are separate Lean certificates.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop := ∀ (n : ℕ) (J : SimpleGraph (Fin n)),
  let V := Fin n
  let P := fun v => univ.filter (J.Adj v)
  let q := fun v => (P v).card
  let M := fun v => ∑ x ∈ P v, ((P v).filter (J.Adj x)).card
  (∀ v, (P v).Nonempty → q v = 8 ∨ (q v = 9 ∧ M v ≤ 27)) →
  (∀ x y, J.Adj x y → ∃ a b, J.Adj x a ∧ J.Adj y a ∧ J.Adj x b ∧ J.Adj y b ∧
      a ≠ b ∧ ¬ J.Adj a b) →
  (∃ D : Finset (Finset V), (∀ t ∈ D, J.IsBigMaximalClique t) ∧
    ∀ x y, J.Adj x y → ∃ R : SimpleGraph V, R ≤ J ∧ R.CliqueFree 3 ∧
      (∀ t ∈ D, x ∉ t → ∃ a ∈ t, ∃ b ∈ t, R.Adj a b) ∧
      ∀ C : Finset V, x ∈ C → C.card ≤ 5 →
        ∀ F : SimpleGraph V, F ≤ J → F.CliqueFree 3 →
          (∀ a ∉ C, ∀ b ∉ C, R.Adj a b → F.Adj a b) →
          ∃ t ∈ D, (t ∩ C).Nonempty ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ F.Adj a b) →
  J.CliqueFree 5

def H2 : Prop := ∀ (n : ℕ) (J : SimpleGraph (Fin n)),
  let V := Fin n
  let P := fun v => univ.filter (J.Adj v)
  let q := fun v => (P v).card
  let M := fun v => ∑ x ∈ P v, ((P v).filter (J.Adj x)).card
  (∀ v, (P v).Nonempty → q v = 8 ∨ (q v = 9 ∧ M v ≤ 27)) →
  (∀ v u, J.Adj v u → 2 ≤ ((P v).filter (J.Adj u)).card) →
  ∀ (D : Finset (Finset V)), (∀ A ∈ D, J.IsBigMaximalClique A) →
  ∀ (x : V) (R : SimpleGraph V), R ≤ J → R.CliqueFree 3 →
    (∀ A ∈ D, x ∉ A → ∃ i ∈ A, ∃ j ∈ A, R.Adj i j) →
    (∀ C : Finset V, x ∈ C → C.card ≤ 2 →
      ∀ F : SimpleGraph V, F ≤ J → F.CliqueFree 3 →
        (∀ i ∉ C, ∀ j ∉ C, R.Adj i j → F.Adj i j) →
        ∃ A ∈ D, (A ∩ C).Nonempty ∧ ∀ i ∈ A, ∀ j ∈ A, ¬ F.Adj i j) →
  ∀ v a b c t, J.Adj x v →
    let N := (P v).erase x
    let S := (P x).erase v
    let B := N.filter (J.Adj x)
    let independent := fun W : Finset V => ∀ i ∈ W, ∀ j ∈ W, ¬ R.Adj i j
    let demands := (D.filter (fun A => x ∈ A ∧ v ∉ A ∧ independent (A.erase x))).image
      (fun A => A.erase x)
    let choice := fun W : Finset V => ∃ L, L ⊆ S ∧ independent L ∧
      (∀ Y ∈ demands, (Y ∩ L).Nonempty) ∧ L ∩ B = W
    ((B = {a,b,t} ∧ c = a) ∨ (B = {a,b,c,t} ∧ c ∉ ({a,b,t} : Finset V))) →
    J.Adj a b → (J.Adj a c → R.Adj a c) → (c ≠ a → ¬ J.Adj b c) →
    (∀ z ∈ B, ¬ J.Adj t z) →
    choice {a} → (c = a → choice {b}) → (c ≠ a → choice {b,c}) →
    (c ≠ a → ¬ J.Adj a c → choice {a,t}) → False

def H3 : Prop := ∀ (n : ℕ) (J : SimpleGraph (Fin n)),
  let V := Fin n
  let P := fun v => univ.filter (J.Adj v)
  let q := fun v => (P v).card
  let M := fun v => ∑ x∈P v, ((P v).filter (J.Adj x)).card
  let hi := fun v => ((P v).filter fun x => 9≤q x).card
  (∀ v u, J.Adj v u → 2≤((P v).filter (J.Adj u)).card) ∧
  (∀ v, (P v).Nonempty → 8≤q v ∧ 2*q v + 2≤M v) →
  (∀ v, q v≤8 ∨ (q v=9 ∧ M v + hi v≤27)) →
  (∀ x y, J.Adj x y → ∃ a b, J.Adj x a ∧ J.Adj y a ∧ J.Adj x b ∧ J.Adj y b ∧
  a≠b ∧ ¬ J.Adj a b) ∧
  (∀ x y, J.Adj x y → ((P x).filter (J.Adj y)).card + 3≤q x) ∧
  (∃ v, q v=8 ∧ 24 < M v ∧ ∃ a b c, J.Adj v a ∧ J.Adj v b ∧ J.Adj v c ∧
  J.Adj a b ∧ J.Adj a c ∧ J.Adj b c) →
  J.CliqueFree 5 →
  (∃ D : Finset (Finset V), (∀ t∈D, J.IsBigMaximalClique t) ∧
  ∀ x y, J.Adj x y → ∃ R : SimpleGraph V, R≤J ∧ R.CliqueFree 3 ∧
  (∀ t∈D, x∉t → ∃ a∈t, ∃ b∈t, R.Adj a b) ∧
  (∀ C : Finset V, x∈C → C.card≤2 →
  ∀ F : SimpleGraph V, F≤J → F.CliqueFree 3 →
  (∀ i∉C, ∀ j∉C, R.Adj i j → F.Adj i j) →
  ∃ A∈D, (A∩C).Nonempty ∧ ∀ i∈A, ∀ j∈A, ¬ F.Adj i j) ∧
  (∀ v a b c t, J.Adj x v →
  let N := (P v).erase x
  let S := (P x).erase v
  let B := N.filter (J.Adj x)
  let ind := fun W : Finset V => ∀ i∈W, ∀ j∈W, ¬ R.Adj i j
  let U := (D.filter (fun A => x∈A ∧ v∉A ∧ ind (A.erase x))).image (fun A => A.erase x)
  let ok := fun W : Finset V => ∃ L, L ⊆ S ∧ ind L ∧
    (∀ Y∈U, (Y∩L).Nonempty) ∧ L∩B=W
  ((B={a,b,t} ∧ c=a) ∨ (B={a,b,c,t} ∧ c∉({a,b,t} : Finset V))) →
  J.Adj a b → (J.Adj a c → R.Adj a c) → (c≠a → ¬ J.Adj b c) →
  (∀ z∈B, ¬ J.Adj t z) →
  ok {a} → (c=a → ok {b}) → (c≠a → ok {b,c}) →
  (c≠a → ¬ J.Adj a c → ok {a,t}) → False)) →
  ∃ T Q : Finset V,
  T.card=3 ∧ Q.card=5 ∧ T ⊆ Q ∧
  (∀ x∈T, ∀ y∈Q, x≠y → J.Adj x y) ∧
  (∀ x∈Q, ∀ y∈Q, J.Adj x y → x∈T ∨ y∈T) ∧
  (∀ x∈T, ∀ y∈Q, x≠y → ∀ z∉Q, ∀ w∉Q,
  J.Adj x z → J.Adj y z → J.Adj x w → J.Adj y w → z=w) ∧
  (∀ x∈T, let A := (univ.filter (J.Adj x)) \ Q
  A.card=4 ∨ ∃ l : V → Prop, ∀ a∈A, ∀ b∈A, J.Adj a b → (l a ↔ ¬ l b))

def H4 : Prop := ∀ (n : ℕ) (J : SimpleGraph (Fin n)),
  let V := Fin n
  (∀ x y, J.Adj x y → ∃ a b, J.Adj x a ∧ J.Adj y a ∧ J.Adj x b ∧ J.Adj y b ∧
      a ≠ b ∧ ¬ J.Adj a b) →
  (∃ D : Finset (Finset V), (∀ t ∈ D, J.IsBigMaximalClique t) ∧
    ∀ x y, J.Adj x y → ∃ R : SimpleGraph V, R ≤ J ∧ R.CliqueFree 3 ∧
      (∀ t ∈ D, x ∉ t → ∃ a ∈ t, ∃ b ∈ t, R.Adj a b) ∧
      ∀ C : Finset V, x ∈ C → C.card ≤ 5 →
        ∀ F : SimpleGraph V, F ≤ J → F.CliqueFree 3 →
          (∀ a ∉ C, ∀ b ∉ C, R.Adj a b → F.Adj a b) →
          ∃ t ∈ D, (t ∩ C).Nonempty ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ F.Adj a b) →
  ∀ T Q : Finset V,
  (T.card = 3 ∧ Q.card = 5 ∧ T ⊆ Q ∧
  (∀ x ∈ T, ∀ y ∈ Q, x ≠ y → J.Adj x y) ∧
  (∀ x ∈ Q, ∀ y ∈ Q, J.Adj x y → x ∈ T ∨ y ∈ T) ∧
  (∀ x ∈ T, ∀ y ∈ Q, x ≠ y → ∀ z ∉ Q, ∀ w ∉ Q,
    J.Adj x z → J.Adj y z → J.Adj x w → J.Adj y w → z = w) ∧
  (∀ x ∈ T, let A := (univ.filter (J.Adj x)) \ Q
    A.card = 4 ∨ ∃ l : V → Prop, ∀ a ∈ A, ∀ b ∈ A, J.Adj a b → (l a ↔ ¬ l b))) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro five restrict force extend n J V P q M high data low facts
  obtain ⟨two,many⟩ := data
  obtain ⟨sep,bound,rich,block⟩ := facts
  have sizes (v) (ne : (P v).Nonempty) : q v = 8 ∨ (q v = 9 ∧ M v ≤ 27) := by
    have := many v ne
    have := low v
    omega
  have no5 := five n J sizes sep block
  apply Exists.elim (force n J ⟨two,many⟩ low ⟨sep,bound,rich⟩ no5 ?_)
  · rintro T ⟨Q,shape⟩
    exact extend n J sep block T Q shape
  obtain ⟨D,good,blocked⟩ := block
  refine ⟨D,good,?_⟩
  intro x y xy
  obtain ⟨R,sub,tf,hit,none⟩ := blocked x y xy
  have pair (C : Finset V) (hx : x ∈ C) (c : C.card ≤ 2) :=
    none C hx (c.trans (by decide))
  exact ⟨R,sub,tf,hit,pair,restrict n J sizes two D good x R sub tf hit pair⟩

end OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
