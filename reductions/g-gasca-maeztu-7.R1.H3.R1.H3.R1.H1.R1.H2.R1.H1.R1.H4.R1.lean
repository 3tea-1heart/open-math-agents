import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# A finite slope test for the parallel grid

A target occurring on only one row forces a fixed cell in five of the six
matchings. Cancellation of row, column and symbol incidences bounds the
number of such rows by three. Thus three targets need multiple cells.

The additive equations have two translation directions. Fix the first
row difference to remove the scaling direction. A nonconstant solution
after this normalization is already witnessed with 15-bit labels.
Otherwise two cells of the same target determine the slope on a pair
of 15-bit tables. Clearing the denominator
leaves two small tables and a slope chosen from their cells.
The other case needs two linearly independent solutions of the additive
equations after translation. Both remaining problems have finite domains.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
open Finset
open scoped Classical

/-- At least three targets are attained in different rows. -/
def H1 : Prop :=
  ∀ (X Y Z : Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (P S : Fin 6 → Equiv.Perm (Fin 7)),
  Function.Injective X → Function.Injective c →
  (∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) →
  (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) →
  3 ≤ (univ.filter fun j => ∃ (b d : Fin 6) (i k : Fin 7), i ≠ k ∧
    Z i + Y (P b i) = c j ∧ Z k + Y (P d k) = c j).card

/-- Find a slope from the used cells preserving every intercept equality. -/
def H2 : Prop :=
  ∀ (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (P S : Fin 6 → Equiv.Perm (Fin 7)),
  Function.Injective X → Function.Injective Y → Function.Injective Z →
  Function.Injective (fun i => X i - Z i) →
  6 ≤ (univ.image (fun i => X i + Y i)).card →
  (∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) →
  ((∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)) ∧
    (∀ i j, X i + Y i = X j + Y j → Z i + W i = Z j + W j)) →
  (3 ≤ (univ.filter fun j => ∃ (b d : Fin 6) (i k : Fin 7), i ≠ k ∧
    Z i + Y (P b i) = c j ∧ Z k + Y (P d k) = c j).card) →
  (∀ a b : Fin 7 → Fin (2 * 5^6 + 1),
      let A := fun i => ((a i).val : ℚ)
      let B := fun i => ((b i).val : ℚ)
      ((∀ h i, A i + B (P h i) = A (S h i) + B (S h i)) ∧
       (∀ i j, X i + Y i = X j + Y j → A i + B i = A j + B j)) →
      a 0 = a 1 → ∀ i, a i = a 0 ∧ b i = b 0) →
  ∃ a b : Fin 7 → Fin (2 * 5^6 + 1),
    let A := fun i => ((a i).val : ℚ)
    let B := fun i => ((b i).val : ℚ)
    Function.Injective A ∧ Function.Injective B ∧
    6 ≤ (univ.image (fun i => A i + B i)).card ∧
    (∀ h i, A i + B (P h i) = A (S h i) + B (S h i)) ∧
    (∀ i j, X i + Y i = X j + Y j → A i + B i = A j + B j) ∧
    ∃ (b d : Fin 6) (i k : Fin 7), i ≠ k ∧ P b i ≠ P d k ∧
    A i + B (P b i) ≠ A k + B (P d k) ∧
    let s := B (P d k) - B (P b i)
    let r := A i - A k
    let w := fun p q => s * A p + r * B q
    ∀ p q m n, (Z p + Y q = Z m + Y n ↔ w p q = w m n)

/-- Exclude rigid label systems with slopes from pairs of used cells. -/
def H3 : Prop :=
  ¬ (∃ (a b : Fin 7 → Fin (2 * 5^6 + 1)) (pc : Fin 6 → Fin 7 × Fin 7)
      (P S : Fin 6 → Equiv.Perm (Fin 7)) (g d : Fin 6) (i k : Fin 7),
    let X := fun p => ((a p).val : ℚ)
    let Y := fun p => ((b p).val : ℚ)
    let s := Y (P d k) - Y (P g i)
    let r := X i - X k
    let w := fun p q => s * X p + r * Y q
    let c := fun j => w (pc j).1 (pc j).2
    (∀ a b : Fin 7 → Fin (2 * 5^6 + 1),
      let A := fun i => ((a i).val : ℚ)
      let B := fun i => ((b i).val : ℚ)
      ((∀ h i, A i + B (P h i) = A (S h i) + B (S h i)) ∧
       (∀ i j, X i + Y i = X j + Y j → A i + B i = A j + B j)) →
      a 0 = a 1 → ∀ i, a i = a 0 ∧ b i = b 0) ∧
    Function.Injective X ∧ Function.Injective Y ∧ Function.Injective c ∧
    i ≠ k ∧ P g i ≠ P d k ∧ X i + Y (P g i) ≠ X k + Y (P d k) ∧
    P 0 = Equiv.refl _ ∧ S 0 = Equiv.refl _ ∧
    6 ≤ (univ.image (fun i => X i + Y i)).card ∧
    (∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) ∧
    (∀ h j, (∃ i, w i (P h i) = c j) ↔ j ≠ h) ∧
    (∀ i, ∃ h, P h i ≠ i) ∧
    3 ≤ (univ.filter fun j => ∃ (b d : Fin 6) (i k : Fin 7), i ≠ k ∧
      w i (P b i) = c j ∧ w k (P d k) = c j).card)

/-- Exclude a nonconstant solution fixing the first two row labels equal. -/
def H4 : Prop :=
  ¬ (∃ (a : Fin 4 → Fin 7 → Fin (2 * 5^12 + 1))
      (pc : Fin 6 → Fin 7 × Fin 7)
      (P S : Fin 6 → Equiv.Perm (Fin 7)) (pos : Bool),
    let X := fun i => ((a 0 i).val : ℚ)
    let Y := fun i => ((a 1 i).val : ℚ)
    let Z := fun i => ((a 2 i).val : ℚ)
    let W := fun i => ((a 3 i).val : ℚ)
    let c := fun j => Z (pc j).1 + Y (pc j).2
    let twin := fun A B : Fin 7 → ℚ => ∀ i j, (A i = A j ↔ B i = B j) ∧
      (A i < A j → (pos = true → B i < B j) ∧ (pos = false → B j < B i))
    let u := fun h i => Z i + Y (P h i)
    let extra := fun h z => (∃ i, u h i = z) ∧
      ((∀ j, c j ≠ z) ∨ ∃ i j, i ≠ j ∧ u h i = z ∧ u h j = z)
    ¬ (∀ a b : Fin 7 → Fin (2 * 5^6 + 1),
      let A := fun i => ((a i).val : ℚ)
      let B := fun i => ((b i).val : ℚ)
      ((∀ h i, A i + B (P h i) = A (S h i) + B (S h i)) ∧
       (∀ i j, X i + Y i = X j + Y j → A i + B i = A j + B j)) →
      a 0 = a 1 → ∀ i, a i = a 0 ∧ b i = b 0) ∧
    (3 ≤ (univ.filter fun j => ∃ (b d : Fin 6) (i k : Fin 7), i ≠ k ∧
    Z i + Y (P b i) = c j ∧ Z k + Y (P d k) = c j).card) ∧
    Function.Injective X ∧ Function.Injective Y ∧ Function.Injective c ∧
    Function.Injective (fun i => X i - Z i) ∧
    twin X Z ∧ twin Y W ∧ twin (fun i => X i + Y i) (fun i => Z i + W i) ∧
    P 0 = Equiv.refl _ ∧ S 0 = Equiv.refl _ ∧
    6 ≤ (univ.image (fun i => X i + Y i)).card ∧
    (∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) ∧
    (∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)) ∧
    (∀ h j, (∃ i, u h i = c j) ↔ j ≠ h) ∧
    (∀ i, ∃ h, P h i ≠ i) ∧
    (∀ h k, h ≠ k → ∀ i, extra h (u h i) → extra k (u h i) → False))

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
  rintro count slope rigid free ⟨a,pc,P,S,pos,xi,yi,ci,shift,rows,cols,diag,
    p0,s0,syms,add,add2,targets,changed,extra⟩
  let X := fun i => ((a 0 i).val : ℚ)
  let Y := fun i => ((a 1 i).val : ℚ)
  let Z := fun i => ((a 2 i).val : ℚ)
  let W := fun i => ((a 3 i).val : ℚ)
  let c := fun j => Z (pc j).1 + Y (pc j).2
  have rep := count X Y Z c P S xi ci add targets
  by_cases aff : ∀ a b : Fin 7 → Fin (2 * 5^6 + 1),
      let A := fun i => ((a i).val : ℚ)
      let B := fun i => ((b i).val : ℚ)
      ((∀ h i, A i + B (P h i) = A (S h i) + B (S h i)) ∧
       (∀ i j, X i + Y i = X j + Y j → A i + B i = A j + B j)) →
      a 0 = a 1 → ∀ i, a i = a 0 ∧ b i = b 0
  · have zi : Function.Injective Z := fun i j e => xi ((rows i j).1.mpr e)
    obtain ⟨x,y,xinj,yinj,symbols,inc,ties,g,d,i,k,ne,col,sym,eq⟩ :=
      slope X Y Z W c P S xi yi zi shift syms add
        ⟨add2,fun i j => (diag i j).1.mp⟩ rep aff
    apply rigid
    refine ⟨x,y,pc,P,S,g,d,i,k,?_,xinj,yinj,?_,ne,col,sym,p0,s0,symbols,inc,?_,changed,?_⟩
    · intro aa bb A B ok z
      exact aff aa bb ⟨ok.1,fun i j e => ok.2 i j (ties i j e)⟩ z
    · exact fun j l e => ci ((eq (pc j).1 (pc j).2 (pc l).1 (pc l).2).mpr e)
    · intro h j
      exact (exists_congr (fun p => (eq p (P h p) (pc j).1 (pc j).2).symm)).trans
        (targets h j)
    · apply rep.trans
      apply card_le_card
      intro j hj
      obtain ⟨b,f,p,q,pq,ep,eq'⟩ := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,b,f,p,q,pq,
        (eq p (P b p) (pc j).1 (pc j).2).mp ep,
        (eq q (P f q) (pc j).1 (pc j).2).mp eq'⟩
  · exact free ⟨a,pc,P,S,pos,aff,rep,xi,yi,ci,shift,rows,cols,diag,p0,s0,syms,add,add2,
      targets,changed,extra⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
