import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# The parallel grid for four disjoint traces of sizes 7, 7, 6, 6

Number the rows and columns by one matching. The opposite family of six
parallel graphs fixes a multiset of seven intercepts: the seventh follows
from the sum. This gives the additive permutations in the first step.

The second step replaces multiplication by a common real parameter with
two solutions of the same additive equations. All three coordinate orders
are preserved together or reversed together. The two extra intercepts
in a matching can be extra for no other matching.

Finally translate the four coordinate lists, leaving 24 differences.
Preserving their relevant order data requires only linear inequalities.
At a full-rank tight subsystem, Cramer's rule and the volume bound give
an integer realization with entries fitting in 29 bits. The last goal is entirely
finite and uses rational arithmetic only to compare the bounded entries.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
open Finset
open scoped Classical

/-- Normalize the six matchings of one family. -/
def H1 : Prop :=
  ∀ A B C D U : Finset (ℝ × ℝ), ∀ s t u v : ℝ × ℝ → ℝ, ∀ r w : ℝ,
    A.card = 7 → B.card = 7 → C.card = 6 → D.card = 6 →
    C ⊆ U → D ⊆ U → Disjoint C D →
    Set.InjOn s ↑A → Set.InjOn t ↑B → Set.InjOn (fun y => (u y,v y)) ↑U →
    (∀ y ∈ U, u y ≠ 0) →
    (∀ x ∈ C, ∃ f : ℝ × ℝ → ℝ × ℝ, A.image f = B ∧
      ∀ y ∈ U, (∃ p ∈ A, t (f p) = u y*s p + v y) ↔ y ≠ x) →
    (∀ y ∈ U, y ∈ C ↔ u y = r) → (∀ y ∈ D, u y = w) →
  ∃ (X Y : Fin 7 → ℝ) (c : Fin 6 → ℝ) (t : ℝ)
      (P S : Fin 6 → Equiv.Perm (Fin 7)),
    Function.Injective X ∧ Function.Injective Y ∧ Function.Injective c ∧
    t ≠ 0 ∧ t ≠ 1 ∧ P 0 = Equiv.refl _ ∧ S 0 = Equiv.refl _ ∧
    6 ≤ (univ.image (fun i => X i + Y i)).card ∧
    (∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) ∧
    (∀ h j, (∃ i, t * X i + Y (P h i) = c j) ↔ j ≠ h) ∧
    (∀ i, ∃ h, P h i ≠ i)

/-- Keep the finite order data and the prohibition on sharing extras. -/
def H2 : Prop :=
  (∃ (X Y : Fin 7 → ℝ) (c : Fin 6 → ℝ) (t : ℝ)
      (P S : Fin 6 → Equiv.Perm (Fin 7)),
    Function.Injective X ∧ Function.Injective Y ∧ Function.Injective c ∧
    t ≠ 0 ∧ t ≠ 1 ∧ P 0 = Equiv.refl _ ∧ S 0 = Equiv.refl _ ∧
    6 ≤ (univ.image (fun i => X i + Y i)).card ∧
    (∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) ∧
    (∀ h j, (∃ i, t * X i + Y (P h i) = c j) ↔ j ≠ h) ∧
    (∀ i, ∃ h, P h i ≠ i)) →
  ∃ (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ)
      (P S : Fin 6 → Equiv.Perm (Fin 7)) (pos : Bool),
    let twin := fun A B : Fin 7 → ℚ => ∀ i j, (A i = A j ↔ B i = B j) ∧
      (A i < A j → (pos = true → B i < B j) ∧ (pos = false → B j < B i))
    let u := fun h i => Z i + Y (P h i)
    let extra := fun h z => (∃ i, u h i = z) ∧
      ((∀ j, c j ≠ z) ∨ ∃ i j, i ≠ j ∧ u h i = z ∧ u h j = z)
    Function.Injective X ∧ Function.Injective Y ∧ Function.Injective c ∧
    Function.Injective (fun i => X i - Z i) ∧
    twin X Z ∧ twin Y W ∧ twin (fun i => X i + Y i) (fun i => Z i + W i) ∧
    P 0 = Equiv.refl _ ∧ S 0 = Equiv.refl _ ∧
    6 ≤ (univ.image (fun i => X i + Y i)).card ∧
    (∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) ∧
    (∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)) ∧
    (∀ h j, (∃ i, u h i = c j) ↔ j ≠ h) ∧
    (∀ i, ∃ h, P h i ≠ i) ∧
    (∀ h k, h ≠ k → ∀ i, extra h (u h i) → extra k (u h i) → False)

/-- Compress the two rational solutions to a bounded integer table.
The six targets are specified by cells realizing them. -/
def H3 : Prop :=
  let net := fun (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ)
      (P S : Fin 6 → Equiv.Perm (Fin 7)) (pos : Bool) =>
    let twin := fun A B : Fin 7 → ℚ => ∀ i j, (A i = A j ↔ B i = B j) ∧
      (A i < A j → (pos = true → B i < B j) ∧ (pos = false → B j < B i))
    let u := fun h i => Z i + Y (P h i)
    let extra := fun h z => (∃ i, u h i = z) ∧
      ((∀ j, c j ≠ z) ∨ ∃ i j, i ≠ j ∧ u h i = z ∧ u h j = z)
    Function.Injective X ∧ Function.Injective Y ∧ Function.Injective c ∧
    Function.Injective (fun i => X i - Z i) ∧
    twin X Z ∧ twin Y W ∧ twin (fun i => X i + Y i) (fun i => Z i + W i) ∧
    P 0 = Equiv.refl _ ∧ S 0 = Equiv.refl _ ∧
    6 ≤ (univ.image (fun i => X i + Y i)).card ∧
    (∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) ∧
    (∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)) ∧
    (∀ h j, (∃ i, u h i = c j) ↔ j ≠ h) ∧
    (∀ i, ∃ h, P h i ≠ i) ∧
    (∀ h k, h ≠ k → ∀ i, extra h (u h i) → extra k (u h i) → False)
  (∃ (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ)
      (P S : Fin 6 → Equiv.Perm (Fin 7)) (pos : Bool),
    net X Y Z W c P S pos) →
  ∃ (a : Fin 4 → Fin 7 → Fin (2 * 5^12 + 1))
      (pc : Fin 6 → Fin 7 × Fin 7)
      (P S : Fin 6 → Equiv.Perm (Fin 7)) (pos : Bool),
    let X := fun i => ((a 0 i).val : ℚ)
    let Y := fun i => ((a 1 i).val : ℚ)
    let Z := fun i => ((a 2 i).val : ℚ)
    let W := fun i => ((a 3 i).val : ℚ)
    let c := fun j => Z (pc j).1 + Y (pc j).2
    net X Y Z W c P S pos

/-- Exclude the bounded table. All quantified variables have finite domains. -/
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro norm lift bound empty X gc cap line unique a b c d la lb lc ld ha hb hc hd ab apart cd U s t u v si ti vi nz _ _ _ cover hpc hpd
  have sub {l : Finset (ℝ × ℝ)} (hl : line l) : l ⊆ X := by
    obtain ⟨_,_,rfl⟩ := hl
    exact filter_subset _ _
  have cu : c ⊆ U := fun _ hy => mem_sdiff.mpr
    ⟨sub lc hy,fun e => disjoint_left.mp apart e (mem_union_left _ hy)⟩
  have du : d ⊆ U := fun _ hy => mem_sdiff.mpr
    ⟨sub ld hy,fun e => disjoint_left.mp apart e (mem_union_right _ hy)⟩
  obtain ⟨r,pc⟩ := hpc
  obtain ⟨w,pd⟩ := hpd
  apply empty
  apply bound
  apply lift
  exact norm a b c d U s t u v r w ha hb hc hd cu du cd si ti vi nz
    (fun x hx => cover x (mem_union_left _ hx)) pc (fun y hy => (pd y (du hy)).mp hy)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
