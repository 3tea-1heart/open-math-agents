import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-!
# A smaller coordinate range for the positive-product grid

Each additive equality has a difference in each of two blocks of six
coordinates. After fixing one difference, only 11 choose 6 terms can
contribute to the determinant. The terms are incidence minors.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
open Finset
open scoped Classical

def H1 : Prop :=
 ∀ X Y : Fin 7 → ℚ, Function.Injective X →
 (∀ A B : Fin 7 → Fin (2*5^6+1),
   (∀ m n z, X m + Y n = X z + Y z → ((A m).val : ℚ) + (B n).val = (A z).val + (B z).val) →
   A 0 = A 1 → ∀ m, A m = A 0 ∧ B m = B 0) →
 ∃ (A B : Fin 7 → Fin 463) (d u v : ℚ), d ≠ 0 ∧
   (∀ m, ((A m).val : ℚ) = d * X m + u) ∧ (∀ m, ((B m).val : ℚ) = d * Y m + v)

def H2 : Prop :=
 let Good := fun X Y : Fin 7 → ℚ =>
  ∃ i k j l p q u v : Fin 7,
  let w := fun m n => (Y l - Y j)*X m + (X i - X k)*Y n
  let t₀ := w u v
  let C := insert t₀ ((univ \ {p,q}).image (fun m => w m m))
  let L := w p p + w q q - t₀
  let D := (w p p-L)*(w q q-L)
  let E := fun m n z => X m + Y n = X z + Y z
  let T := fun t m n z => E m n z ∧ w m n ≠ t ∧
    (w m n ∈ C ∨ (w m n-L)*(t-w m n) = D)
  let R := fun t m n z => T t m n z ∧ ∀ x ∈ C, x ≠ t → x ≠ w m n →
    ∃ f g h, f ≠ m ∧ g ≠ n ∧ h ≠ z ∧ T t f g h ∧ w f g = x
  let B := fun x => ∃ t ∈ C, ∃ m n z, R t m n z ∧ w m n = x
  Function.Injective X ∧ Function.Injective Y ∧
  6 ≤ (univ.image (fun m => X m + Y m)).card ∧
  i ≠ k ∧ j ≠ l ∧ X i + Y j ≠ X k + Y l ∧ p ≠ q ∧
  C.card = 6 ∧ (∀ m, w m m ≠ t₀) ∧ 0 < D ∧
  (∀ A B : Fin 7 → Fin (2*5^6+1),
    (∀ m n z, E m n z → ((A m).val : ℚ) + (B n).val = (A z).val + (B z).val) →
    A 0 = A 1 → ∀ m, A m = A 0 ∧ B m = B 0) ∧
  (∀ t ∈ C, ∃ f g h m n z, f ≠ m ∧ g ≠ n ∧ h ≠ z ∧ R t f g h ∧ R t m n z ∧
    (w f g-L)+(w m n-L)=t-L ∧ (w f g-L)*(w m n-L)=D) ∧
  (∀ c d : ℚ, d ≠ 0 → ¬∀ x, B x → ∃ h : Fin 26, d*x+c = h.val) ∧
  (∀ t ∈ C, ∀ m, (∃ n z, R t m n z) ∧ (∃ n z, R t n m z) ∧ (∃ n z, R t n z m)) ∧
  (∀ m, ∃ t ∈ C, ∃ n z, R t m n z ∧ n ≠ m)
 ∀ (X Y : Fin 7 → ℚ) (d u v : ℚ), d ≠ 0 → Good X Y →
   Good (fun m => d * X m + u) (fun m => d * Y m + v)

def H3 : Prop :=
 ¬ ∃ (a b : Fin 7 → Fin 463) (i k j l p q u v : Fin 7),
  let X := fun m => ((a m).val : ℚ)
  let Y := fun m => ((b m).val : ℚ)
  let w := fun m n => (Y l - Y j)*X m + (X i - X k)*Y n
  let t₀ := w u v
  let C := insert t₀ ((univ \ {p,q}).image (fun m => w m m))
  let L := w p p + w q q - t₀
  let D := (w p p-L)*(w q q-L)
  let E := fun m n z => X m + Y n = X z + Y z
  let T := fun t m n z => E m n z ∧ w m n ≠ t ∧
    (w m n ∈ C ∨ (w m n-L)*(t-w m n) = D)
  let R := fun t m n z => T t m n z ∧ ∀ x ∈ C, x ≠ t → x ≠ w m n →
    ∃ f g h, f ≠ m ∧ g ≠ n ∧ h ≠ z ∧ T t f g h ∧ w f g = x
  let B := fun x => ∃ t ∈ C, ∃ m n z, R t m n z ∧ w m n = x
  Function.Injective X ∧ Function.Injective Y ∧
  6 ≤ (univ.image (fun m => X m + Y m)).card ∧
  i ≠ k ∧ j ≠ l ∧ X i + Y j ≠ X k + Y l ∧ p ≠ q ∧
  C.card = 6 ∧ (∀ m, w m m ≠ t₀) ∧ 0 < D ∧
  (∀ A B : Fin 7 → Fin (2*5^6+1),
    (∀ m n z, E m n z → ((A m).val : ℚ) + (B n).val = (A z).val + (B z).val) →
    A 0 = A 1 → ∀ m, A m = A 0 ∧ B m = B 0) ∧
  (∀ t ∈ C, ∃ f g h m n z, f ≠ m ∧ g ≠ n ∧ h ≠ z ∧ R t f g h ∧ R t m n z ∧
    (w f g-L)+(w m n-L)=t-L ∧ (w f g-L)*(w m n-L)=D) ∧
  (∀ c d : ℚ, d ≠ 0 → ¬∀ x, B x → ∃ h : Fin 26, d*x+c = h.val) ∧
  (∀ t ∈ C, ∀ m, (∃ n z, R t m n z) ∧ (∃ n z, R t n m z) ∧ (∃ n z, R t n z m)) ∧
  (∀ m, ∃ t ∈ C, ∃ n z, R t m n z ∧ n ≠ m)

theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro shrink transfer exclude
  rintro ⟨a,b,i,k,j,l,p,q,u,v,h⟩
  let X := fun m => ((a m).val : ℚ)
  let Y := fun m => ((b m).val : ℚ)
  obtain ⟨A,B,d,t,s,nd,hA,hB⟩ := shrink X Y h.1 h.2.2.2.2.2.2.2.2.2.2.1
  apply exclude
  refine ⟨A,B,?_⟩
  have e := transfer X Y d t s nd ⟨i,k,j,l,p,q,u,v,h⟩
  rw [← funext hA, ← funext hB] at e
  exact e
end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
