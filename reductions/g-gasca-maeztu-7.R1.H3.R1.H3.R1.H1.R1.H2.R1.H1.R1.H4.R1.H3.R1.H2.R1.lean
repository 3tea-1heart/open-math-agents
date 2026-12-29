import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/-!
# Projected lattice width and local tests for the positive-product grid

Write (m,n,z) for the incidence X m + Y n = X z + Y z. Fix an
omitted level t. Every incidence of the corresponding matching either
hits a different target or lies at a root of the spare quadratic. Each
other required target has to be hit in a different row, column and
symbol slot. These are separate local tests and involve no search for
a matching. Both spares must pass and every row, column and symbol slot
must pass somewhere.

The spare product is positive. In integer coordinates the absolute
distances to the centre are sums of factor pairs of a common integer.
Six different targets require more than 26 consecutive lattice sites
among the available projections. This bound applies after any affine
rescaling.

Original statement by @thatoneguy006.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
open Finset
open scoped Classical

/-- Six same-sign factorizations with distinct sums require lattice width at least 26. -/
def H1 : Prop :=
 ∀ C : Finset ℚ, C.card = 6 → ∀ L D : ℚ, 0 < D →
 (∀ t ∈ C, ∃ i j k : Fin 26, t = (i.val : ℚ) ∧
   (j.val-L)+(k.val-L)=t-L ∧ (j.val-L)*(k.val-L)=D) → False

/-- Every fitting matching supplies locally compatible incidences and two spare slots. -/
def H2 : Prop :=
 ∀ (E : Fin 7 → Fin 7 → Fin 7 → Prop) (w : Fin 7 → Fin 7 → ℚ)
   (C : Finset ℚ) (L D t : ℚ) (P : Equiv.Perm (Fin 7)),
  let T := fun t m n z => E m n z ∧ w m n ≠ t ∧
    (w m n ∈ C ∨ (w m n-L)*(t-w m n) = D)
  let R := fun t m n z => T t m n z ∧ ∀ x ∈ C, x ≠ t → x ≠ w m n →
    ∃ f g h, f ≠ m ∧ g ≠ n ∧ h ≠ z ∧ T t f g h ∧ w f g = x
  (∃ S : Equiv.Perm (Fin 7), ∀ m, E m (P m) (S m)) →
  (∀ m, w m (P m) ≠ t) →
  (∃ g h : Fin 7, g ≠ h ∧ (univ \ {g,h}).image (fun m => w m (P m)) = C.erase t ∧
    (w g (P g)-L)+(w h (P h)-L)=t-L ∧ (w g (P g)-L)*(w h (P h)-L)=D) →
  (∀ x ∈ C, x ≠ t → ∃ m n z, R t m n z ∧ w m n = x) ∧
  (∃ f g h m n z, f ≠ m ∧ g ≠ n ∧ h ≠ z ∧ R t f g h ∧ R t m n z ∧
    (w f g-L)+(w m n-L)=t-L ∧ (w f g-L)*(w m n-L)=D) ∧
  (∀ m, (∃ n z, R t m n z) ∧ (∃ n z, R t n m z) ∧ (∃ n z, R t n z m)) ∧
  (∀ m, ∃ z, R t m (P m) z)

/-- A finite exclusion using local incidence tests instead of permutations. -/
def H3 : Prop :=
 ¬ ∃ (a b : Fin 7 → Fin (2 * 5^6 + 1)) (i k j l p q u v : Fin 7),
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

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  rintro width localTest exclude ⟨a,b,i,k,j,l,p,q,u,v,hX,hY,hZ,ik,jl,neq,pq,hC,diag,pos,rigid,_,allfit,moves⟩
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
  choose! P hP using allfit
  have data (t : ℚ) (ht : t ∈ C) :=
    localTest E w C L D t (P t) (hP t ht).1 (hP t ht).2.1 (hP t ht).2.2
  apply exclude
  refine ⟨a,b,i,k,j,l,p,q,u,v,hX,hY,hZ,ik,jl,neq,pq,hC,diag,pos,rigid,
    fun t ht => (data t ht).2.1, ?_, fun t ht => (data t ht).2.2.1, ?_⟩
  · intro c d hd enc
    let F : ℚ → ℚ := fun x => d*x+c
    have inj : Function.Injective F := fun _ _ e => mul_left_cancel₀ hd (add_right_cancel e)
    have size : (C.image F).card = 6 := (card_image_of_injective C inj).trans hC
    have hD : 0 < d^2*D := mul_pos (sq_pos_of_ne_zero hd) pos
    apply width _ size (F L) _ hD
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have diff : ∃ y ∈ C, y ≠ x := by
      have nz : 0 < (C.erase x).card := by rw [card_erase_of_mem hx,show C.card = 6 from hC]; decide
      obtain ⟨y,hy⟩ := card_pos.mp nz
      exact ⟨y,(mem_erase.mp hy).2,(mem_erase.mp hy).1⟩
    obtain ⟨y,hy,ne⟩ := diff
    obtain ⟨m,n,z,r,e⟩ := (data y hy).1 x hx ne.symm
    obtain ⟨i₁,e₁⟩ := enc x (show B x from ⟨y,hy,m,n,z,r,e⟩)
    obtain ⟨a₁,b₁,h,m,n,z,_,_,_,r₁,r₂,es,ep⟩ := (data x hx).2.1
    obtain ⟨i₂,e₂⟩ := enc (w a₁ b₁) (show B _ from ⟨x,hx,a₁,b₁,h,r₁,rfl⟩)
    obtain ⟨i₃,e₃⟩ := enc (w m n) (show B _ from ⟨x,hx,m,n,z,r₂,rfl⟩)
    refine ⟨i₁,i₂,i₃,e₁,?_,?_⟩
    · rw [← e₂,← e₃]; dsimp only [F]
      linear_combination d * es
    · rw [← e₂,← e₃]; dsimp only [F]
      linear_combination d^2 * ep
  · intro m
    obtain ⟨t,ht,Q,fit,ne⟩ := moves m
    obtain ⟨z,hz⟩ := (localTest E w C L D t Q fit.1 fit.2.1 fit.2.2).2.2.2 m
    exact ⟨t,ht,Q m,z,hz,ne⟩
end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
