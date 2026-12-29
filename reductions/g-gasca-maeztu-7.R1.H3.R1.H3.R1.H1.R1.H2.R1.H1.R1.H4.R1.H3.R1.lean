import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-!
# A quadratic sieve for the rigid grid

Fix two coordinate lists and a slope. The zero matching identifies five targets
among the seven diagonal intercepts. Choose the sixth target off the diagonal.
This leaves two diagonal entries e and f. Write L for their sum minus the
sixth target and D for (e - L)(f - L).

All matchings have the same first and second moments because their row,
column and diagonal multisets agree. Consequently the two spare intercepts
for each omitted target t are forced: after subtracting L they have sum t - L
and product D. Neither can vanish since that would realise the omitted target.
This gives the two signs of the sieve. The discriminant must be a rational
square for every t. The matching tests are independent once the targets are fixed.

Original statement by @thatoneguy006.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
open Finset
open scoped Classical

theorem leftovers (C : Finset ℚ) (hc : C.card = 6) (t : ℚ) (ht : t ∈ C)
    (v : Fin 7 → ℚ) (cover : ∀ x ∈ C, x ≠ t → ∃ i, v i = x) :
    ∃ p q : Fin 7, p ≠ q ∧ (univ \ {p,q}).image v = C.erase t ∧
    ∀ F : ℚ → ℚ, (∑ i, F (v i)) + F t = F (v p) + F (v q) + ∑ x ∈ C, F x := by
  have sel : ∀ x ∈ C.erase t, ∃ i, v i = x := fun x hx =>
    cover x (mem_erase.mp hx).2 (mem_erase.mp hx).1
  choose! index hi using sel
  have inj : Set.InjOn index ↑(C.erase t) := by
    intro x hx y hy e
    rw [← hi x hx, ← hi y hy, e]
  let A := (C.erase t).image index
  have sz : (univ \ A).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    unfold A
    rw [card_image_iff.mpr inj, card_erase_of_mem ht, hc]
  obtain ⟨p, q, pq, eq⟩ := card_eq_two.mp sz
  refine ⟨p, q, pq, ?_, ?_⟩
  · have difference : univ \ {p,q} = A := by
      rw [← eq]; ext i; simp
    rw [difference]
    unfold A
    rw [image_image]
    ext x
    simp only [mem_image, Function.comp_apply]
    exact ⟨fun ⟨y,hy,e⟩ => ((hi y hy).symm.trans e) ▸ hy, fun hx => ⟨x,hx,hi x hx⟩⟩
  · intro F
    have sumA : (∑ i ∈ A, F (v i)) = ∑ x ∈ C.erase t, F x := by
      unfold A
      rw [sum_image inj]
      exact sum_congr rfl fun x hx => congrArg F (hi x hx)
    rw [← sum_sdiff (subset_univ A) (f := fun i => F (v i)), eq, sumA,
      sum_pair pq, ← add_sum_erase C F ht]
    ring

theorem moments (X Y : Fin 7 → ℚ) (s r : ℚ) (P S : Fin 6 → Equiv.Perm (Fin 7))
    (add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) (h : Fin 6) :
    let w := fun i j => s * X i + r * Y j
    (∑ i, w i (P h i)) = ∑ i, w i i ∧ (∑ i, (w i (P h i))^2) = ∑ i, (w i i)^2 := by
  dsimp only
  constructor
  · rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp (P h) (fun i => r * Y i)]
  · have e (i j : Fin 7) : (s * X i + r * Y j)^2 = s*r*(X i + Y j)^2 +
        s*(s-r)*(X i)^2 + r*(r-s)*(Y j)^2 := by ring
    simp only [e, sum_add_distrib, add]
    rw [Equiv.sum_comp (P h) (fun i => r*(r-s)*(Y i)^2),
      Equiv.sum_comp (S h) (fun i => s*r*(X i + Y i)^2)]

/-- Spare values straddle the centre. -/
def H1 : Prop :=
  ¬ ∃ (a b : Fin 7 → Fin (2 * 5^6 + 1)) (i k j l p q u v : Fin 7),
    let X := fun m => ((a m).val : ℚ)
    let Y := fun m => ((b m).val : ℚ)
    let s := Y l - Y j
    let r := X i - X k
    let w := fun m n => s * X m + r * Y n
    let t₀ := w u v
    let C := insert t₀ ((univ \ {p,q}).image (fun m => w m m))
    let L := w p p + w q q - t₀
    let D := (w p p - L)*(w q q - L)
    let fits := fun (t : ℚ) (P : Equiv.Perm (Fin 7)) =>
      (∃ S : Equiv.Perm (Fin 7), ∀ m, X m + Y (P m) = X (S m) + Y (S m)) ∧
      (∀ m, w m (P m) ≠ t) ∧
      ∃ g h : Fin 7, g ≠ h ∧ (univ \ {g,h}).image (fun m => w m (P m)) = C.erase t ∧
        (w g (P g) - L) + (w h (P h) - L) = t - L ∧
        (w g (P g) - L) * (w h (P h) - L) = D
    Function.Injective X ∧ Function.Injective Y ∧
    6 ≤ (univ.image (fun m => X m + Y m)).card ∧
    i ≠ k ∧ j ≠ l ∧ X i + Y j ≠ X k + Y l ∧ p ≠ q ∧
    C.card = 6 ∧ (∀ m, w m m ≠ t₀) ∧ D < 0 ∧
    (∀ A B : Fin 7 → Fin (2 * 5^6 + 1),
      let U := fun m => ((A m).val : ℚ)
      let V := fun m => ((B m).val : ℚ)
      (∀ m n z, X m + Y n = X z + Y z → U m + V n = U z + V z) →
      A 0 = A 1 → ∀ m, A m = A 0 ∧ B m = B 0) ∧
    (∀ t ∈ C, ∃ d : ℚ, d^2 = (t - L)^2 - 4*D) ∧
    (∀ t ∈ C, ∃ P, fits t P) ∧
    (∀ m, ∃ t ∈ C, ∃ P, fits t P ∧ P m ≠ m)

/-- Spare values lie on the same side of the centre. -/
def H2 : Prop :=
  ¬ ∃ (a b : Fin 7 → Fin (2 * 5^6 + 1)) (i k j l p q u v : Fin 7),
    let X := fun m => ((a m).val : ℚ)
    let Y := fun m => ((b m).val : ℚ)
    let s := Y l - Y j
    let r := X i - X k
    let w := fun m n => s * X m + r * Y n
    let t₀ := w u v
    let C := insert t₀ ((univ \ {p,q}).image (fun m => w m m))
    let L := w p p + w q q - t₀
    let D := (w p p - L)*(w q q - L)
    let fits := fun (t : ℚ) (P : Equiv.Perm (Fin 7)) =>
      (∃ S : Equiv.Perm (Fin 7), ∀ m, X m + Y (P m) = X (S m) + Y (S m)) ∧
      (∀ m, w m (P m) ≠ t) ∧
      ∃ g h : Fin 7, g ≠ h ∧ (univ \ {g,h}).image (fun m => w m (P m)) = C.erase t ∧
        (w g (P g) - L) + (w h (P h) - L) = t - L ∧
        (w g (P g) - L) * (w h (P h) - L) = D
    Function.Injective X ∧ Function.Injective Y ∧
    6 ≤ (univ.image (fun m => X m + Y m)).card ∧
    i ≠ k ∧ j ≠ l ∧ X i + Y j ≠ X k + Y l ∧ p ≠ q ∧
    C.card = 6 ∧ (∀ m, w m m ≠ t₀) ∧ 0 < D ∧
    (∀ A B : Fin 7 → Fin (2 * 5^6 + 1),
      let U := fun m => ((A m).val : ℚ)
      let V := fun m => ((B m).val : ℚ)
      (∀ m n z, X m + Y n = X z + Y z → U m + V n = U z + V z) →
      A 0 = A 1 → ∀ m, A m = A 0 ∧ B m = B 0) ∧
    (∀ t ∈ C, ∃ d : ℚ, d^2 = (t - L)^2 - 4*D) ∧
    (∀ t ∈ C, ∃ P, fits t P) ∧
    (∀ m, ∃ t ∈ C, ∃ P, fits t P ∧ P m ≠ m)

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  rintro neg pos ⟨a,b,pc,P,S,g,d,i,k,rigid,xi,yi,ci,ik,jl,diff,p0,_,size,add,hit,move,_⟩
  let X := fun m => ((a m).val : ℚ)
  let Y := fun m => ((b m).val : ℚ)
  let s := Y (P d k) - Y (P g i)
  let r := X i - X k
  let w := fun m n => s * X m + r * Y n
  let c := fun z => w (pc z).1 (pc z).2
  let C := univ.image c
  have hc : C.card = 6 := by rw [show C = _ from rfl, card_image_of_injective _ ci, card_univ, Fintype.card_fin]
  have inC : ∀ z, c z ∈ C := fun z => mem_image_of_mem _ (mem_univ z)
  have rest (z : Fin 6) := leftovers C hc (c z) (inC z) (fun m => w m (P z m)) (by
    intro x hx ne
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact (hit z j).mpr (fun eq => ne (congrArg c eq)))
  have no (z : Fin 6) (m : Fin 7) : w m (P z m) ≠ c z :=
    fun h => (hit z z).mp ⟨m,h⟩ rfl
  have n0 : ∀ m, w m m ≠ c 0 := by simpa only [p0, Equiv.refl_apply] using no 0
  obtain ⟨p,q,pq,e0,f0⟩ := rest 0
  rw [p0] at e0 f0
  simp only [Equiv.refl_apply] at e0 f0
  have eqC : insert (c 0) ((univ \ {p,q}).image (fun m => w m m)) = C := by
    rw [e0, insert_erase (inC 0)]
  let L := w p p + w q q - c 0
  let D := (w p p - L)*(w q q - L)
  have nz : D ≠ 0 := by
    apply mul_ne_zero
    · dsimp only [L]
      exact fun e => n0 q (by linarith)
    · dsimp only [L]
      exact fun e => n0 p (by linarith)
  let fits := fun (t : ℚ) (F : Equiv.Perm (Fin 7)) =>
    (∃ G : Equiv.Perm (Fin 7), ∀ m, X m + Y (F m) = X (G m) + Y (G m)) ∧
    (∀ m, w m (F m) ≠ t) ∧
    ∃ j l : Fin 7, j ≠ l ∧ (univ \ {j,l}).image (fun m => w m (F m)) = C.erase t ∧
      (w j (F j) - L) + (w l (F l) - L) = t - L ∧
      (w j (F j) - L) * (w l (F l) - L) = D
  have good (z : Fin 6) : fits (c z) (P z) := by
    obtain ⟨j,l,ne,cover,tot⟩ := rest z
    refine ⟨⟨S z,add z⟩, no z, j,l,ne,cover,?_⟩
    obtain ⟨one,two⟩ := moments X Y s r P S add z
    change (∑ m, w m (P z m)) = ∑ m, w m m at one
    change (∑ m, (w m (P z m))^2) = ∑ m, (w m m)^2 at two
    have one' := tot (fun x => x)
    have two' := tot (fun x => x^2)
    rw [one] at one'
    rw [two] at two'
    have m1 : w j (P z j) + w l (P z l) = c z + L := by
      unfold L
      linarith only [one', f0 (fun x => x)]
    have m2 : (w j (P z j))^2 + (w l (P z l))^2 - (c z)^2 =
        (w p p)^2 + (w q q)^2 - (c 0)^2 := by
      linarith only [two', f0 (fun x => x^2)]
    constructor
    · linarith only [m1]
    · have ref : w p p + w q q = c 0 + L := by unfold L; ring
      unfold D
      linear_combination (w j (P z j) + w l (P z l) + c z - L) / 2 * m1 -
        (w p p + w q q + c 0 - L) / 2 * ref - m2 / 2
  have disc : ∀ t ∈ C, ∃ x : ℚ, x^2 = (t - L)^2 - 4*D := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := mem_image.mp ht
    obtain ⟨j,l,_,_,e,f⟩ := (good z).2.2
    refine ⟨(w j (P z j) - L) - (w l (P z l) - L), ?_⟩
    rw [← e, ← f]; ring
  have all : ∀ t ∈ C, ∃ F, fits t F := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := mem_image.mp ht
    exact ⟨P z,good z⟩
  have changed : ∀ m, ∃ t ∈ C, ∃ F, fits t F ∧ F m ≠ m := by
    intro m
    obtain ⟨z,hz⟩ := move m
    exact ⟨c z,inC z,P z,good z,hz⟩
  have strong (A B : Fin 7 → Fin (2 * 5^6 + 1))
      (eq : ∀ m n z, X m + Y n = X z + Y z →
        ((A m).val : ℚ) + (B n).val = (A z).val + (B z).val) (e : A 0 = A 1) :
      ∀ m, A m = A 0 ∧ B m = B 0 :=
    rigid A B ⟨fun h m => eq _ _ _ (add h m), fun m n => eq m m n⟩ e
  rcases lt_or_gt_of_ne nz with h|h
  · apply neg
    refine ⟨a,b,i,k,P g i,P d k,p,q,(pc 0).1,(pc 0).2,?_⟩
    dsimp only
    rw [show insert _ _ = C from eqC]
    exact ⟨xi,yi,size,ik,jl,diff,pq,hc,n0,h,strong,disc,all,changed⟩
  · apply pos
    refine ⟨a,b,i,k,P g i,P d k,p,q,(pc 0).1,(pc 0).2,?_⟩
    dsimp only
    rw [show insert _ _ = C from eqC]
    exact ⟨xi,yi,size,ik,jl,diff,pq,hc,n0,h,strong,disc,all,changed⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
