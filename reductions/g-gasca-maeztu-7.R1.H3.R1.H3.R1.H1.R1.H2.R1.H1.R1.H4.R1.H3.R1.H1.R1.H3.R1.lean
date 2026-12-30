import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-!
# Canonical labels and a repeated direction in the straddling chart

Fix both minima at zero and sort the first coordinate. Remove every
common integral dilation and bound the labels by 462 via incidence minors.
The mixed moments transform covariantly. Every admissible chart has a
repeated projected target, so one can use just a direction witnessed
by the chosen matchings. Its scale is fixed by the divided differences.
The six opposite-sided pairs require at least 24 lattice steps.

Original degree-seven statement by @thatoneguy006.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
open Finset
open scoped Classical

/-- Primitive sorted representatives for the rigid grids. -/
def H1 : Prop :=
  ∀ (X Y : Fin 7 → ℚ), Function.Injective X →
    (∀ A B : Fin 7 → Fin (2*5^6+1),
      (∀ i j k, X i+Y j=X k+Y k → ((A i).val:ℚ)+(B j).val=(A k).val+(B k).val) →
      A 0=A 1 → ∀ i, A i=A 0 ∧ B i=B 0) →
    ∃ (A B : Fin 7 → Fin 463) (d a b : ℚ) (p : Equiv.Perm (Fin 7)),
      0<d ∧ (∀ i, ((A i).val:ℚ)=d*X (p i)+a) ∧ (∀ i, ((B i).val:ℚ)=d*Y (p i)+b) ∧
      StrictMono A ∧ A 0=0 ∧ (∃ i, B i=0) ∧
      (∀ q : Fin 463, 1<q.val → ¬∀ i, q.val ∣ (A i).val ∧ q.val ∣ (B i).val)

/-- Covariance of the three mixed moments under simultaneous affine changes. -/
def H2 : Prop :=
  ∀ (X Y : Fin 7 → ℚ) (P S : Fin 6 → Equiv.Perm (Fin 7)) (d f g : ℚ)
      (p : Equiv.Perm (Fin 7)),
    let U := fun i => d*X (p i)+f
    let V := fun i => d*Y (p i)+g
    let Q := fun j i => p.symm (P j (p i))
    let m := fun j => ∑ i, X i^2*Y (P j i)
    let a := fun j => ∑ i, X i^3*Y (P j i)
    let b := fun j => ∑ i, -X i*Y (P j i)^3
    (∀ j i, X i+Y (P j i)=X (S j i)+Y (S j i)) →
    ∃ r s t : ℚ, ∀ j,
      (∑ i, U i^2*V (Q j i))=d^3*m j+r ∧
      (∑ i, U i^3*V (Q j i))=d^4*a j+3*d^3*f*m j+s ∧
      (∑ i, -U i*V (Q j i)^3)=d^4*b j+3*d^3*g*m j+t

/-- A width obstruction for opposite-sided pairs with common product. -/
def H3 : Prop :=
  ∀ (w : Fin 6 → Fin 7 → ℚ) (T : Fin 6 → ℚ) (L G : ℚ),
    Function.Injective T → 0<G →
    (∀ j k, (∃ i, w j i=T k) ↔ k≠j) →
    (∀ j, (∑ i, w j i)=(∑ k, T k)+L ∧
      (∑ i, (w j i)^2)=(∑ k, (T k)^2)+L^2+2*G) →
    ∀ d a : ℚ, d ≠ 0 → ¬∀ j i, ∃ z : Fin 24, d*w j i+a=z.val

/-- Exclude the remaining primitive charts using a repeated target. -/
def H4 : Prop :=
  let R := Fin 7
  let H := Fin 6
  ¬∃ (A B : R → Fin 463) (P S : H → Equiv.Perm R),
    let X := fun i => ((A i).val : ℚ)
    let Y := fun i => ((B i).val : ℚ)
    StrictMono A ∧ A 0=0 ∧ (∃ i, B i=0) ∧
    (∀ q : Fin 463, 1<q.val → ¬∀ i, q.val ∣ (A i).val ∧ q.val ∣ (B i).val) ∧
    Function.Injective Y ∧ 6 ≤ (univ.image fun i => X i+Y i).card ∧
    (∃ i j : R, i≠j ∧ ∀ U V : R → Fin (2*5^6+1),
      let f := fun n => ((U n).val : ℚ)
      let g := fun n => ((V n).val : ℚ)
      (∀ n l k, X n+Y l=X k+Y k → f n+g l=f k+g k) →
      U i=U j → ∀ m, U m=U i ∧ V m=V i) ∧
    P 0=Equiv.refl R ∧ (∀ i, ∃ j, P j i ≠ i) ∧
    (∀ j i, X i+Y (P j i)=X (S j i)+Y (S j i)) ∧
    let m := fun j => ∑ i, X i^2*Y (P j i)
    let a := fun j => ∑ i, X i^3*Y (P j i)
    let b := fun j => ∑ i, -X i*Y (P j i)^3
    let J := (univ.erase (0:H)).erase 1
    let slope := fun (f : H → ℚ) j => (f j-f 0)/(m j-m 0)
    let D := fun f j => (slope f j-slope f 1)/(m j-m 1)
    let x := D a
    let y := D b
    Function.Injective m ∧ StrictMono (fun j : Fin 5 => m j.succ) ∧
    ∃ e j k : H, ∃ i l : R, i≠l ∧
    let s := Y (P k l)-Y (P j i)
    let r := X i-X l
    let d := x 2*s+y 2*r
    let u := s/d
    let v := r/d
    let G := u*v*(u-v)
    let w := fun i j => u*X i+v*Y j
    let h := u*slope a 1+v*slope b 1-m 1-m 0
    let c := ((∑ i, w i i)-(∑ j, m j)-h)/4
    0<G ∧ (∀ j ∈ J, u*x j+v*y j=1) ∧
    w i (P j i)=m e+c ∧ w l (P k l)=m e+c ∧
    (∑ i, (w i i)^2)=(∑ j, (m j+c)^2)+(h-2*c)^2+2*G ∧
    (∀ j k, (∃ i, w i (P j i)=m k+c) ↔ k≠j) ∧
    ∀ f g : ℚ, f ≠ 0 → ¬∀ j i, ∃ z : Fin 24, f*w i (P j i)+g=z.val


/-!
# Repetition among the six projected targets

If all hits of a given target used the same cell, the six cells
would occupy different rows and columns. In the matching omitting a
target, the additive symbol of its cell would have to occur on another
target cell. Indeed, each of the two spare slots uses the missing
cell's row or column, so injectivity excludes that symbol there.
The six symbols could thus take at most three values.
-/

namespace SixTargets
open Finset
open scoped Classical

lemma threeValues (z : (Fin 6) → ℚ) (dup : ∀ k, ∃ j, j ≠ k ∧ z j = z k) :
    (univ.image z).card ≤ 3 := by
  have b := mul_card_image_le_card_of_maps_to
    (fun a (ha : a ∈ (univ : Finset (Fin 6))) => mem_image_of_mem z ha) 2 (by
      intro y hy
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
      obtain ⟨j,hj,e⟩ := dup k
      have sub : {j,k} ⊆ univ.filter (fun a => z a = z k) := by
        exact insert_subset (mem_filter.mpr ⟨mem_univ _,e⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,rfl⟩))
      have := card_le_card sub
      rw [card_pair hj] at this
      exact this)
  simp at b
  omega

lemma common {k j : (Fin 6)} : ∃ h : (Fin 6), k ≠ h ∧ j ≠ h := by
  revert k j
  decide

lemma no_fixed (X Y : (Fin 7) → ℚ) (P S : (Fin 6) → Equiv.Perm (Fin 7))
    (xi : Function.Injective X) (yi : Function.Injective Y)
    (size : 6 ≤ (univ.image fun i => X i + Y i).card)
    (sums : ∀ j i, X i + Y (P j i) = X (S j i) + Y (S j i))
    (f g : (Fin 6) → (Fin 7)) (fi : Function.Injective f)
    (grid : ∀ j k, P j (f k) = g k ↔ k ≠ j) : False := by
  let z := fun k => X (f k) + Y (g k)
  let value := fun i => X i + Y i
  have gi : Function.Injective g := by
    intro i j eq
    obtain ⟨k,a,b⟩ := common (k:=i) (j:=j)
    exact fi ((P k).injective (((grid k i).mpr a).trans (eq.trans ((grid k j).mpr b).symm)))
  have outside : (univ \ univ.image f).card ≤ 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ fi]
    simp
  have dup (k : (Fin 6)) : ∃ j, j ≠ k ∧ z j = z k := by
    obtain ⟨h,ne,_⟩ := common (k:=k) (j:=k)
    obtain ⟨a,ha⟩ := (S k).surjective (S h (f k))
    have e : X a + Y (P k a) = X (f k) + Y (g k) := by
      rw [sums,ha,← sums,(grid h k).mpr ne]
    have miss : P k (f k) ≠ g k := fun p => (grid k k).mp p rfl
    have na : a ≠ f k := by
      intro he
      rw [he] at e
      exact miss (yi (add_left_cancel e))
    have nb : P k a ≠ g k := by
      intro q; rw [q] at e
      exact na (xi (add_right_cancel e))
    obtain ⟨b,hb⟩ := (P k).surjective (g k)
    have bo : b ∈ univ \ univ.image f := by
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      rintro bx
      obtain ⟨j,_,rfl⟩ := mem_image.mp bx
      by_cases jk : j=k
      · exact miss (jk ▸ hb)
      exact jk (gi (((grid k j).mpr jk).symm.trans hb))
    have ain : a ∈ univ.image f := by
      by_contra an
      have h := card_le_one.mp outside a (mem_sdiff.mpr ⟨mem_univ _,an⟩) b bo
      exact nb (h.symm ▸ hb)
    obtain ⟨j,_,hj⟩ := mem_image.mp ain
    have jk : j ≠ k := fun q => na (hj.symm.trans (congrArg f q))
    rw [← hj,(grid k j).mpr jk] at e
    exact ⟨j,jk,e⟩
  let J := (univ : Finset (Fin 6)).erase 0
  let U := univ \ (J.image fun k => S 0 (f k))
  have uc : U.card = 2 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective J (show Function.Injective (fun k => S 0 (f k)) from (S 0).injective.comp fi)]
    simp [J,card_erase_of_mem]
  have sub : univ.image value ⊆ univ.image z ∪ U.image value := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    by_cases e : i ∈ U
    · exact mem_union_right _ (mem_image_of_mem _ e)
    have ein : i ∈ J.image fun k => S 0 (f k) :=
      Classical.byContradiction fun q => e (mem_sdiff.mpr ⟨hi,q⟩)
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ein
    apply mem_union_left
    apply mem_image.mpr
    refine ⟨k,mem_univ _,?_⟩
    simp only [value,z,← sums,(grid 0 k).mpr (mem_erase.mp hk).1]
  have n := (card_le_card sub).trans (card_union_le _ _)
  have nz := threeValues z dup
  have b := card_image_le (f:=value) (s:=U)
  change 6 ≤ (univ.image value).card at size
  omega

theorem repeated (X Y : Fin 7 → ℚ) (P S : Fin 6 → Equiv.Perm (Fin 7))
    (w : Fin 7 → Fin 7 → ℚ) (T : Fin 6 → ℚ)
    (ix : Function.Injective X) (iy : Function.Injective Y) (it : Function.Injective T)
    (iw : ∀ i, Function.Injective (w i))
    (size : 6 ≤ (univ.image fun i => X i+Y i).card)
    (add : ∀ j i, X i+Y (P j i)=X (S j i)+Y (S j i))
    (hit : ∀ j k, (∃ i, w i (P j i)=T k) ↔ k≠j) :
    ∃ h j k : Fin 6, ∃ i l : Fin 7, i ≠ l ∧ w i (P j i)=T h ∧ w l (P k l)=T h := by
  by_contra bad
  have ex (k : (Fin 6)) : ∃ j i, w i (P j i) = T k := by
    obtain ⟨j,h,_⟩ := common (k:=k) (j:=k)
    exact ⟨j,(hit j k).mpr h⟩
  choose j f hf using ex
  let g := fun k => P (j k) (f k)
  have grid (a k) : P a (f k) = g k ↔ k ≠ a := by
    constructor
    · intro e
      exact (hit a k).mp ⟨f k,by rw [e]; exact hf k⟩
    intro h
    obtain ⟨i,hi⟩ := (hit a k).mpr h
    have eq : i = f k := Classical.byContradiction fun n =>
      bad ⟨k,a,j k,i,f k,n,hi,hf k⟩
    subst i
    exact iw _ (hi.trans (hf k).symm)
  apply no_fixed X Y P S ix iy size add f g _ grid
  intro k l e
  obtain ⟨a,hk,hl⟩ := common (k:=k) (j:=l)
  have eq : g k = g l := by rw [← (grid a k).mpr hk,← (grid a l).mpr hl,e]
  apply it
  have h : w (f k) (g k) = T k := hf k
  rw [e,eq] at h
  exact h.symm.trans (hf l)

end SixTargets

theorem affine_count (X Y : Fin 7 → ℚ) (d a b : ℚ) (p : Equiv.Perm (Fin 7)) (nz : d ≠ 0) :
    (univ.image fun i => (d*X (p i)+a)+(d*Y (p i)+b)).card =
    (univ.image fun i => X i+Y i).card := by
  let f := fun t : ℚ => d*t+(a+b)
  have inj : Function.Injective f :=
    fun _ _ h => mul_left_cancel₀ nz (add_right_cancel h)
  have eq : (univ.image fun i => (d*X (p i)+a)+(d*Y (p i)+b)) =
      (univ.image fun i => X i+Y i).image f := by
    ext z
    simp only [image_image,mem_image,mem_univ,true_and,Function.comp_apply]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨p i, by unfold f; ring⟩
    · rintro ⟨i,rfl⟩
      exact ⟨p.symm i,by rw [p.apply_symm_apply];unfold f;ring⟩
  rw [eq,card_image_of_injective _ inj]

theorem secant (m a M A : Fin 6 → ℚ) (d f r s : ℚ)
    (pos : 0<d) (inj : Function.Injective m)
    (mm : ∀ j, M j=d^3*m j+r) (aa : ∀ j, A j=d^4*a j+3*d^3*f*m j+s)
    (j : Fin 6) (ne : j≠0) :
    (A j-A 0)/(M j-M 0)=d*((a j-a 0)/(m j-m 0))+3*f := by
  have nz := sub_ne_zero.mpr (inj.ne ne)
  rw [aa,aa,mm,mm,show d^3*m j+r-(d^3*m 0+r)=d^3*(m j-m 0) by ring]
  field_simp
  ring

theorem difference (m a M A : Fin 6 → ℚ) (d f r s : ℚ)
    (pos : 0<d) (inj : Function.Injective m)
    (mm : ∀ j, M j=d^3*m j+r) (aa : ∀ j, A j=d^4*a j+3*d^3*f*m j+s)
    (j : Fin 6) (ne : j≠0) (ne' : j≠1) :
    d^2 * (((A j-A 0)/(M j-M 0)-(A 1-A 0)/(M 1-M 0))/(M j-M 1)) =
    ((a j-a 0)/(m j-m 0)-(a 1-a 0)/(m 1-m 0))/(m j-m 1) := by
  have nz := sub_ne_zero.mpr (inj.ne ne')
  rw [secant m a M A d f r s pos inj mm aa j ne,
    secant m a M A d f r s pos inj mm aa 1 (by decide), mm, mm,
    show d^3*m j+r-(d^3*m 1+r)=d^3*(m j-m 1) by ring]
  generalize (a j-a 0)/(m j-m 0) = t
  generalize (a 1-a 0)/(m 1-m 0) = z
  field_simp
  ring

theorem shifted_sum {n : ℕ} (w : Fin n → ℚ) (a b : ℚ) :
    (∑ i, (a*w i+b)) = a*(∑ i, w i)+n*b := by
  simp [sum_add_distrib,← mul_sum,nsmul_eq_mul]

theorem second {n : ℕ} (w : Fin n → ℚ) (a b : ℚ) :
    (∑ i, (a*w i+b)^2) =
    a^2*(∑ i, w i^2)+(2*a*b)*(∑ i, w i)+n*b^2 := by
  have e (i : Fin n) : (a*w i+b)^2=a^2*w i^2+(2*a*b)*w i+b^2 := by ring
  simp only [e,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem energy (w : Fin 7 → ℚ) (T : Fin 6 → ℚ) (L G a b : ℚ)
    (one : (∑ i, w i)=(∑ j, T j)+L)
    (two : (∑ i, (w i)^2)=(∑ j, T j^2)+L^2+2*G) :
    (∑ i, (a*w i+b)^2)=(∑ j, (a*T j+b)^2)+(a*L+b)^2+2*(a^2*G) := by
  rw [second,second,one,two]
  norm_num
  ring

theorem measured (X Y : Fin 7 → ℚ) (P S : Fin 6 → Equiv.Perm (Fin 7)) (u v : ℚ)
    (add : ∀ j i, X i+Y (P j i)=X (S j i)+Y (S j i)) (j : Fin 6) :
    let w := fun m n => u*X m + v*Y n
    (∑ i, w i (P j i))=(∑ i, w i i) ∧
    (∑ i, (w i (P j i))^2)=(∑ i, (w i i)^2) := by
  exact OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.moments X Y u v P S add j

theorem repeated_pair (x y u v r s : ℚ)
    (unit : u*x+v*y=1) (eq : u*r=v*s) (ne : r≠0) :
    s/(x*s+y*r)=u ∧ r/(x*s+y*r)=v := by
  have ue : u*(x*s+y*r)=s := by linear_combination s*unit + y*eq
  have ve : v*(x*s+y*r)=r := by linear_combination r*unit - x*eq
  have nz : x*s+y*r ≠ 0 := right_ne_zero_of_mul (ve.trans_ne ne)
  exact ⟨(div_eq_iff nz).mpr ue.symm,(div_eq_iff nz).mpr ve.symm⟩

/- Under a positive dilation the normalised projection scales cubically.
The chart direction scales quadratically and the two translation terms cancel. -/
set_option maxHeartbeats 1200000 in
theorem forward (X Y U V : Fin 7 → ℚ) (P Q : Fin 6 → Equiv.Perm (Fin 7))
    (p : Equiv.Perm (Fin 7)) (d f g r s t : ℚ)
    (m a b M A B : Fin 6 → ℚ) (u v : ℚ)
    (pos : 0<d)
    (ex : ∀ i, U i=d*X (p i)+f) (ey : ∀ i, V i=d*Y (p i)+g)
    (perm : ∀ j i, p (Q j i)=P j (p i))
    (mm : ∀ j, M j=d^3*m j+r)
    (aa : ∀ j, A j=d^4*a j+3*d^3*f*m j+s)
    (bb : ∀ j, B j=d^4*b j+3*d^3*g*m j+t) :
    let J := (univ.erase (0 : Fin 6)).erase 1
    let slope := fun (m f : Fin 6 → ℚ) j => (f j-f 0)/(m j-m 0)
    let D := fun m f j => (slope m f j-slope m f 1)/(m j-m 1)
    let chart := fun (X Y : Fin 7 → ℚ) (P : Fin 6 → Equiv.Perm (Fin 7))
        (m a b : Fin 6 → ℚ) (u v : ℚ) =>
      let G := u*v*(u-v)
      let w := fun i j => u*X i+v*Y j
      let h := u*slope m a 1+v*slope m b 1-m 1-m 0
      let c := ((∑ i, w i i)-(∑ j, m j)-h)/4
      Function.Injective m ∧ StrictMono (fun j : Fin 5 => m j.succ) ∧
      0<G ∧ (∀ j ∈ J, u*D m a j+v*D m b j=1) ∧
      (∑ i, (w i i)^2)=(∑ j, (m j+c)^2)+(h-2*c)^2+2*G ∧
      (∀ j k, (∃ i, w i (P j i)=m k+c) ↔ k≠j)
    chart X Y P m a b u v → chart U V Q M A B (d^2*u) (d^2*v) := by
  intro J slope D chart src
  obtain ⟨inj,mono,sign,line,secondEq,hit⟩ := src
  let w := fun i j => u*X i+v*Y j
  let W := fun i j => d^2*u*U i+d^2*v*V j
  let h := u*slope m a 1+v*slope m b 1-m 1-m 0
  let c := ((∑ i, w i i)-(∑ j, m j)-h)/4
  let H := d^2*u*slope M A 1+d^2*v*slope M B 1-M 1-M 0
  let C := ((∑ i, W i i)-(∑ j, M j)-H)/4
  let z := d^2*(u*f+v*g)
  have sc (i j) : W i j=d^3*w (p i) (p j)+z := by
    unfold W w z
    rw [ex,ey];ring
  have hb : H=d^3*h+3*z-2*r := by
    unfold H h z slope
    rw [secant m a M A d f r s pos inj mm aa 1 (by decide),
      secant m b M B d g r t pos inj mm bb 1 (by decide),mm,mm]
    ring
  have cb : C=d^3*c+z-r := by
    unfold C c
    have a₀ : (∑ i, W i i)=d^3*(∑ i, w i i)+7*z := by
      simp only [sc]
      rw [Equiv.sum_comp p (fun i => d^3*w i i+z),shifted_sum]
      norm_num
    have b₀ : (∑ i, M i)=d^3*(∑ i, m i)+6*r := by
      simp only [mm]
      rw [shifted_sum];norm_num
    rw [a₀,b₀,hb];ring
  have level (i : Fin 6) : M i+C=d^3*(m i+c)+z := by rw [mm,cb];ring
  have nz : 0<d^3 := pow_pos pos _
  have prod : d^2*u*(d^2*v)*(d^2*u-d^2*v)=(d^3)^2*(u*v*(u-v)) := by ring
  change Function.Injective M ∧ StrictMono (fun j : Fin 5 => M j.succ) ∧
      0<d^2*u*(d^2*v)*(d^2*u-d^2*v) ∧
      (∀ j ∈ J, d^2*u*D M A j+d^2*v*D M B j=1) ∧
      (∑ i, (W i i)^2)=(∑ j, (M j+C)^2)+(H-2*C)^2+2*(d^2*u*(d^2*v)*(d^2*u-d^2*v)) ∧
      (∀ j k, (∃ i, W i (Q j i)=M k+C) ↔ k≠j)
  refine ⟨?_,?_,by rw [prod];exact mul_pos (sq_pos_of_ne_zero nz.ne') sign,?_,?_,?_⟩
  · intro i j eq
    rw [mm,mm] at eq
    exact inj (mul_left_cancel₀ nz.ne' (add_right_cancel eq))
  · intro i j lt
    change M i.succ < M j.succ
    rw [mm,mm]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (mono lt) nz) _
  · intro j mem
    obtain ⟨hn,hj⟩ := mem_erase.mp mem
    have he := (mem_erase.mp hj).1
    have ja : d^2 * D M A j=D m a j := difference m a M A d f r s pos inj mm aa j he hn
    have jb : d^2 * D M B j=D m b j := difference m b M B d g r t pos inj mm bb j he hn
    rw [mul_right_comm (d^2) u, mul_right_comm (d^2) v,ja,jb,mul_comm _ u,mul_comm _ v]
    exact line j mem
  · have base : (∑ i, w i i)=(∑ j, (m j+c))+(h-2*c) := by
      rw [show (∑ j, (m j+c))=(∑ j, m j)+6*c by simp [sum_add_distrib,nsmul_eq_mul]]
      unfold c
      ring
    have e := energy (fun i => w i i) (fun i => m i+c) (h-2*c) (u*v*(u-v))
      (d^3) z base secondEq
    have lh : H-2*C=d^3*(h-2*c)+z := by rw [hb,cb];ring
    simp only [sc,level,prod,lh]
    rw [Equiv.sum_comp p (fun i => (d^3*w i i+z)^2)]
    exact e
  · intro j k
    rw [← hit j k]
    change (∃ i, W i (Q j i)=M k+C) ↔ ∃ i, w i (P j i)=m k+c
    constructor
    · rintro ⟨i,hi⟩
      rw [sc,perm,level] at hi
      exact ⟨p i,mul_left_cancel₀ nz.ne' (add_right_cancel hi)⟩
    · rintro ⟨i,hi⟩
      exact ⟨p.symm i,by rw [sc,perm,level,p.apply_symm_apply,hi]⟩


theorem pin (width : H3) (X Y : Fin 7 → ℚ) (P S : Fin 6 → Equiv.Perm (Fin 7))
    (ix : Function.Injective X) (iy : Function.Injective Y)
    (size : 6 ≤ (univ.image fun i => X i+Y i).card)
    (add : ∀ j i, X i+Y (P j i)=X (S j i)+Y (S j i))
    (m a b : Fin 6 → ℚ) (u v : ℚ) :
    let J := (univ.erase (0 : Fin 6)).erase 1
    let slope := fun (f : Fin 6 → ℚ) j => (f j-f 0)/(m j-m 0)
    let D := fun f j => (slope f j-slope f 1)/(m j-m 1)
    let x := D a
    let y := D b
    let G := u*v*(u-v)
    let w := fun i j => u*X i+v*Y j
    let h := u*slope a 1+v*slope b 1-m 1-m 0
    let c := ((∑ i, w i i)-(∑ j, m j)-h)/4
    Function.Injective m →
    0<G → (∀ j ∈ J, u*x j+v*y j=1) →
    (∑ i, (w i i)^2)=(∑ j, (m j+c)^2)+(h-2*c)^2+2*G →
    (∀ j k, (∃ i, w i (P j i)=m k+c) ↔ k≠j) →
    ∃ e j k : Fin 6, ∃ i l : Fin 7, i≠l ∧
    let s := Y (P k l)-Y (P j i)
    let r := X i-X l
    let d := x 2*s+y 2*r
    let u := s/d
    let v := r/d
    let G := u*v*(u-v)
    let w := fun i j => u*X i+v*Y j
    let h := u*slope a 1+v*slope b 1-m 1-m 0
    let c := ((∑ i, w i i)-(∑ j, m j)-h)/4
    0<G ∧ (∀ j ∈ J, u*x j+v*y j=1) ∧
    w i (P j i)=m e+c ∧ w l (P k l)=m e+c ∧
    (∑ i, (w i i)^2)=(∑ j, (m j+c)^2)+(h-2*c)^2+2*G ∧
    (∀ j k, (∃ i, w i (P j i)=m k+c) ↔ k≠j) ∧
    ∀ f g : ℚ, f ≠ 0 → ¬∀ j i, ∃ z : Fin 24, f*w i (P j i)+g=z.val := by
  intro J slope D x y G w h c inj pos line two hit
  let T := fun i => m i+c
  have it : Function.Injective T := fun _ _ eq => inj (add_right_cancel eq)
  have ne : v≠0 := right_ne_zero_of_mul (left_ne_zero_of_mul pos.ne')
  have iw (i) : Function.Injective (w i) :=
    fun _ _ eq => iy (mul_left_cancel₀ ne (add_left_cancel eq))
  obtain ⟨e,j,k,i,l,il,hi,hl⟩ := SixTargets.repeated X Y P S w T ix iy it iw size add hit
  have eq : u*(X i-X l)=v*(Y (P k l)-Y (P j i)) := by
    unfold w at hi hl
    linarith only [hi,hl]
  obtain ⟨ue,ve⟩ := repeated_pair _ _ _ _ _ _ (line 2 (by simp [J])) eq (sub_ne_zero.mpr (ix.ne il))
  refine ⟨e,j,k,i,l,il,?_⟩
  dsimp only
  rw [ue,ve]
  refine ⟨pos,line,hi,hl,two,hit,?_⟩
  apply width (fun j i => w i (P j i)) T (h-2*c) G it pos hit
  intro q
  obtain ⟨a₀,b₀⟩ := measured X Y P S u v add q
  change (∑ i, w i (P q i))=(∑ j, T j)+(h-2*c) ∧
    (∑ i, (w i (P q i))^2)=(∑ j, T j^2)+(h-2*c)^2+2*G
  refine ⟨a₀.trans ?_,b₀.trans two⟩
  rw [show (∑ j, T j)=(∑ j, m j)+6*c by simp [T,sum_add_distrib,nsmul_eq_mul]]
  unfold c
  ring

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro norm changeMom width exclude
  rintro ⟨A,B,P,S,ix,iy,size,rigid,first,move,add,inj,mono,e,_,sign,line,two,hit⟩
  let X := fun i => ((A i).val : ℚ)
  let Y := fun i => ((B i).val : ℚ)
  let m := fun j => ∑ i, X i^2*Y (P j i)
  let a := fun j => ∑ i, X i^3*Y (P j i)
  let b := fun j => ∑ i, -X i*Y (P j i)^3
  let slope := fun (f : Fin 6 → ℚ) j => (f j-f 0)/(m j-m 0)
  let D := fun f j => (slope f j-slope f 1)/(m j-m 1)
  let den := D a 2*e.1+D b 2*e.2
  let u := e.1/den
  let v := e.2/den
  obtain ⟨A',B',d,f,g,p,pos,ex,ey,inc,zero,low,prim⟩ := norm X Y ix rigid
  let U := fun i => ((A' i).val : ℚ)
  let V := fun i => ((B' i).val : ℚ)
  let Q := fun j => (p.trans (P j)).trans p.symm
  let R := fun j => (p.trans (S j)).trans p.symm
  have perm (j i) : p (Q j i)=P j (p i) := p.apply_symm_apply _
  have sym (j i) : p (R j i)=S j (p i) := p.apply_symm_apply _
  change ∀ j i, X i+Y (P j i)=X (S j i)+Y (S j i) at add
  change ∀ i, U i=d*X (p i)+f at ex
  change ∀ i, V i=d*Y (p i)+g at ey
  have iv : Function.Injective V := by
    intro i j eq
    rw [ey,ey] at eq
    exact p.injective (iy (mul_left_cancel₀ pos.ne' (add_right_cancel eq)))
  have iu : Function.Injective U := by
    intro i j eq
    rw [ex,ex] at eq
    exact p.injective (ix (mul_left_cancel₀ pos.ne' (add_right_cancel eq)))
  have sz : 6 ≤ (univ.image fun i => U i+V i).card := by
    simp only [ex,ey]
    rw [affine_count X Y d f g p pos.ne']
    exact size
  have sums (i j) : U i+V j=d*(X (p i)+Y (p j))+(f+g) := by
    rw [ex,ey,mul_add];ring
  have plus (j i) : U i+V (Q j i)=U (R j i)+V (R j i) := by
    rw [sums,sums,perm,sym,add]
  let M := fun j => ∑ i, U i^2*V (Q j i)
  let a' := fun j => ∑ i, U i^3*V (Q j i)
  let b' := fun j => ∑ i, -U i*V (Q j i)^3
  obtain ⟨r,s,t,cov⟩ := changeMom X Y P S d f g p add
  have eqs (j) : M j=d^3*m j+r ∧ a' j=d^4*a j+3*d^3*f*m j+s ∧
      b' j=d^4*b j+3*d^3*g*m j+t := by
    unfold M a' b'
    simp only [ex,ey]
    exact cov j
  have h := forward X Y U V P Q p d f g r s t m a b M a' b' u v pos ex ey perm
    (fun j => (eqs j).1) (fun j => (eqs j).2.1) (fun j => (eqs j).2.2)
    ⟨inj,mono,sign,line,two,hit⟩
  obtain ⟨im,mo,pg,lines,en,hits⟩ := h
  have endgame := pin width U V Q R iu iv sz plus M a' b' (d^2*u) (d^2*v) im pg lines en hits
  apply exclude
  refine ⟨A',B',Q,R,inc,zero,low,prim,iv,sz,?_,?_,?_,plus,im,mo,endgame⟩
  · refine ⟨p.symm 0,p.symm 1,p.symm.injective.ne (by decide),?_⟩
    intro C E _ _ same anchor i
    have corr (m n k) (e : X m+Y n=X k+Y k) :
        U (p.symm m)+V (p.symm n)=U (p.symm k)+V (p.symm k) := by
      rw [sums,sums,p.apply_symm_apply,p.apply_symm_apply,p.apply_symm_apply,e]
    have ok := rigid (C ∘ p.symm) (E ∘ p.symm)
      (fun m n k e => same _ _ _ (corr m n k e)) anchor (p i)
    simpa only [Function.comp_apply,p.symm_apply_apply] using ok
  · apply Equiv.ext
    intro i
    exact p.injective (by rw [perm,first];rfl)
  · intro i
    obtain ⟨j,hj⟩ := move (p i)
    exact ⟨j,fun e => hj ((perm j i).symm.trans (congrArg p e))⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
