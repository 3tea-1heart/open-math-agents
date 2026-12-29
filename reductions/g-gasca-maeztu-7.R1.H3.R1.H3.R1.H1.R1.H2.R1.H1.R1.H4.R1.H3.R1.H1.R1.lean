import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/-!
# A moment test for the straddling grid

The cubic moment of a matching, after scaling, recovers its omitted
intercept up to a common translation. The quartic moment gives a plane
equation in three mixed moments. Taking second divided differences then
determines the projection from the matchings alone, except when all the
divided differences coincide. Only in that exceptional case is the
original finite list of slope directions needed.

Original degree-seven statement by @thatoneguy006.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
open Finset
open scoped Classical

/-- Normalize omissions by the cubic moment and recover the quartic equation. -/
def H1 : Prop :=
  ∀ (X Y : Fin 7 → ℚ) (P S : Fin 6 → Equiv.Perm (Fin 7)) (u v L : ℚ)
    (T A B : Fin 6 → ℚ),
    let G := u*v*(u-v)
    let w := fun i j => u*X i+v*Y j
    let m := fun j => ∑ i, X i^2*Y (P j i)
    let a := fun j => ∑ i, X i^3*Y (P j i)
    let b := fun j => ∑ i, -X i*Y (P j i)^3
    0 < G →
    (∀ j i, X i + Y (P j i) = X (S j i) + Y (S j i)) →
    (∀ j, A j+B j=T j+L ∧ A j*B j=T j*L-G) →
    (∀ j (f : ℚ → ℚ), (∑ i, f (w i (P j i))) + f (T j) =
       (∑ k, f (T k)) + f (A j) + f (B j)) →
    ∃ c k : ℚ, (∀ j, T j=m j+c) ∧
      (∀ j, u*a j+v*b j=m j^2+(2*c+L)*m j+k) ∧
      (∑ i, w i i)=(∑ j, m j)+6*c+L ∧
      (∑ i, (w i i)^2)=(∑ j, T j^2)+L^2+2*G

/-- Recover the scaled direction using second divided differences. -/
def H2 : Prop :=
  ∀ (m a b : Fin 6 → ℚ) (u v h k : ℚ) (F : ℚ × ℚ → Prop),
    let J := (univ.erase (0 : Fin 6)).erase 1
    let slope := fun (f : Fin 6 → ℚ) j => (f j-f 0)/(m j-m 0)
    let D := fun f j => (slope f j-slope f 1)/(m j-m 1)
    let x := D a
    let y := D b
    let d := fun t : ℚ × ℚ => x 2*t.1 + y 2*t.2
    let Z := J.image fun j => (y j-y 2,x 2-x j)
    Function.Injective m →
    (∀ j, u*a j+v*b j=m j^2+h*m j+k) →
    (∃ t, F t ∧ ∃ l : ℚ, u=l*t.1 ∧ v=l*t.2) →
    (∀ j ∈ J, u*x j+v*y j=1) ∧
    h=u*slope a 1+v*slope b 1-m 1-m 0 ∧
    ∃ t, (if Z={0} then F t else t ∈ Z.erase 0) ∧ d t ≠ 0 ∧ u=t.1/d t ∧ v=t.2/d t

/-- Exclude the finite matching families surviving the reconstruction and energy test. -/
def H3 : Prop :=
  let R := Fin 7
  let H := Fin 6
  let W := Fin (2*5^6+1)
  ¬∃ (A B : R → W) (P S : H → Equiv.Perm R),
    let X := fun i => ((A i).val : ℚ)
    let Y := fun i => ((B i).val : ℚ)
    Function.Injective X ∧ Function.Injective Y ∧
    6 ≤ (univ.image fun i => X i+Y i).card ∧
    (∀ U V : R → W,
      let f := fun i => ((U i).val : ℚ)
      let g := fun i => ((V i).val : ℚ)
      (∀ i j k, X i+Y j=X k+Y k → f i+g j=f k+g k) →
      U 0=U 1 → ∀ i, U i=U 0 ∧ V i=V 0) ∧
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
    let Z := J.image fun j => (y j-y 2,x 2-x j)
    let F := fun t : ℚ×ℚ => ∃ i j k l, t=(Y i-Y j,X k-X l)
    Function.Injective m ∧ StrictMono (fun j : Fin 5 => m j.succ) ∧
    ∃ t, (if Z={0} then F t else t ∈ Z.erase 0) ∧
    let d := x 2*t.1+y 2*t.2
    let u := t.1/d
    let v := t.2/d
    let G := u*v*(u-v)
    let w := fun i j => u*X i+v*Y j
    let h := u*slope a 1+v*slope b 1-m 1-m 0
    let c := ((∑ i, w i i)-(∑ j, m j)-h)/4
    0<G ∧ (∀ j ∈ J, u*x j+v*y j=1) ∧
    (∑ i, (w i i)^2)=(∑ j, (m j+c)^2)+(h-2*c)^2+2*G ∧
    (∀ j k, (∃ i, w i (P j i)=m k+c) ↔ k≠j)

/-- Put the diagonal matching first and sort the remaining omissions after scaling. -/
theorem orient (C : Finset ℚ) (t₀ z : ℚ) (card : C.card = 6)
    (mem : t₀ ∈ C) (nz : z ≠ 0) :
    ∃ t : Fin 6 → ℚ, t 0 = t₀ ∧ univ.image t = C ∧ Function.Injective t ∧
      StrictMono (fun i : Fin 5 => z*t i.succ) := by
  let E := (C.erase t₀).image fun x => z*x
  have sz : E.card = 5 := by
    unfold E
    rw [card_image_of_injective _ (mul_right_injective₀ nz),card_erase_of_mem mem,card]
  let e := E.orderEmbOfFin sz
  let t : Fin 6 → ℚ := Fin.cons t₀ (fun j : Fin 5 => e j / z)
  have first : t 0 = t₀ := rfl
  have tailEq (j : Fin 5) : t j.succ = e j / z := Fin.cons_succ _ _ _
  have cover : univ.image t = C := by
    ext a
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨j,rfl⟩
      cases j using Fin.cases with
      | zero => exact mem
      | succ j =>
        obtain ⟨x,hx,h⟩ := mem_image.mp (show e j ∈ E from orderEmbOfFin_mem _ _ _)
        rw [tailEq,← h,mul_div_cancel_left₀ _ nz]
        exact (mem_erase.mp hx).2
    · intro ha
      by_cases h : a=t₀
      · exact ⟨0,first.trans h.symm⟩
      have hit : z*a ∈ univ.image e := by
        rw [show univ.image e = E from image_orderEmbOfFin_univ _ _]
        exact mem_image_of_mem _ (mem_erase.mpr ⟨h,ha⟩)
      obtain ⟨j,_,hj⟩ := mem_image.mp hit
      exact ⟨j.succ,by rw [tailEq,hj,mul_div_cancel_left₀ _ nz]⟩
  refine ⟨t,first,cover,?_,?_⟩
  · have inj : Set.InjOn t ↑(univ : Finset (Fin 6)) := card_image_iff.mp (by rw [cover,card]; simp)
    exact fun _ _ h => inj (mem_univ _) (mem_univ _) h
  · simp only [tailEq,mul_div_cancel₀ _ nz]
    exact e.strictMono

/-- A seven-entry matching stripped of its two spare entries lists each
of the other five targets exactly once. -/
theorem sum_packet (t : Fin 6 → ℚ) (inj : Function.Injective t) (j : Fin 6)
    (w : Fin 7 → ℚ) (p q : Fin 7) (pq : p ≠ q)
    (cov : (univ \ {p,q}).image w = (univ.image t).erase (t j)) (f : ℚ → ℚ) :
    (∑ i, f (w i)) + f (t j) = (∑ k, f (t k)) + f (w p) + f (w q) := by
  have mem : t j ∈ univ.image t := mem_image_of_mem _ (mem_univ j)
  have ok : Set.InjOn w ↑(univ \ {p,q}) := by
    apply card_image_iff.mp
    rw [cov,card_erase_of_mem mem,card_image_of_injective _ inj,
      card_sdiff_of_subset (subset_univ _),card_pair pq]
    simp
  have cut : (∑ i ∈ univ \ {p,q}, f (w i)) =
      ∑ a ∈ (univ.image t).erase (t j), f a := by
    rw [← cov,sum_image ok]
  rw [← sum_sdiff (subset_univ {p,q}) (f := fun i => f (w i)),cut,sum_pair pq,
    ← sum_image (f := f) inj.injOn,← add_sum_erase _ _ mem]
  ring
theorem normal_product (s r z D : ℚ) (hz : z*(s*r*(s-r)) = -D) :
    z*s*(z*r)*(z*s-z*r) = z^2*(-D) := by rw [← hz]; ring

theorem normal_pair (a b t L D z G : ℚ)
    (hs : (a-L)+(b-L)=t-L) (hp : (a-L)*(b-L)=D) (scale : G=z^2*(-D)) :
    z*a+z*b=z*t+z*L ∧ z*a*(z*b)=z*t*(z*L)-G := by
  rw [scale]
  constructor
  · linear_combination z * hs
  · linear_combination z^2 * hp + z^2 * L * hs

theorem normal_level (s r x y z : ℚ) :
    z*s*x+z*r*y=z*(s*x+r*y) := by ring

theorem center_eq (x y z : ℚ) :
    (x-(x+y-z))+(y-(x+y-z))=z-(x+y-z) := by ring

theorem baseline (s m c L : ℚ) (hs : s=m+6*c+L) :
    (s-m-(2*c+L))/4=c ∧ 2*c+L-2*c=L := by rw [hs]; constructor <;> ring

/-- A spare level in two different matchings would force the omissions equal. -/
theorem movement (w : Fin 7 → Fin 7 → ℚ) (P : Fin 6 → Equiv.Perm (Fin 7))
    (t : Fin 6 → ℚ) (inj : Function.Injective t) (L D : ℚ) (nz : D ≠ 0)
    (miss : ∀ j i, w i (P j i) ≠ t j)
    (spares : ∀ j, ∃ g h : Fin 7,
      (univ \ {g,h}).image (fun m => w m (P j m)) = (univ.image t).erase (t j) ∧
      (w g (P j g) - L) + (w h (P j h) - L) = t j - L ∧
      (w g (P j g) - L) * (w h (P j h) - L) = D) :
    ∀ i, ∃ j, P j i ≠ i := by
  intro i
  by_contra! fixed
  have outside : w i i ∉ univ.image t := by
    intro hi
    obtain ⟨j,_,hj⟩ := mem_image.mp hi
    exact miss j i (by rw [fixed,hj])
  have calcD (j : Fin 6) : (w i i-L)*(t j-w i i)=D := by
    obtain ⟨g,h,cov,sum,prod⟩ := spares j
    have either : i = g ∨ i = h := by
      by_contra! avoid
      have mem : w i (P j i) ∈ (univ \ {g,h}).image (fun m => w m (P j m)) :=
        mem_image_of_mem (fun m => w m (P j m)) (by simp [avoid])
      rw [cov,fixed] at mem
      exact outside (mem_erase.mp mem).2
    rw [show w i i=w i (P j i) by rw [fixed]]
    rcases either with rfl | rfl
    · rw [show t j-w i (P j i) = w h (P j h)-L by linarith only [sum],prod]
    · rw [show t j-w i (P j i) = w g (P j g)-L by linarith only [sum],mul_comm,prod]
  have ne : w i i-L ≠ 0 := left_ne_zero_of_mul ((calcD 0).trans_ne nz)
  have eq := mul_left_cancel₀ ne ((calcD 0).trans (calcD 1).symm)
  exact inj.ne (show (0:Fin 6) ≠ 1 by decide) (sub_left_inj.mp eq)

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  rintro moments recover exclude ⟨A,B,i,k,j,l,p,q,U,V,config⟩
  let X := fun m => ((A m).val : ℚ)
  let Y := fun m => ((B m).val : ℚ)
  let s := Y l-Y j
  let r := X i-X k
  let w := fun m n => s*X m+r*Y n
  let t₀ := w U V
  let C := insert t₀ ((univ \ {p,q}).image fun m => w m m)
  let L := w p p+w q q-t₀
  let D := (w p p-L)*(w q q-L)
  let fits := fun (t : ℚ) (P : Equiv.Perm (Fin 7)) =>
      (∃ S : Equiv.Perm (Fin 7), ∀ m, X m + Y (P m) = X (S m) + Y (S m)) ∧
      (∀ m, w m (P m) ≠ t) ∧
      ∃ g h : Fin 7, g ≠ h ∧ (univ \ {g,h}).image (fun m => w m (P m)) = C.erase t ∧
        (w g (P g)-L) + (w h (P h)-L) = t-L ∧
        (w g (P g)-L) * (w h (P h)-L) = D
  obtain ⟨ix,iy,size,ik,jl,diff,pq,card,away,neg,rigid,_,all,_⟩ := config
  change Function.Injective X at ix
  change Function.Injective Y at iy
  change X i+Y j ≠ X k+Y l at diff
  change C.card=6 at card
  change ∀ m, w m m ≠ t₀ at away
  change D < 0 at neg
  change ∀ t ∈ C, ∃ P, fits t P at all
  have sn : s ≠ 0 := sub_ne_zero.mpr (iy.ne jl.symm)
  have rn : r ≠ 0 := sub_ne_zero.mpr (ix.ne ik)
  have sr : s-r ≠ 0 := by unfold s r; intro h; apply diff; linarith only [h]
  let z := -D/(s*r*(s-r))
  have nz : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr neg.ne) (mul_ne_zero (mul_ne_zero sn rn) sr)
  let u := z*s
  let v := z*r
  let G := u*v*(u-v)
  have Gval : G = z^2*(-D) := by
    have den : z*(s*r*(s-r)) = -D := div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero sn rn) sr)
    exact normal_product s r z D den
  have positive : 0<G := by rw [Gval]; exact mul_pos (sq_pos_of_ne_zero nz) (neg_pos.mpr neg)
  obtain ⟨t,first,imageT,tinj,order⟩ := orient C t₀ z card (mem_insert_self _ _) nz
  have diag : fits t₀ (Equiv.refl _) := by
    refine ⟨⟨Equiv.refl _,fun _ => rfl⟩,away,p,q,pq,?_,?_,rfl⟩
    · have outside : t₀ ∉ (univ \ {p,q}).image (fun m => w m m) := by
        intro h
        obtain ⟨a,_,ha⟩ := mem_image.mp h
        exact away a ha
      exact (erase_insert outside).symm
    · exact center_eq (w p p) (w q q) t₀
  have sel (b : Fin 6) : ∃ P, fits (t b) P ∧ (b=0 → P=Equiv.refl _) := by
    by_cases h : b=0
    · rw [h,first]
      exact ⟨_,diag,fun _ => rfl⟩
    · obtain ⟨P,hP⟩ := all (t b) (by rw [← imageT]; exact mem_image_of_mem _ (mem_univ _))
      exact ⟨P,hP,fun eq => (h eq).elim⟩
  choose P fit base using sel
  choose S add using fun b => (fit b).1
  have miss := fun b => (fit b).2.1
  choose g f ne cov sums prod using fun b => (fit b).2.2
  have cut (b : Fin 6) : (univ \ {g b,f b}).image (fun m => w m (P b m)) =
      (univ.image t).erase (t b) := by rw [imageT]; exact cov b
  have moves := movement w P t tinj L D neg.ne miss
    (fun b => ⟨g b,f b,cut b,sums b,prod b⟩)
  let W := fun m n => u*X m+v*Y n
  have scale (m n : Fin 7) : W m n=z*w m n := normal_level s r (X m) (Y n) z
  let T := fun b => z*t b
  let R := fun b => W (g b) (P b (g b))
  let Q := fun b => W (f b) (P b (f b))
  have roots (b : Fin 6) : R b+Q b=T b+z*L ∧ R b*Q b=T b*(z*L)-G := by
    unfold R Q T
    rw [scale,scale]
    exact normal_pair _ _ _ _ _ _ _ (sums b) (prod b) Gval
  have packet (b : Fin 6) (F : ℚ → ℚ) :
      (∑ m, F (W m (P b m))) + F (T b) = (∑ c, F (T c)) + F (R b) + F (Q b) := by
    unfold R Q T
    simp only [scale]
    exact sum_packet t tinj b (fun m => w m (P b m)) (g b) (f b) (ne b) (cut b)
      (fun a => F (z*a))
  let m := fun b => ∑ n, X n^2*Y (P b n)
  let a := fun b => ∑ n, X n^3*Y (P b n)
  let d := fun b => ∑ n, -X n*Y (P b n)^3
  obtain ⟨c,K,offset,curve,one,two⟩ := moments X Y P S u v (z*L) T R Q positive add roots packet
  change ∀ j, T j=m j+c at offset
  change ∀ j, u*a j+v*d j=m j^2+(2*c+z*L)*m j+K at curve
  change (∑ n, W n n)=(∑ j, m j)+6*c+z*L at one
  change (∑ n, (W n n)^2)=(∑ j, T j^2)+(z*L)^2+2*G at two
  have inj : Function.Injective m := by
    intro b b' eq
    apply tinj
    apply mul_left_cancel₀ nz
    change T b=T b'
    rw [offset,offset,eq]
  have mono : StrictMono (fun j : Fin 5 => m j.succ) := by
    intro b b' lt
    have h : T b.succ < T b'.succ := order lt
    rw [offset,offset] at h
    exact lt_of_add_lt_add_right h
  let F := fun e : ℚ×ℚ => ∃ i j k l, e=(Y i-Y j,X k-X l)
  have fb : ∃ e, F e ∧ ∃ l : ℚ, u=l*e.1 ∧ v=l*e.2 :=
    ⟨(s,r),⟨l,j,i,k,rfl⟩,z,rfl,rfl⟩
  obtain ⟨line,hEq,e,he,_,ue,ve⟩ := recover m a d u v (2*c+z*L) K F inj curve fb
  have hit (b b' : Fin 6) : (∃ n, W n (P b n)=m b'+c) ↔ b'≠b := by
    rw [← offset]
    constructor
    · rintro ⟨n,hn⟩ hb
      subst b'
      rw [scale] at hn
      exact miss b n (mul_left_cancel₀ nz hn)
    · intro n
      have tgt : t b' ∈ (univ.image t).erase (t b) :=
        mem_erase.mpr ⟨tinj.ne n,mem_image_of_mem _ (mem_univ _)⟩
      rw [← cut b] at tgt
      obtain ⟨a',_,ha⟩ := mem_image.mp tgt
      exact ⟨a',by rw [scale,ha]⟩
  apply exclude
  refine ⟨A,B,P,S,ix,iy,size,rigid,base 0 rfl,moves,add,inj,mono,e,he,?_⟩
  dsimp only
  rw [← ue,← ve,← hEq]
  obtain ⟨fixC,fixL⟩ := baseline _ _ _ _ one
  rw [fixC,fixL]
  refine ⟨positive,line,?_,hit⟩
  simp only [offset] at two
  exact two

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
