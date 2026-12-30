import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-!
# Repeated targets in a seven-row matching

If four targets are each confined to one row, compare the two matchings
whose omissions are outside these four. After cancelling the four fixed
rows, the remaining three rows must all change. Each column label then
uses two distinct diagonal labels on those three rows. When one of the
fixed rows changes, it must use a column label from these three rows and
the only diagonal label left for that column. This leaves room for at
most three fixed rows.

Original statement by @thatoneguy006.
-/
namespace SevenRowLabels
open Finset
open scoped Classical

/-- Cancel all rows on which two arrangements agree. -/
theorem transfer {f g : Fin 7 → ℚ}
    (same : ∀ F : ℚ → ℕ, (∑ i, F (f i)) = ∑ i, F (g i))
    (i : Fin 7) (ne : f i ≠ g i) :
    ∃ j, f j ≠ g j ∧ f j = g i := by
  let A := univ.filter fun j => f j ≠ g j
  let F := fun a : ℚ => if a = g i then 1 else 0
  have rest : (∑ j ∈ univ \ A, F (f j)) = ∑ j ∈ univ \ A, F (g j) := by
    apply sum_congr rfl
    intro j hj
    have eq : f j = g j := by simpa [A] using (mem_sdiff.mp hj).2
    rw [eq]
  have eq := same F
  rw [← sum_sdiff (subset_univ A), ← sum_sdiff (subset_univ A) (f := fun j => F (g j)), rest] at eq
  have aeq := Nat.add_left_cancel eq
  by_contra! bad
  have z : (∑ j ∈ A, F (f j)) = 0 :=
    sum_eq_zero fun j hj => if_neg (bad j (mem_filter.mp hj).2)
  have h := single_le_sum (f := fun j => F (g j)) (fun _ _ => Nat.zero_le _)
    (show i ∈ A from mem_filter.mpr ⟨mem_univ _,ne⟩)
  rw [← aeq, z] at h
  simp [F] at h

/-- A change requires at least three changed rows. -/
theorem move {X f g : Fin 7 → ℚ} (inj : Function.Injective X)
    (y : ∀ F : ℚ → ℕ, (∑ i, F (f i)) = ∑ i, F (g i))
    (d : ∀ F : ℚ → ℕ, (∑ i, F (X i + f i)) = ∑ i, F (X i + g i))
    (i : Fin 7) (ne : f i ≠ g i) :
    ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ f j ≠ g j ∧ f k ≠ g k ∧
      f j = g i ∧ X k + f k = X i + g i := by
  obtain ⟨j,mj,ej⟩ := transfer y i ne
  obtain ⟨k,mk,ek⟩ := transfer (f := fun i => X i + f i) (g := fun i => X i + g i)
    d i (fun h => ne (add_left_cancel h))
  have ki : k ≠ i := by rintro rfl; exact ne (add_left_cancel ek)
  refine ⟨j,k,?_,ki,?_,mj,fun h => mk (congrArg (X k + ·) h),ej,ek⟩
  · rintro rfl; exact ne ej
  · rintro rfl
    rw [ej] at ek
    exact ki (inj (add_right_cancel ek))
end SevenRowLabels

open Finset SevenRowLabels
open scoped Classical

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro X Y Z c P S xi ci add hit
  let v := fun h i => Y (P h i)
  let A := univ.filter fun j => ∃ (b d : Fin 6) (i k : Fin 7), i ≠ k ∧
    Z i + v b i = c j ∧ Z k + v d k = c j
  change 3 ≤ A.card
  by_contra! lt
  have sz : 4 ≤ (univ \ A).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨B,bs,bc⟩ := exists_subset_card_eq sz
  have rem : 1 < (univ \ B).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,bc]; decide
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp rem
  have pn := (mem_sdiff.mp hp).2
  have qn := (mem_sdiff.mp hq).2
  have anchor : ∀ j ∈ B, ∃ i, Z i + v p i = c j ∧
      ∀ h, h ≠ j → v h i = v p i := by
    intro j hj
    obtain ⟨i,hi⟩ := (hit p j).mpr (fun e => pn (e ▸ hj))
    refine ⟨i,hi,?_⟩
    intro h nh
    obtain ⟨k,hk⟩ := (hit h j).mpr nh.symm
    have ik : i = k := by
      by_contra ne
      exact (mem_sdiff.mp (bs hj)).2 (mem_filter.mpr ⟨mem_univ _,p,h,i,k,ne,hi,hk⟩)
    subst k
    exact add_left_cancel (hk.trans hi.symm)
  choose! r rr using anchor
  have ri : Set.InjOn r ↑B := by
    intro j hj k hk eq
    apply ci
    rw [← (rr j hj).1,← (rr k hk).1,eq]
  let E := univ \ B.image r
  have ec : E.card = 3 := by
    unfold E
    rw [card_sdiff_of_subset (subset_univ _),card_image_iff.mpr ri,bc,card_univ,Fintype.card_fin]
  have yn : ∀ h k, ∀ F : ℚ → ℕ, (∑ i, F (v h i)) = ∑ i, F (v k i) := by
    intro h k F
    exact (Equiv.sum_comp (P h) (fun i => F (Y i))).trans (Equiv.sum_comp (P k) (fun i => F (Y i))).symm
  have dn : ∀ h k, ∀ F : ℚ → ℕ, (∑ i, F (X i + v h i)) = ∑ i, F (X i + v k i) := by
    intro h k F
    simp only [v,add]
    exact (Equiv.sum_comp (S h) (fun i => F (X i + Y i))).trans
      (Equiv.sum_comp (S k) (fun i => F (X i + Y i))).symm
  have dif : ∀ i, v p i ≠ v q i → i ∈ E := by
    intro i ne
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ne ((rr j hj).2 q (fun e => qn (e.symm ▸ hj))).symm
  have all : ∀ i ∈ E, v p i ≠ v q i := by
    obtain ⟨i,hi⟩ := (hit q p).mpr pq
    have m : v p i ≠ v q i := by
      intro eq
      exact (hit p p).mp ⟨i,(congrArg (Z i + ·) eq).trans hi⟩ rfl
    obtain ⟨j,k,ji,ki,jk,mj,mk,_⟩ := move xi (yn p q) (dn p q) i m
    have sub : ({i,j,k} : Finset (Fin 7)) ⊆ E :=
      insert_subset (dif i m) (insert_subset (dif j mj) (singleton_subset_iff.mpr (dif k mk)))
    have e := eq_of_subset_of_card_le sub (by simp [ec,ji.symm,ki.symm,jk])
    rw [← e]
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> assumption
  have changeRow : ∀ h ∈ B, ∃ i ∈ E, v p i = v h (r h) ∧
      ∃ k ∈ E, X k + v p k = X (r h) + v h (r h) := by
    intro h hh
    have m : v p (r h) ≠ v h (r h) := by
      intro eq
      exact (hit h h).mp ⟨r h,(congrArg (Z (r h) + ·) eq.symm).trans (rr h hh).1⟩ rfl
    have sub : ∀ i, i ≠ r h → v p i ≠ v h i → i ∈ E := by
      intro i ni mi
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mi ((rr j hj).2 h (by rintro rfl;exact ni rfl)).symm
    obtain ⟨i,k,ni,nk,_,mi,mk,oi,ok⟩ := move xi (yn p h) (dn p h) (r h) m
    exact ⟨i,sub i ni mi,oi,k,sub k nk mk,ok⟩
  choose! u hu using changeRow
  have inj : Set.InjOn u ↑B := by
    intro j hj k hk eq
    by_contra ne
    let y := v p (u j)
    have a := hu j hj
    have b := hu k hk
    rw [← eq] at b
    obtain ⟨w,mw,ew⟩ := transfer (yn q p) (u j) (all _ a.1).symm
    have wn : w ≠ u j := by
      intro e
      rw [e] at ew
      exact all _ a.1 ew.symm
    let D := E.image fun i => X i + v p i
    have inc : ∀ t ∈ E, X t + v p t ∈ D := fun t ht => mem_image_of_mem _ ht
    have h1 : X (u j) + y ∈ D := inc _ a.1
    have h2 : X w + y ∈ D := by
      obtain ⟨t,mt,et⟩ := transfer (f := fun i => X i + v p i) (g := fun i => X i + v q i)
        (dn p q) w (fun e => mw.symm (add_left_cancel e))
      rw [ew] at et
      unfold y
      rw [← et]
      exact inc t (dif t (fun e => mt (congrArg (X t + ·) e)))
    obtain ⟨t,ht,et⟩ := a.2.2
    obtain ⟨l,hl,el⟩ := b.2.2
    have h3 : X (r j) + y ∈ D := by rw [show y = _ from a.2.1,← et]; exact inc _ ht
    have h4 : X (r k) + y ∈ D := by rw [show y = _ from b.2.1,← el]; exact inc _ hl
    have wE := dif w mw.symm
    have hn : ∀ t ∈ E, ∀ l ∈ B, t ≠ r l := by
      intro t ht l hL e
      exact (mem_sdiff.mp ht).2 (mem_image.mpr ⟨l,hL,e.symm⟩)
    have f : ({X (u j)+y,X w+y,X (r j)+y,X (r k)+y} : Finset ℚ) ⊆ D :=
      insert_subset h1 (insert_subset h2 (insert_subset h3 (singleton_subset_iff.mpr h4)))
    have z := (card_le_card f).trans (card_image_le.trans ec.le)
    simp [xi.eq_iff,wn.symm,hn _ a.1 _ hj,hn _ a.1 _ hk,hn _ wE _ hj,hn _ wE _ hk,
      show r j ≠ r k from fun e => ne (ri hj hk e)] at z
  have size := card_le_card (show B.image u ⊆ E from image_subset_iff.mpr fun i hi => (hu i hi).1)
  rw [card_image_iff.mpr inj,bc,ec] at size
  omega
