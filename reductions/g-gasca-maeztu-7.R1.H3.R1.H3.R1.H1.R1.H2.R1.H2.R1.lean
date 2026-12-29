import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# A parallel family and a pencil on the seven-by-seven grid

Take the centre of the pencil as origin. At each entry (s,t) write C = t − k s
and D = t / s, where k is the slope of the parallel family. Every permutation
has the same sum of C and product of D. The link C = s (D − k) makes these
two invariants interact even when a shared cell is removed.

Two permutations omitting distinct targets cannot share a cell unless it
meets a graph from the family of each omitted target. In particular every
graph must meet the grid at least twice. If a permutation uses the line of
slope k through the centre, that line has at least six grid points. The
other entries of these six permutations cannot all increase a single
height function after identifying the central cells. In particular, the
opposite six translations cannot all have one sign, and the opposite
six scale factors cannot all increase absolute value or all decrease it.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- Choose one row per prescribed label, leaving one spare value. -/
theorem spare {α : Type} [DecidableEq α] {A : Finset α} {E : Finset ℝ}
    (size : A.card = E.card + 1) {f : α → ℝ} (hit : E ⊆ A.image f) :
    ∃ e ∈ A, ∀ H : ℝ → ℝ,
      (∑ i ∈ A, H (f i)) = H (f e) + ∑ y ∈ E, H y ∧
      (∏ i ∈ A, H (f i)) = H (f e) * ∏ y ∈ E, H y := by
  have pick : ∀ y ∈ E, ∃ i ∈ A, f i = y := fun _ hy => mem_image.mp (hit hy)
  by_cases h : Nonempty α
  · let _ := h
    choose! i hi using pick
    have ii : Set.InjOn i ↑E := by
      intro x hx y hy eq
      rw [← (hi x hx).2, ← (hi y hy).2, eq]
    have sub : E.image i ⊆ A := image_subset_iff.mpr fun y hy => (hi y hy).1
    have one : (A \ E.image i).card = 1 := by
      rw [card_sdiff_of_subset sub,card_image_iff.mpr ii,size]
      omega
    obtain ⟨e,he⟩ := card_eq_one.mp one
    obtain ⟨ea,ne⟩ := mem_sdiff.mp (show e ∈ A \ E.image i by rw [he]; simp)
    have rest : A.erase e = E.image i := by
      ext p
      simp only [mem_erase]
      constructor
      · rintro ⟨pe,pa⟩
        by_contra bad
        exact pe (mem_singleton.mp (he ▸ mem_sdiff.mpr ⟨pa,bad⟩))
      · intro hp
        exact ⟨fun h => ne (h ▸ hp),sub hp⟩
    refine ⟨e,ea,fun H => ⟨?_,?_⟩⟩
    · rw [← add_sum_erase A (fun p => H (f p)) ea,rest,sum_image ii]
      exact congrArg (_ + ·) (sum_congr rfl (fun y hy => congrArg H (hi y hy).2))
    · rw [← mul_prod_erase A (fun p => H (f p)) ea,rest,prod_image ii]
      exact congrArg (_ * ·) (prod_congr rfl (fun y hy => congrArg H (hi y hy).2))
  obtain ⟨i,_⟩ := card_pos.mp (show 0 < A.card by omega)
  exact (h ⟨i⟩).elim

/-- If all but one row have prescribed labels, their sum or their nonzero
product determines all products after applying a fixed function. -/
theorem transfer_product {α : Type} [DecidableEq α] {A : Finset α} {E : Finset ℝ}
    (size : A.card ≤ E.card + 1) (ap : 0 < A.card)
    {f g : α → ℝ} (hf : E ⊆ A.image f) (hg : E ⊆ A.image g)
    (eq : (∑ p ∈ A, f p) = (∑ p ∈ A, g p) ∨
      (0 ∉ E ∧ (∏ p ∈ A, f p) = ∏ p ∈ A, g p))
    (H : ℝ → ℝ) : (∏ p ∈ A, H (f p)) = ∏ p ∈ A, H (g p) := by
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq (s := E)
    (show A.card - 1 ≤ E.card by omega)
  have c : A.card = T.card + 1 := by omega
  obtain ⟨p,_,fp⟩ := spare c (sub.trans hf)
  obtain ⟨q,_,gq⟩ := spare c (sub.trans hg)
  have same : f p = g q := by
    rcases eq with s | ⟨nz,w⟩
    · rw [(fp (fun z => z)).1,(gq (fun z => z)).1] at s
      exact add_right_cancel s
    · rw [(fp (fun z => z)).2,(gq (fun z => z)).2] at w
      exact mul_right_cancel₀ (prod_ne_zero_iff.mpr (fun z hz e => nz (e ▸ sub hz))) w
  rw [(fp H).2,(gq H).2,same]

/-- Comparing punctured label sets by a product. -/
theorem cancel_label {E : Finset ℝ} {x y a b : ℝ} (hx : x ∈ E) (hy : y ∈ E)
    {H : ℝ → ℝ} (nz : ∀ z ∈ E, H z ≠ 0)
    (eq : a * (∏ z ∈ E.erase x, H z) = b * ∏ z ∈ E.erase y, H z) :
    a * H y = b * H x := by
  apply mul_right_cancel₀ (prod_ne_zero_iff.mpr nz)
  calc
    _ = (a * ∏ z ∈ E.erase x, H z) * (H x * H y) := by
      rw [← mul_prod_erase E H hx]; ring
    _ = _ := by rw [eq,← mul_prod_erase E H hy]; ring

theorem force_pair {x y a b : ℝ} (ne : x ≠ y)
    (s : a + y = b + x) (p : a * y = b * x) : a = x := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x - y)*(a - x) = 0 by
    linear_combination x*s - p)).resolve_left (sub_ne_zero.mpr ne)

theorem parallel_puncture {α : Type} [DecidableEq α] {A : Finset α} {C : Finset ℝ}
    (n : A.card = 6) (m : C.card = 6) (nz : 0 ∉ C)
    {x y : ℝ} (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y)
    {f g : α → ℝ} (hf : C.erase x ⊆ A.image f) (hg : C.erase y ⊆ A.image g)
    (s : (∑ i ∈ A, f i) = ∑ i ∈ A, g i)
    (p : (∏ i ∈ A, f i) = ∏ i ∈ A, g i) : x ∈ A.image f := by
  obtain ⟨i,hi,fi⟩ := spare (show A.card = (C.erase x).card + 1 by
    rw [card_erase_of_mem hx,m,n]) hf
  obtain ⟨j,hj,gj⟩ := spare (show A.card = (C.erase y).card + 1 by
    rw [card_erase_of_mem hy,m,n]) hg
  have v := (fi (fun z => z)).1
  have w := (gj (fun z => z)).1
  have sy := add_sum_erase C (fun z => z) hy
  have sx := add_sum_erase C (fun z => z) hx
  have add : f i + y = g j + x := by linarith
  have mul := cancel_label hx hy (H := fun z => z)
    (fun z hz e => nz (e ▸ hz)) (((fi (fun z => z)).2).symm.trans (p.trans (gj (fun z => z)).2))
  exact mem_image.mpr ⟨i,hi,force_pair ne add mul⟩

theorem finite_puncture {α : Type} [DecidableEq α] {A : Finset α} {D : Finset ℝ}
    (n : A.card = 6) (m : D.card = 6) (nz : 0 ∉ D)
    {k : ℝ} (kn : k ≠ 0) (kd : k ∉ D)
    {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y)
    {f g : α → ℝ} (hf : D.erase x ⊆ A.image f) (hg : D.erase y ⊆ A.image g)
    (p : (∏ i ∈ A, f i) = ∏ i ∈ A, g i)
    (q : (∏ i ∈ A, (f i - k)) = ∏ i ∈ A, (g i - k)) : x ∈ A.image f := by
  obtain ⟨i,hi,fi⟩ := spare (show A.card = (D.erase x).card + 1 by
    rw [card_erase_of_mem hx,m,n]) hf
  obtain ⟨j,hj,gj⟩ := spare (show A.card = (D.erase y).card + 1 by
    rw [card_erase_of_mem hy,m,n]) hg
  have mul := cancel_label hx hy (H := fun z => z)
    (fun z hz e => nz (e ▸ hz)) (((fi (fun z => z)).2).symm.trans (p.trans (gj (fun z => z)).2))
  have shift := cancel_label hx hy (H := fun z => z - k)
    (fun z hz => sub_ne_zero.mpr fun e => kd (e ▸ hz))
    (((fi (fun z => z - k)).2).symm.trans (q.trans (gj (fun z => z - k)).2))
  have add : f i + y = g j + x := by
    apply mul_left_cancel₀ kn
    linear_combination mul - shift
  exact mem_image.mpr ⟨i,hi,force_pair ne add mul⟩

theorem erase_image {α : Type} [DecidableEq α] {A : Finset α} {E : Finset ℝ}
    {f : α → ℝ} (h : E ⊆ A.image f) (p : α) :
    E.erase (f p) ⊆ (A.erase p).image f := by
  intro z hz
  obtain ⟨ne,ze⟩ := mem_erase.mp hz
  obtain ⟨i,hi,e⟩ := mem_image.mp (h ze)
  exact mem_image.mpr ⟨i,mem_erase.mpr ⟨fun r => ne (r ▸ e.symm),hi⟩,e⟩

theorem erase_off {α : Type} [DecidableEq α] {A : Finset α} {E : Finset ℝ}
    {f : α → ℝ} (h : E ⊆ A.image f) {p : α} (off : f p ∉ E) :
    E ⊆ (A.erase p).image f := by
  simpa only [erase_eq_of_notMem off] using erase_image h p

theorem transfer_hit {α : Type} [DecidableEq α] {A : Finset α} {E : Finset ℝ}
    (size : A.card ≤ E.card + 1) (ap : 0 < A.card)
    {f g : α → ℝ} (hf : E ⊆ A.image f) (hg : E ⊆ A.image g)
    (eq : (∑ p ∈ A, f p) = (∑ p ∈ A, g p) ∨
      (0 ∉ E ∧ (∏ p ∈ A, f p) = ∏ p ∈ A, g p))
    {z : ℝ} (hz : z ∈ A.image g) : z ∈ A.image f := by
  have tr := transfer_product size ap hf hg eq (fun w => w - z)
  obtain ⟨i,hi,e⟩ := mem_image.mp hz
  have h : (∏ p ∈ A, (f p - z)) = 0 := tr.trans (prod_eq_zero hi (sub_eq_zero.mpr e))
  obtain ⟨j,hj,d⟩ := prod_eq_zero_iff.mp h
  exact mem_image.mpr ⟨j,hj,sub_eq_zero.mp d⟩

theorem labels {α β : Type} [DecidableEq α] [DecidableEq β]
    {A : Finset α} {B : Finset β} {f g : α → β}
    (n : A.card = 7) (m : B.card = 7)
    (hf : A.image f = B) (hg : A.image g = B)
    (H : β → ℝ) :
    (∑ i ∈ A, H (f i)) = (∑ i ∈ A, H (g i)) ∧
    (∏ i ∈ A, H (f i)) = ∏ i ∈ A, H (g i) := by
  have fi : Set.InjOn f ↑A := card_image_iff.mp (by rw [hf,n,m])
  have gi : Set.InjOn g ↑A := card_image_iff.mp (by rw [hg,n,m])
  constructor
  · rw [← sum_image fi,← sum_image gi,hf,hg]
  · rw [← prod_image fi,← prod_image gi,hf,hg]

/-- A repeated entry must belong to the family of each omission.
The comparison takes place on the six remaining rows, so a vanishing
offset at the deleted entry causes no division by zero. -/
theorem share {α β : Type} [DecidableEq α] [DecidableEq β]
    {A : Finset α} {c d : Finset β} (na : A.card = 7)
    (nc : c.card = 6) (nd : d.card = 6) (cd : Disjoint c d)
    {k : ℝ} (nk : k ≠ 0) {s : α → ℝ} (ns : ∀ p ∈ A, s p ≠ 0)
    {u v : β → ℝ} (vi : Set.InjOn v ↑c) (ui : Set.InjOn u ↑d)
    (nonc : 0 ∉ c.image v) (nond : 0 ∉ d.image u) (diff : k ∉ d.image u)
    {P Q : β → α → ℝ}
    (link : ∀ x ∈ c ∪ d, ∀ p ∈ A, P x p = s p * (Q x p - k))
    (qn : ∀ x ∈ c ∪ d, ∀ p ∈ A, Q x p ≠ 0)
    (hitsC : ∀ x ∈ c ∪ d, ∀ y ∈ c, v y ∈ A.image (P x) ↔ y ≠ x)
    (hitsD : ∀ x ∈ c ∪ d, ∀ y ∈ d, u y ∈ A.image (Q x) ↔ y ≠ x)
    (totals : ∀ x ∈ c ∪ d, ∀ y ∈ c ∪ d,
      (∑ i ∈ A, P x i) = (∑ i ∈ A, P y i) ∧
      (∏ i ∈ A, Q x i) = ∏ i ∈ A, Q y i)
    {x y : β} (hx : x ∈ c ∪ d) (hy : y ∈ c ∪ d) (ne : x ≠ y)
    {p : α} (hp : p ∈ A) (sp : P x p = P y p) (sq : Q x p = Q y p) :
    (x ∈ c → P x p ∈ c.image v) ∧ (x ∈ d → Q x p ∈ d.image u) := by
  let C := c.image v
  let D := d.image u
  have nC : C.card = 6 := (card_image_iff.mpr vi).trans nc
  have nD : D.card = 6 := (card_image_iff.mpr ui).trans nd
  let R := A.erase p
  have nR : R.card = 6 := by unfold R; rw [card_erase_of_mem hp,na]
  have sub : R ⊆ A := erase_subset _ _
  have partC : ∀ z ∈ c ∪ d, C.erase (v z) ⊆ A.image (P z) := by
    intro z hz a h
    obtain ⟨na,ma⟩ := mem_erase.mp h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ma
    exact (hitsC z hz t ht).mpr (fun e => na (congrArg v e))
  have partD : ∀ z ∈ c ∪ d, D.erase (u z) ⊆ A.image (Q z) := by
    intro z hz a h
    obtain ⟨na,ma⟩ := mem_erase.mp h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ma
    exact (hitsD z hz t ht).mpr (fun e => na (congrArg u e))
  have fullC : ∀ z ∈ d, C ⊆ A.image (P z) := by
    intro z hz a h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact (hitsC z (mem_union_right _ hz) t ht).mpr
      (fun e => disjoint_left.mp cd ht (e.symm ▸ hz))
  have fullD : ∀ z ∈ c, D ⊆ A.image (Q z) := by
    intro z hz a h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact (hitsD z (mem_union_left _ hz) t ht).mpr
      (fun e => disjoint_left.mp cd hz (e ▸ ht))
  obtain ⟨s0,p0⟩ := totals x hx y hy
  have sr : (∑ i ∈ R, P x i) = ∑ i ∈ R, P y i := by
    rw [← add_sum_erase A _ hp,← add_sum_erase A (P y) hp,sp] at s0
    exact add_left_cancel s0
  have pr : (∏ i ∈ R, Q x i) = ∏ i ∈ R, Q y i := by
    rw [← mul_prod_erase A _ hp,← mul_prod_erase A (Q y) hp,sq] at p0
    exact mul_left_cancel₀ (qn y hy p hp) p0
  have tr : ∀ z ∈ c ∪ d, (∏ i ∈ R, P z i) =
      (∏ i ∈ R, s i) * ∏ i ∈ R, (Q z i - k) := by
    intro z hz
    rw [← prod_mul_distrib]
    exact prod_congr rfl (fun i hi => link z hz i (sub hi))
  constructor
  · intro xc
    by_contra off
    change P x p ∉ C at off
    have off' : P y p ∉ C := sp ▸ off
    have xm : v x ∈ C := mem_image_of_mem _ xc
    have xs : C.erase (v x) ⊆ R.image (P x) :=
      erase_off (partC x hx) (fun h => off (mem_of_mem_erase h))
    apply ((hitsC x hx x xc).mp (show v x ∈ A.image (P x) from ?_)) rfl
    apply image_mono (P x) sub
    rcases mem_union.mp hy with yc | yd
    · have ym : v y ∈ C := mem_image_of_mem _ yc
      have ys : C.erase (v y) ⊆ R.image (P y) :=
        erase_off (partC y hy) (fun h => off' (mem_of_mem_erase h))
      apply parallel_puncture nR nC nonc xm ym (fun e => ne (vi xc yc e)) xs ys sr
      rw [tr x hx,tr y hy]
      apply congrArg ((∏ i ∈ R, s i) * ·)
      have tx : D.erase (Q x p) ⊆ R.image (Q x) := erase_image (fullD x xc) p
      have ty : D.erase (Q x p) ⊆ R.image (Q y) := by
        rw [sq]
        exact erase_image (fullD y yc) p
      have len : R.card ≤ (D.erase (Q x p)).card + 1 := by
        by_cases mm : Q x p ∈ D
        · rw [card_erase_of_mem mm,nR,nD]
        rw [erase_eq_of_notMem mm,nR,nD]
        decide
      exact transfer_product len (by omega) tx ty
        (.inr ⟨fun h => nond (mem_of_mem_erase h),pr⟩) (fun t => t-k)
    · have full : C ⊆ R.image (P y) := erase_off (fullC y yd) off'
      exact transfer_hit (by rw [card_erase_of_mem xm,nR,nC]) (by omega)
        xs ((erase_subset _ _).trans full) (.inl sr) (full xm)
  · intro xd
    by_contra off
    change Q x p ∉ D at off
    have off' : Q y p ∉ D := sq ▸ off
    have xm : u x ∈ D := mem_image_of_mem _ xd
    have xs : D.erase (u x) ⊆ R.image (Q x) :=
      erase_off (partD x hx) (fun h => off (mem_of_mem_erase h))
    apply ((hitsD x hx x xd).mp (show u x ∈ A.image (Q x) from ?_)) rfl
    apply image_mono (Q x) sub
    rcases mem_union.mp hy with yc | yd
    · have full : D ⊆ R.image (Q y) := erase_off (fullD y yc) off'
      exact transfer_hit (by rw [card_erase_of_mem xm,nR,nD]) (by omega)
        xs ((erase_subset _ _).trans full)
        (.inr ⟨fun h => nond (mem_of_mem_erase h),pr⟩) (full xm)
    · have ym : u y ∈ D := mem_image_of_mem _ yd
      have ys : D.erase (u y) ⊆ R.image (Q y) :=
        erase_off (partD y hy) (fun h => off' (mem_of_mem_erase h))
      apply finite_puncture nR nD nond nk diff xm ym (fun e => ne (ui xd yd e)) xs ys pr
      apply mul_left_cancel₀ (show (∏ i ∈ R, s i) ≠ 0 from
        prod_ne_zero_iff.mpr fun i hi => ns i (sub hi))
      rw [← tr x hx,← tr y hy]
      have tx : C.erase (P x p) ⊆ R.image (P x) := erase_image (fullC x xd) p
      have ty : C.erase (P x p) ⊆ R.image (P y) := by
        rw [sp]
        exact erase_image (fullC y yd) p
      have len : R.card ≤ (C.erase (P x p)).card + 1 := by
        by_cases mm : P x p ∈ C
        · rw [card_erase_of_mem mm,nR,nC]
        rw [erase_eq_of_notMem mm,nR,nC]
        decide
      exact transfer_product len (by omega) tx ty (.inl sr) (fun t => t)

/-- A graph meeting the grid in a single cell would force every permutation
omitting a target in the other family through that cell. The shared-cell law
then puts a graph from the other family there, preventing its omission. -/
theorem support {α : Type} [DecidableEq α] {a b U c d : Finset α}
    (nc : c.card = 6) (nd : d.card = 6) (cd : Disjoint c d)
    (sub : c ∪ d ⊆ U) {hit : α → α → α → Prop} {f : α → α → α}
    (matchings : ∀ x ∈ c ∪ d, a.image (f x) = b ∧ ∀ y ∈ U,
      (∃ p ∈ a, hit p (f x p) y) ↔ y ≠ x)
    (law : ∀ E ∈ ({c,d} : Finset _), ∀ x ∈ E, ∀ z ∈ c ∪ d, x ≠ z →
      ∀ p ∈ a, f x p = f z p → ∃ y ∈ E, hit p (f x p) y)
    (y : α) (hy : y ∈ U) :
    2 ≤ ((a ×ˢ b).filter fun z => hit z.1 z.2 y).card := by
  obtain ⟨E,em,ne,ny⟩ : ∃ E ∈ ({c,d} : Finset _), E.card = 6 ∧ y ∉ E := by
    by_cases cy : y ∈ c
    · exact ⟨d,by simp,nd,disjoint_left.mp cd cy⟩
    · exact ⟨c,by simp,nc,cy⟩
  have inc : E ⊆ c ∪ d := by
    simp only [mem_insert,mem_singleton] at em
    rcases em with rfl | rfl
    · exact subset_union_left
    · exact subset_union_right
  by_contra! small
  let W := (a ×ˢ b).filter fun z => hit z.1 z.2 y
  have unique := card_le_one.mp (show W.card ≤ 1 by unfold W; omega)
  have pick : ∀ x ∈ E, ∃ p ∈ a, (p,f x p) ∈ W := by
    intro x hx
    obtain ⟨e,h⟩ := matchings x (inc hx)
    obtain ⟨p,hp,g⟩ := (h y hy).mpr (fun r => ny (r.symm ▸ hx))
    exact ⟨p,hp,mem_filter.mpr ⟨mem_product.mpr ⟨hp,e ▸ mem_image_of_mem (f x) hp⟩,g⟩⟩
  obtain ⟨x,hx,z,hz,xz⟩ := one_lt_card.mp (show 1 < E.card by omega)
  obtain ⟨p,hp,pm⟩ := pick x hx
  have same : ∀ t ∈ E, f x p = f t p := by
    intro t ht
    obtain ⟨q,_,qm⟩ := pick t ht
    obtain ⟨e,h⟩ := Prod.mk.inj (unique _ pm _ qm)
    exact e.symm ▸ h
  obtain ⟨t,ht,gt⟩ := law E em x hx z (inc hz) xz p hp (same z hz)
  rw [same t ht] at gt
  exact ((matchings t (inc ht)).2 t (sub (inc ht))).mp ⟨p,hp,gt⟩ rfl

/-- A central graph in the matching of one omission recurs for all
omissions of that family. Its row cannot recur because neither group
contains the central graph. -/
theorem centre {α : Type} [DecidableEq α] {a b E : Finset α}
    (na : a.card = 7) (ne : E.card = 6) {s t : α → ℝ} (ti : Set.InjOn t ↑b)
    {f : α → α → α} (perm : ∀ x ∈ E, a.image (f x) = b)
    {k : ℝ}
    (privateRow : ∀ x ∈ E, ∀ z ∈ E, x ≠ z → ∀ p ∈ a, f x p = f z p →
      t (f x p) ≠ k * s p)
    {L : α → α → ℝ} {j : ℝ} (zero : ∀ x ∈ E, ∀ p ∈ a, L x p = j ↔ t (f x p) = k*s p)
    {Y : Finset ℝ} (ny : Y.card = 6) (covers : ∀ x ∈ E, Y ⊆ a.image (L x))
    (tot : ∀ x ∈ E, ∀ z ∈ E, (∑ p ∈ a, L x p) = (∑ p ∈ a, L z p) ∨
      (0 ∉ Y ∧ (∏ p ∈ a, L x p) = ∏ p ∈ a, L z p))
    {x : α} (hx : x ∈ E) {p : α} (hp : p ∈ a) (h : t (f x p) = k*s p) :
    6 ≤ (a.filter fun i => k * s i ∈ b.image t).card ∧
      ∀ z ∈ E, ∃ i ∈ a, t (f z i) = k * s i := by
  have first : j ∈ a.image (L x) := mem_image.mpr ⟨p,hp,(zero x hx p hp).mpr h⟩
  have all : ∀ z ∈ E, ∃ i ∈ a, t (f z i) = k * s i := by
    intro z hz
    have got := transfer_hit (by omega) (by omega) (covers z hz) (covers x hx)
      (tot z hz x hx) first
    obtain ⟨i,hi,e⟩ := mem_image.mp got
    exact ⟨i,hi,(zero z hz i hi).mp e⟩
  refine ⟨?_,all⟩
  let _ : Nonempty α := ⟨x⟩
  choose! i hi using all
  have mem : ∀ y ∈ E, ∀ q ∈ a, f y q ∈ b := fun y hy q hq =>
    perm y hy ▸ mem_image_of_mem (f y) hq
  have inj : Set.InjOn i ↑E := by
    intro y hy z hz eq
    by_contra diff
    obtain ⟨a1,b1⟩ := hi y hy
    have b2 := (hi z hz).2
    rw [← eq] at b2
    exact privateRow y hy z hz diff _ a1
      (ti (mem y hy _ a1) (mem z hz _ a1) (b1.trans b2.symm)) b1
  rw [← ne,← card_image_iff.mpr inj]
  apply card_le_card
  exact image_subset_iff.mpr fun y hy => mem_filter.mpr ⟨(hi y hy).1,
    mem_image.mpr ⟨_,mem y hy _ (hi y hy).1,(hi y hy).2⟩⟩

theorem other_family {α : Type} [DecidableEq α] {a b E : Finset α}
    (na : a.card = 7) (ne : E.card = 12) {s t : α → ℝ} (ti : Set.InjOn t ↑b)
    {f : α → α → α} (perm : ∀ x ∈ E, a.image (f x) = b)
    {k : ℝ}
    (privateRow : ∀ x ∈ E, ∀ z ∈ E, x ≠ z → ∀ p ∈ a, f x p = f z p →
      t (f x p) ≠ k * s p)
    (all : ∀ z ∈ E, ∃ i ∈ a, t (f z i) = k * s i) : False := by
  obtain ⟨w,_⟩ := card_pos.mp (show 0 < a.card by omega)
  let _ : Nonempty α := ⟨w⟩
  choose! i hi using all
  have mem : ∀ y ∈ E, ∀ q ∈ a, f y q ∈ b := fun y hy q hq =>
    perm y hy ▸ mem_image_of_mem (f y) hq
  have inj : Set.InjOn i ↑E := by
    intro y hy z hz eq
    by_contra diff
    obtain ⟨a1,b1⟩ := hi y hy
    have b2 := (hi z hz).2
    rw [← eq] at b2
    exact privateRow y hy z hz diff _ a1
      (ti (mem y hy _ a1) (mem z hz _ a1) (b1.trans b2.symm)) b1
  have bound := card_le_card (show E.image i ⊆ a from image_subset_iff.mpr fun y hy => (hi y hy).1)
  rw [card_image_iff.mpr inj] at bound
  omega


/-- Six distinct anchors join rows to columns of equal height. Across
any cut there can therefore be at most one increasing edge, if there
are no decreasing edges. -/
theorem one_crossing {α : Type} [DecidableEq α] {a b E : Finset α}
    (na : a.card = 7) (ne : E.card = 6)
    {i j : α → α} (ia : ∀ x ∈ E, i x ∈ a) (jb : ∀ x ∈ E, j x ∈ b)
    (ii : Set.InjOn i ↑E) (ji : Set.InjOn j ↑E)
    {r t : α → ℝ} (anchors : ∀ x ∈ E, r (i x) = t (j x))
    {f : α → α} (perm : a.image f = b) (inc : ∀ p ∈ a, r p ≤ t (f p))
    (w : ℝ) {p q : α} (hp : p ∈ a) (hq : q ∈ a)
    (lp : r p < w) (lq : r q < w) (up : w ≤ t (f p)) (uq : w ≤ t (f q)) : p = q := by
  let R := a.filter fun x => r x < w
  let B := b.filter fun x => t x < w
  let T := E.filter fun x => r (i x) < w
  have low : R.card ≤ B.card + 1 := by
    have bound : (T.image i).card ≤ B.card := by
      have tj : Set.InjOn j ↑T := fun _ hx _ hy => ji (mem_filter.mp hx).1 (mem_filter.mp hy).1
      have ti : Set.InjOn i ↑T := fun _ hx _ hy => ii (mem_filter.mp hx).1 (mem_filter.mp hy).1
      rw [card_image_iff.mpr ti,← card_image_iff.mpr tj]
      apply card_le_card
      apply image_subset_iff.mpr
      intro x hx
      obtain ⟨xe,xr⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨jb x xe,(anchors x xe) ▸ xr⟩
    have sub : E.image i ⊆ a := image_subset_iff.mpr ia
    have spareRow : (a \ E.image i).card = 1 := by
      rw [card_sdiff_of_subset sub,card_image_iff.mpr ii,na,ne]
    have all : R ⊆ T.image i ∪ (a \ E.image i) := by
      intro x hx
      obtain ⟨xa,xr⟩ := mem_filter.mp hx
      by_cases e : x ∈ E.image i
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp e
        exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hz,xr⟩))
      exact mem_union_right _ (mem_sdiff.mpr ⟨xa,e⟩)
    have := (card_le_card all).trans (card_union_le _ _)
    omega
  let V := R.filter fun x => t (f x) < w
  have sub : B ⊆ V.image f := by
    intro y hy
    obtain ⟨yb,yt⟩ := mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (show y ∈ a.image f from perm.symm ▸ yb)
    exact mem_image.mpr ⟨x,mem_filter.mpr
      ⟨mem_filter.mpr ⟨hx,(inc x hx).trans_lt yt⟩,yt⟩,rfl⟩
  have le := (card_le_card sub).trans card_image_le
  have small : (R \ V).card ≤ 1 := by
    rw [card_sdiff_of_subset (show V ⊆ R from filter_subset _ _)]
    omega
  exact card_le_one.mp small p (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,lp⟩,
    fun e => up.not_gt (mem_filter.mp e).2⟩) q
    (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hq,lq⟩,fun e => uq.not_gt (mem_filter.mp e).2⟩)

/-- Seven rows cannot each have a favourite value among six labels
attained in at least four of six injective labellings. -/
theorem favourite {α : Type} [DecidableEq α] {a E : Finset α} {Y : Finset ℝ}
    (na : a.card = 7) (ne : E.card = 6) (ny : Y.card = 6)
    {L : α → α → ℝ} (inj : ∀ x ∈ E, Set.InjOn (L x) ↑a)
    (often : ∀ p ∈ a, ∃ y ∈ Y, 4 ≤ (E.filter fun x => L x p = y).card) : False := by
  choose! u hu using often
  have within := image_subset_iff.mpr (show ∀ p ∈ a, u p ∈ Y from fun p hp => (hu p hp).1)
  have ii : Set.InjOn u ↑a := by
    intro p hp q hq e
    let F := fun p => E.filter fun x => L x p = u p
    have fp : 4 ≤ (F p).card := (hu p hp).2
    have fq : 4 ≤ (F q).card := (hu q hq).2
    have bound := card_le_card (show F p ∪ F q ⊆ E from union_subset
      (filter_subset _ _) (filter_subset _ _))
    have := card_union_add_card_inter (F p) (F q)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (F p ∩ F q).card by omega)
    obtain ⟨xp,xq⟩ := mem_inter.mp hx
    exact inj x (mem_filter.mp xp).1 hp hq
      ((mem_filter.mp xp).2.trans (e.trans (mem_filter.mp xq).2.symm))
  have := card_le_card within
  rw [card_image_iff.mpr ii,na,ny] at this
  omega

/-- The six matchings with one distinguished cell each cannot be ordered
so that their other edges all go strictly upwards. -/
theorem no_order {α : Type} [DecidableEq α] {a b E : Finset α} {Y : Finset ℝ}
    (na : a.card = 7) (ne : E.card = 6) (ny : Y.card = 6)
    {f : α → α → α} (perm : ∀ x ∈ E, a.image (f x) = b)
    {L : α → α → ℝ} {w : ℝ} (off : w ∉ Y)
    (full : ∀ x ∈ E, Y ⊆ a.image fun p => L p (f x p))
    (marked : ∀ x ∈ E, ∃ p ∈ a, L p (f x p) = w)
    (privateL : ∀ x ∈ E, ∀ z ∈ E, x ≠ z → ∀ p ∈ a, ∀ q ∈ a,
      L p (f x p) = w → L q (f z q) = w → p ≠ q ∧ f x p ≠ f z q)
    (r t : α → ℝ)
    (same : ∀ x ∈ E, ∀ p ∈ a, L p (f x p) = w → r p = t (f x p))
    (up : ∀ x ∈ E, ∀ p ∈ a, L p (f x p) ≠ w → r p < t (f x p)) : False := by
  let g := fun x p => L p (f x p)
  have inj : ∀ x ∈ E, Set.InjOn (g x) ↑a := by
    intro x hx
    obtain ⟨p,hp,e⟩ := marked x hx
    have sub : insert w Y ⊆ a.image (g x) :=
      insert_subset (mem_image.mpr ⟨p,hp,e⟩) (full x hx)
    have := card_le_card sub
    rw [card_insert_of_notMem off,ny] at this
    exact card_image_iff.mp (le_antisymm card_image_le (by omega))
  obtain ⟨witness,_⟩ := card_pos.mp (show 0 < E.card by omega)
  let _ : Nonempty α := ⟨witness⟩
  choose! i hi using marked
  let j := fun x => f x (i x)
  have ia : ∀ x ∈ E, i x ∈ a := fun x hx => (hi x hx).1
  have jb : ∀ x ∈ E, j x ∈ b := fun x hx =>
    perm x hx ▸ mem_image_of_mem (f x) (ia x hx)
  have ii : Set.InjOn i ↑E := by
    intro x hx z hz e
    by_contra ne'
    exact (privateL x hx z hz ne' _ (ia x hx) _ (ia z hz)
      (hi x hx).2 (hi z hz).2).1 e
  have ji : Set.InjOn j ↑E := by
    intro x hx z hz e
    by_contra ne'
    exact (privateL x hx z hz ne' _ (ia x hx) _ (ia z hz)
      (hi x hx).2 (hi z hz).2).2 e
  have anchors : ∀ x ∈ E, r (i x) = t (j x) := fun x hx =>
    same x hx _ (ia x hx) (hi x hx).2
  have inc : ∀ x ∈ E, ∀ p ∈ a, r p ≤ t (f x p) := by
    intro x hx p hp
    by_cases e : L p (f x p) = w
    · exact (same x hx p hp e).le
    exact (up x hx p hp e).le
  apply favourite na ne ny inj
  intro p hp
  let B := b.filter fun q => r p < t q
  have high : ∀ x ∈ E, i x ≠ p → f x p ∈ B := by
    intro x hx e
    refine mem_filter.mpr ⟨perm x hx ▸ mem_image_of_mem (f x) hp,up x hx p hp ?_⟩
    intro marked'
    exact e (inj x hx (ia x hx) hp ((hi x hx).2.trans marked'.symm))
  have nonempty : B.Nonempty := by
    obtain ⟨x,hx,z,hz,diff⟩ := one_lt_card.mp (show 1 < E.card by omega)
    by_cases e : i x = p
    · exact ⟨_,high z hz fun e' => diff (ii hx hz (e.trans e'.symm))⟩
    exact ⟨_,high x hx e⟩
  obtain ⟨q,hq,least⟩ := exists_min_image B t nonempty
  obtain ⟨qb,pq⟩ := mem_filter.mp hq
  let V := E.filter fun x => i x = p
  let W := E.filter fun x => j x = q
  have v1 : V.card ≤ 1 := card_le_one.mpr fun x hx z hz =>
    ii (mem_filter.mp hx).1 (mem_filter.mp hz).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
  have w1 : W.card ≤ 1 := card_le_one.mpr fun x hx z hz =>
    ji (mem_filter.mp hx).1 (mem_filter.mp hz).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
  have many : 4 ≤ (E \ (V ∪ W)).card := by
    rw [card_sdiff_of_subset (show V ∪ W ⊆ E from union_subset (filter_subset _ _) (filter_subset _ _))]
    have := card_union_le V W
    omega
  have hit : ∀ x ∈ E \ (V ∪ W), f x p = q := by
    intro x hx
    obtain ⟨xe,xo⟩ := mem_sdiff.mp hx
    have notp : i x ≠ p := fun e => xo (mem_union_left _ (mem_filter.mpr ⟨xe,e⟩))
    have notq : j x ≠ q := fun e => xo (mem_union_right _ (mem_filter.mpr ⟨xe,e⟩))
    obtain ⟨z,hz,ez⟩ := mem_image.mp (show q ∈ a.image (f x) from (perm x xe).symm ▸ qb)
    have below : r z < t q := by
      rw [← ez]
      apply up x xe z hz
      intro mark
      have sz := inj x xe (ia x xe) hz ((hi x xe).2.trans mark.symm)
      exact notq ((congrArg (f x) sz).trans ez)
    have sameRow := one_crossing na ne ia jb ii ji anchors (perm x xe) (inc x xe)
      (t q) hp hz pq below (least _ (high x xe notp)) (by rw [ez])
    exact (congrArg (f x) sameRow).trans ez
  refine ⟨L p q,?_,?_⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (E \ (V ∪ W)).card by omega)
    have xe := (mem_sdiff.mp hx).1
    have fullSet : insert w Y = a.image (g x) := by
      apply eq_of_subset_of_card_le (insert_subset (mem_image.mpr ⟨i x,ia x xe,(hi x xe).2⟩) (full x xe))
      rw [card_insert_of_notMem off,card_image_iff.mpr (inj x xe),na,ny]
    have mem : L p q ∈ insert w Y := by
      rw [fullSet,← hit x hx]
      exact mem_image_of_mem (g x) hp
    rcases mem_insert.mp mem with e | e
    · rw [← hit x hx] at e
      exact (pq.ne ((same x xe p hp e).trans (congrArg t (hit x hx)))).elim
    exact e
  · apply many.trans
    apply card_le_card
    exact fun x hx => mem_filter.mpr ⟨(mem_sdiff.mp hx).1,congrArg (L p) (hit x hx)⟩

/-- The twelve matchings avoid the line of slope k through the centre. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let line := fun l : Finset (ℝ × ℝ) => ∃ z : ℝ × ℝ × ℝ, (z.1 ≠ 0 ∨ z.2.1 ≠ 0) ∧
      l = X.filter fun p => z.1*p.1 + z.2.1*p.2 + z.2.2 = 0
    (∀ l, line l → l.card ≤ 7) →
    (∀ l m n, line l → line m → line n → l.card = 7 → m.card = 7 → n.card = 7 →
      Disjoint l m → Disjoint l n → m = n) →
    ∀ a b c d, line a → line b → line c → line d →
      a.card = 7 → b.card = 7 → c.card = 6 → d.card = 6 →
      Disjoint a b → Disjoint (a ∪ b) (c ∪ d) → Disjoint c d →
      let U := X \ (a ∪ b)
      ∀ s t u v : ℝ × ℝ → ℝ, Set.InjOn s ↑a → Set.InjOn t ↑b →
        Set.InjOn (fun y => (u y,v y)) ↑U → (∀ y ∈ U, u y ≠ 0) →
        (∀ p ∈ a, s p ≠ 0) → (∀ q ∈ b, t q ≠ 0) →
        ∀ k : ℝ, k ≠ 0 → (∀ y ∈ U, y ∈ c ↔ u y = k) → (∀ y ∈ U, y ∈ d ↔ v y = 0) →
        let hit := fun p q y => t q = u y * s p + v y
        (∀ p ∈ a, ∀ q ∈ b, let W := U.filter (hit p q)
          W.card ≤ 5 ∧ line (insert p (insert q W))) →
        (∀ y ∈ U, 2 ≤ ((a ×ˢ b).filter fun z => hit z.1 z.2 y).card) →
        ∀ f : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ,
          (∀ x ∈ c ∪ d, a.image (f x) = b ∧ ∀ y ∈ U,
            (∃ p ∈ a, hit p (f x p) y) ↔ y ≠ x) →
          (∀ E ∈ ({c,d} : Finset _), ∀ x ∈ E, ∀ z ∈ c ∪ d, x ≠ z →
            ∀ p ∈ a, f x p = f z p → ∃ y ∈ E, hit p (f x p) y) →
          (∀ x ∈ c ∪ d, ∀ p ∈ a, t (f x p) ≠ k * s p) → False

/-- Exactly one family of omissions uses the central line, which must
then contain six or seven grid points. -/
def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let line := fun l : Finset (ℝ × ℝ) => ∃ z : ℝ × ℝ × ℝ, (z.1 ≠ 0 ∨ z.2.1 ≠ 0) ∧
      l = X.filter fun p => z.1*p.1 + z.2.1*p.2 + z.2.2 = 0
    (∀ l, line l → l.card ≤ 7) →
    (∀ l m n, line l → line m → line n → l.card = 7 → m.card = 7 → n.card = 7 →
      Disjoint l m → Disjoint l n → m = n) →
    ∀ a b c d, line a → line b → line c → line d →
      a.card = 7 → b.card = 7 → c.card = 6 → d.card = 6 →
      Disjoint a b → Disjoint (a ∪ b) (c ∪ d) → Disjoint c d →
      let U := X \ (a ∪ b)
      ∀ s t u v : ℝ × ℝ → ℝ, Set.InjOn s ↑a → Set.InjOn t ↑b →
        Set.InjOn (fun y => (u y,v y)) ↑U → (∀ y ∈ U, u y ≠ 0) →
        (∀ p ∈ a, s p ≠ 0) → (∀ q ∈ b, t q ≠ 0) →
        ∀ k : ℝ, k ≠ 0 → (∀ y ∈ U, y ∈ c ↔ u y = k) → (∀ y ∈ U, y ∈ d ↔ v y = 0) →
        let hit := fun p q y => t q = u y * s p + v y
        (∀ p ∈ a, ∀ q ∈ b, let W := U.filter (hit p q)
          W.card ≤ 5 ∧ line (insert p (insert q W))) →
        (∀ y ∈ U, 2 ≤ ((a ×ˢ b).filter fun z => hit z.1 z.2 y).card) →
        ∀ f : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ,
          (∀ x ∈ c ∪ d, a.image (f x) = b ∧ ∀ y ∈ U,
            (∃ p ∈ a, hit p (f x p) y) ↔ y ≠ x) →
          (∀ E ∈ ({c,d} : Finset _), ∀ x ∈ E, ∀ z ∈ c ∪ d, x ≠ z →
            ∀ p ∈ a, f x p = f z p → ∃ y ∈ E, hit p (f x p) y) →
          6 ≤ (a.filter fun p => k * s p ∈ b.image t).card →
          (∃ E ∈ ({c,d} : Finset _), (∀ x ∈ c ∪ d, x ∈ E ↔
            ∃ p ∈ a, t (f x p) = k * s p) ∧
            ∀ h : ℝ → ℝ, ¬ ∀ x ∈ E, ∀ p ∈ a,
              t (f x p) ≠ k * s p → h (k*s p) < h (t (f x p))) → False

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro avoid many X gc cap line unique a b c d la lb lc ld na nb nc nd ab both cd U
    s t u v si ti inj un cells _ _ witnesses parallel pencil
  obtain ⟨k,hk⟩ := parallel
  obtain ⟨r,w,ra,wb,hw⟩ := pencil
  let S := fun p => s p - r
  let T := fun q => t q - w
  let V := fun y => u y * r + v y - w
  let hit := fun p q y => T q = u y * S p + V y
  have cap' : ∀ l, line l → l.card ≤ 7 := by
    rintro l ⟨z,hz,rfl⟩
    exact cap _ _ _ hz
  have sub : c ∪ d ⊆ U := by
    have inside : ∀ l, line l → l ⊆ X := by
      rintro l ⟨_,_,rfl⟩
      exact filter_subset _ _
    exact fun p hp => mem_sdiff.mpr ⟨union_subset (inside c lc) (inside d ld) hp,
      disjoint_right.mp both hp⟩
  have sc : c ⊆ U := subset_union_left.trans sub
  have sd : d ⊆ U := subset_union_right.trans sub
  have nk : k ≠ 0 := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < c.card by omega)
    exact (hk p (sc hp)).mp hp ▸ un p (sc hp)
  have si' : Set.InjOn S ↑a := fun _ hx _ hy e => si hx hy (sub_left_inj.mp e)
  have ti' : Set.InjOn T ↑b := fun _ hx _ hy e => ti hx hy (sub_left_inj.mp e)
  have sn : ∀ p ∈ a, S p ≠ 0 := fun p hp => sub_ne_zero.mpr (ra p hp)
  have tn : ∀ q ∈ b, T q ≠ 0 := fun q hq => sub_ne_zero.mpr (wb q hq)
  have inj' : Set.InjOn (fun y => (u y,V y)) ↑U := by
    intro p hp q hq e
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    unfold V at e2
    rw [e1] at e2
    exact inj hp hq (Prod.ext e1 (add_left_cancel (sub_left_inj.mp e2)))
  have pencil' : ∀ y ∈ U, y ∈ d ↔ V y = 0 := by
    intro y hy
    rw [hw y hy]
    exact eq_comm.trans sub_eq_zero.symm
  have onC : ∀ y ∈ c, u y = k := fun y hy => (hk y (sc hy)).mp hy
  have onD : ∀ y ∈ d, V y = 0 := fun y hy => (pencil' y (sd hy)).mp hy
  have ci : Set.InjOn V ↑c := fun y hy z hz e =>
    inj' (sc hy) (sc hz) (Prod.ext ((onC y hy).trans (onC z hz).symm) e)
  have di : Set.InjOn u ↑d := fun y hy z hz e =>
    inj' (sd hy) (sd hz) (Prod.ext e ((onD y hy).trans (onD z hz).symm))
  have nonc : 0 ∉ c.image V := by
    intro bad
    obtain ⟨y,hy,e⟩ := mem_image.mp bad
    exact disjoint_left.mp cd hy ((pencil' y (sc hy)).mpr e)
  have nond : 0 ∉ d.image u := by
    intro bad
    obtain ⟨y,hy,e⟩ := mem_image.mp bad
    exact un y (sd hy) e
  have diff : k ∉ d.image u := by
    intro bad
    obtain ⟨y,hy,e⟩ := mem_image.mp bad
    exact disjoint_right.mp cd hy ((hk y (sd hy)).mpr e)
  have trans : ∀ p q y, hit p q y ↔ t q = u y * s p + v y := by
    intro p q y
    unfold hit S T V
    constructor <;> intro h <;> linarith
  have cells' : ∀ p ∈ a, ∀ q ∈ b, let W := U.filter (hit p q)
      W.card ≤ 5 ∧ line (insert p (insert q W)) := by
    intro p hp q hq W
    have eq : W = U.filter fun y => t q = u y * s p + v y :=
      filter_congr fun y _ => trans p q y
    rw [eq]
    exact cells p hp q hq
  choose! f hf using witnesses
  have matchings : ∀ x ∈ c ∪ d, a.image (f x) = b ∧ ∀ y ∈ U,
      (∃ p ∈ a, hit p (f x p) y) ↔ y ≠ x := by
    intro x hx
    refine ⟨(hf x hx).1,fun y hy => ?_⟩
    simp only [trans]
    exact (hf x hx).2 y hy
  let P := fun x p => T (f x p) - k * S p
  let Q := fun x p => T (f x p) / S p
  have perm : ∀ x ∈ c ∪ d, a.image (f x) = b := fun x hx => (hf x hx).1
  have qn : ∀ x ∈ c ∪ d, ∀ p ∈ a, Q x p ≠ 0 := fun x hx p hp =>
    div_ne_zero (tn _ (perm x hx ▸ mem_image_of_mem (f x) hp)) (sn p hp)
  have link : ∀ x ∈ c ∪ d, ∀ p ∈ a, P x p = S p * (Q x p - k) := by
    intro x _ p hp
    unfold P Q
    field_simp [sn p hp]
  have cHit : ∀ x p, ∀ y ∈ c, hit p (f x p) y ↔ P x p = V y := by
    intro x p y hy
    unfold hit P
    rw [onC y hy]
    constructor <;> intro h <;> linarith
  have dHit : ∀ x, ∀ p ∈ a, ∀ y ∈ d, hit p (f x p) y ↔ Q x p = u y := by
    intro x p hp y hy
    unfold hit Q
    rw [onD y hy,add_zero,div_eq_iff (sn p hp)]
  have hitsC : ∀ x ∈ c ∪ d, ∀ y ∈ c, V y ∈ a.image (P x) ↔ y ≠ x := by
    intro x hx y hy
    rw [← (matchings x hx).2 y (sc hy),mem_image]
    exact exists_congr fun p => and_congr_right fun _ => (cHit x p y hy).symm
  have hitsD : ∀ x ∈ c ∪ d, ∀ y ∈ d, u y ∈ a.image (Q x) ↔ y ≠ x := by
    intro x hx y hy
    rw [← (matchings x hx).2 y (sd hy),mem_image]
    exact exists_congr fun p => and_congr_right fun hp => (dHit x p hp y hy).symm
  have totals : ∀ x ∈ c ∪ d, ∀ z ∈ c ∪ d,
      (∑ i ∈ a, P x i) = (∑ i ∈ a, P z i) ∧
      (∏ i ∈ a, Q x i) = ∏ i ∈ a, Q z i := by
    intro x hx z hz
    obtain ⟨add,mul⟩ := labels na nb (perm x hx) (perm z hz) T
    unfold P Q
    constructor
    · conv_lhs => rw [sum_sub_distrib]
      conv_rhs => rw [sum_sub_distrib]
      rw [add]
    · rw [prod_div_distrib,prod_div_distrib,mul]
  have law : ∀ E ∈ ({c,d} : Finset _), ∀ x ∈ E, ∀ z ∈ c ∪ d, x ≠ z →
      ∀ p ∈ a, f x p = f z p → ∃ y ∈ E, hit p (f x p) y := by
    intro E he x hx z hz ne p hp eq
    have sh := fun (h : x ∈ c ∪ d) =>
      share na nc nd cd nk sn ci di nonc nond diff link qn hitsC hitsD totals h hz ne hp
        (by unfold P; rw [eq]) (by unfold Q; rw [eq])
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl | rfl
    · obtain ⟨y,hy,e⟩ := mem_image.mp ((sh (mem_union_left _ hx)).1 hx)
      exact ⟨y,hy,(cHit x p y hy).mpr e.symm⟩
    · obtain ⟨y,hy,e⟩ := mem_image.mp ((sh (mem_union_right _ hx)).2 hx)
      exact ⟨y,hy,(dHit x p hp y hy).mpr e.symm⟩
  have two := support nc nd cd sub matchings law
  by_cases free : ∀ x ∈ c ∪ d, ∀ p ∈ a, T (f x p) ≠ k * S p
  · exact avoid X gc cap' unique a b c d la lb lc ld na nb nc nd ab both cd
      S T u V si' ti' inj' un sn tn k nk hk pencil' cells' two f matchings law free
  have step := many X gc cap' unique a b c d la lb lc ld na nb nc nd ab both cd
      S T u V si' ti' inj' un sn tn k nk hk pencil' cells' two f matchings law
  have priv : ∀ x ∈ c ∪ d, ∀ z ∈ c ∪ d, x ≠ z → ∀ p ∈ a, f x p = f z p →
      T (f x p) ≠ k * S p := by
    intro x hx z hz ne p hp e cen
    rcases mem_union.mp hx with xc | xd
    · obtain ⟨y,hy,g⟩ := law c (by simp) x xc z hz ne p hp e
      apply nonc
      exact mem_image.mpr ⟨y,hy,((cHit x p y hy).mp g).symm.trans (sub_eq_zero.mpr cen)⟩
    · obtain ⟨y,hy,g⟩ := law d (by simp) x xd z hz ne p hp e
      apply diff
      exact mem_image.mpr ⟨y,hy,((dHit x p hp y hy).mp g).symm.trans
        ((div_eq_iff (sn p hp)).mpr cen)⟩
  let cen := fun x => ∃ p ∈ a, T (f x p) = k * S p
  let big := 6 ≤ (a.filter fun p => k * S p ∈ b.image T).card
  have lc' : ∀ x ∈ c, cen x → big ∧ ∀ z ∈ c, cen z := by
    rintro x hx ⟨p,hp,h⟩
    have full : ∀ z ∈ c, d.image u ⊆ a.image (Q z) := by
      intro z hz q hq
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
      exact (hitsD z (mem_union_left _ hz) y hy).mpr
        (fun e => disjoint_left.mp cd hz (e ▸ hy))
    exact centre na nc ti' (fun z hz => perm z (mem_union_left _ hz))
      (fun z hz j hj => priv z (mem_union_left _ hz) j (mem_union_left _ hj))
      (j := k) (L := Q) (fun _ _ i hi => div_eq_iff (sn i hi))
      ((card_image_iff.mpr di).trans nd) full
      (fun z hz j hj => .inr ⟨nond,(totals z (mem_union_left _ hz) j (mem_union_left _ hj)).2⟩)
      hx hp h
  have ld' : ∀ x ∈ d, cen x → big ∧ ∀ z ∈ d, cen z := by
    rintro x hx ⟨p,hp,h⟩
    have full : ∀ z ∈ d, c.image V ⊆ a.image (P z) := by
      intro z hz q hq
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
      exact (hitsC z (mem_union_right _ hz) y hy).mpr
        (fun e => disjoint_left.mp cd hy (e.symm ▸ hz))
    exact centre na nd ti' (fun z hz => perm z (mem_union_right _ hz))
      (fun z hz j hj => priv z (mem_union_right _ hz) j (mem_union_right _ hj))
      (j := 0) (L := P) (fun _ _ _ _ => sub_eq_zero)
      ((card_image_iff.mpr ci).trans nc) full
      (fun z hz j hj => .inl (totals z (mem_union_right _ hz) j (mem_union_right _ hj)).1)
      hx hp h
  have clash : (∀ z ∈ c, cen z) → (∀ z ∈ d, cen z) → False := by
    intro cc dd
    have nn : (c ∪ d).card = 12 := by rw [card_union_of_disjoint cd,nc,nd]
    apply other_family na nn ti' perm priv
    intro z hz
    exact (mem_union.mp hz).elim (cc z) (dd z)
  let obstruct := fun E : Finset (ℝ × ℝ) => ∀ h : ℝ → ℝ, ¬ ∀ x ∈ E, ∀ p ∈ a,
    T (f x p) ≠ k * S p → h (k*S p) < h (T (f x p))
  have obstacle : ∀ E : Finset (ℝ × ℝ), E ⊆ c ∪ d → E.card = 6 →
      (∀ x ∈ E, cen x) → ∀ (L : ℝ × ℝ → ℝ × ℝ → ℝ) (w : ℝ) (Y : Finset ℝ),
      w ∉ Y → Y.card = 6 →
      (∀ x ∈ E, Y ⊆ a.image (fun p => L p (f x p))) →
      (∀ x ∈ E, ∀ p ∈ a, L p (f x p) = w ↔ T (f x p) = k * S p) →
      obstruct E := by
    intro E subE nE centres L j Y off ny full toCenter height up
    refine no_order na nE ny (fun x hx => perm x (subE hx)) off (L := L) full ?_ ?_
      (fun p => height (k * S p)) (fun q => height (T q)) ?_ ?_
    · intro x hx
      obtain ⟨p,hp,eq⟩ := centres x hx
      exact ⟨p,hp,(toCenter x hx p hp).mpr eq⟩
    · intro x hx z hz ne p hp q hq jp jq
      have lp := (toCenter x hx p hp).mp jp
      have lq := (toCenter z hz q hq).mp jq
      have fq : f x p ≠ f z q := by
        intro e
        have pq := si' hp hq (mul_left_cancel₀ nk
          (lp.symm.trans ((congrArg T e).trans lq)))
        subst q
        exact priv x (subE hx) z (subE hz) ne p hp e lp
      exact ⟨fun pq => fq (ti' (perm x (subE hx) ▸ mem_image_of_mem (f x) hp)
        (perm z (subE hz) ▸ mem_image_of_mem (f z) hq)
        (lp.trans ((congrArg (fun i => k * S i) pq).trans lq.symm))),fq⟩
    · intro x hx p hp eq
      exact congrArg height ((toCenter x hx p hp).mp eq).symm
    · intro x hx p hp diff
      exact up x hx p hp (mt (toCenter x hx p hp).mpr diff)
  have cOrd : (∀ x ∈ c, cen x) → obstruct c := by
    intro all
    refine obstacle c subset_union_left nc all (fun p q => T q / S p) k (d.image u)
      diff ((card_image_iff.mpr di).trans nd) ?_ (fun _ _ p hp => div_eq_iff (sn p hp))
    intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (hitsD x (mem_union_left _ hx) z hz).mpr
      (fun e => disjoint_left.mp cd hx (e ▸ hz))
  have dOrd : (∀ x ∈ d, cen x) → obstruct d := by
    intro all
    refine obstacle d subset_union_right nd all (fun p q => T q - k * S p) 0 (c.image V)
      nonc ((card_image_iff.mpr ci).trans nc) ?_ (fun _ _ _ _ => sub_eq_zero)
    intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (hitsC x (mem_union_right _ hx) z hz).mpr
      (fun e => disjoint_left.mp cd hz (e.symm ▸ hx))
  push Not at free
  obtain ⟨x,hx,p,hp,e⟩ := free
  rcases mem_union.mp hx with xc | xd
  · obtain ⟨large,all⟩ := lc' x xc ⟨p,hp,e⟩
    refine step large ⟨c,by simp,(fun z hz => ⟨all z,fun h => ?_⟩),cOrd all⟩
    exact (mem_union.mp hz).elim id fun zd => (clash all (ld' z zd h).2).elim
  · obtain ⟨large,all⟩ := ld' x xd ⟨p,hp,e⟩
    refine step large ⟨d,by simp,(fun z hz => ⟨all z,fun h => ?_⟩),dOrd all⟩
    exact (mem_union.mp hz).elim (fun zc => (clash (lc' z zc h).2 all).elim) id

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
