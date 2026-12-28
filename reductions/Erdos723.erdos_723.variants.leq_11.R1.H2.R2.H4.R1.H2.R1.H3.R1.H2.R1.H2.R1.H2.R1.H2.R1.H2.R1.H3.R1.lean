import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! A cut bound for marked Latin squares. Each nonzero square contributes
at most six crossing pairs. Three row cuts force the distinguished
matching down to three orbits under the dihedral symmetries of the grid. -/
-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3
-- Source: reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean
-- Credit: @denstu473 for the grid, canonical partner and move_valid.
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
open Finset

private abbrev Cell := Fin 10 × Fin 10
private abbrev Family := Fin 9 → Cell → Fin 10

private def marks : Finset Cell := {(0,0), (0,1), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (0,2), (0,5), (1,2), (1,3), (2,3), (2,4), (3,4), (3,5)}

private def Valid (F : Family) : Prop :=
  (∀ i, Function.Injective fun x : Cell => (x.1, F i x)) ∧
  (∀ i, Function.Injective fun x : Cell => (x.2, F i x)) ∧
  (∀ i j, i ≠ j → Function.Injective fun x : Cell => (F i x, F j x)) ∧
  (∀ i c, let k := (marks.filter fun x => F i x = c).card
          if i.val = 0 then k = 0 ∨ k = 2 else k = 1 ∨ k = 3)

private def move (F : Family) (r c : Equiv.Perm (Fin 10)) : Family :=
  fun i x => F i (r x.1, c x.2)

private def Preserves (r c : Equiv.Perm (Fin 10)) : Prop :=
  ∀ x : Cell, (r x.1, c x.2) ∈ marks ↔ x ∈ marks

private lemma move_valid {F : Family} (v : Valid F) {r c : Equiv.Perm (Fin 10)}
    (h : Preserves r c) : Valid (move F r c) := by
  let e : Cell ≃ Cell := Equiv.prodCongr r c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x y hxy
    have hxy' : (x.1, F i (e x)) = (y.1, F i (e y)) := hxy
    obtain ⟨a, b⟩ := Prod.mk.inj hxy'
    exact e.injective (v.1 i (Prod.ext (congrArg r a) b))
  · intro i x y hxy
    have hxy' : (x.2, F i (e x)) = (y.2, F i (e y)) := hxy
    obtain ⟨a, b⟩ := Prod.mk.inj hxy'
    exact e.injective (v.2.1 i (Prod.ext (congrArg c a) b))
  · intro i j hij x y hxy
    exact e.injective (v.2.2.1 i j hij hxy)
  · intro i a
    have count : (marks.filter fun x => move F r c i x = a).card =
        (marks.filter fun x => F i x = a).card := by
      apply Finset.card_bij (fun x _ => e x)
      · intro x hx
        rw [mem_filter] at hx ⊢
        exact ⟨(h x).mpr hx.1, hx.2⟩
      · intro x hx y hy he
        exact e.injective he
      · intro y hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        rw [mem_filter] at hy ⊢
        have hh := h (e.symm y)
        change e (e.symm y) ∈ marks ↔ e.symm y ∈ marks at hh
        refine ⟨hh.mp (by simpa using hy.1), ?_⟩
        change F i (e (e.symm y)) = a
        simpa using hy.2
    simpa only [count] using v.2.2.2 i a

private def Partner (F : Family) (x : Cell) : Prop :=
  x ∈ marks ∧ x ≠ (0, 0) ∧ F 0 x = F 0 (0, 0)

private def index (x : Cell) : ℕ := 10 * x.1.val + x.2.val

private def matching (F : Family) : ℕ :=
  ∑ e ∈ marks ×ˢ marks,
    if index e.1 < index e.2 ∧ F 0 e.1 = F 0 e.2
    then 2 ^ (100 * index e.1 + index e.2) else 0

private def Canonical (F : Family) (x : Cell) : Prop :=
  ∀ (r c : Equiv.Perm (Fin 10)) (y : Cell), Preserves r c → Partner (move F r c) y →
    index x ≤ index y ∧ (index x = index y → matching F ≤ matching (move F r c))

private abbrev D := Fin 10
private abbrev I := Fin 9
private abbrev Pairs := Finset (Cell × Cell)

private def across (S : Finset Cell) : Pairs :=
  (S ×ˢ (marks \ S)).filter fun z => z.1.1 ≠ z.2.1 ∧ z.1.2 ≠ z.2.2

private def hits (F : Family) (S : Finset Cell) (i : I) : Pairs :=
  (across S).filter fun z => F i z.1 = F i z.2

private lemma meet {F : Family} (v : Valid F) (x y : Cell)
    (a : x.1 ≠ y.1) (b : x.2 ≠ y.2) : ∃ i, F i x = F i y := by
  have each (i : I) : ∃ j : D, F i (y.1,j) = F i x := by
    have inj : Function.Injective (fun j => F i (y.1,j)) :=
      fun j k h => congrArg Prod.snd (show (y.1,j) = (y.1,k) from v.1 i (Prod.ext rfl h))
    exact (Finite.injective_iff_bijective.mp inj).2 (F i x)
  choose g hg using each
  have inj : Function.Injective g := by
    intro i j eq
    by_contra ne
    have h := hg j
    rw [← eq] at h
    exact a (@congrArg Cell D x (y.1,g i) (fun p : Cell => p.1) (show (y.1,g i) = x from v.2.2.1 i j ne
      (Prod.ext (hg i) h)).symm)
  have cover : univ.image g = univ.erase x.2 := by
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨i,_,rfl⟩ := mem_image.mp hk
      refine mem_erase.mpr ⟨fun eq => a ?_,mem_univ _⟩
      exact @congrArg Cell D x (y.1,g i) (fun p : Cell => p.1) (show (y.1,g i) = x from v.2.1 i (Prod.ext eq (hg i))).symm
    · rw [card_image_of_injective _ inj,card_erase_of_mem (mem_univ _)]
      simp [I,D]
  obtain ⟨i,_,hi⟩ := mem_image.mp (show y.2 ∈ univ.image g by
    rw [cover]; exact mem_erase.mpr ⟨b.symm,mem_univ _⟩)
  exact ⟨i,by simpa only [hi] using (hg i).symm⟩

private lemma six {F : Family} (v : Valid F) {S : Finset Cell} (sub : S ⊆ marks)
    {i : I} (ne : i ≠ 0) : (hits F S i).card ≤ 6 := by
  let f := F i
  let count (c : D) := (marks.filter fun x => f x = c).card
  let n (c : D) := ((hits F S i).filter fun z => f z.1 = c).card
  have single (c : D) : n c + 1 ≤ count c := by
    let A := S.filter fun x => f x = c
    let B := (marks \ S).filter fun x => f x = c
    have split : A.card + B.card = count c := by
      rw [← card_union_of_disjoint (show Disjoint A B by
        exact disjoint_left.mpr fun x hx hy =>
          (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_filter.mp hx).1)]
      unfold count
      congr 1
      ext x
      simp only [A,B,mem_union,mem_filter,mem_sdiff]
      exact ⟨fun h => h.elim (fun ⟨s,e⟩ => ⟨sub s,e⟩) (fun ⟨⟨m,_⟩,e⟩ => ⟨m,e⟩),
        fun ⟨m,e⟩ => (em (x ∈ S)).elim (fun s => Or.inl ⟨s,e⟩) (fun s => Or.inr ⟨⟨m,s⟩,e⟩)⟩
    have bound : n c ≤ A.card * B.card := by
      rw [← card_product]
      apply card_le_card
      intro z hz
      obtain ⟨hz,eq⟩ := mem_filter.mp hz
      obtain ⟨hz,h⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp hz).1
      exact mem_product.mpr ⟨mem_filter.mpr ⟨l,eq⟩,mem_filter.mpr ⟨r,h.symm.trans eq⟩⟩
    have k : count c = 1 ∨ count c = 3 := by
      simpa only [if_neg (show i.val ≠ 0 from fun h => ne (Fin.ext h))] using v.2.2.2 i c
    have small : A.card ≤ 3 := by omega
    interval_cases A.card <;> omega
  have tot : ∑ c, count c = 16 := by
    have h := card_eq_sum_card_fiberwise (f := f) (s := marks) (t := univ)
      (fun _ _ => mem_univ _)
    exact h.symm.trans (by decide)
  have hh : ∑ c, n c = (hits F S i).card :=
    (card_eq_sum_card_fiberwise (f := fun z => f z.1) (s := hits F S i) (t := univ)
      (fun _ _ => mem_univ _)).symm
  have le := sum_le_sum (s := univ) fun c _ => single c
  rw [sum_add_distrib,tot,hh] at le
  simp [D] at le
  omega

private lemma cut {F : Family} (v : Valid F) {S : Finset Cell} (sub : S ⊆ marks) :
    (across S).card ≤ (hits F S 0).card + 48 := by
  have cover : across S ⊆ univ.biUnion (hits F S) := by
    intro z hz
    obtain ⟨a,b⟩ := (mem_filter.mp hz).2
    obtain ⟨i,h⟩ := meet v z.1 z.2 a b
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hz,h⟩⟩
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  rw [← add_sum_erase _ _ (mem_univ 0)]
  exact Nat.add_le_add_left (show ∑ i ∈ univ.erase (0 : I), (hits F S i).card ≤ 48 from
    (sum_le_sum fun i hi => six v sub (mem_erase.mp hi).1).trans
      (by rw [sum_const,card_erase_of_mem (mem_univ _)]; decide)) _

private def evenSide : Finset Cell := {(0,0),(0,1),(0,2),(0,5),(2,0),(2,1),(2,3),(2,4)}
private def lefts : Finset Cell := {(0,2),(0,5),(2,3),(2,4)}
private def rights : Finset Cell := {(1,2),(1,3),(3,4),(3,5)}

private def spin : Equiv.Perm D := ([0,1,2,3] : List D).formPerm
private def wheel : Equiv.Perm D := ([2,3,4,5] : List D).formPerm
private def rot (i : Fin 8) := spin ^ (i.val % 4) * (if i.val < 4 then 1 else Equiv.swap 1 3)
private def col (i : Fin 8) (b : Bool) := wheel ^ (i.val % 4) * (if i.val < 4 then 1 else Equiv.swap 2 5 * Equiv.swap 3 4) * (if b then Equiv.swap 0 1 else 1)

set_option maxHeartbeats 2000000 in
private lemma outer {F : Family} (can : Canonical F (2,1)) (z : Cell × Cell)
    (hz : z ∈ hits F evenSide 0) : z.1 ∈ lefts ∧ z.2 ∈ rights := by
  have preserve : ∀ i b, ∀ x : Cell,
      (rot i x.1, col i b x.2) ∈ marks ↔ x ∈ marks := by decide +kernel
  have table : ∀ z ∈ across evenSide, (z.1 ∈ lefts ∧ z.2 ∈ rights) ∨
      ∃ i b, ∃ y ∈ marks, y ≠ (0,0) ∧ index y < index (2,1) ∧
        ((rot i 0, col i b 0) = z.1 ∧ (rot i y.1, col i b y.2) = z.2 ∨
        (rot i 0, col i b 0) = z.2 ∧ (rot i y.1, col i b y.2) = z.1) := by
    decide +kernel
  obtain ⟨ha,h⟩ := mem_filter.mp hz
  rcases table z ha with yes|⟨i,b,y,hy,ne,lt,p⟩
  · exact yes
  exfalso
  apply (not_le_of_gt lt) (can (rot i) (col i b) y (preserve i b) ?_).1
  refine ⟨hy,ne,?_⟩
  unfold move
  rcases p with ⟨p,q⟩|⟨p,q⟩
  · rw [p,q]; exact h.symm
  · rw [p,q]; exact h

private lemma two {F : Family} (v : Valid F) {x y z : Cell} (a : x ∈ marks) (b : y ∈ marks)
    (c : z ∈ marks) (xy : x ≠ y) (xz : x ≠ z)
    (h : F 0 x = F 0 y) (k : F 0 x = F 0 z) : y = z := by
  by_contra yz
  have sub : ({x,y,z} : Finset Cell) ⊆ marks.filter (fun t => F 0 t = F 0 x) := by
    simp [insert_subset_iff,a,b,c,← h,← k]
  have l := card_le_card sub
  simp [xy,xz,yz] at l
  have t := v.2.2.2 0 (F 0 x)
  simp only [Fin.val_zero,if_true] at t
  omega

private lemma partners {F : Family} (v : Valid F) (can : Canonical F (2,1)) :
    ∀ x ∈ lefts, ∃ y ∈ rights, x.2 ≠ y.2 ∧ F 0 x = F 0 y := by
  let S := hits F evenSide 0
  have l : 4 ≤ S.card := by
    have h := cut v (show evenSide ⊆ marks by decide)
    rw [show (across evenSide).card = 52 by decide +kernel] at h
    exact Nat.le_of_add_le_add_right (show 4 + 48 ≤ S.card + 48 from h)
  have inj : Set.InjOn (fun z : Cell × Cell => z.1) (S : Set (Cell × Cell)) := by
    rintro ⟨x,y⟩ h ⟨u,z⟩ k eq
    change x = u at eq
    subst u
    have hx := outer can _ h
    have hz := outer can _ k
    refine Prod.ext rfl ?_
    exact two v ((show lefts ⊆ marks by decide) hx.1) ((show rights ⊆ marks by decide) hx.2)
      ((show rights ⊆ marks by decide) hz.2)
      (by intro e; change x = y at e; subst y; exact disjoint_left.mp (show Disjoint lefts rights by decide) hx.1 hx.2)
      (by intro e; change x = z at e; subst z; exact disjoint_left.mp (show Disjoint lefts rights by decide) hx.1 hz.2)
      (mem_filter.mp h).2 (mem_filter.mp k).2
  have eq : S.image Prod.fst = lefts := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun z hz => (outer can z hz).1) ?_
    rw [card_image_of_injOn inj]
    exact l
  intro x hx
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp (show x ∈ S.image Prod.fst by rw [eq]; exact hx)
  exact ⟨b,(outer can _ h).2,(mem_filter.mp (mem_filter.mp h).1).2.2,(mem_filter.mp h).2⟩

private def center : Finset Cell := {(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)}
private def core : Pairs :=
  {((0,0),(2,1)),((0,1),(2,0)),((1,0),(3,1)),((1,1),(3,0))}

private def Contains (F : Family) (L : Pairs) : Prop := ∀ z ∈ L, F 0 z.1 = F 0 z.2

private lemma outerFull {F : Family} (v : Valid F) (can : Canonical F (2,1)) :
    ∀ y ∈ rights, ∃ x ∈ lefts, F 0 x = F 0 y := by
  have p := partners v can
  choose! g hg using p
  have inj : Set.InjOn g (lefts : Set Cell) := by
    intro x hx y hy eq
    have gx := (hg x hx).1
    have gy := (hg y hy).1
    have l : lefts ⊆ marks := by decide
    have d : Disjoint lefts rights := by decide
    have keep := (hg x hx).2.2
    rw [eq] at keep
    exact two v ((show rights ⊆ marks by decide) gy) (l hx) (l hy)
      (fun h => disjoint_left.mp d hx (h ▸ gy)) (fun h => disjoint_left.mp d hy (h ▸ gy))
      keep.symm (hg y hy).2.2.symm
  have eq : lefts.image g = rights := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun x hx => (hg x hx).1) (by rw [card_image_of_injOn inj]; decide)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (show y ∈ lefts.image g by rwa [eq])
  exact ⟨x,hx,(hg x hx).2.2⟩

private lemma forced {F : Family} (v : Valid F) (can : Canonical F (2,1)) :
    Contains F core := by
  have l : lefts ⊆ marks := by decide
  have r : rights ⊆ marks := by decide
  have m : center ⊆ marks := by decide
  have dl : Disjoint center lefts := by decide
  have dr : Disjoint center rights := by decide
  have lr : Disjoint lefts rights := by decide
  have tab : ∀ z ∈ core, z.1 ∈ center ∧ ∀ y ∈ marks, z.1.1 ≠ y.1 → z.1.2 ≠ y.2 →
      y ∈ lefts ∨ y ∈ rights ∨ y = z.2 ∨
      (z.1,y) ∈ across evenSide ∨ (y,z.1) ∈ across evenSide := by decide +kernel
  intro z hz
  obtain ⟨hx,t⟩ := tab z hz
  let S := marks.filter fun y => F 0 y = F 0 z.1
  have anchor : z.1 ∈ S := mem_filter.mpr ⟨m hx,rfl⟩
  have cnt : S.card = 0 ∨ S.card = 2 := by
    simpa only [Fin.val_zero,if_true] using v.2.2.2 0 (F 0 z.1)
  have pos := card_pos.mpr ⟨_,anchor⟩
  obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1 < S.card by omega) z.1
  obtain ⟨hy,eq⟩ := mem_filter.mp hy
  have a : z.1.1 ≠ y.1 := fun e => ne (v.1 0 (Prod.ext e.symm eq))
  have b : z.1.2 ≠ y.2 := fun e => ne (v.2.1 0 (Prod.ext e.symm eq))
  rcases t y hy a b with u|u|u|u|u
  · obtain ⟨w,hw,_,h⟩ := partners v can y u
    have e := two v hy (m hx) (r hw) ne (fun h => disjoint_left.mp lr u (h.symm ▸ hw)) eq h
    exact (disjoint_left.mp dr hx (e.symm ▸ hw)).elim
  · obtain ⟨w,hw,h⟩ := outerFull v can y u
    have e := two v hy (m hx) (l hw) ne (fun h => disjoint_left.mp lr hw (h ▸ u)) eq h.symm
    exact (disjoint_left.mp dl hx (e.symm ▸ hw)).elim
  · rw [← u]; exact eq.symm
  · exact (disjoint_left.mp dl hx (outer can (z.1,y) (mem_filter.mpr ⟨u,eq.symm⟩)).1).elim
  · exact (disjoint_left.mp dr hx (outer can (y,z.1) (mem_filter.mpr ⟨u,eq⟩)).2).elim

private def layout (a b c d : Cell) : Pairs :=
  core ∪ {((0,2),a),((0,5),b),((2,3),c),((2,4),d)}

private def A := layout (3,5) (1,3) (3,4) (1,2)
private def B := layout (3,5) (1,2) (3,4) (1,3)
private def C := layout (3,4) (1,3) (3,5) (1,2)

private def first : Finset Cell := {(0,0),(0,1),(0,2),(0,5),(1,0),(1,1),(1,2),(1,3)}
private def middle : Finset Cell := {(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,3),(2,4)}

private lemma blocked {F : Family} (v : Valid F) {L : Pairs} (h : Contains F L)
    (S : Finset Cell) (sub : S ⊆ marks)
    (cap : (S ∩ center).card + 48 < (across S).card)
    (w : ∀ x ∈ S, x ∈ center ∨ ∃ y ∈ S, x ≠ y ∧ ((x,y) ∈ L ∨ (y,x) ∈ L)) :
    False := by
  have small : (hits F S 0).card ≤ (S ∩ center).card := by
    apply card_le_card_of_injOn (fun z => z.1)
    · intro z hz
      obtain ⟨ha,eq⟩ := mem_filter.mp hz
      obtain ⟨hh,diff,_⟩ := mem_filter.mp ha
      obtain ⟨hx,hy⟩ := mem_product.mp hh
      obtain ⟨hm,out⟩ := mem_sdiff.mp hy
      refine mem_inter.mpr ⟨hx,?_⟩
      rcases w z.1 hx with t|⟨y,u,ne,p⟩
      · exact t
      have link : F 0 z.1 = F 0 y := p.elim (fun a => h _ a) (fun b => (h _ b).symm)
      have q := two v (sub hx) hm (sub u) (fun k => diff (congrArg Prod.fst k)) ne eq link
      exact (out (q.symm ▸ u)).elim
    · rintro ⟨x,y⟩ hy ⟨u,z⟩ hz eq
      change x = u at eq
      subst u
      obtain ⟨a,b⟩ := mem_filter.mp hy
      obtain ⟨c,d⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp a).1
      have t := (mem_product.mp (mem_filter.mp c).1).2
      refine Prod.ext rfl ?_
      exact two v (sub l) (mem_sdiff.mp r).1 (mem_sdiff.mp t).1
        (fun e => (mem_sdiff.mp r).2 (e ▸ l)) (fun e => (mem_sdiff.mp t).2 (e ▸ l)) b d
  exact (not_le_of_gt cap) ((cut v sub).trans (Nat.add_le_add_right small _))

private lemma changeGrid {F : Family} (v : Valid F) {L : Pairs} (h : Contains F L)
    (K : Pairs) (i : Fin 8)
    (pres : ∀ x : Cell, (rot i x.1, col i false x.2) ∈ marks ↔ x ∈ marks)
    (rel : ∀ z ∈ K, let p := (rot i z.1.1,col i false z.1.2)
                    let q := (rot i z.2.1,col i false z.2.2)
                    (p,q) ∈ L ∨ (q,p) ∈ L) :
    ∃ G, Valid G ∧ Contains G K := by
  refine ⟨move F (rot i) (col i false),move_valid v pres,?_⟩
  intro z hz
  rcases rel z hz with p|p
  · exact h _ p
  · exact (h _ p).symm

private lemma different {F : Family} (v : Valid F) {x y u w : Cell}
    (hx : x ∈ lefts) (hy : y ∈ lefts) (hu : u ∈ rights)
    (ne : x ≠ y) (a : F 0 x = F 0 u) (b : F 0 y = F 0 w) : u ≠ w := by
  rintro rfl
  have d := disjoint_left.mp (show Disjoint lefts rights by decide)
  have sub : lefts ⊆ marks := by decide
  exact ne (two v ((show rights ⊆ marks by decide) hu) (sub hx) (sub hy)
    (fun h => d hx (h ▸ hu)) (fun h => d hy (h ▸ hu)) a.symm b.symm)

def H1 : Prop := ¬ ∃ F, Valid F ∧ Contains F A
def H2 : Prop := ¬ ∃ F, Valid F ∧ Contains F B
def H3 : Prop := ¬ ∃ F, Valid F ∧ Contains F C

set_option maxRecDepth 6000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro ha hb hc F x v _ can eq
  subst x
  change Valid F at v
  change Canonical F (2,1) at can
  obtain ⟨a,pa,da,ea⟩ := partners v can (0,2) (by decide)
  obtain ⟨b,pb,db,eb⟩ := partners v can (0,5) (by decide)
  obtain ⟨c,pc,dc,ec⟩ := partners v can (2,3) (by decide)
  obtain ⟨d,pd,dd,ed⟩ := partners v can (2,4) (by decide)
  have h : Contains F (layout a b c d) := by
    intro z hz
    rcases mem_union.mp hz with r|r
    · exact forced v can z r
    simp only [mem_insert,mem_singleton] at r
    rcases r with rfl|rfl|rfl|rfl
    · exact ea
    · exact eb
    · exact ec
    · exact ed
  have cases' : ∀ a ∈ rights, ∀ b ∈ rights, ∀ c ∈ rights, ∀ d ∈ rights,
      (2 : D) ≠ a.2 → (5 : D) ≠ b.2 → (3 : D) ≠ c.2 → (4 : D) ≠ d.2 →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (a,b,c,d) = ((1,3),(1,2),(3,4),(3,5)) ∨
      (a,b,c,d) = ((1,3),(3,4),(3,5),(1,2)) ∨
      (a,b,c,d) = ((1,3),(3,4),(1,2),(3,5)) ∨
      (a,b,c,d) = ((3,5),(1,3),(3,4),(1,2)) ∨ (a,b,c,d) = ((3,5),(1,2),(3,4),(1,3)) ∨
      (a,b,c,d) = ((3,5),(3,4),(1,2),(1,3)) ∨
      (a,b,c,d) = ((3,4),(1,3),(3,5),(1,2)) ∨
      (a,b,c,d) = ((3,4),(1,3),(1,2),(3,5)) ∨
      (a,b,c,d) = ((3,4),(1,2),(3,5),(1,3)) := by decide +kernel
  have dis {p q u w : Cell} (hu : u ∈ rights) (a : F 0 p = F 0 u) (b : F 0 q = F 0 w)
      (r : p ∈ lefts ∧ q ∈ lefts ∧ p ≠ q) := different v r.1 r.2.1 hu r.2.2 a b
  rcases cases' a pa b pb c pc d pd da db dc dd
      (dis pa ea eb (by decide)) (dis pa ea ec (by decide)) (dis pa ea ed (by decide))
      (dis pb eb ec (by decide)) (dis pb eb ed (by decide)) (dis pc ec ed (by decide)) with
      e|e|e|e|e|e|e|e|e <;> simp only [Prod.mk.injEq] at e <;> rcases e with ⟨rfl,rfl,rfl,rfl⟩
  · exact blocked v h first (by decide) (by decide +kernel) (by decide +kernel)
  · exact ha (changeGrid v h A 1 (by decide +kernel) (by decide +kernel))
  · exact hb (changeGrid v h B 1 (by decide +kernel) (by decide +kernel))
  · exact ha ⟨F,v,h⟩
  · exact hb ⟨F,v,h⟩
  · exact blocked v h middle (by decide)
      (by decide +kernel) (by decide +kernel)
  · exact hc ⟨F,v,h⟩
  · exact ha (changeGrid v h A 3 (by decide +kernel) (by decide +kernel))
  · exact ha (changeGrid v h A 2 (by decide +kernel) (by decide +kernel))

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
