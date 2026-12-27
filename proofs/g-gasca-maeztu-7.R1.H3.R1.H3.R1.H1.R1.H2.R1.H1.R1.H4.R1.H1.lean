import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-!
# A restriction on shared cells in the degree-seven grid

A matching is an assignment to each of seven rows of a column and a symbol.
We require the column assignment to be injective. The symbols can have
repetitions. The symbol table has the Latin property on the cells in use.
-/

noncomputable section
namespace GridMatch
open Finset
open scoped Classical

variable {α : Type} {A T : Finset α} {K : α → ℚ → ℚ} {f g : α → ℚ}

def BagEq (A : Finset α) (f g : α → ℚ) : Prop :=
  ∀ w : ℚ → ℚ, (∑ i ∈ A, w (f i)) = ∑ i ∈ A, w (g i)

theorem BagEq.locate (same : BagEq A f g) (sub : T ⊆ A)
    (outside : ∀ x ∈ A, x ∉ T → f x = g x) {i : α} (hi : i ∈ T) :
    ∃ j ∈ T, f j = g i := by
  let w := fun t : ℚ => if t = g i then (1 : ℚ) else 0
  have eq := same w
  rw [← sum_sdiff sub, ← sum_sdiff sub (f := fun j => w (g j))] at eq
  have out : (∑ j ∈ A \ T, w (f j)) = ∑ j ∈ A \ T, w (g j) :=
    sum_congr rfl fun j hj => congrArg w (outside j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2)
  rw [out,add_right_inj] at eq
  by_contra! bad
  have hz : (∑ j ∈ T, w (f j)) = 0 := sum_eq_zero fun j hj => if_neg (bad j hj)
  have hp : 0 < ∑ j ∈ T, w (g j) := by
    refine sum_pos' (fun j _ => ?_) ⟨i,hi,?_⟩
    · unfold w; split <;> norm_num
    · simp [w]
  rw [← eq,hz] at hp
  exact lt_irrefl _ hp

structure Latin (A : Finset α) (K : α → ℚ → ℚ) : Prop where
  row : ∀ i ∈ A, Function.Injective (K i)
  col : ∀ y : ℚ, Set.InjOn (fun x => K x y) ↑A

def symbol (K : α → ℚ → ℚ) (f : α → ℚ) : α → ℚ := fun i => K i (f i)
def pair (K : α → ℚ → ℚ) (f : α → ℚ) : α → ℚ × ℚ :=
  fun i => (f i, symbol K f i)

theorem Latin.recover (L : Latin A K) {i j : α} (hi : i ∈ A) (hj : j ∈ A)
    (e : pair K f i = pair K g j) : i = j := by
  have e₁ : f i = g j := congrArg Prod.fst e
  have e₂ : K i (f i) = K j (g j) := congrArg Prod.snd e
  rw [e₁] at e₂
  exact L.col (g j) hi hj e₂

structure Trade (A : Finset α) (K : α → ℚ → ℚ) (f g : α → ℚ) : Prop where
  cols : BagEq A f g
  syms : BagEq A (symbol K f) (symbol K g)

theorem Trade.changed (H : Trade A K f g) (L : Latin A K) (sub : T ⊆ A)
    (outside : ∀ x ∈ A, x ∉ T → f x = g x) {i : α} (hi : i ∈ A) (ne : f i ≠ g i) :
    ∃ j ∈ T, ∃ k ∈ T, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ f j = g i ∧ symbol K f k = symbol K g i := by
  have hit : i ∈ T := by by_contra h; exact ne (outside i hi h)
  obtain ⟨j,hj,ej⟩ := H.cols.locate sub outside hit
  obtain ⟨k,hk,ek⟩ := H.syms.locate sub
    (fun x hx hn => congrArg (K x) (outside x hx hn)) hit
  refine ⟨j,hj,k,hk,?_,?_,?_,ej,ek⟩
  · rintro rfl; exact ne ej
  · rintro rfl; exact ne (L.row _ hi ek)
  · rintro rfl
    have e := L.recover (f := f) (g := g) (sub hj) hi (Prod.ext ej ek)
    exact ne (e ▸ ej : f i = g i)

theorem Trade.three (H : Trade A K f g) (L : Latin A K) (sub : T ⊆ A)
    (outside : ∀ x ∈ A, x ∉ T → f x = g x) {i : α} (hi : i ∈ A)
    (ne : f i ≠ g i) : 3 ≤ T.card := by
  obtain ⟨j,hj,k,hk,ji,ki,jk,_⟩ := H.changed L sub outside hi ne
  have hit : i ∈ T := by by_contra h; exact ne (outside i hi h)
  have sm : ({j,k,i} : Finset α) ⊆ T := insert_subset hj (insert_subset hk (singleton_subset_iff.mpr hit))
  have le := card_le_card sm
  simpa [ji,ki,jk] using le

theorem Trade.all_three (H : Trade A K f g) (L : Latin A K) (sub : T ⊆ A)
    (outside : ∀ x ∈ A, x ∉ T → f x = g x) {i : α} (hi : i ∈ A)
    (ne : f i ≠ g i) (sz : T.card = 3) : ∀ j ∈ T, f j ≠ g j := by
  intro j hj ej
  have out : ∀ x ∈ A, x ∉ T.erase j → f x = g x := by
    intro x hx hn
    by_cases he : x = j
    · rwa [he]
    exact outside x hx (fun h => hn (mem_erase.mpr ⟨he,h⟩))
  have le := H.three L ((erase_subset j T).trans sub) out hi ne
  rw [card_erase_of_mem hj,sz] at le
  omega

variable {I : Finset α} {C : Finset (Fin 6)} {F : Fin 6 → α → ℚ}

def single (I : Finset α) (e : α → Fin 6) : Finset α :=
  I.filter fun i => ∀ j ∈ I, e j = e i → j = i

theorem count_single (I : Finset α) (e : α → Fin 6) :
    2 * (I.image e).card ≤ I.card + (single I e).card := by
  let E := I.image e
  have m1 : Set.MapsTo e ↑I ↑E := fun i hi => mem_image_of_mem e hi
  have m2 : Set.MapsTo e ↑(single I e) ↑E := fun i hi => m1 (mem_filter.mp hi).1
  have b : ∀ z ∈ E, 2 ≤ (I.filter fun i => e i = z).card +
      ((single I e).filter fun i => e i = z).card := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hi' : i ∈ I.filter fun j => e j = e i := mem_filter.mpr ⟨hi,rfl⟩
    by_cases h : ∀ j ∈ I, e j = e i → j = i
    · have hs : i ∈ (single I e).filter fun j => e j = e i :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨hi,h⟩,rfl⟩
      have u := card_pos.mpr ⟨_,hi'⟩
      have v := card_pos.mpr ⟨_,hs⟩
      omega
    · push Not at h
      obtain ⟨j,hj,eq,ne⟩ := h
      have hj' : j ∈ I.filter fun k => e k = e i := mem_filter.mpr ⟨hj,eq⟩
      have u := one_lt_card.mpr ⟨j,hj',i,hi',ne⟩
      omega
  have z := sum_le_sum b
  rw [sum_add_distrib, ← card_eq_sum_card_fiberwise m1, ← card_eq_sum_card_fiberwise m2] at z
  simpa [E,mul_comm] using z

/-- In a family of six distinct matchings no four rows can each carry
a cell used by five of the six. Neither the exceptional matching nor the
symbol of a heavy cell is assumed to distinguish it from the others. -/
theorem no_four (L : Latin A K) (a : A.card = 7) (c : C.card = 6)
    (tr : ∀ x ∈ C, ∀ y ∈ C, Trade A K (F x) (F y))
    (apart : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ i ∈ A, F x i ≠ F y i)
    (sub : I ⊆ A) (four : I.card = 4) (e : α → Fin 6) (Y : α → ℚ)
    (ex : ∀ i ∈ I, e i ∈ C)
    (use : ∀ i ∈ I, ∀ x ∈ C, F x i = Y i ↔ x ≠ e i) :
    False := by
  let R := A \ I
  let J := C \ I.image e
  let S := single I e
  have Rs : R ⊆ A := sdiff_subset
  have Js : J ⊆ C := sdiff_subset
  have Si : S ⊆ I := filter_subset _ _
  have three : R.card = 3 := by unfold R; rw [card_sdiff_of_subset sub,a,four]
  have size : J.card = 6 - (I.image e).card := by
    unfold J
    rw [card_sdiff_of_subset (image_subset_iff.mpr ex),c]
  have le := card_image_le (s := I) (f := e)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < J.card by omega)
  have fixed (x : Fin 6) (hx : x ∈ J) (i : α) (hi : i ∈ I) : F x i = Y i :=
    (use i hi x (Js hx)).mpr fun eq => (mem_sdiff.mp hx).2 (mem_image.mpr ⟨i,hi,eq.symm⟩)
  have out (x : Fin 6) (hx : x ∈ J) (y : Fin 6) (hy : y ∈ J) (i : α) (hi : i ∈ A)
      (hn : i ∉ R) : F x i = F y i := by
    have h : i ∈ I := by by_contra u; exact hn (mem_sdiff.mpr ⟨hi,u⟩)
    rw [fixed x hx i h, fixed y hy i h]
  have split (x : Fin 6) (hx : x ∈ J) (y : Fin 6) (hy : y ∈ J) (h : x ≠ y) :
      ∀ i ∈ R, F x i ≠ F y i := by
    obtain ⟨i,hi,ne⟩ := apart x (Js hx) y (Js hy) h
    exact (tr x (Js hx) y (Js hy)).all_three L Rs (out x hx y hy) hi ne three
  let U := fun z : Fin 6 × α => pair K (F z.1) z.2
  let W := fun j => pair K (F (e j)) j
  let P := (J ×ˢ R).image U
  let Q := S.image W
  let M := (R.image (F b)) ×ˢ (R.image (symbol K (F b)))
  have bound : M.card ≤ 9 := by
    unfold M; rw [card_product]
    have d1 := card_image_le (s := R) (f := F b)
    have d2 := card_image_le (s := R) (f := symbol K (F b))
    rw [three] at d1 d2
    exact Nat.mul_le_mul d1 d2
  have PP : P ⊆ M := by
    refine image_subset_iff.mpr ?_
    rintro ⟨x,i⟩ hz
    obtain ⟨hx,hi⟩ := mem_product.mp hz
    refine mem_product.mpr ?_
    by_cases he : b = x
    · subst x
      exact ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hi⟩
    obtain ⟨k,hk,l,hl,_,_,_,ek,el⟩ :=
      (tr b (Js hb) x (Js hx)).changed L Rs (out b hb x hx) (Rs hi) (split b hb x hx he i hi)
    exact ⟨mem_image.mpr ⟨k,hk,ek⟩,mem_image.mpr ⟨l,hl,el⟩⟩
  have QQ : Q ⊆ M := by
    refine image_subset_iff.mpr fun j hj => mem_product.mpr ?_
    have sb : insert j R ⊆ A := insert_subset (sub (Si hj)) Rs
    have oj : ∀ i ∈ A, i ∉ insert j R → F b i = F (e j) i := by
      intro i hi hn
      simp only [mem_insert,not_or] at hn
      have h : i ∈ I := by by_contra u; exact hn.2 (mem_sdiff.mpr ⟨hi,u⟩)
      rw [fixed b hb i h]
      exact ((use i h (e j) (ex j (Si hj))).mpr fun ee =>
        hn.1 ((mem_filter.mp hj).2 i h ee.symm)).symm
    have nj : F b j ≠ F (e j) j := by
      rw [fixed b hb j (Si hj)]
      exact fun eq => (use j (Si hj) (e j) (ex j (Si hj))).mp eq.symm rfl
    obtain ⟨k,hk,l,hl,kj,lj,_,ek,el⟩ :=
      (tr b (Js hb) (e j) (ex j (Si hj))).changed L sb oj (sub (Si hj)) nj
    exact ⟨mem_image.mpr ⟨k,(mem_insert.mp hk).resolve_left kj,ek⟩,
      mem_image.mpr ⟨l,(mem_insert.mp hl).resolve_left lj,el⟩⟩
  have p : P.card = J.card * 3 := by
    unfold P; rw [card_image_iff.mpr _,card_product,three]
    rintro ⟨x,i⟩ hxi ⟨y,j⟩ hyj eq
    obtain ⟨hx,hi⟩ := mem_product.mp hxi
    obtain ⟨hy,hj⟩ := mem_product.mp hyj
    have ij : i = j := L.recover (f := F x) (g := F y) (Rs hi) (Rs hj) eq
    subst j
    have xy : x = y := by
      by_contra ne
      exact split x hx y hy ne i hi (congrArg Prod.fst eq)
    rw [xy]
  have q : Q.card = S.card := by
    unfold Q; rw [card_image_iff.mpr _]
    exact fun x hx y hy eq => L.recover (f := F (e x)) (g := F (e y))
      (sub (Si hx)) (sub (Si hy)) eq
  have pq : Disjoint P Q := by
    refine disjoint_left.mpr fun z hz hw => ?_
    obtain ⟨⟨x,i⟩,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,ej⟩ := mem_image.mp hw
    have hi : i ∈ R := (mem_product.mp hx).2
    have ij : j = i := L.recover (f := F (e j)) (g := F x) (sub (Si hj)) (Rs hi) ej
    exact (mem_sdiff.mp hi).2 (ij ▸ Si hj)
  have cnt := card_le_card (union_subset PP QQ)
  rw [card_union_of_disjoint pq,p,q] at cnt
  have cs : 2 * (I.image e).card ≤ I.card + S.card := count_single I e
  omega

/-- Rows containing a cell shared by all but one matching. -/
def heavy (A : Finset α) (C : Finset (Fin 6)) (F : Fin 6 → α → ℚ) : Finset α :=
  A.filter fun i => ∃ e ∈ C, ∃ y, ∀ x ∈ C, F x i = y ↔ x ≠ e

theorem heavy_bound (L : Latin A K) (a : A.card = 7) (c : C.card = 6)
    (tr : ∀ x ∈ C, ∀ y ∈ C, Trade A K (F x) (F y))
    (apart : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ i ∈ A, F x i ≠ F y i) :
    (heavy A C F).card ≤ 3 := by
  by_contra! h
  obtain ⟨I,sI,nI⟩ := exists_subset_card_eq (show 4 ≤ (heavy A C F).card by omega)
  have sub : I ⊆ A := sI.trans (filter_subset _ _)
  choose! e he y hy using show ∀ i ∈ I, ∃ z ∈ C, ∃ b, ∀ x ∈ C, F x i = b ↔ x ≠ z
    from fun i hi => (mem_filter.mp (sI hi)).2
  exact no_four L a c tr apart sub nI e y he hy


end GridMatch
end

/-!
# Three distinct targets need at least two cells
For a target supported on only one row the associated cell occurs in
all but one matching. Different such targets require different rows.
-/
noncomputable section
namespace GridMatch
open Finset
open scoped Classical

abbrev R := Fin 7
abbrev H := Fin 6
abbrev Perm := Equiv.Perm R

variable {X Y Z : R → ℚ} {c : H → ℚ} {P S : H → Perm}

def repeated (Y Z : R → ℚ) (P : H → Perm) (c : H → ℚ) (j : H) : Prop :=
  ∃ (b d : H) (i k : R), i ≠ k ∧
    Z i + Y (P b i) = c j ∧ Z k + Y (P d k) = c j

theorem repeated_bound
    (xi : Function.Injective X)
    (ci : Function.Injective c)
    (add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (targets : ∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) :
    3 ≤ (univ.filter (repeated Y Z P c)).card := by
  let K := fun i (y : ℚ) => X i + y
  let F := fun (h : H) (i : R) => Y (P h i)
  have latin : Latin univ K :=
    ⟨fun _ _ _ _ h => add_left_cancel h, fun _ _ _ _ _ h => xi (add_right_cancel h)⟩
  have trades (h : H) (_ : h ∈ (univ : Finset H)) (k : H) (_ : k ∈ (univ : Finset H)) :
      Trade univ K (F h) (F k) := by
    constructor
    · intro w
      exact (Equiv.sum_comp (P h) (fun i => w (Y i))).trans
        (Equiv.sum_comp (P k) (fun i => w (Y i))).symm
    · intro w
      have eq (b : H) : (∑ i, w (symbol K (F b) i)) = ∑ i, w (X i + Y i) := by
        simp only [symbol,K,F,add]
        exact Equiv.sum_comp (S b) (fun i => w (X i + Y i))
      exact (eq h).trans (eq k).symm
  have apart (h : H) (_ : h ∈ (univ : Finset H)) (k : H) (_ : k ∈ (univ : Finset H))
      (d : h ≠ k) : ∃ i ∈ (univ : Finset R), F h i ≠ F k i := by
    obtain ⟨i,hi⟩ := (targets k h).mpr d
    refine ⟨i,mem_univ _,?_⟩
    intro he
    exact (targets h h).mp ⟨i,(congrArg (Z i + ·) he).trans hi⟩ rfl
  have bound := heavy_bound latin (by simp [R]) (by simp [H]) trades apart
  choose h row hit using show ∀ j : H, ∃ h i, Z i + Y (P h i) = c j from by
    intro j
    obtain ⟨b,d⟩ := exists_ne j
    exact ⟨b,(targets b j).mpr d.symm⟩
  let J := univ.filter fun j => ¬ repeated Y Z P c j
  have forced {j : H} (hj : j ∈ J) {b : H} (d : j ≠ b) :
      Z (row j) + F b (row j) = c j := by
    obtain ⟨i,hi⟩ := (targets b j).mpr d
    have e : row j = i := by
      by_contra ne
      exact (mem_filter.mp hj).2 ⟨h j,b,row j,i,ne,hit j,hi⟩
    rw [e]
    exact hi
  have maps : Set.MapsTo row ↑J ↑(heavy univ univ F) := by
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,j,mem_univ _,F (h j) (row j),?_⟩
    intro b _
    constructor
    · intro e
      exact ((targets b j).mp ⟨row j,(congrArg (Z (row j) + ·) e).trans (hit j)⟩).symm
    · intro d
      exact add_left_cancel ((forced hj d.symm).trans (hit j).symm)
  have inj : Set.InjOn row ↑J := by
    intro j hj k hk e
    obtain ⟨b,bj,bk⟩ := (by decide : ∀ j k : H, ∃ b : H, j ≠ b ∧ k ≠ b) j k
    have ej := forced hj bj
    have ek := forced hk bk
    rw [e] at ej
    exact ci (ej.symm.trans ek)
  have b := (card_le_card_of_injOn row maps inj).trans bound
  have p := card_filter_add_card_filter_not (s := univ) (repeated Y Z P c)
  change (univ.filter (repeated Y Z P c)).card + J.card = _ at p
  simp only [card_univ,H,Fintype.card_fin] at p
  omega

end GridMatch
end

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  classical
  intro X Y Z c P S xi ci add targets
  apply (GridMatch.repeated_bound xi ci add targets).trans
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
