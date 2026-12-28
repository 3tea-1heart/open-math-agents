import OMAStatements.S_oeis_a191873
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByContra

/-!
Source: https://oeis.org/A191873
Related sequences: https://oeis.org/A072567 and https://oeis.org/A001197
Official statement credit: @LDJAI
Original proof credit: @grp06
Previous shortened proof: @MMexicann
-/
open OMA.S_oeis_a191873 Finset

variable {n : ℕ} {A : Board n}

-- With one full row every other row has at most one point.
-- Move those points into one column and move the corner off the diagonal.
theorem full (hn : 3 ≤ n) (h : rectangleFree A) (r) (hr : ∀ j, (r,j) ∈ A) :
    A.card ∈ diagonalWeights n := by
  obtain ⟨s,t,a,b,c⟩ := one_lt_card_iff.mp
    (show 1 < (univ.erase r).card by simp; omega)
  simp only [mem_erase,mem_univ,and_true] at a b
  let f (p : Fin n × Fin n) := if p.1 = r then
    if p.2 = r then (s,t) else (r,p.2) else (p.1,r)
  have i : Set.InjOn f A := by
    rintro ⟨x,y⟩ p ⟨z,w⟩ q e
    have := h x r y w
    simp only [f] at e
    change (x,y) ∈ A at p
    change (z,w) ∈ A at q
    grind
  have j (x y) (p : (x,y) ∈ A.image f) : x≠y ∧ (x=r ∨ y=r ∨ (x=s ∧ y=t)) := by
    obtain ⟨⟨u,v⟩,_,e⟩ := mem_image.mp p
    simp only [f] at e
    grind
  refine ⟨_,?_,fun x p => (j x x p).1 rfl,card_image_iff.mpr i⟩
  intro x y u v l m p q w z
  have := (j _ _ p).2
  have := (j _ _ q).2
  have := (j _ _ w).2
  have := (j _ _ z).2
  grind

theorem avoid (hn : 3 ≤ n) (h : rectangleFree A) : A.card ∈ diagonalWeights n := by
  by_cases R : ∃ i, ∀ j, (i,j) ∈ A
  · obtain ⟨r,e⟩ := R; exact full hn h r e
  by_cases C : ∃ j, ∀ i, (i,j) ∈ A
  · obtain ⟨c,e⟩ := C
    let B := A.map (Equiv.prodComm _ _).toEmbedding
    have m (x y) : (x,y) ∈ B ↔ (y,x) ∈ A := mem_map_equiv
    have g : rectangleFree B := fun i j k l u v p q a b =>
      h k l i j v u ((m _ _).mp p) ((m _ _).mp a) ((m _ _).mp q) ((m _ _).mp b)
    simpa [B] using full hn g c fun j => (m c j).mpr (e j)
  have H : ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ i, (i,f i) ∉ A := by
    apply (Fintype.all_card_le_filter_rel_iff_exists_injective (fun i j => (i,j) ∉ A)).mp
    intro S
    suffices ∀ N : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ Nᶜ, (x,y) ∈ A) → S.card ≤ N.card by
      apply this
      intro x u y v
      by_contra t
      simp only [mem_compl,mem_filter,mem_univ,true_and] at v
      exact v ⟨x,u,t⟩
    intro N occ
    by_contra! lt
    have p := S.card_le_univ
    have q := N.card_compl
    rw [Fintype.card_fin] at p q
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < Nᶜ.card by omega)
    have a : S ≠ univ := fun e => C ⟨y,fun i => occ i (by simp [e]) y hy⟩
    have b : Nᶜ ≠ univ := fun e => R ⟨x,fun j => occ x hx j (by simp [e])⟩
    have u := S.card_lt_iff_ne_univ.mpr a
    have v := Nᶜ.card_lt_iff_ne_univ.mpr b
    rw [Fintype.card_fin] at u v
    obtain ⟨i,k,d,e,g⟩ := one_lt_card_iff.mp (show 1 < S.card by omega)
    obtain ⟨j,l,f,t,w⟩ := one_lt_card_iff.mp (show 1 < Nᶜ.card by omega)
    exact h i k j l g w (occ _ d _ f) (occ _ d _ t) (occ _ e _ f) (occ _ e _ t)
  obtain ⟨f,i,z⟩ := H
  let e := Equiv.ofBijective f ⟨i,Finite.surjective_of_injective i⟩
  let B := A.map ((Equiv.refl _).prodCongr e).symm.toEmbedding
  have u (x y) : (x,y) ∈ B ↔ (x,f y) ∈ A := mem_map_equiv
  exact ⟨B,fun x y j k a b p q r s => h x y _ _ a (i.ne b)
    ((u _ _).mp p) ((u _ _).mp q) ((u _ _).mp r) ((u _ _).mp s),
    fun x t => z x ((u _ _).mp t),card_map _⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a191873.main := by
  classical
  intro n hn
  obtain ⟨A,r,M⟩ := exists_max_image (univ.filter (@rectangleFree n)) card
    ⟨∅,by simp [rectangleFree]⟩
  have max (B : Board n) (h : rectangleFree B) := M B (by simp [h])
  have g := (mem_filter.mp r).2
  have d := avoid hn g
  refine ⟨A.card,A.card,A.card+1,⟨d,?_⟩,⟨⟨A,g,rfl⟩,?_⟩,⟨⟨?_,?_⟩,?_⟩,rfl,rfl⟩
  · rintro _ ⟨B,h,_,rfl⟩; exact max B h
  · rintro _ ⟨B,h,rfl⟩; exact max B h
  · obtain ⟨B,_,q,e⟩ := d
    have p : B ≠ univ := fun t => q ⟨0,by omega⟩ (by simp [t])
    change A.card < _
    simpa [Fintype.card_prod,e] using B.card_lt_iff_ne_univ.mpr p
  · intro B e h
    have := max B h
    omega
  · intro w h
    apply Nat.lt_of_not_ge
    intro p
    obtain ⟨B,s,e⟩ := exists_subset_card_eq p
    exact h.2 B e fun i j k l a b t u v w => g i j k l a b (s t) (s u) (s v) (s w)
