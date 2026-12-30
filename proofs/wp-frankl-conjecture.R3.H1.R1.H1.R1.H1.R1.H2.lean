import OMAReductions.R_wp_frankl_conjecture_R3_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step wp-frankl-conjecture.R3.H1.R1.H1.R1.H1.R1.H2
-- Credit: @qwe75983 with OpenAI Codex
/-!
# One or two proper joins among three minima

The step comes from @Amaya12138's reduction. Suppose every other
element is rare. Label a row by its joins with the three minima of D.
These labels distinguish rows within each of N, X, Y.

If there are two proper pair joins, the middle minimum has only four
supersets. The two outside coordinates determine the third. Counting
under one or two private coatoms contradicts the resulting grid bounds.

With one proper pair join P, let a,b,c count the private coatoms above
each minimum, with the first two minima below P. Then m = 5+a+b+c and
m ≤ 19. We weight some principal ideals that must each contain at least
q = 2*m+2+t rows. To bound the total weight from above we give N,X,Y
separate base prices and charge only the positive excess for each label.
An excess on both sides can count twice only for a label represented
in D. Further incompatible pairs of cuts give a small binary case split.
The slope bound on the prices works for every t.

The final table supplies integral weights and prices. The kernel checks
all 372 width profiles and all branches of their case splits.
-/

/-! Principal ideals, minimal elements, and the reflected ordering. -/

namespace Bridge
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y : Finset (Set α)} {T A B : Set α}

variable {e f g : Set α} {F N Z C : Finset (Set α)}

def up (D : Finset (Set α)) (A : Set α) := D.filter fun W => A ⊆ W
def mins (D : Finset (Set α)) := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
theorem below {W : Set α} (hW : W ∈ D) : ∃ e ∈ mins D, e ⊆ W := by
  let L := D.filter fun V => V ⊆ W
  have ne : (L : Set (Set α)).Nonempty :=
    ⟨W, Finset.mem_filter.mpr ⟨hW, Set.Subset.rfl⟩⟩
  obtain ⟨e, he, hm⟩ := (L : Set (Set α)).toFinite.exists_minimal ne
  obtain ⟨heD, heW⟩ := Finset.mem_filter.mp (show e ∈ L from he)
  refine ⟨e, Finset.mem_filter.mpr ⟨heD, ?_⟩, heW⟩
  intro V hV hVe
  have hvL : V ∈ L := Finset.mem_filter.mpr ⟨hV, hVe.trans heW⟩
  exact Set.Subset.antisymm hVe (hm hvL hVe)

theorem coreSide {i : α} (hxy : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D)
    (hcore : ∀ U ∈ D, i ∈ U) :
    (∀ A ∈ X, i ∈ A) ∨ (∀ B ∈ Y, i ∈ B) := by
  by_cases hx : ∀ A ∈ X, i ∈ A
  · exact Or.inl hx
  push Not at hx
  obtain ⟨A,hA,hi⟩ := hx
  exact Or.inr fun B hB => Or.resolve_left (hcore _ (hxy A hA B hB)) hi

theorem freqCore {F : Finset (Set α)} {C : Set α} {i : α}
    (hD : D ⊆ F) (hX : X ⊆ F) (hC : C ∈ F)
    (hdis : Disjoint D X) (hnD : C ∉ D) (hnX : C ∉ X)
    (hi : i ∈ C) (hcore : ∀ U ∈ D, i ∈ U) (hx : ∀ U ∈ X, i ∈ U) :
    D.card + X.card + 1 ≤ (F.filter fun A => i ∈ A).card := by
  have h : insert C (D ∪ X) ⊆ F.filter fun A => i ∈ A := by
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl|ha
    · exact Finset.mem_filter.mpr ⟨hC,hi⟩
    rcases Finset.mem_union.mp ha with hd|hx'
    · exact Finset.mem_filter.mpr ⟨hD hd,hcore A hd⟩
    · exact Finset.mem_filter.mpr ⟨hX hx',hx A hx'⟩
  have hle := Finset.card_le_card h
  rw [Finset.card_insert_of_notMem (by simp [hnD,hnX]), Finset.card_union_of_disjoint hdis] at hle
  exact hle

theorem reflectN {F N : Finset (Set α)}
    (hD : D ⊆ F) (hX : X ⊆ F) (hY : Y ⊆ F) (hN : N ⊆ F)
    (hdx : Disjoint D X) (hdy : Disjoint D Y)
    (hnd : Disjoint N D) (hnx : Disjoint N X) (hny : Disjoint N Y)
    (heq : Y.card = X.card)
    (hxy : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D)
    (hnd' : ∀ A ∈ N, ∀ B ∈ D, A ∪ B ∈ D)
    (hrare : ∀ A ∈ N, ∀ i ∈ A, (F.filter fun W => i ∈ W).card < D.card + X.card + 1) :
    ∀ L ∈ N, ∀ M ∈ N, up D M ⊆ up D L → L ⊆ M := by
  intro L hL M hM hh i hi
  by_contra h
  have hc : ∀ U ∈ D, i ∈ U := by
    intro U hU
    have ha : M ∪ U ∈ up D M :=
      Finset.mem_filter.mpr ⟨hnd' M hM U hU, Set.subset_union_left⟩
    exact Or.resolve_left ((Finset.mem_filter.mp (hh ha)).2 hi) h
  apply (not_le.mpr (hrare L hL i hi))
  rcases coreSide hxy hc with hx|hy
  · exact freqCore hD hX (hN hL) hdx (Finset.disjoint_left.mp hnd hL)
      (Finset.disjoint_left.mp hnx hL) hi hc hx
  · rw [← heq]
    exact freqCore hD hY (hN hL) hdy (Finset.disjoint_left.mp hnd hL)
      (Finset.disjoint_left.mp hny hL) hi hc hy

theorem privateSubset {e : Set α} {i : α}
    (hpriv : ∀ V ∈ D, e ⊂ V → i ∈ V)
    (hjoin : A ∪ e ∈ D) (hi : i ∉ A) (hie : i ∉ e) :
    A ⊆ e := by
  by_contra na
  have hlt : e ⊂ A ∪ e :=
    ⟨Set.subset_union_right, fun h => na (Set.subset_union_left.trans h)⟩
  exact (hpriv _ hjoin hlt).elim hi hie

theorem notCore (hxy : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D)
    (hr : ∀ L ∈ Y, ∀ M ∈ Y, up D M ⊆ up D L → L ⊆ M)
    (hy : D.card < Y.card) (hA : A ∈ X) : ¬ ∀ W ∈ D, A ⊆ W := by
  intro h
  have mono : ∀ L ∈ Y, ∀ M ∈ Y, A ∪ L = A ∪ M → L ⊆ M := by
    intro L hL M hM eq
    apply hr L hL M hM
    intro W hW
    obtain ⟨hD,hMW⟩ := Finset.mem_filter.mp hW
    have hw : A ∪ L ⊆ W := eq.symm ▸ Set.union_subset (h W hD) hMW
    exact Finset.mem_filter.mpr ⟨hD, Set.subset_union_right.trans hw⟩
  have hi : Set.InjOn (fun B => A ∪ B) (Y : Set (Set α)) := by
    intro L hL M hM eq
    exact Set.Subset.antisymm (mono L hL M hM eq) (mono M hM L hL eq.symm)
  apply (not_le.mpr hy)
  rw [← Finset.card_image_of_injOn hi]
  exact Finset.card_le_card (Finset.image_subset_iff.mpr (hxy A hA))

def Ref (D Z : Finset (Set α)) :=
  ∀ L ∈ Z, ∀ M ∈ Z, up D M ⊆ up D L → L ⊆ M

def slice (Z : Finset (Set α)) (g : Set α) := Z.filter fun A => A ⊆ g
def mids (D : Finset (Set α)) (T g : Set α) :=
  D.filter fun K => g ⊂ K ∧ K ⊂ T

def petals (Z : Finset (Set α)) (g K : Set α) := slice Z K \ slice Z g

theorem privateCount {q : ℕ} {i : α} (he : e ∈ mins D)
    (hie : i ∉ e) (hpriv : ∀ V ∈ D, e ⊂ V → i ∈ V)
    (hjoin : ∀ A ∈ F, ∀ W ∈ D, A ∪ W ∈ D)
    (hsize : F.card + 1 = 2*q)
    (hrare : (F.filter fun A => i ∈ A).card < q) :
    q ≤ (slice (F \ D) e).card + 1 := by
  have sub : (F.filter fun A => i ∉ A) ⊆ insert e (slice (F \ D) e) := by
    intro A hA
    obtain ⟨ha,hai⟩ := Finset.mem_filter.mp hA
    have hae := privateSubset hpriv (hjoin A ha e (Finset.mem_filter.mp he).1) hai hie
    apply Finset.mem_insert.mpr
    by_cases hd : A ∈ D
    · exact Or.inl ((Finset.mem_filter.mp he).2 A hd hae)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,hd⟩,hae⟩)
  have le := Finset.card_le_card sub
  have a := Finset.card_insert_le e (slice (F \ D) e)
  have z := Finset.card_filter_add_card_filter_not (s:=F) (fun A => i ∈ A)
  omega

theorem narrowWitness (het : e ⊂ T)
    (hmax : ∀ W ∈ D, W ⊆ T) (h : (mids D T e).card ≤ 1) :
    ∃ z ∈ T, z ∉ e ∧ ∀ W ∈ D, e ⊂ W → z ∈ W := by
  by_cases hm : (mids D T e).Nonempty
  · obtain ⟨K,hK⟩ := hm
    obtain ⟨hk,hek,hkt⟩ := Finset.mem_filter.mp hK
    obtain ⟨z,hz,hze⟩ := Set.exists_of_ssubset hek
    refine ⟨z,hmax K hk hz,hze,?_⟩
    intro W hw hew
    by_contra hzw
    have hwt : W ⊂ T := ⟨hmax W hw,fun htw => hzw (htw (hmax K hk hz))⟩
    have eq : K = W := Finset.card_le_one.mp h K hK W (Finset.mem_filter.mpr ⟨hw,hew,hwt⟩)
    exact hzw (eq ▸ hz)
  · obtain ⟨z,hz,hze⟩ := Set.exists_of_ssubset het
    refine ⟨z,hz,hze,?_⟩
    intro W hw hew
    by_contra hzw
    exact hm ⟨W,Finset.mem_filter.mpr ⟨hw,hew,hmax W hw,fun htw => hzw (htw hz)⟩⟩

end
end Bridge

/-! Two proper joins and the two-coordinate encoding. -/

namespace Bridge
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y N F Z : Finset (Set α)} {T A B e f g K L : Set α} {q : ℕ}

structure Data (F D N X Y : Finset (Set α)) (T : Set α) (q : ℕ) : Prop where
  top : T ∈ D
  cap : ∀ W ∈ D, W ⊆ T
  sub : D ⊆ F
  subN : N ⊆ F
  subX : X ⊆ F
  subY : Y ⊆ F
  part : F \ D = X ∪ Y ∪ N
  size : F.card + 1 = 2*q
  nsize : N.card = D.card + 1
  need : 2 * (D.card + 1) ≤ q
  sx : D.card < X.card
  sy : D.card < Y.card
  pair : ∀ U ∈ F, ∀ V ∈ D, U ∪ V ∈ D
  mix : ∀ U ∈ X, ∀ V ∈ Y, U ∪ V ∈ D
  refN : Ref D N
  refX : Ref D X
  refY : Ref D Y
  rare : ∀ W ∈ D, ∀ z ∉ W, (F.filter fun U => z ∈ U).card < q
  ht : ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z)

structure Fork (D : Finset (Set α)) (T e f g : Set α) : Prop where
  E : e ∈ mins D
  B : f ∈ mins D
  C : g ∈ mins D
  ef : e ≠ f
  eg : e ≠ g
  fg : f ≠ g
  cover : ∀ W ∈ D, e ⊆ W ∨ f ⊆ W ∨ g ⊆ W
  endEq : e ∪ f = T
  left : e ∪ g ≠ T
  right : f ∪ g ≠ T
  center : (up D g).card = 4

theorem Fork.symm (h : Fork D T e f g) : Fork D T f e g :=
  ⟨h.B,h.E,h.C,h.ef.symm,h.fg,h.eg,fun W hw => by have := h.cover W hw; tauto,
    (Set.union_comm f e).trans h.endEq,h.right,h.left,h.center⟩

theorem Fork.mem (h : Fork D T e f g) : e ∈ D := (Finset.mem_filter.mp h.E).1

theorem Fork.nle (h : Fork D T e f g) : ¬ g ⊆ e :=
  fun hge => h.eg ((Finset.mem_filter.mp h.E).2 g (Finset.mem_filter.mp h.C).1 hge).symm

theorem Fork.sizeBound (h : Fork D T e f g) (d : Data F D N X Y T q) :
    (up D e).card + (up D f).card ≤ D.card := by
  have sub : insert g (up D e ∪ up D f) ⊆ D :=
    Finset.insert_subset_iff.mpr ⟨(Finset.mem_filter.mp h.C).1,
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩
  have he : g ∉ up D e :=
    fun w => h.eg ((Finset.mem_filter.mp h.C).2 e h.mem (Finset.mem_filter.mp w).2)
  have hf : g ∉ up D f :=
    fun w => h.fg ((Finset.mem_filter.mp h.C).2 f h.symm.mem (Finset.mem_filter.mp w).2)
  have cap : up D e ∩ up D f ⊆ {T} := by
    intro W hw
    obtain ⟨u,v⟩ := Finset.mem_inter.mp hw
    obtain ⟨hwD,heW⟩ := Finset.mem_filter.mp u
    apply Finset.mem_singleton.mpr
    exact Set.Subset.antisymm (d.cap W hwD)
      (h.endEq ▸ Set.union_subset heW (Finset.mem_filter.mp v).2)
  have h₁ := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp [he,hf])] at h₁
  have h₂ := Finset.card_le_card cap
  rw [Finset.card_singleton] at h₂
  have := Finset.card_union_add_card_inter (up D e) (up D f)
  omega

theorem Fork.link (h : Fork D T e f g) (d : Data F D N X Y T q) :
    e ∪ g ∈ mids D T e ∧ g ⊂ e ∪ g := by
  have gd := (Finset.mem_filter.mp h.C).1
  have u := d.pair e (d.sub h.mem) g gd
  refine ⟨Finset.mem_filter.mpr ⟨u, ⟨Set.subset_union_left,
    fun z => h.nle (Set.subset_union_right.trans z)⟩, d.cap _ u,
    fun z => h.left (Set.Subset.antisymm (d.cap _ u) z)⟩, Set.subset_union_right, ?_⟩
  intro z
  exact h.eg ((Finset.mem_filter.mp h.C).2 _ h.mem (Set.subset_union_left.trans z))

theorem Fork.minSize (h : Fork D T e f g) (d : Data F D N X Y T q) :
    3 ≤ (up D e).card := by
  obtain ⟨hu,he,hT⟩ := Finset.mem_filter.mp (h.link d).1
  have net : e ≠ T := ne_of_ssubset (he.trans hT)
  have neu := ne_of_ssubset he
  have nut := ne_of_ssubset hT
  have ss : {e,e ∪ g,T} ⊆ up D e := by
    simp [Finset.insert_subset_iff,up,h.mem,hu,d.top,d.cap _ h.mem]
  simpa [neu,net,nut] using Finset.card_le_card ss

theorem Fork.view (h : Fork D T e f g) (d : Data F D N X Y T q) :
    up D g = {g,e ∪ g,f ∪ g,T} := by
  obtain ⟨he,hge⟩ := h.link d
  obtain ⟨hf,hgf⟩ := h.symm.link d
  have ed := (Finset.mem_filter.mp he).1
  have fd := (Finset.mem_filter.mp hf).1
  have gd := (Finset.mem_filter.mp h.C).1
  have sub : {g,e ∪ g,f ∪ g,T} ⊆ up D g := by
    simp [Finset.insert_subset_iff,up,ed,fd,gd,d.top,d.cap _ gd]
  apply (Finset.eq_of_subset_of_card_le sub ?_).symm
  have neq : e ∪ g ≠ f ∪ g := by
    intro z
    apply h.left
    apply Set.Subset.antisymm (d.cap _ ed)
    rw [← h.endEq]
    exact Set.union_subset Set.subset_union_left
      (show f ⊆ e ∪ g by rw [z]; exact Set.subset_union_left)
  have gt := ne_of_ssubset (hge.trans (Finset.mem_filter.mp he).2.2)
  simp [h.center,ne_of_ssubset hge,ne_of_ssubset hgf,gt,neq,h.left,h.right]

theorem Fork.detect (h : Fork D T e f g) (d : Data F D N X Y T q)
    (hA : A ∈ F) (ha : A ⊆ e ∪ g) (hb : A ⊆ f ∪ g) : A ⊆ g := by
  have u : A ∪ g ∈ up D g := Finset.mem_filter.mpr
    ⟨d.pair _ hA g (Finset.mem_filter.mp h.C).1, Set.subset_union_right⟩
  have bad : ¬ e ⊆ f ∪ g := by
    intro efg
    have sub : T ⊆ f ∪ g := h.endEq ▸ Set.union_subset efg Set.subset_union_left
    exact h.right (Set.Subset.antisymm (d.cap _ (Finset.mem_filter.mp (h.symm.link d).1).1) sub)
  have bad' : ¬ f ⊆ e ∪ g := by
    intro feg
    have sub : T ⊆ e ∪ g := h.endEq ▸ Set.union_subset Set.subset_union_left feg
    exact h.left (Set.Subset.antisymm (d.cap _ (Finset.mem_filter.mp (h.link d).1).1) sub)
  rw [h.view d] at u
  simp only [Finset.mem_insert,Finset.mem_singleton] at u
  have ah := Set.union_subset ha (Set.subset_union_right : g ⊆ e ∪ g)
  have bh := Set.union_subset hb (Set.subset_union_right : g ⊆ f ∪ g)
  rcases u with u|u|u|u
  · exact Set.subset_union_left.trans (le_of_eq u)
  · rw [u] at bh
    exact (bad (Set.subset_union_left.trans bh)).elim
  · rw [u] at ah
    exact (bad' (Set.subset_union_left.trans ah)).elim
  · rw [u] at ah
    exact (bad' ((d.cap f h.symm.mem).trans ah)).elim

def code (e f A : Set α) := (A ∪ e,A ∪ f)

theorem Fork.separate (h : Fork D T e f g) (d : Data F D N X Y T q)
    (hz : Z ⊆ F) (hr : Ref D Z) : Set.InjOn (code e f) (Z : Set (Set α)) := by
  have mono : ∀ A ∈ Z, ∀ B ∈ Z, code e f A = code e f B → A ⊆ B := by
    intro A ha B hb eq
    obtain ⟨u,v⟩ := Prod.mk.inj eq
    apply hr A ha B hb
    intro W hw
    obtain ⟨wd,bw⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨wd,?_⟩
    have pair : ∀ K : Set α, A ∪ K = B ∪ K → K ⊆ W → A ⊆ W := by
      intro K ek kw
      exact Set.subset_union_left.trans (ek.symm ▸ Set.union_subset bw kw : A ∪ K ⊆ W)
    rcases h.cover W wd with z|z|z
    · exact pair e u z
    · exact pair f v z
    have wmem : W ∈ up D g := Finset.mem_filter.mpr ⟨wd,z⟩
    rw [h.view d] at wmem
    simp only [Finset.mem_insert,Finset.mem_singleton] at wmem
    rcases wmem with rfl|rfl|rfl|rfl
    · apply h.detect d (hz ha)
      · exact Set.subset_union_left.trans (u.symm ▸ Set.union_subset
          (bw.trans (Set.subset_union_right : W ⊆ e ∪ W)) Set.subset_union_left : A ∪ e ⊆ e ∪ W)
      · exact Set.subset_union_left.trans (v.symm ▸ Set.union_subset
          (bw.trans (Set.subset_union_right : W ⊆ f ∪ W)) Set.subset_union_left : A ∪ f ⊆ f ∪ W)
    · exact pair e u Set.subset_union_left
    · exact pair f v Set.subset_union_left
    · exact pair e u (d.cap e h.mem)
  intro A ha B hb eq
  exact Set.Subset.antisymm (mono A ha B hb eq) (mono B hb A ha eq.symm)

end
end Bridge

/-! Counting under private coatoms. -/

namespace Bridge
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y N F Z : Finset (Set α)} {T A B e f g K L : Set α} {q : ℕ}

def clean (D : Finset (Set α)) (e K : Set α) :=
  K ∈ D ∧ e ⊆ K ∧ ∀ W ∈ D, W ⊆ K → W = e ∨ W = K

theorem Fork.cleanSelf (h : Fork D T e f g) : clean D e e :=
  ⟨h.mem,Set.Subset.rfl,fun W hw z => Or.inl ((Finset.mem_filter.mp h.E).2 W hw z)⟩

def priv (D : Finset (Set α)) (T e g : Set α) := (mids D T e).erase (e ∪ g)

theorem Fork.cleanOther (h : Fork D T e f g) (d : Data F D N X Y T q)
    (hk : K ∈ priv D T e g) : clean D e K := by
  obtain ⟨ne,mid⟩ := Finset.mem_erase.mp hk
  obtain ⟨kd,ek,kt⟩ := Finset.mem_filter.mp mid
  refine ⟨kd,ek.1,?_⟩
  intro W wd wk
  have ew : e ⊆ W := by
    rcases h.cover W wd with z|z|z
    · exact z
    · exact (kt.2 (h.endEq ▸ Set.union_subset ek.1 (z.trans wk))).elim
    · have sub := Set.union_subset ek.1 (z.trans wk)
      have u := h.link d
      obtain ⟨ud,eu,_⟩ := Finset.mem_filter.mp u.1
      exact (d.ht ⟨e,h.mem,_,ud,K,kd,T,d.top,eu,⟨sub,
        fun w => ne (Set.Subset.antisymm w sub)⟩,kt⟩).elim
  by_contra! bad
  exact d.ht ⟨e,h.mem,W,wd,K,kd,T,d.top,⟨ew,fun w => bad.1 (Set.Subset.antisymm w ew)⟩,
    ⟨wk,fun w => bad.2 (Set.Subset.antisymm wk w)⟩,kt⟩

theorem Fork.privateNumber (h : Fork D T e f g) (d : Data F D N X Y T q) :
    (up D e).card = (priv D T e g).card + 3 := by
  have link := (h.link d).1
  obtain ⟨_,eu,ut⟩ := Finset.mem_filter.mp link
  have et := eu.trans ut
  have decom : up D e = insert e (insert T (mids D T e)) := by
    ext W
    simp only [up,mids,Finset.mem_insert,Finset.mem_filter]
    constructor
    · rintro ⟨wd,ew⟩
      by_cases z : W = e
      · exact Or.inl z
      by_cases y : W = T
      · exact Or.inr (Or.inl y)
      exact Or.inr (Or.inr ⟨wd,⟨ew,fun we => z (Set.Subset.antisymm we ew)⟩,
        d.cap W wd,fun tw => y (Set.Subset.antisymm (d.cap W wd) tw)⟩)
    · rintro (rfl|rfl|⟨wd,ew,_⟩)
      · exact ⟨h.mem,Set.Subset.rfl⟩
      · exact ⟨d.top,d.cap _ h.mem⟩
      · exact ⟨wd,ew.1⟩
  have hm : (mids D T e).card = (priv D T e g).card + 1 :=
    (Finset.card_erase_add_one link).symm
  rw [decom,Finset.card_insert_of_notMem (by simp [mids,ne_of_ssubset et]),
    Finset.card_insert_of_notMem (by simp [mids])]
  omega

theorem Data.omit (d : Data F D N X Y T q)
    (he : e ∈ mins D) (hk : K ∈ mids D T e) (ck : clean D e K) :
    q ≤ (slice N K).card + (slice X K).card + (slice Y K).card + 2 := by
  obtain ⟨kd,ek,kt⟩ := Finset.mem_filter.mp hk
  obtain ⟨z,hz,hzk⟩ := Set.exists_of_ssubset kt
  have co : ∀ V ∈ D, K ⊂ V → z ∈ V := by
    intro V hV kv
    by_contra hv
    exact d.ht ⟨e,(Finset.mem_filter.mp he).1,K,kd,V,hV,T,d.top,ek,kv,
      d.cap V hV,fun h => hv (h hz)⟩
  have sub : (F.filter fun A => z ∉ A) ⊆ insert e (insert K (slice (F \ D) K)) := by
    intro A hA
    obtain ⟨ha,hza⟩ := Finset.mem_filter.mp hA
    have hak := privateSubset co (d.pair A ha K kd) hza hzk
    by_cases hd : A ∈ D
    · rcases ck.2.2 A hd hak with eq|eq <;> simp [eq]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,hd⟩,hak⟩))
  have a := Finset.card_le_card sub
  have b := Finset.card_insert_le e (insert K (slice (F \ D) K))
  have c := Finset.card_insert_le K (slice (F \ D) K)
  have r := d.rare _ kd z hzk
  have t := Finset.card_filter_add_card_filter_not (s:=F) (fun A => z ∈ A)
  have û : (slice (F \ D) K).card ≤ (slice X K).card + (slice Y K).card + (slice N K).card := by
    rw [d.part]
    unfold slice
    rw [Finset.filter_union, Finset.filter_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have := d.size
  omega

theorem Fork.codeRange (h : Fork D T e f g) (d : Data F D N X Y T q) (c : clean D e K)
    (hs : Z ⊆ F) :
    (slice Z K).image (code e f) ⊆ ({e,K} : Finset _) ×ˢ up D f := by
  intro x hx
  obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨u,uk⟩ := Finset.mem_filter.mp hu
  refine Finset.mem_product.mpr ⟨?_,Finset.mem_filter.mpr
    ⟨d.pair U (hs u) _ h.symm.mem,Set.subset_union_right⟩⟩
  simp only [code, Finset.mem_insert, Finset.mem_singleton]
  exact c.2.2 _ (d.pair U (hs u) _ h.mem) (Set.union_subset uk c.2.1)

theorem Fork.noBase (h : Fork D T e f g) (d : Data F D N X Y T q)
    (ha : A ∈ F) (hcore : ¬∀ W ∈ D, A ⊆ W) (eq : code e f A = (e,f)) : False := by
  obtain ⟨u,v⟩ := Prod.mk.inj eq
  have ae : A ⊆ e := Set.subset_union_left.trans (le_of_eq u)
  have af : A ⊆ f := Set.subset_union_left.trans (le_of_eq v)
  have ag := h.detect d ha (ae.trans Set.subset_union_left) (af.trans Set.subset_union_left)
  apply hcore
  intro W wd
  rcases h.cover W wd with r|r|r
  · exact ae.trans r
  · exact af.trans r
  · exact ag.trans r

theorem Fork.sideBound (h : Fork D T e f g) (d : Data F D N X Y T q) (c : clean D e K) :
    (slice X K).card + (slice Y K).card + 1 ≤
      ({e,K} : Finset _).card * (up D f).card + ({e,K} : Finset _).card := by
  let I := (slice X K).image (code e f)
  let J := (slice Y K).image (code e f)
  have base : (e,f) ∉ I ∪ J := by
    intro hi
    rcases Finset.mem_union.mp hi with x|y
    · obtain ⟨A,hA,ea⟩ := Finset.mem_image.mp x
      have a := (Finset.mem_filter.mp hA).1
      exact h.noBase d (d.subX a) (notCore d.mix d.refY d.sy a) ea
    · obtain ⟨A,hA,ea⟩ := Finset.mem_image.mp y
      have a := (Finset.mem_filter.mp hA).1
      have sw : ∀ B ∈ Y, ∀ C ∈ X, B ∪ C ∈ D :=
        fun B hb C hc => (Set.union_comm C B) ▸ d.mix C hc B hb
      exact h.noBase d (d.subY a) (notCore sw d.refX d.sx a) ea
  have su : insert (e,f) (I ∪ J) ⊆ ({e,K} : Finset _) ×ˢ up D f :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_product.mpr ⟨by simp,
      Finset.mem_filter.mpr ⟨h.symm.mem,Set.Subset.rfl⟩⟩,Finset.union_subset
        (h.codeRange d c d.subX) (h.codeRange d c d.subY)⟩
  have si : I ∩ J ⊆ ({e,K} : Finset _) ×ˢ ({T} : Finset _) := by
    rintro ⟨u,v⟩ hw
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hw
    refine Finset.mem_product.mpr ⟨(Finset.mem_product.mp (h.codeRange d c d.subX hi)).1,
      Finset.mem_singleton.mpr ?_⟩
    obtain ⟨A,ha,ea⟩ := Finset.mem_image.mp hi
    obtain ⟨B,hb,eb⟩ := Finset.mem_image.mp hj
    obtain ⟨ax,ak⟩ := Finset.mem_filter.mp ha
    obtain ⟨by',bk⟩ := Finset.mem_filter.mp hb
    have vA := (Prod.mk.inj ea).2
    have vB := (Prod.mk.inj eb).2
    have hw := c.2.2 _ (d.mix _ ax _ by') (Set.union_subset ak bk)
    have ee : e ⊆ A ∪ B := by
      rcases hw with z|z
      · exact le_of_eq z.symm
      · exact c.2.1.trans (le_of_eq z.symm)
    apply Set.Subset.antisymm
    · rw [← vA]; exact d.cap _ (d.pair A (d.subX ax) _ h.symm.mem)
    · rw [← h.endEq]
      exact Set.union_subset (ee.trans (Set.union_subset
        (Set.subset_union_left.trans (le_of_eq vA)) (Set.subset_union_left.trans (le_of_eq vB))))
        (Set.subset_union_right.trans (le_of_eq vA))
  have a := Finset.card_le_card su
  rw [Finset.card_insert_of_notMem base, Finset.card_product] at a
  have b := Finset.card_le_card si
  rw [Finset.card_product,Finset.card_singleton,mul_one] at b
  have t := Finset.card_union_add_card_inter I J
  have cx : I.card = (slice X K).card := Finset.card_image_of_injOn
    ((h.separate d d.subX d.refX).mono (show (slice X K : Set (Set α)) ⊆ X from
      fun _ h => (Finset.mem_filter.mp h).1))
  have cy : J.card = (slice Y K).card := Finset.card_image_of_injOn
    ((h.separate d d.subY d.refY).mono (show (slice Y K : Set (Set α)) ⊆ Y from
      fun _ h => (Finset.mem_filter.mp h).1))
  omega

end
end Bridge

/-! Ruling out the two-join case. -/

namespace Bridge
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y N F Z : Finset (Set α)} {T A B e f g K L : Set α} {q : ℕ}

theorem Fork.neitherBound (h : Fork D T e f g) (d : Data F D N X Y T q)
    (c : clean D e K) :
    (slice N K).card ≤ ({e,K} : Finset _).card * (up D f).card := by
  have a := Finset.card_le_card (h.codeRange d c d.subN)
  rw [Finset.card_product,Finset.card_image_of_injOn
    ((h.separate d d.subN d.refN).mono (show (slice N K : Set (Set α)) ⊆ N from
      fun _ h => (Finset.mem_filter.mp h).1))] at a
  exact a

theorem Fork.many (h : Fork D T e f g) (d : Data F D N X Y T q)
    (k : K ∈ priv D T e g) :
    q ≤ (slice N K).card + 2 * (up D f).card + 3 := by
  have mid := (Finset.mem_erase.mp k).2
  have ne := ne_of_ssubset (Finset.mem_filter.mp mid).2.1
  have ck := h.cleanOther d k
  have a := d.omit h.E mid ck
  have b := h.sideBound d ck
  simp [ne] at b
  omega

theorem Fork.exactlyOne (h : Fork D T e f g) (d : Data F D N X Y T q)
    (le : (up D f).card ≤ (up D e).card) :
    (up D e).card = 4 ∧ (up D f).card = 4 := by
  have cm := h.sizeBound d
  have lower := d.need
  have sizeN := d.nsize
  have m₁ := h.minSize d
  have m₂ := h.symm.minSize d
  have shp := h.privateNumber d
  have ue : (up D e).card ≤ 4 := by
    by_contra! large
    have z : 1 < (priv D T e g).card := by omega
    obtain ⟨K,k,L,l,ne⟩ := Finset.one_lt_card.mp z
    have v₁ := h.many d k
    have v₂ := h.many d l
    have sub : slice N K ∩ slice N L ⊆ slice N e := by
      intro A ha
      obtain ⟨hk,hl⟩ := Finset.mem_inter.mp ha
      obtain ⟨na,ak⟩ := Finset.mem_filter.mp hk
      have al := (Finset.mem_filter.mp hl).2
      have u := d.pair _ (d.subN na) e h.mem
      have u₁ := (h.cleanOther d k).2.2 _ u (Set.union_subset ak (h.cleanOther d k).2.1)
      have u₂ := (h.cleanOther d l).2.2 _ u (Set.union_subset al (h.cleanOther d l).2.1)
      have eq : A ∪ e = e := by
        rcases u₁ with z|z
        · exact z
        · exact u₂.resolve_right (fun w => ne (z.symm.trans w))
      exact Finset.mem_filter.mpr ⟨na, Set.subset_union_left.trans (le_of_eq eq)⟩
    have w := h.neitherBound d h.cleanSelf
    simp at w
    have a := Finset.card_le_card sub
    have b := Finset.card_le_card (show slice N K ∪ slice N L ⊆ N from
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have t := Finset.card_union_add_card_inter (slice N K) (slice N L)
    omega
  have p : (priv D T e g).Nonempty := by
    by_contra nh
    have emp := Finset.not_nonempty_iff_eq_empty.mp nh
    have pp : (mids D T e).card ≤ 1 := by
      have add := Finset.card_erase_add_one (h.link d).1
      unfold priv at emp
      rw [emp,Finset.card_empty] at add
      omega
    obtain ⟨_,eu,ut⟩ := Finset.mem_filter.mp (h.link d).1
    obtain ⟨z,_,ze,hi⟩ := narrowWitness (eu.trans ut) d.cap pp
    have low := privateCount h.E ze hi d.pair d.size (d.rare e h.mem z ze)
    have ax := h.sideBound d h.cleanSelf
    have an := h.neitherBound d h.cleanSelf
    simp at ax an
    have û : (slice (F \ D) e).card ≤ (slice X e).card + (slice Y e).card + (slice N e).card := by
      rw [d.part]
      unfold slice
      rw [Finset.filter_union, Finset.filter_union]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  obtain ⟨K,k⟩ := p
  have nz := Finset.card_pos.mpr (show (priv D T e g).Nonempty from ⟨K,k⟩)
  have low := h.many d k
  have an := h.neitherBound d (h.cleanOther d k)
  have ne := ne_of_ssubset (Finset.mem_filter.mp (Finset.mem_erase.mp k).2).2.1
  simp [ne] at an
  omega

theorem Fork.impossible (h : Fork D T e f g) (d : Data F D N X Y T q) : False := by
  have ⟨u,v⟩ : (up D e).card = 4 ∧ (up D f).card = 4 := by
    rcases le_total (up D f).card (up D e).card with le|le
    · exact h.exactlyOne d le
    · exact (h.symm.exactlyOne d le).symm
  obtain ⟨K,k⟩ := Finset.card_pos.mp (show 0 < (priv D T e g).card by
    have := h.privateNumber d
    omega)
  obtain ⟨L,l⟩ := Finset.card_pos.mp (show 0 < (priv D T f g).card by
    have := h.symm.privateNumber d
    omega)
  have c := h.cleanOther d k
  have b := h.symm.cleanOther d l
  have sub : ((slice N K ∩ slice N L).image (code e f)) ⊆
      ({e,K} : Finset _) ×ˢ ({f,L} : Finset _) := by
    intro p hp
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ak,al⟩ := Finset.mem_inter.mp ha
    have x := Finset.mem_product.mp (h.codeRange d c d.subN
      (Finset.mem_image_of_mem (code e f) ak))
    have y := Finset.mem_product.mp (h.symm.codeRange d b d.subN
      (Finset.mem_image_of_mem (code f e) al))
    exact Finset.mem_product.mpr ⟨x.1,y.1⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_product, Finset.card_image_of_injOn
    ((h.separate d d.subN d.refN).mono
      (show (↑(slice N K ∩ slice N L) : Set (Set α)) ⊆ N from
      fun _ ha => (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).1))] at count
  have ne := ne_of_ssubset (Finset.mem_filter.mp (Finset.mem_erase.mp k).2).2.1
  have nf := ne_of_ssubset (Finset.mem_filter.mp (Finset.mem_erase.mp l).2).2.1
  simp [ne,nf] at count
  have a := Finset.card_le_card (show slice N K ∪ slice N L ⊆ N from
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have t := Finset.card_union_add_card_inter (slice N K) (slice N L)
  have m₁ := h.many d k
  have m₂ := h.symm.many d l
  have cm := h.sizeBound d
  have lower := d.need
  have sizeN := d.nsize
  omega

end
end Bridge

/-! Reduction to the single-join case. -/

namespace Bridge
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y N F Z : Finset (Set α)} {T A B e f g K L : Set α} {q : ℕ}

structure Single (D : Finset (Set α)) (T e f g : Set α) : Prop where
  E : e ∈ mins D
  B : f ∈ mins D
  C : g ∈ mins D
  ef : e ≠ f
  eg : e ≠ g
  fg : f ≠ g
  cover : ∀ W ∈ D, e ⊆ W ∨ f ⊆ W ∨ g ⊆ W
  joined : e ∪ f ≠ T
  left : e ∪ g = T
  right : f ∪ g = T

def LastCase (α : Type) := ∀ (F D N X Y : Finset (Set α)) (T e f g : Set α) (q : ℕ),
    Data F D N X Y T q → X.card = Y.card → N.card + X.card = q →
    Single D T e f g → False

theorem splitOff {α : Type} (finish : LastCase α) (F : Finset (Set α)) (x y : α) (m t : ℕ)
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + 1 → X.card = m + 1 + t → Y.card = m + 1 + t → D.card = m →
    Ref D X → Ref D Y →
    (¬ ∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z) →
    (mins D).card = 3 →
    (∃ A ∈ mins D, ∃ B ∈ mins D, A ≠ B ∧ ∀ R ∈ D, R ⊆ A ∪ B) →
    (∀ W ∈ mins D, (∀ A ∈ mins D, A ≠ W → ∃ R ∈ D, ¬ R ⊆ A ∪ W) → (up D W).card = 4) →
    (∃ A ∈ mins D, ∃ B ∈ mins D, A ≠ B ∧ ∃ R ∈ D, ¬ R ⊆ A ∪ B) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m+2+t ≤ (F.filter fun A => z ∈ A).card := by
  intro N X Y D n a b d hrX hrY hn h3 hp hcent hsplit
  have hD : D ⊆ F := Finset.filter_subset _ _
  have hX : X ⊆ F := Finset.filter_subset _ _
  have hY : Y ⊆ F := Finset.filter_subset _ _
  have hN : N ⊆ F := Finset.filter_subset _ _
  have sz : F.card + 1 = 2 * (2*m + 2 + t) := by
    have t₀ := Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
    have t₁ := Finset.card_filter_add_card_filter_not (s := F.filter fun A => x ∈ A) (fun A => y ∈ A)
    have t₂ := Finset.card_filter_add_card_filter_not (s := F.filter fun A => x ∉ A) (fun A => y ∈ A)
    rw [Finset.filter_filter, Finset.filter_filter] at t₁ t₂
    change D.card + X.card = _ at t₁
    change Y.card + N.card = _ at t₂
    omega
  have hxy : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D := by
    intro A hA B hB
    obtain ⟨hAF, hax, _⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF, _, hby⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨hc A hAF B hBF, Or.inl hax, Or.inr hby⟩
  have joinD : ∀ A ∈ F, ∀ W ∈ D, A ∪ W ∈ D := by
    intro A hA W hW
    obtain ⟨hWF,hwx,hwy⟩ := Finset.mem_filter.mp hW
    exact Finset.mem_filter.mpr ⟨hc A hA W hWF, Or.inr hwx, Or.inr hwy⟩
  by_contra! bad
  have rN : Ref D N := by
    have dis : Disjoint D X ∧ Disjoint D Y ∧ Disjoint N D ∧ Disjoint N X ∧ Disjoint N Y := by
      simp only [Finset.disjoint_left, N, D, X, Y, Finset.mem_filter]
      grind
    obtain ⟨dx,dy,nd,nx,ny⟩ := dis
    apply reflectN hD hX hY hN dx dy nd nx ny (by omega) hxy
      (fun A hA => joinD A (hN hA))
    intro A hA i hi
    obtain ⟨_,ax,ay⟩ := Finset.mem_filter.mp hA
    have r := bad i (fun h => ax (h ▸ hi)) (fun h => ay (h ▸ hi))
    omega
  obtain ⟨e,he,f,hf,hef,hmax⟩ := hp
  have rest : (((mins D).erase e).erase f).card = 1 := by
    have r := Finset.card_erase_add_one he
    have z := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hef.symm,hf⟩)
    omega
  obtain ⟨g,eq⟩ := Finset.card_eq_one.mp rest
  have ng := Finset.mem_erase.mp (show g ∈ ((mins D).erase e).erase f by simp [eq])
  obtain ⟨ge,hg⟩ := Finset.mem_erase.mp ng.2
  have gf := ng.1
  have cover : ∀ W ∈ mins D, W = e ∨ W = f ∨ W = g := by
    intro W hw
    by_cases h : W = e
    · exact Or.inl h
    by_cases k : W = f
    · exact Or.inr (Or.inl k)
    have z := Finset.mem_erase.mpr ⟨k,Finset.mem_erase.mpr ⟨h,hw⟩⟩
    rw [eq] at z
    exact Or.inr (Or.inr (Finset.mem_singleton.mp z))
  have cv : ∀ W ∈ D, e ⊆ W ∨ f ⊆ W ∨ g ⊆ W := by
    intro W hw
    obtain ⟨V,hv,s⟩ := below hw
    rcases cover V hv with rfl|rfl|rfl <;> tauto
  have cf : ∀ W ∈ D, f ⊆ W ∨ g ⊆ W ∨ e ⊆ W := by
    intro W hw
    have := cv W hw
    tauto
  have ce : ∀ W ∈ D, e ⊆ W ∨ g ⊆ W ∨ f ⊆ W := by
    intro W hw
    have := cv W hw
    tauto
  have ed := (Finset.mem_filter.mp he).1
  have fd := (Finset.mem_filter.mp hf).1
  have gd := (Finset.mem_filter.mp hg).1
  have ht := joinD _ (hD ed) _ fd
  have rare : ∀ K ∈ D, ∀ z ∉ K, (F.filter fun A => z ∈ A).card < 2*m+2+t := by
    intro K hk z hz
    obtain ⟨_,kx,ky⟩ := Finset.mem_filter.mp hk
    exact bad z (fun h => hz (h.symm ▸ kx)) (fun h => hz (h.symm ▸ ky))
  have part : F \ D = X ∪ Y ∪ N := by
    ext A
    simp only [Finset.mem_sdiff,Finset.mem_union,N,D,X,Y,Finset.mem_filter]
    tauto
  have data : Data F D N X Y (e ∪ f) (2*m+2+t) :=
    ⟨ht,hmax,hD,hN,hX,hY,part,sz,by omega,by omega,by omega,by omega,
      joinD,hxy,rN,hrX,hrY,rare,hn⟩
  by_cases l : e ∪ g = e ∪ f
  · by_cases r : f ∪ g = e ∪ f
    · obtain ⟨U,hu,V,hv,ne,R,hd,no⟩ := hsplit
      apply no
      have a := cover U hu
      have b := cover V hv
      have u : U ∪ V = e ∪ f := by
        rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
          first | exact (ne rfl).elim | assumption | rfl | rw [Set.union_comm]; assumption |
            rw [Set.union_comm]
      rw [u]
      exact hmax R hd
    · exact finish F D N X Y _ f g e _ data (by omega) (by omega)
        ⟨hf,hg,he,gf.symm,hef.symm,ge,cf,r,Set.union_comm f e,(Set.union_comm g e).trans l⟩
  by_cases r : f ∪ g = e ∪ f
  · exact finish F D N X Y _ e g f _ data (by omega) (by omega)
      ⟨he,hg,hf,ge.symm,hef,gf,ce,l,rfl,(Set.union_comm g f).trans r⟩
  have ctr : (up D g).card = 4 := by
    apply hcent g hg
    intro W hw nw
    refine ⟨_,ht,?_⟩
    intro bad'
    have eqv := Set.Subset.antisymm (hmax _ (joinD W (hD (Finset.mem_filter.mp hw).1) _ gd)) bad'
    rcases cover W hw with rfl|rfl|rfl
    · exact l eqv
    · exact r eqv
    · exact nw rfl
  exact Fork.impossible (e:=e) (f:=f) (g:=g) ⟨he,hf,hg,hef,ge.symm,gf.symm,
    cv,rfl,l,r,ctr⟩ data
end
end Bridge

open scoped Classical in
theorem reduced (finish : ∀ α : Type, Bridge.LastCase α) : ∀ (α : Type) (F : Finset (Set α)) (x y : α) (m t : ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    x ≠ y → 5 ≤ m →
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + 1 → X.card = m + 1 + t → Y.card = m + 1 + t →
    D.card = m →
    (∀ A ∈ X, ¬ Set.InjOn (fun B => A ∪ B) (↑Y : Set (Set α))) →
    (∀ B ∈ Y, ¬ Set.InjOn (fun A => A ∪ B) (↑X : Set (Set α))) →
    (∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W) →
    X.card + Y.card < 2 ^ (m - 1) + m →
    let up := fun A : Set α => D.filter fun W => A ⊆ W
    (∀ L ∈ X, ∀ M ∈ X, (up M) ⊆ (up L) → L ⊆ M) →
    (∀ L ∈ Y, ∀ M ∈ Y, (up M) ⊆ (up L) → L ⊆ M) →
    (∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      Y.card < (up P).card * (up Q).card) →
    (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, U ⊂ V ∧ V ⊂ W) →
    ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z) →
    let E := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
    (∃ U ∈ E, 2 ≤ (N.filter fun C => ¬ C ⊆ U).card ∧
      ((∀ W ∈ E, ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) →
        (∃ A ∈ X, ∃ B ∈ X, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)) ∧
        (∃ A ∈ Y, ∃ B ∈ Y, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)))) →
    (∃ P ∈ D, ∃ Q ∈ D, (∃ L ∈ D, L ⊂ P) ∧ (∃ M ∈ D, M ⊂ Q) ∧
      ¬ P ⊆ Q ∧ ¬ Q ⊆ P ∧
      ((∃ W ∈ E, W ⊂ P ∧ W ⊂ Q ∧ ¬ ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) ∨
       (∃ W ∈ E, ¬ W ⊆ P ∧ ¬ W ⊆ Q ∧ 2 ≤ (N.filter fun C => ¬ C ⊆ W).card))) →
    E.card = 3 →
    (∀ C ⊆ D \ E, C.card ≤ 4 → ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ ∀ K ∈ C, A ⊆ K ↔ B ⊆ K) →
    (∃ A ∈ E, ∃ B ∈ E, A ≠ B ∧ ∀ R ∈ D, R ⊆ A ∪ B) →
    (∀ W ∈ E, (∀ A ∈ E, A ≠ W → ∃ R ∈ D, ¬ R ⊆ A ∪ W) →
      m+2*t ≤ 10 ∧ F.card ≤ 43 ∧ (up W).card = 4) →
    (∃ A ∈ E, ∃ B ∈ E, A ≠ B ∧ ∃ R ∈ D, ¬ R ⊆ A ∪ B) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2 + t ≤ (F.filter fun A => z ∈ A).card := by
  intro α F x y m t hc _ _ N X Y D n a b d _ _ _ _ _ hrX hrY _ _ hn E _ _ h3 _ hp hcent hsplit
  exact Bridge.splitOff (finish α) F x y m t hc n a b d hrX hrY hn h3 hp
    (fun W hw h => (hcent W hw h).2.2) hsplit

/-! Three-coordinate encoding and cut counts. -/

namespace Bridge
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y N F Z : Finset (Set α)} {T A B e f g K L : Set α} {q : ℕ}

def maxCut (D : Finset (Set α)) (T K : Set α) :=
  K ∈ D ∧ K ⊂ T ∧ ∀ U ∈ D, K ⊂ U → U = T

theorem Data.cutCount (d : Data F D N X Y T q)
    (hk : maxCut D T K) : q ≤ (slice F K).card := by
  obtain ⟨z,zt,zk⟩ := Set.exists_of_ssubset hk.2.1
  have sub : (F.filter fun A => z ∉ A) ⊆ slice F K := by
    intro A ha
    obtain ⟨af,za⟩ := Finset.mem_filter.mp ha
    have all : ∀ V ∈ D, K ⊂ V → z ∈ V := fun V hv kv => by rw [hk.2.2 V hv kv];exact zt
    exact Finset.mem_filter.mpr ⟨af,privateSubset all (d.pair A af K hk.1) za zk⟩
  have a := Finset.card_le_card sub
  have b := d.rare K hk.1 z zk
  have t := Finset.card_filter_add_card_filter_not (s:=F) (fun A => z ∈ A)
  have := d.size
  omega

theorem Data.asCut (d : Data F D N X Y T q) (h : K ∈ mids D T e) (ed : e ∈ D) :
    maxCut D T K := by
  obtain ⟨kd,ek,kt⟩ := Finset.mem_filter.mp h
  refine ⟨kd,kt,?_⟩
  intro U ud ku
  by_contra ne
  exact d.ht ⟨e,ed,K,kd,U,ud,T,d.top,ek,ku,d.cap _ ud,
    fun tu => ne (Set.Subset.antisymm (d.cap U ud) tu)⟩

theorem Data.binary {U : Set α} (d : Data F D N X Y T q) (ed : e ∈ D)
    (kt : K ⊂ T) (kd : K ∈ D) (u : U ∈ D) (le : e ⊆ U) (uk : U ⊆ K) :
    U = e ∨ U = K := by
  by_contra! bad
  exact d.ht ⟨e,ed,U,u,K,kd,T,d.top,⟨le,fun a => bad.1 (Set.Subset.antisymm a le)⟩,
    ⟨uk,fun a => bad.2 (Set.Subset.antisymm uk a)⟩,kt⟩

theorem Single.symm (h : Single D T e f g) : Single D T f e g :=
  ⟨h.B,h.E,h.C,h.ef.symm,h.fg,h.eg,fun W hw => by have := h.cover W hw; tauto,
    (Set.union_comm f e) ▸ h.joined,h.right,h.left⟩

theorem Single.pcut (h : Single D T e f g) (d : Data F D N X Y T q) :
    maxCut D T (e ∪ f) := by
  have ed := (Finset.mem_filter.mp h.E).1
  have fd := (Finset.mem_filter.mp h.B).1
  have pd := d.pair _ (d.sub ed) _ fd
  apply d.asCut _ ed
  refine Finset.mem_filter.mpr ⟨pd,⟨Set.subset_union_left,?_⟩,d.cap _ pd,
    fun w => h.joined (Set.Subset.antisymm (d.cap _ pd) w)⟩
  intro z
  exact h.ef ((Finset.mem_filter.mp h.E).2 _ fd (Set.subset_union_right.trans z)).symm

theorem Single.gcut (h : Single D T e f g) (d : Data F D N X Y T q) :
    ∃ K, maxCut D T K ∧ g ⊆ K := by
  have gd := (Finset.mem_filter.mp h.C).1
  by_cases em : (mids D T g).Nonempty
  · obtain ⟨K,w⟩ := em
    exact ⟨K,d.asCut w gd,(Finset.mem_filter.mp w).2.1.1⟩
  have gt : g ⊂ T := by
    refine ⟨d.cap _ gd,?_⟩
    intro z
    have ed := (Finset.mem_filter.mp h.E).1
    exact h.eg ((Finset.mem_filter.mp h.C).2 e ed ((d.cap _ ed).trans z))
  refine ⟨g,⟨gd,gt,?_⟩,Set.Subset.rfl⟩
  intro U ud gu
  by_contra ne
  exact em ⟨U,Finset.mem_filter.mpr ⟨ud,gu,d.cap U ud,
    fun z => ne (Set.Subset.antisymm (d.cap U ud) z)⟩⟩

theorem Single.noOverlap (h : Single D T e f g) (d : Data F D N X Y T q)
    (hk : maxCut D T K) (gk : g ⊆ K) (wd : A ∈ D)
    (ap : A ⊆ e ∪ f) (ak : A ⊆ K) : False := by
  have neq : ¬ g ⊆ e ∪ f := by
    intro gp
    apply (h.pcut d).2.1.2
    rw [← h.left]
    exact Set.union_subset Set.subset_union_left gp
  rcases h.cover A wd with z|z|z
  · apply hk.2.1.2
    rw [← h.left]
    exact Set.union_subset (z.trans ak) gk
  · apply hk.2.1.2
    rw [← h.right]
    exact Set.union_subset (z.trans ak) gk
  · exact neq (z.trans ap)

theorem Single.pBelow (h : Single D T e f g) (d : Data F D N X Y T q)
    (wd : A ∈ D) (ap : A ⊆ e ∪ f) : A ∈ ({e,f,e ∪ f} : Finset (Set α)) := by
  have p := h.pcut d
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases h.cover A wd with z|z|z
  · have := d.binary (Finset.mem_filter.mp h.E).1 p.2.1 p.1 wd z ap
    tauto
  · have := d.binary (Finset.mem_filter.mp h.B).1 p.2.1 p.1 wd z ap
    tauto
  · exfalso
    apply p.2.1.2
    rw [← h.left]
    exact Set.union_subset Set.subset_union_left (z.trans ap)

theorem Single.gBelow (h : Single D T e f g) (d : Data F D N X Y T q)
    (hk : maxCut D T K) (gk : g ⊆ K)
    (wd : A ∈ D) (ak : A ⊆ K) : A ∈ ({g,K} : Finset (Set α)) := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases h.cover A wd with z|z|z
  · exfalso
    apply hk.2.1.2
    rw [← h.left]
    exact Set.union_subset (z.trans ak) gk
  · exfalso
    apply hk.2.1.2
    rw [← h.right]
    exact Set.union_subset (z.trans ak) gk
  · exact d.binary (Finset.mem_filter.mp h.C).1 hk.2.1 hk.1 wd z ak

def triple (e f g A : Set α) := (A ∪ e,A ∪ f,A ∪ g)

theorem Single.separate (h : Single D T e f g) (hr : Ref D Z) :
    Set.InjOn (triple e f g) (Z : Set (Set α)) := by
  have mono : ∀ A ∈ Z, ∀ B ∈ Z, triple e f g A = triple e f g B → A ⊆ B := by
    intro A ha B hb eq
    obtain ⟨u,w⟩ := Prod.mk.inj eq
    obtain ⟨v,t⟩ := Prod.mk.inj w
    apply hr A ha B hb
    intro W hw
    obtain ⟨wd,bw⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨wd,?_⟩
    have pair : ∀ K : Set α, A ∪ K = B ∪ K → K ⊆ W → A ⊆ W := by
      intro K ek kw
      exact Set.subset_union_left.trans (ek.symm ▸ Set.union_subset bw kw : A ∪ K ⊆ W)
    rcases h.cover W wd with z|z|z
    · exact pair e u z
    · exact pair f v z
    · exact pair g t z
  intro A ha B hb eq
  exact Set.Subset.antisymm (mono A ha B hb eq) (mono B hb A ha eq.symm)

end
end Bridge

/-! Bounding the number of coatoms. -/

namespace Bridge
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y N F Z : Finset (Set α)} {T A B e f g K L : Set α} {q : ℕ}

theorem Single.pBinary (h : Single D T e f g) (d : Data F D N X Y T q)
    (ha : A ∈ F) (ap : A ⊆ e ∪ f) :
    (A ∪ e) ∈ ({e,e ∪ f} : Finset (Set α)) ∧
    (A ∪ f) ∈ ({f,e ∪ f} : Finset (Set α)) := by
  have p := h.pcut d
  have ed := (Finset.mem_filter.mp h.E).1
  have fd := (Finset.mem_filter.mp h.B).1
  simp only [Finset.mem_insert,Finset.mem_singleton]
  exact ⟨d.binary ed p.2.1 p.1 (d.pair _ ha e ed) Set.subset_union_right
      (Set.union_subset ap Set.subset_union_left),
    d.binary fd p.2.1 p.1 (d.pair _ ha f fd) Set.subset_union_right
      (Set.union_subset ap Set.subset_union_right)⟩

theorem Single.pCount (h : Single D T e f g) (d : Data F D N X Y T q)
    (hr : Ref D Z) (hz : Z ⊆ F) :
    (slice Z (e ∪ f)).card ≤ 4 * (up D g).card := by
  have ss : (slice Z (e ∪ f)).image (triple e f g) ⊆
      ({e,e ∪ f} : Finset _) ×ˢ (({f,e ∪ f} : Finset _) ×ˢ up D g) := by
    intro u hu
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨az,ap⟩ := Finset.mem_filter.mp ha
    obtain ⟨ae,af⟩ := h.pBinary d (hz az) ap
    exact Finset.mem_product.mpr ⟨ae,Finset.mem_product.mpr ⟨af,Finset.mem_filter.mpr
      ⟨d.pair _ (hz az) _ (Finset.mem_filter.mp h.C).1,Set.subset_union_right⟩⟩⟩
  have c := Finset.card_le_card ss
  rw [Finset.card_image_of_injOn ((h.separate hr).mono
    (show (slice Z (e ∪ f) : Set (Set α)) ⊆ Z from fun _ w => (Finset.mem_filter.mp w).1)),
    Finset.card_product,Finset.card_product] at c
  have neq : e ≠ e ∪ f := fun z => h.ef ((Finset.mem_filter.mp h.E).2 _ (Finset.mem_filter.mp h.B).1
    (Set.subset_union_right.trans (le_of_eq z.symm))).symm
  have neq' : f ≠ e ∪ f := fun z => h.ef ((Finset.mem_filter.mp h.B).2 _ (Finset.mem_filter.mp h.E).1
    (Set.subset_union_left.trans (le_of_eq z.symm)))
  simp [neq,neq'] at c
  omega

def both (Z : Finset (Set α)) (P K : Set α) := slice Z P ∩ slice Z K

theorem Single.bothBound (h : Single D T e f g) (d : Data F D N X Y T q)
    (hk : maxCut D T K) (gk : g ⊆ K) (hr : Ref D Z) (hz : Z ⊆ F) :
    (both Z (e ∪ f) K).card ≤ 8 ∧
      ((∀ A ∈ Z, ¬∀ W ∈ D, A ⊆ W) → (both Z (e ∪ f) K).card ≤ 7) := by
  let box := ({e,e ∪ f} : Finset _) ×ˢ (({f,e ∪ f} : Finset _) ×ˢ ({g,K} : Finset _))
  have bound : box.card ≤ 8 := by
    unfold box
    rw [Finset.card_product, Finset.card_product]
    have a : ∀ u v : Set α, ({u,v} : Finset _).card ≤ 2 := by
      intro u v
      simpa using (Finset.card_insert_le u ({v} : Finset _))
    exact Nat.mul_le_mul (a _ _) (Nat.mul_le_mul (a _ _) (a _ _))
  let I := (both Z (e ∪ f) K).image (triple e f g)
  have sub : I ⊆ box := by
    intro u hu
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨p,k⟩ := Finset.mem_inter.mp ha
    obtain ⟨az,ap⟩ := Finset.mem_filter.mp p
    obtain ⟨ae,af⟩ := h.pBinary d (hz az) ap
    have ag := h.gBelow d hk gk (d.pair _ (hz az) _ (Finset.mem_filter.mp h.C).1)
      (Set.union_subset (Finset.mem_filter.mp k).2 gk)
    exact Finset.mem_product.mpr ⟨ae,Finset.mem_product.mpr ⟨af,ag⟩⟩
  have ci : I.card = (both Z (e ∪ f) K).card := Finset.card_image_of_injOn
    ((h.separate hr).mono (show (both Z (e ∪ f) K : Set (Set α)) ⊆ Z from
      fun _ w => (Finset.mem_filter.mp (Finset.mem_inter.mp w).1).1))
  have a := Finset.card_le_card sub
  refine ⟨by omega,?_⟩
  intro bad
  have ne : (e,f,g) ∉ I := by
    intro w
    obtain ⟨A,ha,eq⟩ := Finset.mem_image.mp w
    apply bad A (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).1
    obtain ⟨u,b⟩ := Prod.mk.inj eq
    obtain ⟨v,t⟩ := Prod.mk.inj b
    intro W wd
    rcases h.cover W wd with z|z|z
    · exact Set.subset_union_left.trans ((le_of_eq u).trans z)
    · exact Set.subset_union_left.trans ((le_of_eq v).trans z)
    · exact Set.subset_union_left.trans ((le_of_eq t).trans z)
  have c := Finset.card_le_card
    (show insert (e,f,g) I ⊆ box from Finset.insert_subset_iff.mpr ⟨by simp [box],sub⟩)
  rw [Finset.card_insert_of_notMem ne] at c
  omega

theorem Single.small (h : Single D T e f g) (d : Data F D N X Y T q) :
    D.card ≤ 19 ∧ q ≤ 195 := by
  obtain ⟨K,hk,gk⟩ := h.gcut d
  have c₁ := d.cutCount (h.pcut d)
  have c₂ := d.cutCount hk
  have n := (h.bothBound d hk gk d.refN d.subN).1
  have x := (h.bothBound d hk gk d.refX d.subX).2
    (fun _ a => notCore d.mix d.refY d.sy a)
  have y := (h.bothBound d hk gk d.refY d.subY).2
    (fun _ a => notCore (X:=Y) (Y:=X)
      (fun B b A a => Set.union_comm A B ▸ d.mix A a B b) d.refX d.sx a)
  have xy : (both X (e ∪ f) K).card + (both Y (e ∪ f) K).card ≤ 7 := by
    by_cases nz : (both X (e ∪ f) K).Nonempty
    · obtain ⟨U,u⟩ := nz
      have emp : both Y (e ∪ f) K = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro V v
        obtain ⟨p₁,k₁⟩ := Finset.mem_inter.mp u
        obtain ⟨p₂,k₂⟩ := Finset.mem_inter.mp v
        obtain ⟨a,b⟩ := Finset.mem_filter.mp p₁
        obtain ⟨c,z⟩ := Finset.mem_filter.mp p₂
        exact h.noOverlap d hk gk (d.mix U a V c) (Set.union_subset b z)
          (Set.union_subset (Finset.mem_filter.mp k₁).2 (Finset.mem_filter.mp k₂).2)
      rw [emp,Finset.card_empty,add_zero]
      exact x
    · simpa [Finset.not_nonempty_iff_eq_empty.mp nz] using y
  have sub : both F (e ∪ f) K ⊆ both X (e ∪ f) K ∪ both Y (e ∪ f) K ∪ both N (e ∪ f) K := by
    intro A ha
    obtain ⟨w,v⟩ := Finset.mem_inter.mp ha
    obtain ⟨af,ap⟩ := Finset.mem_filter.mp w
    have ak := (Finset.mem_filter.mp v).2
    have a : A ∈ X ∪ Y ∪ N := by
      rw [← d.part]
      exact Finset.mem_sdiff.mpr ⟨af,fun ad => h.noOverlap d hk gk ad ap ak⟩
    simp only [both,slice,Finset.mem_filter,Finset.mem_inter,Finset.mem_union] at a ⊢
    tauto
  have cb : (slice F (e ∪ f) ∩ slice F K).card ≤ 15 := by
    apply (Finset.card_le_card sub).trans
    apply (Finset.card_union_le _ _).trans
    exact (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans (by omega)
  have cap : slice F (e ∪ f) ∪ slice F K ⊆ (F \ D) ∪ {e,f,e ∪ f} ∪ {g,K} := by
    intro A ha
    by_cases ad : A ∈ D
    · rcases Finset.mem_union.mp ha with a|a
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inr (h.pBelow d ad (Finset.mem_filter.mp a).2))))
      · exact Finset.mem_union.mpr (Or.inr (h.gBelow d hk gk ad (Finset.mem_filter.mp a).2))
    · have af := (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ha
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_sdiff.mpr ⟨af,ad⟩))))
  have ct : ∀ u v : Set α, ({u,v} : Finset _).card ≤ 2 := by
    intro u v
    simpa using (Finset.card_insert_le u ({v} : Finset _))
  have ct3 := (Finset.card_insert_le e ({f,e ∪ f} : Finset _)).trans
    (Nat.add_le_add_right (ct _ _) 1)
  have u := Finset.card_le_card cap
  have w := Finset.card_union_le ((F \ D) ∪ {e,f,e ∪ f}) ({g,K} : Finset _)
  have w' := Finset.card_union_le (F \ D) ({e,f,e ∪ f} : Finset _)
  have c := ct g K
  have sz := d.size
  have sc := Finset.card_sdiff_add_card_eq_card d.sub
  have un := Finset.card_union_add_card_inter (slice F (e ∪ f)) (slice F K)
  have dim : D.card ≤ 19 := by omega
  refine ⟨dim,?_⟩
  have pp : slice F (e ∪ f) ⊆ slice X (e ∪ f) ∪ slice Y (e ∪ f) ∪ slice N (e ∪ f) ∪
      {e,f,e ∪ f} := by
    intro A ha
    obtain ⟨af,ap⟩ := Finset.mem_filter.mp ha
    by_cases ad : A ∈ D
    · exact Finset.mem_union.mpr (Or.inr (h.pBelow d ad ap))
    have a : A ∈ X ∪ Y ∪ N := by
      rw [← d.part]
      exact Finset.mem_sdiff.mpr ⟨af,ad⟩
    simp only [slice,Finset.mem_union,Finset.mem_filter] at a ⊢
    tauto
  have v := Finset.card_le_card pp
  have b := Finset.card_union_le (slice X (e ∪ f)) (slice Y (e ∪ f))
  have b' := Finset.card_union_le (slice X (e ∪ f) ∪ slice Y (e ∪ f)) (slice N (e ∪ f))
  have b'' := Finset.card_union_le (slice X (e ∪ f) ∪ slice Y (e ∪ f) ∪ slice N (e ∪ f))
    ({e,f,e ∪ f} : Finset _)
  have vx := h.pCount d d.refX d.subX
  have vy := h.pCount d d.refY d.subY
  have vn := h.pCount d d.refN d.subN
  have gu : up D g ⊆ D \ {e,f,e ∪ f} := by
    intro A ha
    obtain ⟨ad,ga⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_sdiff.mpr ⟨ad,?_⟩
    intro a
    have ap : A ⊆ e ∪ f := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at a
      rcases a with rfl|rfl|rfl
      · exact Set.subset_union_left
      · exact Set.subset_union_right
      · exact Set.Subset.rfl
    apply (h.pcut d).2.1.2
    rw [← h.left]
    exact Set.union_subset Set.subset_union_left (ga.trans ap)
  have ed := (Finset.mem_filter.mp h.E).1
  have fd := (Finset.mem_filter.mp h.B).1
  have sub3 : {e,f,e ∪ f} ⊆ D := by simp [Finset.insert_subset_iff,ed,fd,(h.pcut d).1]
  have neq : e ≠ e ∪ f := fun z => h.ef ((Finset.mem_filter.mp h.E).2 _ fd
    (Set.subset_union_right.trans (le_of_eq z.symm))).symm
  have neq' : f ≠ e ∪ f := fun z => h.ef ((Finset.mem_filter.mp h.B).2 _ ed
    (Set.subset_union_left.trans (le_of_eq z.symm)))
  have gcount := Finset.card_le_card gu
  have rem := Finset.card_sdiff_add_card_eq_card sub3
  have tot : ({e,f,e ∪ f} : Finset _).card = 3 := by simp [h.ef,neq,neq']
  omega

end
end Bridge

/-! Excess over base prices and the slope inequality. -/

namespace Bridge
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y N F Z : Finset (Set α)} {T A B e f g K L : Set α} {q : ℕ}

theorem basePrice {β : Type*} (C : Finset β) (v : β → ℕ) (b : ℕ) :
    ∑ x ∈ C, v x ≤ C.card * b + ∑ x ∈ C, (v x - b) := by
  calc
    _ ≤ ∑ x ∈ C, (b + (v x - b)) := Finset.sum_le_sum fun _ _ => by omega
    _ = _ := by simp [Finset.sum_add_distrib]

theorem removeSlack (s t n x y h fee cap : ℕ)
    (slopes : x + y ≤ h)
    (cut : fee + s * n + s * x + s * y + cap < (2*s)*h) :
    fee + s * n + (s+t) * x + (s+t) * y + cap < (2*s+t)*h := by
  have z := Nat.mul_le_mul_left t slopes
  rw [Nat.mul_add] at z
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

end
end Bridge

/-! Labels for the three coordinates. -/

namespace Bridge
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y N F Z : Finset (Set α)} {T A B e f g K L : Set α} {q : ℕ}

variable {P U V : Set α}

def extras (D : Finset (Set α)) (T P e : Set α) := (mids D T e).erase P

def digit (D : Finset (Set α)) (T P e U : Set α) : ℕ :=
  if U = e then 1 else if U = P then 2 else
  if h : U ∈ extras D T P e then ((extras D T P e).equivFin ⟨U,h⟩).val + 3 else 0

theorem extrasInfo (m : K ∈ extras D T P e) :
    K ≠ P ∧ K ∈ D ∧ e ⊂ K ∧ K ⊂ T := by
  obtain ⟨z,u⟩ := Finset.mem_erase.mp m
  exact ⟨z,Finset.mem_filter.mp u⟩

theorem digiMin : digit D T P e e = 1 := by simp [digit]

theorem digiShared (ne : e ≠ P) : digit D T P e P = 2 := by simp [digit,ne.symm]

theorem digitPrivate (m : K ∈ extras D T P e) :
    digit D T P e K = ((extras D T P e).equivFin ⟨K,m⟩).val + 3 := by
  have i := extrasInfo m
  simp [digit,(ne_of_ssubset i.2.2.1).symm,i.1,m]

theorem digitOfTop (et : e ≠ T) (pt : P ≠ T) :
    digit D T P e T = 0 := by
  simp [digit,et.symm,pt.symm,extras,mids]

theorem zeroOrLabel (d : Data F D N X Y T q)
    (u : U ∈ D) (eu : e ⊆ U) (ue : U ≠ e) (up' : U ≠ P) :
    U = T ∨ U ∈ extras D T P e := by
  by_cases ut : U = T
  · exact Or.inl ut
  exact Or.inr (Finset.mem_erase.mpr ⟨up', Finset.mem_filter.mpr
    ⟨u,⟨eu,fun z => ue (Set.Subset.antisymm z eu)⟩,
    d.cap _ u,fun z => ut (Set.Subset.antisymm (d.cap _ u) z)⟩⟩)

theorem digitInj (d : Data F D N X Y T q) (u : U ∈ D) (eu : e ⊆ U)
    (v : V ∈ D) (ev : e ⊆ V) (eq : digit D T P e U = digit D T P e V) : U = V := by
  unfold digit at eq
  split_ifs at eq <;> try omega
  all_goals
    first
    | exact Subtype.mk.inj ((extras D T P e).equivFin.injective
        (Fin.ext (Nat.add_right_cancel eq)))
    | have t := zeroOrLabel (P:=P) d u eu
      have s := zeroOrLabel (P:=P) d v ev
      grind only

def letters (n : ℕ) : List ℕ := (List.range n).map (fun i => i+3)

theorem freeDigit (d : Data F D N X Y T q) (u : U ∈ D) (eu : e ⊆ U)
    (ue : U ≠ e) (up' : U ≠ P) :
    digit D T P e U ∈ 0 :: letters (extras D T P e).card := by
  rcases zeroOrLabel d u eu ue up' with rfl|m
  · rw [digitOfTop ue.symm up'.symm]
    exact List.mem_cons_self
  · rw [digitPrivate m]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_,List.mem_range.mpr ((extras D T P e).equivFin ⟨_,m⟩).isLt,rfl⟩)

abbrev Word := ℕ × ℕ × ℕ

def encode (D : Finset (Set α)) (T e f g A : Set α) : Word :=
  (digit D T (e ∪ f) e (A ∪ e), digit D T (e ∪ f) f (A ∪ f), digit D T (e ∪ f) g (A ∪ g))

theorem Single.inj (h : Single D T e f g) (d : Data F D N X Y T q)
    (hz : Z ⊆ F) (hr : Ref D Z) : Set.InjOn (encode D T e f g) (Z : Set (Set α)) := by
  intro A ha B hb eq
  have de : ∀ i ∈ mins D, digit D T (e ∪ f) i (A ∪ i) = digit D T (e ∪ f) i (B ∪ i) →
      A ∪ i = B ∪ i := by
    intro i hi
    have id' := (Finset.mem_filter.mp hi).1
    exact digitInj d (d.pair A (hz ha) i id') Set.subset_union_right
      (d.pair B (hz hb) i id') Set.subset_union_right
  obtain ⟨u,w⟩ := Prod.mk.inj eq
  obtain ⟨v,t⟩ := Prod.mk.inj w
  exact h.separate hr ha hb (by unfold triple; rw [de e h.E u,de f h.B v,de g h.C t])

theorem Single.egap (h : Single D T e f g) : e ≠ e ∪ f := by
  intro eq
  exact h.ef ((Finset.mem_filter.mp h.E).2 _ (Finset.mem_filter.mp h.B).1
    (Set.subset_union_right.trans (le_of_eq eq.symm))).symm

theorem Single.fgap (h : Single D T e f g) : f ≠ e ∪ f := by
  rw [Set.union_comm e f]
  exact h.symm.egap

theorem Single.ggap (h : Single D T e f g) : ¬ g ⊆ e ∪ f := by
  intro z
  have ep : e ⊆ e ∪ f := Set.subset_union_left
  have p : e ∪ g ⊆ e ∪ f := Set.union_subset ep z
  rw [h.left] at p
  exact h.joined (Set.Subset.antisymm (by
    rw [← h.left]
    apply Set.union_subset Set.subset_union_left
    rw [h.left,← h.right]
    exact Set.subset_union_left) p)

theorem Single.gExtra (h : Single D T e f g) :
    extras D T (e ∪ f) g = mids D T g := by
  exact Finset.erase_eq_of_notMem (fun u => h.ggap (Finset.mem_filter.mp u).2.1.1)

def chart (a b c : ℕ) : List Word :=
  ([(1,1),(1,2),(2,1),(2,2)] ++ ((0 :: letters a).product (0 :: letters b))).flatMap
    fun (ij : ℕ × ℕ) => (1 :: 0 :: letters c).map fun k => (ij.1,ij.2,k)

def ea (D : Finset (Set α)) (T e f : Set α) := (extras D T (e ∪ f) e).card

theorem Single.inChart (h : Single D T e f g) (d : Data F D N X Y T q) (ha : A ∈ F) :
    encode D T e f g A ∈ chart (ea D T e f) (ea D T f e) (mids D T g).card := by
  unfold chart encode ea
  rw [Set.union_comm f e, ← h.gExtra]
  refine List.mem_flatMap.mpr ⟨(digit D T (e ∪ f) e (A ∪ e),digit D T (e ∪ f) f (A ∪ f)),?_,
    List.mem_map.mpr ⟨digit D T (e ∪ f) g (A ∪ g),?_,rfl⟩⟩
  · rw [List.mem_append]
    by_cases ap : A ⊆ e ∪ f
    · left
      obtain ⟨u,v⟩ := h.pBinary d ha ap
      simp only [Finset.mem_insert,Finset.mem_singleton] at u v
      rcases u with u|u <;> rcases v with v|v <;> simp only [u,v,digiMin,digiShared h.egap,digiShared h.fgap] <;> decide
    · right
      refine List.mem_product.mpr ⟨?_,?_⟩
      · refine freeDigit d (d.pair A ha e (Finset.mem_filter.mp h.E).1) Set.subset_union_right ?_ ?_
        · intro z; exact ap (Set.subset_union_left.trans ((le_of_eq z).trans Set.subset_union_left))
        · intro z; exact ap (Set.subset_union_left.trans (le_of_eq z))
      · refine freeDigit d (d.pair A ha f (Finset.mem_filter.mp h.B).1) Set.subset_union_right ?_ ?_
        · intro z; exact ap (Set.subset_union_left.trans ((le_of_eq z).trans Set.subset_union_right))
        · intro z; exact ap (Set.subset_union_left.trans (le_of_eq z))
  · by_cases z : A ∪ g = g
    · simp [z,digit]
    · exact List.mem_cons_of_mem _ (freeDigit d
        (d.pair A ha g (Finset.mem_filter.mp h.C).1) Set.subset_union_right z
        (fun w => h.ggap (Set.subset_union_right.trans (le_of_eq w))))

end
end Bridge

/-! Counting the private coatoms. -/

namespace Bridge
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y N F Z : Finset (Set α)} {T A B e f g K L : Set α} {q : ℕ}

variable {P U V : Set α}

theorem Single.et (h : Single D T e f g) (d : Data F D N X Y T q) : e ≠ T := by
  intro eq
  apply h.joined
  apply Set.Subset.antisymm (d.cap _ (h.pcut d).1)
  exact eq ▸ (Set.subset_union_left : e ⊆ e ∪ f)

theorem Single.gt (h : Single D T e f g) (d : Data F D N X Y T q) : g ≠ T := by
  intro eq
  exact h.eg ((Finset.mem_filter.mp h.C).2 e (Finset.mem_filter.mp h.E).1
    ((d.cap _ (Finset.mem_filter.mp h.E).1).trans (le_of_eq eq.symm)))

theorem Single.baseNonempty (h : Single D T e f g) (d : Data F D N X Y T q) :
    e ∪ f ∈ mids D T e := by
  have p := h.pcut d
  exact Finset.mem_filter.mpr ⟨p.1,⟨Set.subset_union_left,
    fun z => h.egap (Set.Subset.antisymm Set.subset_union_left z)⟩,p.2.1⟩

theorem Single.extraOnly (h : Single D T e f g) (d : Data F D N X Y T q)
    (m : K ∈ extras D T (e ∪ f) e) : ¬ f ⊆ K ∧ ¬ g ⊆ K := by
  obtain ⟨kp,kd,ek,kt⟩ := extrasInfo m
  constructor
  · intro fk
    have u : e ∪ f ⊆ K := Set.union_subset ek.1 fk
    exact kp (Set.Subset.antisymm
      ((d.binary (Finset.mem_filter.mp h.E).1 kt kd (h.pcut d).1
        Set.subset_union_left u).resolve_left h.egap.symm |>.symm.le) u)
  · intro gk
    exact kt.2 (h.left ▸ Set.union_subset ek.1 gk)

theorem Single.gOnly (h : Single D T e f g)
    (m : K ∈ mids D T g) : ¬ e ⊆ K ∧ ¬ f ⊆ K := by
  obtain ⟨_,gk,kt⟩ := Finset.mem_filter.mp m
  exact ⟨fun ek => kt.2 (h.left ▸ Set.union_subset ek gk.1),
    fun fk => kt.2 (h.right ▸ Set.union_subset fk gk.1)⟩

theorem Single.extraClean (h : Single D T e f g) (d : Data F D N X Y T q)
    (m : K ∈ extras D T (e ∪ f) e) : clean D e K := by
  obtain ⟨_,kd,ek,kt⟩ := extrasInfo m
  refine ⟨kd,ek.1,?_⟩
  intro W wd wk
  obtain ⟨nf,ng⟩ := h.extraOnly d m
  rcases h.cover W wd with z|z|z
  · exact d.binary (Finset.mem_filter.mp h.E).1 kt kd wd z wk
  · exact (nf (z.trans wk)).elim
  · exact (ng (z.trans wk)).elim

theorem Single.midClean (h : Single D T e f g) (d : Data F D N X Y T q)
    (m : K ∈ extras D T (e ∪ f) g) : clean D g K := by
  rw [h.gExtra] at m
  obtain ⟨kd,gk,kt⟩ := Finset.mem_filter.mp m
  refine ⟨kd,gk.1,?_⟩
  intro W wd wk
  obtain ⟨ne,nf⟩ := h.gOnly m
  rcases h.cover W wd with z|z|z
  · exact (ne (z.trans wk)).elim
  · exact (nf (z.trans wk)).elim
  · exact d.binary (Finset.mem_filter.mp h.C).1 kt kd wd z wk

theorem Single.decomp (h : Single D T e f g) (d : Data F D N X Y T q) :
    D = {e,f,g,e ∪ f,T} ∪ extras D T (e ∪ f) e ∪ extras D T (e ∪ f) f ∪ mids D T g := by
  ext W
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro wd
    by_cases t : W = T
    · tauto
    by_cases p : W = e ∪ f
    · tauto
    rcases h.cover _ wd with w|w|w
    · by_cases z : W = e
      · tauto
      exact Or.inl (Or.inl (Or.inr ((zeroOrLabel d wd w z p).resolve_left t)))
    · by_cases z : W = f
      · tauto
      exact Or.inl (Or.inr ((zeroOrLabel d wd w z p).resolve_left t))
    · by_cases z : W = g
      · tauto
      apply Or.inr
      rw [← h.gExtra]
      exact (zeroOrLabel d wd w z p).resolve_left t
  · rintro (((((rfl|rfl|rfl|rfl|rfl)|a)|b)|c))
    · exact (Finset.mem_filter.mp h.E).1
    · exact (Finset.mem_filter.mp h.B).1
    · exact (Finset.mem_filter.mp h.C).1
    · exact (h.pcut d).1
    · exact d.top
    · exact (extrasInfo a).2.1
    · exact (extrasInfo b).2.1
    · exact (Finset.mem_filter.mp c).1

theorem Single.width (h : Single D T e f g) (d : Data F D N X Y T q) :
    D.card = 5 + ea D T e f + ea D T f e + (mids D T g).card := by
  let R : Finset (Set α) := {e,f,g,e ∪ f,T}
  have gp : g ≠ e ∪ f := fun z => h.ggap (le_of_eq z)
  have r : R.card = 5 := by
    simp [R,h.ef,h.eg,h.fg,h.egap,h.fgap,gp,h.joined,h.et d,h.symm.et d,h.gt d]
  have dis : ∀ i ∈ mins D, Disjoint R (extras D T (e ∪ f) i) := by
    intro i hi
    apply Finset.disjoint_left.mpr
    intro W w x
    obtain ⟨wp,wd,iw,wt⟩ := extrasInfo x
    have ni : W ∉ mins D := fun ww => iw.2 (le_of_eq
      ((Finset.mem_filter.mp ww).2 i (Finset.mem_filter.mp hi).1 iw.1).symm)
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl
    · exact ni h.E
    · exact ni h.B
    · exact ni h.C
    · exact wp rfl
    · exact wt.2 Set.Subset.rfl
  have rd := dis _ h.C
  rw [h.gExtra] at rd
  have uv : Disjoint (extras D T (e ∪ f) e) (extras D T (e ∪ f) f) :=
    Finset.disjoint_left.mpr fun W u v => (h.extraOnly d u).1 (extrasInfo v).2.2.1.1
  have uw : Disjoint (extras D T (e ∪ f) e) (mids D T g) :=
    Finset.disjoint_left.mpr fun W u v => (h.gOnly v).1 (extrasInfo u).2.2.1.1
  have vw : Disjoint (extras D T (e ∪ f) f) (mids D T g) :=
    Finset.disjoint_left.mpr fun W u v => (h.gOnly v).2 (extrasInfo u).2.2.1.1
  have parts : D.card = (R ∪ extras D T (e ∪ f) e ∪ extras D T (e ∪ f) f ∪ mids D T g).card :=
    congrArg Finset.card (h.decomp d)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨rd,uw⟩,vw⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dis _ h.B,uv⟩),
    Finset.card_union_of_disjoint (dis _ h.E),r] at parts
  unfold ea
  rw [Set.union_comm f e]
  exact parts

end
end Bridge

/-! Lower bounds for weighted principal ideals. -/

namespace Bridge
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y N F Z : Finset (Set α)} {T A B e f g K L : Set α} {q : ℕ}

variable {P U V : Set α}

def normN (m : ℕ) := max m 1
def tariff (m : ℕ) := if m = 0 then 1 else 2*m
def credit (m i : ℕ) : ℕ :=
  if i = 1 then normN m else if m ≠ 0 ∧ 3 ≤ i then 1 else 0

def gc (c : ℕ) := if 2 ≤ c then c else 0
def shareVal (i : ℕ) : ℕ := if i = 1 ∨ i = 2 then 1 else 0

theorem Data.forLabel (d : Data F D N X Y T q) (he : e ∈ mins D)
    (k : K ∈ extras D T P e) (ck : clean D e K) :
    q ≤ (slice (F \ D) K).card + 2 := by
  have low := d.cutCount (d.asCut (Finset.mem_erase.mp k).2 (Finset.mem_filter.mp he).1)
  have sub : slice F K ⊆ insert e (insert K (slice (F \ D) K)) := by
    intro A ha
    obtain ⟨af,ak⟩ := Finset.mem_filter.mp ha
    by_cases ad : A ∈ D
    · rcases ck.2.2 A ad ak with w|w <;> simp [w]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨af,ad⟩,ak⟩))
  have a := Finset.card_le_card sub
  have b := Finset.card_insert_le e (insert K (slice (F \ D) K))
  have c := Finset.card_insert_le K (slice (F \ D) K)
  omega

theorem axisCredit (d : Data F D N X Y T q) (he : e ∈ mins D)
    (cleaner : ∀ K ∈ extras D T P e, clean D e K)
    (a : A ∈ F) :
    ((extras D T P e).filter fun K => A ⊆ K).card ≤
      credit (extras D T P e).card (digit D T P e (A ∪ e)) := by
  by_cases eq : A ∪ e = e
  · rw [eq,digiMin]
    exact (Finset.card_filter_le _ _).trans (le_max_left _ _)
  by_cases nz : ((extras D T P e).filter fun K => A ⊆ K).Nonempty
  · have fix : ∀ K ∈ (extras D T P e).filter (fun K => A ⊆ K), A ∪ e = K := by
      intro K hk
      obtain ⟨ke,ak⟩ := Finset.mem_filter.mp hk
      have cl := cleaner K ke
      exact (cl.2.2 _ (d.pair _ a _ (Finset.mem_filter.mp he).1)
        (Set.union_subset ak cl.2.1)).resolve_left eq
    have le : ((extras D T P e).filter fun K => A ⊆ K).card ≤ 1 :=
      Finset.card_le_one.mpr fun u hu v hv => (fix u hu).symm.trans (fix v hv)
    obtain ⟨K,hK⟩ := nz
    have ke := (Finset.mem_filter.mp hK).1
    have := Finset.card_pos.mpr (show (extras D T P e).Nonempty from ⟨K,ke⟩)
    rw [fix K hK,digitPrivate ke]
    unfold credit
    split_ifs <;> omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp nz, Finset.card_empty]
    exact Nat.zero_le _

theorem Data.axisLower (d : Data F D N X Y T q) (he : e ∈ mins D)
    (et : e ≠ T) (cleaner : ∀ K ∈ extras D T P e, clean D e K)
    (n : ℕ) (width : n = (extras D T P e).card ∨ (n = 0 ∧ (mids D T e).card ≤ 1)) :
    q * normN n ≤ tariff n + ∑ A ∈ F \ D, credit n (digit D T P e (A ∪ e)) := by
  by_cases hn : n = 0
  · have small : (mids D T e).card ≤ 1 := by
      rcases width with w|w
      · have le : mids D T e ⊆ insert P (extras D T P e) := by
          intro K hk
          by_cases z : K = P
          · exact Finset.mem_insert.mpr (Or.inl z)
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨z,hk⟩)
        have a := Finset.card_le_card le
        have b := Finset.card_insert_le P (extras D T P e)
        omega
      · exact w.2
    have ed := (Finset.mem_filter.mp he).1
    obtain ⟨z,_,ze,hi⟩ := narrowWitness
      (show e ⊂ T from ⟨d.cap _ ed, fun w => et (Set.Subset.antisymm (d.cap _ ed) w)⟩) d.cap small
    have low := privateCount he ze hi d.pair d.size (d.rare e ed z ze)
    subst n
    have val : ∀ A ∈ slice (F \ D) e, credit 0 (digit D T P e (A ∪ e)) = 1 := by
      intro A ha
      rw [Set.union_eq_right.mpr (Finset.mem_filter.mp ha).2,digiMin]
      rfl
    have y := Finset.sum_le_sum_of_subset
      (show slice (F \ D) e ⊆ F \ D from Finset.filter_subset _ _)
      (f:= fun A => credit 0 (digit D T P e (A ∪ e)))
    rw [Finset.sum_congr rfl val, Finset.sum_const, smul_eq_mul, mul_one] at y
    change q * 1 ≤ 1 + _
    omega
  have eq := width.resolve_right (fun z => hn z.1)
  subst n
  let I := extras D T P e
  have a : ∑ _K ∈ I, q ≤ ∑ K ∈ I, ((slice (F \ D) K).card + 2) :=
    Finset.sum_le_sum fun _ k => d.forLabel he k (cleaner _ k)
  have b : (∑ K ∈ I, (slice (F \ D) K).card) =
      ∑ A ∈ F \ D, (I.filter fun K => A ⊆ K).card := by
    unfold slice
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,b,Finset.sum_const,smul_eq_mul] at a
  have c : (∑ A ∈ F \ D, (I.filter fun K => A ⊆ K).card) ≤
      ∑ A ∈ F \ D, credit I.card (digit D T P e (A ∪ e)) :=
    Finset.sum_le_sum fun A ha => axisCredit d he cleaner (Finset.mem_sdiff.mp ha).1
  change q * normN I.card ≤ tariff I.card + ∑ A ∈ F \ D, credit I.card (digit D T P e (A ∪ e))
  change I.card ≠ 0 at hn
  rw [normN,max_eq_left (by omega : 1 ≤ I.card),tariff,if_neg hn,mul_comm q]
  omega

theorem Single.sharedLower (h : Single D T e f g) (d : Data F D N X Y T q) :
    q ≤ 3 + ∑ A ∈ F \ D, shareVal (digit D T (e ∪ f) e (A ∪ e)) := by
  have sub : slice F (e ∪ f) ⊆ slice (F \ D) (e ∪ f) ∪ {e,f,e ∪ f} := by
    intro A ha
    obtain ⟨af,ap⟩ := Finset.mem_filter.mp ha
    by_cases ad : A ∈ D
    · exact Finset.mem_union.mpr (Or.inr (h.pBelow d ad ap))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨af,ad⟩,ap⟩))
  have a := Finset.card_le_card sub
  have b := Finset.card_union_le (slice (F \ D) (e ∪ f)) ({e,f,e ∪ f} : Finset _)
  rw [show ({e,f,e ∪ f} : Finset _).card = 3 by simp [h.ef,h.egap,h.fgap]] at b
  have low := d.cutCount (h.pcut d)
  have val : ∀ A ∈ slice (F \ D) (e ∪ f), shareVal (digit D T (e ∪ f) e (A ∪ e)) = 1 := by
    intro A ha
    obtain ⟨af,ap⟩ := Finset.mem_filter.mp ha
    have z := (h.pBinary d (Finset.mem_sdiff.mp af).1 ap).1
    simp only [Finset.mem_insert,Finset.mem_singleton] at z
    rcases z with u|u
    · rw [u,digiMin];rfl
    · rw [u,digiShared h.egap];rfl
  have y := Finset.sum_le_sum_of_subset
    (show slice (F \ D) (e ∪ f) ⊆ F \ D from Finset.filter_subset _ _)
    (f:= fun A => shareVal (digit D T (e ∪ f) e (A ∪ e)))
  rw [Finset.sum_congr rfl val, Finset.sum_const, smul_eq_mul, mul_one] at y
  omega

end
end Bridge

/-! Common labels and forbidden pairs. -/

namespace Bridge
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y N F Z : Finset (Set α)} {T A B e f g K L : Set α} {q : ℕ}

variable {P U V : Set α}

def principal (w : Word) : Bool :=
  let i := w.1
  let j := w.2.1
  let k := w.2.2
  (i == 0 && j == 0) || (k == 0 && (i == 0 || j == 0 ||
    (i ≤ 2 && j ≤ 2 && (i == 2 || j == 2))))

def hits (x i : ℕ) : Bool := x == 1 || x == i

inductive PairTest where
  | ends
  | along (i j : ℕ)
  | bridge (k : ℕ)
  | first (i k : ℕ)
  | second (j k : ℕ)

def blocks (t : PairTest) (w : Word) : Bool :=
  let i := w.1
  let j := w.2.1
  let k := w.2.2
  match t with
  | .ends => i == 1 && j == 1
  | .along a b => hits i (a+3) && hits j (b+3)
  | .bridge c => hits i 2 && hits k (c+3)
  | .first a c => hits i (a+3) && hits k (c+3)
  | .second b c => hits j (b+3) && hits k (c+3)

theorem principalSafe (w : Word) (p : principal w) (t : PairTest) : blocks t w = false := by
  cases t <;> simp [principal,blocks,hits] at p ⊢ <;> omega

theorem Single.capJoin (h : Single D T e f g) (d : Data F D N X Y T q)
    (ad : A ∈ D) (af : f ⊆ A) (z : ¬ A ⊆ e ∪ f) : A ∪ e = T := by
  have sub : e ∪ f ⊆ A ∪ e := Set.union_subset Set.subset_union_right
    (af.trans Set.subset_union_left)
  exact (h.pcut d).2.2 _ (d.pair _ (d.sub ad) _ (Finset.mem_filter.mp h.E).1)
    ⟨sub,fun a => z (Set.subset_union_left.trans a)⟩

theorem Single.isD (h : Single D T e f g) (d : Data F D N X Y T q)
    (ad : A ∈ D) : principal (encode D T e f g A) := by
  have ed := (Finset.mem_filter.mp h.E).1
  have fd := (Finset.mem_filter.mp h.B).1
  have gd := (Finset.mem_filter.mp h.C).1
  have Aet := d.cap _ (d.pair _ (d.sub ad) _ ed)
  have Aft := d.cap _ (d.pair _ (d.sub ad) _ fd)
  have Agt := d.cap _ (d.pair _ (d.sub ad) _ gd)
  have ae : ∀ z : Set α, z ⊆ A → z ∪ g = T → A ∪ g = T := by
    intro z za zt
    exact Set.Subset.antisymm Agt (zt ▸ Set.union_subset
      (za.trans Set.subset_union_left) Set.subset_union_right)
  have tg : digit D T (e ∪ f) g T = 0 := digitOfTop (h.gt d) h.joined
  have te : digit D T (e ∪ f) e T = 0 := digitOfTop (h.et d) h.joined
  have tf : digit D T (e ∪ f) f T = 0 := digitOfTop (h.symm.et d) h.joined
  unfold encode
  rcases h.cover _ ad with en|fn|gn
  · rw [ae _ en h.left,tg]
    by_cases ap : A ⊆ e ∪ f
    · have x : A ∪ f = e ∪ f := Set.Subset.antisymm
        (Set.union_subset ap Set.subset_union_right)
        (Set.union_subset (en.trans Set.subset_union_left) Set.subset_union_right)
      have y := (h.pBinary d (d.sub ad) ap).1
      simp only [Finset.mem_insert,Finset.mem_singleton] at y
      rcases y with y|y <;> rw [x,y] <;> simp [digiMin,digiShared h.egap,digiShared h.fgap,principal]
    · have t := h.symm.capJoin d ad en (by rw [Set.union_comm f e];exact ap)
      rw [t,tf];simp [principal]
  · rw [ae _ fn h.right,tg]
    by_cases ap : A ⊆ e ∪ f
    · have x : A ∪ e = e ∪ f := Set.Subset.antisymm
        (Set.union_subset ap Set.subset_union_left)
        (Set.union_subset Set.subset_union_right (fn.trans Set.subset_union_left))
      have y := (h.pBinary d (d.sub ad) ap).2
      simp only [Finset.mem_insert,Finset.mem_singleton] at y
      rcases y with y|y <;> rw [x,y] <;> simp [digiMin,digiShared h.egap,digiShared h.fgap,principal]
    · rw [h.capJoin d ad fn ap,te];simp [principal]
  · have ge : A ∪ e = T := Set.Subset.antisymm Aet
      (h.left ▸ Set.union_subset Set.subset_union_right (gn.trans Set.subset_union_left))
    have gf : A ∪ f = T := Set.Subset.antisymm Aft
      (h.right ▸ Set.union_subset Set.subset_union_right (gn.trans Set.subset_union_left))
    rw [ge,gf,te,tf]
    simp [principal]

theorem joinSame (d : Data F D N X Y T q) (ed : e ∈ D)
    (af : A ∈ F) (bf : B ∈ F)
    (eq : digit D T P e (A ∪ e) = digit D T P e (B ∪ e)) :
    digit D T P e (A ∪ B ∪ e) = digit D T P e (A ∪ e) := by
  have z := digitInj d (d.pair A af _ ed) Set.subset_union_right
    (d.pair B bf _ ed) Set.subset_union_right eq
  have w : A ∪ B ∪ e = A ∪ e := by
    calc A ∪ B ∪ e = (A ∪ e) ∪ (B ∪ e) := by ext i; simp; tauto
         _ = A ∪ e := by rw [← z,Set.union_self]
  rw [w]

theorem hitJoin (d : Data F D N X Y T q) (ed : e ∈ D)
    (af : A ∈ F) (bf : B ∈ F) {i : ℕ}
    (ax : hits (digit D T P e (A ∪ e)) i)
    (bx : hits (digit D T P e (B ∪ e)) i) :
    hits (digit D T P e (A ∪ B ∪ e)) i := by
  have arm : ∀ U ∈ F, digit D T P e (U ∪ e) = 1 → U ⊆ e := by
    intro U uf h
    have u := digitInj (P:=P) d (d.pair U uf e ed) Set.subset_union_right ed
      Set.Subset.rfl (h.trans digiMin.symm)
    exact Set.subset_union_left.trans (le_of_eq u)
  simp only [hits,Bool.or_eq_true,beq_iff_eq] at ax bx ⊢
  rcases ax with a|a
  · have u := arm A af a
    rw [show A ∪ B ∪ e = B ∪ e by
      rw [Set.union_assoc]; exact Set.union_eq_right.mpr (u.trans Set.subset_union_right)]
    exact bx
  rcases bx with b|b
  · have u := arm B bf b
    rw [Set.union_assoc,Set.union_eq_right.mpr u];exact Or.inr a
  · rw [joinSame d ed af bf (a.trans b.symm)]
    exact Or.inr a

theorem Single.excludes (h : Single D T e f g) (d : Data F D N X Y T q)
    (ax : A ∈ X) (by' : B ∈ Y) (t : PairTest)
    (a : blocks t (encode D T e f g A)) (b : blocks t (encode D T e f g B)) : False := by
  have no := principalSafe _ (h.isD d (d.mix _ ax _ by')) t
  have eat {i : ℕ} := hitJoin (P:=e ∪ f) (e:=e) (i:=i) d (Finset.mem_filter.mp h.E).1 (d.subX ax) (d.subY by')
  have fat {i : ℕ} := hitJoin (P:=e ∪ f) (e:=f) (i:=i) d (Finset.mem_filter.mp h.B).1 (d.subX ax) (d.subY by')
  have gat {i : ℕ} := hitJoin (P:=e ∪ f) (e:=g) (i:=i) d (Finset.mem_filter.mp h.C).1 (d.subX ax) (d.subY by')
  have ww : blocks t (encode D T e f g (A ∪ B)) := by
    cases t <;> simp only [blocks,encode,Bool.and_eq_true] at a b ⊢
    · simp only [beq_iff_eq] at a b ⊢
      exact ⟨(joinSame d (Finset.mem_filter.mp h.E).1 (d.subX ax) (d.subY by')
        (a.1.trans b.1.symm)).trans a.1,
        (joinSame d (Finset.mem_filter.mp h.B).1 (d.subX ax) (d.subY by')
        (a.2.trans b.2.symm)).trans a.2⟩
    · exact ⟨eat a.1 b.1,fat a.2 b.2⟩
    · exact ⟨eat a.1 b.1,gat a.2 b.2⟩
    · exact ⟨eat a.1 b.1,gat a.2 b.2⟩
    · exact ⟨fat a.1 b.1,gat a.2 b.2⟩
  exact Bool.false_ne_true (no.symm.trans ww)

end
end Bridge

/-! Scoring a profile. -/

namespace Bridge
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y N F Z : Finset (Set α)} {T A B e f g K L : Set α} {q : ℕ}

variable {P U V : Set α}

structure Plan where
  u : ℕ
  v : ℕ
  w : ℕ
  p : ℕ
  n : ℕ
  x : ℕ
  y : ℕ

def Plan.score (z : Plan) (a b c : ℕ) (i : Word) :=
  credit a i.1 * z.u + credit b i.2.1 * z.v +
    credit (gc c) i.2.2 * z.w + shareVal i.1 * z.p

def Plan.total (z : Plan) (a b c : ℕ) :=
  normN a * z.u + normN b * z.v + normN (gc c) * z.w + z.p

def Plan.tax (z : Plan) (a b c : ℕ) :=
  tariff a * z.u + tariff b * z.v + tariff (gc c) * z.w + 3 * z.p

def gridCost (z : Plan) (L R : List PairTest) (i : Word) (v : ℕ) :=
  let dx := if L.any (fun t => blocks t i) then 0 else v - z.x
  let dy := if R.any (fun t => blocks t i) then 0 else v - z.y
  if i.1 == 1 && i.2.1 == 1 && i.2.2 == 1 then 0
  else if principal i then dx+dy else max dx dy

def surcharge (z : Plan) (a b c : ℕ) (L R : List PairTest) (i : Word) :=
  let v := z.score a b c i
  (v - z.n) + gridCost z L R i v

def charge (z : Plan) (a b c : ℕ) (L R : List PairTest) : ℕ :=
  ((chart a b c).map (surcharge z a b c L R)).sum

def passed (z : Plan) (a b c : ℕ) (L R : List PairTest) : Bool :=
  let s := 6 + a + b + c
  let H := z.total a b c
  decide (z.x + z.y ≤ H) &&
    decide (z.tax a b c + s*z.n + s*z.x + s*z.y + charge z a b c L R < (2*s)*H)

theorem Single.collect (h : Single D T e f g) (d : Data F D N X Y T q)
    (z : Plan) (a b c : ℕ) (ha : a = ea D T e f)
    (hb : b = ea D T f e) (hc : c = (mids D T g).card) :
    q * z.total a b c ≤ z.tax a b c +
      ∑ A ∈ F \ D, z.score a b c (encode D T e f g A) := by
  have u := d.axisLower h.E (h.et d) (fun _ m => h.extraClean d m) a (Or.inl ha)
  have v := d.axisLower h.B (h.symm.et d) (fun _ m => h.symm.extraClean d m) b (Or.inl hb)
  rw [Set.union_comm f e] at v
  have cw : gc c = (extras D T (e ∪ f) g).card ∨
      (gc c = 0 ∧ (mids D T g).card ≤ 1) := by
    rw [h.gExtra]
    unfold gc
    split <;> omega
  have w := d.axisLower h.C (h.gt d) (fun _ m => h.midClean d m) (gc c) cw
  have p := h.sharedLower d
  have hu := Nat.mul_le_mul_right z.u u
  have hv := Nat.mul_le_mul_right z.v v
  have hw := Nat.mul_le_mul_right z.w w
  have hp := Nat.mul_le_mul_right z.p p
  simp only [Nat.add_mul] at hu hv hw hp
  simp only [Plan.total, Plan.tax, Plan.score, encode, Finset.sum_add_distrib,
    ← Finset.sum_mul, Nat.mul_add, ← Nat.mul_assoc]
  omega

theorem Single.noCore (h : Single D T e f g) (d : Data F D N X Y T q)
    (ha : A ∈ F) (na : ¬∀ W ∈ D, A ⊆ W) :
    encode D T e f g A ≠ (1,1,1) := by
  intro eq
  obtain ⟨u,t⟩ := Prod.mk.inj eq
  obtain ⟨v,w⟩ := Prod.mk.inj t
  have elem : ∀ i ∈ mins D, digit D T (e ∪ f) i (A ∪ i) = 1 → A ⊆ i := by
    intro i mi z
    have id' := (Finset.mem_filter.mp mi).1
    exact Set.subset_union_left.trans (le_of_eq (digitInj d
      (d.pair A ha i id') Set.subset_union_right id' Set.Subset.rfl (z.trans digiMin.symm)))
  apply na
  intro W wd
  rcases h.cover W wd with r|r|r
  · exact (elem e h.E u).trans r
  · exact (elem f h.B v).trans r
  · exact (elem g h.C w).trans r

theorem Single.sameTag (h : Single D T e f g) (d : Data F D N X Y T q)
    (ax : A ∈ X) (by' : B ∈ Y)
    (eq : encode D T e f g A = encode D T e f g B) :
    principal (encode D T e f g A) := by
  obtain ⟨u,t⟩ := Prod.mk.inj eq
  obtain ⟨v,w⟩ := Prod.mk.inj t
  have all := h.isD d (d.mix _ ax _ by')
  unfold encode at all
  rw [joinSame d (Finset.mem_filter.mp h.E).1 (d.subX ax) (d.subY by') u,
    joinSame d (Finset.mem_filter.mp h.B).1 (d.subX ax) (d.subY by') v,
    joinSame d (Finset.mem_filter.mp h.C).1 (d.subX ax) (d.subY by') w] at all
  exact all

def Allows (I : Finset Word) (L : List PairTest) :=
  ∀ i ∈ I, ∀ t ∈ L, blocks t i = false

theorem localCharge {I J : Finset Word} {L R : List PairTest} (z : Plan)
    (l : Allows I L) (r : Allows J R) (i : Word) (v : ℕ)
    (core : i = (1,1,1) → i ∉ I ∧ i ∉ J)
    (common : i ∈ I → i ∈ J → principal i) :
    (if i ∈ I then v-z.x else 0) + (if i ∈ J then v-z.y else 0) ≤ gridCost z L R i v := by
  have clear : ∀ U V, Allows U V → i ∈ U → (V.any (fun t => blocks t i)) = false := by
    intro U V a hi
    simp only [List.any_eq_false]
    exact fun x hx b => Bool.false_ne_true ((a i hi x hx).symm.trans b)
  by_cases eq : i = (1,1,1)
  · rw [if_neg (core eq).1,if_neg (core eq).2]
    exact Nat.zero_le _
  have nz : (i.1 == 1 && i.2.1 == 1 && i.2.2 == 1) = false := by
    rcases i with ⟨x,y,w⟩
    simp at eq ⊢
    tauto
  unfold gridCost
  simp only [nz,Bool.false_eq_true,if_false]
  by_cases a : i ∈ I
  · rw [if_pos a,clear I L l a]
    by_cases b : i ∈ J
    · rw [if_pos b,clear J R r b,if_pos (common a b)]
      simp
    · rw [if_neg b]
      simp only [Bool.false_eq_true,if_false]
      split_ifs <;> omega
  · rw [if_neg a]
    by_cases b : i ∈ J
    · rw [if_pos b,clear J R r b]
      simp only [Bool.false_eq_true,if_false]
      split_ifs <;> omega
    · rw [if_neg b];exact Nat.zero_le _

end
end Bridge

/-! Checking the case splits and upper bounds. -/

namespace Bridge
open scoped Classical
noncomputable section

theorem listCap {β : Type*} [DecidableEq β] (C : List β) (v : β → ℕ) :
    ∑ i ∈ C.toFinset, v i ≤ (C.map v).sum := by
  induction C with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.map_cons,List.sum_cons]
    by_cases h : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem h];omega
    · rw [Finset.sum_insert h];omega

theorem combinedFees {β : Type*} [DecidableEq β] (I J C : Finset β) (a b cost : β → ℕ)
    (iu : I ⊆ C) (ju : J ⊆ C)
    (pay : ∀ u ∈ C, (if u ∈ I then a u else 0) + (if u ∈ J then b u else 0) ≤ cost u) :
    ∑ u ∈ I, a u + ∑ u ∈ J, b u ≤ ∑ u ∈ C, cost u := by
  have z := Finset.sum_le_sum pay
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at z
  have ei : C.filter (fun u => u ∈ I) = I := by
    ext u
    exact Finset.mem_filter.trans ⟨fun z => z.2,fun z => ⟨iu z,z⟩⟩
  have ej : C.filter (fun u => u ∈ J) = J := by
    ext u
    exact Finset.mem_filter.trans ⟨fun z => z.2,fun z => ⟨ju z,z⟩⟩
  rwa [ei,ej] at z

abbrev Cells := Finset Word
variable {a b c r : ℕ} {U I J : Cells}

structure Matrix (a b c r : ℕ) (U I J : Cells) : Prop where
  n : U.card = 6+a+b+c
  x : I.card = r
  y : J.card = r
  large : 6+a+b+c ≤ r
  containN : U ⊆ (chart a b c).toFinset
  containX : I ⊆ (chart a b c).toFinset
  containY : J ⊆ (chart a b c).toFinset
  noCore : (1,1,1) ∉ I ∧ (1,1,1) ∉ J
  common : ∀ i ∈ I, i ∈ J → principal i
  safe : ∀ i ∈ I, ∀ j ∈ J, ∀ t, blocks t i → blocks t j → False
  low : ∀ z : Plan, (6+a+b+c+r)*z.total a b c ≤ z.tax a b c +
    (∑ i ∈ U, z.score a b c i) + (∑ i ∈ I, z.score a b c i) + (∑ i ∈ J, z.score a b c i)

theorem Matrix.swap (m : Matrix a b c r U I J) : Matrix a b c r U J I :=
  ⟨m.n,m.y,m.x,m.large,m.containN,m.containY,m.containX,m.noCore.symm,
   fun i y x => m.common i x y,fun j y i x t h k => m.safe i x j y t k h,
   fun z => by rw [add_right_comm _ (∑ i ∈ J, z.score a b c i)]; exact m.low z⟩

theorem Matrix.over (m : Matrix a b c r U I J) (z : Plan)
    {L R : List PairTest} (l : Allows I L) (right : Allows J R) :
    ((∑ i ∈ U, (z.score a b c i - z.n)) + (∑ i ∈ I, (z.score a b c i - z.x)) +
      (∑ i ∈ J, (z.score a b c i - z.y))) ≤ charge z a b c L R := by
  have cap := listCap (chart a b c) (surcharge z a b c L R)
  unfold surcharge at cap
  simp only [Finset.sum_add_distrib] at cap
  apply le_trans _ cap
  rw [add_assoc]
  refine Nat.add_le_add (Finset.sum_le_sum_of_subset m.containN) ?_
  refine combinedFees _ _ _ (fun i => z.score a b c i - z.x)
    (fun i => z.score a b c i - z.y) _ m.containX m.containY ?_
  intro i _
  exact localCharge z l right i (z.score a b c i) (fun w => w.symm ▸ m.noCore)
    (m.common i)

theorem Matrix.refute (m : Matrix a b c r U I J) (z : Plan)
    {L R : List PairTest} (l : Allows I L) (rr : Allows J R)
    (h : passed z a b c L R) : False := by
  let s := 6+a+b+c
  let t := r-s
  have st : r = s+t := Nat.add_sub_of_le m.large |>.symm
  simp only [passed,Bool.and_eq_true,decide_eq_true_eq] at h
  have cut := removeSlack s t z.n z.x z.y (z.total a b c) (z.tax a b c)
    (charge z a b c L R) h.1 h.2
  have eq : 2*s+t = 6+a+b+c+r := by change 2*s+t = s+r; omega
  rw [eq,← st] at cut
  have base := basePrice U (z.score a b c) z.n
  have ax := basePrice I (z.score a b c) z.x
  have ay := basePrice J (z.score a b c) z.y
  rw [m.x] at ax
  rw [m.y] at ay
  rw [m.n] at base
  have v := m.over z l rr
  have w := m.low z
  unfold s at cut
  omega

inductive Choice where
  | use (p : Plan)
  | fork (t : PairTest) (left right : Choice)

def Choice.check (a b c : ℕ) (L R : List PairTest) : Choice → Bool
  | .use z => passed z a b c L R
  | .fork t l r => l.check a b c L (t :: R) && r.check a b c (t :: L) R

theorem Matrix.step (m : Matrix a b c r U I J) (t : PairTest) :
    (∀ i ∈ I, blocks t i = false) ∨ (∀ i ∈ J, blocks t i = false) := by
  by_cases h : ∃ i ∈ I, blocks t i
  · obtain ⟨i,hi,bi⟩ := h
    exact Or.inr fun j hj => Bool.eq_false_iff.mpr (m.safe _ hi _ hj t bi)
  · exact Or.inl fun i hi => Bool.eq_false_iff.mpr (fun b => h ⟨i,hi,b⟩)

theorem pushTest {t : PairTest} {L : List PairTest} (l : Allows I L)
    (ht : ∀ i ∈ I, blocks t i = false) : Allows I (t :: L) := by
  intro i hi u hu
  rcases List.mem_cons.mp hu with rfl | h
  · exact ht i hi
  · exact l i hi u h

theorem Matrix.forbidden (m : Matrix a b c r U I J) (v : Choice)
    {L R : List PairTest} (l : Allows I L) (rr : Allows J R)
    (check : v.check a b c L R) : False := by
  induction v generalizing L R with
  | use z => exact m.refute z l rr check
  | fork t u v iu iv =>
    simp only [Choice.check, Bool.and_eq_true] at check
    rcases m.step t with x|y
    · exact iv (pushTest l x) rr check.2
    · exact iu l (pushTest rr y) check.1

def wins (a b c : ℕ) (t : PairTest) (v : Choice) := v.check a b c [] [t]

theorem Matrix.noWin (m : Matrix a b c r U I J) {t : PairTest} {v : Choice}
    (w : wins a b c t v) : False := by
  have emp : ∀ S, Allows S [] := by simp [Allows]
  rcases m.step t with i|j
  · exact m.swap.forbidden v (emp _) (pushTest (emp _) i) w
  · exact m.forbidden v (emp _) (pushTest (emp _) j) w

end
end Bridge

/-! Instantiating the finite test on the original family. -/

namespace Bridge
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y N F Z : Finset (Set α)} {T A B e f g K L : Set α} {q : ℕ}

theorem wholeBound (s : F \ D = X ∪ Y ∪ N) (v : Set α → ℕ) :
    ∑ A ∈ F \ D, v A ≤ (∑ A ∈ N, v A) + (∑ A ∈ X, v A) + ∑ A ∈ Y, v A := by
  rw [s]
  have t : (∑ A ∈ X ∪ Y, v A) + (∑ A ∈ X ∩ Y, v A) = (∑ A ∈ X, v A) + (∑ A ∈ Y, v A) :=
    Finset.sum_union_inter
  have u : (∑ A ∈ X ∪ Y ∪ N, v A) + (∑ A ∈ (X ∪ Y) ∩ N, v A) =
      (∑ A ∈ X ∪ Y, v A) + (∑ A ∈ N, v A) := Finset.sum_union_inter
  omega

theorem Single.fill (h : Single D T e f g) (d : Data F D N X Y T q)
    (xy : X.card = Y.card) (nq : N.card + X.card = q) :
    Matrix (ea D T e f) (ea D T f e) (mids D T g).card X.card
      (N.image (encode D T e f g)) (X.image (encode D T e f g)) (Y.image (encode D T e f g)) := by
  let tag := encode D T e f g
  have ni := h.inj d d.subN d.refN
  have xi := h.inj d d.subX d.refX
  have yi := h.inj d d.subY d.refY
  have shape : N.card = 6+ea D T e f+ea D T f e+(mids D T g).card := by
    have := h.width d
    have := d.nsize
    omega
  have cover : ∀ Z ⊆ F, Z.image tag ⊆ (chart (ea D T e f) (ea D T f e) (mids D T g).card).toFinset := by
    intro Z z i hi
    obtain ⟨A,a,rfl⟩ := Finset.mem_image.mp hi
    exact List.mem_toFinset.mpr (h.inChart d (z a))
  refine ⟨(Finset.card_image_of_injOn ni).trans shape,Finset.card_image_of_injOn xi,
    (Finset.card_image_of_injOn yi).trans xy.symm,?_,cover _ d.subN,cover _ d.subX,
    cover _ d.subY,⟨?_,?_⟩,?_,?_,?_⟩
  · have := d.need
    have := d.nsize
    omega
  · intro w
    obtain ⟨A,a,z⟩ := Finset.mem_image.mp w
    exact h.noCore d (d.subX a) (notCore d.mix d.refY d.sy a) z
  · intro w
    obtain ⟨A,a,z⟩ := Finset.mem_image.mp w
    have sw : ∀ B ∈ Y, ∀ C ∈ X, B ∪ C ∈ D :=
      fun B hb C hc => (Set.union_comm C B) ▸ d.mix C hc B hb
    exact h.noCore d (d.subY a) (notCore sw d.refX d.sx a) z
  · intro i hi hj
    obtain ⟨A,a,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨B,b,eq⟩ := Finset.mem_image.mp hj
    exact h.sameTag d a b eq.symm
  · intro i hi j hj
    obtain ⟨A,a,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨B,b,rfl⟩ := Finset.mem_image.mp hj
    exact h.excludes d a b
  · intro z
    rw [← shape,nq,Finset.sum_image ni,Finset.sum_image xi,Finset.sum_image yi]
    have lower := h.collect d z _ _ _ rfl rfl rfl
    have upper := wholeBound d.part (fun A =>
      z.score (ea D T e f) (ea D T f e) (mids D T g).card (encode D T e f g A))
    omega

def Dead (a b c : ℕ) := ∀ {r : ℕ} {U I J : Cells}, Matrix a b c r U I J → False

def AllWidths := ∀ a b c : ℕ, a ≤ b → a+b+c ≤ 14 → Dead a b c

theorem finishSingle (all : AllWidths) (α : Type) : LastCase α := by
  intro F D N X Y T e f g q d xy nq h
  have s := h.width d
  have m := (h.small d).1
  rcases le_total (ea D T e f) (ea D T f e) with le|le
  · exact all _ _ _ le (by omega) (h.fill d xy nq)
  · exact all _ _ _ le (by omega) (h.symm.fill d xy nq)

def checkLine (a b : ℕ) : ℕ → List (PairTest × Choice) → Bool
  | k, [] => decide (14 < a+b+k)
  | k, (t,v)::rest => wins a b k t v && checkLine a b (k+1) rest

theorem lineProof (a b k : ℕ) (rows : List (PairTest × Choice))
    (ok : checkLine a b k rows) :
    ∀ c, k ≤ c → a+b+c ≤ 14 → Dead a b c := by
  induction rows generalizing k with
  | nil =>
    simp only [checkLine,decide_eq_true_eq] at ok
    intro c p q
    omega
  | cons u rest ih =>
    obtain ⟨t,v⟩ := u
    simp only [checkLine,Bool.and_eq_true] at ok
    intro c p q
    by_cases eq : c = k
    · subst c
      intro m
      exact m.noWin ok.1
    · exact ih (k+1) ok.2 c (by omega) q

end
end Bridge

/-! Integer certificates indexed by a, b, then increasing c. -/

namespace Bridge

def row_0_0 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,1,0,0,0,0⟩)),
      (.ends, (.use ⟨0,0,1,0,0,0,0⟩)),
      (.ends, (.use ⟨2,2,0,0,2,0,0⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)) ]

def row_0_1 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,1,0,0,0,0⟩)),
      (.ends, (.use ⟨0,0,1,0,0,0,0⟩)),
      (.ends, (.use ⟨2,0,0,0,0,0,0⟩)),
      (.ends, (.use ⟨3,0,1,0,3,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)) ]

def row_0_2 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,2,0,0,0,0⟩)),
      (.ends, (.use ⟨0,0,2,0,0,0,0⟩)),
      (.ends, (.use ⟨2,0,0,0,0,0,0⟩)),
      (.ends, (.use ⟨6,0,0,0,0,0,0⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,2,0,2,2,2⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,2,0,2,2,2⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,2,0,2,2,2⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,2,0,2,2,2⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)) ]

def row_0_3 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,3,0,0,0,0⟩)),
      (.ends, (.use ⟨0,0,3,0,0,0,0⟩)),
      (.ends, (.use ⟨6,0,0,0,0,0,0⟩)),
      (.ends, (.use ⟨0,1,1,0,3,2,2⟩)),
      (.ends, (.use ⟨0,0,3,0,3,3,3⟩)),
      (.ends, (.use ⟨0,0,3,0,3,3,3⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,3,0,3,3,3⟩)),
      (.ends, (.use ⟨0,0,3,0,3,3,3⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,3,0,3,3,3⟩)),
      (.ends, (.use ⟨0,0,3,0,3,3,3⟩)) ]

def row_0_4 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,4,0,0,0,0⟩)),
      (.ends, (.use ⟨0,0,4,0,0,0,0⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,3,4,0,12,7,7⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,4,0,4,4,4⟩)),
      (.ends, (.use ⟨0,0,2,0,2,2,2⟩)),
      (.ends, (.use ⟨0,0,4,0,4,4,4⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,4,0,4,4,4⟩)),
      (.ends, (.use ⟨0,0,2,0,2,2,2⟩)) ]

def row_0_5 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,5,0,0,0⟩)),
      (.ends, (.use ⟨0,0,5,0,0,0,0⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)),
      (.ends, (.use ⟨0,0,5,0,5,5,5⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,5,0,5,5,5⟩)),
      (.ends, (.use ⟨0,0,5,0,5,5,5⟩)),
      (.ends, (.use ⟨0,0,5,0,5,5,5⟩)),
      (.ends, (.use ⟨0,0,5,0,5,5,5⟩)) ]

def row_0_6 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,6,0,0,0⟩)),
      (.ends, (.use ⟨0,0,6,0,0,0,0⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,3,0,3,3,3⟩)),
      (.ends, (.use ⟨0,0,6,0,6,6,6⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,6,0,6,6,6⟩)),
      (.ends, (.use ⟨0,0,3,0,3,3,3⟩)) ]

def row_0_7 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,7,0,0,0⟩)),
      (.ends, (.use ⟨0,0,7,0,0,0,0⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)),
      (.ends, (.use ⟨0,0,7,0,7,7,7⟩)),
      (.ends, (.use ⟨0,0,7,0,7,7,7⟩)),
      (.ends, (.use ⟨0,0,7,0,7,7,7⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)) ]

def row_0_8 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,8,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,8,0,0,0⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)),
      (.ends, (.use ⟨0,0,2,0,2,2,2⟩)),
      (.ends, (.use ⟨0,0,8,0,8,8,8⟩)),
      (.ends, (.use ⟨0,0,4,0,4,4,4⟩)) ]

def row_0_9 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,9,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,9,0,0,0⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,9,0,9,9,9⟩)),
      (.ends, (.use ⟨0,0,9,0,9,9,9⟩)) ]

def row_0_10 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,10,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,10,0,0,0⟩)),
      (.ends, (.use ⟨0,0,5,10,10,5,5⟩)),
      (.ends, (.use ⟨0,0,10,30,30,10,10⟩)),
      (.ends, (.use ⟨0,0,5,0,5,5,5⟩)) ]

def row_0_11 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,11,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,11,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,22,0,0,0⟩)),
      (.ends, (.use ⟨0,0,11,33,33,11,11⟩)) ]

def row_0_12 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,12,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,12,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,12,0,0,0⟩)) ]

def row_0_13 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,13,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,13,0,0,0⟩)) ]

def row_0_14 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,14,0,0,0⟩)) ]

def row_1_1 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨1,1,1,0,2,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,0,0,0⟩)),
      ((.second 0 1), (.fork (.along 0 0) (.fork (.bridge 0) (.fork (.first 0 0) (.fork (.first 0 1) (.fork (.second 0 0) (.use ⟨2,2,1,0,4,4,0⟩)
        (.use ⟨0,2,1,0,3,2,0⟩))
        (.fork (.second 0 0) (.use ⟨2,2,1,0,4,2,0⟩)
        (.use ⟨0,2,1,0,3,0,0⟩)))
        (.fork (.first 0 1) (.fork (.second 0 0) (.use ⟨2,0,1,0,3,2,0⟩)
        (.use ⟨0,2,1,0,3,1,0⟩))
        (.fork (.second 0 0) (.use ⟨2,2,1,0,4,2,0⟩)
        (.use ⟨0,2,1,0,3,1,0⟩))))
        (.fork (.first 0 0) (.fork (.first 0 1) (.fork (.second 0 0) (.use ⟨2,2,1,0,4,3,0⟩)
        (.use ⟨2,2,1,0,4,2,0⟩))
        (.fork (.second 0 0) (.use ⟨2,0,1,2,4,2,1⟩)
        (.use ⟨0,2,1,0,3,1,1⟩)))
        (.fork (.first 0 1) (.fork (.second 0 0) (.use ⟨2,2,1,0,4,2,0⟩)
        (.use ⟨2,2,1,0,4,2,1⟩))
        (.fork (.second 0 0) (.use ⟨2,2,1,0,4,1,2⟩)
        (.use ⟨2,2,1,0,4,0,2⟩)))))
        (.fork (.bridge 0) (.fork (.first 0 0) (.fork (.first 0 1) (.fork (.second 0 0) (.use ⟨2,2,1,0,4,2,0⟩)
        (.use ⟨0,2,1,0,3,1,0⟩))
        (.fork (.second 0 0) (.use ⟨2,2,1,0,4,1,1⟩)
        (.use ⟨0,2,1,0,3,0,0⟩)))
        (.fork (.first 0 1) (.fork (.second 0 0) (.use ⟨2,0,1,0,3,1,0⟩)
        (.use ⟨0,2,1,0,3,1,1⟩))
        (.fork (.second 0 0) (.use ⟨2,2,1,0,4,1,2⟩)
        (.use ⟨0,2,1,2,4,1,2⟩))))
        (.fork (.first 0 0) (.fork (.first 0 1) (.fork (.second 0 0) (.use ⟨2,2,1,0,4,1,0⟩)
        (.use ⟨2,2,1,0,4,0,1⟩))
        (.fork (.second 0 0) (.use ⟨2,0,1,0,3,0,1⟩)
        (.use ⟨0,2,1,0,3,0,1⟩)))
        (.fork (.first 0 1) (.fork (.second 0 0) (.use ⟨2,2,1,0,4,0,1⟩)
        (.use ⟨2,2,1,0,4,0,2⟩))
        (.fork (.second 0 0) (.use ⟨2,2,1,0,4,0,2⟩)
        (.use ⟨2,2,1,0,4,0,2⟩))))))),
      ((.second 0 1), (.fork (.along 0 0) (.fork (.bridge 0) (.fork (.bridge 1) (.fork (.bridge 2) (.fork (.first 0 0) (.use ⟨3,3,1,3,7,7,0⟩)
        (.use ⟨3,3,1,3,7,6,1⟩))
        (.fork (.first 0 0) (.use ⟨0,0,1,0,1,1,0⟩)
        (.use ⟨0,0,1,0,1,1,0⟩)))
        (.fork (.bridge 2) (.fork (.first 0 0) (.use ⟨0,0,1,0,1,1,0⟩)
        (.use ⟨0,0,1,0,1,1,0⟩))
        (.fork (.first 0 0) (.use ⟨0,0,1,0,1,1,1⟩)
        (.use ⟨0,0,1,0,1,1,1⟩))))
        (.fork (.bridge 1) (.fork (.bridge 2) (.fork (.first 0 0) (.use ⟨0,0,1,0,1,1,0⟩)
        (.use ⟨0,0,1,0,1,1,0⟩))
        (.fork (.first 0 0) (.use ⟨0,0,1,0,1,1,1⟩)
        (.use ⟨0,0,1,0,1,1,1⟩)))
        (.fork (.bridge 2) (.fork (.first 0 0) (.use ⟨0,0,1,0,1,1,1⟩)
        (.use ⟨0,0,1,0,1,1,1⟩))
        (.fork (.first 0 0) (.use ⟨3,3,1,3,7,4,4⟩)
        (.use ⟨3,3,1,0,6,3,3⟩)))))
        (.fork (.bridge 0) (.fork (.bridge 1) (.fork (.bridge 2) (.fork (.first 0 0) (.use ⟨3,3,1,0,6,3,3⟩)
        (.use ⟨3,3,1,0,6,3,3⟩))
        (.fork (.first 0 0) (.use ⟨0,0,1,0,1,1,0⟩)
        (.use ⟨0,0,1,0,1,1,1⟩)))
        (.fork (.bridge 2) (.fork (.first 0 0) (.use ⟨0,0,1,0,1,1,0⟩)
        (.use ⟨0,0,1,0,1,1,1⟩))
        (.fork (.first 0 0) (.use ⟨0,0,1,0,1,1,1⟩)
        (.use ⟨0,0,1,0,1,0,1⟩))))
        (.fork (.bridge 1) (.fork (.bridge 2) (.fork (.first 0 0) (.use ⟨0,0,1,0,1,1,0⟩)
        (.use ⟨0,0,1,0,1,1,1⟩))
        (.fork (.first 0 0) (.use ⟨0,0,1,0,1,1,1⟩)
        (.use ⟨0,0,1,0,1,0,1⟩)))
        (.fork (.bridge 2) (.fork (.first 0 0) (.use ⟨0,0,1,0,1,0,0⟩)
        (.use ⟨0,0,1,0,1,0,1⟩))
        (.fork (.first 0 0) (.use ⟨0,0,1,0,1,1,1⟩)
        (.use ⟨3,3,1,3,7,1,6⟩))))))),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)) ]

def row_1_2 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,1,0,0,1,0,0⟩)),
      (.ends, (.use ⟨0,1,2,0,2,1,1⟩)),
      ((.first 0 1), (.fork .ends (.fork (.bridge 0) (.fork (.bridge 1) (.fork (.first 0 0) (.use ⟨2,1,1,2,5,4,2⟩)
        (.use ⟨2,1,1,0,4,2,2⟩))
        (.fork (.first 0 0) (.use ⟨0,1,1,2,3,2,2⟩)
        (.use ⟨0,1,1,0,2,1,1⟩)))
        (.fork (.bridge 1) (.fork (.first 0 0) (.use ⟨0,1,1,2,3,2,2⟩)
        (.use ⟨0,1,1,0,2,1,1⟩))
        (.fork (.first 0 0) (.use ⟨2,1,1,2,5,2,2⟩)
        (.use ⟨2,1,1,0,4,2,2⟩))))
        (.fork (.bridge 0) (.fork (.bridge 1) (.fork (.first 0 0) (.use ⟨2,1,1,2,5,4,1⟩)
        (.use ⟨2,1,1,0,4,2,2⟩))
        (.fork (.first 0 0) (.use ⟨0,1,1,2,3,2,1⟩)
        (.use ⟨0,1,1,0,2,1,1⟩)))
        (.fork (.bridge 1) (.fork (.first 0 0) (.use ⟨0,1,1,2,3,2,1⟩)
        (.use ⟨0,1,1,0,2,1,1⟩))
        (.fork (.first 0 0) (.use ⟨2,1,1,2,5,2,2⟩)
        (.use ⟨2,1,1,0,4,2,2⟩)))))),
      ((.second 0 1), (.fork (.along 0 0) (.fork (.along 0 1) (.fork (.bridge 0) (.fork (.first 0 1) (.use ⟨6,3,2,0,11,11,5⟩)
        (.use ⟨0,3,2,0,8,5,2⟩))
        (.fork (.first 0 1) (.use ⟨6,3,2,0,11,9,5⟩)
        (.use ⟨0,3,2,0,8,2,2⟩)))
        (.fork (.bridge 0) (.fork (.first 0 1) (.use ⟨0,3,2,0,8,5,2⟩)
        (.use ⟨0,3,2,0,8,3,3⟩))
        (.fork (.first 0 1) (.use ⟨0,3,2,0,8,2,2⟩)
        (.use ⟨0,3,2,0,8,2,2⟩))))
        (.fork (.along 0 1) (.fork (.bridge 0) (.fork (.first 0 1) (.use ⟨0,3,2,0,8,5,2⟩)
        (.use ⟨0,3,2,0,8,2,2⟩))
        (.fork (.first 0 1) (.use ⟨0,3,2,0,8,2,2⟩)
        (.use ⟨0,3,2,0,8,2,2⟩)))
        (.fork (.bridge 0) (.fork (.first 0 1) (.use ⟨0,3,2,0,8,5,5⟩)
        (.use ⟨6,3,2,0,11,5,8⟩))
        (.fork (.first 0 1) (.use ⟨0,3,2,0,8,2,3⟩)
        (.use ⟨0,3,2,0,8,3,5⟩)))))),
      (.ends, (.use ⟨0,2,2,0,6,4,4⟩)),
      (.ends, (.use ⟨0,0,2,0,2,2,2⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,2,0,2,2,2⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,2,0,2,2,2⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,2,0,2,2,2⟩)) ]

def row_1_3 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,1,0,0,1,0,0⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      ((.first 0 1), (.fork (.bridge 0) (.fork (.first 0 0) (.use ⟨6,2,3,6,14,11,5⟩)
        (.use ⟨0,2,3,0,8,5,5⟩))
        (.fork (.first 0 0) (.use ⟨6,2,3,6,14,8,8⟩)
        (.use ⟨6,2,3,0,11,6,6⟩)))),
      (.ends, (.use ⟨3,1,2,3,8,6,6⟩)),
      (.ends, (.use ⟨0,4,3,0,15,7,7⟩)),
      (.ends, (.use ⟨0,5,3,0,18,8,8⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,3,0,3,3,3⟩)),
      (.ends, (.use ⟨0,0,3,0,3,3,3⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,3,0,3,3,3⟩)) ]

def row_1_4 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,4,0,0,0⟩)),
      (.ends, (.use ⟨0,0,4,4,4,4,4⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)),
      (.ends, (.use ⟨0,1,1,0,5,2,2⟩)),
      (.ends, (.use ⟨0,5,4,0,24,9,9⟩)),
      (.ends, (.use ⟨0,0,2,0,2,2,2⟩)),
      (.ends, (.use ⟨0,0,4,0,4,4,4⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,4,0,4,4,4⟩)) ]

def row_1_5 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,5,0,0,0⟩)),
      (.ends, (.use ⟨0,0,5,5,5,5,5⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)),
      (.ends, (.use ⟨0,4,0,0,4,4,4⟩)),
      (.ends, (.use ⟨0,1,1,0,6,2,2⟩)),
      (.ends, (.use ⟨0,6,5,0,35,11,11⟩)),
      (.ends, (.use ⟨0,0,5,0,5,5,5⟩)),
      (.ends, (.use ⟨0,0,5,0,5,5,5⟩)) ]

def row_1_6 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,6,0,0,0⟩)),
      (.ends, (.use ⟨0,0,6,6,6,6,6⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)),
      (.ends, (.use ⟨0,5,0,0,5,5,5⟩)),
      (.ends, (.use ⟨0,0,1,6,7,6,6⟩)),
      (.ends, (.use ⟨0,0,6,42,48,42,42⟩)) ]

def row_1_7 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,7,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,7,0,0,0⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)),
      (.ends, (.use ⟨0,4,0,0,4,4,4⟩)),
      (.ends, (.use ⟨0,5,0,0,5,5,5⟩)),
      (.ends, (.use ⟨0,0,7,42,49,42,42⟩)) ]

def row_1_8 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,8,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,8,0,0,0⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,8,40,48,40,40⟩)) ]

def row_1_9 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,9,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,9,0,0,0⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,4,0,0,4,4,4⟩)) ]

def row_1_10 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,10,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,10,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,10,0,0,0⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)) ]

def row_1_11 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,11,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,11,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,22,0,0,0⟩)) ]

def row_1_12 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,12,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,12,0,0,0⟩)) ]

def row_1_13 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,13,0,0,0⟩)) ]

def row_2_2 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,1,0,2,1,1,1⟩)),
      (.ends, (.use ⟨0,1,2,0,2,1,1⟩)),
      (.ends, (.use ⟨1,1,0,0,2,2,2⟩)),
      (.ends, (.use ⟨3,3,2,0,9,8,8⟩)),
      (.ends, (.use ⟨2,2,1,0,6,5,5⟩)),
      (.ends, (.use ⟨5,5,2,0,15,12,12⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,2,0,2,2,2⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)),
      (.ends, (.use ⟨0,0,2,0,2,2,2⟩)),
      (.ends, (.use ⟨0,0,1,0,1,1,1⟩)) ]

def row_2_3 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,6,0,0,0⟩)),
      (.ends, (.use ⟨0,0,6,6,6,6,6⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)),
      (.ends, (.use ⟨3,2,0,0,6,5,5⟩)),
      (.ends, (.use ⟨0,4,3,0,15,7,7⟩)),
      (.ends, (.use ⟨0,10,6,0,36,16,16⟩)),
      (.ends, (.use ⟨0,2,1,0,7,3,3⟩)),
      (.ends, (.use ⟨0,14,6,0,48,20,20⟩)),
      (.ends, (.use ⟨0,0,3,0,3,3,3⟩)),
      (.ends, (.use ⟨0,0,2,0,2,2,2⟩)) ]

def row_2_4 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,4,0,0,0⟩)),
      (.ends, (.use ⟨0,0,4,4,4,4,4⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)),
      (.ends, (.use ⟨0,1,1,0,5,2,2⟩)),
      (.ends, (.use ⟨0,5,4,0,24,9,9⟩)),
      (.ends, (.use ⟨0,3,2,0,14,5,5⟩)),
      (.ends, (.use ⟨0,0,4,28,32,28,28⟩)),
      (.ends, (.use ⟨0,0,1,8,9,8,8⟩)) ]

def row_2_5 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,10,0,0,0⟩)),
      (.ends, (.use ⟨0,0,10,10,10,10,10⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)),
      (.ends, (.use ⟨0,6,0,0,6,6,6⟩)),
      (.ends, (.use ⟨0,4,0,0,4,4,4⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)),
      (.ends, (.use ⟨0,0,5,30,35,30,30⟩)),
      (.ends, (.use ⟨0,0,10,70,80,70,70⟩)) ]

def row_2_6 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,6,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,6,0,0,0⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)),
      (.ends, (.use ⟨0,5,0,0,5,5,5⟩)),
      (.ends, (.use ⟨0,0,1,6,7,6,6⟩)) ]

def row_2_7 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,14,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,14,0,0,0⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)),
      (.ends, (.use ⟨0,6,0,0,6,6,6⟩)),
      (.ends, (.use ⟨0,4,0,0,4,4,4⟩)),
      (.ends, (.use ⟨0,0,14,70,84,70,70⟩)) ]

def row_2_8 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,8,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,8,0,0,0⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)) ]

def row_2_9 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,18,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,18,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,18,0,0,0⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)) ]

def row_2_10 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,10,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,10,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,10,0,0,0⟩)) ]

def row_2_11 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,22,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,22,0,0,0⟩)) ]

def row_2_12 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,12,0,0,0⟩)) ]

def row_3_3 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,3,0,0,0⟩)),
      (.ends, (.use ⟨0,0,3,3,3,3,3⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)),
      (.ends, (.use ⟨1,1,0,0,3,2,2⟩)),
      (.ends, (.use ⟨4,4,0,0,12,8,8⟩)),
      (.ends, (.use ⟨5,5,0,0,15,10,10⟩)),
      (.ends, (.use ⟨0,2,1,0,7,3,3⟩)),
      (.ends, (.use ⟨0,0,3,21,24,21,21⟩)),
      (.ends, (.use ⟨0,0,3,24,27,24,24⟩)) ]

def row_3_4 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,12,0,0,0⟩)),
      (.ends, (.use ⟨0,0,12,12,12,12,12⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)),
      (.ends, (.use ⟨0,15,12,0,75,60,60⟩)),
      (.ends, (.use ⟨0,0,2,12,14,12,12⟩)),
      (.ends, (.use ⟨0,0,12,84,96,84,84⟩)) ]

def row_3_5 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,15,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,15,0,0,0⟩)),
      (.ends, (.use ⟨0,6,0,0,6,6,6⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)),
      (.ends, (.use ⟨0,12,0,0,12,12,12⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)),
      (.ends, (.use ⟨0,0,5,30,35,30,30⟩)) ]

def row_3_6 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,6,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,6,0,0,0⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)),
      (.ends, (.use ⟨0,0,6,30,36,30,30⟩)) ]

def row_3_7 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,21,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,21,0,0,0⟩)),
      (.ends, (.use ⟨0,6,0,0,6,6,6⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)),
      (.ends, (.use ⟨0,12,0,0,12,12,12⟩)) ]

def row_3_8 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,24,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,24,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,24,0,0,0⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)) ]

def row_3_9 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,9,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,9,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,18,0,0,0⟩)) ]

def row_3_10 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,30,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,30,0,0,0⟩)) ]

def row_3_11 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,33,0,0,0⟩)) ]

def row_4_4 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,4,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,4,0,0,0⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)),
      (.ends, (.use ⟨0,1,0,0,1,1,1⟩)),
      (.ends, (.use ⟨0,5,0,0,5,5,5⟩)),
      (.ends, (.use ⟨0,0,2,12,14,12,12⟩)) ]

def row_4_5 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,20,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,20,0,0,0⟩)),
      (.ends, (.use ⟨0,4,0,0,4,4,4⟩)),
      (.ends, (.use ⟨0,12,0,0,12,12,12⟩)),
      (.ends, (.use ⟨0,4,0,0,4,4,4⟩)),
      (.ends, (.use ⟨0,0,4,20,24,20,20⟩)) ]

def row_4_6 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,12,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,12,0,0,0⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)) ]

def row_4_7 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,28,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,28,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,28,0,0,0⟩)),
      (.ends, (.use ⟨0,12,0,0,12,12,12⟩)) ]

def row_4_8 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,8,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,8,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,8,0,0,0⟩)) ]

def row_4_9 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,36,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,36,0,0,0⟩)) ]

def row_4_10 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,20,0,0,0⟩)) ]

def row_5_5 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,5,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,5,0,0,0⟩)),
      (.ends, (.use ⟨0,2,0,0,2,2,2⟩)),
      (.ends, (.use ⟨0,3,0,0,3,3,3⟩)),
      (.ends, (.use ⟨0,4,0,0,4,4,4⟩)) ]

def row_5_6 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,30,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,30,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,30,0,0,0⟩)),
      (.ends, (.use ⟨0,5,0,0,5,5,5⟩)) ]

def row_5_7 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,35,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,35,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,70,0,0,0⟩)) ]

def row_5_8 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,40,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,40,0,0,0⟩)) ]

def row_5_9 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,45,0,0,0⟩)) ]

def row_6_6 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,6,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,6,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,6,0,0,0⟩)) ]

def row_6_7 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,42,0,0,0⟩)),
      (.ends, (.use ⟨0,0,0,42,0,0,0⟩)) ]

def row_6_8 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,24,0,0,0⟩)) ]

def row_7_7 : List (PairTest × Choice) :=
    [ (.ends, (.use ⟨0,0,0,7,0,0,0⟩)) ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 45000000 in
theorem verifiedWidths : AllWidths := by
  intro a b c ab lim r U I J m
  have h : a ≤ 7 := by omega
  interval_cases a
  · have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 := by omega
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lineProof 0 0 0 row_0_0 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 0 1 0 row_0_1 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 0 2 0 row_0_2 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 0 3 0 row_0_3 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 0 4 0 row_0_4 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 0 5 0 row_0_5 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 0 6 0 row_0_6 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 0 7 0 row_0_7 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 0 8 0 row_0_8 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 0 9 0 row_0_9 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 0 10 0 row_0_10 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 0 11 0 row_0_11 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 0 12 0 row_0_12 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 0 13 0 row_0_13 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 0 14 0 row_0_14 (by decide +kernel) c (Nat.zero_le c) lim m
  · have hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 := by omega
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lineProof 1 1 0 row_1_1 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 1 2 0 row_1_2 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 1 3 0 row_1_3 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 1 4 0 row_1_4 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 1 5 0 row_1_5 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 1 6 0 row_1_6 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 1 7 0 row_1_7 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 1 8 0 row_1_8 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 1 9 0 row_1_9 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 1 10 0 row_1_10 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 1 11 0 row_1_11 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 1 12 0 row_1_12 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 1 13 0 row_1_13 (by decide +kernel) c (Nat.zero_le c) lim m
  · have hb : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 := by omega
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lineProof 2 2 0 row_2_2 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 2 3 0 row_2_3 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 2 4 0 row_2_4 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 2 5 0 row_2_5 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 2 6 0 row_2_6 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 2 7 0 row_2_7 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 2 8 0 row_2_8 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 2 9 0 row_2_9 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 2 10 0 row_2_10 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 2 11 0 row_2_11 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 2 12 0 row_2_12 (by decide +kernel) c (Nat.zero_le c) lim m
  · have hb : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 := by omega
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lineProof 3 3 0 row_3_3 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 3 4 0 row_3_4 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 3 5 0 row_3_5 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 3 6 0 row_3_6 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 3 7 0 row_3_7 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 3 8 0 row_3_8 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 3 9 0 row_3_9 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 3 10 0 row_3_10 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 3 11 0 row_3_11 (by decide +kernel) c (Nat.zero_le c) lim m
  · have hb : b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lineProof 4 4 0 row_4_4 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 4 5 0 row_4_5 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 4 6 0 row_4_6 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 4 7 0 row_4_7 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 4 8 0 row_4_8 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 4 9 0 row_4_9 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 4 10 0 row_4_10 (by decide +kernel) c (Nat.zero_le c) lim m
  · have hb : b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact lineProof 5 5 0 row_5_5 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 5 6 0 row_5_6 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 5 7 0 row_5_7 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 5 8 0 row_5_8 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 5 9 0 row_5_9 (by decide +kernel) c (Nat.zero_le c) lim m
  · have hb : b = 6 ∨ b = 7 ∨ b = 8 := by omega
    rcases hb with rfl | rfl | rfl
    · exact lineProof 6 6 0 row_6_6 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 6 7 0 row_6_7 (by decide +kernel) c (Nat.zero_le c) lim m
    · exact lineProof 6 8 0 row_6_8 (by decide +kernel) c (Nat.zero_le c) lim m
  · have hb : b = 7 := by omega
    subst b
    exact lineProof 7 7 0 row_7_7 (by decide +kernel) c (Nat.zero_le c) lim m

end Bridge

theorem OMA.solution : OMA.R_wp_frankl_conjecture_R3_H1_R1_H1_R1_H1_R1.H2 :=
  reduced (Bridge.finishSingle Bridge.verifiedWidths)
