import OMAReductions.R_wp_frankl_conjecture_R3_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step wp-frankl-conjecture.R3.H1.R1.H1.R1.H1.R1.H1
-- Credit: @qwe75983 with OpenAI Codex
/-!
# Counting omissions on three branches

Write s=m+1, r=s+t. Code a row A by its three joins with the minima
of D. Each entry is the minimum (full), an intermediate element
(partial), or the top. A full entry scores 1, and a partial entry
scores 1/b on a branch with b ≥ 2 intermediate elements, zero otherwise.

If every other coordinate is rare, the two one-sided classes must
score at least 3r + 1 + ∑ (b - 2·[b ≥ 2]) together. We bound the
excess over a per-row threshold by counting distinct partial labels.
A pair of branches is used on a side if some row there has both entries
below the top. Mixed unions make certain labels mutually exclusive.
There are four cases: neither side uses all pairs, or one side uses
all pairs and the other uses one, two or three. No search over family
sizes or ground sets is required.

The statement and reduction tree are due to the upstream contributors,
including @Amaya12138 for this step.
-/

/-! The four classes, coatom counts, and numerical bounds for the four cases. -/

namespace F3
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y : Finset (Set α)} {T A B : Set α}

variable {e f g : Set α} {F N Z C : Finset (Set α)}

def up (D : Finset (Set α)) (A : Set α) := D.filter fun W => A ⊆ W
def mins (D : Finset (Set α)) := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
def supp (D : Finset (Set α)) (T A : Set α) :=
  (mins D).filter fun e => A ∪ e ≠ T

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

theorem wide (ne : (mins D).Nonempty) (ht : ∀ W ∈ D, W ⊆ T)
    (hc : ∀ e ∈ mins D, A ∪ e ∈ D)
    (hex : up D A ∉ D.image (up D)) :
    2 ≤ (supp D T A).card := by
  by_contra! small
  obtain ⟨e, he, only⟩ : ∃ e ∈ mins D, ∀ j ∈ supp D T A, j = e := by
    by_cases hn : (supp D T A).Nonempty
    · obtain ⟨e, he⟩ := hn
      exact ⟨e, (Finset.mem_filter.mp he).1, fun j hj =>
        Finset.card_le_one.mp (show (supp D T A).card ≤ 1 by omega) j hj e he⟩
    · obtain ⟨e, he⟩ := ne
      exact ⟨e, he, fun j hj => (hn ⟨j,hj⟩).elim⟩
  refine hex (Finset.mem_image.mpr ⟨A ∪ e, hc e he, ?_⟩)
  ext W
  simp only [up, Finset.mem_filter, Set.union_subset_iff]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, ?_⟩
  rintro ⟨hW, hA⟩
  refine ⟨hW, hA, ?_⟩
  obtain ⟨j, hj, hjW⟩ := below hW
  by_cases h : A ∪ j = T
  · exact (ht e (Finset.mem_filter.mp he).1).trans (h ▸ Set.union_subset hA hjW)
  · exact only j (Finset.mem_filter.mpr ⟨hj,h⟩) ▸ hjW

theorem manyWide (ne : (mins D).Nonempty) (ht : ∀ W ∈ D, W ⊆ T)
    (hc : ∀ A ∈ X, ∀ e ∈ mins D, A ∪ e ∈ D)
    (hr : ∀ L ∈ X, ∀ M ∈ X, up D M ⊆ up D L → L ⊆ M) :
    X.card ≤ D.card + (X.filter fun A => 2 ≤ (supp D T A).card).card := by
  let U := X.filter fun A => ¬ 2 ≤ (supp D T A).card
  have inj : Set.InjOn (up D) (U : Set (Set α)) := by
    intro A ha B hb h
    have hA := (Finset.mem_filter.mp (show A ∈ U from ha)).1
    have hB := (Finset.mem_filter.mp (show B ∈ U from hb)).1
    exact Set.Subset.antisymm (hr A hA B hB h.symm.subset) (hr B hB A hA h.subset)
  have le : U.card ≤ D.card := by
    rw [← Finset.card_image_of_injOn inj]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := D) (f := up D))
    intro s hs
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hx, hn⟩ := Finset.mem_filter.mp hA
    by_contra ha
    exact hn (wide ne ht (hc A hx) ha)
  have eq := Finset.card_filter_add_card_filter_not (s := X) (fun A => 2 ≤ (supp D T A).card)
  unfold U at le
  omega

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

theorem projection {e f g : Set α} {Z : Finset (Set α)}
    (hmin : ∀ W ∈ D, e ⊆ W ∨ f ⊆ W ∨ g ⊆ W)
    (hr : ∀ L ∈ Z, ∀ M ∈ Z, up D M ⊆ up D L → L ⊆ M)
    (he : ∀ A ∈ Z, A ⊆ e) (hf : ∀ A ∈ Z, A ⊆ f) :
    Set.InjOn (fun A => A ∪ g) (Z : Set (Set α)) := by
  have mono : ∀ L ∈ Z, ∀ M ∈ Z, L ∪ g = M ∪ g → L ⊆ M := by
    intro L hL M hM eq
    apply hr L hL M hM
    intro W hW
    obtain ⟨hD,hMW⟩ := Finset.mem_filter.mp hW
    refine Finset.mem_filter.mpr ⟨hD,?_⟩
    rcases hmin W hD with a|b|c
    · exact (he L hL).trans a
    · exact (hf L hL).trans b
    · have h : L ∪ g ⊆ W := eq.symm ▸ Set.union_subset hMW c
      exact Set.subset_union_left.trans h
  intro L hL M hM eq
  exact Set.Subset.antisymm (mono L hL M hM eq) (mono M hM L hL eq.symm)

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

theorem smallMiddle {K : Set α}
    (ht : T ∈ D)
    (hp : ∀ a ∈ mins D, ∀ b ∈ mins D, a ≠ b → ∀ R ∈ D, R ⊆ a ∪ b)
    (hn : ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z))
    (hg : g ∈ mins D) (hK : K ∈ mids D T g) :
    ∀ W ∈ D, W ⊆ K → W = g ∨ W = K := by
  obtain ⟨hk,hgk,hkt⟩ := Finset.mem_filter.mp hK
  intro W hW hwk
  obtain ⟨a,ha,haw⟩ := below hW
  have h : a = g := by
    by_contra h
    exact hkt.2 ((hp a ha g hg h T ht).trans (Set.union_subset (haw.trans hwk) hgk.1))
  subst a
  by_contra! bad
  exact hn ⟨g,(Finset.mem_filter.mp hg).1,W,hW,K,hk,T,ht,
    ⟨haw,fun h => bad.1 (Set.Subset.antisymm h haw)⟩,
    ⟨hwk,fun h => bad.2 (Set.Subset.antisymm hwk h)⟩,hkt⟩

theorem middleCost {K : Set α} {q : ℕ}
    (ht : T ∈ D) (hmax : ∀ W ∈ D, W ⊆ T)
    (hp : ∀ a ∈ mins D, ∀ b ∈ mins D, a ≠ b → ∀ R ∈ D, R ⊆ a ∪ b)
    (hn : ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z))
    (hg : g ∈ mins D) (hK : K ∈ mids D T g)
    (hjoin : ∀ A ∈ F, ∀ W ∈ D, A ∪ W ∈ D)
    (hsize : F.card + 1 = 2*q)
    (hrare : ∀ z ∈ T, z ∉ K → (F.filter fun W => z ∈ W).card < q) :
    q ≤ (petals (F \ D) g K).card + (slice (F \ D) g).card + 2 := by
  obtain ⟨hk,hgk,hkt⟩ := Finset.mem_filter.mp hK
  obtain ⟨z,hz,hzk⟩ := Set.exists_of_ssubset hkt
  have co : ∀ V ∈ D, K ⊂ V → z ∈ V := by
    intro V hV hkv
    by_contra h
    have hvt : V ⊂ T := ⟨hmax V hV, fun hh => h (hh hz)⟩
    exact hn ⟨g,(Finset.mem_filter.mp hg).1,K,hk,V,hV,T,ht,hgk,hkv,hvt⟩
  have sub : (F.filter fun A => z ∉ A) ⊆ insert g (insert K (slice (F \ D) K)) := by
    intro A hA
    obtain ⟨ha,hza⟩ := Finset.mem_filter.mp hA
    have hak := privateSubset co (hjoin A ha K hk) hza hzk
    by_cases hd : A ∈ D
    · rcases smallMiddle ht hp hn hg hK A hd hak with eq|eq <;> simp [eq]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,hd⟩,hak⟩))
  have hs : slice (F \ D) g ⊆ slice (F \ D) K := by
    intro A ha
    obtain ⟨ha,hag⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha,hag.trans hgk.1⟩
  have t := Finset.card_sdiff_add_card_eq_card hs
  have a := Finset.card_le_card sub
  have b := Finset.card_insert_le g (insert K (slice (F \ D) K))
  have c := Finset.card_insert_le K (slice (F \ D) K)
  have r := hrare z hz hzk
  have h := Finset.card_filter_add_card_filter_not (s:=F) (fun A => z ∈ A)
  unfold petals
  omega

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

theorem crossForbidden {K L : Set α}
    (ht : T ∈ D)
    (hp : ∀ a ∈ mins D, ∀ b ∈ mins D, a ≠ b → ∀ R ∈ D, R ⊆ a ∪ b)
    (he : e ∈ mins D) (hf : f ∈ mins D) (hef : e ≠ f)
    (hek : e ⊆ K) (hfl : f ⊆ L) (hkt : K ⊂ T) (hlt : L ⊂ T)
    (hAB : A ∪ B ∈ D) (hak : A ⊆ K) (hal : A ⊆ L) (hbk : B ⊆ K) (hbl : B ⊆ L) :
    False := by
  obtain ⟨g,hg,hgAB⟩ := below hAB
  by_cases h : e = g
  · have hel : e ⊆ L := h.symm ▸ hgAB.trans (Set.union_subset hal hbl)
    exact hlt.2 ((hp e he f hf hef T ht).trans (Set.union_subset hel hfl))
  · exact hkt.2 ((hp e he g hg h T ht).trans
      (Set.union_subset hek (hgAB.trans (Set.union_subset hak hbk))))

theorem shapeSize (ht : T ∈ D) (hmax : ∀ W ∈ D, W ⊆ T)
    (hp : ∀ a ∈ mins D, ∀ b ∈ mins D, a ≠ b → ∀ R ∈ D, R ⊆ a ∪ b)
    (he : e ∈ mins D) (hf : f ∈ mins D) (hg : g ∈ mins D)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (hmin : ∀ W ∈ D, e ⊆ W ∨ f ⊆ W ∨ g ⊆ W) :
    D.card = (mids D T e).card + (mids D T f).card + (mids D T g).card + 4 := by
  let arm := fun L : Set α => insert L (mids D T L)
  have sub : ∀ L ∈ mins D, ∀ V ∈ arm L, V ∈ D ∧ L ⊆ V ∧ V ⊂ T := by
    intro L hl V hv
    rcases Finset.mem_insert.mp hv with rfl | hm
    · have hld := (Finset.mem_filter.mp hl).1
      refine ⟨hld,Set.Subset.rfl,hmax _ hld,?_⟩
      intro htl
      have eq := (Finset.mem_filter.mp hl).2
      have eqe := eq e (Finset.mem_filter.mp he).1 ((hmax _ (Finset.mem_filter.mp he).1).trans htl)
      have eqf := eq f (Finset.mem_filter.mp hf).1 ((hmax _ (Finset.mem_filter.mp hf).1).trans htl)
      exact hef (eqe.trans eqf.symm)
    · obtain ⟨hd,hlv,hvt⟩ := Finset.mem_filter.mp hm
      exact ⟨hd,hlv.1,hvt⟩
  have dis : ∀ L ∈ mins D, ∀ M ∈ mins D, L ≠ M → Disjoint (arm L) (arm M) := by
    intro L hl M hm h
    refine Finset.disjoint_left.mpr ?_
    intro V hvl hvm
    exact (sub L hl V hvl).2.2.2 ((hp L hl M hm h T ht).trans
      (Set.union_subset (sub L hl V hvl).2.1 (sub M hm V hvm).2.1))
  have card : ∀ L, (arm L).card = (mids D T L).card + 1 := by
    intro L
    exact Finset.card_insert_of_notMem (by simp [mids])
  have decomp : D.erase T = arm e ∪ arm f ∪ arm g := by
    ext V
    simp only [Finset.mem_erase,Finset.mem_union]
    constructor
    · rintro ⟨hne,hv⟩
      have hvt : V ⊂ T := ⟨hmax V hv,fun h => hne (Set.Subset.antisymm (hmax V hv) h)⟩
      have put : ∀ L, L ⊆ V → V ∈ arm L := by
        intro L hlv
        by_cases h : V ⊆ L
        · exact Finset.mem_insert.mpr (.inl (Set.Subset.antisymm h hlv))
        · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨hv,⟨hlv,h⟩,hvt⟩))
      rcases hmin V hv with a|b|c
      · exact .inl (.inl (put e a))
      · exact .inl (.inr (put f b))
      · exact .inr (put g c)
    · have get : ∀ L ∈ mins D, V ∈ arm L → V ≠ T ∧ V ∈ D := by
        intro L hl hv
        have h := sub L hl V hv
        exact ⟨h.2.2.ne,h.1⟩
      rintro ((a|b)|c)
      · exact get e he a
      · exact get f hf b
      · exact get g hg c
  have h := Finset.card_erase_add_one ht
  rw [decomp,Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨dis e he g hg heg,dis f hf g hg hfg⟩),
    Finset.card_union_of_disjoint (dis e he f hf hef),card,card,card] at h
  omega

def mark (D : Finset (Set α)) (T g A : Set α) : ℕ :=
  ((mids D T g).filter fun K => A ⊆ K).card

theorem markSpec {K : Set α}
    (ht : T ∈ D)
    (hp : ∀ a ∈ mins D, ∀ b ∈ mins D, a ≠ b → ∀ R ∈ D, R ⊆ a ∪ b)
    (hn : ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z))
    (hg : g ∈ mins D) (hK : K ∈ mids D T g)
    (hA : A ∪ g ∈ D) :
    A ⊆ K ↔ A ∪ g = g ∨ A ∪ g = K := by
  have hgk := (Finset.mem_filter.mp hK).2.1.1
  constructor
  · exact fun h => smallMiddle ht hp hn hg hK _ hA (Set.union_subset h hgk)
  · intro h
    have ha : A ⊆ A ∪ g := Set.subset_union_left
    apply ha.trans
    rcases h with h | h
    · rw [h]; exact hgk
    · rw [h]

theorem markLower {q : ℕ}
    (ht : T ∈ D) (hmax : ∀ W ∈ D, W ⊆ T)
    (hp : ∀ a ∈ mins D, ∀ b ∈ mins D, a ≠ b → ∀ R ∈ D, R ⊆ a ∪ b)
    (hn : ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z))
    (hjoin : ∀ A ∈ F, ∀ W ∈ D, A ∪ W ∈ D)
    (hg : g ∈ mins D)
    (hsize : F.card + 1 = 2*q)
    (hrare : ∀ K ∈ mids D T g, ∀ z ∈ T, z ∉ K → (F.filter fun W => z ∈ W).card < q) :
    (mids D T g).card * q ≤ (∑ A ∈ F \ D, mark D T g A) + (mids D T g).card * 2 := by
  let B := mids D T g
  let Z := F \ D
  have swap : (∑ A ∈ Z, mark D T g A) = ∑ K ∈ B, (slice Z K).card := by
    change (∑ A ∈ Z, (B.filter fun K => A ⊆ K).card) = ∑ K ∈ B, (Z.filter fun A => A ⊆ K).card
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have costs : ∑ _K ∈ B, q ≤ ∑ K ∈ B, ((slice Z K).card + 2) := by
    apply Finset.sum_le_sum
    intro K hK
    have sub : slice Z g ⊆ slice Z K := by
      intro A h
      obtain ⟨a,b⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨a,b.trans (Finset.mem_filter.mp hK).2.1.1⟩
    have u := middleCost ht hmax hp hn hg hK hjoin hsize (hrare K hK)
    unfold petals at u
    rw [Finset.card_sdiff_add_card_eq_card sub] at u
    exact u
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at costs
  rw [swap]
  exact costs

def hit (n : ℕ) : ℚ := if 2 ≤ n then 1 else 0
def pw (n : ℕ) : ℚ := if 2 ≤ n then 1 / (n : ℚ) else 0
def remW (n : ℕ) : ℚ := hit n - pw n
def twoCap (a b : ℕ) : ℚ := max 1 (remW a + remW b)
def extra (n : ℕ) : ℚ := (n : ℚ) - 2 * hit n
def margin (a b c : ℕ) := 1 + extra a + extra b + extra c
def excess3 (a b c : ℕ) : ℚ :=
  (a : ℚ)*b*c * max 0 (pw a + pw b + pw c - 1)

theorem hitBounds (n : ℕ) : 0 ≤ hit n ∧ hit n ≤ 1 ∧ 2 * hit n ≤ n := by
  unfold hit
  split
  · rename_i h
    norm_num
    exact h
  · simp

theorem pwBounds (n : ℕ) :
    0 ≤ pw n ∧ pw n ≤ 1/2 ∧ n * pw n = hit n ∧
    hit n ≤ 2 * remW n ∧ 0 ≤ remW n ∧ remW n < 1 := by
  by_cases h : 2 ≤ n
  · have p : (2 : ℚ) ≤ n := by exact_mod_cast h
    have hp : (0 : ℚ) < n := by linarith
    have u : (1 : ℚ) / n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) p
    have v : (0 : ℚ) < 1 / n := by positivity
    have e : (n : ℚ) * (1 / n) = 1 := by field_simp
    simp only [remW, pw, hit, if_pos h]
    exact ⟨v.le,u,e,by linarith,by linarith,by linarith⟩
  · norm_num [remW,pw,hit,h]

theorem spare (n : ℕ) : 0 ≤ extra n ∧ (extra n < 1 → n = 0 ∨ n = 2) := by
  refine ⟨sub_nonneg.mpr (hitBounds n).2.2,?_⟩
  have h := (hitBounds n).2.1
  unfold extra
  intro sm
  have nn : n < 3 := by exact_mod_cast (show (n : ℚ) < 3 by linarith)
  interval_cases n <;> norm_num [hit] at *

theorem needBudget {s r nx ny nn : ℚ} {a b c : ℕ}
    (size : s = 5 + a + b + c)
    (low : 3 * (s+r) ≤ nx+ny+nn + 3 + hit a + hit b + hit c)
    (nHigh : nn ≤ 2*s + 1 + hit a + hit b + hit c) :
    3*r + margin a b c ≤ nx + ny := by
  unfold margin extra
  linarith

theorem noTriBudget {a b c : ℕ} {r : ℚ}
    (hr : 5 + (a : ℚ) + b + c ≤ r) :
    2*r + 3 + 2*(hit a + hit b + hit c) < 3*r + margin a b c := by
  unfold margin extra
  linarith [(hitBounds a).2.2,(hitBounds b).2.2,(hitBounds c).2.2]

theorem oneMixedBudget {a b c : ℕ} {r v : ℚ}
    (high : v ≤ 3*r + twoCap b c)
    (strict : (a = 0 ∨ a = 2) → (b = 0 ∨ b = 2) → (c = 0 ∨ c = 2) →
      v < 3*r + twoCap b c) : v < 3*r + margin a b c := by
  obtain ⟨ha,sa⟩ := spare a
  obtain ⟨hb,sb⟩ := spare b
  obtain ⟨hc,sc⟩ := spare c
  by_cases h : extra a + extra b + extra c < 1
  · have A := sa (by linarith)
    have B := sb (by linarith)
    have C := sc (by linarith)
    have hh := strict A B C
    have he : twoCap b c = 1 := by
      rcases B with rfl|rfl <;> rcases C with rfl|rfl <;> norm_num [twoCap, remW, hit, pw]
    unfold margin
    linarith
  · have h2 : twoCap b c < 2 := by
      unfold twoCap
      exact max_lt (by norm_num) (by linarith [(pwBounds b).2.2.2.2.2,(pwBounds c).2.2.2.2.2])
    unfold margin
    linarith

theorem remWing (n : ℕ) : remW n + remW n ^ 2 ≤ 3/4 * hit n + 1/2 * extra n := by
  by_cases h : n ≤ 4
  · interval_cases n <;> norm_num [remW,hit,pw,extra]
  have h5 : (5 : ℚ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
  obtain ⟨a,b⟩ := (pwBounds n).2.2.2.2
  have d := mul_le_mul_of_nonneg_left b.le a
  unfold extra
  nlinarith [(hitBounds n).2.1]

theorem remCenter (n : ℕ) :
    ((n-1 : ℕ) : ℚ)/2 + 7*remW n ≤ 3/2 * n + 7/6 := by
  by_cases h : n ≤ 5
  · interval_cases n <;> norm_num [remW,hit,pw]
  have g : (6 : ℚ) ≤ n := by exact_mod_cast (show 6 ≤ n by omega)
  have k : ((n-1 : ℕ) : ℚ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  linarith [(pwBounds n).2.2.2.2.2]

theorem twoMixedBudget {a b c : ℕ} {r : ℚ}
    (hr : 5 + (a : ℚ) + b + c ≤ r) :
    (3/2*r + 1/2 + ((a-1 : ℕ) : ℚ)/2 + remW a +
      2*remW b*remW c + 2*remW a*(hit b+hit c)) +
    (r + 2*remW a + remW b + remW c) < 3*r + margin a b c := by
  have h := (pwBounds a).2.2.2.1
  have A := (hitBounds a).2.1
  have B := (hitBounds b).2.1
  have C := (hitBounds c).2.1
  have h₂ : 2 * remW a * (hit b + hit c) ≤ hit b + hit c + 4*remW a - 2*hit a := by
    have hh := mul_le_mul_of_nonneg_left (show hit b + hit c ≤ 2 by linarith)
      (sub_nonneg.mpr h)
    have k := mul_le_mul_of_nonneg_right A (add_nonneg (hitBounds b).1 (hitBounds c).1)
    nlinarith
  have j := remWing b
  have k := remWing c
  have b₀ := (spare b).1
  have c₀ := (spare c).1
  unfold margin extra at *
  linarith [remCenter a,sq_nonneg (remW b-remW c)]

def pad (n : ℕ) : ℚ := max 2 n

theorem padFacts (n : ℕ) : 2 ≤ pad n ∧
    pad n ≤ n + 2 - 2 * hit n ∧ remW n ≤ 1 - 1 / pad n := by
  by_cases h : 2 ≤ n
  · have k : (2 : ℚ) ≤ n := by exact_mod_cast h
    simp only [pad, max_eq_right k,remW, hit, pw, if_pos h]
    exact ⟨k,by linarith,le_rfl⟩
  · have k : (n : ℚ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by omega)
    norm_num [pad,max_eq_left k,remW,hit,pw,h]

theorem reciprocalBound {x y : ℚ} (hx : 2 ≤ x) (hy : 2 ≤ y) : 2 ≤ x/y + y/x := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  field_simp
  nlinarith [sq_nonneg (x-y)]

theorem orderedCap (a b c : ℕ) :
    (max 1 (a:ℚ)) * twoCap b c ≤
      2*pad a - pad a / pad b - pad a / pad c := by
  have x := padFacts b
  have y := padFacts c
  have h : twoCap b c ≤ 2 - 1/pad b - 1/pad c := by
    apply max_le
    · linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 2) x.1,
        one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 2) y.1]
    · linarith [x.2.2,y.2.2]
  have u : max 1 (a:ℚ) ≤ pad a := max_le_max (by norm_num) le_rfl
  have v : 0 ≤ twoCap b c := le_trans (by norm_num : (0:ℚ) ≤ 1) (le_max_left _ _)
  have w := mul_le_mul u h v (by linarith [(padFacts a).1])
  refine le_trans w ?_
  exact le_of_eq (by ring)

theorem tripleBound (a b c : ℕ) :
    excess3 a b c ≤ 4 ∧ (0 < excess3 a b c → hit a + hit b + hit c = 3) := by
  have u := (pwBounds a).2.1
  have v := (pwBounds b).2.1
  have w := (pwBounds c).2.1
  by_cases h : pw a + pw b + pw c ≤ 1
  · have h0 : excess3 a b c = 0 := by
      unfold excess3
      rw [max_eq_left (by linarith),mul_zero]
    norm_num [h0]
  have wide : ∀ n, 0 < pw n → 2 ≤ n := by
    intro n hn
    by_contra hh
    simp [pw,hh] at hn
  have ha := wide a (by linarith)
  have hb := wide b (by linarith)
  have hc := wide c (by linarith)
  have aa := show (2 : ℚ) ≤ a by exact_mod_cast ha
  have bb := show (2 : ℚ) ≤ b by exact_mod_cast hb
  have cc := show (2 : ℚ) ≤ c by exact_mod_cast hc
  refine ⟨?_,fun _ => by norm_num [hit,ha,hb,hc]⟩
  unfold excess3
  rw [max_eq_right (by linarith)]
  have e : (a : ℚ)*b*c*(pw a + pw b + pw c - 1) =
      b*(c:ℚ) + a*(c:ℚ) + a*(b:ℚ) - a*b*(c:ℚ) := by
    have ap : (0 : ℚ) < a := by linarith
    have bp : (0 : ℚ) < b := by linarith
    have cp : (0 : ℚ) < c := by linarith
    simp only [pw,if_pos ha,if_pos hb,if_pos hc]
    field_simp
  rw [e]
  have step : (b:ℚ) + c ≤ (b:ℚ)*c := by
    nlinarith [mul_nonneg (sub_nonneg.mpr bb) (sub_nonneg.mpr cc)]
  nlinarith [mul_nonneg (sub_nonneg.mpr aa) (sub_nonneg.mpr step),
    mul_nonneg (sub_nonneg.mpr bb) (sub_nonneg.mpr cc)]

theorem allMixedBudget {a b c : ℕ} {r : ℚ} (nonempty : 1 ≤ a+b+c)
    (hr : 5 + (a : ℚ) + b + c ≤ r) :
    2*r + max 1 (a:ℚ)*twoCap b c + max 1 (b:ℚ)*twoCap a c +
        max 1 (c:ℚ)*twoCap a b + excess3 a b c < 3*r + margin a b c := by
  obtain ⟨aa,ax,_⟩ := padFacts a
  obtain ⟨bb,bx,_⟩ := padFacts b
  obtain ⟨cc,cx,_⟩ := padFacts c
  have reach : pad a + pad b + pad c + excess3 a b c/2 <
      (a:ℚ)+b+c+6 - (hit a + hit b + hit c) := by
    obtain ⟨ec,et⟩ := tripleBound a b c
    by_cases h : 0 < excess3 a b c
    · linarith [et h]
    by_cases w : 0 < hit a + hit b + hit c
    · linarith
    have small : ∀ n, hit n ≤ 0 → n ≤ 1 := by
      intro n hn
      by_contra! ha
      norm_num [hit,show 2 ≤ n by omega] at hn
    have e : pad a = 2 := max_eq_left (by
      exact_mod_cast (show a ≤ 2 by have := small a (by linarith [(hitBounds b).1,(hitBounds c).1]); omega))
    have f : pad b = 2 := max_eq_left (by
      exact_mod_cast (show b ≤ 2 by have := small b (by linarith [(hitBounds a).1,(hitBounds c).1]); omega))
    have g : pad c = 2 := max_eq_left (by
      exact_mod_cast (show c ≤ 2 by have := small c (by linarith [(hitBounds a).1,(hitBounds b).1]); omega))
    have z : (1 : ℚ) ≤ a+(b:ℚ)+c := by exact_mod_cast nonempty
    linarith
  unfold margin extra
  linarith [orderedCap a b c, orderedCap b a c, orderedCap c a b,
    reciprocalBound aa bb, reciprocalBound aa cc, reciprocalBound bb cc]

theorem remW_eq (n : ℕ) : ((n-1 : ℕ) : ℚ) * pw n = remW n := by
  by_cases hn : 2 ≤ n
  · rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,sub_mul,one_mul,(pwBounds n).2.2.1]
    rfl
  · simp [remW,hit,pw,hn]

theorem mixedCap {a b p q u v : ℕ}
    (hp : p ≤ b-1) (hq : q ≤ b-1) (hu : u ≤ a-1) (hv : v ≤ a-1)
    (h₁ : p+q ≤ b) (h₂ : u+v ≤ a)
    (h₃ : p = 0 ∨ v = 0) (h₄ : q = 0 ∨ u = 0) :
    ((p:ℚ)+q)*pw b + ((u:ℚ)+v)*pw a ≤ twoCap a b := by
  have coord : ∀ x y n : ℕ, x+y ≤ n → ((x:ℚ)+y)*pw n ≤ 1 := by
    intro x y n h
    have h' := show (x:ℚ)+y ≤ n by exact_mod_cast h
    exact (mul_le_mul_of_nonneg_right h' (pwBounds n).1).trans
      (by rw [(pwBounds n).2.2.1];exact (hitBounds n).2.1)
  have single : ∀ x n : ℕ, x ≤ n-1 → (x:ℚ)*pw n ≤ remW n := by
    intro x n h
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (pwBounds n).1).trans
      (remW_eq n).le
  have z : 1 ≤ twoCap a b := le_max_left _ _
  have t : remW a + remW b ≤ twoCap a b := le_max_right _ _
  rcases h₃ with rfl|rfl <;> rcases h₄ with rfl|rfl
  · simpa using (coord _ _ _ h₂).trans z
  · simp only [Nat.cast_zero,zero_add]
    exact (add_le_add (single _ _ hq) (single _ _ hv)).trans ((add_comm _ _).le.trans t)
  · simp only [Nat.cast_zero,add_zero]
    exact (add_le_add (single _ _ hp) (single _ _ hu)).trans ((add_comm _ _).le.trans t)
  · simpa using (coord _ _ _ h₁).trans z

theorem oneMixedShort {a b c r : ℕ}
    (hr : 5 + a + b + c ≤ r)
    (hb : b = 0 ∨ b = 2) (hc : c = 0 ∨ c = 2) :
    3 + (b-1) + (c-1) + (b*c-1) < r := by
  rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> omega

theorem halfCost (b c : ℕ) :
    (b:ℚ)*c * max 0 (pw b + pw c - 1/2) ≤ 2 * hit b * hit c := by
  by_cases hb : 2 ≤ b
  · by_cases hc : 2 ≤ c
    · have bx := show (2:ℚ) ≤ b by exact_mod_cast hb
      have cx := show (2:ℚ) ≤ c by exact_mod_cast hc
      rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ (b:ℚ)*c)]
      apply max_le
      · rw [mul_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (hitBounds b).1) (hitBounds c).1
      have u := (pwBounds b).2.2.1
      have v := (pwBounds c).2.2.1
      simp only [hit,if_pos hb,if_pos hc] at u v ⊢
      linarith [congrArg (fun z : ℚ => z*c) u,congrArg (fun z : ℚ => z*b) v,
        mul_nonneg (sub_nonneg.mpr bx) (sub_nonneg.mpr cx)]
    · have h := (pwBounds b).2.1
      simp only [show pw c = 0 by simp [pw,hc],show hit c = 0 by simp [hit,hc],add_zero,
        max_eq_left (sub_nonpos.mpr h),mul_zero,le_refl]
  · have h := (pwBounds c).2.1
    simp only [show pw b = 0 by simp [pw,hb],show hit b = 0 by simp [hit,hb],zero_add,
      max_eq_left (sub_nonpos.mpr h),mul_zero,zero_mul,le_refl]

def uses (Z : Finset (Set α)) (T e f : Set α) : Prop :=
  ∃ A ∈ Z, A ∪ e ≠ T ∧ A ∪ f ≠ T

def labels (D Z : Finset (Set α)) (T e f : Set α) :=
  (mids D T f).filter fun K => ∃ A ∈ Z, A ⊆ e ∧ A ∪ f = K

theorem labelsAll (D Z : Finset (Set α)) (T e f : Set α) :
    labels D Z T e f ⊆ mids D T f := Finset.filter_subset _ _

theorem labelBlock
    (ht : T ∈ D) (hmax : ∀ W ∈ D, W ⊆ T)
    (hp : ∀ a ∈ mins D, ∀ b ∈ mins D, a ≠ b → ∀ R ∈ D, R ⊆ a ∪ b)
    (he : e ∈ mins D) (hf : f ∈ mins D) (hef : e ≠ f)
    (hxy : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D)
    (hy : ∀ B ∈ Y, ∀ W ∈ D, B ∪ W ∈ D)
    (huse : uses Y T e f) :
    (labels D X T e f).card ≤ (mids D T f).card - 1 := by
  by_cases ne : (mids D T f).Nonempty
  · obtain ⟨B,hB,hbe,hbf⟩ := huse
    have u := hy B hB e (Finset.mem_filter.mp he).1
    have v := hy B hB f (Finset.mem_filter.mp hf).1
    obtain ⟨L,hL,hBL⟩ : ∃ L ∈ mids D T f, B ⊆ L := by
      by_cases h : B ∪ f ⊆ f
      · obtain ⟨L,hL⟩ := ne
        exact ⟨L,hL,Set.subset_union_left.trans (h.trans (Finset.mem_filter.mp hL).2.1.1)⟩
      · exact ⟨B ∪ f,Finset.mem_filter.mpr ⟨v,⟨Set.subset_union_right,h⟩,
          ⟨hmax _ v,fun t => hbf (Set.Subset.antisymm (hmax _ v) t)⟩⟩,Set.subset_union_left⟩
    have hsub : labels D X T e f ⊆ (mids D T f).erase L := by
      intro J hJ
      obtain ⟨hjm,A,hA,ha,eq⟩ := Finset.mem_filter.mp hJ
      refine Finset.mem_erase.mpr ⟨?_,hjm⟩
      rintro rfl
      have al : A ⊆ J := eq ▸ (show A ⊆ A ∪ f from Set.subset_union_left)
      exact crossForbidden ht hp he hf hef Set.subset_union_right
        (Finset.mem_filter.mp hjm).2.1.1
        ⟨hmax _ u,fun t => hbe (Set.Subset.antisymm (hmax _ u) t)⟩
        (Finset.mem_filter.mp hjm).2.2 (hxy A hA B hB) (ha.trans Set.subset_union_right)
        al Set.subset_union_left hBL
    have z := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hL] at z
    exact z
  · have le := Finset.card_le_card (labelsAll D X T e f)
    rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty] at le ⊢
    exact le

theorem labelSplit
    (ht : T ∈ D) (het : e ⊂ T)
    (hp : ∀ a ∈ mins D, ∀ b ∈ mins D, a ≠ b → ∀ R ∈ D, R ⊆ a ∪ b)
    (he : e ∈ mins D) (hf : f ∈ mins D) (hef : e ≠ f)
    (hxy : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D) :
    (labels D X T e f).card + (labels D Y T e f).card ≤ (mids D T f).card := by
  have hd : Disjoint (labels D X T e f) (labels D Y T e f) := by
    refine Finset.disjoint_left.mpr ?_
    intro K hx hy
    obtain ⟨hK,A,hA,ae,af⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,B,hB,be,bf⟩ := Finset.mem_filter.mp hy
    obtain ⟨_,hfk,hkt⟩ := Finset.mem_filter.mp hK
    exact crossForbidden ht hp he hf hef Set.Subset.rfl hfk.1 het hkt (hxy A hA B hB) ae
      (af ▸ (show A ⊆ A ∪ f from Set.subset_union_left)) be
      (bf ▸ (show B ⊆ B ∪ f from Set.subset_union_left))
  rw [← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset (labelsAll _ _ _ _ _) (labelsAll _ _ _ _ _))

theorem labelReverse
    (ht : T ∈ D)
    (hp : ∀ a ∈ mins D, ∀ b ∈ mins D, a ≠ b → ∀ R ∈ D, R ⊆ a ∪ b)
    (he : e ∈ mins D) (hf : f ∈ mins D) (hef : e ≠ f)
    (hxy : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D) :
    (labels D X T e f).card = 0 ∨ (labels D Y T f e).card = 0 := by
  by_contra! h
  obtain ⟨J,hJ⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h.1)
  obtain ⟨K,hK⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h.2)
  obtain ⟨hj,A,hA,ae,af⟩ := Finset.mem_filter.mp hJ
  obtain ⟨hk,B,hB,bf,be⟩ := Finset.mem_filter.mp hK
  obtain ⟨_,hfj,hjt⟩ := Finset.mem_filter.mp hj
  obtain ⟨_,hek,hkt⟩ := Finset.mem_filter.mp hk
  exact crossForbidden ht hp he hf hef hek.1 hfj.1 hkt hjt (hxy A hA B hB)
    (ae.trans hek.1) (af ▸ (show A ⊆ A ∪ f from Set.subset_union_left))
    (be ▸ (show B ⊆ B ∪ e from Set.subset_union_left)) (bf.trans hfj.1)

theorem usesSwap (h : uses X T e f) : uses X T f e := by
  obtain ⟨A,ha,he,hf⟩ := h
  exact ⟨A,ha,hf,he⟩

theorem chargedPair
    (ht : T ∈ D) (hmax : ∀ W ∈ D, W ⊆ T)
    (hp : ∀ a ∈ mins D, ∀ b ∈ mins D, a ≠ b → ∀ R ∈ D, R ⊆ a ∪ b)
    (he : e ∈ mins D) (hf : f ∈ mins D) (hef : e ≠ f)
    (het : e ⊂ T) (hft : f ⊂ T)
    (hxy : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D)
    (hx : ∀ A ∈ X, ∀ W ∈ D, A ∪ W ∈ D)
    (hy : ∀ B ∈ Y, ∀ W ∈ D, B ∪ W ∈ D)
    (ux : uses X T e f) (uy : uses Y T e f) :
    (((labels D X T e f).card : ℚ) + (labels D Y T e f).card) * pw (mids D T f).card +
    (((labels D X T f e).card : ℚ) + (labels D Y T f e).card) * pw (mids D T e).card ≤
    twoCap (mids D T e).card (mids D T f).card := by
  have hyx : ∀ B ∈ Y, ∀ A ∈ X, B ∪ A ∈ D :=
    fun B hb A ha => Set.union_comm A B ▸ hxy A ha B hb
  exact mixedCap (labelBlock ht hmax hp he hf hef hxy hy uy)
    (labelBlock ht hmax hp he hf hef hyx hx ux)
    (labelBlock ht hmax hp hf he hef.symm hxy hy (usesSwap uy))
    (labelBlock ht hmax hp hf he hef.symm hyx hx (usesSwap ux))
    (labelSplit ht het hp he hf hef hxy)
    (labelSplit ht hft hp hf he hef.symm hxy)
    (labelReverse ht hp he hf hef hxy)
    (labelReverse ht hp he hf hef hyx)

def ppPairs (D Z : Finset (Set α)) (T e f : Set α) :=
  (mids D T e ×ˢ mids D T f).filter fun h => ∃ B ∈ Z, B ∪ e = h.1 ∧ B ∪ f = h.2

theorem extendArm (ht : ∀ W ∈ D, W ⊆ T)
    (h : A ∪ e ∈ D) (hn : A ∪ e ≠ T) (hk : (mids D T e).Nonempty) :
    ∃ V ∈ mids D T e, A ⊆ V := by
  by_cases q : A ∪ e ⊆ e
  · obtain ⟨V,hV⟩ := hk
    exact ⟨V,hV,Set.subset_union_left.trans (q.trans (Finset.mem_filter.mp hV).2.1.1)⟩
  · exact ⟨A ∪ e,Finset.mem_filter.mpr ⟨h,⟨Set.subset_union_right,q⟩,
      ⟨ht _ h,fun u => hn (Set.Subset.antisymm (ht _ h) u)⟩⟩,Set.subset_union_left⟩

theorem ppShort
    (ht : T ∈ D) (hmax : ∀ W ∈ D, W ⊆ T)
    (hp : ∀ a ∈ mins D, ∀ b ∈ mins D, a ≠ b → ∀ R ∈ D, R ⊆ a ∪ b)
    (he : e ∈ mins D) (hf : f ∈ mins D) (hef : e ≠ f)
    (hxy : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D)
    (hx : ∀ A ∈ X, ∀ W ∈ D, A ∪ W ∈ D)
    (ux : uses X T e f) :
    (ppPairs D Y T e f).card ≤ (mids D T e).card * (mids D T f).card - 1 := by
  let B := mids D T e ×ˢ mids D T f
  rw [← Finset.card_product]
  have sub : ppPairs D Y T e f ⊆ B := Finset.filter_subset _ _
  by_cases ne : B.Nonempty
  · obtain ⟨⟨V,W⟩,hvw⟩ := ne
    obtain ⟨hv,hw⟩ := Finset.mem_product.mp hvw
    obtain ⟨A,ha,hAe,hAf⟩ := ux
    obtain ⟨K,hK,ak⟩ := extendArm hmax (hx _ ha _ (Finset.mem_filter.mp he).1) hAe ⟨V,hv⟩
    obtain ⟨L,hL,al⟩ := extendArm hmax (hx _ ha _ (Finset.mem_filter.mp hf).1) hAf ⟨W,hw⟩
    have rm : ppPairs D Y T e f ⊆ B.erase (K,L) := by
      intro J hJ
      refine Finset.mem_erase.mpr ⟨?_,sub hJ⟩
      rintro rfl
      obtain ⟨_,U,hu,ue,uf⟩ := Finset.mem_filter.mp hJ
      change U ∪ e = K at ue
      change U ∪ f = L at uf
      obtain ⟨_,hek,hkt⟩ := Finset.mem_filter.mp hK
      obtain ⟨_,hfl,hlt⟩ := Finset.mem_filter.mp hL
      exact crossForbidden ht hp he hf hef hek.1 hfl.1 hkt hlt (hxy A ha U hu) ak al
        (ue ▸ (show U ⊆ U ∪ e from Set.subset_union_left))
        (uf ▸ (show U ⊆ U ∪ f from Set.subset_union_left))
    have z := Finset.card_le_card rm
    rw [Finset.card_erase_of_mem (show (K,L) ∈ B from Finset.mem_product.mpr ⟨hK,hL⟩)] at z
    exact z
  · change _ ≤ B.card - 1
    have z := Finset.card_le_card sub
    rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty] at z ⊢
    exact z

def sideW (D : Finset (Set α)) (T e A : Set α) : ℚ :=
  if A ⊆ e then 1 else if A ∪ e ∈ mids D T e then pw (mids D T e).card else 0

def rowW (D : Finset (Set α)) (T e f g A : Set α) : ℚ :=
  sideW D T e A + sideW D T f A + sideW D T g A

def totalW (D Z : Finset (Set α)) (T e f g : Set α) : ℚ :=
  ∑ A ∈ Z, rowW D T e f g A

def bonus (D : Finset (Set α)) (T e f g A : Set α) : ℚ :=
  if A ⊆ e ∧ A ⊆ f ∧ A ∪ g ∈ mids D T g then pw (mids D T g).card else 0

def fullBonus (e f g A : Set α) : ℚ :=
  if A ⊆ e ∧ A ⊆ f ∧ A ⊆ g then 1 else 0

theorem sideHalf (h : ¬ A ⊆ e) : sideW D T e A ≤ 1/2 := by
  unfold sideW
  rw [if_neg h]
  split
  · exact (pwBounds _).2.1
  · norm_num

theorem bonusFull (he : A ⊆ e) (hf : A ⊆ f) (hg : ¬ A ⊆ g) :
    bonus D T e f g A = sideW D T g A := by simp [bonus,sideW,he,hf,hg]

theorem bonusNonneg : 0 ≤ bonus D T e f g A := by
  unfold bonus
  split
  · exact (pwBounds _).1
  · exact le_rfl

theorem rowAtTwo (D : Finset (Set α)) (T e f g A : Set α) :
    rowW D T e f g A ≤ 2 + fullBonus e f g A + bonus D T f g e A +
      bonus D T g e f A + bonus D T e f g A := by
  have n₁ : 0 ≤ bonus D T f g e A := bonusNonneg
  have n₂ : 0 ≤ bonus D T g e f A := bonusNonneg
  have n₃ : 0 ≤ bonus D T e f g A := bonusNonneg
  have n₀ : 0 ≤ fullBonus e f g A := by unfold fullBonus; split <;> norm_num
  unfold rowW
  by_cases he : A ⊆ e <;> by_cases hf : A ⊆ f <;> by_cases hg : A ⊆ g
  · have v : fullBonus e f g A = 1 := by simp [fullBonus,he,hf,hg]
    simp only [sideW,if_pos he,if_pos hf,if_pos hg]
    linarith
  · rw [bonusFull he hf hg]
    simp only [sideW,if_pos he,if_pos hf]
    linarith
  · rw [bonusFull hg he hf]
    simp only [sideW,if_pos he,if_pos hg]
    linarith
  · rw [show sideW D T e A = 1 by simp [sideW,he]]
    linarith [sideHalf (T:=T) (D:=D) hf,sideHalf (T:=T) (D:=D) hg]
  · rw [bonusFull hf hg he]
    simp only [sideW,if_pos hf,if_pos hg]
    linarith
  · rw [show sideW D T f A = 1 by simp [sideW,hf]]
    linarith [sideHalf (T:=T) (D:=D) he,sideHalf (T:=T) (D:=D) hg]
  · rw [show sideW D T g A = 1 by simp [sideW,hg]]
    linarith [sideHalf (T:=T) (D:=D) he,sideHalf (T:=T) (D:=D) hf]
  · linarith [sideHalf (T:=T) (D:=D) he,sideHalf (T:=T) (D:=D) hf,sideHalf (T:=T) (D:=D) hg]

theorem bonusBound
    (hmin : ∀ W ∈ D, e ⊆ W ∨ f ⊆ W ∨ g ⊆ W) (hr : Ref D Z) :
    ∑ A ∈ Z, bonus D T e f g A ≤ hit (mids D T g).card := by
  let U := Z.filter fun A => A ⊆ e ∧ A ⊆ f ∧ A ∪ g ∈ mids D T g
  have sub : U ⊆ Z := Finset.filter_subset _ _
  have inj : Set.InjOn (fun A => A ∪ g) (U : Set (Set α)) :=
    projection hmin (fun L hL M hM => hr L (sub hL) M (sub hM))
      (fun _ h => (Finset.mem_filter.mp h).2.1) (fun _ h => (Finset.mem_filter.mp h).2.2.1)
  have le : U.card ≤ (mids D T g).card := by
    rw [← Finset.card_image_of_injOn inj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr fun _ h => (Finset.mem_filter.mp h).2.2.2)
  unfold bonus
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (pwBounds _).1).trans
    (pwBounds _).2.2.1.le

theorem fullBound
    (hmin : ∀ W ∈ D, e ⊆ W ∨ f ⊆ W ∨ g ⊆ W) (hr : Ref D Z) :
    ∑ A ∈ Z, fullBonus e f g A ≤ 1 := by
  let U := Z.filter fun A => A ⊆ e ∧ A ⊆ f ∧ A ⊆ g
  have mono : ∀ L ∈ U, ∀ M ∈ U, L ⊆ M := by
    intro L hl M hm
    obtain ⟨hL,le,lf,lg⟩ := Finset.mem_filter.mp hl
    apply hr L hL M (Finset.mem_filter.mp hm).1
    intro W hw
    have h := (Finset.mem_filter.mp hw).1
    refine Finset.mem_filter.mpr ⟨h,?_⟩
    rcases hmin W h with a|b|c
    · exact le.trans a
    · exact lf.trans b
    · exact lg.trans c
  have u : U.card ≤ 1 := Finset.card_le_one.mpr
    (fun a ha b hb => Set.Subset.antisymm (mono a ha b hb) (mono b hb a ha))
  unfold fullBonus
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast u

theorem neitherHigh
    (hmin : ∀ W ∈ D, e ⊆ W ∨ f ⊆ W ∨ g ⊆ W) (hr : Ref D N) :
    totalW D N T e f g ≤ 2*N.card + 1 + hit (mids D T e).card +
      hit (mids D T f).card + hit (mids D T g).card := by
  have c := Finset.sum_le_sum (s:=N) (fun A _ => rowAtTwo D T e f g A)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at c
  have h₁ : ∀ W ∈ D, f ⊆ W ∨ g ⊆ W ∨ e ⊆ W := fun W h => by have := hmin W h; tauto
  have h₂ : ∀ W ∈ D, g ⊆ W ∨ e ⊆ W ∨ f ⊆ W := fun W h => by have := hmin W h; tauto
  unfold totalW
  linarith [fullBound hmin hr,bonusBound (T:=T) h₁ hr,
    bonusBound (T:=T) h₂ hr,bonusBound (T:=T) hmin hr]

theorem scaledWide (ht : T ∈ D)
    (hp : ∀ a ∈ mins D, ∀ b ∈ mins D, a ≠ b → ∀ R ∈ D, R ⊆ a ∪ b)
    (hn : ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z))
    (he : e ∈ mins D) (hA : A ∪ e ∈ D)
    (hw : 2 ≤ (mids D T e).card) :
    ((mids D T e).card:ℚ) * sideW D T e A = mark D T e A := by
  by_cases ha : A ⊆ e
  · have hh : (mids D T e).filter (fun K => A ⊆ K) = mids D T e :=
      Finset.filter_true_of_mem (fun _ h => ha.trans (Finset.mem_filter.mp h).2.1.1)
    simp [sideW,ha,mark,hh]
  have eq : A ∪ e ≠ e := fun h => ha (h ▸ (show A ⊆ A ∪ e from Set.subset_union_left))
  have hh : (mids D T e).filter (fun K => A ⊆ K) =
      (mids D T e).filter (fun K => A ∪ e = K) := by
    apply Finset.filter_congr
    intro K hK
    simpa only [eq,false_or] using markSpec ht hp hn he hK hA
  unfold mark sideW
  rw [hh,if_neg ha]
  by_cases h : A ∪ e ∈ mids D T e
  · have hs : (mids D T e).filter (fun K => A ∪ e = K) = {A ∪ e} := by
      ext K
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · intro v; exact v.2.symm
      · rintro rfl; exact ⟨h,rfl⟩
    rw [if_pos h,hs,Finset.card_singleton,(pwBounds _).2.2.1]
    simp [hit,hw]
  · have hs : (mids D T e).filter (fun K => A ∪ e = K) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem ?_
      intro K hK
      obtain ⟨k,rfl⟩ := Finset.mem_filter.mp hK
      exact h k
    simp [h,hs]

theorem sideLower {q : ℕ}
    (ht : T ∈ D) (hmax : ∀ W ∈ D, W ⊆ T)
    (hp : ∀ a ∈ mins D, ∀ b ∈ mins D, a ≠ b → ∀ R ∈ D, R ⊆ a ∪ b)
    (hn : ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z))
    (he : e ∈ mins D) (het : e ⊂ T)
    (hjoin : ∀ A ∈ F, ∀ W ∈ D, A ∪ W ∈ D)
    (hsize : F.card + 1 = 2*q)
    (hrare : ∀ K ∈ D, ∀ z ∉ K, (F.filter fun W => z ∈ W).card < q) :
    (q:ℚ) ≤ (∑ A ∈ F \ D, sideW D T e A) + 1 + hit (mids D T e).card := by
  have ed := (Finset.mem_filter.mp he).1
  by_cases hw : 2 ≤ (mids D T e).card
  · have p := markLower ht hmax hp hn hjoin he hsize
      (fun K hk z _ hz => hrare K (Finset.mem_filter.mp hk).1 z hz)
    have pn : (0:ℚ) < (mids D T e).card := by
      exact_mod_cast (show 0 < (mids D T e).card by omega)
    apply le_of_mul_le_mul_left _ pn
    rw [show hit (mids D T e).card = 1 by simp [hit,hw],add_assoc, mul_add,Finset.mul_sum]
    have hs : (∑ A ∈ F \ D, ((mids D T e).card:ℚ)*sideW D T e A) =
        ∑ A ∈ F \ D, (mark D T e A:ℚ) := Finset.sum_congr rfl (fun A h =>
      scaledWide ht hp hn he (hjoin A (Finset.mem_sdiff.mp h).1 e ed) hw)
    rw [hs,show (1:ℚ)+1=2 by norm_num]
    exact_mod_cast p
  · obtain ⟨z,_,hz,hp'⟩ := narrowWitness het hmax (by omega)
    have p := privateCount he hz hp' hjoin hsize (hrare e ed z hz)
    have hh : ∀ A, sideW D T e A = if A ⊆ e then (1:ℚ) else 0 :=
      fun A => by simp [sideW,pw,hw]
    simp only [hh,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,hit,if_neg hw,add_zero]
    unfold slice at p
    exact_mod_cast p

end
end F3

/-! Encoding and elementary estimates for a pair of branches. -/

namespace F3
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y : Finset (Set α)} {T A B : Set α}
variable {e f g : Set α} {F N Z : Finset (Set α)}

structure Board (D X Y : Finset (Set α)) (T : Set α) : Prop where
  top : T ∈ D
  ceiling : ∀ W ∈ D, W ⊆ T
  pair : ∀ a ∈ mins D, ∀ b ∈ mins D, a ≠ b → ∀ R ∈ D, R ⊆ a ∪ b
  mix : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D
  joinX : ∀ A ∈ X, ∀ W ∈ D, A ∪ W ∈ D
  joinY : ∀ A ∈ Y, ∀ W ∈ D, A ∪ W ∈ D
  refX : Ref D X
  refY : Ref D Y
  sizeX : D.card < X.card
  sizeY : D.card < Y.card

structure Axes (D : Finset (Set α)) (T e f g : Set α) : Prop where
  E : e ∈ mins D
  Fm : f ∈ mins D
  G : g ∈ mins D
  ef : e ≠ f
  fg : f ≠ g
  ge : g ≠ e
  et : e ⊂ T
  ft : f ⊂ T
  gt : g ⊂ T
  cv : ∀ W ∈ D, e ⊆ W ∨ f ⊆ W ∨ g ⊆ W

theorem Board.swap (b : Board D X Y T) : Board D Y X T :=
  ⟨b.top,b.ceiling,b.pair,(fun A ha B hb => Set.union_comm B A ▸ b.mix B hb A ha),
   b.joinY,b.joinX,b.refY,b.refX,b.sizeY,b.sizeX⟩
theorem Axes.rot (a : Axes D T e f g) : Axes D T f g e :=
  ⟨a.Fm,a.G,a.E,a.fg,a.ge,a.ef,a.ft,a.gt,a.et,fun W h => by have := a.cv W h; tauto⟩
theorem Axes.flip (a : Axes D T e f g) : Axes D T f e g :=
  ⟨a.Fm,a.E,a.G,a.ef.symm,a.ge.symm,a.fg.symm,a.ft,a.et,a.gt,fun W h => by have := a.cv W h; tauto⟩
theorem Axes.eD (a : Axes D T e f g) : e ∈ D := (Finset.mem_filter.mp a.E).1

theorem Axes.unique (a : Axes D T e f g) (hr : Ref D Z)
    (ha : A ∈ Z) (hb : B ∈ Z) (he : A ∪ e = B ∪ e)
    (hf : A ∪ f = B ∪ f) (hg : A ∪ g = B ∪ g) : A = B := by
  have mono : ∀ L ∈ Z, ∀ M ∈ Z, L ∪ e = M ∪ e → L ∪ f = M ∪ f → L ∪ g = M ∪ g → L ⊆ M := by
    intro L hl M hm u v w
    apply hr L hl M hm
    intro W hw
    obtain ⟨hd,hmw⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨hd,?_⟩
    have sub : ∀ K : Set α, L ∪ K = M ∪ K → K ⊆ W → L ⊆ W := by
      intro K h hk
      have hh : L ∪ K ⊆ W := by rw [h]; exact Set.union_subset hmw hk
      exact Set.subset_union_left.trans hh
    rcases a.cv W hd with i|j|k
    · exact sub _ u i
    · exact sub _ v j
    · exact sub _ w k
  exact Set.Subset.antisymm (mono A ha B hb he hf hg) (mono B hb A ha he.symm hf.symm hg.symm)

theorem Axes.notThree (a : Axes D T e f g) (b : Board D X Y T)
    (ha : A ∈ X) (he : A ⊆ e) (hf : A ⊆ f) (hg : A ⊆ g) : False := by
  apply notCore b.mix b.refY b.sizeY ha
  intro W hw
  rcases a.cv W hw with i|j|k
  · exact he.trans i
  · exact hf.trans j
  · exact hg.trans k

theorem oneFull (he : e ⊂ T) (h : A ⊆ e) : A ∪ e ≠ T := by
  rw [Set.union_eq_self_of_subset_left h]
  exact he.ne

theorem oneMid (h : A ∪ e ∈ mids D T e) : A ∪ e ≠ T :=
  (Finset.mem_filter.mp h).2.2.ne

theorem Axes.onEdge (a : Axes D T e f g) (ha : A ∈ Z) (he : A ⊆ e) (hf : A ⊆ f) :
    uses Z T e f := ⟨A,ha,oneFull a.et he,oneFull a.ft hf⟩

theorem Axes.noFF (a : Axes D T e f g) (b : Board D X Y T)
    (hy : uses Y T e f) (ha : A ∈ X) (he : A ⊆ e) (hf : A ⊆ f) : False := by
  obtain ⟨B,hb,be,bf⟩ := hy
  have u := b.ceiling _ (b.joinY B hb e a.eD)
  have v := b.ceiling _ (b.joinY B hb f a.rot.eD)
  exact crossForbidden b.top b.pair a.E a.Fm a.ef Set.subset_union_right
    Set.subset_union_right ⟨u,fun k => be (Set.Subset.antisymm u k)⟩
    ⟨v,fun k => bf (Set.Subset.antisymm v k)⟩ (b.mix A ha B hb)
    (he.trans Set.subset_union_right) (hf.trans Set.subset_union_right)
    Set.subset_union_left Set.subset_union_left

def Thin (Z : Finset (Set α)) (T e f g : Set α) :=
  ∀ A ∈ Z, A ∪ e = T ∨ A ∪ f = T ∨ A ∪ g = T

theorem Thin.rot (h : Thin Z T e f g) : Thin Z T f g e :=
  fun A ha => by have := h A ha; tauto
theorem Thin.flip (h : Thin Z T e f g) : Thin Z T f e g :=
  fun A ha => by have := h A ha; tauto
theorem Thin.third (h : Thin Z T e f g) (ha : A ∈ Z) (he : A ∪ e ≠ T) (hf : A ∪ f ≠ T) :
    A ∪ g = T := ((h A ha).resolve_left he).resolve_left hf

theorem weightO (he : e ⊂ T) (ha : A ∪ e = T) : sideW D T e A = 0 := by
  have h : ¬ A ⊆ e := fun p => oneFull he p ha
  have k : A ∪ e ∉ mids D T e := fun hp => oneMid hp ha
  simp [sideW,h,k]

theorem sideOne (D : Finset (Set α)) (T e A : Set α) : sideW D T e A ≤ 1 := by
  by_cases h : A ⊆ e
  · simp [sideW,h]
  · exact (sideHalf h).trans (by norm_num)

theorem sidePos (D : Finset (Set α)) (T e A : Set α) : 0 ≤ sideW D T e A := by
  unfold sideW
  split
  · norm_num
  split
  · exact (pwBounds _).1
  · exact le_rfl

def ffFlag (e f A : Set α) : ℚ := if A ⊆ e ∧ A ⊆ f then 1 else 0
def fpFlag (D : Finset (Set α)) (T e f A : Set α) : ℚ :=
  if A ⊆ e ∧ A ∪ f ∈ mids D T f then pw (mids D T f).card else 0
def edgeW (D : Finset (Set α)) (T e f A : Set α) :=
  ffFlag e f A + fpFlag D T e f A + fpFlag D T f e A

theorem edgePos (D : Finset (Set α)) (T e f A : Set α) : 0 ≤ edgeW D T e f A := by
  unfold edgeW ffFlag fpFlag
  have i := (pwBounds (mids D T f).card).1
  have j := (pwBounds (mids D T e).card).1
  split_ifs <;> linarith

theorem edgeUpper (D : Finset (Set α)) (T e f A : Set α) :
    sideW D T e A + sideW D T f A ≤ 1 + edgeW D T e f A := by
  by_cases he : A ⊆ e <;> by_cases hf : A ⊆ f
  · have u := (pwBounds (mids D T e).card).1
    have v := (pwBounds (mids D T f).card).1
    simp only [edgeW,ffFlag,fpFlag,sideW,if_pos he,if_pos hf,if_pos (And.intro he hf)]
    split_ifs <;> linarith
  · simp [edgeW,ffFlag,fpFlag,sideW,he,hf]
  · simp [edgeW,ffFlag,fpFlag,sideW,he,hf,add_comm]
  · linarith [sideHalf (D:=D) (T:=T) he,sideHalf (D:=D) (T:=T) hf,edgePos D T e f A]

end
end F3

/-! Neither side uses all three pairs. Charge both sides at threshold one. -/

namespace F3
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y : Finset (Set α)} {T A B : Set α}
variable {e f g : Set α} {F N Z : Finset (Set α)}

theorem Thin.row (h : Thin Z T e f g) (a : Axes D T e f g) (ha : A ∈ Z) :
    rowW D T e f g A ≤ 1 + edgeW D T e f A + edgeW D T f g A + edgeW D T g e A := by
  unfold rowW
  rcases h A ha with u|v|w
  · rw [weightO a.et u]
    linarith [edgeUpper D T f g A,edgePos D T e f A,edgePos D T g e A]
  · rw [weightO a.ft v]
    linarith [edgeUpper D T g e A,edgePos D T e f A,edgePos D T f g A]
  · rw [weightO a.gt w]
    linarith [edgeUpper D T e f A,edgePos D T g e A,edgePos D T f g A]

def edgeSum (D Z : Finset (Set α)) (T e f : Set α) := ∑ A ∈ Z, edgeW D T e f A
def labPay (D Z : Finset (Set α)) (T e f : Set α) : ℚ :=
  (labels D Z T e f).card * pw (mids D T f).card
def pairPay (D Z : Finset (Set α)) (T e f : Set α) :=
  labPay D Z T e f + labPay D Z T f e

theorem Thin.total (h : Thin Z T e f g) (a : Axes D T e f g) :
    totalW D Z T e f g ≤ (Z.card:ℚ) + edgeSum D Z T e f + edgeSum D Z T f g +
      edgeSum D Z T g e := by
  have z := Finset.sum_le_sum (s:=Z) (fun A ha => h.row a ha)
  simpa only [totalW,edgeSum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] using z

theorem Thin.ff (h : Thin Z T e f g) (a : Axes D T e f g) (hr : Ref D Z) :
    ∑ A ∈ Z, ffFlag e f A ≤ 1 := by
  let U := Z.filter fun A => A ⊆ e ∧ A ⊆ f
  have u : U.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro A ha B hb
    obtain ⟨hA,ae,af⟩ := Finset.mem_filter.mp ha
    obtain ⟨hB,be,bf⟩ := Finset.mem_filter.mp hb
    apply a.unique hr hA hB
    · rw [Set.union_eq_self_of_subset_left ae,Set.union_eq_self_of_subset_left be]
    · rw [Set.union_eq_self_of_subset_left af,Set.union_eq_self_of_subset_left bf]
    · rw [h.third hA (oneFull a.et ae) (oneFull a.ft af),h.third hB (oneFull a.et be) (oneFull a.ft bf)]
  unfold ffFlag
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast u

theorem Thin.fp (h : Thin Z T e f g) (a : Axes D T e f g) (hr : Ref D Z) :
    ∑ A ∈ Z, fpFlag D T e f A ≤ labPay D Z T e f := by
  let U := Z.filter fun A => A ⊆ e ∧ A ∪ f ∈ mids D T f
  have inj : Set.InjOn (fun A => A ∪ f) (U : Set (Set α)) := by
    intro A ha B hb eq
    obtain ⟨hA,ae,af⟩ := Finset.mem_filter.mp (show A ∈ U from ha)
    obtain ⟨hB,be,bf⟩ := Finset.mem_filter.mp (show B ∈ U from hb)
    refine a.unique hr hA hB ?_ eq ?_
    · rw [Set.union_eq_self_of_subset_left ae,Set.union_eq_self_of_subset_left be]
    · rw [h.third hA (oneFull a.et ae) (oneMid af),h.third hB (oneFull a.et be) (oneMid bf)]
  have u : U.card ≤ (labels D Z T e f).card := by
    rw [← Finset.card_image_of_injOn inj]
    apply Finset.card_le_card
    apply Finset.image_subset_iff.mpr
    intro A ha
    obtain ⟨hA,ae,af⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨af,A,hA,ae,rfl⟩
  unfold fpFlag labPay
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u) (pwBounds _).1

theorem Thin.pay (h : Thin Z T e f g) (a : Axes D T e f g) (hr : Ref D Z) :
    edgeSum D Z T e f ≤ (∑ A ∈ Z, ffFlag e f A) + pairPay D Z T e f := by
  simp only [edgeSum,edgeW,pairPay,Finset.sum_add_distrib]
  linarith [h.fp a hr,h.flip.fp a.flip hr]

theorem Axes.ffZero (a : Axes D T e f g) (b : Board D X Y T) (hy : uses Y T e f) :
    ∑ A ∈ X, ffFlag e f A = 0 := by
  apply Finset.sum_eq_zero
  intro A ha
  exact if_neg (fun h => a.noFF b hy ha h.1 h.2)

theorem Axes.noEdge (a : Axes D T e f g) (hx : ¬ uses X T e f) :
    edgeSum D X T e f = 0 := by
  apply Finset.sum_eq_zero
  intro A ha
  have n : ¬ (A ⊆ e ∧ A ⊆ f) := fun h => hx (a.onEdge ha h.1 h.2)
  have u : ¬ (A ⊆ e ∧ A ∪ f ∈ mids D T f) :=
    fun h => hx ⟨A,ha,oneFull a.et h.1,oneMid h.2⟩
  have v : ¬ (A ⊆ f ∧ A ∪ e ∈ mids D T e) :=
    fun h => hx ⟨A,ha,oneMid h.2,oneFull a.ft h.1⟩
  simp [edgeW,ffFlag,fpFlag,n,u,v]

theorem Axes.labelPaySum (a : Axes D T e f g) (b : Board D X Y T) :
    labPay D X T e f + labPay D Y T e f ≤ hit (mids D T f).card := by
  have h := labelSplit b.top a.et b.pair a.E a.Fm a.ef b.mix
  unfold labPay
  rw [← add_mul,← Nat.cast_add]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (pwBounds _).1).trans (pwBounds _).2.2.1.le

theorem Axes.splitPay (a : Axes D T e f g) (b : Board D X Y T)
    (hx : Thin X T e f g) (hy : Thin Y T e f g) :
    edgeSum D X T e f + edgeSum D Y T e f ≤ 1 + hit (mids D T e).card + hit (mids D T f).card := by
  have fx : (∑ A ∈ X, ffFlag e f A) + (∑ B ∈ Y, ffFlag e f B) ≤ 1 := by
    by_cases h : uses Y T e f
    · rw [a.ffZero b h,zero_add]
      exact hy.ff a b.refY
    · have h0 : ∑ B ∈ Y, ffFlag e f B = 0 := Finset.sum_eq_zero fun B hb =>
        if_neg (fun u => h (a.onEdge hb u.1 u.2))
      rw [h0,add_zero]
      exact hx.ff a b.refX
  have ex := hx.pay a b.refX
  have ey := hy.pay a b.refY
  unfold pairPay at ex ey
  linarith [a.labelPaySum b,a.flip.labelPaySum b]

theorem Axes.noTriangle (a : Axes D T e f g) (b : Board D X Y T)
    (hx : Thin X T e f g) (hy : Thin Y T e f g) (eq : X.card = Y.card)
    (hr : 5 + ((mids D T e).card:ℚ) + (mids D T f).card + (mids D T g).card ≤ X.card) :
    totalW D X T e f g + totalW D Y T e f g <
      3*X.card + margin (mids D T e).card (mids D T f).card (mids D T g).card := by
  refine lt_of_le_of_lt ?_ (noTriBudget hr)
  have l := hy.total a
  rw [← eq] at l
  linarith [hx.total a,a.splitPay b hx hy,a.rot.splitPay b hx.rot hy.rot,
    a.rot.rot.splitPay b hx.rot.rot hy.rot.rot]

end
end F3

/-! One shared pair. Use thresholds two and one, and rule out equality. -/

namespace F3
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y : Finset (Set α)} {T A B : Set α}
variable {e f g : Set α} {F N Z : Finset (Set α)}

def Isolated (Z : Finset (Set α)) (T e f g : Set α) :=
  ¬ uses Z T f g ∧ ¬ uses Z T g e

theorem Isolated.thin (h : Isolated Z T e f g) : Thin Z T e f g := by
  intro A ha
  by_contra! t
  exact h.1 ⟨A,ha,t.2.1,t.2.2⟩

theorem Isolated.row (h : Isolated Z T e f g)
    (a : Axes D T e f g) (ha : A ∈ Z) :
    rowW D T e f g A ≤ 1 + edgeW D T e f A := by
  unfold rowW
  by_cases g0 : A ∪ g = T
  · rw [weightO a.gt g0,add_zero]
    exact edgeUpper D T e f A
  · have u : A ∪ e = T := by by_contra n; exact h.2 ⟨A,ha,g0,n⟩
    have v : A ∪ f = T := by by_contra n; exact h.1 ⟨A,ha,n,g0⟩
    rw [weightO a.et u,weightO a.ft v]
    linarith [sideOne D T g A,edgePos D T e f A]

theorem Axes.bonusPay (a : Axes D T e f g) (hr : Ref D Z) :
    ∑ A ∈ Z, bonus D T f g e A ≤ labPay D Z T f e := by
  let U := Z.filter fun A => A ⊆ f ∧ A ⊆ g ∧ A ∪ e ∈ mids D T e
  have sub : U ⊆ Z := Finset.filter_subset _ _
  have inj : Set.InjOn (fun A => A ∪ e) (U : Set (Set α)) :=
    projection a.rot.cv (fun L hL M hM => hr L (sub hL) M (sub hM))
      (fun _ h => (Finset.mem_filter.mp h).2.1) (fun _ h => (Finset.mem_filter.mp h).2.2.1)
  have le : U.card ≤ (labels D Z T f e).card := by
    rw [← Finset.card_image_of_injOn inj]
    apply Finset.card_le_card
    apply Finset.image_subset_iff.mpr
    intro A ha
    obtain ⟨hA,af,_,ae⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ae,A,hA,af,rfl⟩
  unfold bonus labPay
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (pwBounds _).1

theorem Axes.highX (a : Axes D T e f g) (b : Board D X Y T) (hy : uses Y T e f) :
    totalW D X T e f g ≤ 2 * X.card + pairPay D X T e f := by
  have u := a.bonusPay b.refX
  have v := a.flip.bonusPay b.refX
  have z : (∑ A ∈ X, bonus D T g e f A) = ∑ A ∈ X, bonus D T e g f A := by
    apply Finset.sum_congr rfl
    intro A _
    simp [bonus,and_left_comm]
  have f0 : ∑ A ∈ X, fullBonus e f g A = 0 := Finset.sum_eq_zero fun A ha =>
    if_neg (fun h => a.noFF b hy ha h.1 h.2.1)
  have g0 : ∑ A ∈ X, bonus D T e f g A = 0 := Finset.sum_eq_zero fun A ha =>
    if_neg (fun h => a.noFF b hy ha h.1 h.2.1)
  have t := Finset.sum_le_sum (s:=X) (fun A _ => rowAtTwo D T e f g A)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at t
  unfold totalW pairPay
  linarith

theorem Axes.bothPay (a : Axes D T e f g) (b : Board D X Y T)
    (hx : uses X T e f) (hy : uses Y T e f) :
    pairPay D X T e f + pairPay D Y T e f ≤ twoCap (mids D T e).card (mids D T f).card := by
  have k := chargedPair b.top b.ceiling b.pair a.E a.Fm a.ef a.et a.ft b.mix b.joinX b.joinY hx hy
  unfold pairPay labPay
  linarith

theorem Axes.classify (a : Axes D T e f g) (b : Board D X Y T) (ha : A ∈ X) (h : A ∪ e ≠ T) :
    A ⊆ e ∨ A ∪ e ∈ mids D T e := by
  by_cases he : A ⊆ e
  · exact Or.inl he
  · have u := b.joinX A ha e a.eD
    exact Or.inr (Finset.mem_filter.mpr ⟨u,
      ⟨Set.subset_union_right,fun v => he (Set.subset_union_left.trans v)⟩,
      ⟨b.ceiling _ u,fun v => h (Set.Subset.antisymm (b.ceiling _ u) v)⟩⟩)

def rowCode (e f g A : Set α) := (A ∪ e,A ∪ f,A ∪ g)

theorem Axes.inj (a : Axes D T e f g) (hr : Ref D Z) :
    Set.InjOn (rowCode e f g) (Z : Set (Set α)) := by
  intro A ha B hb he
  simp only [rowCode,Prod.mk.injEq] at he
  exact a.unique hr ha hb he.1 he.2.1 he.2.2

theorem Isolated.highCount (h : Isolated Y T e f g) (a : Axes D T e f g)
    (b : Board D X Y T) (hx : uses X T e f) (all : ∀ A ∈ Y, 1 ≤ rowW D T e f g A) :
    Y.card ≤ 3 + ((mids D T e).card-1) + ((mids D T f).card-1) +
      ((mids D T e).card*(mids D T f).card-1) := by
  let I : Finset (Set α × Set α × Set α) := {(e,T,T),(T,f,T),(T,T,g)}
  let J := (labels D Y T f e).image (fun K => (K,f,T))
  let K := (labels D Y T e f).image (fun K => (e,K,T))
  let L := (ppPairs D Y T e f).image (fun p => (p.1,p.2,T))
  have sub : Y.image (rowCode e f g) ⊆ I ∪ J ∪ K ∪ L := by
    apply Finset.image_subset_iff.mpr
    intro A ha
    have t := all A ha
    unfold rowW at t
    simp only [rowCode,Finset.mem_union]
    by_cases h₁ : A ∪ e = T
    · rw [weightO a.et h₁] at t
      by_cases h₂ : A ∪ f = T
      · rw [weightO a.ft h₂] at t
        have hg : A ⊆ g := by
          by_contra n
          linarith [sideHalf (D:=D) (T:=T) n]
        rw [h₁,h₂,Set.union_eq_self_of_subset_left hg]
        exact .inl (.inl (.inl (by simp [I])))
      · have h₃ : A ∪ g = T := by by_contra n; exact h.1 ⟨A,ha,h₂,n⟩
        rw [weightO a.gt h₃] at t
        have hf : A ⊆ f := by
          by_contra n
          linarith [sideHalf (D:=D) (T:=T) n]
        rw [h₁,Set.union_eq_self_of_subset_left hf,h₃]
        exact .inl (.inl (.inl (by simp [I])))
    have h₃ : A ∪ g = T := by by_contra n; exact h.2 ⟨A,ha,n,h₁⟩
    rw [h₃]
    by_cases h₂ : A ∪ f = T
    · rw [weightO a.ft h₂,weightO a.gt h₃] at t
      have he : A ⊆ e := by
        by_contra n
        linarith [sideHalf (D:=D) (T:=T) n]
      rw [Set.union_eq_self_of_subset_left he,h₂]
      exact .inl (.inl (.inl (by simp [I])))
    rcases a.classify b.swap ha h₁ with x|x <;> rcases a.rot.classify b.swap ha h₂ with y|y
    · exact (a.noFF b.swap hx ha x y).elim
    · rw [Set.union_eq_self_of_subset_left x]
      exact .inl (.inr (Finset.mem_image.mpr ⟨A ∪ f,Finset.mem_filter.mpr ⟨y,A,ha,x,rfl⟩,rfl⟩))
    · rw [Set.union_eq_self_of_subset_left y]
      exact .inl (.inl (.inr (Finset.mem_image.mpr ⟨A ∪ e,Finset.mem_filter.mpr ⟨x,A,ha,y,rfl⟩,rfl⟩)))
    · exact .inr (Finset.mem_image.mpr ⟨(A ∪ e,A ∪ f),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨x,y⟩,A,ha,rfl,rfl⟩,rfl⟩)
  have u : I.card ≤ 3 := by
    have w := Finset.card_insert_le (e,T,T) ({(T,f,T),(T,T,g)} : Finset _)
    have v := Finset.card_insert_le (T,f,T) ({(T,T,g)} : Finset _)
    simp only [Finset.card_singleton] at v
    unfold I
    omega
  have j : J.card ≤ (mids D T e).card - 1 := Finset.card_image_le.trans
    (labelBlock b.top b.ceiling b.pair a.Fm a.E a.ef.symm b.swap.mix b.joinX (usesSwap hx))
  have k : K.card ≤ (mids D T f).card - 1 := Finset.card_image_le.trans
    (labelBlock b.top b.ceiling b.pair a.E a.Fm a.ef b.swap.mix b.joinX hx)
  have l : L.card ≤ (mids D T e).card*(mids D T f).card - 1 := Finset.card_image_le.trans
    (ppShort b.top b.ceiling b.pair a.E a.Fm a.ef b.mix b.joinX hx)
  rw [← Finset.card_image_of_injOn (a.inj b.refY)]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add u j)) k)) l))

theorem Isolated.budget (h : Isolated Y T e f g) (a : Axes D T e f g) (b : Board D X Y T)
    (hx : uses X T e f) (hy : uses Y T e f)
    (eq : X.card = Y.card)
    (hr : 5 + (mids D T e).card + (mids D T f).card + (mids D T g).card ≤ X.card) :
    totalW D X T e f g + totalW D Y T e f g <
      3*X.card + margin (mids D T e).card (mids D T f).card (mids D T g).card := by
  have left := a.highX b hy
  have cap := a.bothPay b hx hy
  have ey := h.thin.pay a b.refY
  rw [a.ffZero b.swap hx,zero_add] at ey
  have order : margin (mids D T e).card (mids D T f).card (mids D T g).card =
      margin (mids D T g).card (mids D T e).card (mids D T f).card := by unfold margin; ring
  rw [order]
  apply oneMixedBudget
  · have m := Finset.sum_le_sum (s:=Y) (fun A ha => h.row a ha)
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at m
    change totalW D Y T e f g ≤ (Y.card:ℚ) + edgeSum D Y T e f at m
    rw [← eq] at m
    linarith
  · intro _ he hf
    have low : ∃ A ∈ Y, rowW D T e f g A < 1 := by
      by_contra! n
      have l := h.highCount a b hx n
      exact (not_lt.mpr l) (oneMixedShort (a:=(mids D T g).card) (by omega) he hf)
    obtain ⟨A,ha,hA⟩ := low
    have m := Finset.sum_lt_sum (s:=Y) (fun A ha => h.row a ha)
      ⟨A,ha,by linarith [edgePos D T e f A]⟩
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at m
    change totalW D Y T e f g < (Y.card:ℚ) + edgeSum D Y T e f at m
    rw [← eq] at m
    linarith

end
end F3

/-! Three shared pairs. Charge each label for all its possible extensions. -/

namespace F3
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y : Finset (Set α)} {T A B : Set α}
variable {e f g : Set α} {F N Z : Finset (Set α)}

def AllPairs (Z : Finset (Set α)) (T e f g : Set α) :=
  uses Z T e f ∧ uses Z T f g ∧ uses Z T g e

theorem AllPairs.rot (h : AllPairs Z T e f g) : AllPairs Z T f g e :=
  ⟨h.2.1,h.2.2,h.1⟩
theorem AllPairs.flip (h : AllPairs Z T e f g) : AllPairs Z T f e g :=
  ⟨usesSwap h.1,usesSwap h.2.2,usesSwap h.2.1⟩

theorem Axes.labShort (a : Axes D T e f g) (b : Board D X Y T) (hy : uses Y T e f) :
    (labels D X T e f).card ≤ (mids D T f).card - 1 :=
  labelBlock b.top b.ceiling b.pair a.E a.Fm a.ef b.mix b.joinY hy

theorem Axes.fpMany (a : Axes D T e f g) (b : Board D X Y T) (hy : uses Y T e g) :
    ∑ A ∈ X, fpFlag D T e f A ≤ max 1 ((mids D T g).card:ℚ) * labPay D X T e f := by
  let U := X.filter fun A => A ⊆ e ∧ A ∪ f ∈ mids D T f
  let V := insert T (labels D X T e g)
  let φ := fun A : Set α => (A ∪ g,A ∪ f)
  have inj : Set.InjOn φ (U : Set (Set α)) := by
    intro A ha B hb eq
    obtain ⟨hA,ae,_⟩ := Finset.mem_filter.mp (show A ∈ U from ha)
    obtain ⟨hB,be,_⟩ := Finset.mem_filter.mp (show B ∈ U from hb)
    exact a.unique b.refX hA hB
      ((Set.union_eq_self_of_subset_left ae).trans (Set.union_eq_self_of_subset_left be).symm)
      (congrArg Prod.snd eq) (congrArg Prod.fst eq)
  have sub : U.image φ ⊆ V ×ˢ labels D X T e f := by
    apply Finset.image_subset_iff.mpr
    intro A ha
    obtain ⟨hx,he,hf⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_product.mpr ⟨?_,Finset.mem_filter.mpr ⟨hf,A,hx,he,rfl⟩⟩
    change A ∪ g ∈ V
    by_cases eq : A ∪ g = T
    · exact Finset.mem_insert.mpr (.inl eq)
    rcases a.rot.rot.classify b hx eq with hg|hg
    · exact (a.rot.rot.noFF b (usesSwap hy) hx hg he).elim
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨hg,A,hx,he,rfl⟩))
  have u := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,Finset.card_product] at u
  have v : V.card ≤ max 1 (mids D T g).card := by
    have := a.rot.rot.flip.labShort b hy
    have w : V.card ≤ (labels D X T e g).card + 1 := Finset.card_insert_le _ _
    omega
  have z : (U.card:ℚ) ≤ max 1 ((mids D T g).card:ℚ) * (labels D X T e f).card := by
    exact_mod_cast (u.trans (Nat.mul_le_mul_right _ v))
  unfold fpFlag labPay
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right z (pwBounds _).1

def triMark (D : Finset (Set α)) (T e f g A : Set α) : Prop :=
  A ∪ e ∈ mids D T e ∧ A ∪ f ∈ mids D T f ∧ A ∪ g ∈ mids D T g
def triCharge (D : Finset (Set α)) (T e f g : Set α) : ℚ :=
  max 0 (pw (mids D T e).card + pw (mids D T f).card + pw (mids D T g).card - 1)
def triCost (D : Finset (Set α)) (T e f g A : Set α) : ℚ :=
  if triMark D T e f g A then triCharge D T e f g else 0
def triRows (D Z : Finset (Set α)) (T e f g : Set α) :=
  Z.filter (triMark D T e f g)

theorem Axes.triSum (a : Axes D T e f g) (b : Board D X Y T) :
    (∑ A ∈ X, triCost D T e f g A) + (∑ A ∈ Y, triCost D T e f g A) ≤
      excess3 (mids D T e).card (mids D T f).card (mids D T g).card := by
  let U := triRows D X T e f g
  let V := triRows D Y T e f g
  let P := rowCode e f g
  have injX : Set.InjOn P (U : Set (Set α)) :=
    (a.inj b.refX).mono (show (U : Set (Set α)) ⊆ ↑X from fun _ h => (Finset.mem_filter.mp h).1)
  have injY : Set.InjOn P (V : Set (Set α)) :=
    (a.inj b.refY).mono (show (V : Set (Set α)) ⊆ ↑Y from fun _ h => (Finset.mem_filter.mp h).1)
  have dis : Disjoint (U.image P) (V.image P) := by
    apply Finset.disjoint_left.mpr
    intro z hu hv
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨B,hB,eq⟩ := Finset.mem_image.mp hv
    obtain ⟨ha,ae,af,_⟩ := Finset.mem_filter.mp hA
    obtain ⟨hb,_⟩ := Finset.mem_filter.mp hB
    simp only [P,rowCode,Prod.mk.injEq] at eq
    obtain ⟨_,eh,et⟩ := Finset.mem_filter.mp ae
    obtain ⟨_,fh,ft⟩ := Finset.mem_filter.mp af
    exact crossForbidden b.top b.pair a.E a.Fm a.ef eh.1 fh.1 et ft (b.mix A ha B hb)
      Set.subset_union_left Set.subset_union_left
      (eq.1 ▸ (show B ⊆ B ∪ e from Set.subset_union_left))
      (eq.2.1 ▸ (show B ⊆ B ∪ f from Set.subset_union_left))
  have sub : U.image P ∪ V.image P ⊆ mids D T e ×ˢ (mids D T f ×ˢ mids D T g) := by
    have s : ∀ Z, (triRows D Z T e f g).image P ⊆
        mids D T e ×ˢ (mids D T f ×ˢ mids D T g) := by
      intro Z
      apply Finset.image_subset_iff.mpr
      intro A ha
      obtain ⟨_,h₁,h₂,h₃⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_product.mpr ⟨h₁,Finset.mem_product.mpr ⟨h₂,h₃⟩⟩
    exact Finset.union_subset (s X) (s Y)
  have h := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn injX,
    Finset.card_image_of_injOn injY,Finset.card_product,Finset.card_product,← Nat.mul_assoc] at h
  unfold triCost excess3
  rw [← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      nsmul_eq_mul,nsmul_eq_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (le_max_left _ _)
  exact_mod_cast h

def fpBoth (D : Finset (Set α)) (T e f A : Set α) : ℚ :=
  fpFlag D T e f A + fpFlag D T f e A

theorem fpPos (D : Finset (Set α)) (T e f A : Set α) : 0 ≤ fpFlag D T e f A := by
  unfold fpFlag
  split
  · exact (pwBounds _).1
  · exact le_rfl

theorem fpFromFull (he : A ⊆ e) (hf : ¬ A ⊆ f) :
    fpFlag D T e f A = sideW D T f A := by simp [fpFlag,sideW,he,hf]

theorem weightOutside (hu : ¬ A ⊆ e) (hn : A ∪ e ∉ mids D T e) :
    sideW D T e A = 0 := by simp [sideW,hu,hn]

theorem Axes.triRow (a : Axes D T e f g) (b : Board D X Y T)
    (hy : AllPairs Y T e f g) (ha : A ∈ X) :
    rowW D T e f g A ≤ 1 + fpBoth D T e f A + fpBoth D T f g A +
      fpBoth D T g e A + triCost D T e f g A := by
  have p := fpPos D T e f A
  have q := fpPos D T f e A
  have r := fpPos D T f g A
  have s := fpPos D T g f A
  have u := fpPos D T g e A
  have v := fpPos D T e g A
  have n : 0 ≤ triCost D T e f g A := by
    unfold triCost triCharge
    split
    · exact le_max_left _ _
    · exact le_rfl
  unfold rowW fpBoth
  by_cases he : A ⊆ e
  · have h₁ := fpFromFull (T:=T) (D:=D) he (fun t => a.noFF b hy.1 ha he t)
    have h₂ := fpFromFull (T:=T) (D:=D) he (fun t => a.rot.rot.noFF b hy.2.2 ha t he)
    linarith [sideOne D T e A]
  by_cases hf : A ⊆ f
  · have h₁ := fpFromFull (T:=T) (D:=D) hf he
    have h₂ := fpFromFull (T:=T) (D:=D) hf (fun t => a.rot.noFF b hy.2.1 ha hf t)
    linarith [sideOne D T f A]
  by_cases hg : A ⊆ g
  · have h₁ := fpFromFull (T:=T) (D:=D) hg he
    have h₂ := fpFromFull (T:=T) (D:=D) hg hf
    linarith [sideOne D T g A]
  have ee := sideHalf (D:=D) (T:=T) he
  have ff := sideHalf (D:=D) (T:=T) hf
  have gg := sideHalf (D:=D) (T:=T) hg
  by_cases pe : A ∪ e ∈ mids D T e
  · by_cases pf : A ∪ f ∈ mids D T f
    · by_cases pg : A ∪ g ∈ mids D T g
      · have w := show triMark D T e f g A from ⟨pe,pf,pg⟩
        simp only [sideW,if_neg he,if_neg hf,if_neg hg,if_pos pe,if_pos pf,if_pos pg,
          triCost,if_pos w,triCharge]
        linarith [le_max_right 0 (pw (mids D T e).card + pw (mids D T f).card + pw (mids D T g).card - 1)]
      · linarith [weightOutside hg pg]
    · linarith [weightOutside hf pf]
  · linarith [weightOutside he pe]

def fpSum (D Z : Finset (Set α)) (T e f : Set α) : ℚ :=
  ∑ A ∈ Z, fpBoth D T e f A

theorem Axes.scaleFP (a : Axes D T e f g) (b : Board D X Y T)
    (hy : AllPairs Y T e f g) :
    fpSum D X T e f ≤ max 1 ((mids D T g).card:ℚ) * pairPay D X T e f := by
  unfold fpSum fpBoth pairPay
  rw [Finset.sum_add_distrib,mul_add]
  exact add_le_add (a.fpMany b (usesSwap hy.2.2)) (a.flip.fpMany b hy.2.1)

theorem Axes.fpBound (a : Axes D T e f g) (b : Board D X Y T)
    (hx : AllPairs X T e f g) (hy : AllPairs Y T e f g) :
    fpSum D X T e f + fpSum D Y T e f ≤
        max 1 ((mids D T g).card:ℚ) * twoCap (mids D T e).card (mids D T f).card := by
  refine (add_le_add (a.scaleFP b hy) (a.scaleFP b.swap hx)).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (a.bothPay b hx.1 hy.1) (le_trans zero_le_one (le_max_left _ _))

theorem Axes.triTotal (a : Axes D T e f g) (b : Board D X Y T)
    (hy : AllPairs Y T e f g) :
    totalW D X T e f g ≤ (X.card:ℚ) + fpSum D X T e f + fpSum D X T f g +
      fpSum D X T g e + ∑ A ∈ X, triCost D T e f g A := by
  have z := Finset.sum_le_sum (s:=X) (fun A ha => a.triRow b hy ha)
  simpa only [totalW,fpSum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] using z

theorem Axes.allBudget (a : Axes D T e f g) (b : Board D X Y T)
    (hx : AllPairs X T e f g) (hy : AllPairs Y T e f g)
    (eq : X.card = Y.card)
    (nonempty : 1 ≤ (mids D T e).card+(mids D T f).card+(mids D T g).card)
    (hr : 5 + ((mids D T e).card:ℚ) + (mids D T f).card + (mids D T g).card ≤ X.card) :
    totalW D X T e f g + totalW D Y T e f g <
      3*X.card + margin (mids D T e).card (mids D T f).card (mids D T g).card := by
  have k := a.triTotal b.swap hx
  rw [← eq] at k
  have z := a.rot.rot.fpBound b hx.rot.rot hy.rot.rot
  rw [show twoCap (mids D T g).card (mids D T e).card = twoCap (mids D T e).card (mids D T g).card
    by unfold twoCap;rw [add_comm]] at z
  refine lt_of_le_of_lt ?_ (allMixedBudget nonempty hr)
  linarith [a.triTotal b hy,a.triSum b,a.fpBound b hx hy,a.rot.fpBound b hx.rot hy.rot]

end
end F3

/-! Two shared pairs. Use threshold 3/2 on the complete side and one on the other. -/

namespace F3
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y : Finset (Set α)} {T A B : Set α}
variable {e f g : Set α} {F N Z : Finset (Set α)}

theorem labPayPos : 0 ≤ labPay D Z T e f :=
  mul_nonneg (Nat.cast_nonneg _) (pwBounds _).1
theorem labPayBase : labPay D Z T e f ≤ hit (mids D T f).card := by
  have u := Finset.card_le_card (labelsAll D Z T e f)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u) (pwBounds _).1).trans (pwBounds _).2.2.1.le

theorem Axes.labLimit (a : Axes D T e f g) (b : Board D X Y T) (hy : uses Y T e f) :
    labPay D X T e f ≤ remW (mids D T f).card :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (a.labShort b hy)) (pwBounds _).1).trans (remW_eq _).le

def fanW (D : Finset (Set α)) (T e f g A : Set α) :=
  2 * fpFlag D T e f A * fpFlag D T e g A

theorem fanPos : 0 ≤ fanW D T e f g A :=
  mul_nonneg (mul_nonneg (by norm_num) (fpPos _ _ _ _ _)) (fpPos _ _ _ _ _)

theorem fanRow (he : A ⊆ e) (hf : ¬ A ⊆ f) (hg : ¬ A ⊆ g) :
    rowW D T e f g A ≤ 3/2 + fanW D T e f g A := by
  have u := sub_nonneg.mpr (sideHalf (D:=D) (T:=T) hf)
  have v := sub_nonneg.mpr (sideHalf (D:=D) (T:=T) hg)
  unfold rowW fanW
  rw [fpFromFull he hf,fpFromFull he hg]
  linarith [mul_nonneg u v,sideOne D T e A]

theorem Axes.fanSum (a : Axes D T e f g) (hr : Ref D Z) :
    ∑ A ∈ Z, fanW D T e f g A ≤ 2 * labPay D Z T e f * labPay D Z T e g := by
  let U := Z.filter fun A => A ⊆ e ∧ A ∪ f ∈ mids D T f ∧ A ∪ g ∈ mids D T g
  let φ := fun A : Set α => (A ∪ f,A ∪ g)
  have inj : Set.InjOn φ (U : Set (Set α)) := by
    intro A ha B hb eq
    obtain ⟨hA,ae,_⟩ := Finset.mem_filter.mp (show A ∈ U from ha)
    obtain ⟨hB,be,_⟩ := Finset.mem_filter.mp (show B ∈ U from hb)
    exact a.unique hr hA hB
      ((Set.union_eq_self_of_subset_left ae).trans (Set.union_eq_self_of_subset_left be).symm)
      (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  have sub : U.image φ ⊆ labels D Z T e f ×ˢ labels D Z T e g := by
    apply Finset.image_subset_iff.mpr
    intro A ha
    obtain ⟨h,he,hf,hg⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hf,A,h,he,rfl⟩,
      Finset.mem_filter.mpr ⟨hg,A,h,he,rfl⟩⟩
  have u := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,Finset.card_product] at u
  let v := 2 * pw (mids D T f).card * pw (mids D T g).card
  have pos : 0 ≤ v :=
    mul_nonneg (mul_nonneg (by norm_num) (pwBounds _).1) (pwBounds _).1
  have eq : ∑ A ∈ Z, fanW D T e f g A = ∑ _A ∈ U, v := by
    unfold U
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro A _
    by_cases he : A ⊆ e <;> by_cases hf : A ∪ f ∈ mids D T f <;>
      by_cases hg : A ∪ g ∈ mids D T g <;> simp [fanW,fpFlag,v,he,hf,hg]
  rw [eq,Finset.sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u) pos)
  unfold labPay v
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

def doubleW (D : Finset (Set α)) (T e f g A : Set α) : ℚ :=
  if A ⊆ f ∧ A ⊆ g then 1/2 + sideW D T e A else 0

theorem Axes.doubleSum (a : Axes D T e f g) (b : Board D X Y T) (hy : uses Y T e f) :
    ∑ A ∈ X, doubleW D T e f g A ≤
      1/2 + (((mids D T e).card-1 : ℕ):ℚ)/2 + remW (mids D T e).card := by
  let U := X.filter fun A => A ⊆ f ∧ A ⊆ g
  have sub : U ⊆ X := Finset.filter_subset _ _
  have inj : Set.InjOn (fun A => A ∪ e) (U : Set (Set α)) :=
    projection a.rot.cv (fun L hL M hM => b.refX L (sub hL) M (sub hM))
      (fun _ h => (Finset.mem_filter.mp h).2.1) (fun _ h => (Finset.mem_filter.mp h).2.2)
  have small : U.image (fun A => A ∪ e) ⊆ insert T (labels D X T f e) := by
    apply Finset.image_subset_iff.mpr
    intro A ha
    obtain ⟨hA,hf,hg⟩ := Finset.mem_filter.mp ha
    by_cases h : A ∪ e = T
    · exact Finset.mem_insert.mpr (.inl h)
    rcases a.classify b hA h with t|t
    · exact (a.notThree b hA t hf hg).elim
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨t,A,hA,hf,rfl⟩))
  have l : U.card ≤ ((mids D T e).card-1) + 1 := by
    rw [← Finset.card_image_of_injOn inj]
    exact (Finset.card_le_card small).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add (a.flip.labShort b (usesSwap hy)) le_rfl))
  have w : ∑ A ∈ U, sideW D T e A ≤ remW (mids D T e).card := by
    have eq : ∑ A ∈ U, sideW D T e A = ∑ A ∈ X, bonus D T f g e A := by
      unfold U
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro A hA
      by_cases h : A ⊆ f ∧ A ⊆ g
      · rw [if_pos h,bonusFull h.1 h.2 (fun t => a.notThree b hA t h.1 h.2)]
      · rw [if_neg h]
        exact (if_neg (fun t => h ⟨t.1,t.2.1⟩) : bonus D T f g e A = 0).symm
    rw [eq]
    exact (a.bonusPay b.refX).trans (a.flip.labLimit b (usesSwap hy))
  have t : (U.card:ℚ) ≤ (((mids D T e).card-1 : ℕ):ℚ) + 1 := by exact_mod_cast l
  unfold doubleW
  rw [← Finset.sum_filter]
  change ∑ A ∈ U, (1/2 + sideW D T e A) ≤ _
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  linarith

theorem Axes.starRow (a : Axes D T e f g) (b : Board D X Y T)
    (hf : uses Y T e f) (hg : uses Y T e g) (ha : A ∈ X) :
    rowW D T e f g A ≤ 3/2 + doubleW D T e f g A +
      fanW D T e f g A + fanW D T f g e A + fanW D T g e f A := by
  have p : 0 ≤ fanW D T e f g A := fanPos
  have q : 0 ≤ fanW D T f g e A := fanPos
  have r : 0 ≤ fanW D T g e f A := fanPos
  have s : 0 ≤ doubleW D T e f g A := by
    unfold doubleW
    split
    · linarith [sidePos D T e A]
    · exact le_rfl
  by_cases t : A ⊆ f ∧ A ⊆ g
  · unfold rowW doubleW
    rw [if_pos t]
    linarith [sideOne D T f A,sideOne D T g A]
  by_cases he : A ⊆ e
  · have h := fanRow (D:=D) (T:=T) he (fun u => a.noFF b hf ha he u)
      (fun u => a.rot.rot.noFF b (usesSwap hg) ha u he)
    linarith
  by_cases h₁ : A ⊆ f
  · have h := fanRow (D:=D) (T:=T) h₁ (fun u => t ⟨h₁,u⟩) he
    unfold rowW at h ⊢
    linarith
  by_cases h₂ : A ⊆ g
  · have h := fanRow (D:=D) (T:=T) h₂ he h₁
    unfold rowW at h ⊢
    linarith
  unfold rowW
  linarith [sideHalf (T:=T) (D:=D) he,sideHalf (T:=T) (D:=D) h₁,sideHalf (T:=T) (D:=D) h₂]

theorem Axes.starX (a : Axes D T e f g) (b : Board D X Y T)
    (hf : uses Y T e f) (hg : uses Y T e g) :
    totalW D X T e f g ≤ 3/2 * X.card + 1/2 + (((mids D T e).card-1:ℕ):ℚ)/2 +
      remW (mids D T e).card + 2*remW (mids D T f).card*remW (mids D T g).card +
      2*remW (mids D T e).card*(hit (mids D T f).card+hit (mids D T g).card) := by
  have m := Finset.sum_le_sum (s:=X) (fun A ha => a.starRow b hf hg ha)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at m
  have scale : ∀ x y u v : ℚ, 0 ≤ x → 0 ≤ y → x ≤ u → y ≤ v → 2*x*y ≤ 2*u*v := by
    intro x y u v hx hy l k
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul l k hy (hx.trans l)) (by norm_num)
  have i := (a.fanSum b.refX).trans (scale _ _ _ _ labPayPos labPayPos
    (a.labLimit b hf) (a.rot.rot.flip.labLimit b hg))
  have j := (a.rot.fanSum b.refX).trans (scale _ _ _ _ labPayPos labPayPos
    labPayBase (a.flip.labLimit b (usesSwap hf)))
  have k := (a.rot.rot.fanSum b.refX).trans (scale _ _ _ _ labPayPos labPayPos
    (a.rot.rot.labLimit b (usesSwap hg)) labPayBase)
  unfold totalW
  linarith [a.doubleSum b hf]

theorem Axes.starY (a : Axes D T e f g) (b : Board D X Y T) (hx : AllPairs X T e f g)
    (h : ¬ uses Y T f g) :
    totalW D Y T e f g ≤ (Y.card:ℚ) + 2*remW (mids D T e).card +
      remW (mids D T f).card + remW (mids D T g).card := by
  have hy : Thin Y T e f g := by
    intro A ha
    by_contra! z
    exact h ⟨A,ha,z.2.1,z.2.2⟩
  have l := hy.total a
  rw [a.rot.noEdge h] at l
  have m := hy.pay a b.refY
  have n := hy.rot.rot.pay a.rot.rot b.refY
  rw [a.ffZero b.swap hx.1] at m
  rw [a.rot.rot.ffZero b.swap hx.2.2] at n
  unfold pairPay at m n
  linarith [a.labLimit b.swap hx.1,a.flip.labLimit b.swap (usesSwap hx.1),
    a.rot.rot.labLimit b.swap hx.2.2,a.rot.rot.flip.labLimit b.swap (usesSwap hx.2.2)]

theorem Axes.starBudget (a : Axes D T e f g) (b : Board D X Y T) (hx : AllPairs X T e f g)
    (hf : uses Y T e f) (hg : uses Y T e g) (h : ¬ uses Y T f g)
    (eq : X.card = Y.card)
    (hr : 5 + ((mids D T e).card:ℚ) + (mids D T f).card + (mids D T g).card ≤ X.card) :
    totalW D X T e f g + totalW D Y T e f g <
      3*X.card + margin (mids D T e).card (mids D T f).card (mids D T g).card := by
  have v := a.starY b hx h
  rw [← eq] at v
  exact lt_of_le_of_lt (add_le_add (a.starX b hf hg) v) (twoMixedBudget hr)

end
end F3

/-! Rotate the axes and exchange the two sides to exhaust the possible supports. -/

namespace F3
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y : Finset (Set α)} {T A B : Set α}
variable {e f g : Set α} {F N Z : Finset (Set α)}

theorem notAllThin (h : ¬ AllPairs Z T e f g) : Thin Z T e f g := by
  intro A ha
  by_contra! t
  exact h ⟨⟨A,ha,t.1,t.2.1⟩,⟨A,ha,t.2.1,t.2.2⟩,⟨A,ha,t.2.2,t.1⟩⟩

theorem Axes.someEdge (a : Axes D T e f g) (b : Board D X Y T) :
    uses Y T e f ∨ uses Y T f g ∨ uses Y T g e := by
  have w := manyWide ⟨e,a.E⟩ b.ceiling
    (fun A ha M hm => b.joinY A ha M (Finset.mem_filter.mp hm).1) b.refY
  have lt := b.sizeY
  obtain ⟨A,hA⟩ := Finset.card_pos.mp (show 0 < (Y.filter fun A => 2 ≤ (supp D T A).card).card by omega)
  obtain ⟨ha,hw⟩ := Finset.mem_filter.mp hA
  have mem : ∀ U ∈ supp D T A, U = e ∨ U = f ∨ U = g := by
    intro U hu
    have m := (Finset.mem_filter.mp hu).1
    obtain ⟨hd,h⟩ := Finset.mem_filter.mp m
    rcases a.cv U hd with i|j|k
    · exact .inl (h e a.eD i).symm
    · exact .inr (.inl (h f a.rot.eD j).symm)
    · exact .inr (.inr (h g a.rot.rot.eD k).symm)
  obtain ⟨U,hu,V,hv,ne⟩ := Finset.one_lt_card.mp (show 1 < (supp D T A).card by omega)
  have n := (Finset.mem_filter.mp hu).2
  have k := (Finset.mem_filter.mp hv).2
  rcases mem U hu with rfl|rfl|rfl <;> rcases mem V hv with rfl|rfl|rfl
  all_goals first
    | exact (ne rfl).elim
    | exact .inl ⟨A,ha,n,k⟩
    | exact .inl ⟨A,ha,k,n⟩
    | exact .inr (.inl ⟨A,ha,n,k⟩)
    | exact .inr (.inl ⟨A,ha,k,n⟩)
    | exact .inr (.inr ⟨A,ha,n,k⟩)
    | exact .inr (.inr ⟨A,ha,k,n⟩)

structure Challenge (D X Y : Finset (Set α)) (T e f g : Set α) : Prop where
  board : Board D X Y T
  axes : Axes D T e f g
  eq : X.card = Y.card
  nz : 1 ≤ (mids D T e).card + (mids D T f).card + (mids D T g).card
  nr : 5 + (mids D T e).card + (mids D T f).card + (mids D T g).card ≤ X.card
  need : 3*X.card + margin (mids D T e).card (mids D T f).card (mids D T g).card ≤
    totalW D X T e f g + totalW D Y T e f g

theorem totalRot (D Z : Finset (Set α)) (T e f g : Set α) :
    totalW D Z T f g e = totalW D Z T e f g := by
  apply Finset.sum_congr rfl
  intro A _
  unfold rowW
  ring

theorem Challenge.rot (c : Challenge D X Y T e f g) : Challenge D X Y T f g e := by
  obtain ⟨b,a,h,u,v,n⟩ := c
  refine ⟨b,a.rot,h,by omega,by omega,?_⟩
  rw [totalRot D X T e f g,totalRot D Y T e f g]
  unfold margin at n ⊢
  linarith

theorem Challenge.swap (c : Challenge D X Y T e f g) : Challenge D Y X T e f g := by
  obtain ⟨b,a,h,u,v,n⟩ := c
  refine ⟨b.swap,a,h.symm,u,by omega,?_⟩
  rw [← h,add_comm (totalW D Y T e f g)]
  exact n

theorem Challenge.hr (c : Challenge D X Y T e f g) :
    5 + ((mids D T e).card:ℚ) + (mids D T f).card + (mids D T g).card ≤ X.card := by
  exact_mod_cast c.nr

theorem Challenge.only (c : Challenge D X Y T e f g) (x : AllPairs X T e f g)
    (p : uses Y T e f) (q : ¬ uses Y T f g) (r : ¬ uses Y T g e) : False :=
  (not_lt.mpr c.need) (Isolated.budget ⟨q,r⟩ c.axes c.board x.1 p c.eq c.nr)

theorem Challenge.star (c : Challenge D X Y T e f g) (x : AllPairs X T e f g)
    (p : uses Y T e f) (q : ¬ uses Y T f g) (r : uses Y T g e) : False :=
  (not_lt.mpr c.need) (c.axes.starBudget c.board x p (usesSwap r) q c.eq c.hr)

theorem Challenge.allX (c : Challenge D X Y T e f g) (x : AllPairs X T e f g) : False := by
  by_cases p : uses Y T e f <;> by_cases q : uses Y T f g <;> by_cases r : uses Y T g e
  · exact (not_lt.mpr c.need) (c.axes.allBudget c.board x ⟨p,q,r⟩ c.eq c.nz c.hr)
  · exact c.rot.star x.rot q r p
  · exact c.star x p q r
  · exact c.only x p q r
  · exact c.rot.rot.star x.rot.rot r p q
  · exact c.rot.only x.rot q r p
  · exact c.rot.rot.only x.rot.rot r p q
  · exact ((c.axes.someEdge c.board).resolve_left p).elim q r

theorem Challenge.impossible (c : Challenge D X Y T e f g) : False := by
  by_cases h : AllPairs X T e f g
  · exact c.allX h
  by_cases k : AllPairs Y T e f g
  · exact c.swap.allX k
  exact (not_lt.mpr c.need) (c.axes.noTriangle c.board (notAllThin h) (notAllThin k) c.eq c.hr)

end
end F3

/-! Combine the lower bound on omissions with the four upper bounds. -/

namespace F3
open scoped Classical
noncomputable section
variable {α : Type*} {D X Y : Finset (Set α)} {T A B : Set α}
variable {e f g : Set α} {F N Z : Finset (Set α)}
theorem frankl (F : Finset (Set α)) (x y : α) (m t : ℕ) (hm : 5 ≤ m)
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + 1 → X.card = m + 1 + t → Y.card = m + 1 + t → D.card = m →
    Ref D X → Ref D Y →
    (∀ a ∈ mins D, ∀ b ∈ mins D, a ≠ b → ∀ R ∈ D, R ⊆ a ∪ b) →
    (¬ ∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z) →
    (mins D).card = 3 →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2 + t ≤ (F.filter fun A => z ∈ A).card := by
  intro N X Y D n a b d hrX hrY hp hn h3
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
  obtain ⟨e,f,g,hef,heg,hfg,heq⟩ := Finset.card_eq_three.mp h3
  have he : e ∈ mins D := by simp [heq]
  have hf : f ∈ mins D := by simp [heq]
  have hg : g ∈ mins D := by simp [heq]
  have hmin : ∀ W ∈ D, e ⊆ W ∨ f ⊆ W ∨ g ⊆ W := by
    intro W hW
    obtain ⟨a,ha,haw⟩ := below hW
    simp only [heq, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> tauto
  have ed := (Finset.mem_filter.mp he).1
  have fd := (Finset.mem_filter.mp hf).1
  have ht := joinD _ (hD ed) _ fd
  have hmax := hp e he f hf hef
  have rare : ∀ K ∈ D, ∀ z ∉ K, (F.filter fun A => z ∈ A).card < 2*m+2+t := by
    intro K hk z hz
    obtain ⟨_,kx,ky⟩ := Finset.mem_filter.mp hk
    exact bad z (fun h => hz (h.symm ▸ kx)) (fun h => hz (h.symm ▸ ky))
  have proper : ∀ U ∈ mins D, U ⊂ e ∪ f := by
    intro U hU
    have u := Finset.mem_filter.mp hU
    refine ⟨hmax _ u.1,?_⟩
    intro k
    exact hef ((u.2 _ ed ((hmax _ ed).trans k)).trans (u.2 _ fd ((hmax _ fd).trans k)).symm)
  have ax : Axes D (e ∪ f) e f g :=
    ⟨he,hf,hg,hef,hfg,heg.symm,proper e he,proper f hf,proper g hg,hmin⟩
  have bd : Board D X Y (e ∪ f) :=
    ⟨ht,hmax,hp,hxy,(fun A ha => joinD _ (hX ha)),(fun B hb => joinD _ (hY hb)),
      hrX,hrY,by omega,by omega⟩
  have sh := shapeSize ht hmax hp he hf hg hef heg hfg hmin
  have part : F \ D = X ∪ Y ∪ N := by
    ext A
    simp only [Finset.mem_sdiff,Finset.mem_union,N,D,X,Y,Finset.mem_filter]
    tauto
  have dis : Disjoint X Y ∧ Disjoint (X ∪ Y) N := by
    simp only [Finset.disjoint_left,Finset.mem_union,N,X,Y,Finset.mem_filter]
    grind
  have separate : totalW D (F \ D) (e ∪ f) e f g =
      totalW D X (e ∪ f) e f g + totalW D Y (e ∪ f) e f g + totalW D N (e ∪ f) e f g := by
    unfold totalW
    rw [part,Finset.sum_union dis.2,Finset.sum_union dis.1]
  have e₀ := sideLower ht hmax hp hn he (proper e he) joinD sz rare
  have f₀ := sideLower ht hmax hp hn hf (proper f hf) joinD sz rare
  have g₀ := sideLower ht hmax hp hn hg (proper g hg) joinD sz rare
  have nt : (N.card:ℚ) + (X.card:ℚ) = ((2*m + 2 + t : ℕ):ℚ) := by
    exact_mod_cast (show N.card + X.card = 2*m + 2 + t by omega)
  apply Challenge.impossible (D:=D) (X:=X) (Y:=Y) (T:=e ∪ f) (e:=e) (f:=f) (g:=g)
  refine ⟨bd,ax,by omega,by omega,by omega,?_⟩
  refine needBudget ?_ ?_ (neitherHigh hmin rN)
  · exact_mod_cast (show N.card = 5 + (mids D (e ∪ f) e).card +
        (mids D (e ∪ f) f).card + (mids D (e ∪ f) g).card by omega)
  · rw [← separate,nt]
    simp only [totalW,rowW,Finset.sum_add_distrib]
    linarith only [e₀,f₀,g₀]

end
end F3

theorem OMA.solution : OMA.R_wp_frankl_conjecture_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro α F x y m t hc _ hm N X Y D n a b d _ _ _ _ _ hrX hrY _ _ hn E _ _ h3 _ _ hp
  exact F3.frankl F x y m t hm hc n a b d hrX hrY hp hn h3
