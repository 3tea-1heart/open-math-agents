import OMAReductions.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H1_R1
-- Source and credit: @cenyejinxi for the registered problem, @qtyan0721 for PR #381910.
-- The parent sketch in PR #376869 and the research archive suggested signed squares,
-- transpositions and a permutation network. Here a separate input/output potential,
-- fresh triples, a two-cover selector and recursive population splitting suffice.
-- OpenAI Codex constructed the argument and the Lean proof. No claim of priority.
-- A related asymptotic spread result is Theorem 1.10 of arXiv:2206.14472.
-- All estimates below are proved here for the explicit threshold in H1.

-- Regular subboards and explicit expansion bounds.

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
abbrev Board (X : Type) := X → Finset X
variable {X I K : Type} [DecidableEq X]

def loadAt (A : I → Finset X) (U : Finset I) (y : X) :=
  (U.filter (fun i => y∈A i)).card
def rect (A : I → Finset X) (U : Finset I) (T : Finset X) :=
  ∑ x ∈ U, (A x ∩ T).card
lemma rotate (A : I → Finset X) (U : Finset I) (T : Finset X) :
    rect A U T = ∑ y ∈ T, loadAt A U y := by
  unfold rect loadAt
  simp_rw [show ∀ x, A x ∩ T=T.filter (fun y => y∈A x) by intro x;ext; simp [and_comm],
    Finset.card_filter]
  rw [Finset.sum_comm]

lemma total [Fintype X] (A : I → Finset X) (U : Finset I) :
    ∑ y, loadAt A U y = ∑ x∈U, (A x).card := by
  rw [← rotate]
  simp [rect]
lemma sum_fixed [Fintype X] (A : I → Finset X) (U : Finset I) (d : ℕ)
    (h : ∀ x∈U, (A x).card=d) : ∑ y, loadAt A U y = U.card*d := by
  rw [total,Finset.sum_congr rfl h,Finset.sum_const,smul_eq_mul]

lemma load_le {A B : I → Finset X} {U V : Finset I} (hs : U⊆V)
    (h : ∀ i ∈ U, A i⊆B i) (y : X) : loadAt A U y ≤ loadAt B V y := by
  apply Finset.card_le_card
  intro i hi;obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hs a,h i a b⟩

lemma squeeze {A : I → Finset X} (U : Finset I) (y : X) : loadAt A U y ≤ U.card :=
  Finset.card_filter_le ..

lemma load_union [DecidableEq I] (A : I → Finset X) {U V : Finset I}
    (h : Disjoint U V) (y : X) :
    loadAt A (U ∪ V) y = loadAt A U y + loadAt A V y := by
  unfold loadAt
  rw [Finset.filter_union,Finset.card_union_of_disjoint (h.mono
    (Finset.filter_subset ..) (Finset.filter_subset ..))]

lemma load_diff (A B : I → Finset X) (U : Finset I) (h : ∀ x ∈ U, B x ⊆ A x) (y : X) :
    loadAt (fun x => A x \ B x) U y + loadAt B U y = loadAt A U y := by
  let r := U.filter (fun x => y∈A x)
  let s := U.filter (fun x => y∈B x)
  have hs : s ⊆ r := fun x hx => by
    obtain ⟨u,v⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨u,h x u v⟩
  classical
  have he : U.filter (fun x => y∈A x \ B x) = r \ s := by
    ext x;simp only [mem_filter,mem_sdiff,r,s];grind
  unfold loadAt
  rw [he]
  exact Finset.card_sdiff_add_card_eq_card hs

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X I : Type} [Fintype I] [DecidableEq X]

theorem quotas (N : I → Finset X) (k : I → ℕ)
    (h : ∀ S : Finset I, ∑ i∈S, k i ≤ (S.biUnion N).card) :
    ∃ f : I → Finset X, (∀ i, f i ⊆ N i ∧ (f i).card=k i) ∧
      ∀ i j, i≠j → Disjoint (f i) (f j) := by
  classical
  let J := Σ i, Fin (k i)
  let family := fun a : J => N a.1
  have hh (S : Finset J) : S.card ≤ (S.biUnion family).card := by
    let T := S.image Sigma.fst
    have sub : S ⊆ T.sigma (fun i => (univ : Finset (Fin (k i)))) :=
      fun a ha => mem_sigma.mpr ⟨mem_image_of_mem _ ha,mem_univ _⟩
    apply (card_le_card sub).trans
    rw [card_sigma]
    simp only [card_univ,Fintype.card_fin]
    apply (h T).trans
    apply card_le_card
    intro x hx;obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨a,ha,hy⟩
  obtain ⟨g,hg,mg⟩ := (all_card_le_biUnion_card_iff_existsInjective' family).mp hh
  refine ⟨fun i => univ.image (fun a => g ⟨i,a⟩),fun i => ⟨?_,?_⟩,?_⟩
  · intro x hx;obtain ⟨a,_,rfl⟩ := mem_image.mp hx; exact mg _
  · rw [card_image_of_injective,card_univ,Fintype.card_fin]
    intro a b e; exact eq_of_heq (Sigma.mk.inj (hg e)).2
  intro i j hne;apply disjoint_left.mpr
  intro x hx hy;obtain ⟨a,_,rfl⟩ := mem_image.mp hx;obtain ⟨b,_,he⟩ := mem_image.mp hy
  exact hne (congrArg Sigma.fst (hg he.symm))

variable [Fintype X]
def lanes (A : Board X) (C : Finset X) : X ⊕ X → Finset (X×X)
  | .inl x => {x} ×ˢ (A x)
  | .inr y => (C.filter fun x => y∈A x) ×ˢ {y}

omit [Fintype X] in
lemma lane_count (A : Board X) (C : Finset X) (T : Finset (X⊕X))
    (U V : Finset X) (hu : U ⊆ T.toLeft) (hv : V ⊆ T.toRight) :
    (∑x∈U, (A x \ V).card) + (∑ y∈V, loadAt A C y) ≤
       (T.biUnion (lanes A C)).card := by
  let L := fun x => ({x} : Finset X) ×ˢ (A x \ V)
  let R := fun y => (C.filter fun x => y∈A x) ×ˢ ({y} : Finset X)
  have hL : (U.biUnion L).card=∑x∈U, (A x \ V).card := by
    rw [card_biUnion];simp [L]
    intro x _ z _ e;apply disjoint_left.mpr
    intro u hu hv
    exact e ((mem_singleton.mp (mem_product.mp hu).1).symm.trans
      (mem_singleton.mp (mem_product.mp hv).1))
  have hR : (V.biUnion R).card=∑y∈V, loadAt A C y := by
    rw [card_biUnion];simp [R,loadAt]
    intro x _ z _ e;apply disjoint_left.mpr
    intro u hu hv
    exact e ((mem_singleton.mp (mem_product.mp hu).2).symm.trans
      (mem_singleton.mp (mem_product.mp hv).2))
  have dis : Disjoint (U.biUnion L) (V.biUnion R) := by
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hu
    obtain ⟨y,hy,he⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp (mem_product.mp hx).2).2
      ((mem_singleton.mp (mem_product.mp he).2).symm ▸ hy)
  rw [← hL,← hR,← card_union_of_disjoint dis]
  apply card_le_card
  intro u hm
  rcases mem_union.mp hm with h|h
  · obtain ⟨x,hx,he⟩ := mem_biUnion.mp h
    obtain ⟨s,t⟩ := mem_product.mp he
    exact mem_biUnion.mpr ⟨.inl x,mem_toLeft.mp (hu hx),
      mem_product.mpr ⟨s,(mem_sdiff.mp t).1⟩⟩
  obtain ⟨y,hy,he⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨.inr y,mem_toRight.mp (hv hy),he⟩

def CutRule (A : Board X) (C : Finset X) (d : ℕ) (b : X → ℕ) :=
    ∀ U ⊆ C, ∀ V : Finset X, U.card*d ≤
      (∑x∈U, (A x \ V).card) + ∑ y∈V, b y

lemma requested_lanes (A : Board X) (C : Finset X) (d : ℕ) (b : X → ℕ)
    (hb : ∀ y, b y≤loadAt A C y) (h : CutRule A C d b) :
    ∃ f : X ⊕ X → Finset (X×X),
      (∀ i, f i ⊆ lanes A C i ∧ (f i).card =
        Sum.elim (fun x => if x∈C then d else 0) (fun y => loadAt A C y-b y) i) ∧
      ∀ i j, i≠j → Disjoint (f i) (f j) := by
  apply quotas
  intro T
  let U := T.toLeft.filter (fun x => x∈C)
  let V := T.toRight
  rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp only [Sum.elim_inl,Sum.elim_inr,← sum_filter,sum_const,smul_eq_mul]
  apply le_trans _ (lane_count A C T U V (filter_subset ..) (Subset.refl _))
  have hw := h U (fun _ e => (mem_filter.mp e).2) V
  have he : (∑ y∈V, (loadAt A C y-b y)) + ∑ y∈V, b y = ∑ y∈V, loadAt A C y := by
    rw [← sum_add_distrib];exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (hb i))
  change U.card*d + (∑ y∈V, (loadAt A C y-b y)) ≤ _
  omega


theorem fill_from_cut (A : Board X) (C : Finset X) (d : ℕ) (b : X → ℕ)
    (hb : ∀ y, b y≤loadAt A C y) (h : CutRule A C d b)
    (ht : ∑ y,b y=C.card*d) :
    ∃ Y : Board X, (∀ x∈C, Y x ⊆ A x ∧ (Y x).card=d) ∧ ∀ y, loadAt Y C y=b y := by
  obtain ⟨f,hf,hd⟩ := requested_lanes A C d b hb h
  let Y : Board X := fun x => (f (.inl x)).image Prod.snd
  have xprop (x u) (hu : u∈f (.inl x)) : u.1=x ∧ u.2∈A x := by
    simpa only [lanes,mem_product,mem_singleton,mem_filter] using (hf _).1 hu
  have yprop (y u) (hu : u∈f (.inr y)) : (u.1∈C ∧ y∈A u.1) ∧ u.2=y := by
    simpa only [lanes,mem_product,mem_singleton,mem_filter] using (hf _).1 hu
  have hx (x) (hC : x∈C) : Y x⊆A x ∧ (Y x).card=d := by
    constructor
    · intro y hy;obtain ⟨u,hu,rfl⟩ := mem_image.mp hy; exact (xprop _ _ hu).2
    have e : (Y x).card=(f (.inl x)).card :=
      card_image_iff.mpr (fun u hu v hv w =>
        Prod.ext ((xprop _ _ hu).1.trans (xprop _ _ hv).1.symm) w)
    rw [e,(hf _).2];simp [hC]
  have hy (y : X) : loadAt Y C y ≤ b y := by
    let W := (f (.inr y)).image Prod.fst
    have cw : W.card=loadAt A C y-b y := by
      have e : W.card=(f (.inr y)).card :=
        card_image_iff.mpr (fun u hu v hv w =>
          Prod.ext w ((yprop _ _ hu).2.trans (yprop _ _ hv).2.symm))
      exact e.trans (hf _).2
    let V := C.filter fun x => y∈Y x
    have dis : Disjoint V W := by
      apply disjoint_left.mpr
      intro x hv hw
      obtain ⟨u,hu,e⟩ := mem_image.mp (mem_filter.mp hv).2
      obtain ⟨v,hv',ev⟩ := mem_image.mp hw
      have eq : u=v := Prod.ext ((xprop _ _ hu).1.trans ev.symm)
        (e.trans (yprop _ _ hv').2.symm)
      exact disjoint_left.mp (hd (.inl x) (.inr y) (by simp)) hu (eq.symm ▸ hv')
    have hs : V ∪ W ⊆ C.filter fun x => y∈A x := by
      intro x h'
      rcases mem_union.mp h' with a|a
      · obtain ⟨u,v⟩ := mem_filter.mp a
        exact mem_filter.mpr ⟨u,(hx _ u).1 v⟩
      obtain ⟨v,hv,rfl⟩ := mem_image.mp a
      exact mem_filter.mpr (yprop _ _ hv).1
    have le := card_le_card hs
    rw [card_union_of_disjoint dis,cw] at le
    change V.card+(loadAt A C y-b y) ≤ loadAt A C y at le
    change V.card≤b y
    omega
  exact ⟨Y,hx,fun y => (sum_eq_sum_iff_of_le (s:=univ) (fun i _ => hy i)).mp
    ((sum_fixed Y C d (fun x h => (hx x h).2)).trans ht.symm) y (mem_univ _)⟩

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [Fintype X] [DecidableEq X]

lemma dense_cut (A : Board X) (C : Finset X) (d e : ℕ) (b : X → ℕ)
    (he : 40 ≤ e) (hn : Fintype.card X ≤ d+e+10) (hd : ∀ x, (A x).card = d+e)
    (hb : ∀ y, b y ≤ loadAt A C y) (hl : ∀ y, C.card ≤ 4*b y)
    (ht : ∑ y,b y=C.card*d) : CutRule A C d b := by
  intro U hu V
  have basic (x) : d+e ≤ V.card + (A x \ V).card := by
    have z := card_le_card_sdiff_add_card (s:=A x) (t:=V)
    rw [hd] at z;omega
  by_cases h : V.card ≤ e
  · have h1 : ∑ _x ∈ U, d ≤ ∑ x ∈ U, (A x \ V).card :=
      sum_le_sum (fun x _ => by have := basic x;omega)
    rw [sum_const,smul_eq_mul] at h1
    exact h1.trans (Nat.le_add_right _ _)
  by_cases v : V.card ≤ e+10
  · have h1 : (∑ _x∈U,d) ≤ ∑ x ∈ U, ((A x \ V).card+10) :=
      sum_le_sum (fun x _ => by have := basic x;omega)
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul] at h1
    have w : (∑ _y∈V,C.card) ≤ ∑ y∈V, 4*b y := sum_le_sum (fun y _ => hl y)
    rw [sum_const,smul_eq_mul,← Finset.mul_sum] at w
    have u := Nat.mul_le_mul_right C.card (by omega : 40≤V.card)
    have z := card_le_card hu
    omega
  have wc : Vᶜ.card ≤ d := by rw [Finset.card_compl];omega
  have m : (∑ y∈Vᶜ,b y) ≤ rect A C Vᶜ := by
    rw [rotate]
    exact sum_le_sum (fun y _ => hb y)
  have r : rect A C Vᶜ = ∑ x∈C, (A x \ V).card := by
    unfold rect;exact sum_congr rfl (fun x _ => by rw [sdiff_eq_inter_compl])
  rw [r,← sum_sdiff hu] at m
  have l : ∑ x∈C \ U, (A x \ V).card ≤ ∑ _x∈C \ U, d := by
    apply sum_le_sum
    intro x _
    apply le_trans _ wc;apply card_le_card
    exact fun y hy => mem_compl.mpr (mem_sdiff.mp hy).2
  rw [sum_const,smul_eq_mul] at l
  have co := sum_compl_add_sum V b
  rw [ht] at co
  have p := congrArg (fun a => a*d) (card_sdiff_add_card_eq_card hu)
  simp only [add_mul] at p
  omega

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]

omit [Fintype X] in
lemma lightest (W : Finset X) (d : ℕ) (hd : d≤W.card) (u : X→ℕ) :
    ∃ S ⊆ W, S.card=d ∧ ∀ x∈S, ∀ y∈W, y∉S → u x≤u y := by
  let Z := W.powerset.filter fun T => T.card=d
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq hd
  have he : Z.Nonempty := ⟨A,mem_filter.mpr ⟨mem_powerset.mpr ha,hc⟩⟩
  obtain ⟨S,hs,hm⟩ := exists_min_image Z (fun T => ∑ x ∈ T, u x) he
  obtain ⟨hw,hk⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hw
  refine ⟨S,sub,hk,?_⟩
  intro x hx y hy hn
  have ny : y∉S.erase x := fun e => hn (mem_erase.mp e).2
  have t : insert y (S.erase x)∈Z := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hy ((erase_subset ..).trans sub)),?_⟩
    rw [card_insert_of_notMem ny,card_erase_of_mem hx]
    have := card_pos.mpr ⟨x,hx⟩;omega
  have a := hm _ t
  rw [sum_insert ny] at a
  have e := sum_erase_add S u hx
  omega

omit [Fintype X] in
lemma increment (Y : I → Finset X) (i : I) (U : Finset I) (hi : i∉U) (x : X) :
    loadAt Y (insert i U) x = loadAt Y U x + if x∈Y i then 1 else 0 := by
  by_cases h : x∈Y i
  · unfold loadAt;rw [filter_insert,if_pos h,card_insert_of_notMem,if_pos h]
    exact fun e => hi (mem_filter.mp e).1
  · simp [loadAt,filter_insert,h]

lemma choose_balanced (W : I → Finset X) (d : ℕ) (hw : ∀ i, d≤(W i).card)
    (U : Finset I) :
    ∃ Y : I → Finset X, (∀ i∈U,Y i⊆W i ∧ (Y i).card=d) ∧
      ∀ x y, loadAt Y U x ≤ loadAt Y U y + loadAt (fun i => (W i)ᶜ) U y + 1 := by
  induction U using Finset.induction_on with
  | empty => exact ⟨W,by simp,by simp [loadAt]⟩
  | @insert i U hi ih =>
    obtain ⟨Y,hy,lb⟩ := ih
    obtain ⟨S,hs,cs,minS⟩ := lightest (W i) d (hw i) (loadAt Y U)
    let Z := Function.update Y i S
    have zi : Z i=S := Function.update_self ..
    have zj (j) (hj : j∈U) : Z j=Y j := Function.update_of_ne
      (by rintro rfl;contradiction) _ _
    have eq (x) : loadAt Z U x=loadAt Y U x := by
      unfold loadAt
      exact congrArg card (filter_congr (fun j hj => by rw [zj _ hj]))
    refine ⟨Z,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with e|e
      · rw [e,zi];exact ⟨hs,cs⟩
      · rw [zj _ e];exact hy _ e
    intro x y
    rw [increment _ _ _ hi,increment _ _ _ hi,increment _ _ _ hi,eq,eq,zi]
    have h := lb x y
    by_cases hx : x∈S
    · by_cases h1 : y∈S
      · rw [if_pos hx,if_pos h1];omega
      by_cases h2 : y∈W i
      · have hle := minS _ hx _ h2 h1
        rw [if_pos hx];omega
      have h3 := mem_compl.mpr h2
      rw [if_pos hx,if_pos h3];omega
    · rw [if_neg hx];omega

omit [DecidableEq I] in
lemma near_half [Fintype I] (hi : Fintype.card I=256) (hn : 4000 ≤ Fintype.card X)
    {d : ℕ} (hd : 2*d ≤ Fintype.card X+1) (hl : Fintype.card X≤2*d+11)
    (Y W : I → Finset X) (hy : ∀ i, (Y i).card=d)
    (hw : ∀ y, loadAt (fun i => (W i)ᶜ) univ y≤10)
    (hb : ∀ x y, loadAt Y univ x ≤ loadAt Y univ y +
      loadAt (fun i => (W i)ᶜ) univ y + 1) (x : X) :
    116 ≤ loadAt Y univ x ∧ loadAt Y univ x ≤ 140 := by
  have p (y z) : loadAt Y univ y ≤ loadAt Y univ z + 11 := by
    have := hb y z
    have := hw z;omega
  have e := sum_fixed Y univ d (fun i _ => hy i)
  rw [card_univ,hi] at e
  constructor
  · by_contra h
    have l : (∑ y,loadAt Y univ y) ≤ ∑ _y : X, 126 :=
      sum_le_sum (fun y _ => by have := p y x;omega)
    rw [sum_const,card_univ,smul_eq_mul] at l;omega
  · by_contra h
    have l : (∑ _y : X,130) ≤ ∑ y,loadAt Y univ y :=
      sum_le_sum (fun y _ => by have := p x y;omega)
    rw [sum_const,card_univ,smul_eq_mul] at l;omega

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
abbrev Band (X : Type) (s : ℕ) := (Fin 256 × Fin s) ↪ X
variable {X : Type} [DecidableEq X] {s : ℕ}

def tissue (f : Band X s) (i : Fin 256) : Finset X :=
  univ.image fun a => f (i,a)
def zone (f : Band X s) : Finset X := univ.image f
@[simp] lemma zone_mem {f : Band X s} {x : X} : x∈zone f ↔ ∃ z, f z=x := by
  simp [zone]
@[simp] lemma tissue_mem {f : Band X s} {i} {x : X} :
    x∈tissue f i ↔ ∃ j, f (i,j)=x := by simp [tissue]
lemma zone_card (f : Band X s) : (zone f).card = 256*s := by
  rw [zone,card_image_of_injective _ f.injective]
  simp
lemma tissue_card (f : Band X s) (i) : (tissue f i).card = s := by
  rw [tissue,card_image_of_injective,card_univ,Fintype.card_fin]
  intro a b h;exact (Prod.mk.inj (f.injective h)).2

lemma band_load (f : Band X s) (Y : Board X) (L : Fin 256 → Finset X)
    (he : ∀ i j, Y (f (i,j))=L i) (y : X) :
    loadAt Y (zone f) y = loadAt L univ y * s := by
  let U := univ.filter (fun i => y∈L i)
  have e : ((zone f).filter (fun x => y∈Y x)) =
      (U ×ˢ (univ : Finset (Fin s))).image f := by
    ext x
    simp only [mem_filter,zone_mem,mem_image,U,mem_product,mem_univ,true_and,and_true]
    constructor
    · rintro ⟨⟨⟨i,j⟩,rfl⟩,h⟩
      rw [he] at h;exact ⟨(i,j),h,rfl⟩
    rintro ⟨⟨i,j⟩,h,rfl⟩
    exact ⟨⟨(i,j),rfl⟩,by rw [he];exact h⟩
  unfold loadAt
  rw [e,card_image_of_injective _ f.injective,card_product,card_univ,Fintype.card_fin]

variable [Fintype X]
def Regular (A : Board X) (d : ℕ) := (∀ x, (A x).card=d) ∧ ∀ y, loadAt A univ y=d
def patch (f : Band X s) (A : Board X) (i : Fin 256) :=
  (tissue f i).biUnion fun x => (A x)ᶜ

lemma patch_size (f : Band X s) (A : Board X) {m : ℕ} (h : Regular A m)
    (hn : Fintype.card X≤ m+10) (i) : (patch f A i).card ≤ s*10 := by
  apply card_biUnion_le.trans
  have hw (x : X) : (A x)ᶜ.card ≤ 10 := by rw [card_compl,h.1];omega
  simpa [tissue_card] using (sum_le_card_nsmul (tissue f i) _ 10 (fun x _ => hw x))

lemma patch_load (f : Band X s) (A : Board X) {m : ℕ} (h : Regular A m)
    (hn : Fintype.card X≤ m+10) (y : X) : loadAt (patch f A) univ y≤10 := by
  let S := univ.filter fun i => y∈patch f A i
  let T := univ.filter fun x => y∉A x
  have ht : T.card≤10 := by
    have e := card_filter_add_card_filter_not (s:=univ) (fun x => y∈A x)
    rw [card_univ] at e
    change loadAt A univ y + T.card=Fintype.card X at e
    rw [h.2] at e;omega
  have w (i : ↥S) : ∃ x, x∈tissue f i.val ∧ y∈(A x)ᶜ :=
    mem_biUnion.mp (mem_filter.mp i.property).2
  choose x hx using w
  let u : ↥S → ↥T := fun i => ⟨x i,mem_filter.mpr ⟨mem_univ _,mem_compl.mp (hx i).2⟩⟩
  have inj : Injective u := by
    intro i j e
    have eq : x i=x j := congrArg Subtype.val e
    obtain ⟨a,ha⟩ := tissue_mem.mp (hx i).1
    obtain ⟨b,hb⟩ := tissue_mem.mp (hx j).1
    exact Subtype.ext (Prod.mk.inj (f.injective (ha.trans (eq.trans hb.symm)))).1
  have z := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,Fintype.card_coe] at z
  exact z.trans ht

def Uniform (f : Band X s) (Y : Board X) :=
  ∀ i a b, Y (f (i,a))=Y (f (i,b))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem band_choice (f : Band X s) (A : Board X) {m d : ℕ} (h : Regular A m)
    (hn : Fintype.card X≤ m+10) (hn0 : 4000 ≤ Fintype.card X)
    (hz : 768*s ≤ Fintype.card X)
    (hd : 2*d≤Fintype.card X+1) (hl : Fintype.card X≤2*d+11) :
    ∃ Y : Board X, Uniform f Y ∧
      (∀ x ∈ zone f,Y x⊆A x ∧ (Y x).card=d) ∧
        ∀ y, 116*s ≤ loadAt Y (zone f) y ∧ loadAt Y (zone f) y≤140*s := by
  let W := fun i => (patch f A i)ᶜ
  have hw (i) : d≤(W i).card := by
    rw [show W i=(patch f A i)ᶜ from rfl,card_compl]
    have z := patch_size f A h hn i;omega
  obtain ⟨L,hL,hb⟩ := choose_balanced W d hw univ
  let Y : Board X := extend f (fun z => L z.1) (fun _ => ∅)
  have he (i j) : Y (f (i,j))=L i := f.injective.extend_apply _ _ _
  refine ⟨Y,fun i a b => (he i a).trans (he i b).symm,?_,?_⟩
  · intro x hx;obtain ⟨⟨i,j⟩,rfl⟩ := (zone_mem (f:=f)).mp hx
    rw [he];refine ⟨?_,(hL i (mem_univ _)).2⟩
    intro y hy
    have k : y∉patch f A i := mem_compl.mp ((hL i (mem_univ _)).1 hy)
    by_contra hbad
    exact k (mem_biUnion.mpr ⟨f (i,j),tissue_mem.mpr ⟨j,rfl⟩,mem_compl.mpr hbad⟩)
  intro y
  have hP : ∀ y, loadAt (fun i => (W i)ᶜ) univ y≤10 := by
    simpa [W] using patch_load f A h hn
  have z := near_half (Fintype.card_fin 256) hn0 hd hl L W
    (fun i => (hL i (mem_univ _)).2) hP hb y
  rw [band_load f Y L he]
  exact ⟨Nat.mul_le_mul_right s z.1,Nat.mul_le_mul_right s z.2⟩

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [DecidableEq X]
lemma load_congr {U : Finset X} {A B : Board X} (h : ∀ x∈U,A x=B x) (y : X) :
    loadAt A U y=loadAt B U y := by
  unfold loadAt
  exact congrArg card (filter_congr (fun i hi => by rw [h i hi]))

variable [Fintype X]
lemma load_compl (A : Board X) (U : Finset X) (y : X) :
    loadAt A U y + loadAt A Uᶜ y = loadAt A univ y := by
  rw [← load_union A disjoint_compl_right,show U ∪ Uᶜ=univ by ext x;simp]

lemma high_load {A : Board X} {m : ℕ} (h : Regular A m) (hn : Fintype.card X≤ m+10)
    (U : Finset X) (y : X) : U.card≤loadAt A U y+10 := by
  have b := squeeze (A:=A) Uᶜ y
  rw [card_compl] at b
  have h1 := load_compl A U y
  rw [h.2] at h1;have := card_le_univ U;omega

lemma fill_regular {A P : Board X} {d e : ℕ} (ha : Regular A (d+e))
    (hn : Fintype.card X ≤ d+e+10) (he : 40≤e) (U : Finset X)
    (hp : ∀ x∈U, P x⊆A x ∧ (P x).card=d)
    (hw : ∀ y, loadAt P U y≤d ∧ d≤loadAt P U y+loadAt A Uᶜ y ∧
      Uᶜ.card ≤ 4*(d-loadAt P U y)) :
    ∃ H : Board X, Regular H d ∧ (∀ x,H x⊆A x) ∧ ∀ x∈U,H x=P x := by
  let b := fun y => d-loadAt P U y
  have hb (y) : b y≤loadAt A Uᶜ y := by unfold b;have := hw y;omega
  have hl (y) : Uᶜ.card≤4*b y := (hw y).2.2
  have c := dense_cut A Uᶜ d e b he hn ha.1 hb hl
  have ht : ∑ y, b y=Uᶜ.card*d := by
    have k : (∑ y,b y)+∑ y,loadAt P U y=∑ _y : X,d := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun y _ => Nat.sub_add_cancel (hw y).1)
    rw [sum_fixed P U d (fun x hx => (hp x hx).2),sum_const,card_univ,smul_eq_mul] at k
    have e : Uᶜ.card+U.card=Fintype.card X := by
      rw [card_compl];have := card_le_univ U;omega
    rw [← e,add_mul] at k
    exact Nat.add_right_cancel k
  obtain ⟨Y,hy,hc⟩ := fill_from_cut A Uᶜ d b hb (c ht) ht
  let H := fun x => if x∈U then P x else Y x
  have h1 (x) (hx : x∈U) : H x=P x := if_pos hx
  have h2 (x) (hx : x∈Uᶜ) : H x=Y x := if_neg (mem_compl.mp hx)
  have hd (x) : H x⊆A x ∧ (H x).card=d := by
    by_cases hx : x∈U
    · rw [h1 x hx];exact hp _ hx
    rw [h2 x (mem_compl.mpr hx)]
    exact hy _ (mem_compl.mpr hx)
  refine ⟨H,⟨fun x => (hd x).2,fun y => ?_⟩,fun x => (hd x).1,h1⟩
  rw [← load_compl H U,load_congr h1,load_congr h2,hc]
  exact Nat.add_sub_of_le (hw y).1

lemma rest_regular {A H : Board X} {d e : ℕ} (ha : Regular A (d+e)) (hh : Regular H d)
    (hs : ∀ x,H x⊆A x) : Regular (fun x => A x \ H x) e := by
  constructor
  · intro x;rw [card_sdiff_of_subset (hs _),ha.1,hh.1,Nat.add_sub_cancel_left]
  intro y
  have h := load_diff A H univ (fun x _ => hs x) y
  rw [hh.2,ha.2] at h;omega

lemma fill_arithmetic (n s d u w z r : ℕ)
    (hn : 4000 ≤ n) (hs : 768*s ≤ n)
    (hd : 2*d ≤ n+1) (hl : n≤2*d+11)
    (hu : u=512*s) (hy : 116*s≤w ∧ w≤140*s)
    (hz : 116*s≤z ∧ z≤140*s)
    (hr : 256*s≤ r+10 ∧ r≤256*s)
    (k l : ℕ) (hk : k+z=w+r) (hc : n-u ≤ l+10) :
    k≤d ∧ d≤k+l ∧ n-u ≤ 4*(d-k) := by omega

set_option maxRecDepth 4096 in
lemma split_boards {s d e : ℕ} {A : Board X} (f g : Band X s)
    (hs : Disjoint (zone f) (zone g))
    (ha : Regular A (d+e)) (hd : d≤e) (he : e≤d+1)
    (hn : Fintype.card X ≤ d+e+10) (hm : d+e≤Fintype.card X)
    (hn0 : 4000 ≤ Fintype.card X) (hz : 768*s ≤ Fintype.card X) :
    ∃ H : Board X, Regular H d ∧ (∀ x,H x⊆A x) ∧ Uniform f H ∧
      Uniform g (fun x => A x \ H x) := by
  obtain ⟨Y,hy,sy,ly⟩ := band_choice f A ha hn hn0 hz (d:=d) (by omega) (by omega)
  obtain ⟨Z,hz',sz,lz⟩ := band_choice g A ha hn hn0 hz (d:=e) (by omega) (by omega)
  let P := fun x => if x∈zone f then Y x else A x \ Z x
  let U := zone f ∪ zone g
  have h1 (x) (hx : x∈zone f) : P x=Y x := if_pos hx
  have h2 (x) (hx : x∈zone g) : P x=A x\Z x :=
    if_neg (disjoint_left.mp hs.symm hx)
  have hp (x) (hx : x∈U) : P x⊆A x ∧ (P x).card=d := by
    rcases mem_union.mp hx with u|v
    · rw [h1 _ u];exact sy x u
    rw [h2 _ v]
    refine ⟨sdiff_subset,?_⟩
    rw [card_sdiff_of_subset (sz x v).1,ha.1,(sz x v).2,Nat.add_sub_cancel]
  have cu : U.card=512*s := by
    unfold U;rw [card_union_of_disjoint hs,zone_card,zone_card];omega
  have hw (y) : loadAt P U y≤d ∧ d≤loadAt P U y+loadAt A Uᶜ y ∧
      Uᶜ.card ≤ 4*(d-loadAt P U y) := by
    have k : loadAt P U y + loadAt Z (zone g) y =
        loadAt Y (zone f) y + loadAt A (zone g) y := by
      rw [load_union P hs,load_congr h1,load_congr h2,add_assoc,
        load_diff A Z _ (fun x hx => (sz x hx).1)]
    have l := high_load ha hn Uᶜ y
    rw [card_compl] at l ⊢
    have lo := high_load ha hn (zone g) y
    have hi := squeeze (A:=A) (zone g) y
    rw [zone_card] at lo hi
    exact fill_arithmetic _ _ _ _ _ _ _ hn0 hz (by omega) (by omega) cu
      (ly y) (lz y) ⟨lo,hi⟩ _ _ k l
  obtain ⟨H,hH,hS,hE⟩ := fill_regular ha hn (by omega) U hp hw
  refine ⟨H,hH,hS,?_,?_⟩
  · have eq (i j) : H (f (i,j))=Y (f (i,j)) := by
      have e : f (i,j)∈zone f := zone_mem.mpr ⟨_,rfl⟩
      exact (hE _ (mem_union_left _ e)).trans (h1 _ e)
    intro i a b;rw [eq,eq,hy i a b]
  have eq (i j) : A (g (i,j)) \ H (g (i,j)) = Z (g (i,j)) := by
    have e : g (i,j)∈zone g := zone_mem.mpr ⟨_,rfl⟩
    rw [hE _ (mem_union_right _ e),h2 _ e]
    exact Finset.sdiff_sdiff_eq_self (sz _ e).1
  intro i a b;exact (eq i a).trans ((hz' i a b).trans (eq i b).symm)

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [DecidableEq X]
abbrev Rows (X : Type) := Finset (Perm X)

def Factor (A : Board X) (P : Rows X) :=
  ∀ x, Set.InjOn (fun p : Perm X => p x) ↑P ∧
    P.image (fun p : Perm X => p x)=A x

lemma Factor.has {A : Board X} {P : Rows X} (h : Factor A P)
    {p} (hp : p∈P) (x) : p x∈A x := by
  rw [← (h x).2];exact mem_image_of_mem _ hp
lemma Factor.choose {A : Board X} {P : Rows X} (h : Factor A P)
    {x y} (hy : y∈A x) : ∃! p,p∈P ∧ p x=y := by
  rw [← (h x).2] at hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  exact ⟨p,⟨hp,rfl⟩,fun q hq => (h x).1 hq.1 hp hq.2⟩

variable [Fintype X]

lemma Factor.join {A B : Board X} {P Q : Rows X} (hp : Factor A P) (hq : Factor B Q)
    (h : ∀ x, Disjoint (A x) (B x)) :
    Factor (fun x => A x ∪ B x) (P∪Q) := by
  intro x
  refine ⟨?_,by rw [image_union,(hp x).2,(hq x).2]⟩
  intro u hu v hv eq
  change u x=v x at eq
  rcases mem_union.mp hu with a|a <;> rcases mem_union.mp hv with b|b
  · exact (hp x).1 a b eq
  · exact (disjoint_left.mp (h x) (hp.has a x) (eq.symm ▸ hq.has b x)).elim
  · exact (disjoint_left.mp (h x) (hp.has b x) (eq ▸ hq.has a x)).elim
  · exact (hq x).1 a b eq

lemma Factor.merge {A H : Board X} {P Q : Rows X} (hs : ∀ x,H x⊆A x)
    (hp : Factor H P) (hq : Factor (fun x => A x \ H x) Q) :
    Factor A (P∪Q) := by
  have u : (fun x => H x ∪ (A x \ H x))=A := by
    funext x;rw [union_comm,Finset.sdiff_union_of_subset (hs x)]
  exact u ▸ hp.join hq (fun _ => Finset.sdiff_disjoint.symm)

def single (p : Perm X) : Board X := fun x => {p x}
omit [Fintype X] in
lemma singleton_works (p : Perm X) : Factor (single p) {p} := by
  intro x
  exact ⟨by rw [coe_singleton];exact Set.injOn_singleton _ _,by simp [single]⟩

lemma Factor.card [Nonempty X] {A : Board X} {d : ℕ} {P : Rows X} (hp : Factor A P)
    (h : Regular A d) : P.card=d := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [← card_image_iff.mpr (hp x).1,(hp x).2,h.1]

lemma singleton_reg (p : Perm X) : Regular (single p) 1 := by
  refine ⟨fun _ => card_singleton _,fun y => ?_⟩
  have e : (univ.filter (fun x => y∈single p x)) = {p.symm y} := by
    ext x;simp only [mem_filter,mem_univ,true_and,single,mem_singleton]
    rw [p.eq_symm_apply];exact eq_comm
  unfold loadAt;rw [e,card_singleton]

lemma match_board (A : Board X) {m : ℕ} (hm : 0< m) (h : Regular A m) :
    ∃ p : Perm X, ∀ x,p x∈A x := by
  have hall (U : Finset X) : U.card ≤ (U.biUnion A).card := by
    let V := U.biUnion A
    have r : rect A U V=U.card*m := by
      have l (x) (hx : x∈U) : (A x ∩ V).card=m := by
        rw [Finset.inter_eq_left.mpr (subset_biUnion_of_mem A hx),h.1]
      rw [rect,sum_congr rfl l,sum_const,smul_eq_mul]
    have t (y) : loadAt A U y ≤ m :=
      (load_le (subset_univ U) (A:=A) (B:=A) (fun x _ => Subset.refl _) y).trans (h.2 y).le
    apply Nat.le_of_mul_le_mul_right _ hm
    rw [← r,rotate]
    simpa using sum_le_card_nsmul V _ m (fun i _ => t i)
  obtain ⟨p,hp,w⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨Equiv.ofBijective p ⟨hp,Finite.surjective_of_injective hp⟩,w⟩

theorem factorize (A : Board X) {m : ℕ} (h : Regular A m) : ∃ P, Factor A P := by
  induction m generalizing A with
  | zero =>
    refine ⟨∅,fun x => ⟨by rw [coe_empty];exact Set.injOn_empty _,?_⟩⟩
    rw [image_empty,card_eq_zero.mp (h.1 x)]
  | succ m ih =>
    obtain ⟨p,hp⟩ := match_board A (Nat.succ_pos _) h
    have sub (x) : single p x⊆A x := singleton_subset_iff.mpr (hp x)
    have hs : Regular A (1+m) := by rw [Nat.add_comm];exact h
    obtain ⟨Q,hQ⟩ := ih _ (rest_regular hs (singleton_reg p) sub)
    exact ⟨{p}∪Q,Factor.merge sub (singleton_works p) hQ⟩

end Fresh

-- Fresh factorizations of dense boards.

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} {s : ℕ}
abbrev Settings (s : ℕ) := Fin 256 → Perm (Fin s)
set_option maxRecDepth 4096 in
noncomputable def shuffle (f : Band X s) (k : Settings s) : X → X :=
  extend f (fun z => f (z.1,k z.1 z.2)) id

set_option maxRecDepth 4096 in
lemma shuffle_in (f : Band X s) (k : Settings s) (i j) :
    shuffle f k (f (i,j))=f (i,k i j) :=
  f.injective.extend_apply _ _ _
variable [DecidableEq X]
set_option maxRecDepth 4096 in
lemma shuffle_out (f : Band X s) (k : Settings s) {x : X} (h : x∉zone f) :
    shuffle f k x=x := extend_apply' _ _ _ (mt zone_mem.mpr h)
set_option maxRecDepth 4096 in
lemma shuffle_inv (f : Band X s) (k : Settings s) (x : X) :
    shuffle f (fun i => (k i)⁻¹) (shuffle f k x) = x := by
  by_cases hx : x∈zone f
  · obtain ⟨⟨i,j⟩,rfl⟩ := zone_mem.mp hx
    rw [shuffle_in,shuffle_in];simp
  rw [shuffle_out _ _ hx,shuffle_out _ _ hx]

set_option maxRecDepth 4096 in
noncomputable def move (f : Band X s) (k : Settings s) : Perm X :=
  ⟨shuffle f k,shuffle f (fun i => (k i)⁻¹),shuffle_inv f k,
    by intro x;simpa using shuffle_inv f (fun i => (k i)⁻¹) x⟩

set_option maxRecDepth 4096 in
lemma move_injective (f : Band X s) : Injective (move f) := by
  intro k l h
  funext i;apply Equiv.ext;intro j
  have e : shuffle f k (f (i,j))=shuffle f l (f (i,j)) :=
    congrArg (fun p : Perm X => p (f (i,j))) h
  rw [shuffle_in,shuffle_in] at e
  exact (Prod.mk.inj (f.injective e)).2

set_option maxRecDepth 4096 in
lemma preserve {A : Board X} {f : Band X s} (h : Uniform f A)
    (k : Settings s) (x : X) : A (move f k x)=A x := by
  change A (shuffle f k x)=_
  by_cases hx : x∈zone f
  · obtain ⟨⟨i,j⟩,rfl⟩ := zone_mem.mp hx
    rw [shuffle_in];exact h _ _ _
  rw [shuffle_out _ _ hx]

variable [Fintype X]
set_option maxRecDepth 4096 in
lemma rearrange {A : Board X} {P : Rows X} (h : Factor A P)
    (u : Perm X) (hu : ∀ x, A (u x)=A x) :
    Factor A (P.image fun p => p*u) := by
  intro x
  constructor
  · intro a ha b hb e
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    rw [(h (u x)).1 hp hq e]
  rw [image_image]
  exact ((h (u x)).2.trans (hu x))

set_option maxRecDepth 4096 in
theorem regular_avoid [Nonempty X] {A : Board X} {f : Band X s} {m : ℕ}
    (h : Regular A m) (hf : Uniform f A) (G : Rows X)
    (hsize : m*G.card < s.factorial^256) :
    ∃ P : Rows X, Factor A P ∧ Disjoint P G := by
  obtain ⟨P,hP⟩ := factorize _ h
  let good := (univ : Finset (Settings s)).image (move f)
  let bad := (P ×ˢ G).image (fun z => z.1⁻¹*z.2)
  have hg : good.card = s.factorial^256 := by
    rw [show good=univ.image (move f) from rfl,card_image_of_injective _ (move_injective f)]
    simp [Settings,Fintype.card_perm]
  have hb : bad.card ≤ m*G.card := by
    apply le_trans card_image_le
    rw [card_product,hP.card h]
  obtain ⟨u,hu,hn⟩ := exists_mem_notMem_of_card_lt_card (hb.trans_lt (hsize.trans_eq hg.symm))
  obtain ⟨k,_,rfl⟩ := mem_image.mp hu
  refine ⟨_,rearrange hP _ (preserve hf k),disjoint_left.mpr ?_⟩
  intro p hp he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  exact hn (mem_image.mpr ⟨(a,a*move f k),mem_product.mpr ⟨ha,he⟩,inv_mul_cancel_left _ _⟩)

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

lemma eight_factorial (s : ℕ) : s^s ≤ s.factorial*8^s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases z : s≤1
    · have h : s=0 ∨ s=1 := by omega
      rcases h with rfl|rfl <;> decide
    let t := (s+1)/2
    have ht : t< s := by unfold t;omega
    have e := ih t ht
    have h1 : s^s ≤ (2*t)^s := Nat.pow_le_pow_left (by unfold t;omega) _
    have h2 : t.factorial*t^(s-t)≤ s.factorial :=
      Nat.factorial_mul_pow_sub_le_factorial ht.le
    have p : 2^s*(8:ℕ)^t ≤ 8^s := by
      rw [show 8=(2:ℕ)^3 by decide,← pow_mul,← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold t;omega
    apply h1.trans
    rw [mul_pow,show t^s=t^t*t^(s-t) by rw [← pow_add,Nat.add_sub_of_le ht.le]]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e)).trans
    apply le_trans _ (Nat.mul_le_mul h2 p)
    exact le_of_eq (by ring)

lemma one_chunk (n s : ℕ) (h : 2^64 ≤ n) (hs : n≤1024*s) :
    n^(51*s) ≤ s.factorial^64 := by
  have hn : 0<n := by omega
  have a : n^51 * ((8*1024:ℕ)^64) ≤ n^64 := by
    have b := Nat.pow_le_pow_left h 13
    rw [show (8*1024:ℕ)^64 = (2^64)^13 by decide]
    apply (Nat.mul_le_mul_left _ b).trans
    exact le_of_eq (pow_add n 51 13).symm
  have w := a.trans (Nat.pow_le_pow_left hs 64)
  have x : n^51*8^64≤ s^64 := by
    rw [mul_pow,mul_pow,← mul_assoc,mul_comm (1024^64)] at w
    exact Nat.le_of_mul_le_mul_right w (by exact Nat.pow_pos (by decide))
  have y := Nat.pow_le_pow_left x s
  rw [mul_pow,← pow_mul n,← pow_mul 8,← pow_mul s] at y
  have z := Nat.pow_le_pow_left (eight_factorial s) 64
  rw [mul_pow,← pow_mul,← pow_mul 8,Nat.mul_comm s 64] at z
  exact Nat.le_of_mul_le_mul_right (y.trans z) (Nat.pow_pos (by decide))

theorem plenty (n : ℕ) (h : 2^64≤n) :
    n*(n^64*n^(n/4)) < (n/768).factorial^256 := by
  let s := n/768
  have up : n ≤ 1024*s := by unfold s;omega
  have ht : (n/4+65) * 64 < 51*s*256 := by unfold s;omega
  have h1 : (n*(n^64*n^(n/4)))^64 < (s.factorial^256)^64 := by
    rw [← pow_add,← pow_succ',← pow_mul,show 64+n/4+1=n/4+65 by omega]
    apply lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega : 1<n) ht)
    rw [pow_mul n (51*s),← pow_mul s.factorial,mul_comm 256 64,pow_mul s.factorial 64]
    exact Nat.pow_le_pow_left (one_chunk n s h up) _
  by_contra hh
  exact (Nat.not_le_of_lt h1) (Nat.pow_le_pow_left (Nat.le_of_not_gt hh) _)

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [DecidableEq X] [Fintype X]
set_option maxRecDepth 4096 in
lemma two_bands {s : ℕ} (h : 512*s ≤ Fintype.card X) :
    ∃ f g : Band X s, Disjoint (zone f) (zone g) := by
  have w : Fintype.card (Bool × Fin 256 × Fin s) ≤ Fintype.card X := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le w
  let f := fun b : Bool => (⟨fun x => z (b,x),fun _ _ h => (Prod.mk.inj (z.injective h)).2⟩ : Band X s)
  refine ⟨f false,f true,disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨i,rfl⟩ := (zone_mem (f:=f false)).mp hx
  obtain ⟨j,e⟩ := (zone_mem (f:=f true)).mp hy
  have b : true=false := (Prod.mk.inj (z.injective e)).1
  contradiction

set_option maxRecDepth 4096 in
theorem dense_factor (A : Board X) {m : ℕ} (ha : Regular A m)
    (hn : Fintype.card X ≤ m+10) (h : 2^64 ≤ Fintype.card X)
    (G : Rows X) (hg : G.card ≤ (Fintype.card X)^64 * (Fintype.card X)^(Fintype.card X/4)) :
    ∃ P, Factor A P ∧ Disjoint P G := by
  have hx : 0<Fintype.card X := by omega
  have hne := Fintype.card_pos_iff.mp hx
  obtain ⟨x⟩ := hne
  have : Nonempty X := ⟨x⟩
  have hm : m ≤ Fintype.card X := (ha.1 x).symm.le.trans (card_le_univ _)
  let s := Fintype.card X/768
  let d := m/2
  let e := m-d
  have eq : d+e=m := by unfold d e;omega
  have a : Regular A (d+e) := by rw [eq];exact ha
  have hde : d≤e ∧ e≤d+1 := by unfold e d;omega
  have hs : 768*s ≤ Fintype.card X := by unfold s;omega
  obtain ⟨f,g,dis⟩ := two_bands (X:=X) (by omega : 512*s ≤ Fintype.card X)
  obtain ⟨H,hH,sub,u,v⟩ := split_boards f g dis a hde.1 hde.2
    (by omega) (by omega) (by omega) hs
  have size (k) (hk : k≤ m) : k*G.card < s.factorial^256 :=
    lt_of_le_of_lt (Nat.mul_le_mul (hk.trans hm) hg) (plenty _ h)
  obtain ⟨P,hP,gP⟩ := regular_avoid hH u G (size d (by omega))
  obtain ⟨Q,hQ,gQ⟩ := regular_avoid (rest_regular a hH sub) v G (size e (by omega))
  exact ⟨P∪Q,Factor.merge sub hP hQ,disjoint_union_left.mpr ⟨gP,gQ⟩⟩

set_option maxRecDepth 4096 in
lemma Factor.regular {A : Board X} {P : Rows X} (hp : Factor A P) :
    Regular A P.card := by
  constructor
  · intro x;rw [← (hp x).2]; exact card_image_iff.mpr (hp x).1
  intro y
  let f := fun p : Perm X => p.symm y
  unfold loadAt
  symm
  apply card_nbij f
  · intro p h
    exact mem_filter.mpr ⟨mem_univ _,by simpa [f] using hp.has h (f p)⟩
  · intro p h q g e
    have h1 : p (f p)=y := p.apply_symm_apply y
    have h2 : q (f q)=y := q.apply_symm_apply y
    rw [e] at h1
    exact (hp (f q)).1 h g (h1.trans h2.symm)
  · intro x h
    obtain ⟨p,⟨hm,he⟩,_⟩ := hp.choose (mem_filter.mp h).2
    exact ⟨p,hm,show p.symm y=x by rw [← he,Equiv.symm_apply_apply]⟩

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n
open Finset
variable {n : ℕ}
def offboard (n : ℕ) : Board (Fin n) := fun x => univ.erase x

lemma offboard_regular (n : ℕ) : Regular (offboard n) (n-1) := by
  constructor
  · intro x;rw [offboard,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  intro y
  have e : (univ.filter fun x => y∈offboard n x)=univ.erase y := by
    ext x;simp [offboard,ne_comm]
  rw [loadAt,e,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

lemma perfect_factor [NeZero n] {P : Rows (Fin n)} (h : Factor (offboard n) P) :
    IsPerfectSet n P := by
  refine ⟨?_,h.card (offboard_regular n),fun i j he => h.choose ?_⟩
  · intro p hp
    exact Set.mem_toFinset.mpr (show ∀ x,p x≠x from fun x =>
      (mem_erase.mp (h.has hp x)).1)
  · exact mem_erase.mpr ⟨he.symm,mem_univ _⟩

def Sparse (F : Rows (Fin n)) := ∀ p∈F,∀ q∈F,p≠q → ∀ x,p x≠q x

theorem fresh_extension (hn : 2^64 ≤ n)
    (F : Rows (Fin n)) (hf : F⊆D n) (hu : Sparse F) (hc : F.card≤9)
    (G : Rows (Fin n)) (hg : G.card≤n^64*n^(n/4)) :
    ∃ P, IsPerfectSet n P ∧ F⊆P ∧ Disjoint (P\F) G := by
  have : NeZero n := ⟨by omega⟩
  let E : Board (Fin n) := fun x => F.image (fun p => p x)
  have hE : Factor E F := by
    intro x;refine ⟨?_,rfl⟩
    intro p hp q hq e
    by_contra h;exact hu p hp q hq h x e
  have sub (x) : E x⊆offboard n x := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    have hder : ∀ i,p i≠i := Set.mem_toFinset.mp (hf hp)
    exact mem_erase.mpr ⟨hder _,mem_univ _⟩
  let m := n-1-F.card
  have h : Regular (offboard n) (F.card + m) := by
    rw [show F.card+m=n-1 by unfold m;omega]
    exact offboard_regular n
  obtain ⟨Q,hQ,dQ⟩ := dense_factor _ (rest_regular h hE.regular sub)
    (by rw [Fintype.card_fin];unfold m;omega)
    (by rw [Fintype.card_fin];exact hn) G (by rw [Fintype.card_fin];exact hg)
  refine ⟨F∪Q,perfect_factor (Factor.merge sub hE hQ),subset_union_left,?_⟩
  exact dQ.mono_left (fun x hx =>
    (mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2)

theorem fresh_audit :
    ∀ n : ℕ, 2^64 ≤ n →
      ∀ F : Finset (Equiv.Perm (Fin n)), F ⊆ (derangements (Fin n)).toFinset →
        (∀ p∈F, ∀ q∈F,p≠q → ∀ x,p x≠q x) → F.card≤9 →
      ∀ G : Finset (Equiv.Perm (Fin n)), G.card≤n^64*n^(n/4) →
        ∃ P : Finset (Equiv.Perm (Fin n)),
          (P ⊆ (derangements (Fin n)).toFinset ∧ P.card=n-1 ∧
            ∀ i j : Fin n, i≠j → ∃! p, p∈P ∧ p i=j) ∧ F⊆P ∧ Disjoint (P\F) G := by
  intro n;exact fresh_extension


end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [DecidableEq X] [Fintype X]
def Near (f : X → X) := Fintype.card X ≤ (univ.image f).card+1
def Wrong (t : Perm X) (f : X → X) := univ.filter fun x => f x≠t x

lemma near_start (r : Perm X) : Near r := by
  unfold Near
  rw [card_image_of_injective _ r.injective,card_univ];omega

lemma near_next {f : X → X} {t : Perm X} (hf : Near f) (h : f≠⇑t) :
    ∃ x : X, f x≠t x ∧ Near (update f x (t x)) ∧
      (Wrong t (update f x (t x))).card < (Wrong t f).card := by
  let I := univ.image f
  have h0 : ∃ x, f x≠t x ∧ (I=univ ∨ t x∉I) := by
    by_cases q : I=univ
    · obtain ⟨x,hx⟩ := not_forall.mp (show ¬∀x, f x=t x from fun he => h (funext he))
      exact ⟨x,hx,Or.inl q⟩
    have ll : I.card < (univ : Finset X).card :=
      card_lt_card ⟨subset_univ _,fun hh => q (Subset.antisymm (subset_univ _) hh)⟩
    obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card ll
    obtain ⟨x,rfl⟩ := t.surjective y
    exact ⟨x,fun e => hy (e ▸ mem_image_of_mem f (mem_univ x)),Or.inr hy⟩
  obtain ⟨x,hx,q⟩ := h0
  let g := update f x (t x)
  have gx : g x=t x := update_self ..
  have gg (z) (hz : z≠x) : g z=f z := update_of_ne hz _ _
  refine ⟨x,hx,?_,?_⟩
  · have sub : insert (t x) I ⊆ insert (f x) (univ.image g) := by
      intro y hy;rcases mem_insert.mp hy with rfl|h1
      · exact mem_insert_of_mem (mem_image.mpr ⟨x,mem_univ _,gx⟩)
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h1
      by_cases e : z=x
      · rw [e];exact mem_insert_self ..
      exact mem_insert_of_mem (mem_image.mpr ⟨z,hz,gg z e⟩)
    have le := (card_le_card sub).trans (card_insert_le _ _)
    change Fintype.card X ≤ (univ.image g).card+1
    rcases q with q|q
    · rw [q,insert_eq_of_mem (mem_univ _),card_univ] at le;exact le
    rw [card_insert_of_notMem q] at le
    exact hf.trans le
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    have ne : z≠x := by rintro rfl;exact b gx
    exact mem_filter.mpr ⟨a,fun e => b ((gg z ne).trans e)⟩
  intro sub
  exact (mem_filter.mp (sub (show x∈Wrong t f from mem_filter.mpr ⟨mem_univ _,hx⟩))).2 gx

lemma avoid_marker {A : Board X} (h : Regular A 3) (f : X → X)
    (sub : ∀ x, f x∈A x) (hf : Near f) :
    ∃ p : Perm X, (∀ x,p x∈A x) ∧ (∀ x,p x≠f x) := by
  let B := fun x => (A x).erase (f x)
  have hb (x) : (B x).card=2 := by rw [show B x=(A x).erase _ from rfl,card_erase_of_mem (sub x),h.1]
  have hall (U : Finset X) : U.card ≤ (U.biUnion B).card := by
    let V := U.biUnion B
    have a : rect B U V=U.card*2 := by
      have l (x) (hx : x∈U) : (B x ∩ V).card=2 := by
        rw [inter_eq_left.mpr (subset_biUnion_of_mem B hx),hb]
      rw [rect,sum_congr rfl l,sum_const,smul_eq_mul]
    let W := univ.filter fun x => f x∈V
    have b : V.card≤W.card+1 := by
      have q : univ.image f ⊆ Vᶜ ∪ W.image f := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        by_cases e : f x∈V
        · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,e⟩))
        exact mem_union_left _ (mem_compl.mpr e)
      have k := hf.trans (Nat.add_le_add_right ((card_le_card q).trans (card_union_le _ _)) 1)
      rw [card_compl] at k
      have := card_image_le (s:=W) (f:=f)
      have := card_le_univ V
      omega
    have c : rect B U V ≤ rect B univ V := by
      rw [rotate,rotate]
      exact sum_le_sum (fun y _ => load_le (subset_univ U) (fun x _ => Subset.refl _) y)
    have l (x) : (B x ∩ V).card + (if f x∈V then 1 else 0)=(A x ∩ V).card := by
      have k : B x ∩ V=(A x ∩ V).erase (f x) := by ext;simp [B]
      rw [k]
      by_cases hx : f x∈V
      · have m := mem_inter.mpr (And.intro (sub x) hx)
        rw [if_pos hx,card_erase_of_mem m];have := card_pos.mpr ⟨_,m⟩;omega
      rw [if_neg hx,erase_eq_of_notMem (fun e => hx (mem_inter.mp e).2),Nat.add_zero]
    have z : rect B univ V + W.card=V.card*3 := by
      have e : rect A univ V=V.card*3 := by
        rw [rotate,sum_congr rfl (fun y _ => h.2 y),sum_const,smul_eq_mul]
      rw [← e,show W=univ.filter (fun x => f x∈V) from rfl,card_filter,rect,rect,← sum_add_distrib]
      exact sum_congr rfl (fun x _ => l x)
    change U.card≤V.card;omega
  obtain ⟨p,hp,w⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  exact ⟨Equiv.ofBijective p ⟨hp,Finite.surjective_of_injective hp⟩,
    fun x => (mem_erase.mp (w x)).2,fun x => (mem_erase.mp (w x)).1⟩

end Fresh

-- Small signed trades and the two-row switch.

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [DecidableEq X] [Fintype X]
abbrev Trade (X : Type) := Rows X × Rows X
abbrev Plan (X : Type) := List (Trade X)
def atom (P : Rows X) (p : Perm X) : ℕ := if p∈P then 1 else 0
def wt (P : Rows X) (p : Perm X) : ℤ := (atom P p:ℤ)
def tally (L : Plan X) (p : Perm X) : ℕ := (L.map fun a => atom a.1 p).sum
def back (L : Plan X) (p : Perm X) : ℕ := (L.map fun a => atom a.2 p).sum
def net (L : Plan X) (p : Perm X) : ℤ := (tally L p:ℤ) - back L p
def patchOf (P : Rows X) : Board X := fun x => P.image (fun p => p x)
def Allowed (B : Board X) (u : Trade X) :=
  ∃ A : Board X, (∀ x,A x⊆B x) ∧ Factor A u.1 ∧ Factor A u.2
def Acts (B : Board X) (k : ℕ) (v : Perm X→ℤ) :=
  ∃ L : Plan X, L.length≤k ∧ (∀ u∈L,Allowed B u ∧ u.1.card≤3) ∧ ∀ p,net L p=v p

lemma wt_join {P Q : Rows X} (h : Disjoint P Q) (p : Perm X) :
    wt (P∪Q) p=wt P p+wt Q p := by
  by_cases e : p∈P
  · simp [wt,atom,e,disjoint_left.mp h e]
  simp [wt,atom,e]

lemma Factor.restrict {A : Board X} {P Q : Rows X} (h : Factor A P) (s : Q⊆P) :
    Factor (patchOf Q) Q ∧ (∀ x,patchOf Q x⊆A x) ∧
    Factor (fun x => A x \ patchOf Q x) (P\Q) := by
  refine ⟨fun x => ⟨fun _ a _ b => (h x).1 (s a) (s b),rfl⟩,fun x => ?_,fun x => ⟨?_,?_⟩⟩
  · intro y hy;obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact h.has (s hp) x
  · exact fun _ a _ b => (h x).1 (mem_sdiff.mp a).1 (mem_sdiff.mp b).1
  ext y;constructor
  · intro hy;obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    refine mem_sdiff.mpr ⟨h.has (mem_sdiff.mp hp).1 x,?_⟩
    intro e;obtain ⟨q,hq,eq⟩ := mem_image.mp e
    exact (mem_sdiff.mp hp).2 (((h x).1 (s hq) (mem_sdiff.mp hp).1 eq) ▸ hq)
  intro hy;obtain ⟨p,⟨hp,rfl⟩,_⟩ := h.choose (mem_sdiff.mp hy).1
  exact mem_image.mpr ⟨p,mem_sdiff.mpr ⟨hp,fun e => (mem_sdiff.mp hy).2
    (mem_image_of_mem _ e)⟩,rfl⟩

lemma Acts.zero (B : Board X) (k : ℕ) (v : Perm X→ℤ) (h : ∀ p,v p=0) :
    Acts B k v := ⟨[],by simp,by simp,fun p => by simp [net,tally,back,h]⟩

lemma Acts.single {A B : Board X} {P Q : Rows X} (h : ∀ x,A x⊆B x)
    (hp : Factor A P) (hq : Factor A Q) (hs : P.card≤3) :
    Acts B 1 (fun p => wt P p - wt Q p) :=
  ⟨[(P,Q)],by simp,by simp only [List.mem_singleton];rintro _ rfl;exact ⟨⟨A,h,hp,hq⟩,hs⟩,
    fun p => by simp [net,wt,tally,back]⟩

lemma Acts.lift {B C : Board X} {v w : Perm X→ℤ} {k l : ℕ}
    (u : Acts B k v) (h : ∀ x,B x⊆C x) (le : k≤l) (e : ∀ p,v p=w p) :
    Acts C l w := by
  obtain ⟨L,hn,hh,hv⟩ := u
  refine ⟨L,hn.trans le,?_,fun p => (hv p).trans (e p)⟩
  intro a ha;obtain ⟨⟨A,s,i,o⟩,m⟩ := hh a ha
  exact ⟨⟨A,fun x => (s x).trans (h x),i,o⟩,m⟩

lemma Acts.plus {B : Board X} {v w z : Perm X→ℤ} {k l m : ℕ}
    (u : Acts B k v) (t : Acts B l w) (le : k+l≤ m) (e : ∀ p,v p+w p=z p) :
    Acts B m z := by
  obtain ⟨L,hl,ha,hv⟩ := u
  obtain ⟨R,hr,hb,hw⟩ := t
  refine ⟨L++R,by rw [List.length_append];omega,fun a h =>
    (List.mem_append.mp h).elim (ha a) (hb a),?_⟩
  intro p
  rw [← e p,← hv p,← hw p]
  simp only [net,tally,back,List.map_append,List.sum_append,Nat.cast_add];omega

variable [Nonempty X]
lemma change_rows {A : Board X} {P Q R : Rows X}
    (h : Factor A P) (s : Q⊆P) (m : Q.card≤3) (w : Factor (patchOf Q) R) :
    Factor A (R∪(P\Q)) ∧ Acts A 1 (fun p => wt P p - wt (R∪(P\Q)) p) := by
  obtain ⟨u,v,z⟩ := h.restrict s
  have d : Disjoint R (P\Q) := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact disjoint_left.mpr fun p hp hj => (mem_sdiff.mp (z.has hj x)).2 (w.has hp x)
  refine ⟨Factor.merge v w z,(Acts.single v u w m).lift (fun x => Subset.refl _) le_rfl ?_⟩
  intro p
  have eq : wt P p=wt Q p+wt (P\Q) p := by
    rw [← wt_join (show Disjoint Q (P\Q) from sdiff_disjoint.symm),union_comm,sdiff_union_of_subset s]
  rw [wt_join d,eq];omega

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [DecidableEq X] [Fintype X]

def Flexible (U V : Finset X) (A G : Rows X) :=
    ∃ f : X→X, Set.InjOn f ↑U ∧ (∀ x∈U, f x∈V ∧ ∀ p∈A, p x≠f x) ∧
        ∀ p∈G, ∃ x∈U,p x≠f x

lemma free_hall (U V : Finset X) (A : Rows X) (e : U.card=V.card) (h : 2*A.card≤V.card) :
    Flexible U V A ∅ := by
  let N := fun x => if x∈U then V \ A.image (fun p => p x) else univ
  have hall (S : Finset X) : S.card≤(S.biUnion N).card := by
    by_cases s : S⊆U
    · by_cases z : S.card≤A.card
      · by_cases empty : S=∅
        · simp [empty]
        obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
        apply le_trans _ (card_le_card (subset_biUnion_of_mem N hx))
        rw [show N x=V\A.image (fun p => p x) from if_pos (s hx)]
        have l := card_le_card_sdiff_add_card (s:=V) (t:=A.image (fun p => p x))
        have le : (A.image (fun p => p x)).card≤A.card := card_image_le
        omega
      have w : V⊆S.biUnion N := by
        intro y hy
        have l : (A.image (fun p => p.symm y)).card≤A.card := card_image_le
        obtain ⟨x,hx,ne⟩ := exists_mem_notMem_of_card_lt_card (l.trans_lt (Nat.lt_of_not_ge z))
        refine mem_biUnion.mpr ⟨x,hx,?_⟩
        rw [show N x=V\A.image (fun p => p x) from if_pos (s hx)]
        refine mem_sdiff.mpr ⟨hy,?_⟩
        intro bad;obtain ⟨p,hp,rfl⟩ := mem_image.mp bad
        exact ne (mem_image.mpr ⟨p,hp,p.symm_apply_apply x⟩)
      exact (card_le_card s).trans (e.le.trans (card_le_card w))
    obtain ⟨x,hx,ne⟩ := not_subset.mp s
    have l := subset_biUnion_of_mem N hx
    rw [show N x=univ from if_neg ne] at l
    exact card_le_card ((subset_univ S).trans l)
  obtain ⟨f,hf,g⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  refine ⟨f,hf.injOn,?_,by simp⟩
  intro x hx
  have t := g x
  rw [show N x=V\A.image (fun p => p x) from if_pos hx] at t
  exact ⟨(mem_sdiff.mp t).1,fun p hp eq =>
    (mem_sdiff.mp t).2 (mem_image.mpr ⟨p,hp,eq⟩)⟩

set_option maxHeartbeats 800000 in
lemma many_half (U V : Finset X) (A G : Rows X) (b k : ℕ) (e : U.card=V.card)
    (h : b+k+2*A.card≤V.card) (size : G.card<b^k) :
    Flexible U V A G := by
  induction k generalizing U V G with
  | zero =>
    rw [pow_zero] at size;rw [card_eq_zero.mp (by omega : G.card=0)]
    exact free_hall U V A e (by omega)
  | succ k ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : U.card>0)
    let W := V \ A.image (fun p => p x)
    have ll : b≤W.card := by
      have l := card_le_card_sdiff_add_card (s:=V) (t:=A.image (fun p => p x))
      have le : (A.image (fun p => p x)).card≤A.card := card_image_le
      unfold W;omega
    have pick : ∃ y∈W, (G.filter (fun p => p x=y)).card < b^k := by
      by_contra! bad
      have p : (∑ _∈W, b^k) ≤ ∑ y∈W,(G.filter (fun p => p x=y)).card :=
        sum_le_sum bad
      rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter G W (fun p => p x)] at p
      rw [pow_succ'] at size
      exact Nat.not_le_of_lt size ((Nat.mul_le_mul_right _ ll).trans
        (p.trans (card_filter_le ..)))
    obtain ⟨y,hy,py⟩ := pick
    have vy := (mem_sdiff.mp hy).1
    obtain ⟨f,inj,ok,av⟩ := ih (U.erase x) (V.erase y) _
      (by rw [card_erase_of_mem hx,card_erase_of_mem vy,e])
      (by rw [card_erase_of_mem vy];omega) py
    let g := update f x y
    have gx : g x=y := update_self ..
    have gn (z) (hz : z≠x) : g z=f z := update_of_ne hz _ _
    have ng (z) (hz : z∈U) (ne : z≠x) : g z≠g x := by
      rw [gx,gn z ne]
      exact (mem_erase.mp (ok z (mem_erase.mpr ⟨ne,hz⟩)).1).1
    refine ⟨g,?_,?_,?_⟩
    · intro u hu v hv eq
      by_cases a : u=x
      · subst u;exact Eq.symm (Classical.byContradiction (fun b => ng v hv b eq.symm))
      by_cases l : v=x
      · subst v;exact (ng u hu a eq).elim
      rw [gn u a,gn v l] at eq
      exact inj (mem_erase.mpr ⟨a,hu⟩) (mem_erase.mpr ⟨l,hv⟩) eq
    · intro u hu
      by_cases a : u=x
      · subst u;rw [gx]
        exact ⟨vy,fun p hp eq => (mem_sdiff.mp hy).2 (mem_image.mpr ⟨p,hp,eq⟩)⟩
      rw [gn u a]
      obtain ⟨l,m⟩ := ok u (mem_erase.mpr ⟨a,hu⟩)
      exact ⟨(mem_erase.mp l).2,m⟩
    intro p hp
    by_cases b : p x=y
    · obtain ⟨z,hz,nz⟩ := av p (mem_filter.mpr ⟨hp,b⟩)
      exact ⟨z,(mem_erase.mp hz).2,by rw [gn z (mem_erase.mp hz).1];exact nz⟩
    exact ⟨x,hx,by rw [gx];exact b⟩

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
variable {X : Type} [DecidableEq X] [Fintype X]
def Side (p : Perm X) (U : Finset X) (f : X→X) :=
  Set.InjOn f ↑U ∧ ∀ x∈U, f x∈U.image p
omit [Fintype X] in
lemma stays (p : Perm X) (U : Finset X) : Side p U p :=
  ⟨p.injective.injOn, fun _ h => mem_image_of_mem _ h⟩
lemma combine {p : Perm X} {U : Finset X} {f g : X→X} (hf : Side p U f)
    (hg : Side p Uᶜ g) : ∃ q : Perm X, (∀ x∈U, q x=f x) ∧ ∀ x∈Uᶜ,q x=g x := by
  let h := fun x => if x∈U then f x else g x
  have l (x) (hx : x∈U) : h x=f x := if_pos hx
  have r (x) (hx : x∈Uᶜ) : h x=g x := if_neg (mem_compl.mp hx)
  have neq (x y) (hx : x∈U) (hy : y∈Uᶜ) : h x≠h y := by
    obtain ⟨a,ha,ea⟩ := mem_image.mp (hf.2 x hx)
    obtain ⟨b,hb,eb⟩ := mem_image.mp (hg.2 y hy)
    rw [l _ hx,r _ hy,← ea,← eb]
    exact fun e => mem_compl.mp hb (p.injective e ▸ ha)
  have inj : Injective h := by
    intro x y e
    rcases em (x∈U) with hx|hx <;> rcases em (y∈U) with hy|hy
    · rw [l _ hx,l _ hy] at e;exact hf.1 hx hy e
    · exact (neq _ _ hx (mem_compl.mpr hy) e).elim
    · exact (neq _ _ hy (mem_compl.mpr hx) e.symm).elim
    have a := mem_compl.mpr hx;have b := mem_compl.mpr hy
    rw [r _ a,r _ b] at e;exact hg.1 a b e
  exact ⟨Equiv.ofBijective h ⟨inj,Finite.surjective_of_injective inj⟩,l,r⟩

lemma options (n : ℕ) (hn : 2^64 ≤ n) :
    n^64*n^(n/4)<(n/8)^(n/3) := by
  have upper : n≤16*(n/8) := by omega
  have a : n^60 * 16^64 ≤ n^64 := by
    rw [show (16:ℕ)^64=(2^64)^4 by decide]
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 4)).trans
    exact le_of_eq (pow_add n 60 4).symm
  have b := a.trans (Nat.pow_le_pow_left upper 64)
  rw [mul_pow,mul_comm (16^64)] at b
  have c := Nat.le_of_mul_le_mul_right b (Nat.pow_pos (by decide))
  have d : (n^64*n^(n/4))^64<((n/8)^(n/3))^64 := by
    rw [← pow_add,← pow_mul,← pow_mul,mul_comm (n/3) 64,pow_mul (n/8)]
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left c (n/3))
    rw [← pow_mul];exact Nat.pow_lt_pow_right (by omega) (by omega)
  exact lt_of_not_ge fun e => Nat.not_le_of_lt d (Nat.pow_le_pow_left e _)

def Apart (p q : Perm X) := ∀ x,p x≠q x
lemma duo {p q : Perm X} (h : Apart p q) :
    Factor (fun x => {p x,q x}) {p,q} := by
  simpa [single] using (singleton_works p).join (singleton_works q)
    (fun x => by simp [single,h x])

lemma half_free (p : Perm X) (U : Finset X) (A G : Rows X)
    (hn : 2^64 ≤ Fintype.card X) (hu : Fintype.card X/2 ≤ U.card)
    (ha : A.card≤19) (hg : G.card≤(Fintype.card X)^64*(Fintype.card X)^(Fintype.card X/4)) :
    ∃ f : X→X,Side p U f ∧ (∀ x∈U, ∀ q∈A, q x≠f x) ∧ ∀ q∈G,∃ x∈U,q x≠f x := by
  have c := card_image_of_injective U p.injective
  obtain ⟨f,inj,ok,good⟩ := many_half U (U.image p) A G _ _ c.symm
    (by rw [c];omega) (hg.trans_lt (options _ hn))
  exact ⟨f,⟨inj,fun x hx => (ok x hx).1⟩,fun x hx => (ok x hx).2,good⟩

theorem relay (p : Perm X) (A G : Rows X) (hp : p∈A)
    (hn : 2^64 ≤ Fintype.card X)
    (ha : A.card≤19) (hg : G.card≤(Fintype.card X)^64*(Fintype.card X)^(Fintype.card X/4)) :
    ∃ z v w : Perm X, (∀ q∈A,Apart q z) ∧ Disjoint ({z,v,w}:Rows X) G ∧
      z≠v ∧ z≠w ∧ v≠w ∧ Factor (fun x => {p x,z x}) {v,w} := by
  obtain ⟨U,_,cu⟩ := exists_subset_card_eq (s:=(univ : Finset X))
    (by rw [card_univ];omega : Fintype.card X/2 ≤ univ.card)
  obtain ⟨f,hf,nf,ef⟩ := half_free p U A G hn cu.ge ha hg
  obtain ⟨g,hg',ng,eg⟩ := half_free p Uᶜ A G hn (by rw [card_compl];omega) ha hg
  obtain ⟨z,zf,zg⟩ := combine hf hg'
  obtain ⟨v,vp,vg⟩ := combine (stays p U) hg'
  obtain ⟨w,wf,wp⟩ := combine hf (stays p Uᶜ)
  obtain ⟨x,hx⟩ := card_pos.mp (show U.card>0 by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show Uᶜ.card>0 by rw [card_compl];omega)
  have l (a : Perm X) (he : ∀ i∈U,a i=f i) : a∉G := by
    intro h;obtain ⟨i,hi,ne⟩ := ef a h;exact ne (he i hi)
  have r : v∉G := by
    intro h;obtain ⟨i,hi,ne⟩ := eg v h;exact ne (vg i hi)
  have d (q) (hq : q∈A) (i) : q i≠z i := by
    by_cases a : i∈U
    · rw [zf _ a];exact nf _ a _ hq
    rw [zg _ (mem_compl.mpr a)];exact ng _ (mem_compl.mpr a) _ hq
  have vv : v x≠w x := by rw [vp x hx,wf x hx];exact nf x hx p hp
  refine ⟨z,v,w,d,by simp [l z zf,l w wf,r],?_,?_,fun e => vv (congrArg (fun a : Perm X => a x) e),?_⟩
  · intro e;apply d p hp x;rw [e,vp x hx]
  · intro e;apply d p hp y;rw [e,wp y hy]
  have a : Apart v w := by
    intro i
    by_cases e : i∈U
    · rw [vp i e,wf i e];exact nf i e p hp
    have h := mem_compl.mpr e
    rw [vg i h,wp i h];exact (ng i h p hp).symm
  have eq : (fun i => ({v i,w i}:Finset X))=(fun i => {p i,z i}) := by
    funext i
    by_cases e : i∈U
    · rw [vp i e,wf i e,zf i e]
    have h := mem_compl.mpr e
    rw [vg i h,wp i h,zg i h,pair_comm]
  rw [← eq];exact duo a

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function

open Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n
variable {n : ℕ}
abbrev Row (n : ℕ) := Perm (Fin n)
def Good (p : Row n) := ∀ x,p x≠x
def SamePair (a b c d : Row n) := ∀ x,(a x=c x ∧ b x=d x) ∨ (a x=d x ∧ b x=c x)
def one (a p : Row n) : ℤ := wt {a} p

lemma simple_pair [NeZero n] {a b c d : Row n} (ha : Good a) (hb : Good b)
    (h : Apart a b) (e : SamePair a b c d) :
    Acts (offboard n) 1 (fun p => one a p+one b p-one c p-one d p) := by
  have u : Apart c d := by
    intro x;have z := h x;rcases e x with ⟨l,r⟩|⟨l,r⟩ <;> grind
  have m : (fun x => ({c x,d x}: Finset (Fin n))) = (fun x => {a x,b x}) := by
    funext x;rcases e x with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r]
    rw [l,r,pair_comm]
  have q := duo u;rw [m] at q
  have sub (x) : ({a x,b x}: Finset (Fin n))⊆offboard n x := by
    intro y hy;rcases mem_insert.mp hy with rfl|m
    · exact mem_erase.mpr ⟨ha x,mem_univ _⟩
    rw [mem_singleton.mp m];exact mem_erase.mpr ⟨hb x,mem_univ _⟩
  have ne (f g : Row n) (s : Apart f g) : f≠g := by
    intro e;subst g;exact s 0 rfl
  refine (Acts.single sub (duo h) q (by simp [ne _ _ h])).lift
    (fun x => Subset.refl _) le_rfl ?_
  intro p
  have t (f g : Row n) (s : Apart f g) : wt {f,g} p=one f p+one g p := by
    simpa [one] using wt_join (show Disjoint ({f}:Rows (Fin n)) {g} by simp [ne _ _ s]) p
  rw [t _ _ h,t _ _ u];omega

set_option maxHeartbeats 800000 in
lemma two_small (hn : 2^64≤n) {a b c d : Row n} (ha : Good a) (hb : Good b)
    (hc : Good c) (e : SamePair a b c d) (hl : (Wrong c a).card≤n/2) :
    Acts (offboard n) 2 (fun p => one a p+one b p-one c p-one d p) := by
  have : NeZero n := ⟨by omega⟩
  let L := Wrong c a
  let E := ({(1:Row n),a,b}:Rows (Fin n))
  have ce : E.card≤3 := by
    have l := card_insert_le (1:Row n) {a,b}
    have r := card_insert_le a {b}
    rw [card_singleton] at r;unfold E;omega
  have cl : Lᶜ.card≥n/2 := by
    rw [card_compl,Fintype.card_fin];unfold L;omega
  have z (x) (hx : x∈Lᶜ) : a x=c x ∧ b x=d x := by
    have k : a x=c x := by
      by_contra h;exact mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    rcases e x with h|⟨r,s⟩
    · exact h
    exact ⟨k,s.trans (k.symm.trans r)⟩
  have m : Lᶜ.image a=Lᶜ.image c := image_congr (fun x hx => (z x hx).1)
  obtain ⟨w,iw,hw,_⟩ := free_hall Lᶜ (Lᶜ.image a) E
    (card_image_of_injective _ a.injective).symm (by rw [card_image_of_injective _ a.injective];omega)
  have sc : Side c Lᶜ w := ⟨iw, fun x hx => by rw [← m]; exact (hw x hx).1⟩
  have sa : Side a Lᶜ w := ⟨iw, fun x hx => (hw x hx).1⟩
  obtain ⟨u,uc,uw⟩ := combine (stays c L) sc
  obtain ⟨v,va,vw⟩ := combine (stays a L) sa
  have g (f p : Row n) (hp : Good p) (l : ∀ x∈L,f x=p x)
      (r : ∀ x∈Lᶜ,f x=w x) : Good f := by
    intro x
    by_cases h : x∈L
    · rw [l x h];exact hp x
    have y := mem_compl.mpr h
    rw [r x y];exact ((hw x y).2 1 (by simp [E])).symm
  have prop (x) : (a x≠u x ∧ b x≠v x) ∧
      ((a x=c x ∧ u x=v x) ∨ (a x=v x ∧ u x=c x)) ∧
      ((b x=d x ∧ v x=u x) ∨ (b x=u x ∧ v x=d x)) := by
    by_cases h : x∈L
    · have l : a x≠c x := (mem_filter.mp h).2
      rw [uc x h,va x h]
      rcases e x with t|⟨r,s⟩
      · exact (l t.1).elim
      exact ⟨⟨l,fun he => l (he.symm.trans s)⟩,Or.inr ⟨rfl,rfl⟩,Or.inr ⟨s,r⟩⟩
    have y := mem_compl.mpr h
    rw [uw x y,vw x y]
    exact ⟨⟨(hw x y).2 a (by simp [E]),(hw x y).2 b (by simp [E])⟩,
      Or.inl ⟨(z x y).1,rfl⟩,Or.inl ⟨(z x y).2,rfl⟩⟩
  have h1 := simple_pair (c:=c) (d:=v) ha (g u c hc uc uw)
    (fun x => (prop x).1.1) (fun x => (prop x).2.1)
  have h2 := simple_pair (c:=d) (d:=u) hb (g v a ha va vw)
    (fun x => (prop x).1.2) (fun x => (prop x).2.2)
  exact h1.plus h2 le_rfl (by intro p;omega)

theorem two_switch (hn : 2^64≤n) {a b c d : Row n} (ha : Good a) (hb : Good b)
    (hc : Good c) (hd : Good d) (e : SamePair a b c d) :
    Acts (offboard n) 2 (fun p => one a p+one b p-one c p-one d p) := by
  by_cases h : (Wrong c a).card≤n/2
  · exact two_small hn ha hb hc e h
  have dis : Disjoint (Wrong c a) (Wrong d a) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (e x).elim (fun k => (mem_filter.mp hx).2 k.1) (fun k => (mem_filter.mp hy).2 k.1)
  have l := card_le_univ (Wrong c a ∪ Wrong d a)
  rw [card_union_of_disjoint dis,Fintype.card_fin] at l
  have z := two_small (d:=c) hn ha hb hd (fun x => (e x).symm) (by omega)
  exact z.lift (fun x => Subset.refl _) le_rfl (by intro p;omega)

end Fresh

-- Canonical signed squares and triangle relations.

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

abbrev Pool (n : ℕ) := Rows (Fin n)
abbrev Event (n : ℕ) := Trade (Fin n)
abbrev Logbook (n : ℕ) := Plan (Fin n)
abbrev Charge (n : ℕ) := Row n → ℤ
abbrev Cost {n : ℕ} (k : ℕ) (v : Charge n) := Acts (offboard n) k v
variable {n k l : ℕ}
lemma goodD {p : Row n} : Good p ↔ p∈D n :=
  ⟨fun h => Set.mem_toFinset.mpr h,fun h => Set.mem_toFinset.mp h⟩

lemma Allowed.size [NeZero n] {a : Event n} (h : Allowed (offboard n) a) :
    a.1.card=a.2.card := by
  obtain ⟨B,_,u,v⟩ := h;exact u.card v.regular

lemma Acts.flop (hn : 2^64≤n) {v : Charge n} (h : Cost k v) :
    Cost k (fun p => -v p) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨L,le,valid,e⟩ := h
  refine ⟨L.map Prod.swap,by simpa using le,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,m⟩ := valid b hb
    have sz := q.size
    obtain ⟨B,s,u,w⟩ := q
    exact ⟨⟨B,s,w,u⟩,sz ▸ m⟩
  intro p
  change _ = -v p
  rw [← e]
  simp only [net,tally,back,List.map_map,Function.comp_def,Prod.fst_swap,Prod.snd_swap]
  rw [neg_sub]

lemma Acts.relax {v w : Charge n} (h : Cost k v) (le : k≤l) (e : ∀ q,v q=w q) :
    Cost l w := h.lift (fun _ => Subset.refl _) le e
lemma Acts.inc {v : Charge n} (h : Cost k v) (le : k≤l) : Cost l v :=
  h.relax le (fun _ => rfl)

lemma Acts.addB {v w : Charge n} (h : Cost k v) (g : Cost l w) :
    Cost (k+l) (fun q => v q+w q) := h.plus g le_rfl (fun _ => rfl)

lemma cost_zero (v : Charge n) (h : ∀ q,v q=0) : Cost k v :=
  Acts.zero _ _ _ h

lemma distinctRow (p q : Row n) (h : Apart p q) (x : Fin n) : p≠q :=
  fun e => h x (congrArg (fun r : Row n => r x) e)

lemma third_missing (hn : 2^64≤n) (a b c d e : Fin n) :
    ∃ k, k≠a ∧ k≠b ∧ k≠c ∧ k≠d ∧ k≠e := by
  let A := ({a,b,c,d,e}:Finset (Fin n))
  have m : A.card≤5 := by
    have h1 := card_insert_le a {b,c,d,e}
    have h2 := card_insert_le b {c,d,e}
    have h3 := card_insert_le c {d,e}
    have h4 := card_insert_le d {e}
    rw [card_singleton] at h4;unfold A;omega
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card<(univ:Finset (Fin n)).card by rw [card_univ,Fintype.card_fin];omega)
  exact ⟨x,by simpa [A] using hx⟩

def Away (i j a b : Fin n) := i≠a ∧ i≠b ∧ j≠a ∧ j≠b
def Sep3 (i j k : Fin n) := i≠j ∧ i≠k ∧ j≠k
def Cube (i j k a b c : Fin n) := Away i j a b ∧ Away i j b c ∧ Away j k a b ∧ Away j k b c

structure Witness (i j a b : Fin n) (u v : Row n) : Prop where
  u_good : Good u
  v_good : Good v
  u_i : u i=a
  u_j : u j=b
  v_i : v i=b
  v_j : v j=a
  same : ∀ x,x≠i → x≠j → u x=v x

variable {i j a b : Fin n} {u v : Row n}
lemma Witness.reverse (h : Witness i j a b u v) : Witness i j b a v u :=
  ⟨h.v_good,h.u_good,h.v_i,h.v_j,h.u_i,h.u_j,fun x m l => (h.same x m l).symm⟩
lemma Witness.revIn (h : Witness i j a b u v) : Witness j i a b v u :=
  ⟨h.v_good,h.u_good,h.v_j,h.v_i,h.u_j,h.u_i,fun x m l => (h.same x l m).symm⟩
lemma Good.inv {p : Row n} (h : Good p) : Good p.symm :=
  fun x he => h x (p.symm_apply_eq.mp he).symm
lemma Apart.inv {p q : Row n} (h : Apart p q) : Apart p.symm q.symm := by
  intro x e
  have eq := p.apply_symm_apply x
  rw [e] at eq
  exact h (q.symm x) (eq.trans (q.apply_symm_apply x).symm)
lemma Witness.inv (h : Witness i j a b u v) : Witness a b i j u.symm v.symm := by
  refine ⟨h.u_good.inv,h.v_good.inv,u.symm_apply_eq.mpr h.u_i.symm,
    u.symm_apply_eq.mpr h.u_j.symm,v.symm_apply_eq.mpr h.v_j.symm,
    v.symm_apply_eq.mpr h.v_i.symm,?_⟩
  intro x xa xb
  have xi : u.symm x≠i := fun e => xa ((u.symm_apply_eq.mp e).trans h.u_i)
  have xj : u.symm x≠j := fun e => xb ((u.symm_apply_eq.mp e).trans h.u_j)
  apply Eq.symm
  exact v.symm_apply_eq.mpr ((u.apply_symm_apply x).symm.trans (h.same _ xi xj))

noncomputable def square (i j a b : Fin n) : Charge n :=
  by
  classical
  exact if h : ∃ w : Row n × Row n,Witness i j a b w.1 w.2
    then (if i=j ∨ a=b then (fun _ => 0)
          else fun q => one h.choose.1 q - one h.choose.2 q)
    else fun _ => 0

lemma sq_zero (h : i=j ∨ a=b) (q) : square i j a b q=0 := by
  unfold square;split <;> rfl
lemma represented (hn : 2^64≤n) (ij : i≠j) (ab : a≠b) (h : Witness i j a b u v) :
    Cost 2 (fun q => one u q-one v q-square i j a b q) := by
  classical
  have he : ∃ w : Row n × Row n,Witness i j a b w.1 w.2 := ⟨(u,v),h⟩
  have w := he.choose_spec
  have same : SamePair u he.choose.2 v he.choose.1 := by
    intro x
    by_cases xi : x=i
    · subst x;exact Or.inr ⟨h.u_i.trans w.u_i.symm,w.v_i.trans h.v_i.symm⟩
    by_cases xj : x=j
    · subst x;exact Or.inr ⟨h.u_j.trans w.u_j.symm,w.v_j.trans h.v_j.symm⟩
    exact Or.inl ⟨h.same x xi xj,(w.same x xi xj).symm⟩
  refine (two_switch hn h.u_good w.v_good h.v_good w.u_good same).relax le_rfl ?_
  intro q;simp only [square,dif_pos he,if_neg (not_or.mpr ⟨ij,ab⟩)];omega


lemma skew_out (hn : 2^64≤n) (i j a b : Fin n) :
    Cost 2 (fun q => square i j a b q+square i j b a q) := by
  classical
  by_cases e : i=j ∨ a=b
  · exact cost_zero _ (by intro q;rw [sq_zero e,sq_zero (e.imp id Eq.symm)];omega)
  obtain ⟨ij,ab⟩ := not_or.mp e
  by_cases u : ∃ w : Row n × Row n,Witness i j a b w.1 w.2
  · have w := u.choose_spec
    refine ((represented hn ij (Ne.symm ab) w.reverse).flop hn).relax le_rfl ?_
    intro q
    have ee : square i j a b q=one u.choose.1 q-one u.choose.2 q := by
      simp only [square,dif_pos u,if_neg e]
    simp only [ee];omega
  have v : ¬∃ w : Row n × Row n,Witness i j b a w.1 w.2 := by
    rintro ⟨⟨l,t⟩,w⟩;exact u ⟨(t,l),w.reverse⟩
  exact cost_zero _ (by intro q;simp [square,u,v])

lemma skew_in (hn : 2^64≤n) (i j a b : Fin n) :
    Cost 2 (fun q => square i j a b q+square j i a b q) := by
  classical
  by_cases e : i=j ∨ a=b
  · exact cost_zero _ (by intro q;rw [sq_zero e,sq_zero (e.imp Eq.symm id)];omega)
  obtain ⟨ij,ab⟩ := not_or.mp e
  by_cases u : ∃ w : Row n × Row n,Witness i j a b w.1 w.2
  · have w := u.choose_spec
    refine ((represented hn (Ne.symm ij) ab w.revIn).flop hn).relax le_rfl ?_
    intro q
    have ee : square i j a b q=one u.choose.1 q-one u.choose.2 q := by
      simp only [square,dif_pos u,if_neg e]
    simp only [ee];omega
  have v : ¬∃ w : Row n × Row n,Witness j i a b w.1 w.2 := by
    rintro ⟨⟨l,t⟩,w⟩;exact u ⟨(t,l),w.revIn⟩
  exact cost_zero _ (by intro q;simp [square,u,v])

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n : ℕ} {i j k a b c : Fin n}
lemma choose3perm (hn : 2^64≤n) (I : Sep3 i j k) (O : Sep3 a b c)
    (A : Pool n) (hA : A.card≤2) :
    ∃ f : Row n, f i=a ∧ f j=b ∧ f k=c ∧
      ∀ x,x≠i → x≠j → x≠k → f x≠x ∧ ∀ u∈A,u x≠f x := by
  let U := ({i,j,k}:Finset (Fin n))ᶜ
  let V := ({a,b,c}:Finset (Fin n))ᶜ
  have size (x y z : Fin n) (e : Sep3 x y z) :
      ({x,y,z}:Finset (Fin n))ᶜ.card=n-3 := by
    obtain ⟨a,b,c⟩ := e
    rw [card_compl,Fintype.card_fin,card_insert_of_notMem (by simp [a,b]),
      card_insert_of_notMem (by simp [c]),card_singleton]
  have hU := size _ _ _ I;have hV := size _ _ _ O
  have e : U.card=V.card := hU.trans hV.symm
  obtain ⟨f,inj,ok,_⟩ := free_hall U V (insert 1 A) e
    (by have := card_insert_le (1:Row n) A;unfold V;omega)
  let g := fun x => if x=i then a else if x=j then b else if x=k then c else f x
  have eq1 : g i=a := if_pos rfl
  have eq2 : g j=b := by simp [g,Ne.symm I.1]
  have eq3 : g k=c := by simp [g,Ne.symm I.2.1,Ne.symm I.2.2]
  have out (x) (hx : x∈U) : g x=f x := by
    simp [U] at hx;simp [g,hx]
  have no (x) (hx : x∈U) : g x≠a ∧ g x≠b ∧ g x≠c := by
    rw [out x hx];simpa [V] using (ok x hx).1
  have gi : Injective g := by
    intro x y eq
    rcases em (x∈U) with hx|hx <;> rcases em (y∈U) with hy|hy
    · rw [out _ hx,out _ hy] at eq;exact inj hx hy eq
    · have t := no _ hx
      simp [U] at hy;grind
    · have t := no _ hy
      simp [U] at hx;grind
    · simp [U] at hx hy;unfold Sep3 at O;grind
  refine ⟨Equiv.ofBijective g ⟨gi,Finite.surjective_of_injective gi⟩,eq1,eq2,eq3,?_⟩
  intro x xi xj xk
  have m : x∈U := by simp [U,xi,xj,xk]
  change g x≠x ∧ ∀ u∈A,u x≠g x
  rw [out x m]
  exact ⟨((ok x m).2 1 (mem_insert_self ..)).symm,
    fun u hu => (ok x m).2 u (mem_insert_of_mem hu)⟩

def ThreeApart (u v w : Row n) := Apart u v ∧ Apart u w ∧ Apart v w
structure CycleTrade (u v w U V W : Row n) : Prop where
  inp : ThreeApart u v w
  out : ThreeApart U V W
  eq : ∀ x, ({u x,v x,w x}:Finset (Fin n))={U x,V x,W x}

variable {u v w U V W : Row n}
lemma CycleTrade.inv (h : CycleTrade u v w U V W) :
    CycleTrade u.symm v.symm w.symm U.symm V.symm W.symm := by
  refine ⟨⟨h.inp.1.inv,h.inp.2.1.inv,h.inp.2.2.inv⟩,
    ⟨h.out.1.inv,h.out.2.1.inv,h.out.2.2.inv⟩,?_⟩
  intro x;ext y
  have e := (show x∈({u y,v y,w y}:Finset (Fin n)) ↔ x∈({U y,V y,W y}:Finset (Fin n))
    by rw [h.eq y])
  simpa only [mem_insert,mem_singleton,Equiv.eq_symm_apply,eq_comm] using e

lemma cycle_factor (h : ThreeApart u v w) :
    Factor (fun x => {u x,v x,w x}) {u,v,w} := by
  simpa only [single,singleton_union] using (singleton_works u).join (duo h.2.2)
    (fun x => by simp [single,h.1 x,h.2.1 x])

lemma weight_triple (x : Fin n) (h : ThreeApart u v w) (q : Row n) :
    wt {u,v,w} q=one u q+one v q+one w q := by
  have a := distinctRow _ _ h.1 x;have b := distinctRow _ _ h.2.1 x
  have c := distinctRow _ _ h.2.2 x
  have d : wt {v,w} q=one v q+one w q := by
    simpa [one] using wt_join (show Disjoint ({v}:Pool n) {w} by simp [c]) q
  have t := wt_join (show Disjoint ({u}:Pool n) {v,w} by simp [a,b]) q
  simpa only [singleton_union,d,one,add_assoc] using t

lemma CycleTrade.pay (h : CycleTrade u v w U V W) (x : Fin n)
    (hu : Good u) (hv : Good v) (hw : Good w) :
    Cost 1 (fun q => one u q+one v q+one w q-one U q-one V q-one W q) := by
  have sub (i) : ({u i,v i,w i}:Finset (Fin n))⊆offboard n i := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    exact mem_erase.mpr ⟨by rcases hy with rfl|rfl|rfl;exact hu i;exact hv i;exact hw i,mem_univ _⟩
  have k := cycle_factor h.out
  rw [← funext h.eq] at k
  have m : ({u,v,w}:Pool n).card≤3 := by
    have l := card_insert_le u {v,w};have z := card_insert_le v {w}
    rw [card_singleton] at z;omega
  refine (Acts.single sub (cycle_factor h.inp) k m).relax le_rfl ?_
  intro q
  simp only [weight_triple x h.inp,weight_triple x h.out];omega

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n : ℕ} {i j k a b c : Fin n}
def turn (f : Row n) (u v : Fin n) : Row n := f * Equiv.swap u v
@[simp] lemma turn_left (f : Row n) (u v : Fin n) : turn f u v u=f v := by
  simp [turn]
@[simp] lemma turn_right (f : Row n) (u v : Fin n) : turn f u v v=f u := by
  simp [turn]
lemma turn_keep (f : Row n) {x : Fin n} (xi : x≠i) (xj : x≠j) : turn f i j x=f x := by
  simp [turn,Equiv.swap_apply_of_ne_of_ne xi xj]
lemma turn_good {f : Row n} (h : Good f) (hi : f j≠i) (hj : f i≠j) :
    Good (turn f i j) := by
  intro x
  by_cases a : x=i
  · rw [a,turn_left];exact hi
  by_cases b : x=j
  · rw [b,turn_right];exact hj
  rw [turn_keep f a b];exact h x

lemma turn_witness {f : Row n} (h : Good f) (hi : f j≠i) (hj : f i≠j) :
    Witness i j (f i) (f j) f (turn f i j) :=
  ⟨h,turn_good h hi hj,rfl,rfl,turn_left ..,turn_right ..,
    fun _ a b => (turn_keep f a b).symm⟩

lemma turn_three {u v w : Row n} (h : ThreeApart u v w) :
    ThreeApart (turn u i j) (turn v i j) (turn w i j) :=
  ⟨fun x => h.1 (Equiv.swap i j x),fun x => h.2.1 (Equiv.swap i j x),
    fun x => h.2.2 (Equiv.swap i j x)⟩

set_option maxHeartbeats 650000 in
lemma triangle_witness (hn : 2^64≤n) (I : Sep3 i j k) (O : Sep3 a b c) (e : Cube i j k a b c) :
    ∃ u v w U V W : Row n, Witness i j a b u U ∧ Witness i j b c v V ∧
      Witness i j c a w W ∧ CycleTrade u v w U V W := by
  obtain ⟨u,u1,u2,u3,uo⟩ := choose3perm hn I O ∅ (by simp)
  obtain ⟨v,v1,v2,v3,vo⟩ := choose3perm (a:=b) (b:=c) (c:=a) hn I
    ⟨O.2.2,O.1.symm,O.2.1.symm⟩ {u} (by simp)
  obtain ⟨w,w1,w2,w3,wo⟩ := choose3perm (a:=c) (b:=a) (c:=b) hn I
    ⟨O.2.1.symm,O.2.2.symm,O.1⟩ {u,v}
    (by have := card_insert_le u {v};rw [card_singleton] at this;exact this)
  have main (x) : u x≠x ∧ v x≠x ∧ w x≠x ∧ u x≠v x ∧ u x≠w x ∧ v x≠w x := by
    unfold Cube Away at e;unfold Sep3 at O
    by_cases xi : x=i
    · rw [xi,u1,v1,w1];grind
    by_cases xj : x=j
    · rw [xj,u2,v2,w2];grind
    by_cases xk : x=k
    · rw [xk,u3,v3,w3];grind
    have a1 := uo x xi xj xk;have a2 := vo x xi xj xk;have a3 := wo x xi xj xk
    exact ⟨a1.1,a2.1,a3.1,a2.2 u (by simp),a3.2 u (by simp),a3.2 v (by simp)⟩
  have hh : ThreeApart u v w :=
    ⟨fun x => (main x).2.2.2.1,fun x => (main x).2.2.2.2.1,fun x => (main x).2.2.2.2.2⟩
  refine ⟨u,v,w,turn u i j,turn v i j,turn w i j,?_,?_,?_,⟨hh,turn_three hh,?_⟩⟩
  · rw [← u1,← u2]
    exact turn_witness (fun x => (main x).1) (by rw [u2];exact e.1.2.1.symm)
      (by rw [u1];exact e.1.2.2.1.symm)
  · rw [← v1,← v2]
    exact turn_witness (fun x => (main x).2.1) (by rw [v2];exact e.2.1.2.1.symm)
      (by rw [v1];exact e.2.1.2.2.1.symm)
  · rw [← w1,← w2]
    exact turn_witness (fun x => (main x).2.2.1) (by rw [w2];exact e.1.1.symm)
      (by rw [w1];exact e.2.1.2.2.2.symm)
  intro x
  by_cases xi : x=i
  · rw [xi,turn_left,turn_left,turn_left,u1,u2,v1,v2,w1,w2]
    ext t;simp only [mem_insert,mem_singleton];tauto
  by_cases xj : x=j
  · rw [xj,turn_right,turn_right,turn_right,u1,u2,v1,v2,w1,w2]
    ext t;simp only [mem_insert,mem_singleton];tauto
  rw [turn_keep _ xi xj,turn_keep _ xi xj,turn_keep _ xi xj]

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n : ℕ} {i j k a b c : Fin n}
lemma triangle_out (hn : 2^64≤n) (f : Away i j a b) (g : Away i j b c) :
    Cost 7 (fun q => square i j a b q+square i j b c q-square i j a c q) := by
  by_cases ij : i=j
  · exact cost_zero _ (by intro q;simp only [sq_zero (i:=i) (j:=j) (Or.inl ij)];omega)
  by_cases ab : a=b
  · subst b;exact cost_zero _ (by intro q;simp only [sq_zero (a:=a) (b:=a) (Or.inr rfl)];omega)
  by_cases bc : b=c
  · subst c;exact cost_zero _ (by intro q;simp only [sq_zero (a:=b) (b:=b) (Or.inr rfl)];omega)
  by_cases ac : a=c
  · subst c
    exact (skew_out hn i j a b).relax (by decide)
      (by intro q;simp only [sq_zero (a:=a) (b:=a) (Or.inr rfl)];omega)
  obtain ⟨k,ki,kj,ka,kb,kc⟩ := third_missing hn i j a b c
  have cube : Cube i j k a b c :=
    ⟨f,g,⟨f.2.2.1,f.2.2.2,ka,kb⟩,⟨g.2.2.1,g.2.2.2,kb,kc⟩⟩
  obtain ⟨u,v,w,U,V,W,hu,hv,hw,t⟩ :=
    triangle_witness hn ⟨ij,ki.symm,kj.symm⟩ ⟨ab,ac,bc⟩ cube
  have a1 := (represented hn ij ab hu).flop hn
  have a2 := (represented hn ij bc hv).flop hn
  have a3 := represented hn ij ac hw.reverse
  have t1 := t.pay i hu.u_good hv.u_good hw.u_good
  exact ((t1.addB a1).addB a2).plus a3 (by decide) (by intro q;omega)

lemma triangle_in (hn : 2^64≤n) (f : Away i j a b) (g : Away j k a b) :
    Cost 7 (fun q => square i j a b q+square j k a b q-square i k a b q) := by
  by_cases ab : a=b
  · exact cost_zero _ (by intro q;simp only [sq_zero (a:=a) (b:=b) (Or.inr ab)];omega)
  by_cases ij : i=j
  · subst j;exact cost_zero _ (by intro q;simp only [sq_zero (i:=i) (j:=i) (Or.inl rfl)];omega)
  by_cases jk : j=k
  · subst k;exact cost_zero _ (by intro q;simp only [sq_zero (i:=j) (j:=j) (Or.inl rfl)];omega)
  by_cases ik : i=k
  · subst k
    exact (skew_in hn i j a b).relax (by decide)
      (by intro q;simp only [sq_zero (i:=i) (j:=i) (Or.inl rfl)];omega)
  obtain ⟨c,ca,cb,ci,cj,ck⟩ := third_missing hn a b i j k
  have cube : Cube a b c i j k := by unfold Cube Away;unfold Away at f g;grind
  obtain ⟨u,v,w,U,V,W,hu,hv,hw,t⟩ :=
    triangle_witness hn ⟨ab,ca.symm,cb.symm⟩ ⟨ij,ik,jk⟩ cube
  have a1 := (represented hn ij ab hu.inv).flop hn
  have a2 := (represented hn jk ab hv.inv).flop hn
  have a3 := represented hn ik ab hw.inv.revIn
  have t1 := t.inv.pay i hu.u_good.inv hv.u_good.inv hw.u_good.inv
  exact ((t1.addB a1).addB a2).plus a3 (by decide) (by intro q;omega)

end Fresh

-- The off-diagonal potential and a short path between derangements.

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n : ℕ} {i j a b u : Fin n}
structure Atlas (n : ℕ) where
  r : Fin n
  s : Fin n
  rs : r≠s
  c : Fin n → Fin n
  valid : ∀ i, c i≠i ∧ c i≠r ∧ c i≠s

lemma has_atlas (hn : 2^64≤n) : Nonempty (Atlas n) := by
  let r : Fin n := ⟨0,by omega⟩
  let s : Fin n := ⟨1,by omega⟩
  have ex (i : Fin n) : ∃ c : Fin n,c≠i ∧ c≠r ∧ c≠s := by
    obtain ⟨c,ci,cr,cs,_⟩ := third_missing hn i r s i r
    exact ⟨c,ci,cr,cs⟩
  exact ⟨r,s,by simp [r,s],fun i => (ex i).choose,fun i => (ex i).choose_spec⟩

namespace Atlas
variable (A : Atlas n)

noncomputable def pot (i a : Fin n) : Charge n := square i A.r a (A.c i)
noncomputable def cross (i j b : Fin n) : Charge n := fun q =>
  square i j A.r b q + A.pot i b q - A.pot j b q
noncomputable def coeff (i a : Fin n) : Charge n :=
  if a=A.r then A.cross i A.s (A.c i) else A.pot i a

lemma plain (hn : 2^64≤n) (d : Away i j a b) (ar : a≠A.r) (br : b≠A.r) :
    Cost 21 (fun q => square i j a b q -
      (A.pot i a q - A.pot i b q - A.pot j a q + A.pot j b q)) := by
  have di : Away i A.r a b := ⟨d.1,d.2.1,ar.symm,br.symm⟩
  have dj : Away j A.r a b := ⟨d.2.2.1,d.2.2.2,ar.symm,br.symm⟩
  have ti := triangle_out (c:=A.c i) hn di
    ⟨di.2.1,(A.valid i).1.symm,br.symm,(A.valid i).2.1.symm⟩
  have tj := triangle_out (c:=A.c j) hn dj
    ⟨dj.2.1,(A.valid j).1.symm,br.symm,(A.valid j).2.1.symm⟩
  exact ((triangle_in hn d dj).addB ti).plus (tj.flop hn)
    (by decide) (by intro q;unfold pot;omega)

lemma move (hn : 2^64≤n) (d : Away i j A.r b) (e : Away i j A.r u)
    (br : b≠A.r) (ur : u≠A.r) :
    Cost 28 (fun q => A.cross i j b q-A.cross i j u q) := by
  have g : Away i j b u := ⟨d.2.1,e.2.1,d.2.2.2,e.2.2.2⟩
  exact (triangle_out hn d g).plus ((A.plain hn g br ur).flop hn)
    (by decide) (by intro q;unfold cross;omega)

lemma through (hn : 2^64≤n) (d : Away i j A.r b) (br : b≠A.r) :
    Cost 91 (fun q => square i j A.r b q -
      (A.coeff i A.r q - A.coeff i b q - A.coeff j A.r q + A.coeff j b q)) := by
  obtain ⟨u,ui,uj,ur,us,_⟩ := third_missing hn i j A.r A.s b
  have x : Away i j A.r u := ⟨d.1,ui.symm,d.2.2.1,uj.symm⟩
  have y : Away j A.s A.r u := ⟨d.2.2.1,uj.symm,A.rs.symm,us.symm⟩
  have z : Away i A.s A.r u := ⟨d.1,ui.symm,A.rs.symm,us.symm⟩
  have mi := A.move (u:=A.c i) hn z
    ⟨d.1,(A.valid i).1.symm,A.rs.symm,(A.valid i).2.2.symm⟩ ur (A.valid i).2.1
  have mj := A.move (u:=A.c j) hn y
    ⟨d.2.2.1,(A.valid j).1.symm,A.rs.symm,(A.valid j).2.2.symm⟩ ur (A.valid j).2.1
  refine (((A.move hn d x br ur).addB (triangle_in hn x y)).addB mi).plus
    (mj.flop hn) (by decide) ?_
  intro q
  simp only [coeff,if_true,if_neg br,cross]
  omega

lemma rectangle (hn : 2^64≤n) (d : Away i j a b) :
    Cost 100 (fun q => square i j a b q -
      (A.coeff i a q - A.coeff i b q - A.coeff j a q + A.coeff j b q)) := by
  by_cases ab : a=b
  · subst b
    exact cost_zero _ (by intro q;rw [sq_zero (Or.inr rfl)];omega)
  by_cases ar : a=A.r
  · subst a;exact (A.through hn d (Ne.symm ab)).inc (by decide)
  by_cases br : b=A.r
  · subst b
    have dd : Away i j A.r a := ⟨d.2.1,d.1,d.2.2.2,d.2.2.1⟩
    exact (skew_out hn i j a A.r).plus ((A.through hn dd ar).flop hn)
      (by decide) (by intro q;omega)
  exact (A.plain hn d ar br).relax (by decide)
    (by intro q;simp only [coeff,if_neg ar,if_neg br])

end Atlas

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n k l : ℕ} {i j : Fin n} {p v t : Row n}

namespace Atlas
variable (A : Atlas n)
noncomputable def adj (p : Row n) : Charge n :=
  fun q => one p q - ∑ x,A.coeff x (p x) q

def Diff (p t : Row n) (k : ℕ) := Cost k (fun q => A.adj p q-A.adj t q)
lemma Diff.next {A : Atlas n} (h : A.Diff p v k) (e : A.Diff v t l) :
    A.Diff p t (k+l) := by
  unfold Diff at *
  exact h.plus e le_rfl (by intro q;omega)
lemma Diff.more {A : Atlas n} (h : A.Diff p v k) (u : k≤l) :
    A.Diff p v l := by
  unfold Diff at *;exact h.inc u

lemma change (hn : 2^64≤n) (ij : i≠j) (h : Good p) (hi : p j≠i) (hj : p i≠j) :
    A.Diff p (turn p i j) 102 := by
  have rect := A.rectangle hn (show Away i j (p i) (p j) from
    ⟨(h i).symm,hi.symm,hj.symm,(h j).symm⟩)
  refine (represented hn ij (p.injective.ne ij) (turn_witness h hi hj)).plus rect (by decide) ?_
  intro q;unfold adj
  have sub := subset_univ ({i,j} : Finset (Fin n))
  rw [← sum_sdiff sub,← sum_sdiff sub (f:=fun x => A.coeff x (turn p i j x) q)]
  have same : (∑ x ∈ univ \ {i,j},A.coeff x (turn p i j x) q)=
      ∑ x ∈ univ \ {i,j},A.coeff x (p x) q := by
    apply sum_congr rfl
    intro x hx
    simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hx
    rw [turn_keep p hx.2.1 hx.2.2]
  simp only [same,sum_pair ij,turn_left,turn_right]
  omega
end Atlas

def wrong (p t : Row n) := univ.filter (fun i => p i≠t i)
lemma corrects {i : Fin n} (hi : p i≠t i) (vi : v i=t i) (same : ∀ x,p x=t x → v x=p x) :
    (wrong v t).card < (wrong p t).card := by
  apply card_lt_card
  constructor
  · intro x hx;refine mem_filter.mpr ⟨mem_univ _,fun e => ?_⟩
    exact (mem_filter.mp hx).2 ((same x e).trans e)
  intro h;exact (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ i,hi⟩))).2 vi

lemma fourth_missing (hn : 2^64≤n) (p : Row n) (i j k : Fin n) :
    ∃ l, l≠i ∧ l≠j ∧ l≠k ∧ p l≠i ∧ p l≠j ∧ p l≠k := by
  let T := ({i,j,k} : Finset (Fin n))
  have h : T.card≤3 := by
    have a := card_insert_le i {j,k}
    have b := card_insert_le j {k};rw [card_singleton] at b
    unfold T;omega
  have le := card_union_le T (T.image p.symm)
  have m : (T.image p.symm).card ≤ 3 := card_image_le.trans h
  obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card
    (show (T∪T.image p.symm).card<(univ : Finset (Fin n)).card by
      rw [card_univ,Fintype.card_fin];omega)
  have hp : p l ∉ T := fun e =>
    hl (mem_union_right T (mem_image.mpr ⟨p l,e,p.symm_apply_apply _⟩))
  have ht : l ∉ T := fun e => hl (mem_union_left _ e)
  simp only [T,mem_insert,mem_singleton,not_or] at hp ht
  exact ⟨l,ht.1,ht.2.1,ht.2.2,hp⟩

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n : ℕ} {i j k : Fin n} {p v t : Row n}
namespace Atlas
variable (A : Atlas n)

lemma improve_four (hn : 2^64≤n) (hp : Good p) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (pi : p i=j) (pj : p j=t i) (pk : p k=i) (hi : p j≠i)
    (wi : p i≠t i) (wj : p j≠t j) (wk : p k≠t k) :
    ∃ v,Good v ∧ (wrong v t).card < (wrong p t).card ∧ A.Diff p v 408 := by
  obtain ⟨l,li,lj,lk,ui,uj,uk⟩ := fourth_missing hn p i j k
  let b := turn p i l
  let c := turn b i j
  let d := turn c j k
  let e := turn d k l
  have il : p i≠l := pi ▸ lj.symm
  have hb : Good b := turn_good hp ui il
  have bij : b j≠i := by rw [show b j=p j from turn_keep p ij.symm lj.symm];exact hi
  have bji : b i≠j := by unfold b;rw [turn_left];exact uj
  have hc : Good c := turn_good hb bij bji
  have ckj : c k≠j := by
    unfold c b;rw [turn_keep _ ki kj,turn_keep _ ki lk.symm,pk];exact ij
  have cjk : c j≠k := by unfold c b;rw [turn_right,turn_left];exact uk
  have hd : Good d := turn_good hc ckj cjk
  have dlk : d l≠k := by
    unfold d c b;rw [turn_keep _ lj lk,turn_keep _ li lj,turn_right,pi];exact kj.symm
  have dkl : d k≠l := by unfold d c b;rw [turn_right,turn_right,turn_left];exact hp l
  refine ⟨e,turn_good hd dlk dkl,corrects wi ?_ ?_,?_⟩
  · unfold e d c b
    rw [turn_keep _ ki.symm li.symm,turn_keep _ ij ki.symm,turn_left,
      turn_keep _ ij.symm lj.symm,pj]
  · intro x hx
    have xi : x≠i := fun h => wi (h ▸ hx)
    have xj : x≠j := fun h => wj (h ▸ hx)
    have xk : x≠k := fun h => wk (h ▸ hx)
    unfold e d c b
    by_cases xl : x=l
    · subst x;rw [turn_right,turn_right,turn_right,turn_left]
    rw [turn_keep _ xk xl,turn_keep _ xj xk,turn_keep _ xi xj,turn_keep _ xi xl]
  exact (((A.change hn li.symm hp ui il).next (A.change hn ij hb bij bji)).next
    (A.change hn kj.symm hc ckj cjk)).next (A.change hn lk.symm hd dlk dkl)

lemma improve (hn : 2^64≤n) (hp : Good p) (ht : Good t) (wi : p i≠t i) :
    ∃ v,Good v ∧ (wrong v t).card < (wrong p t).card ∧ A.Diff p v 408 := by
  let j := p.symm (t i)
  have pj : p j=t i := p.apply_symm_apply _
  have ij : i≠j := fun e => wi ((congrArg p e).trans pj)
  have wj : p j≠t j := fun e => ij (t.injective (pj.symm.trans e))
  have hi : p j≠i := pj.symm ▸ ht i
  by_cases pi : p i=j
  · let k := t.symm j
    have tk : t k=j := t.apply_symm_apply _
    have ki : k≠i := fun e => wi (pi.trans (tk.symm.trans (congrArg t e)))
    have kj : k≠j := fun e => ht k (tk.trans e.symm)
    have wk : p k≠t k := fun e => ki (p.injective (e.trans (tk.trans pi.symm)))
    by_cases pk : p k=i
    · exact A.improve_four hn hp ij ki kj pi pj pk hi wi wj wk
    have ik : p i≠k := pi.symm ▸ kj.symm
    let b := turn p i k
    have hb : Good b := turn_good hp pk ik
    have bji : b j≠i := by unfold b;rw [turn_keep p ij.symm kj.symm];exact hi
    have bij : b i≠j := by
      unfold b;rw [turn_left];exact fun e => wk (e.trans tk.symm)
    refine ⟨turn b i j,turn_good hb bji bij,corrects wi ?_ ?_,
      ((A.change hn ki.symm hp pk ik).next (A.change hn ij hb bji bij)).more (by decide)⟩
    · unfold b;rw [turn_left,turn_keep p ij.symm kj.symm,pj]
    intro x hx
    have xi : x≠i := fun h => wi (h ▸ hx)
    have xj : x≠j := fun h => wj (h ▸ hx)
    have xk : x≠k := fun h => wk (h ▸ hx)
    unfold b;rw [turn_keep _ xi xj,turn_keep p xi xk]
  refine ⟨turn p i j,turn_good hp hi pi,corrects wi (by rw [turn_left,pj]) ?_,
    (A.change hn ij hp hi pi).more (by decide)⟩
  intro x hx
  exact turn_keep p (fun h => wi (h ▸ hx)) (fun h => wj (h ▸ hx))

lemma path_len (hn : 2^64≤n) (hp : Good p) (ht : Good t) :
    A.Diff p t (408 * (wrong p t).card) := by
  generalize he : (wrong p t).card = m
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih =>
    by_cases eq : p=t
    · subst p;exact cost_zero _ (by intro q;omega)
    obtain ⟨i,wi⟩ := not_forall.mp (show ¬∀x,p x=t x from fun h => eq (Equiv.ext h))
    obtain ⟨v,hv,l,a⟩ := A.improve hn hp ht wi
    exact (a.next (ih _ (l.trans_eq he) hv rfl)).more (by omega)

lemma path (hn : 2^64≤n) (hp : Good p) (ht : Good t) :
    A.Diff p t (408 * n) := by
  have le := card_le_univ (wrong p t)
  rw [Fintype.card_fin] at le
  exact (A.path_len hn hp ht).more (by omega)
end Atlas

end Fresh

-- Natural row multiplicities and exact incidence counting.

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

abbrev Mass (n : ℕ) := Row n → ℕ
variable {n : ℕ} {P Q : Pool n} {p q : Row n} {u v : Mass n} {i j : Fin n}

def freq (P : Pool n) (i j : Fin n) := (P.filter fun p => p i=j).card
def Balanced (P : Pool n) := ∀ i j k l : Fin n,i≠j → k≠l → freq P i j=freq P k l
def arc (u : Mass n) (i j : Fin n) := ∑ p : Row n with p i=j,u p
def sizeM (u : Mass n) := ∑ p,u p
def suppM (u : Mass n) := univ.filter (fun p => 0<u p)
def off (i j : Fin n) : ℕ := if i=j then 0 else 1
def edge (p : Row n) (i j : Fin n) : ℕ := if p i=j then 1 else 0
def SimpleM (u : Mass n) := ∀ i j, arc u i j ≤ off i j
def DistinctM (u : Mass n) := ∀ p, u p≤1
def SafeM (u : Mass n) := ∀ p, 0<u p → Good p

lemma atom_le (P : Pool n) (p : Row n) : atom P p≤1 := by unfold atom;split <;> decide
lemma atom_pos : 0<atom P p ↔ p∈P := by unfold atom;split <;> simp_all
lemma atom_one : atom P p=1 ↔ p∈P := by simp [atom]
lemma atom_none : atom P p=0 ↔ p∉P := by simp [atom]
lemma atom_mono (h : P⊆Q) (p) : atom P p≤atom Q p := by
  by_cases e : p∈P
  · rw [atom_one.mpr e,atom_one.mpr (h e)]
  rw [atom_none.mpr e];exact Nat.zero_le _
lemma atom_join (d : Disjoint P Q) : atom (P∪Q)=atom P + atom Q := by
  funext p
  have h := wt_join d p
  unfold wt at h;rw [Pi.add_apply];omega
lemma atom_split (h : P⊆Q) : atom (Q\P)+atom P=atom Q := by
  rw [← atom_join sdiff_disjoint,sdiff_union_of_subset h]
@[simp] lemma atom_void : atom (∅ : Pool n)=0 := by funext p;simp [atom]
@[simp] lemma atom_singleton (p q : Row n) : atom {p} q=if q=p then 1 else 0 := by
  simp [atom]
@[simp] lemma sizeM_atom (P : Pool n) : sizeM (atom P)=P.card := by
  simp [sizeM,atom]
@[simp] lemma sizeM_zero : sizeM (0 : Mass n)=0 := by simp [sizeM]
@[simp] lemma sizeM_add (u v : Mass n) : sizeM (u+v)=sizeM u+sizeM v := by
  simp only [sizeM,Pi.add_apply,sum_add_distrib]
lemma sizeM_mono (h : ∀p,u p≤v p) : sizeM u≤ sizeM v := sum_le_sum (fun i _ => h i)
lemma mem_suppM : p∈suppM u ↔ 0<u p := by simp [suppM]
lemma DistinctM.recover (h : DistinctM u) : atom (suppM u)=u := by
  funext p;simp only [atom,mem_suppM]
  have := h p;split <;> omega
lemma DistinctM.card (h : DistinctM u) : (suppM u).card=sizeM u := by
  rw [← sizeM_atom,h.recover]
lemma SafeM.sub (h : SafeM u) : suppM u⊆D n := fun p m => goodD.mp (h p (mem_suppM.mp m))
lemma safe_atom : SafeM (atom P) ↔ P⊆D n :=
  ⟨fun h _ m => goodD.mp (h _ (atom_pos.mpr m)),fun s _ h => goodD.mpr (s (atom_pos.mp h))⟩
lemma DistinctM.restrict (h : DistinctM u) (l : ∀ p,v p≤u p) : DistinctM v :=
  fun p => (l p).trans (h p)
lemma SafeM.add (h : SafeM u) (g : SafeM v) : SafeM (u+v) := by
  intro p m;rw [Pi.add_apply] at m
  by_cases e : 0<u p
  · exact h p e
  exact g p (by omega)

@[simp] lemma arc_atom (P : Pool n) (i j : Fin n) : arc (atom P) i j=freq P i j := by
  unfold arc atom
  rw [sum_boole,Nat.cast_id]
  unfold freq;congr 1;ext x;simp;tauto
@[simp] lemma arc_zero (i j : Fin n) : arc 0 i j=0 := by simp [arc]
@[simp] lemma arc_add (u v : Mass n) (i j) : arc (u+v) i j=arc u i j+arc v i j := by
  simp only [arc,Pi.add_apply,sum_add_distrib]
@[simp] lemma freq_singleton (p : Row n) (i j) : freq {p} i j=edge p i j := by
  simp only [freq,card_filter,sum_singleton,edge]
lemma freq_join (d : Disjoint P Q) (i j) : freq (P∪Q) i j=freq P i j + freq Q i j := by
  rw [← arc_atom,atom_join d,arc_add,arc_atom,arc_atom]
lemma arc_bound (u : Mass n) (p : Row n) (i) : u p ≤ arc u i (p i) :=
  single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
lemma arc_mono (h : ∀p,u p≤v p) (i j) : arc u i j≤arc v i j :=
  sum_le_sum (fun p _ => h p)
lemma off_le (i j : Fin n) : off i j≤1 := by unfold off;split <;> decide
lemma Good.simple (h : Good p) : SimpleM (atom {p}) := by
  intro i j;rw [arc_atom,freq_singleton]
  by_cases e : i=j
  · subst j;simp [edge,h i]
  simp only [off,if_neg e,edge];split <;> decide
lemma SimpleM.dist [NeZero n] (h : SimpleM u) : DistinctM u :=
  fun p => (arc_bound u p 0).trans ((h _ _).trans (off_le ..))
lemma SimpleM.safe (h : SimpleM u) : SafeM u := by
  intro p e i eq;have l := (arc_bound u p i).trans (h _ _)
  rw [eq,off,if_pos rfl] at l;omega
lemma SimpleM.restrict (h : SimpleM u) (l : ∀ p,v p≤u p) : SimpleM v :=
  fun i j => (arc_mono l i j).trans (h i j)
lemma SimpleM.sparse (h : SimpleM (atom P)) : Sparse P := by
  intro p hp q hq ne x e
  have k := (h x (q x)).trans (off_le ..)
  rw [arc_atom,freq] at k
  exact ne (card_le_one.mp k p (mem_filter.mpr ⟨hp,e⟩) q (mem_filter.mpr ⟨hq,rfl⟩))

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n k l : ℕ} {P Q : Pool n} {p q : Row n} {u v : Mass n}
def Full (k : ℕ) (u : Mass n) := ∀ i j,arc u i j=k*off i j
lemma mass_row (u : Mass n) (i : Fin n) : (∑ j,arc u i j)=sizeM u :=
  sum_fiberwise _ (fun p : Row n => p i) u

lemma Full.size [NeZero n] (h : Full k u) : sizeM u=(n-1)*k := by
  let i : Fin n := 0
  rw [← mass_row u i,← sum_erase_add _ _ (mem_univ i),h,off,if_pos rfl,mul_zero,add_zero]
  rw [sum_const_nat (m:=k) (fun j hj => by
    rw [h,off,if_neg (mem_erase.mp hj).1.symm,mul_one]),card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

lemma Full.simple (h : Full 1 u) : SimpleM u :=
  fun i j => by rw [h,one_mul]
lemma Full.safe (h : Full k u) : SafeM u := by
  intro p m i eq
  have l := arc_bound u p i;rw [eq,h,off,if_pos rfl,mul_zero] at l;omega
lemma Full.bal (h : Full k (atom P)) : Balanced P := by
  intro i j r s hij hrs
  rw [← arc_atom,← arc_atom,h,h,off,off,if_neg hij,if_neg hrs]
lemma Full.plus (h : Full k u) (g : Full l v) : Full (k+l) (u+v) := by
  intro i j;rw [arc_add,h,g,Nat.add_mul]
lemma full_void : Full 0 (0 : Mass n) := by intro i j;rw [arc_zero,zero_mul]

lemma mem_factor_freq {B : Board (Fin n)} (h : Factor B P) (i j) :
    freq P i j=if j∈B i then 1 else 0 := by
  unfold freq
  by_cases e : j∈B i
  · obtain ⟨p,hp,un⟩ := h.choose e
    rw [if_pos e,card_eq_one]
    exact ⟨p,eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr hp,fun q hq => un q (mem_filter.mp hq)⟩⟩
  rw [if_neg e,card_eq_zero]
  refine eq_empty_iff_forall_notMem.mpr (fun p hp => ?_)
  obtain ⟨m,rfl⟩ := mem_filter.mp hp;exact e (h.has m _)
lemma Allowed.preserves {a : Event n} (h : Allowed (offboard n) a) :
    (∀ i j,freq a.1 i j=freq a.2 i j) ∧ SimpleM (atom a.1) ∧ SimpleM (atom a.2) := by
  obtain ⟨B,s,f,g⟩ := h
  have e (i j) : freq a.1 i j=freq a.2 i j := by rw [mem_factor_freq f,mem_factor_freq g]
  have l : SimpleM (atom a.1) := by
    intro i j;rw [arc_atom,mem_factor_freq f]
    by_cases y : j∈B i
    · rw [if_pos y,off,if_neg (mem_erase.mp (s i y)).1.symm]
    rw [if_neg y];exact Nat.zero_le _
  exact ⟨e,l,fun i j => by rw [arc_atom,← e,← arc_atom];exact l i j⟩

lemma full_perfect (h : IsPerfectSet n P) : Full 1 (atom P) := by
  intro i j;rw [arc_atom,one_mul]
  by_cases e : i=j
  · subst j
    rw [off,if_pos rfl,freq,card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun _ hm =>
      goodD.mpr (h.1 (mem_filter.mp hm).1) _ (mem_filter.mp hm).2
  obtain ⟨p,m,un⟩ := h.2.2 i j e
  rw [off,if_neg e,freq,card_eq_one]
  exact ⟨p,eq_singleton_iff_unique_mem.mpr
    ⟨mem_filter.mpr m,fun _ hm => un _ (mem_filter.mp hm)⟩⟩

lemma Balanced.full (A : Atlas n) (d : P⊆D n) (h : Balanced P) :
    Full (freq P A.r A.s) (atom P) := by
  intro i j;rw [arc_atom,off]
  by_cases e : i=j
  · subst j;rw [if_pos rfl,mul_zero,freq,card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun _ hm =>
      goodD.mpr (d (mem_filter.mp hm).1) _ (mem_filter.mp hm).2
  rw [if_neg e,mul_one];exact h _ _ _ _ e A.rs

lemma SimpleM.complete (hn : 2^64≤n) (h : SimpleM u) (size : sizeM u≤9)
    (G : Pool n) (hg : G.card≤n^64*n^(n/4)) :
    ∃ F : Pool n, F⊆D n ∧ Disjoint F G ∧ F.card+sizeM u=n-1 ∧ Full 1 (atom F+u) := by
  have : NeZero n := ⟨by omega⟩
  have d := h.dist
  obtain ⟨L,hL,m,f⟩ := fresh_extension hn (suppM u) h.safe.sub
    (SimpleM.sparse (by rw [d.recover];exact h)) (d.card.trans_le size) G hg
  refine ⟨L\suppM u,sdiff_subset.trans hL.1,f,?_,?_⟩
  · rw [← d.card,← card_union_of_disjoint sdiff_disjoint,sdiff_union_of_subset m,hL.2.1]
  have e := atom_split m;rw [d.recover] at e
  rw [e];exact full_perfect hL


namespace Atlas
variable (A : Atlas n)
noncomputable def changeFee (t p : Row n) : Charge n :=
  fun q => A.adj p q-A.adj t q-one p q

lemma weighted (F : Fin n → ℤ) (P : Pool n) (i : Fin n) :
    (∑ p∈P,F (p i))=∑ j,freq P i j • F j := by
  have e := sum_fiberwise_of_maps_to' (s:=P) (g:=fun p : Row n => p i)
    (fun p _ => mem_univ (p i)) F
  simp only [sum_const] at e;exact e.symm

lemma profile [NeZero n] (h : Full k (atom P)) (g : Full k (atom Q)) (t q : Row n) :
    (∑ p∈P,A.changeFee t p q)=(∑ p∈Q,A.changeFee t p q) := by
  have ec : P.card=Q.card := by rw [← sizeM_atom,h.size,← sizeM_atom Q,g.size]
  have eq (i j) : freq P i j=freq Q i j := by rw [← arc_atom,← arc_atom Q,h,g]
  have ee : (∑ p∈P,∑ x,A.coeff x (p x) q)=∑ p∈Q,∑ x,A.coeff x (p x) q := by
    rw [sum_comm,sum_comm (s:=Q)];apply sum_congr rfl;intro x _
    rw [weighted (fun j => A.coeff x j q) P x,weighted (fun j => A.coeff x j q) Q x]
    simp only [eq]
  simp only [changeFee,adj,sum_sub_distrib,sum_const,ee,ec];omega
end Atlas

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n : ℕ} {P Q : Pool n} {p q : Row n} {u v w : Mass n}
def Request (Z : Pool n) :=
  Z⊆D n ∧ Balanced Z ∧ Z.card ≤ (n-1)*2 ∧ (Z.card=(n-1)*2 →
    ∃ U ⊆ Z,U.card=n-1 ∧ ∃ a∈U,∃ b∈Z\U,∀ i j : Fin n,i≠j →
      freq (U.erase a) i j≤1 ∧ freq ((Z\U).erase b) i j≤1)
def Almost (u : Mass n) :=
  sizeM u=n-1 ∧ ∃ a : Row n,0<u a ∧ ∀ i j,arc u i j≤1+edge a i j

lemma Almost.add_one (h : SimpleM u) (c : sizeM u+1=n-1) (p : Row n) :
    Almost (u+atom {p}) := by
  refine ⟨by rw [sizeM_add,sizeM_atom,card_singleton,c],p,?_,?_⟩
  · rw [Pi.add_apply,atom_one.mpr (mem_singleton_self _)];omega
  intro i j;rw [arc_add,arc_atom,freq_singleton]
  exact Nat.add_le_add_right ((h i j).trans (off_le ..)) _

lemma Full.almost (hn : 2^64≤n) (h : Full 1 u) : Almost u := by
  have : NeZero n := ⟨by omega⟩
  have e : sizeM u=n-1 := by rw [h.size,mul_one]
  obtain ⟨p,m⟩ := card_pos.mp (show 0<(suppM u).card by rw [h.simple.dist.card,e];omega)
  exact ⟨e,p,mem_suppM.mp m,fun i j => ((h.simple i j).trans (off_le ..)).trans
    (Nat.le_add_right ..)⟩

lemma Almost.erase (h : Almost (atom P)) :
    ∃ a∈P,∀ i j,freq (P.erase a) i j≤1 := by
  obtain ⟨_,a,m,l⟩ := h
  have ma := atom_pos.mp m
  refine ⟨a,ma,fun i j => ?_⟩
  have e := l i j
  have d : Disjoint {a} (P.erase a) := by simp
  have b := freq_join d i j
  rw [singleton_union,insert_erase ma,freq_singleton] at b
  rw [arc_atom,b] at e;omega

lemma Request.block (hn : 2^64≤n) (h : Full 1 (atom P)) : Request P := by
  have : NeZero n := ⟨by omega⟩
  have e := h.size;rw [sizeM_atom,mul_one] at e
  exact ⟨safe_atom.mp h.safe,h.bal,by omega,by intro;omega⟩

lemma block_request (hn : 2^64≤n) (h : Full 1 u) :
    Request (suppM u) ∧ atom (suppM u)=u := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨Request.block hn (by rw [h.simple.dist.recover];exact h),h.simple.dist.recover⟩

lemma double_request (hn : 2^64≤n) (h : Full 2 w) (d : DistinctM w)
    (e : w=u+v) (a : Almost u) (b : Almost v) :
    Request (suppM w) ∧ atom (suppM w)=w := by
  have : NeZero n := ⟨by omega⟩
  have du : DistinctM u := d.restrict (fun p => by rw [e,Pi.add_apply];omega)
  have dv : DistinctM v := d.restrict (fun p => by rw [e,Pi.add_apply];omega)
  have s : suppM u⊆suppM w := by
    intro p hp;have := mem_suppM.mp hp
    rw [mem_suppM,e,Pi.add_apply];omega
  have diff : suppM w\suppM u=suppM v := by
    ext p;have m := d p;rw [e,Pi.add_apply] at m
    rw [mem_sdiff,mem_suppM,mem_suppM,mem_suppM,e,Pi.add_apply];omega
  have hu : Almost (atom (suppM u)) := du.recover.symm ▸ a
  have hv : Almost (atom (suppM v)) := dv.recover.symm ▸ b
  obtain ⟨x,hx,h1⟩ := hu.erase
  obtain ⟨y,hy,h2⟩ := hv.erase
  refine ⟨⟨h.safe.sub,Full.bal (k:=2) (by rw [d.recover];exact h),
    (d.card.trans h.size).le,fun _ => ⟨suppM u,s,du.card.trans a.1,x,hx,?_⟩⟩,d.recover⟩
  rw [diff];exact ⟨y,hy,fun i j _ => ⟨h1 i j,h2 i j⟩⟩


end Fresh

-- Fresh triples, signed labels and the composable cover invariant.

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n : ℕ} {S : Type} {p q : Row n}
def bit (a : Bool) : ℕ := if a then 1 else 0
lemma bit_le (a : Bool) : bit a≤1 := by cases a <;> decide
@[simp] lemma bit_not (a : Bool) : bit (!a)=1-bit a := by cases a <;> decide
lemma bit_inj {a b : Bool} : bit a=bit b → a=b := by cases a <;> cases b <;> decide
def switched (a : Bool) (u : Mass n) : Mass n := if a then u else 0
lemma switched_app (a : Bool) (u : Mass n) (q) : switched a u q=bit a*u q := by
  cases a <;> simp [switched,bit]
lemma switched_arc (a : Bool) (u : Mass n) (i j) :
    arc (switched a u) i j=bit a*arc u i j := by cases a <;> simp [switched,bit]
lemma switched_size (a : Bool) (u : Mass n) :
    sizeM (switched a u)=bit a*sizeM u := by cases a <;> simp [switched,bit]
lemma two_atoms (h : p≠q) : atom {p,q}=atom {p}+atom {q} := by
  rw [← atom_join (show Disjoint ({p}:Pool n) {q} by simpa using h),singleton_union]
lemma Apart.symm (h : Apart p q) : Apart q p := fun i => (h i).symm
lemma Apart.edge_excl (h : Apart p q) (i j) :
    edge p i j=0 ∨ edge q i j=0 := by
  by_cases e : p i=j
  · right;exact if_neg (fun t => h i (e.trans t.symm))
  exact Or.inl (if_neg e)
lemma edge_le (p : Row n) (i j) : edge p i j≤1 := by unfold edge;split <;> decide
lemma Good.edge_off (h : Good p) (i j) : edge p i j≤off i j := by
  simpa only [arc_atom,freq_singleton] using h.simple i j
lemma simple_add [NeZero n] {u : Mass n} (h : SimpleM u) (g : Good p)
    (d : ∀ q,0<u q → Apart q p) : SimpleM (u+atom {p}) := by
  intro i j;rw [arc_add,arc_atom,freq_singleton]
  by_cases e : p i=j
  · have z : arc u i j=0 := by
      apply sum_eq_zero
      intro q hq
      exact Nat.eq_zero_of_not_pos (fun m => d q m i ((mem_filter.mp hq).2.trans e.symm))
    rw [z,zero_add];exact g.edge_off i j
  rw [edge,if_neg e,add_zero];exact h i j

structure Port (n : ℕ) (S : Type) where
  p : Row n
  z : Row n
  v : Row n
  w : Row n
  flag : S → Bool
  gp : Good p
  gz : Good z
  pz : Apart p z
  zv : z≠v
  zw : z≠w
  vw : v≠w
  pair : Factor (fun x => {p x,z x}) {v,w}
namespace Port
variable (a : Port n S)
def group : Pool n := {a.z,a.v,a.w}
def piece (b : Bool) : Mass n := if b then atom {a.v,a.w} else atom {a.z}
def out (s : S) := a.piece (a.flag s)
def left (s : S) := a.piece (!a.flag s)
lemma size : a.group.card=3 := by
  rw [group,card_insert_of_notMem (by simp [a.zv,a.zw]),card_pair a.vw]
@[simp] lemma piece_zero : a.piece false=atom {a.z} := rfl
@[simp] lemma piece_one : a.piece true=atom {a.v}+atom {a.w} := two_atoms a.vw
lemma sum_piece (b : Bool) : a.piece b+a.piece (!b)=atom a.group := by
  have e : atom a.group=atom {a.z}+atom {a.v,a.w} := by
    rw [← atom_join (show Disjoint ({a.z}:Pool n) {a.v,a.w} by simp [a.zv,a.zw]),
      singleton_union];rfl
  cases b
  · exact e.symm
  · exact (add_comm _ _).trans e.symm
lemma piece_arc (b : Bool) (i j) :
    arc (a.piece b) i j=edge a.z i j+bit b*edge a.p i j := by
  cases b
  · simp [bit]
  change arc (atom {a.v,a.w}) i j=edge a.z i j+1*edge a.p i j
  rw [arc_atom,mem_factor_freq a.pair,← mem_factor_freq (duo a.pz),
    ← arc_atom,two_atoms (distinctRow _ _ a.pz i),arc_add,arc_atom,arc_atom,
    freq_singleton,freq_singleton,one_mul,Nat.add_comm]
lemma piece_size (b : Bool) : sizeM (a.piece b)=1+bit b := by
  cases b <;> simp [bit]
lemma piece_simple (b : Bool) : SimpleM (a.piece b) := by
  intro i j;rw [a.piece_arc]
  have k := a.gp.edge_off i j
  have l := a.gz.edge_off i j
  have e := a.pz.edge_excl i j
  cases b <;> simp only [bit,Bool.false_eq_true,if_false,if_true,zero_mul,one_mul] <;> omega
lemma valid : a.group⊆D n := by
  rw [← safe_atom,← a.sum_piece false]
  exact (a.piece_simple _).safe.add (a.piece_simple _).safe
end Port

abbrev limit (n : ℕ) := n^64*n^(n/4)
lemma new_port (hn : 2^64≤n) (hp : Good p) (b : S→Bool) (E G : Pool n)
    (le : E.card≤17) (lg : G.card≤limit n) :
    ∃ a : Port n S,a.p=p ∧ a.flag=b ∧ Disjoint a.group G ∧ ∀ q∈E,Apart q a.z := by
  let A := insert p (insert (1 : Row n) E)
  have sz : A.card≤19 :=
    (card_insert_le ..).trans (by have := card_insert_le (1 : Row n) E;omega)
  obtain ⟨z,v,w,d,dis,x,y,t,f⟩ := relay p A G (mem_insert_self ..)
    (by rw [Fintype.card_fin];exact hn) sz (by rw [Fintype.card_fin];exact lg)
  have gz : Good z := fun i => (d 1 (mem_insert_of_mem (mem_insert_self ..)) i).symm
  exact ⟨⟨p,z,v,w,b,hp,gz,d p (mem_insert_self ..),x,y,t,f⟩,rfl,rfl,dis,
    fun q m => d q (mem_insert_of_mem (mem_insert_of_mem m))⟩

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

abbrev Wires (n : ℕ) (S : Type) := List (Port n S)
abbrev Demand (n : ℕ) (S : Type) := S → Mass n
variable {n : ℕ} {S : Type} {W V : Wires n S} {a b : Port n S} {G H : Pool n}
def bundle (W : Wires n S) : Mass n := (W.map fun a => atom a.group).sum
def used (W : Wires n S) (s : S) : Mass n := (W.map fun a => a.out s).sum
def rest (W : Wires n S) (s : S) : Mass n := (W.map fun a => a.left s).sum
def active (W : Wires n S) (s : S) : Mass n :=
  (W.map fun a => switched (a.flag s) (atom {a.p})).sum
def population (W : Wires n S) (s : S) : ℕ := (W.map fun a => bit (a.flag s)).sum
def bases (W : Wires n S) : Mass n := (W.map fun a => atom {a.z}).sum
def Separated (W : Wires n S) (G : Pool n) := ∀ q,bundle W q≤atom G q
def Constant (W : Wires n S) := ∀ s t,active W s=active W t
def Monochrome (W : Wires n S) (p : Row n) := ∀ a∈W,a.p=p

@[simp] lemma bundle_nil : bundle ([] : Wires n S)=0 := rfl
@[simp] lemma used_nil (s : S) : used ([] : Wires n S) s=0 := rfl
@[simp] lemma rest_nil (s : S) : rest ([] : Wires n S) s=0 := rfl
@[simp] lemma active_nil (s : S) : active ([] : Wires n S) s=0 := rfl
@[simp] lemma population_nil (s : S) : population ([] : Wires n S) s=0 := rfl
@[simp] lemma bases_nil : bases ([] : Wires n S)=0 := rfl
@[simp] lemma bundle_cons (a : Port n S) (W) :
    bundle (a::W)=atom a.group + bundle W := by simp [bundle]
@[simp] lemma used_cons (a : Port n S) (W s) :
    used (a::W) s=a.out s+used W s := by simp [used]
@[simp] lemma rest_cons (a : Port n S) (W s) :
    rest (a::W) s=a.left s+rest W s := by simp [rest]
@[simp] lemma active_cons (a : Port n S) (W s) :
    active (a::W) s=switched (a.flag s) (atom {a.p})+active W s := by simp [active]
@[simp] lemma population_cons (a : Port n S) (W s) :
    population (a::W) s=bit (a.flag s)+population W s := by simp [population]
@[simp] lemma bases_cons (a : Port n S) (W) :
    bases (a::W)=atom {a.z}+bases W := by simp [bases]

@[simp] lemma bundle_append (W V : Wires n S) :
    bundle (W++V)=bundle W+bundle V := by simp [bundle]
@[simp] lemma used_append (W V : Wires n S) (s) :
    used (W++V) s=used W s+used V s := by simp [used]
@[simp] lemma rest_append (W V : Wires n S) (s) :
    rest (W++V) s=rest W s+rest V s := by simp [rest]
@[simp] lemma active_append (W V : Wires n S) (s) :
    active (W++V) s=active W s+active V s := by simp [active]
@[simp] lemma population_append (W V : Wires n S) (s) :
    population (W++V) s=population W s+population V s := by simp [population]
@[simp] lemma bases_append (W V : Wires n S) :
    bases (W++V)=bases W+bases V := by simp [bases]

lemma parts (W : Wires n S) (s) : used W s+rest W s=bundle W := by
  induction W with
  | nil => simp
  | cons a W ih =>
    rw [used_cons,rest_cons,bundle_cons,add_add_add_comm,ih,Port.out,Port.left,Port.sum_piece]
lemma bundle_safe (W : Wires n S) : SafeM (bundle W) := by
  induction W with
  | nil => intro p h;simp at h
  | cons a W ih => rw [bundle_cons];exact (safe_atom.mpr a.valid).add ih
lemma bundle_size (W : Wires n S) : sizeM (bundle W)=3*W.length := by
  induction W with
  | nil => simp
  | cons a W ih => rw [bundle_cons,sizeM_add,sizeM_atom,a.size,ih,List.length_cons];omega
lemma base_size (W : Wires n S) : sizeM (bases W)=W.length := by
  induction W with
  | nil => simp
  | cons a W ih => rw [bases_cons,sizeM_add,sizeM_atom,card_singleton,ih,List.length_cons];omega
lemma base_le (W : Wires n S) (q) : bases W q≤bundle W q := by
  induction W with
  | nil => exact le_rfl
  | cons a W ih =>
    rw [bundle_cons,bases_cons,Pi.add_apply,Pi.add_apply]
    exact Nat.add_le_add (atom_mono (singleton_subset_iff.mpr (mem_insert_self ..)) _) ih
lemma used_arc (W : Wires n S) (s i j) :
    arc (used W s) i j=arc (bases W) i j+arc (active W s) i j := by
  induction W with
  | nil => simp
  | cons a W ih =>
    rw [used_cons,bases_cons,active_cons,arc_add,arc_add,arc_add,Port.out,a.piece_arc,
      ih,switched_arc,arc_atom,arc_atom,freq_singleton,freq_singleton];omega

lemma Separated.enlarge (h : Separated W G) (l : G⊆H) : Separated W H :=
  fun p => (h p).trans (atom_mono l p)
lemma Separated.dist (h : Separated W G) : DistinctM (bundle W) :=
  fun p => (h p).trans (atom_le ..)
lemma Separated.concat (h : Separated W G) (e : Separated V H) (d : Disjoint G H) :
    Separated (W++V) (G∪H) := by
  intro p;rw [bundle_append,atom_join d,Pi.add_apply,Pi.add_apply]
  exact Nat.add_le_add (h p) (e p)
lemma Separated.fst (h : Separated (W++V) G) : Separated W G := by
  intro p;have e := h p;rw [bundle_append,Pi.add_apply] at e;omega
lemma Separated.snd (h : Separated (W++V) G) : Separated V G := by
  intro p;have e := h p;rw [bundle_append,Pi.add_apply] at e;omega
lemma Separated.uncons (h : Separated (a::W) G) : Separated W G := by
  intro p;have e := h p;rw [bundle_cons,Pi.add_apply] at e;omega
lemma Separated.single (a : Port n S) : Separated [a] a.group := by
  intro p;simp
lemma Monochrome.population_eq {p : Row n} (h : Monochrome W p) (s) :
    population W s=active W s p := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    have hp := h a List.mem_cons_self
    rw [population_cons,active_cons,Pi.add_apply,switched_app,hp,atom_one.mpr
      (mem_singleton_self _),Nat.mul_one,ih (fun e he => h e (List.mem_cons_of_mem _ he))]

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

abbrev Menu (n : ℕ) := Finset (Pool n)
variable {n c d e : ℕ} {S : Type} {W V : Wires n S} {G H T U : Pool n}
  {P Q : Menu n} {u v : Mass n} {D₁ D₂ : Demand n S}

def Budget (G : Pool n) (c : ℕ) := G.card+2*n*c ≤ limit n
lemma Budget.small (h : Budget G c) (e : d≤ c) : Budget G d :=
  le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _) h
lemma Budget.now (h : Budget G c) : G.card≤limit n :=
  (Nat.le_add_right ..).trans h
lemma Budget.after (h : Budget G c) (l : T.card≤2*n*e) (m : e+d≤ c) :
    Budget (G∪T) d := by
  have s := h.small m;unfold Budget at *
  rw [Nat.mul_add] at s;have := card_union_le G T;omega
lemma Budget.extend (h : Budget G c) (m : T.card+2*n*d ≤ 2*n*c) :
    Budget (G∪T) d := by
  unfold Budget at *;have := card_union_le G T;omega

inductive Paid (P : Menu n) : Mass n → Prop where
  | empty : Paid P 0
  | single {Z : Pool n} : Z∈P → Paid P (atom Z)
  | join {u v : Mass n} : Paid P u → Paid P v → Paid P (u+v)

lemma Paid.mono (h : Paid P u) (s : P⊆Q) : Paid Q u := by
  induction h with
  | empty => exact .empty
  | single m => exact .single (s m)
  | join _ _ a b => exact .join a b

def Options (P : Menu n) (c : ℕ) := P.card≤ c ∧ ∀ Z∈P,Request Z
lemma Options.join (h : Options P c) (g : Options Q d) : Options (P∪Q) (c+d) := by
  refine ⟨(card_union_le ..).trans (Nat.add_le_add h.1 g.1),fun Z m => ?_⟩
  exact (mem_union.mp m).elim (h.2 Z) (g.2 Z)

structure Stage (G : Pool n) (c : ℕ) (W : Wires n S) (D₁ : Demand n S) (T : Pool n) : Prop where
  safe : T⊆D n
  dis : Disjoint T G
  bound : T.card≤2*n*c
  sep : Separated W T
  len : W.length≤ c
  plan : ∃ P,Options P c ∧ ∀ s,∃ v,Paid P v ∧ v+rest W s=atom T+D₁ s

lemma Stage.relax (h : Stage G c W D₁ T) (l : c≤d) : Stage G d W D₁ T := by
  obtain ⟨P,m,e⟩ := h.plan
  exact ⟨h.safe,h.dis,h.bound.trans (Nat.mul_le_mul_left _ l),h.sep,h.len.trans l,
    P,⟨m.1.trans l,m.2⟩,e⟩
lemma Stage.reform (h : Stage G c W D₁ T) (sep : Separated V T) (len : V.length≤ c)
    (e : ∀ s,D₁ s+rest V s=D₂ s+rest W s) : Stage G c V D₂ T := by
  obtain ⟨P,m,r⟩ := h.plan
  refine ⟨h.safe,h.dis,h.bound,sep,len,P,m,fun s => ?_⟩
  obtain ⟨u,a,b⟩ := r s
  refine ⟨u,a,?_⟩;funext q
  have x := congrFun b q;have y := congrFun (e s) q
  simp only [Pi.add_apply] at x y ⊢;omega
lemma Stage.rename (h : Stage G c W D₁ T) (e : ∀s,D₁ s=D₂ s) : Stage G c W D₂ T :=
  h.reform h.sep h.len (fun s => by rw [e])
lemma Stage.join (h : Stage G c W D₁ T) (g : Stage (G∪T) d V D₂ U) :
    Stage G (c+d) (W++V) (D₁+D₂) (T∪U) := by
  obtain ⟨P,m,r⟩ := h.plan
  obtain ⟨Q,l,t⟩ := g.plan
  obtain ⟨uf,ut⟩ := disjoint_union_right.mp g.dis
  refine ⟨union_subset h.safe g.safe,disjoint_union_left.mpr ⟨h.dis,uf⟩,?_,
    h.sep.concat g.sep ut.symm,?_,P∪Q,m.join l,fun s => ?_⟩
  · rw [Nat.mul_add];exact (card_union_le ..).trans (Nat.add_le_add h.bound g.bound)
  · rw [List.length_append];exact Nat.add_le_add h.len g.len
  obtain ⟨u,a,b⟩ := r s;obtain ⟨v,a',b'⟩ := t s
  refine ⟨u+v,(a.mono subset_union_left).join (a'.mono subset_union_right),?_⟩
  rw [rest_append,add_add_add_comm,b,b',atom_join ut.symm,Pi.add_apply,add_add_add_comm]

lemma Stage.close (h : Stage G c W D₁ T) (g : Stage (G∪T) d [] (rest W) U) :
    Stage G (c+d) [] D₁ (T∪U) :=
  (h.join g).reform (by intro q;simp) (by simp) (by intro s;simp)
lemma stage_nil (G : Pool n) (c : ℕ) : Stage G c ([] : Wires n S) 0 ∅ := by
  refine ⟨empty_subset _,by simp,by simp,by intro q;simp,by simp,∅,
    ⟨by simp,by simp⟩,fun s => ⟨0,.empty,by simp⟩⟩

def Tiled (P : Menu n) (u : Mass n) :=
  ∃ Q ⊆ P,(∀ Z∈Q,∀ p∈Z,0<u p) ∧ ∀ p,0<u p → ∃! Z,Z∈Q ∧ p∈Z

lemma Paid.tile (h : Paid P u) (d : DistinctM u) : Tiled P u := by
  induction h with
  | empty => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | @single Z m =>
    refine ⟨{Z},singleton_subset_iff.mpr m,?_,?_⟩
    · intro Y e;rw [mem_singleton.mp e];exact fun p hp => atom_pos.mpr hp
    intro p hp;exact ⟨Z,⟨mem_singleton_self _,atom_pos.mp hp⟩,fun _ h => mem_singleton.mp h.1⟩
  | @join a b _ _ l r =>
    obtain ⟨A,m,s,t⟩ := l (d.restrict (fun p => Nat.le_add_right ..))
    obtain ⟨B,m',s',t'⟩ := r (d.restrict (fun p => Nat.le_add_left ..))
    refine ⟨A∪B,union_subset m m',?_,?_⟩
    · intro Z hz p hp;rw [Pi.add_apply]
      rcases mem_union.mp hz with h|h
      · have := s Z h p hp;omega
      have := s' Z h p hp;omega
    intro p e;have k := d p;rw [Pi.add_apply] at k e
    by_cases a' : 0<a p
    · obtain ⟨Z,⟨z,g⟩,u⟩ := t p a'
      refine ⟨Z,⟨mem_union_left _ z,g⟩,?_⟩
      rintro Y ⟨mY,gY⟩
      rcases mem_union.mp mY with h|h
      · exact u Y ⟨h,gY⟩
      have := s' Y h p gY;omega
    obtain ⟨Z,⟨z,g⟩,u⟩ := t' p (by omega)
    refine ⟨Z,⟨mem_union_right _ z,g⟩,?_⟩
    rintro Y ⟨mY,gY⟩
    rcases mem_union.mp mY with h|h
    · have := s Y h p gY;omega
    exact u Y ⟨h,gY⟩

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n c : ℕ} {S I : Type} [Fintype I] {W V : Wires n S} {G H T U : Pool n}
  {P Q : Menu n} {u v : Mass n} {D₁ D₂ : Demand n S}
def Listed (u : Mass n) := Request (suppM u) ∧ atom (suppM u)=u

lemma choose_menu (code : S→I) (h : Fintype.card I≤ c) (d : Demand n S)
    (ok : ∀s,Listed (d s)) (same : ∀s t,code s=code t → d s=d t) :
    ∃ P, Options P c ∧ ∀ s,Paid P (d s) := by
  classical
  let choice (i : I) : Pool n :=
    if m : ∃ s,code s=i then suppM (d m.choose) else ∅
  let K := univ.filter (fun i => ∃ s,code s=i)
  refine ⟨K.image choice,⟨card_image_le.trans ((card_le_univ _).trans h),?_⟩,?_⟩
  · intro Z m;obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    have e := (mem_filter.mp hi).2;unfold choice;rw [dif_pos e];exact (ok _).1
  intro s;have e : ∃ t,code t=code s := ⟨s,rfl⟩
  have eq : choice (code s)=suppM (d s) := by
    unfold choice;rw [dif_pos e,same _ _ e.choose_spec]
  rw [← (ok s).2,← eq]
  exact .single (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,e⟩))

lemma assemble (code : S→I) (h : Fintype.card I≤ c) (F : Pool n)
    (safe : T⊆D n) (dis : Disjoint T G) (size : T.card≤2*n*c)
    (e : atom T=atom F+bundle W) (len : W.length≤ c)
    (listed : ∀s,Listed (atom F+(used W s+D₁ s)))
    (same : ∀s t,code s=code t → used W s+D₁ s=used W t+D₁ t) :
    Stage G c W D₁ T := by
  obtain ⟨P,m,r⟩ := choose_menu code h (fun s => atom F+(used W s+D₁ s))
    listed (fun s t a => congrArg _ (same s t a))
  refine ⟨safe,dis,size,?_,len,P,m,fun s => ⟨_,r s,?_⟩⟩
  · intro p;rw [e,Pi.add_apply];omega
  rw [e,← parts W s];ac_rfl

lemma single_gate (hn : 2^64≤n) (bg : Budget G c) (code : S → I) (hc : Fintype.card I≤ c)
    (avoid : Disjoint H G) (w : atom H=bundle W) (len : W.length≤ c)
    (sz : H.card+n ≤ 2*n*c)
    (h : SimpleM u) (small : sizeM u≤9)
    (agree : ∀s i j,arc (used W s+D₁ s) i j=arc u i j)
    (same : ∀s t,code s=code t → used W s+D₁ s=used W t+D₁ t) :
    ∃ T,Stage G c W D₁ T := by
  have l : (G∪H).card≤limit n := (card_union_le ..).trans
    ((Nat.add_le_add_left (by omega : H.card≤2*n*c) _).trans bg)
  obtain ⟨F,f,g,fc,full⟩ := h.complete hn small _ l
  obtain ⟨fg,fh⟩ := disjoint_union_right.mp g
  have hd : H⊆D n := safe_atom.mp (w.symm ▸ bundle_safe W)
  refine ⟨F∪H,assemble code hc F (union_subset f hd) (disjoint_union_left.mpr ⟨fg,avoid⟩)
    (by rw [card_union_of_disjoint fh];omega) (by rw [atom_join fh,w]) len ?_ same⟩
  intro s;apply block_request hn
  intro i j;rw [arc_add,agree,← arc_add,full]

lemma Separated.new_port_disjoint {a : Port n S} (h : Separated W G)
    (e : Disjoint a.group G) : ∀ q, bundle W q+atom a.group q≤1 := by
  intro q
  have k := atom_le (G∪a.group) q;rw [atom_join e.symm,Pi.add_apply] at k
  have := h q;omega

lemma SimpleM.out_old {a : Port n S} (s : S) : SimpleM (a.left s) := a.piece_simple _

end Fresh

-- Singleton events, renewal and terminal requests.

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n : ℕ} {S : Type} {p q : Row n} {a b : Port n S} {G : Pool n}

lemma Port.base (a : Port n S) [NeZero n] :
    SimpleM (atom {a.p}+atom {a.z}) := by
  apply simple_add a.gp.simple a.gz
  intro q h;rw [mem_singleton.mp (atom_pos.mp h)];exact a.pz

lemma renew (hn : 2^64≤n) (bg : Budget G 2) (a : Port n S) :
    ∃ b : Port n S, ∃ T, b.p=a.p ∧ b.flag=a.flag ∧ Stage G 2 [b] (rest [a]) T := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨b,bp,bf,d,ex⟩ := new_port hn a.gp a.flag {a.z} G (by simp) bg.now
  have m := ex a.z (mem_singleton_self _)
  have hs : SimpleM (atom {a.p}+atom {a.z}+atom {b.z}) := by
    apply simple_add a.base b.gz
    intro q h;rw [Pi.add_apply,atom_singleton,atom_singleton] at h
    by_cases u : q=a.p
    · rw [u,←bp];exact b.pz
    rw [if_neg u,zero_add] at h
    by_cases v : q=a.z
    · rw [v];exact m
    rw [if_neg v] at h;omega
  obtain ⟨T,t⟩ := single_gate (W:=[b]) (D₁:=rest [a]) hn bg a.flag (by decide) d
    (by simp) (by simp) (by rw [b.size];omega) hs (by simp) (by
      intro s i j
      simp only [used_cons,rest_cons,used_nil,rest_nil,add_zero,Port.out,Port.left,arc_add,
        Port.piece_arc,bp,bf,arc_atom,freq_singleton]
      cases a.flag s <;> simp [bit] <;> omega)
    (by intro s t e;simp only [used_cons,rest_cons,used_nil,rest_nil,Port.out,Port.left,bf,e])
  exact ⟨b,T,bp,bf,t⟩

lemma terminal (hn : 2^64≤n) (bg : Budget G 1) (a : Port n S) (b : Bool)
    (e : ∀s,a.flag s=b) : ∃ T,Stage G 1 [] (rest [a]) T := by
  exact single_gate (H:=∅) hn bg (fun _ => ()) (by decide) (by simp) (by simp)
    (by simp) (by rw [card_empty];omega) (a.piece_simple (!b))
    (by rw [a.piece_size];have := bit_le b;simp only [bit_not];omega)
    (by intro s i j;simp only [used_nil,zero_add,rest_cons,rest_nil,add_zero,Port.left,e])
    (by intro s t _;simp only [used_nil,rest_cons,rest_nil,Port.left,e])

def sourceD (p : Row n) (f : S → Bool) (s : S) := switched (f s) (atom {p})
lemma source_gate (hn : 2^64≤n) (bg : Budget G 2) (hp : Good p) (f : S → Bool) :
    ∃ a : Port n S, ∃ T, a.p=p ∧ a.flag=(fun s => !f s) ∧
      Stage G 2 [a] (sourceD p f) T := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a,ap,af,d,_⟩ := new_port hn hp (fun s => !f s) ∅ G (by simp) bg.now
  obtain ⟨T,t⟩ := single_gate (W:=[a]) (D₁:=sourceD p f) hn bg f (by decide) d
    (by simp) (by simp) (by rw [a.size];omega) a.base (by simp)
    (by
      intro s i j
      simp only [used_cons,used_nil,add_zero,Port.out,arc_add,Port.piece_arc,sourceD,switched_arc,
        ap,af,arc_atom,freq_singleton]
      cases f s <;> simp [bit] <;> omega)
    (by intro s t e;simp only [used_cons,used_nil,Port.out,sourceD,af,e])
  exact ⟨a,T,ap,af,t⟩


end Fresh

-- A selector with an explicit split into almost disjoint halves.

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n : ℕ} {S : Type} {p q x y z : Row n} {a b c d : Port n S}
  {u v m f g : Mass n}
lemma paired_blocks (hn : 2^64≤n) (h : Full 1 u) (t : Full 1 v)
    (e : m=u+v) (dist : DistinctM m) : Listed m := by
  exact double_request hn (e.symm ▸ h.plus t) dist e (h.almost hn) (t.almost hn)

lemma half_less (hn : 2^64≤n) (h : Full 1 (u+atom {p})) (q : Row n) :
    Almost (u+atom {q}) := by
  have : NeZero n := ⟨by omega⟩
  have s := h.size;rw [sizeM_add,sizeM_atom,card_singleton,mul_one] at s
  exact Almost.add_one (h.simple.restrict (fun r => Nat.le_add_right ..)) s q

lemma split_pair (hn : 2^64≤n) (h : Full 1 (u+atom {z})) (t : Full 1 (v+atom {p}))
    (sw : ∀i j,edge x i j+edge y i j=edge z i j+edge p i j)
    (e : m=u+(atom {x}+atom {y})+v) (dist : DistinctM m) : Listed m := by
  refine double_request hn ?_ dist (show m=(u+atom {x})+(v+atom {y}) by rw [e];ac_rfl)
    (half_less hn h _) (half_less hn t _)
  intro i j
  have r := h i j;have s := t i j
  rw [e,arc_add,arc_add,arc_add,arc_atom,arc_atom,freq_singleton,freq_singleton,sw]
  rw [arc_add,arc_atom,freq_singleton] at r s;omega

lemma Port.flip_edges (a : Port n S) (i j) :
    edge a.v i j+edge a.w i j=edge a.z i j+edge a.p i j := by
  have t := a.piece_arc true i j
  rw [Port.piece_one,arc_add,arc_atom,arc_atom,freq_singleton,freq_singleton] at t
  exact t.trans (by rw [show bit true=1 by rfl,one_mul])

def three (f : Mass n) (a c d : Port n S) (x z w : Bool) :=
  f+a.piece x+c.piece z+d.piece w
def deck (a c d : Port n S) := atom {a.p}+atom {a.z}+atom {c.z}+atom {d.z}

lemma cover_three (cp : c.p=a.p) (dp : d.p=a.p) (h : Full 1 (f+deck a c d))
    {x z w : Bool} (eq : bit x+bit z+bit w=1) : Full 1 (three f a c d x z w) := by
  intro i j
  have t := h i j
  have l := congrArg (fun r : ℕ => r*edge a.p i j) eq
  simp only [Nat.add_mul,one_mul] at l
  simp only [three,deck,arc_add,arc_atom,freq_singleton,Port.piece_arc,cp,dp] at t ⊢
  omega

lemma cover_two (hn : 2^64≤n) (cp : c.p=a.p) (dp : d.p=a.p)
    (h : Full 1 (f+deck a c d)) (k : Full 1 (v+atom {a.p}))
    {x z w : Bool} (eq : bit x+bit z+bit w=2)
    (e : m=three f a c d x z w+v) (dist : DistinctM m) : Listed m := by
  by_cases xx : x=true
  · have l : bit false+bit z+bit w=1 := by rw [xx,show bit true=1 by rfl] at eq;rw [show bit false=0 by rfl];omega
    have u := cover_three cp dp h l
    let r := f+c.piece z+d.piece w
    have a1 : Full 1 (r+atom {a.z}) := by
      rw [show r+atom {a.z}=three f a c d false z w by
        unfold r three;rw [Port.piece_zero];ac_rfl];exact u
    apply split_pair hn a1 k a.flip_edges _ dist
    rw [e,xx,three,Port.piece_one];unfold r;ac_rfl
  have zz : z=true := by
    by_contra nz;have le := bit_le w
    rw [show bit x=0 from if_neg xx,show bit z=0 from if_neg nz] at eq;omega
  have l : bit x+bit false+bit w=1 := by
    rw [zz,show bit true=1 by rfl] at eq;rw [show bit false=0 by rfl];omega
  have u := cover_three cp dp h l
  let r := f+a.piece x+d.piece w
  have a1 : Full 1 (r+atom {c.z}) := by
    rw [show r+atom {c.z}=three f a c d x false w by
      unfold r three;rw [Port.piece_zero];ac_rfl];exact u
  have kc : Full 1 (v+atom {c.p}) := by rw [cp];exact k
  apply split_pair hn a1 kc c.flip_edges _ dist
  rw [e,zz,three,Port.piece_one];unfold r;ac_rfl

lemma four_pieces (hn : 2^64≤n) (bp : b.p=a.p) (cp : c.p=a.p) (dp : d.p=a.p)
    (h : Full 1 (f+deck a c d)) (k : Full 1 (g+(atom {b.p}+atom {b.z})))
    {x y z w : Bool} (eq : bit x+bit y+bit z+bit w=2)
    (e : m=three f a c d x z w+(g+b.piece y)) (dist : DistinctM m) : Listed m := by
  cases y
  · rw [show bit false=0 by rfl] at eq
    have s : Full 1 (g+b.piece false+atom {a.p}) := by
      rw [Port.piece_zero,←bp,add_assoc,add_comm (atom {b.z})];exact k
    exact cover_two hn cp dp h s (by omega) e dist
  rw [show bit true=1 by rfl] at eq
  have s : Full 1 (g+b.piece true) := by
    intro i j;rw [arc_add,b.piece_arc,show bit true=1 by rfl,one_mul,Nat.add_comm (edge b.z _ _)]
    simpa only [arc_add,arc_atom,freq_singleton] using k i j
  exact paired_blocks hn (cover_three cp dp h (by omega)) s e dist

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n : ℕ} {S : Type} {p q : Row n} {u : Mass n} {a b c d : Port n S}
  {G H T F K : Pool n}
lemma simple_grow [NeZero n] (h : SimpleM (u+atom {p})) (g : Good q) (e : Apart p q)
    (d : ∀r,0<u r → Apart r q) : SimpleM (u+atom {p}+atom {q}) := by
  apply simple_add h g;intro r m
  by_cases eq : r=p
  · rw [eq];exact e
  rw [Pi.add_apply,atom_singleton,if_neg eq,add_zero] at m;exact d r m

lemma simple_deck (hn : 2^64≤n) (cp : c.p=a.p) (dp : d.p=a.p)
    (ac : Apart a.z c.z) (ad : Apart a.z d.z) (cd : Apart c.z d.z) :
    SimpleM (deck a c d) := by
  have : NeZero n := ⟨by omega⟩
  have ck : SimpleM (atom {a.p}+atom {a.z}+atom {c.z}) := by
    apply simple_grow a.base c.gz ac
    intro r m;rw [mem_singleton.mp (atom_pos.mp m),←cp];exact c.pz
  apply simple_grow ck d.gz cd
  intro r m
  by_cases e : r=a.z
  · rw [e];exact ad
  rw [Pi.add_apply,atom_singleton a.z,if_neg e,add_zero] at m
  rw [mem_singleton.mp (atom_pos.mp m),←dp];exact d.pz

lemma choose_outputs (hn : 2^64≤n) (bg : Budget G 16) (a b : Port n S) (f g : S→Bool) :
    ∃ c d : Port n S,∃ H : Pool n, c.p=a.p ∧ d.p=a.p ∧ c.flag=f ∧ d.flag=g ∧
        H.card=6 ∧ Disjoint H G ∧ atom H=bundle [c,d] ∧ SimpleM (deck a c d) := by
  obtain ⟨c,cp,cf,cg,hc⟩ := new_port hn a.gp f {a.z,b.z} G
    (by have u := card_insert_le a.z {b.z};rw [card_singleton] at u;omega) bg.now
  have l : (G∪c.group).card≤limit n := by
    have u := card_union_le G c.group;rw [c.size] at u;unfold Budget at bg;omega
  have k : ({a.z,b.z,c.z} : Pool n).card≤17 := by
    have x := card_insert_le a.z {b.z,c.z};have y := card_insert_le b.z {c.z}
    rw [card_singleton] at y;omega
  obtain ⟨d,dp,dg,r,hd⟩ := new_port hn a.gp g _ _ k l
  obtain ⟨dis,dc⟩ := disjoint_union_right.mp r
  refine ⟨c,d,c.group∪d.group,cp,dp,cf,dg,?_,disjoint_union_left.mpr ⟨cg,dis⟩,?_,?_⟩
  · rw [card_union_of_disjoint dc.symm,c.size,d.size]
  · simp only [atom_join dc.symm,bundle_cons,bundle_nil,add_zero]
  exact simple_deck hn cp dp (hc _ (mem_insert_self ..)) (hd _ (mem_insert_self ..))
    (hd _ (by simp))

lemma choose_fillers (hn : 2^64≤n) (bg : Budget G 16) (b : Port n S) (hs : H.card=6)
    (simple : SimpleM (deck a c d)) :
    ∃ F K : Pool n,F⊆D n ∧ K⊆D n ∧ Disjoint F K ∧ Disjoint (F∪K) (G∪H) ∧
       F.card≤n ∧ K.card≤n ∧ Full 1 (atom F+deck a c d) ∧
       Full 1 (atom K+(atom {b.p}+atom {b.z})) := by
  have : NeZero n := ⟨by omega⟩
  have l : (G∪H).card≤limit n := by
    have := card_union_le G H;unfold Budget at bg;omega
  obtain ⟨F,f,g,fc,y⟩ := simple.complete hn (by simp [deck]) _ l
  have l' : (G∪H∪F).card≤limit n := by
    have := card_union_le G H;have := card_union_le (G∪H) F;unfold Budget at bg;omega
  obtain ⟨K,k,e,kc,u⟩ := b.base.complete hn (by simp) _ l'
  obtain ⟨kg,kf⟩ := disjoint_union_right.mp e
  exact ⟨F,K,f,k,kf.symm,disjoint_union_left.mpr ⟨g,kg⟩,by omega,by omega,y,u⟩

lemma gate_distinct {W V : Wires n S} (h : Separated W G) (d : Disjoint T G)
    (t : atom T=atom F+bundle V) (s : S) : DistinctM (atom F+(used V s+rest W s)) := by
  intro q
  have le := atom_le (T∪G) q
  rw [atom_join d,t,← parts V s,Pi.add_apply,Pi.add_apply,Pi.add_apply] at le
  have l := h q;rw [← parts W s,Pi.add_apply] at l
  rw [Pi.add_apply,Pi.add_apply];omega

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n : ℕ} {S : Type} {a b c d : Port n S} {G : Pool n}

set_option maxHeartbeats 650000 in
lemma selector (hn : 2^64≤n) (bg : Budget G 16) (h : Separated [a,b] G)
    (bp : b.p=a.p) (f g : S→Bool)
    (fg : ∀ s,bit (f s)+bit (g s)=bit (a.flag s)+bit (b.flag s)) :
    ∃ c d : Port n S,∃ T,c.p=a.p ∧ d.p=a.p ∧ c.flag=f ∧ d.flag=g ∧
      Stage G 16 [c,d] (rest [a,b]) T := by
  obtain ⟨c,d,H,cp,dp,cf,dg,hs,hd,he,us⟩ := choose_outputs hn bg a b f g
  obtain ⟨F,K,vF,vK,dis,avoid,sF,sK,full,full'⟩ := choose_fillers hn bg b hs us
  obtain ⟨ag,ah⟩ := disjoint_union_right.mp avoid
  have valid : H⊆D n := safe_atom.mp (he.symm ▸ bundle_safe [c,d])
  have fresh : Disjoint (F∪K∪H) G := disjoint_union_left.mpr ⟨ag,hd⟩
  have e : atom (F∪K∪H)=atom (F∪K)+bundle [c,d] := by rw [atom_join ah,he]
  have sz : (F∪K∪H).card≤2*n*16 := by
    have := card_union_le F K;have := card_union_le (F∪K) H;omega
  let code (s : S) := (a.flag s,b.flag s,c.flag s,d.flag s)
  refine ⟨c,d,F∪K∪H,cp,dp,cf,dg,assemble code (by decide) (F∪K)
    (union_subset (union_subset vF vK) valid) fresh sz e (by simp) ?_ ?_⟩
  · intro s
    have eq : bit (!a.flag s)+bit (!b.flag s)+bit (c.flag s)+bit (d.flag s)=2 := by
      rw [cf,dg,bit_not,bit_not]
      have := bit_le (a.flag s);have := bit_le (b.flag s);have := fg s;omega
    refine four_pieces hn bp cp dp full full' eq ?_ (gate_distinct h fresh e s)
    simp only [atom_join dis,used_cons,used_nil,rest_cons,rest_nil,add_zero,Port.out,Port.left,three]
    ac_rfl
  intro s t same
  simp only [code,Prod.mk.injEq] at same
  simp only [used_cons,used_nil,rest_cons,rest_nil,Port.out,Port.left,
    same.1,same.2.1,same.2.2.1,same.2.2.2]

end Fresh

-- Recursive balancing of populations on each label.

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n : ℕ} {S : Type} {a b c d : Port n S} {G : Pool n} {p : Row n}
  {W A B : Wires n S}

lemma half_step (x y m : ℕ) (hx : x≤1) (hy : y≤1) :
    ∃ u v : Bool,bit u+bit v=x+y ∧
      bit u+(m+1)/2=(x+y+m+1)/2 ∧ bit v+m/2=(x+y+m)/2 := by
  have l : (x+y+m+1)/2=(m+1)/2 ∨ (x+y+m+1)/2=1+(m+1)/2 := by omega
  have r : (x+y+m)/2=m/2 ∨ (x+y+m)/2=1+m/2 := by omega
  rcases l with l|l <;> rcases r with r|r
  · exact ⟨false,false,by change 0+0=x+y;omega,by change 0+_= _;omega,by change 0+_= _;omega⟩
  · exact ⟨false,true,by change 0+1=x+y;omega,by change 0+_= _;omega,r.symm⟩
  · exact ⟨true,false,by change 1+0=x+y;omega,l.symm,by change 0+_= _;omega⟩
  exact ⟨true,true,by change 1+1=x+y;omega,l.symm,r.symm⟩

structure Halves (p : Row n) (W A B : Wires n S) : Prop where
  left : Monochrome A p
  right : Monochrome B p
  lsize : A.length=(W.length+1)/2
  rsize : B.length=W.length/2
  lpop : ∀ s,population A s=(population W s+1)/2
  rpop : ∀ s,population B s=population W s/2

lemma Halves.sum_size (h : Halves p W A B) : A.length+B.length=W.length := by
  rw [h.lsize,h.rsize];omega

lemma Halves.add (h : Halves p W A B) (cp : c.p=p) (dp : d.p=p)
    (l : ∀s,bit (c.flag s)+(population W s+1)/2 =
      (bit (a.flag s)+bit (b.flag s)+population W s+1)/2)
    (r : ∀s,bit (d.flag s)+population W s/2 =
      (bit (a.flag s)+bit (b.flag s)+population W s)/2) :
    Halves p (a::b::W) (c::A) (d::B) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx;exact (List.mem_cons.mp hx).elim (fun e => e ▸ cp) (h.left x)
  · intro x hx;exact (List.mem_cons.mp hx).elim (fun e => e ▸ dp) (h.right x)
  · rw [List.length_cons,List.length_cons,List.length_cons,h.lsize];omega
  · rw [List.length_cons,List.length_cons,List.length_cons,h.rsize];omega
  · intro s;simp only [population_cons,h.lpop,l];omega
  intro s;simp only [population_cons,h.rpop,r];omega

lemma interleave {T U : Pool n}
    (l : Stage G 16 [c,d] (rest [a,b]) T)
    (r : Stage (G∪T) (16*W.length) (A++B) (rest W) U) :
    Stage G (16*(a::b::W).length) ((c::A)++(d::B)) (rest (a::b::W)) (T∪U) := by
  have st := l.join r
  have e : bundle ((c::A)++(d::B))=bundle ([c,d]++(A++B)) := by
    simp only [bundle_append,bundle_cons,bundle_nil,add_zero];ac_rfl
  refine (st.relax (show 16+16*W.length≤16*(a::b::W).length by simp only [List.length_cons];omega)).reform
    (by intro q;rw [e];exact st.sep q) ?_ ?_
  · have z := st.len
    simp only [List.length_cons,List.length_append,List.length_nil] at z ⊢;omega
  intro s
  simp only [Pi.add_apply,rest_append,rest_cons,rest_nil,add_zero]
  ac_rfl

set_option maxHeartbeats 650000 in
lemma divide (hn : 2^64≤n) (bg : Budget G (16*W.length)) (mono : Monochrome W p)
    (sep : Separated W G) :
    ∃ A B T,Halves p W A B ∧ Stage G (16*W.length) (A++B) (rest W) T := by
  induction W using List.twoStepInduction generalizing G with
  | nil =>
    exact ⟨[],[],∅,⟨by simp [Monochrome],by simp [Monochrome],by simp,by simp,by simp,by simp⟩,
      stage_nil G _⟩
  | singleton a =>
    obtain ⟨b,T,bp,bf,t⟩ := renew hn (bg.small (by simp)) a
    refine ⟨[b],[],T,⟨?_,by simp [Monochrome],by simp,by simp,?_,?_⟩,t.relax (by simp)⟩
    · intro x hx;rw [List.mem_singleton.mp hx,bp];exact mono a (by simp)
    · intro s;simp only [population_cons,population_nil,bf];have := bit_le (a.flag s);omega
    intro s;simp only [population_cons,population_nil];have := bit_le (a.flag s);omega
  | cons_cons a b W ih _ =>
    have ap := mono a (by simp)
    have bp := mono b (by simp)
    have se : Separated ([a,b]++W) G := sep
    have m : Monochrome W p :=
      fun x hx => mono x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    choose f g h l r using fun s : S =>
      half_step _ _ (population W s) (bit_le (a.flag s)) (bit_le (b.flag s))
    obtain ⟨c,d,T,cp,dp,cf,dg,t⟩ := selector hn
      (bg.small (by simp only [List.length_cons];omega)) se.fst (bp.trans ap.symm) f g h
    obtain ⟨A,B,U,z,y⟩ := ih
      (bg.after t.bound (by simp only [List.length_cons];omega)) m (se.snd.enlarge subset_union_left)
    refine ⟨c::A,d::B,T∪U,z.add (cp.trans ap) (dp.trans ap) ?_ ?_,interleave t y⟩
    · rw [cf];exact l
    rw [dg];exact r

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n h : ℕ} {S : Type} {G : Pool n} {p : Row n}
  {W A B : Wires n S}

def routeCost (h m : ℕ) := (16*h+1)*m
lemma route_add (h a b : ℕ) : routeCost h (a+b)=routeCost h a+routeCost h b :=
  Nat.mul_add ..
lemma route_next (h m : ℕ) : routeCost (h+1) m=16*m+routeCost h m := by
  unfold routeCost;rw [show 16*(h+1)+1=16+(16*h+1) by omega,Nat.add_mul]

lemma route_one [Nonempty S] (hn : 2^64≤n) (h : ℕ)
    (bg : Budget G (routeCost h W.length)) (sep : Separated W G)
    (mono : Monochrome W p) (const : ∀ s t,population W s=population W t)
    (len : W.length≤2^h) :
    ∃ T,Stage G (routeCost h W.length) [] (rest W) T := by
  induction h generalizing W G with
  | zero =>
    cases W with
    | nil => exact ⟨∅,stage_nil G _⟩
    | cons a W =>
      have nil : W=[] := by
        rw [List.length_cons,pow_zero] at len
        exact List.length_eq_zero_iff.mp (by omega)
      subst W
      obtain ⟨s⟩ := ‹Nonempty S›
      have eq (t : S) : a.flag t=a.flag s := by
        apply bit_inj;simpa only [population_cons,population_nil,add_zero] using const t s
      have o : routeCost 0 [a].length=1 := by simp [routeCost]
      rw [o] at bg ⊢
      exact terminal hn bg a _ eq
  | succ h ih =>
    rw [route_next] at bg ⊢
    rw [pow_succ] at len
    obtain ⟨A,B,T,r,t⟩ := divide hn (bg.small (Nat.le_add_right ..)) mono sep
    have k : Budget (G∪T) (routeCost h A.length+routeCost h B.length) := by
      rw [← route_add,r.sum_size]
      exact bg.after t.bound le_rfl
    obtain ⟨U,u⟩ := ih (k.small (Nat.le_add_right ..))
      (t.sep.fst.enlarge subset_union_right) r.left
      (fun x y => by rw [r.lpop,r.lpop,const x y]) (by rw [r.lsize];omega)
    obtain ⟨V,v⟩ := ih (k.after u.bound le_rfl)
      (t.sep.snd.enlarge (subset_union_right.trans subset_union_left)) r.right
      (fun x y => by rw [r.rpop,r.rpop,const x y]) (by rw [r.rsize];omega)
    have z : Stage (G∪T) (routeCost h A.length+routeCost h B.length) [] (rest (A++B)) (U∪V) :=
      (u.join v).rename (by intro s;rw [Pi.add_apply,rest_append])
    rw [← route_add,r.sum_size] at z
    exact ⟨_,t.close z⟩

def pick (W : Wires n S) (p : Row n) := W.filter (fun a => decide (a.p=p))
def skipLabel (W : Wires n S) (p : Row n) := W.filter (fun a => decide (a.p≠p))
lemma pick_mono (W : Wires n S) (p : Row n) : Monochrome (pick W p) p :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
lemma split_rest (W : Wires n S) (p : Row n) (s : S) :
    rest (pick W p) s + rest (skipLabel W p) s=rest W s :=
  List.sum_map_filter_add_sum_map_filter_not (fun a : Port n S => a.p=p) (fun a => a.left s) W
lemma split_bundle (W : Wires n S) (p : Row n) :
    bundle (pick W p)+bundle (skipLabel W p)=bundle W :=
  List.sum_map_filter_add_sum_map_filter_not (fun a : Port n S => a.p=p) (fun a => atom a.group) W
lemma split_active (W : Wires n S) (p : Row n) (s : S) :
    active (pick W p) s+active (skipLabel W p) s=active W s :=
  List.sum_map_filter_add_sum_map_filter_not (fun a : Port n S => a.p=p)
    (fun a => switched (a.flag s) (atom {a.p})) W
lemma split_len (W : Wires n S) (p : Row n) :
    (pick W p).length+(skipLabel W p).length=W.length := by
  have e := congrArg sizeM (split_bundle W p)
  rw [sizeM_add,bundle_size,bundle_size,bundle_size] at e;omega
lemma split_sep (h : Separated W G) (p : Row n) :
    Separated (pick W p++skipLabel W p) G := by
  intro q;rw [bundle_append,split_bundle];exact h q

lemma pick_active (W : Wires n S) (p : Row n) (s q) :
    active (pick W p) s q=if q=p then active W s q else 0 := by
  induction W with
  | nil => simp [pick]
  | cons a W ih =>
    unfold pick at ih ⊢
    by_cases e : a.p=p
    · rw [List.filter_cons_of_pos (by simp [e]),active_cons,active_cons,Pi.add_apply,
        Pi.add_apply,ih,switched_app,e,atom_singleton]
      split <;> simp
    rw [List.filter_cons_of_neg (by simp [e]),ih,active_cons,Pi.add_apply,switched_app,atom_singleton]
    by_cases g : q=p
    · subst q;simp [Ne.symm e]
    simp [g]
lemma Constant.sub (c : Constant W) (p : Row n) :
    Constant (pick W p) ∧ Constant (skipLabel W p) := by
  have a : Constant (pick W p) := by
    intro s t;funext q;rw [pick_active,pick_active,c s t]
  refine ⟨a,fun s t => ?_⟩
  exact add_left_cancel (a := active (pick W p) s) (by
    rw [split_active,c s t,a s t,split_active])

lemma route_all [Nonempty S] (hn : 2^64≤n) (h : ℕ)
    (bg : Budget G (routeCost h W.length)) (sep : Separated W G)
    (c : Constant W) (len : W.length≤2^h) :
    ∃ T,Stage G (routeCost h W.length) [] (rest W) T := by
  generalize e : W.length=k
  induction k using Nat.strong_induction_on generalizing W G with
  | h k ih =>
    cases W with
    | nil => exact ⟨∅,stage_nil G _⟩
    | cons a W =>
      let A := pick (a::W) a.p
      let B := skipLabel (a::W) a.p
      have q : A.length+B.length=(a::W).length := split_len ..
      have l : 0<A.length := by simp [A,pick]
      have m : Monochrome A a.p := pick_mono _ _
      obtain ⟨x,y⟩ := c.sub a.p
      have se : Separated (A++B) G := split_sep sep a.p
      have u : Budget G (routeCost h A.length+routeCost h B.length) := by
        rw [← route_add,q];exact bg
      obtain ⟨T,t⟩ := route_one hn h (u.small (Nat.le_add_right ..)) se.fst m
        (fun i j => by rw [m.population_eq,m.population_eq,x i j]) (by omega)
      obtain ⟨U,v⟩ := ih B.length (by omega) (u.after t.bound le_rfl)
        (se.snd.enlarge subset_union_left) y (by omega) rfl
      rw [←e,←q,route_add]
      exact ⟨_,(t.join v).rename (fun s => split_rest _ _ s)⟩

end Fresh

-- Realization of an arbitrary signed event with common private fillers.

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n : ℕ} {S : Type} {G P Q : Pool n} {p : Row n} {u : Mass n}
lemma atom_ins (e : p∉P) : atom (insert p P)=atom {p}+atom P := by
  rw [← atom_join (disjoint_singleton_left.mpr e),singleton_union]
lemma switch_sum (x : Bool) (u v : Mass n) :
    switched x (u+v)=switched x u+switched x v := by
  cases x <;> simp [switched]

lemma populate (hn : 2^64≤n) (s : SimpleM u) (safe : P⊆D n)
    (sm : sizeM u+P.card≤9) (fresh : G.card+3*P.card≤limit n) (f : S→Bool) :
    ∃ W : Wires n S,∃ H : Pool n, W.length=P.card ∧ atom H=bundle W ∧ Disjoint H G ∧
      SimpleM (u+bases W) ∧ (∀r,active W r=switched (f r) (atom P)) ∧
      ∀r t,f r=f t → used W r=used W t := by
  have : NeZero n := ⟨by omega⟩
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨[],∅,by simp,by simp,by simp,by simpa using s,
      by intro r;simp [switched],by simp⟩
  | @insert p P hp ih =>
    rw [card_insert_of_notMem hp] at sm fresh ⊢
    obtain ⟨W,H,hw,he,hd,hs,ha,hu⟩ := ih (fun _ m => safe (mem_insert_of_mem m))
      (by omega) (by omega)
    have small : (suppM (u+bases W)).card≤17 := by
      rw [hs.dist.card,sizeM_add,base_size,hw];omega
    have enough : (G∪H).card≤limit n := by
      have hc : H.card=3*P.card := by rw [← sizeM_atom,he,bundle_size,hw]
      have := card_union_le G H;omega
    obtain ⟨a,ap,af,d,exc⟩ := new_port hn (goodD.mpr (safe (mem_insert_self p P))) f _ _
      small enough
    obtain ⟨ag,ah⟩ := disjoint_union_right.mp d
    refine ⟨a::W,a.group∪H,by rw [List.length_cons,hw],by rw [atom_join ah,he,bundle_cons],
      disjoint_union_left.mpr ⟨ag,hd⟩,?_,?_,?_⟩
    · rw [bases_cons,add_comm (atom {a.z}),←add_assoc]
      exact simple_add hs a.gz (fun q m => exc q (mem_suppM.mpr m))
    · intro r;rw [active_cons,af,ap,ha,atom_ins hp,switch_sum]
    intro r t e;rw [used_cons,used_cons,hu r t e,Port.out,Port.out,af,e]

def chooses (f : S→Bool) (P Q : Pool n) (s : S) := if f s then atom P else atom Q

set_option maxHeartbeats 500000 in
lemma event_gate (hn : 2^64≤n) (bg : Budget G 8) (f : S→Bool)
    (a : Event n) (ha : Allowed (offboard n) a) (le : a.1.card≤3) :
    ∃ W T,Stage G 8 W (0 : Demand n S) T ∧ ∀ s,active W s=chooses f a.1 a.2 s := by
  have : NeZero n := ⟨by omega⟩
  have k := ha.size
  obtain ⟨e,hp,hq⟩ := ha.preserves
  obtain ⟨W,H,hw,he,hd,hs,ha',hu⟩ := populate (G:=G) hn hp (safe_atom.mp hp.safe)
    (by rw [sizeM_atom];omega) (by unfold Budget at bg;omega) f
  have hc : H.card=3*a.1.card := by rw [← sizeM_atom,he,bundle_size,hw]
  have enough : (G∪H).card+3*a.2.card≤limit n := by
    have := card_union_le G H;unfold Budget at bg;omega
  obtain ⟨V,K,hv,ke,kd,ks,ka,ku⟩ := populate hn hs (safe_atom.mp hq.safe)
    (by rw [sizeM_add,sizeM_atom,base_size,hw];omega) enough (fun r => !f r)
  have kc : K.card=3*a.2.card := by rw [← sizeM_atom,ke,bundle_size,hv]
  obtain ⟨kg,kh⟩ := disjoint_union_right.mp kd
  have act (s) : active (W++V) s=chooses f a.1 a.2 s := by
    rw [active_append,ha',ka,chooses];cases f s <;> simp [switched]
  obtain ⟨T,t⟩ := single_gate (W:=W++V) (D₁:=0) hn bg f (by decide)
    (disjoint_union_left.mpr ⟨hd,kg⟩)
    (by rw [atom_join kh.symm,he,ke,bundle_append])
    (by rw [List.length_append,hw,hv];omega)
    (by rw [card_union_of_disjoint kh.symm];omega) ks
    (by simp only [sizeM_add,base_size,sizeM_atom,hw,hv];omega)
    (by
      intro r i j
      rw [Pi.zero_apply,add_zero,used_arc,act,bases_append,arc_add,arc_add,arc_add,arc_atom]
      unfold chooses;split <;> rw [arc_atom] <;> rw [e] <;> omega)
    (by
      intro r t eq
      rw [used_append,used_append,hu r t eq,ku r t (congrArg Bool.not eq)]
      rfl)
  exact ⟨_,T,t,act⟩

end Fresh

-- Paying for source and destination rows.

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

abbrev Bill (n : ℕ) (S : Type) := S → Charge n
variable {n c d e : ℕ} {S : Type} {G T : Pool n} {D₁ D₂ D₃ : Demand n S}
  {C₁ C₂ C₃ : Bill n S} {p t : Row n}
def Account (G : Pool n) (c : ℕ) (d : Demand n S) (r : Bill n S) :=
  ∃ W T,Stage G c W d T ∧ ∀ s t q,
    (active W s q:ℤ)-active W t q=r s q-r t q

lemma account_zero (G : Pool n) (c : ℕ) : Account G c (0 : Demand n S) 0 := by
  refine ⟨[],∅,stage_nil G c,?_⟩;intro s t q;simp
lemma Account.cast (h : Account G c D₁ C₁) (le : c≤d)
    (md : ∀s,D₁ s=D₂ s) (mc : ∀s q,C₁ s q=C₂ s q) : Account G d D₂ C₂ := by
  obtain ⟨W,T,g,l⟩ := h
  exact ⟨W,T,(g.relax le).rename md,fun s t q => by rw [l s t q,mc,mc]⟩
lemma Account.join (h : Account G c D₁ C₁)
    (g : ∀ T : Pool n,T.card≤2*n*c → Account (G∪T) d D₂ C₂)
    (le : c+d≤e) (md : ∀s,D₁ s+D₂ s=D₃ s) (mc : ∀s q,C₁ s q+C₂ s q=C₃ s q) :
    Account G e D₃ C₃ := by
  obtain ⟨W,T,h1,l⟩ := h;obtain ⟨V,U,h2,r⟩ := g T h1.bound
  refine ⟨W++V,T∪U,((h1.join h2).relax le).rename md,?_⟩
  intro s t q
  have a := l s t q;have b := r s t q
  rw [← mc,← mc t,active_append,active_append,Pi.add_apply,Pi.add_apply];omega

lemma Account.finish [Nonempty S] (hn : 2^64≤n) (h : ℕ)
    (bg : Budget G (c+routeCost h c)) (x : Account G c D₁ C₁)
    (k : ∀ s t q,C₁ s q=C₁ t q) (len : c≤2^h) :
    ∃ T,Stage G (c+routeCost h c) [] D₁ T := by
  obtain ⟨W,T,g,l⟩ := x
  have u : Constant W := by
    intro s t;funext q;have e := l s t q;rw [k s t q] at e;omega
  have le : routeCost h W.length≤ routeCost h c := Nat.mul_le_mul_left _ g.len
  obtain ⟨U,d⟩ := route_all hn h (bg.after g.bound (Nat.add_le_add_left le _))
    (g.sep.enlarge subset_union_right) u (g.len.trans len)
  exact ⟨_,(g.close d).relax (Nat.add_le_add_left le _)⟩

def tagged (f : S → Bool) (v : Charge n) (s : S) (q : Row n) : ℤ := if f s then v q else 0
lemma account_source (hn : 2^64≤n) (bg : Budget G 2) (hp : Good p) (f : S→Bool) :
    Account G 2 (sourceD p f) (tagged f (fun q => -one p q)) := by
  obtain ⟨a,T,ap,af,u⟩ := source_gate hn bg hp f
  refine ⟨[a],T,u,?_⟩
  intro s t q
  simp only [active_cons,active_nil,add_zero,af,ap,tagged,one,wt]
  cases f s <;> cases f t <;> simp [switched]

lemma account_event (hn : 2^64≤n) (bg : Budget G 8) (f : S→Bool)
    (a : Event n) (ha : Allowed (offboard n) a) (le : a.1.card≤3) :
    Account G 8 0 (tagged f (fun q => wt a.1 q-wt a.2 q)) := by
  obtain ⟨W,T,u,e⟩ := event_gate hn bg f a ha le
  refine ⟨W,T,u,?_⟩
  intro s t q;rw [e,e];unfold chooses tagged wt
  cases f s <;> cases f t <;> simp

lemma account_plan (hn : 2^64≤n) (L : Logbook n) (bg : Budget G (8*L.length))
    (f : S→Bool) (valid : ∀a∈L,Allowed (offboard n) a ∧ a.1.card≤3) :
    Account G (8*L.length) 0 (tagged f (net L)) := by
  induction L generalizing G with
  | nil =>
    apply (account_zero (S:=S) G 0).cast (Nat.zero_le _) (fun _ => rfl)
    intro s q;simp [tagged,net,tally,back]
  | cons a L ih =>
    obtain ⟨t,k⟩ := valid a List.mem_cons_self
    rw [List.length_cons] at bg ⊢
    refine (account_event hn (bg.small (by omega)) f a t k).join
      (fun T m => ih (bg.after m (by omega)) (fun b e => valid b (List.mem_cons_of_mem _ e)))
      (by omega) (by intro s;simp) ?_
    intro s q
    unfold tagged;cases f s <;> simp only [Bool.false_eq_true,if_false,if_true,net,wt,
      tally,back,List.map_cons,List.sum_cons] <;> omega

lemma account_row (A : Atlas n) (hn : 2^64≤n) (bg : Budget G (4000*n))
    (hp : Good p) (ht : Good t) (f : S→Bool) :
    Account G (4000*n) (sourceD p f) (tagged f (A.changeFee t p)) := by
  obtain ⟨L,le,valid,e⟩ := A.path hn hp ht
  refine (account_source hn (bg.small (by omega)) hp f).join
    (fun T m => account_plan hn L (bg.after m (by omega)) f valid)
    (by omega) (by intro s;simp) ?_
  intro s q
  unfold tagged;rw [e,Atlas.changeFee];cases f s <;> simp;omega

end Fresh

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n : ℕ} {S : Type} {G P R Z : Pool n} {t : Row n}

noncomputable def billFor (A : Atlas n) (t : Row n) (X : S→Pool n) (s : S) (q : Row n) :=
  ∑p∈X s,A.changeFee t p q

lemma account_pool (A : Atlas n) (hn : 2^64≤n) (ht : Good t) (bg : Budget G (4000*n*P.card))
    (v : P⊆D n) (X : S→Pool n) (sub : ∀ s,X s⊆P) :
    Account G (4000*n*P.card) (fun s => atom (X s)) (billFor A t X) := by
  induction P using Finset.induction_on generalizing G X with
  | empty =>
    have e (s) : X s=∅ := subset_empty.mp (sub s)
    exact (account_zero (S:=S) G 0).cast (Nat.zero_le _) (by intro s;simp [e])
      (by intro s q;simp [billFor,e])
  | @insert p P hp ih =>
    rw [card_insert_of_notMem hp,Nat.mul_succ] at bg ⊢
    let f (s : S) := decide (p∈X s)
    let Y (s : S) := (X s).erase p
    have y (s) : Y s⊆P := by
      intro q h;obtain ⟨ne,m⟩ := mem_erase.mp h
      exact (mem_insert.mp (sub s m)).resolve_left ne
    have u := account_row A hn (bg.small (by omega))
      (goodD.mpr (v (mem_insert_self p P))) ht f
    refine u.join (fun T sz => ih (bg.after sz (by omega))
      (fun _ m => v (mem_insert_of_mem m)) Y y) (by omega) ?_ ?_
    · intro s;by_cases e : p∈X s
      · simp only [sourceD,f,Y,switched,decide_eq_true e,if_true,← atom_ins (notMem_erase _ _),
          insert_erase e]
      simp [sourceD,f,Y,switched,e]
    intro s q;by_cases e : p∈X s
    · simp only [tagged,f,Y,billFor,decide_eq_true e,if_true,add_comm (A.changeFee t p q),
        sum_erase_add _ _ e]
    simp [tagged,f,Y,billFor,e]

def startCost (n m : ℕ) := 8000*n*m
def costFor (n m h : ℕ) := startCost n m+routeCost h (startCost n m)

lemma two_groups (A : Atlas n) (hn : 2^64≤n) (ht : Good t)
    (bg : Budget G (startCost n R.card)) (hr : R⊆D n) (hz : Z⊆D n) (sz : Z.card≤R.card)
    (X Y : S→Pool n) (sx : ∀ s,X s⊆R) :
    Account G (startCost n R.card) (fun s => atom (X s)+atom (Z\Y s))
      (fun s q => billFor A t X s q + billFor A t (fun r => Z\Y r) s q) := by
  have l : 4000*n*R.card+4000*n*Z.card≤ startCost n R.card := by
    have m := Nat.mul_le_mul_left (4000*n) sz
    unfold startCost;rw [Nat.mul_assoc 8000,Nat.mul_assoc 4000 n R.card];rw [Nat.mul_assoc 4000 n R.card] at m;omega
  refine (account_pool A hn ht (bg.small (le_trans (Nat.le_add_right ..) l)) hr X sx).join
    (fun U m => account_pool A hn ht (bg.after m l) hz (fun s => Z\Y s)
      (fun _ => sdiff_subset)) l (by intro;rfl) (by intro s q;rfl)

lemma clear_groups [Nonempty S] (A : Atlas n) (hn : 2^64≤n) (ht : Good t) (h : ℕ)
    (bg : Budget G (costFor n R.card h)) (len : startCost n R.card≤2^h)
    (hr : R⊆D n) (hz : Z⊆D n) (sz : Z.card≤R.card)
    (X Y : S→Pool n) (sx : ∀ s,X s⊆R) (sy : ∀ s,Y s⊆Z)
    (same : ∀ s,∃ k,Full k (atom (X s)) ∧ Full k (atom (Y s))) :
    ∃ T,Stage G (costFor n R.card h) [] (fun s => atom (X s)+atom (Z\Y s)) T := by
  have : NeZero n := ⟨by omega⟩
  have a := two_groups A hn ht (bg.small (Nat.le_add_right ..)) hr hz sz X Y sx
  have fee (s : S) (q : Row n) :
      billFor A t X s q + billFor A t (fun r => Z\Y r) s q=∑p∈Z,A.changeFee t p q := by
    obtain ⟨k,x,y⟩ := same s
    unfold billFor;rw [A.profile x y,add_comm,sum_sdiff (sy s)]
  exact a.finish hn h bg (fun s r q => (fee s q).trans (fee r q).symm) len

end Fresh

-- A fixed family of fresh blocks.

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n m c : ℕ} {S : Type} {G R Z T : Pool n} {Q : Menu n} {X Y : S→Pool n}
structure Depot (R : Pool n) (m : ℕ) (Z : Pool n) (Q : Menu n) : Prop where
  safe : Z⊆D n
  fresh : Disjoint Z R
  size : Z.card=(n-1)*m
  menu : Options Q m
  supply : ∀ k≤ m,∃ U ⊆ Z, Full k (atom U) ∧ Paid Q (atom U)

lemma build_depot (hn : 2^64≤n) (bg : R.card+(n-1)*m≤limit n) :
    ∃ Z Q,Depot R m Z Q := by
  induction m with
  | zero =>
    refine ⟨∅,∅,empty_subset _,by simp,by simp,⟨by simp,by simp⟩,?_⟩
    intro k hk
    rw [show k=0 by omega]
    exact ⟨∅,empty_subset _,by rw [atom_void];exact full_void,by rw [atom_void];exact .empty⟩
  | succ m ih =>
    rw [Nat.mul_succ] at bg
    obtain ⟨Z,Q,h⟩ := ih (by omega)
    have l : (R∪Z).card≤limit n := by have := card_union_le R Z;rw [h.size] at this;omega
    obtain ⟨A,t,_,f⟩ := fresh_extension hn ∅ (empty_subset _) (by simp [Sparse]) (by simp) _ l
    rw [sdiff_empty] at f
    obtain ⟨ar,az⟩ := disjoint_union_right.mp f
    have op : Options {A} 1 := by
      refine ⟨by simp,fun B hb => ?_⟩
      rw [mem_singleton.mp hb];exact Request.block hn (full_perfect t)
    refine ⟨Z∪A,Q∪{A},union_subset h.safe t.1,disjoint_union_left.mpr ⟨h.fresh,ar⟩,
      by rw [card_union_of_disjoint az.symm,h.size,t.2.1,Nat.mul_succ],h.menu.join op,?_⟩
    intro k hk
    by_cases a : k≤ m
    · obtain ⟨U,s,g,y⟩ := h.supply k a
      exact ⟨U,s.trans subset_union_left,g,y.mono subset_union_left⟩
    obtain ⟨U,s,g,y⟩ := h.supply m le_rfl
    refine ⟨U∪A,union_subset_union s (Subset.refl _),?_⟩
    rw [atom_join (az.symm.mono_left s),show k=m+1 by omega]
    exact ⟨g.plus (full_perfect t),(y.mono subset_union_left).join
      (.single (mem_union_right _ (mem_singleton_self _)))⟩

lemma Depot.attach (de : Depot R m Z Q) (sy : ∀s,Y s⊆Z)
    (pay : ∀s,Paid Q (atom (Y s)))
    (st : Stage (R∪Z) c [] (fun s => atom (X s)+atom (Z\Y s)) T) :
    Stage R (m+c) [] (fun s => atom (X s)) (Z∪T) := by
  obtain ⟨P,p,r⟩ := st.plan
  obtain ⟨tr,tz⟩ := disjoint_union_right.mp st.dis
  refine ⟨union_subset de.safe st.safe,disjoint_union_left.mpr ⟨de.fresh,tr⟩,?_,
    (by intro q;simp),by simp,Q∪P,de.menu.join p,fun s => ?_⟩
  · rw [card_union_of_disjoint tz.symm,de.size,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right m (by omega)) st.bound
  obtain ⟨v,a,e⟩ := r s
  refine ⟨atom (Y s)+v,((pay s).mono subset_union_left).join (a.mono subset_union_right),?_⟩
  rw [atom_join tz.symm,←atom_split (sy s)]
  rw [add_assoc,e];ac_rfl

abbrev States (R : Pool n) := {X : Pool n // X⊆R ∧ Balanced X}
lemma states_nonempty (R : Pool n) : Nonempty (States R) :=
  ⟨∅,empty_subset _,by intro i j k l _ _;simp [freq]⟩

lemma Depot.state (A : Atlas n) (hn : 2^64≤n) (hr : R⊆D n)
    (h : Depot R (R.card/(n-1)) Z Q) (x : States R) :
    ∃ U ⊆ Z,Paid Q (atom U) ∧ ∃ k,Full k (atom x.val) ∧ Full k (atom U) := by
  have : NeZero n := ⟨by omega⟩
  have f := x.property.2.full A (x.property.1.trans hr)
  have l := card_le_card x.property.1
  rw [← sizeM_atom x.val,f.size,Nat.mul_comm] at l
  obtain ⟨U,s,g,t⟩ := h.supply _ ((Nat.le_div_iff_mul_le (by omega : 0<n-1)).mpr l)
  exact ⟨U,s,t,_,f,g⟩

lemma initial_stage (hn : 2^64≤n) (hr : R⊆D n) (h : ℕ)
    (bg : Budget R (R.card/(n-1)+costFor n R.card h))
    (len : startCost n R.card≤2^h) :
    ∃ T,Stage R (R.card/(n-1)+costFor n R.card h) []
       (fun x : States R => atom x.val) T := by
  have : Nonempty (States R) := states_nonempty R
  obtain ⟨A⟩ := has_atlas hn
  obtain ⟨t,ht⟩ := match_board _ (by omega : 0<n-1) (offboard_regular n)
  have gt : Good t := fun i => (mem_erase.mp (ht i)).1
  have cap := bg.small (Nat.le_add_right ..)
  have l : (n-1)*(R.card/(n-1))≤2*n*(R.card/(n-1)) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨Z,Q,de⟩ := build_depot hn ((Nat.add_le_add_left l _).trans cap)
  have sz : Z.card≤R.card := by rw [de.size];exact Nat.mul_div_le ..
  choose Y sy pay eq using de.state A hn hr
  have full := bg.after (de.size.trans_le l) le_rfl
  obtain ⟨T,st⟩ := clear_groups A hn gt h full len hr de.safe sz
    (fun x : States R => x.val) Y (fun x => x.property.1) sy eq
  exact ⟨_,de.attach sy pay st⟩

end Fresh

-- The two numerical bounds and the avoidance budget.

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n m : ℕ}
def depth (n : ℕ) := n^2/32
def price (n m : ℕ) := m/(n-1)+costFor n m (depth n)
lemma dyad (hn : 2^64≤n) : n≤2^(n/64) := by
  have base (k : ℕ) : 64*((16+k)+1)≤2^(16+k) := by
    induction k with
    | zero => decide
    | succ k ih => rw [←Nat.add_assoc,Nat.pow_succ];omega
  have e := base (n/64-16)
  rw [show 16+(n/64-16)=n/64 by omega] at e;omega

lemma depth_ok (hn : 2^64≤n) (hm : m≤n^(n/4)) : startCost n m≤2^depth n := by
  have small : 8000*n≤n^2 := by rw [Nat.pow_two];exact Nat.mul_le_mul_right n (by omega)
  have l : n/64*n≤depth n := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<32)).mpr
    rw [Nat.mul_right_comm,Nat.pow_two];exact Nat.mul_le_mul_right n (by omega)
  calc
    startCost n m ≤ n^2*n^(n/4) := Nat.mul_le_mul small hm
    _ = n^(2+n/4) := (Nat.pow_add ..).symm
    _ ≤ n^n := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (2^(n/64))^n := Nat.pow_le_pow_left (dyad hn) n
    _ = 2^(n/64*n) := (Nat.pow_mul ..).symm
    _ ≤ 2^depth n := Nat.pow_le_pow_right (by decide) l

lemma cost_per (hn : 2^64≤n) (m : ℕ) :
    costFor n m (depth n)≤16000*n^3*m := by
  have h : 16*depth n+1≤n^2 := by
    have k : n≤n^2 := Nat.le_pow (by decide);unfold depth;omega
  have v := Nat.add_le_add_left (Nat.mul_le_mul_right (startCost n m) h) (startCost n m)
  have u : startCost n m≤n^2*startCost n m := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have e : n^2*startCost n m+n^2*startCost n m=16000*n^3*m := by
    rw [←two_mul,startCost,show 16000=2*8000 by decide,Nat.pow_succ n 2];ac_rfl
  unfold costFor routeCost
  exact v.trans ((Nat.add_le_add_right u _).trans_eq e)

lemma price_ok (hn : 2^64≤n) (m : ℕ) : price n m≤100000*n^3*m := by
  have h := cost_per hn m
  have k := Nat.div_le_self m (n-1)
  have u : m≤n^3*m := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  rw [Nat.mul_assoc 16000] at h
  rw [price,Nat.mul_assoc 100000];omega

lemma total_price (n m : ℕ) : 2*n*(100000*n^3*m)=200000*n^4*m := by
  rw [show 200000=2*100000 by decide,Nat.pow_succ n 3];ac_rfl

lemma full_budget (hn : 2^64≤n) (R : Pool n) (small : R.card≤n^(n/4)) :
    Budget R (price n R.card) := by
  have h : 1+200000*n^4 ≤ n^64 := by
    have q : 1≤n^4 := Nat.pow_pos (by omega)
    have l : 200001*n^4≤n*n^4 := Nat.mul_le_mul_right _ (by omega)
    have g : n*n^4≤n^64 := by rw [← Nat.pow_succ'];exact Nat.pow_le_pow_right (by omega) (by decide)
    omega
  apply Budget.small _ (price_ok hn _)
  unfold Budget limit
  rw [total_price]
  simpa only [Nat.add_mul,Nat.one_mul] using Nat.mul_le_mul h small

end Fresh

-- Simultaneous preselection and unique coverage.

namespace Fresh
open Equiv Equiv.Perm Function Finset
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

variable {n : ℕ} {R T : Pool n} {P Q : Menu n}
def Serves (P : Menu n) (T : Pool n) :=
  ∃ Q⊆P,(∀ Z∈Q,Z⊆T) ∧ ∀ p∈T,∃! Z,Z∈Q ∧ p∈Z

lemma Paid.serves (u : Paid P (atom T)) (s : T⊆R) :
    Serves (P.filter (fun Z => Z⊆R)) T := by
  obtain ⟨Q,m,h,k⟩ := u.tile (atom_le _)
  have sub (Z) (e : Z∈Q) : Z⊆T := fun p hp => atom_pos.mp (h Z e p hp)
  exact ⟨Q,fun Z e => mem_filter.mpr ⟨m e,(sub Z e).trans s⟩,sub,
    fun p hp => k p (atom_pos.mpr hp)⟩

lemma preselect (hn : 2^64≤n) (hr : R⊆D n) (hm : R.card≤n^(n/4)) :
    ∃ (T : Pool n) (P : Menu n),T⊆D n ∧ Disjoint T R ∧
      T.card≤200000*n^4*R.card ∧ P.card≤100000*n^3*R.card ∧
      (∀Z∈P,Z⊆R∪T ∧ Request Z) ∧
      ∀X⊆R,Balanced X → Serves P (T∪X) := by
  obtain ⟨T,st⟩ := initial_stage hn hr (depth n) (full_budget hn R hm) (depth_ok hn hm)
  obtain ⟨P,m,h⟩ := st.plan
  have c := price_ok hn R.card
  refine ⟨T,P.filter (fun Z => Z⊆R∪T),st.safe,st.dis,
    st.bound.trans ((Nat.mul_le_mul_left (2*n) c).trans_eq (total_price ..)),
    (card_filter_le ..).trans (m.1.trans c),
    fun Z hz => ⟨(mem_filter.mp hz).2,m.2 Z (mem_filter.mp hz).1⟩,?_⟩
  intro X s b
  obtain ⟨v,l,e⟩ := h ⟨X,s,b⟩
  have r : v=atom (T∪X) := by rw [atom_join (st.dis.mono_right s),← add_zero v];exact e
  rw [r] at l
  exact l.serves (union_subset subset_union_right (s.trans subset_union_left))

end Fresh

theorem OMA.solution : OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H1_R1.H1 := by
  intro n hn R hr hm
  obtain ⟨T,P,ht,d,st,sp,r,u⟩ := Fresh.preselect hn hr hm
  refine ⟨T,P,ht,d,st,sp,?_,u⟩
  intro Z hz
  obtain ⟨s,_,b,w⟩ := r Z hz
  exact ⟨s,b,w⟩
