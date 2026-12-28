import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2_H2_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1.H4.R2.H2.R1.H1.R1 of step Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1.H4.R2.H2.R1.H1
-- Credit: @czm111111

/-
# A single odd cycle and complementary pairs

The unique hole of one high row belongs to an odd cycle of the
permutation. Counting holes on that cycle shows that all seven rows
have their unique hole there. The rest can be paired by complementary
supports. Two cuts taken in opposite orientations give weighted bounds
for every family of seven or eight columns. Combining
neighbourhood cuts then eliminates all the degrees.

For enumeration, each row chooses one point in each pair, so it occurs
(n-1)/2 times on the cycle. Consecutive labels are disjoint, hence the
row has precisely one missing edge. Its position determines the entire
row on the cycle. One can sort the complementary pairs and permute the
rows. The bounds on subsets of size seven or eight only need testing on
the seven or eight largest weights.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2_H2_R1_H1_R1

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2_H2_R1

/-- The odd cycle has five or seven vertices. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 5 ≤ n → n ≤ 7 → n + 2*k = 17 →
  ∀ A : (Fin n ⊕ Fin k ⊕ Fin k) → Finset (Fin 7),
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 6) →
    (∀ i j : Fin n, j.val = (i.val + 1) % n → Disjoint (A (.inl i)) (A (.inl j))) →
    (∀ i : Fin k, (A (.inr (.inl i))).card ≤ 3 ∧
      A (.inr (.inr i)) = (A (.inr (.inl i)))ᶜ) →
    let L := fun i => 8 - ((A i).card + (univ.filter fun j => Disjoint (A i) (A j)).card)
    let B := fun a => univ.filter fun i => a ∈ A i
    (∀ a, (B a).card = 8) →
    (∀ U : Finset (Fin n ⊕ Fin k ⊕ Fin k), U.card = 7 ∨ U.card = 8 →
      (∑ i ∈ U, (2 * (A i).card + L i)) ≤ 26 + 6 * U.card) →
    (∀ a : Fin 7,
      let p := ∑ b : Fin 7, (7 - 2 * (B a ∩ B b).card)
      p + (∑ i ∈ (B a)ᶜ, L i) ≤ 12 ∧
      ∀ g : Fin 7, p + (∑ i ∈ (B a)ᶜ,
        max (L i) (if g ∈ A i then 10 - 2 * (A i).card else 0)) ≤ 29) →
    False

/-- The odd cycle has at least nine vertices. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 9 ≤ n → n + 2*k = 17 →
  ∀ A : (Fin n ⊕ Fin k ⊕ Fin k) → Finset (Fin 7),
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 6) →
    (∀ i j : Fin n, j.val = (i.val + 1) % n → Disjoint (A (.inl i)) (A (.inl j))) →
    (∀ i : Fin k, (A (.inr (.inl i))).card ≤ 3 ∧
      A (.inr (.inr i)) = (A (.inr (.inl i)))ᶜ) →
    let L := fun i => 8 - ((A i).card + (univ.filter fun j => Disjoint (A i) (A j)).card)
    let B := fun a => univ.filter fun i => a ∈ A i
    (∀ a, (B a).card = 8) →
    (∀ U : Finset (Fin n ⊕ Fin k ⊕ Fin k), U.card = 7 ∨ U.card = 8 →
      (∑ i ∈ U, (2 * (A i).card + L i)) ≤ 26 + 6 * U.card) →
    (∀ a : Fin 7,
      let p := ∑ b : Fin 7, (7 - 2 * (B a ∩ B b).card)
      p + (∑ i ∈ (B a)ᶜ, L i) ≤ 12 ∧
      ∀ g : Fin 7, p + (∑ i ∈ (B a)ᶜ,
        max (L i) (if g ∈ A i then 10 - 2 * (A i).card else 0)) ≤ 29) →
    False


lemma enumerate_set {V : Type} [DecidableEq V] (U : Finset V) {n : ℕ} (size : U.card = n) :
    ∃ g : Fin n → V, Function.Injective g ∧ univ.image g = U := by
  let e := (equivFinOfCardEq size).symm
  let g := fun i => (e i).val
  have gi : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
  refine ⟨g,gi,eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => (e i).property)) ?_⟩
  rw [card_image_of_injective _ gi,card_univ,Fintype.card_fin,size]



lemma orbit_of (T : Finset (Fin 25)) (f : Fin 25 → Fin 25) (fi : Set.InjOn f T)
    (onto : T.image f = T) (z : Fin 25) (zt : z ∈ T) :
    ∃ (n : ℕ) (c : Fin n → Fin 25),
      0 < n ∧ Function.Injective c ∧ univ.image c ⊆ T ∧ z ∈ univ.image c ∧
      (univ.image c).image f = univ.image c ∧
      ∀ i j : Fin n, j.val = (i.val + 1) % n → f (c i) = c j := by
  let g : T → T := fun x => ⟨f x, image_subset_iff.mp onto.subset _ x.property⟩
  have gi : Function.Injective g := by
    intro a b e
    exact Subtype.ext (fi a.property b.property (congrArg Subtype.val e))
  let v : T := ⟨z,zt⟩
  let n := Function.minimalPeriod g v
  have hn : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts (gi.mem_periodicPts v)
  let c := fun i : Fin n => (g^[i.val] v).val
  have ci : Function.Injective c := by
    intro i j e
    exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := g) (x := v) i.isLt j.isLt).mp (Subtype.ext e))
  have sub : univ.image c ⊆ T :=
    image_subset_iff.mpr fun i _ => (g^[i.val] v).property
  have step (i j : Fin n) (ij : j.val = (i.val + 1) % n) : f (c i) = c j := by
    have eq : g^[i.val + 1] v = g^[j.val] v := by
      rw [ij]
      by_cases h : i.val+1 < n
      · rw [Nat.mod_eq_of_lt h]
      · have he : i.val + 1 = n := by omega
        rw [he,Nat.mod_self,Function.iterate_zero_apply]
        exact Function.iterate_minimalPeriod (f := g) (x := v)
    rw [Function.iterate_succ_apply'] at eq
    exact congrArg Subtype.val eq
  refine ⟨n,c,hn,ci,sub,mem_image.mpr ⟨⟨0,hn⟩,mem_univ _,rfl⟩,?_,step⟩
  apply eq_of_subset_of_card_le
  · refine image_subset_iff.mpr ?_
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    let j : Fin n := ⟨(i.val+1)%n,Nat.mod_lt _ hn⟩
    exact mem_image.mpr ⟨j,mem_univ _,(step i j rfl).symm⟩
  · rw [card_image_of_injOn (fi.mono (show (univ.image c : Set (Fin 25)) ⊆ T from sub))]


/-- Each row counts a column either at one endpoint of an arc, or as
a hole. Count on a union of permutation cycles. -/
lemma orbit_count (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (tf : G.CliqueFree 3)
    (C : Finset (Fin 25)) (f : Fin 25 → Fin 25) (fi : Set.InjOn f C) (ce : C.image f = C)
    (edge : ∀ x ∈ C, G.Adj x (f x)) (h : Fin 25) :
    (C.filter fun x => ¬ G.Adj h x ∧ ¬ G.Adj h (f x)).card +
      2 * (C.filter (G.Adj h)).card = C.card := by
  let I := fun x => if G.Adj h x then 1 else (0:ℕ)
  have eq (x) (hx : x ∈ C) :
      (if ¬ G.Adj h x ∧ ¬ G.Adj h (f x) then 1 else 0) + I x + I (f x) = 1 := by
    unfold I
    have ne (a : G.Adj h x) (b : G.Adj h (f x)) : False :=
      independent_neighbors G tf h _ ((G.mem_neighborFinset _ _).mpr a)
        _ ((G.mem_neighborFinset _ _).mpr b) (edge x hx)
    by_cases a : G.Adj h x
    · have b : ¬ G.Adj h (f x) := ne a
      simp [a,b]
    · by_cases b : G.Adj h (f x) <;> simp [a,b]
  have rot : (∑ x ∈ C, I (f x)) = ∑ x ∈ C, I x := by rw [← sum_image fi,ce]
  have z := sum_congr rfl eq
  rw [sum_add_distrib,sum_add_distrib,rot,sum_const,smul_eq_mul,mul_one] at z
  rw [card_filter,card_filter,two_mul,← add_assoc]
  exact z

lemma unique_odd (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (tf : G.CliqueFree 3)
    (H T : Finset (Fin 25)) (size : H.card = 7)
    (f : Fin 25 → Fin 25) (fi : Set.InjOn f T) (onto : T.image f = T)
    (edge : ∀ x ∈ T, G.Adj x (f x))
    (holes : ∀ h ∈ H, (T.filter fun x => ¬ G.Adj h x ∧ ¬ G.Adj h (f x)).card = 1) :
    ∃ (n : ℕ) (c : Fin n → Fin 25),
      5 ≤ n ∧ Function.Injective c ∧ univ.image c ⊆ T ∧
      (∀ i j : Fin n, j.val = (i.val + 1) % n → G.Adj (c i) (c j)) ∧
      (T \ univ.image c).image f = T \ univ.image c ∧
      ∀ x ∈ T \ univ.image c, ∀ h ∈ H, G.Adj h (f x) ↔ ¬ G.Adj h x := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (T.filter fun x =>
    ¬ G.Adj a x ∧ ¬ G.Adj a (f x)).card by rw [holes a ha]; decide)
  obtain ⟨zt,miss⟩ := mem_filter.mp hz
  obtain ⟨n,c,hn,ci,ct,zc,ce,succArc⟩ := orbit_of T f fi onto z zt
  let C := univ.image c
  have cc : C.card = n := by unfold C; rw [card_image_of_injective _ ci,card_univ,Fintype.card_fin]
  let B := fun h x => ¬ G.Adj h x ∧ ¬ G.Adj h (f x)
  have sub (h) : C.filter (B h) ⊆ T.filter (B h) := filter_subset_filter _ ct
  have count (h) : (C.filter (B h)).card + 2 * (C.filter (G.Adj h)).card = n :=
    (orbit_count G tf C f (fi.mono (show (C : Set (Fin 25)) ⊆ T from ct)) ce
      (fun _ hx => edge _ (ct hx)) h).trans cc
  have one : (C.filter (B a)).card = 1 := by
    have l : 0 < (C.filter (B a)).card := card_pos.mpr ⟨z,mem_filter.mpr ⟨zc,miss⟩⟩
    have u : (C.filter (B a)).card ≤ 1 := (card_le_card (sub a)).trans (holes a ha).le
    omega
  have odd := count a
  rw [one] at odd
  have full (h) (hh : h ∈ H) : T.filter (B h) ⊆ C := by
    have e : (C.filter (B h)).card ≤ 1 := (card_le_card (sub h)).trans (holes h hh).le
    have eq : C.filter (B h) = T.filter (B h) := by
      apply eq_of_subset_of_card_le (sub h)
      have v : (T.filter (B h)).card = 1 := holes h hh
      have := count h
      omega
    rw [← eq]
    exact filter_subset _ _
  have link (i j : Fin n) (ij : j.val = (i.val + 1) % n) : G.Adj (c i) (c j) := by
    rw [← succArc i j ij]
    exact edge _ (ct (mem_image_of_mem c (mem_univ i)))
  have min : 5 ≤ n := by
    by_contra! neg
    have alt : n = 1 ∨ n = 3 := by omega
    rcases alt with rfl | rfl
    · exact (link 0 0 (by decide)).ne rfl
    · exact tf {c 0,c 1,c 2} (is3Clique_triple_iff.mpr
        ⟨link 0 1 (by decide),(link 2 0 (by decide)).symm,link 1 2 (by decide)⟩)
  refine ⟨n,c,min,ci,ct,link,?_,?_⟩
  · have incl : (T \ C).image f ⊆ T \ C := by
      refine image_subset_iff.mpr ?_
      intro x hx
      obtain ⟨xt,xc⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨image_subset_iff.mp onto.subset _ xt,fun fx => ?_⟩
      have e : f x ∈ C.image f := by rw [show C.image f = C from ce]; exact fx
      obtain ⟨y,yc,ey⟩ := mem_image.mp e
      exact xc (fi (ct yc) xt ey ▸ yc)
    refine eq_of_subset_of_card_le incl ?_
    change (T \ C).card ≤ ((T \ C).image f).card
    rw [card_image_of_injOn (fi.mono (show (↑(T \ C) : Set (Fin 25)) ⊆ T from sdiff_subset))]
  · intro x hx h hh
    obtain ⟨xt,xc⟩ := mem_sdiff.mp hx
    constructor
    · intro xe he
      exact independent_neighbors G tf h _ ((G.mem_neighborFinset _ _).mpr he)
        _ ((G.mem_neighborFinset _ _).mpr xe) (edge _ xt)
    · intro hno
      by_contra miss'
      exact xc (full h hh (mem_filter.mpr ⟨xt,hno,miss'⟩))


/-- Put the odd orbit first, then one endpoint of each remaining pair,
then the respective complementary endpoints. -/
lemma index_columns (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (tf : G.CliqueFree 3)
    (H T : Finset (Fin 25)) (size : H.card = 7) (tc : T.card = 17)
    (f : Fin 25 → Fin 25) (fi : Set.InjOn f T) (onto : T.image f = T)
    (edge : ∀ x ∈ T, G.Adj x (f x))
    (holes : ∀ h ∈ H, (T.filter fun x => ¬ G.Adj h x ∧ ¬ G.Adj h (f x)).card = 1) :
    ∃ (n k : ℕ) (w : (Fin n ⊕ Fin k ⊕ Fin k) → Fin 25),
      5 ≤ n ∧ n + 2*k = 17 ∧ Function.Injective w ∧ univ.image w = T ∧
      (∀ i j : Fin n, j.val = (i.val + 1) % n → G.Adj (w (.inl i)) (w (.inl j))) ∧
      (∀ i : Fin k, (G.neighborFinset (w (.inr (.inl i))) ∩ H).card ≤ 3 ∧
        ∀ h ∈ H, G.Adj h (w (.inr (.inr i))) ↔ ¬ G.Adj h (w (.inr (.inl i)))) := by
  obtain ⟨n,c,hn,ci,ct,cycle,rest,side⟩ := unique_odd G tf H T size f fi onto edge holes
  let C := univ.image c
  let D := T \ C
  let s := fun x => (G.neighborFinset x ∩ H).card
  let L := D.filter fun x => s x ≤ 3
  have ld : L ⊆ D := filter_subset _ _
  have dt : D ⊆ T := sdiff_subset
  have back : D.image f = D := rest
  have sum7 (x) (hx : x ∈ D) : s (f x) + s x = 7 := by
    have eq : G.neighborFinset (f x) ∩ H = H \ G.neighborFinset x := by
      ext h
      rw [mem_inter,mem_sdiff,mem_neighborFinset,mem_neighborFinset,
        G.adj_comm (f x) h,G.adj_comm x h]
      by_cases hh : h ∈ H
      · simp only [side x hx h hh,hh,and_true,true_and]
      · simp [hh]
    unfold s
    rw [eq,inter_comm,card_sdiff_add_card_inter,size]
  have right : L.image f = D \ L := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have h := sum7 x (ld hx)
      have l : s x ≤ 3 := (mem_filter.mp hx).2
      refine mem_sdiff.mpr ⟨image_subset_iff.mp back.subset _ (ld hx),fun q => ?_⟩
      have : s (f x) ≤ 3 := (mem_filter.mp q).2
      omega
    · intro hy
      obtain ⟨yd,yl⟩ := mem_sdiff.mp hy
      have e : y ∈ D.image f := by rw [back]; exact yd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp e
      have h := sum7 x hx
      have u : ¬ s (f x) ≤ 3 := fun k => yl (mem_filter.mpr ⟨yd,k⟩)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,by omega⟩,rfl⟩
  let k := L.card
  have eq : n + 2*k = 17 := by
    have cc : C.card = n := by unfold C; rw [card_image_of_injective _ ci,card_univ,Fintype.card_fin]
    have e := congrArg card right
    rw [card_image_of_injOn (fi.mono (show (L : Set (Fin 25)) ⊆ T from ld.trans dt)),
      card_sdiff_of_subset ld] at e
    have dc : D.card = T.card - C.card := card_sdiff_of_subset ct
    have := card_le_card ld
    have cn : C.card ≤ T.card := card_le_card ct
    unfold k
    omega
  obtain ⟨x,_,xe⟩ := enumerate_set L (show L.card = k from rfl)
  let w : (Fin n ⊕ Fin k ⊕ Fin k) → Fin 25 := Sum.elim c (Sum.elim x (fun i => f (x i)))
  have xm (i) : x i ∈ L := xe ▸ mem_image_of_mem x (mem_univ i)
  have we : univ.image w = T := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      rcases i with i | (i|i)
      · exact ct (mem_image_of_mem c (mem_univ i))
      · exact dt (ld (xm i))
      · exact dt (image_subset_iff.mp back.subset _ (ld (xm i)))
    · intro hy
      by_cases h : y ∈ C
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact mem_image.mpr ⟨.inl i,mem_univ _,rfl⟩
      by_cases l : y ∈ L
      · rw [← xe] at l
        obtain ⟨i,_,rfl⟩ := mem_image.mp l
        exact mem_image.mpr ⟨.inr (.inl i),mem_univ _,rfl⟩
      have q : y ∈ L.image f := by rw [right]; exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy,h⟩,l⟩
      obtain ⟨z,hz,rfl⟩ := mem_image.mp q
      rw [← xe] at hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨.inr (.inr i),mem_univ _,rfl⟩
  have wi : Function.Injective w := by
    have inj : Set.InjOn w (↑(univ : Finset (Fin n ⊕ Fin k ⊕ Fin k))) := by
      rw [← card_image_iff,we,tc,card_univ,Fintype.card_sum,Fintype.card_sum,
        Fintype.card_fin,Fintype.card_fin]
      omega
    exact fun i j e => inj (mem_univ i) (mem_univ j) e
  exact ⟨n,k,w,hn,eq,wi,we,cycle,fun i => ⟨(mem_filter.mp (xm i)).2,side _ (ld (xm i))⟩⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/proofs/opg-odd-cycle-transversal-in-triangle-free-graphs.R1.H2.R1.H2.R1.H1.lean#L212-L256 (via LTS Wiki)
-- Adapted from my ten-vertex bipartization lemma. Use local predicates so the
-- only public definitions in this reduction are the two new hypotheses.
set_option maxHeartbeats 1800000 in
lemma small_cut {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (T : Finset V) (size : T.card = 9 ∨ T.card = 10) :
    ∃ (c : V → Bool) (D : Finset (Sym2 V)), D.card ≤ T.card - 6 ∧
      ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → c x = c y → s(x, y) ∈ D := by
  let Cut (U : Finset V) (k : ℕ) : Prop :=
    ∃ (c : V → Bool) (D : Finset (Sym2 V)), D.card ≤ k ∧
      ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → c x = c y → s(x, y) ∈ D
  let N (U : Finset V) (x : V) := U.filter (G.Adj x)
  have cut_mono {U : Finset V} {k l : ℕ} (h : Cut U k) (hkl : k ≤ l) :
      Cut U l := by
    obtain ⟨c, D, hd, hp⟩ := h
    exact ⟨c, D, hd.trans hkl, hp⟩
  have extend_cut {U : Finset V} (x : V) (hx : x ∉ U) {k r : ℕ}
      (h : Cut U k) (hd : (N U x).card ≤ 2 * r + 1) :
      Cut (insert x U) (k + r) := by
    obtain ⟨c, D, hD, hc⟩ := h
    let A := N U x
    obtain ⟨b, hb⟩ : ∃ b : Bool, (A.filter (fun y => c y = b)).card ≤ r := by
      have ht := card_filter_add_card_filter_not (s := A) (fun y => c y = true)
      have he : A.filter (fun y => ¬ c y = true) = A.filter (fun y => c y = false) := by
        ext y
        simp
      rw [he] at ht
      change A.card ≤ 2 * r + 1 at hd
      by_cases h' : (A.filter fun y => c y = true).card ≤ r
      · exact ⟨true, h'⟩
      · exact ⟨false, by omega⟩
    let T := (A.filter (fun y => c y = b)).image (fun y => s(x, y))
    refine ⟨fun y => if y = x then b else c y, D ∪ T,
      (card_union_le _ _).trans (Nat.add_le_add hD (card_image_le.trans hb)), ?_⟩
    have fresh : ∀ y ∈ U, y ≠ x := by
      rintro y hy rfl
      exact hx hy
    have hnew (y : V) (hy : y ∈ U) (ha : G.Adj x y) (he : c y = b) : s(x, y) ∈ D ∪ T :=
      mem_union_right _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨hy, ha⟩, he⟩, rfl⟩)
    intro u hu0 w hw0 hcheck heq
    rcases mem_insert.mp hu0 with rfl | hu <;> rcases mem_insert.mp hw0 with rfl | hw
    · exact (hcheck.ne rfl).elim
    · apply hnew w hw hcheck
      simpa [fresh w hw] using heq.symm
    · rw [Sym2.eq_swap]
      apply hnew u hu hcheck.symm
      simpa [fresh u hu] using heq
    · exact mem_union_left _ (hc u hu w hw hcheck (by simpa [fresh u hu, fresh w hw] using heq))
  have nbr_mono {S U : Finset V} (h : S ⊆ U) (x : V) : N S x ⊆ N U x :=
    filter_subset_filter _ h
  have grow {S U : Finset V} {k r : ℕ} (hs : S ⊆ U) (h : Cut S k)
      (hd : ∀ x ∈ U, x ∉ S → (N U x).card ≤ 2 * r + 1) :
      Cut U (k + (U.card - S.card) * r) := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      by_cases he : U ⊆ S
      · exact cut_mono (show Cut U k from (Subset.antisymm he hs) ▸ h)
          (Nat.le_add_right _ _)
      obtain ⟨x, hx, hxs⟩ := Finset.not_subset.mp he
      have hs' : S ⊆ U.erase x := subset_erase.mpr ⟨hs, hxs⟩
      have he' := ih _ (erase_ssubset hx) hs' fun y hy hy' =>
        (card_le_card (nbr_mono (erase_subset x U) y)).trans (hd y (mem_of_mem_erase hy) hy')
      have ht := extend_cut x (notMem_erase _ _) he' (r := r)
        ((card_le_card (nbr_mono (erase_subset x U) x)).trans (hd x hx hxs))
      have hm : U.card - S.card = (U.erase x).card - S.card + 1 := by
        have := card_le_card hs'
        have := card_erase_add_one hx
        omega
      rw [insert_erase hx] at ht
      rw [hm, Nat.add_mul, one_mul, ← add_assoc]
      exact ht
  have indep (ht : G.CliqueFree 3) {U : Finset V} {x a b : V}
      (ha : a ∈ N U x) (hb : b ∈ N U x) (he : G.Adj a b) : False :=
    G.isIndepSet_neighborSet_of_triangleFree ht x (mem_filter.mp ha).2 (mem_filter.mp hb).2 he.ne he
  have edge_cover (ht : G.CliqueFree 3) (U : Finset V) {x y : V} (hxy : G.Adj x y)
      {r : ℕ} (hd : ∀ z ∈ U, (N U z).card ≤ 2 * r + 1) :
      Cut U ((U.card - ((N U x).card + (N U y).card)) * r) := by
    let A := N U x
    let B := N U y
    have hdis : Disjoint A B := by
      refine disjoint_left.mpr ?_
      intro z hz hz'
      exact G.isIndepSet_neighborSet_of_triangleFree ht z (mem_filter.mp hz).2.symm
        (mem_filter.mp hz').2.symm hxy.ne hxy
    have hcut : Cut (A ∪ B) 0 := by
      refine ⟨fun z => decide (z ∈ A), ∅, le_rfl, ?_⟩
      intro a ha b hb he hc
      by_cases hm : a ∈ A
      · have hm' : b ∈ A := by simpa [hm] using hc.symm
        exact (indep ht hm hm' he).elim
      · have hm' : b ∉ A := by simpa [hm] using hc.symm
        exact (indep ht ((mem_union.mp ha).resolve_left hm)
          ((mem_union.mp hb).resolve_left hm') he).elim
    have hsub : A ∪ B ⊆ U := union_subset (filter_subset _ U) (filter_subset _ U)
    have he := grow hsub hcut (r := r) fun z hz _ => hd z hz
    rw [zero_add, card_union_of_disjoint hdis] at he
    exact he
  have two_pairs (T : Finset V) (ht : T.card ≤ 2) :
      ∃ D : Finset (Sym2 V), D.card ≤ 1 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → s(a, b) ∈ D := by
    by_cases h : ∃ x ∈ T, ∃ y ∈ T, x ≠ y
    · obtain ⟨x, hx, y, hy, hn⟩ := h
      have he : ({x,y} : Finset V) = T :=
        eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy)) (by simpa [hn] using ht)
      refine ⟨{s(x,y)}, by simp, ?_⟩
      rw [← he]
      intro a ha b hb hab
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact mem_singleton_self _
      · exact mem_singleton.mpr Sym2.eq_swap
      · exact (hab rfl).elim
    · exact ⟨∅, by simp, fun a ha b hb hn => (h ⟨a, ha, b, hb, hn⟩).elim⟩
  have large_star (ht : G.CliqueFree 3) {U : Finset V} {x : V} (hx : x ∈ U)
      (hd : U.card ≤ (N U x).card + 3) : Cut U 1 := by
    let A := N U x
    let T := (U \ A).erase x
    have hm : x ∈ U \ A := by simp [A, N, hx]
    have hT : T.card ≤ 2 := by
      have hc := card_erase_add_one hm
      rw [card_sdiff_of_subset (show A ⊆ U from filter_subset _ _)] at hc
      change U.card ≤ A.card + 3 at hd
      change ((U \ A).erase x).card ≤ 2
      omega
    obtain ⟨D, hD, hdel⟩ := two_pairs T hT
    refine ⟨fun z => decide (z ∈ A), D, hD, ?_⟩
    intro a ha b hb he hc
    by_cases hma : a ∈ A
    · have hmb : b ∈ A := by simpa [hma] using hc.symm
      exact (indep ht hma hmb he).elim
    · have hmb : b ∉ A := by simpa [hma] using hc.symm
      have hax : a ≠ x := fun e => hmb (mem_filter.mpr ⟨hb, e ▸ he⟩)
      have hbx : b ≠ x := fun e => hma (mem_filter.mpr ⟨ha, e ▸ he.symm⟩)
      exact hdel a (mem_erase.mpr ⟨hax, mem_sdiff.mpr ⟨ha,hma⟩⟩)
        b (mem_erase.mpr ⟨hbx, mem_sdiff.mpr ⟨hb,hmb⟩⟩) he.ne
  let cost (n : ℕ) : ℕ := if n ≤ 4 then 0 else if n ≤ 7 then 1 else n - 6
  have peel_star {U : Finset V} {x : V} (hx : x ∈ U) (hU : U.card ≤ 7)
      (hlo : 2 ≤ (N U x).card) (hhi : (N U x).card ≤ 3)
      (hl : ∀ y ∈ N U x, (N U y).card ≤ 2)
      (ih : ∀ S ⊂ U, S.card ≤ 10 → Cut S (cost S.card)) :
      Cut U 1 := by
    let W := U.erase x
    let S := W \ N U x
    have hs : S ⊆ W := sdiff_subset
    have hsub : N U x ⊆ W := by
      exact subset_erase.mpr ⟨filter_subset _ _, by simp [N]⟩
    have hw : W.card + 1 = U.card := card_erase_add_one hx
    have hsc : S.card ≤ 4 := by
      change (W \ N U x).card ≤ 4
      rw [card_sdiff_of_subset hsub]
      omega
    have hbase := ih S (Finset.ssubset_of_subset_of_ssubset hs (erase_ssubset hx)) (by omega)
    have hrest : Cut W 0 := by
      have hn : ∀ y ∈ W, y ∉ S → (N W y).card ≤ 2 * 0 + 1 := by
        intro y hy hys
        have hym : y ∈ N U x := by
          by_contra hy'
          exact hys (mem_sdiff.mpr ⟨hy, hy'⟩)
        have hxy : x ∈ N U y := mem_filter.mpr ⟨hx,(mem_filter.mp hym).2.symm⟩
        have hcard := card_erase_add_one hxy
        have ht := hl y hym
        rw [show N W y = (N U y).erase x from filter_erase _ _ _]
        omega
      simpa [cost, hsc] using grow hs hbase hn
    have hi := extend_cut x (notMem_erase x U) hrest (r := 1)
      ((card_le_card (nbr_mono (erase_subset x U) x)).trans hhi)
    simpa [W, insert_erase hx] using hi
  have peel_one {U : Finset V} {x : V} (hx : x ∈ U) (hU : U.card ≤ 10)
      (hd : (N U x).card ≤ 1 ∨ (8 ≤ U.card ∧ (N U x).card ≤ 3))
      (ih : ∀ S ⊂ U, S.card ≤ 10 → Cut S (cost S.card)) :
      Cut U (cost U.card) := by
    have hs := card_erase_add_one hx
    have h := ih _ (erase_ssubset hx) (by omega)
    have hh := extend_cut x (notMem_erase x U) h (r := cost U.card - cost (U.erase x).card)
      ((card_le_card (nbr_mono (erase_subset x U) x)).trans (by
        unfold cost
        split_ifs <;> omega))
    rw [insert_erase hx] at hh
    exact cut_mono hh (by unfold cost; split_ifs <;> omega)
  have cut_ten (ht : G.CliqueFree 3) (U : Finset V) (hU : U.card ≤ 10) :
      Cut U (cost U.card) := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      rcases U.eq_empty_or_nonempty with hu | hu
      · subst U
        exact ⟨fun _ => false, ∅, Nat.zero_le _, by simp⟩
      by_cases hlow : ∃ x ∈ U, (N U x).card ≤ 1 ∨ (8 ≤ U.card ∧ (N U x).card ≤ 3)
      · obtain ⟨x, hx, hd⟩ := hlow
        exact peel_one hx hU hd ih
      push Not at hlow
      obtain ⟨x, hx, hmax⟩ := exists_max_image U (fun v => (N U v).card) hu
      have hmin (v : V) (hv : v ∈ U) : 2 ≤ (N U v).card := (hlow v hv).1
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (N U x).card from lt_of_lt_of_le (by decide : 0 < 2) (hmin x hx))
      obtain ⟨hyU, hxy⟩ := mem_filter.mp hy
      have whole (hc : U.card ≤ (N U x).card + (N U y).card) : Cut U (cost U.card) := by
        have he := edge_cover ht U hxy (r := U.card) fun z _ =>
          (show (N U z).card ≤ U.card from card_filter_le _ _).trans (by omega)
        rw [Nat.sub_eq_zero_of_le hc, zero_mul] at he
        exact cut_mono he (Nat.zero_le _)
      have hxmin := hmin x hx
      have hymin := hmin y hyU
      by_cases htiny : U.card ≤ 4
      · exact whole (by omega)
      by_cases hsmall : U.card ≤ 7
      · simp only [cost, if_neg htiny, if_pos hsmall]
        by_cases hbig : 4 ≤ (N U x).card
        · exact large_star ht hx (by omega)
        by_cases hp : ∃ w ∈ N U x, 3 ≤ (N U w).card
        · obtain ⟨w, hw, hw3⟩ := hp
          have hx3 : 3 ≤ (N U x).card := hw3.trans (hmax w (mem_filter.mp hw).1)
          have he := edge_cover ht U (mem_filter.mp hw).2 (r := 1) fun z hz =>
            (hmax z hz).trans (by omega)
          exact cut_mono he (by omega)
        · exact peel_star hx hsmall hxmin (by omega) (fun z hz =>
            Nat.le_of_not_gt fun h => hp ⟨z,hz,h⟩) ih
      have h4 (z : V) (hz : z ∈ U) : 4 ≤ (N U z).card := by
        have hh := (hlow z hz).2
        omega
      have hx4 := h4 x hx
      have hy4 := h4 y hyU
      by_cases hd : (N U x).card ≤ 5
      · have he := edge_cover ht U hxy (r := 2) fun z hz => (hmax z hz).trans hd
        exact cut_mono he (by simp only [cost, if_neg htiny, if_neg hsmall]; omega)
      · exact whole (by omega)
  have m := cut_ten tri T (by omega)
  simpa only [Cut,cost,if_neg (show ¬ T.card ≤ 4 by omega),
    if_neg (show ¬ T.card ≤ 7 by omega)] using m


lemma internal_cost (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (tf : G.CliqueFree 3)
    (X : Finset (Fin 25)) (size : X.card = 9 ∨ X.card = 10) :
    ∃ S ⊆ X, (∑ x ∈ S, (G.neighborFinset x ∩ S).card) +
      (∑ x ∈ X \ S, (G.neighborFinset x ∩ (X \ S)).card) ≤ 2 * (X.card - 6) := by
  obtain ⟨c,D,dc,hc⟩ := small_cut G tf X size
  let S := X.filter fun x => c x = true
  have ss : S ⊆ X := filter_subset _ _
  let A := fun x => (G.neighborFinset x ∩ X).filter (fun y => c x = c y)
  let M := X.sigma (fun x => A x)
  have bd : M.card ≤ (D ×ˢ (univ : Finset Bool)).card := by
    refine card_le_card_of_injOn (fun z => (s(z.1,z.2),decide (z.1 < z.2))) ?_ ?_
    · rintro ⟨x,y⟩ hz
      obtain ⟨hx,hy⟩ := mem_sigma.mp hz
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      obtain ⟨a,b⟩ := mem_inter.mp hy
      exact mem_product.mpr ⟨hc x hx y b ((G.mem_neighborFinset _ _).mp a) e,mem_univ _⟩
    · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu h
      change (s(x,y), decide (x < y)) = (s(u,v), decide (u < v)) at h
      obtain ⟨e,k⟩ := Prod.mk.inj h
      rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · by_cases lt : x < y
        · have : y < x := of_decide_eq_true (k.symm.trans (decide_eq_true lt))
          omega
        · by_cases gt : y < x
          · have : x < y := of_decide_eq_true (k.trans (decide_eq_true gt))
            omega
          · have : x = y := by omega
            subst y
            rfl
  have eq1 (x) (hx : x ∈ S) : G.neighborFinset x ∩ S = A x := by
    ext y
    have tx : c x = true := (mem_filter.mp hx).2
    simp [A,S,tx,and_assoc]
  have eq2 (x) (hx : x ∈ X \ S) : G.neighborFinset x ∩ (X \ S) = A x := by
    ext y
    have tx : c x ≠ true := fun k => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,k⟩)
    have fx : c x = false := by simpa using tx
    cases ey : c y <;> simp [A,S,fx,ey]
  refine ⟨S,ss,?_⟩
  change (X.sigma (fun x => A x)).card ≤ _ at bd
  rw [card_sigma,card_product,card_univ,Fintype.card_bool] at bd
  rw [sum_congr rfl (fun x hx => congrArg card (eq1 x hx)),
      sum_congr rfl (fun x hx => congrArg card (eq2 x hx)),add_comm,sum_sdiff ss]
  omega


/-- Test both orientations of a small cut on the vertices left over
after placing H and a family of columns on opposite sides. -/
lemma family_bound (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (H T I : Finset (Fin 25)) (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (sub : T ⊆ Hᶜ) (tc : T.card = 17) (it : I ⊆ T) (ic : I.card = 7 ∨ I.card = 8)
    (degrees : (∑ x ∈ T, G.degree x) + 70 = 2 * G.edgeFinset.card)
    (supports : (∑ x ∈ T, (G.neighborFinset x ∩ H).card) = 56)
    (wt : (∑ x ∈ H, G.degree x) = 63) :
    2 * (∑ x ∈ I, (G.neighborFinset x ∩ H).card) + 2 * I.card ≤
      (∑ x ∈ I, G.degree x) + 26 := by
  let X := T \ I
  have xcard : X.card = T.card - I.card := card_sdiff_of_subset it
  have size : X.card = 9 ∨ X.card = 10 := by omega
  have move (U : Finset (Fin 25)) (ux : U ⊆ X) :
      89 + (∑ x ∈ U, G.degree x) ≤ G.edgeFinset.card +
        2 * (∑ x ∈ U, (G.neighborFinset x ∩ H).card) +
        (∑ x ∈ U, (G.neighborFinset x ∩ U).card) := by
    have d : Disjoint H U := disjoint_left.mpr fun _ h h' =>
      mem_compl.mp (sub (mem_sdiff.mp (ux h')).1) h
    have z := move_bound G H hi bad ∅ U (empty_subset _) d
    simp only [wt,inter_empty,card_empty,mul_zero,add_zero,sum_empty,
      sum_add_distrib,← mul_sum] at z
    omega
  obtain ⟨S,ss,loss⟩ := internal_cost G tf X size
  have a := move S ss
  have b := move (X \ S) sdiff_subset
  have c := sum_sdiff ss (f := fun x => (G.neighborFinset x ∩ H).card)
  have d := sum_sdiff ss (f := fun x => G.degree x)
  have e := sum_sdiff it (f := fun x => G.degree x)
  have g := sum_sdiff it (f := fun x => (G.neighborFinset x ∩ H).card)
  change (∑ x ∈ X, G.degree x) + _ = _ at e
  change (∑ x ∈ X, (G.neighborFinset x ∩ H).card) + _ = _ at g
  omega


lemma encode_support (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (H : Finset (Fin 25)) (b : Fin 7 → Fin 25) (bi : Function.Injective b)
    (be : univ.image b = H) (z : Fin 25) :
    (G.neighborFinset z ∩ H).card = (univ.filter fun a => G.Adj (b a) z).card := by
  have eq : G.neighborFinset z ∩ H = (univ.filter fun a => G.Adj (b a) z).image b := by
    rw [← be]
    ext v
    simp only [mem_inter,mem_image,mem_univ,true_and,mem_filter,mem_neighborFinset]
    constructor
    · rintro ⟨h,a,rfl⟩
      exact ⟨a,h.symm,rfl⟩
    · rintro ⟨a,h,rfl⟩
      exact ⟨h.symm,a,rfl⟩
  rw [eq,card_image_of_injective _ bi]



variable {V : Type} [Fintype V] [DecidableEq V]


omit [Fintype V] [DecidableEq V] in
lemma support_separation (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (tf : G.CliqueFree 3)
    (b : Fin 7 → Fin 25) (w : V → Fin 25) (A : V → Finset (Fin 7))
    (ax : ∀ i a, a ∈ A i ↔ G.Adj (b a) (w i)) (i j : V) (e : G.Adj (w i) (w j)) :
    Disjoint (A i) (A j) := by
  refine disjoint_left.mpr fun a ai aj => ?_
  exact independent_neighbors G tf (b a) _ ((G.mem_neighborFinset _ _).mpr ((ax i a).mp ai))
    _ ((G.mem_neighborFinset _ _).mpr ((ax j a).mp aj)) e

omit [DecidableEq V] in
lemma support_weight (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (tf : G.CliqueFree 3)
    (H T : Finset (Fin 25)) (cap : ∀ z ∈ T, G.degree z ≤ 8)
    (degrees : ∀ x ∈ T, (G.neighborFinset x ∩ T).card +
      (G.neighborFinset x ∩ H).card = G.degree x)
    (b : Fin 7 → Fin 25) (w : V → Fin 25) (we : univ.image w = T)
    (A : V → Finset (Fin 7)) (ax : ∀ i a, a ∈ A i ↔ G.Adj (b a) (w i))
    (sx : ∀ i, (G.neighborFinset (w i) ∩ H).card = (A i).card) (i : V) :
    G.degree (w i) + (8 - ((A i).card + (univ.filter fun j => Disjoint (A i) (A j)).card)) ≤ 8 := by
  let F := univ.filter fun j => Disjoint (A i) (A j)
  have le : (G.neighborFinset (w i) ∩ T).card ≤ F.card := by
    suffices G.neighborFinset (w i) ∩ T ⊆ F.image w from (card_le_card this).trans card_image_le
    intro z hz
    obtain ⟨e,t⟩ := mem_inter.mp hz
    rw [← we] at t
    obtain ⟨j,_,rfl⟩ := mem_image.mp t
    have h := support_separation G tf b w A ax i j ((G.mem_neighborFinset _ _).mp e)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have t : w i ∈ T := we ▸ mem_image_of_mem w (mem_univ i)
  have d := degrees _ t
  rw [sx] at d
  have := cap _ t
  change G.degree (w i) + (8 - ((A i).card + F.card)) ≤ 8
  omega

omit [DecidableEq V] in
lemma heaviest (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (H T : Finset (Fin 25)) (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (sub : T ⊆ Hᶜ) (tc : T.card = 17)
    (degrees : (∑ x ∈ T, G.degree x) + 70 = 2 * G.edgeFinset.card)
    (supports : (∑ x ∈ T, (G.neighborFinset x ∩ H).card) = 56)
    (wt : (∑ x ∈ H, G.degree x) = 63)
    (w : V → Fin 25) (wi : Function.Injective w) (we : univ.image w = T)
    (A : V → Finset (Fin 7)) (sx : ∀ i, (G.neighborFinset (w i) ∩ H).card = (A i).card)
    (L : V → ℕ) (le : ∀ i, G.degree (w i) + L i ≤ 8)
    (U : Finset V) (uc : U.card = 7 ∨ U.card = 8) :
    (∑ i ∈ U, (2 * (A i).card + L i)) ≤ 26 + 6 * U.card := by
  have it : U.image w ⊆ T := by rw [← we]; exact image_subset_image (subset_univ _)
  have ic : (U.image w).card = 7 ∨ (U.image w).card = 8 := by
    rw [card_image_of_injective _ wi]; exact uc
  have z := family_bound G tf bad H T _ hi sub tc it ic degrees supports wt
  rw [card_image_of_injective _ wi,sum_image wi.injOn,sum_image wi.injOn,
    sum_congr rfl (fun i _ => sx i)] at z
  have c := sum_le_sum (s := U) (fun i _ => le i)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at c
  rw [sum_add_distrib,← mul_sum]
  omega


omit [DecidableEq V] in
lemma high_rows (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (H K T : Finset (Fin 25)) (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (ks : ∀ x ∈ K, G.neighborFinset x = H)
    (te : T = Hᶜ \ K)
    (b : Fin 7 → Fin 25) (bh : ∀ a, b a ∈ H)
    (w : V → Fin 25) (we : univ.image w = T)
    (A : V → Finset (Fin 7)) (ax : ∀ i a, a ∈ A i ↔ G.Adj (b a) (w i))
    (B : Fin 7 → Finset V) (ba : ∀ i a, i ∈ B a ↔ a ∈ A i) (a : Fin 7) :
    (B a).image w = G.neighborFinset (b a) ∩ T ∧
    G.neighborFinset (b a) = (B a).image w ∪ K := by
  have e : (B a).image w = G.neighborFinset (b a) ∩ T := by
    rw [← we]
    ext z
    simp only [mem_image,mem_inter,mem_univ,true_and,mem_neighborFinset,ba,ax]
    constructor
    · rintro ⟨i,h,rfl⟩
      exact ⟨h,i,rfl⟩
    · rintro ⟨h,i,rfl⟩
      exact ⟨i,h,rfl⟩
  refine ⟨e,?_⟩
  rw [e]
  ext z
  rw [mem_union,mem_inter]
  constructor
  · intro hz
    by_cases k : z ∈ K
    · exact Or.inr k
    · exact Or.inl ⟨hz,te.symm ▸ mem_sdiff.mpr ⟨all_outside G H hi _ (bh a) hz,k⟩⟩
  · rintro (⟨h,_⟩ | k)
    · exact h
    · rw [mem_neighborFinset,adj_comm,← mem_neighborFinset,ks z k]
      exact bh a

/-- Omitted degree on the complement of a high row pays for the
positive gains from switching any subset of the other high vertices. -/
lemma penalty (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (tf : G.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (H K T : Finset (Fin 25)) (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (kc : K.card = 1) (size : H.card = 7) (ks : ∀ x ∈ K, G.neighborFinset x = H)
    (te : T = Hᶜ \ K)
    (degrees : (∑ x ∈ T, G.degree x) + 70 = 2 * G.edgeFinset.card)
    (b : Fin 7 → Fin 25) (bi : Function.Injective b) (be : univ.image b = H)
    (nine : ∀ a, G.degree (b a) = 9)
    (w : V → Fin 25) (wi : Function.Injective w) (we : univ.image w = T)
    (B : Fin 7 → Finset V) (rows : ∀ a, G.neighborFinset (b a) = (B a).image w ∪ K)
    (a : Fin 7) :
    G.edgeFinset.card + (∑ g, (7 - 2 * (B a ∩ B g).card)) ≤
      37 + ∑ i ∈ (B a)ᶜ, G.degree (w i) := by
  have md (U : Finset V) : Disjoint (U.image w) K := by
    have sub : U.image w ⊆ T := by rw [← we]; exact image_subset_image (subset_univ _)
    rw [te] at sub
    exact disjoint_left.mpr fun _ hu => (mem_sdiff.mp (sub hu)).2
  have weight : (∑ x ∈ K, G.degree x) = 7 := by
    have eq (x) (hx : x ∈ K) : G.degree x = 7 := by
      rw [← card_neighborFinset_eq_degree,ks x hx,size]
    rw [sum_congr rfl eq,sum_const,kc,one_smul]
  have count (g) : (G.neighborFinset (b g) ∩ G.neighborFinset (b a)).card =
      (B a ∩ B g).card + 1 := by
    rw [inter_comm,rows a,rows g,← inter_union_distrib_right,← image_inter _ _ wi,
      card_union_of_disjoint (md _),card_image_of_injective _ wi,kc]
  have bh : b a ∈ H := be ▸ mem_image_of_mem b (mem_univ a)
  have dis : Disjoint (G.neighborFinset (b a)) H :=
    disjoint_left.mpr fun z hn hz => hi _ bh _ hz ((G.mem_neighborFinset _ _).mp hn)
  have mv := shift_independent G _ (independent_neighbors G tf (b a))
    bad ∅ H (empty_subset _) dis hi
  rw [← be,sum_image bi.injOn,sum_empty,add_zero] at mv
  have val (g) (_ : g ∈ (univ : Finset (Fin 7))) :
      G.degree (b g) + 2 * (G.neighborFinset (b g) ∩ ∅).card -
        2 * (G.neighborFinset (b g) ∩ G.neighborFinset (b a)).card =
        7 - 2 * (B a ∩ B g).card := by
    rw [nine,inter_empty,card_empty,count]
    omega
  rw [sum_congr rfl val,rows a,sum_union (md _),sum_image wi.injOn,weight] at mv
  have total := degrees
  rw [← we,sum_image wi.injOn,← sum_add_sum_compl (B a)] at total
  omega


lemma paired_cuts (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (tf : G.CliqueFree 3)
    (bot : 97 ≤ G.edgeFinset.card)
    (H T : Finset (Fin 25))
    (shift : ∀ U ⊆ T, (∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b) → ∀ Y ⊆ H,
      89 + (∑ z ∈ U, (G.degree z + 2 * (G.neighborFinset z ∩ Y).card -
        2 * (G.neighborFinset z ∩ H).card)) ≤ G.edgeFinset.card + 9 * Y.card)
    (b : Fin 7 → Fin 25) (bh : ∀ g, b g ∈ H)
    (w : V → Fin 25) (wi : Function.Injective w)
    (A : V → Finset (Fin 7)) (sx : ∀ i, (G.neighborFinset (w i) ∩ H).card = (A i).card)
    (L : V → ℕ) (le : ∀ i, G.degree (w i) + L i ≤ 8)
    (B : Fin 7 → Finset V) (ba : ∀ i a, i ∈ B a ↔ a ∈ A i)
    (rows : ∀ g, (B g).image w = G.neighborFinset (b g) ∩ T)
    (a : Fin 7) (ca : ((B a)ᶜ).card = 9) (p : ℕ)
    (pen : G.edgeFinset.card + p ≤ 37 + ∑ i ∈ (B a)ᶜ, G.degree (w i)) :
    p + (∑ i ∈ (B a)ᶜ, L i) ≤ 12 ∧
      ∀ g : Fin 7, p + (∑ i ∈ (B a)ᶜ,
        max (L i) (if g ∈ A i then 10 - 2 * (A i).card else 0)) ≤ 29 := by
  constructor
  · have h := sum_le_sum (s := (B a)ᶜ) (fun i _ => le i)
    rw [sum_add_distrib,sum_const,ca,smul_eq_mul] at h
    omega
  intro g
  let gain := fun i => G.degree (w i) + 2 - 2 * (A i).card
  have upper : 80 + (∑ i ∈ B g, gain i) ≤ G.edgeFinset.card := by
    have mv := shift (G.neighborFinset (b g) ∩ T) inter_subset_right
      (fun x hx y hy => independent_neighbors G tf _ x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)
      {b g} (singleton_subset_iff.mpr (bh g))
    rw [← rows g,sum_image wi.injOn,card_singleton] at mv
    have val (i) (h : i ∈ B g) :
        G.degree (w i) + 2 * (G.neighborFinset (w i) ∩ {b g}).card -
          2 * (G.neighborFinset (w i) ∩ H).card = gain i := by
      have t : w i ∈ G.neighborFinset (b g) ∩ T := by
        rw [← rows g]; exact mem_image_of_mem w h
      have adj : b g ∈ G.neighborFinset (w i) :=
        (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp t).1).symm
      rw [inter_eq_right.mpr (singleton_subset_iff.mpr adj),card_singleton,sx]
    rw [sum_congr rfl val] at mv
    change 89 + (∑ i ∈ B g, gain i) ≤ G.edgeFinset.card + 9 * 1 at mv
    omega
  have point (i) (_ : i ∈ (B a)ᶜ) :
      G.degree (w i) + max (L i) (if g ∈ A i then 10 - 2 * (A i).card else 0) ≤
        8 + (if i ∈ B g then gain i else 0) := by
    have := le i
    by_cases h : g ∈ A i
    · rw [if_pos h,if_pos ((ba i g).mpr h)]
      unfold gain
      omega
    · rw [if_neg h,if_neg (mt (ba i g).mp h)]
      omega
  have z := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,sum_const,ca,smul_eq_mul,← sum_filter] at z
  have zz := sum_le_sum_of_subset (f := gain)
    (show ((B a)ᶜ.filter fun i => i ∈ B g) ⊆ B g from fun _ h => (mem_filter.mp h).2)
  omega


set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2_H2_R1.H1 := by
  intro short long G inst tf _ bot _ degree _ bad sep _ H size K T kc tc labels _ s
    supports degrees shift _ f fi onto edge each holes
  have nine (a) (ha : a ∈ H) : G.degree a = 9 := (mem_filter.mp ha).2
  have hi (a) (ha : a ∈ H) (b) (hb : b ∈ H) (e : G.Adj a b) : False := by
    have := sep a b e (nine a ha)
    have := nine b hb
    omega
  have ts : T ⊆ Hᶜ := sdiff_subset
  have cap (z) (hz : z ∈ T) : G.degree z ≤ 8 := by
    have ne : G.degree z ≠ 9 := fun e => mem_compl.mp (ts hz) (mem_filter.mpr ⟨mem_univ _,e⟩)
    have := (degree z).2
    omega
  have wt : (∑ z ∈ H, G.degree z) = 63 := by
    rw [sum_congr rfl nine,sum_const,size,smul_eq_mul]
  have ks (v) (hv : v ∈ K) : G.neighborFinset v = H := (mem_filter.mp hv).2
  have dt (z) (hz : z ∈ T) : (G.neighborFinset z ∩ T).card +
      (G.neighborFinset z ∩ H).card = G.degree z :=
    (totals G H K size hi nine (filter_subset _ _) ks).2.2.1 z hz
  obtain ⟨n,k,w,hn,eq,wi,we,cycle,pair⟩ := index_columns G tf H T size tc f fi onto edge holes
  obtain ⟨b,bi,be⟩ := enumerate_set H size
  have bh (a) : b a ∈ H := be ▸ mem_image_of_mem b (mem_univ a)
  have wm (i) : w i ∈ T := we ▸ mem_image_of_mem w (mem_univ i)
  let A := fun i => univ.filter fun a => G.Adj (b a) (w i)
  let B := fun a : Fin 7 => univ.filter fun i => a ∈ A i
  let L := fun i => 8 - ((A i).card + (univ.filter fun j => Disjoint (A i) (A j)).card)
  have ax (i a) : a ∈ A i ↔ G.Adj (b a) (w i) := by simp [A]
  have ba (i a) : i ∈ B a ↔ a ∈ A i := by simp [B]
  have sx (i) : (G.neighborFinset (w i) ∩ H).card = (A i).card :=
    encode_support G H b bi be (w i)
  have abc (i) : 1 ≤ (A i).card ∧ (A i).card ≤ 6 := by
    rw [← sx]
    exact labels _ (wm i)
  have arc (i j : Fin n) (ij : j.val = (i.val + 1) % n) :
      Disjoint (A (.inl i)) (A (.inl j)) :=
    support_separation G tf b w A ax _ _ (cycle i j ij)
  have paired (i : Fin k) : (A (.inr (.inl i))).card ≤ 3 ∧
      A (.inr (.inr i)) = (A (.inr (.inl i)))ᶜ := by
    rw [← sx]
    refine ⟨(pair i).1,?_⟩
    ext a
    rw [mem_compl,ax,ax,(pair i).2 _ (bh a)]
  have rows := high_rows G H K T hi ks rfl b bh w we A ax B ba
  have cnt (a) : (B a).card = 8 := by
    rw [← card_image_of_injective _ wi,(rows a).1]
    exact each _ (bh a)
  have le : ∀ i, G.degree (w i) + L i ≤ 8 :=
    support_weight G tf H T cap dt b w we A ax sx
  have maxset := heaviest G tf bad H T hi ts tc degrees supports wt w wi we A sx L le
  have row (a : Fin 7) :
      let p := ∑ g : Fin 7, (7 - 2 * (B a ∩ B g).card)
      p + (∑ i ∈ (B a)ᶜ, L i) ≤ 12 ∧
      ∀ g : Fin 7, p + (∑ i ∈ (B a)ᶜ,
        max (L i) (if g ∈ A i then 10 - 2 * (A i).card else 0)) ≤ 29 := by
    have ca : ((B a)ᶜ).card = 9 := by
      rw [card_compl,cnt,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
      omega
    have cost := penalty G tf bad H K T hi kc size ks rfl degrees b bi be (fun g => nine _ (bh g))
      w wi we B (fun g => (rows g).2) a
    exact paired_cuts G tf bot H T shift b bh w wi A sx L le B ba (fun g => (rows g).1) a ca _ cost
  by_cases len : n ≤ 7
  · exact short n k hn len eq A abc arc paired cnt maxset row
  · exact long n k (by omega) eq A abc arc paired cnt maxset row

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2_H2_R1_H1_R1
