import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- Step Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1.H4.R2.H1
-- Credit: @pmassouf

/-! The independent ten-set case of reduction 386269.

Let H be the seven vertices of degree nine, I the independent ten-set
outside H, and X the other eight vertices. Write r for the gap between
the upper bound on a cut and the sum of the degrees on I.

* The first step rules out a degree-eight vertex of I by comparing
  neighborhood cuts. The remaining degrees give six possible pairs
  consisting of the edge count and r.
* The rectangle bound counts common neighbors in I, with multiplicity,
  by summing cuts associated with the ten neighborhoods. Combining it
  with restrictions on moving vertices across a cut leaves only
  97 edges and r in the range from 2 to 4.
* The last step distinguishes a small number of vertices by their
  neighborhoods. The lemma classify lists all fourteen cases. Each
  has a finite table of integer weights, with one row per possible
  vertex type. The tables are dual certificates of infeasibility.
  They do not enumerate graphs.

For each table the kernel checks coverage, the sign of each vertex
score, and the sign of each edge total for every compatible pair.
The lemma sumLocal bounds the sum of scores and edge totals by a
weighted combination of the graph inequalities. The lemma totalBudget
bounds that combination by a strictly negative integer. Thus no graph
in any of these cases exists. All numerical checks use exact arithmetic.

The cut lemmas used below come from the three imported reductions.
The starting hypothesis is from the last of these.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/455c83445b765e92f8d3ac859677250a63d77530/reductions/Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/455c83445b765e92f8d3ac859677250a63d77530/reductions/Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/455c83445b765e92f8d3ac859677250a63d77530/reductions/Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1.H4.R2.lean

namespace TenSet

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

abbrev V := Fin 25
abbrev Block := Finset V

variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev wt (A : Block) := ∑ x ∈ A, G.degree x
abbrev degIn (A : Block) (x : V) := (G.neighborFinset x ∩ A).card
abbrev stable (A : Block) := ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y
abbrev cutCap := ∀ A : Block,
  (∑ x ∈ A, (G.neighborFinset x ∩ Aᶜ).card) + 26 ≤ G.edgeFinset.card

lemma part (A : Block) (x) : degIn G A x + degIn G Aᶜ x = G.degree x := by
  unfold degIn
  rw [← sdiff_eq_inter_compl,card_inter_add_card_sdiff,card_neighborFinset_eq_degree]

lemma apart (A : Block) (ok : stable G A) {x} (hx : x ∈ A) : degIn G A x = 0 := by
  have t := part G A x
  have e : degIn G Aᶜ x = G.degree x := by
    unfold degIn
    rw [inter_eq_left.mpr (all_outside G A ok x hx), card_neighborFinset_eq_degree]
  omega

lemma opposite_count (tf : G.CliqueFree 3) (A : Block) {x y} (xy : G.Adj x y) :
    degIn G A x + degIn G A y ≤ A.card := by
  have dj : Disjoint (G.neighborFinset x ∩ A) (G.neighborFinset y ∩ A) :=
    (opposite G tf xy).mono inter_subset_left inter_subset_left
  unfold degIn
  rw [← card_union_of_disjoint dj]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

lemma transfer (cap : cutCap G) (A W : Block) (ai : stable G A)
    (wi : stable G W) (d : Disjoint A W) :
    wt G A + 26 + wt G W ≤ G.edgeFinset.card + 2 * ∑ x ∈ W, degIn G A x := by
  have h := move_bound G A ai cap ∅ W (empty_subset _) d
  simp only [inter_empty,card_empty,mul_zero,add_zero,sum_empty,
    sum_add_distrib,← mul_sum,inside_zero G W wi] at h
  exact h

lemma transfer_pos (cap : cutCap G) (A W : Block) (ai : stable G A)
    (wi : stable G W) (d : Disjoint A W) :
    wt G A + 26 + (∑ x ∈ W, (G.degree x - 2*degIn G A x)) ≤ G.edgeFinset.card := by
  have h := shift_independent G A ai cap ∅ W (empty_subset _) d wi
  simp only [inter_empty,card_empty,mul_zero,add_zero,sum_empty] at h
  exact h

lemma exchange (A B : Block) (f : V → ℕ) :
    (∑ x ∈ A, ∑ y ∈ G.neighborFinset x ∩ B, f y) =
      ∑ y ∈ B, degIn G A y * f y := by
  have e (x) : (∑ y ∈ G.neighborFinset x ∩ B, f y) =
      ∑ y ∈ B, if x ∈ G.neighborFinset y then f y else 0 := by
    have same : B.filter (fun y => x ∈ G.neighborFinset y) = G.neighborFinset x ∩ B := by
      ext y
      simp only [mem_filter,mem_inter,mem_neighborFinset,adj_comm G x y,and_comm]
    rw [← sum_filter,same]
  rw [sum_congr rfl (fun x _ => e x),sum_comm]
  refine sum_congr rfl fun y _ => ?_
  unfold degIn
  rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul]

lemma upper (X W : Block) (cap : ∀ x ∈ X, G.degree x ≤ 8) (sub : W ⊆ X) :
    wt G W ≤ 8*W.card := by
  have z := sum_le_sum (s := W) fun x hx => cap x (sub hx)
  simpa only [sum_const,smul_eq_mul,mul_comm,wt] using z

lemma lower (X W : Block) (size : X.card = 8) (cap : ∀ x ∈ X, G.degree x ≤ 8)
    (sub : W ⊆ X) : 8*W.card + wt G X ≤ 64 + wt G W := by
  have z := upper G X (X \ W) cap sdiff_subset
  rw [card_sdiff_of_subset sub,size] at z
  have s : wt G (X \ W) + wt G W = wt G X := sum_sdiff sub
  have l := card_le_card sub
  omega

lemma common_full {x : V} {H I X : Block} (nx : G.neighborFinset x = X)
    (sub : I ⊆ Hᶜ) (ex : X = Hᶜ \ I)
    (y) (hy : y ∈ X) (tf : G.CliqueFree 3) :
    G.degree y = degIn G H y + degIn G I y := by
  have yy : stable G X := by rw [← nx]; exact independent_neighbors G tf x
  have zero := apart G X yy hy
  have e := decompose G Hᶜ I sub y
  rw [← ex] at e
  have p := part G H y
  unfold degIn at zero p ⊢
  omega

lemma parts {H I X : Block} (sub : I ⊆ Hᶜ) (ex : X = Hᶜ \ I) (x) :
    G.degree x = degIn G H x + degIn G I x + degIn G X x := by
  have e := decompose G Hᶜ I sub x
  rw [← ex] at e
  have p := part G H x
  unfold degIn at p ⊢
  omega

lemma noCross {H I X : Block} (sub : I ⊆ Hᶜ) (ex : X = Hᶜ \ I) :
    Disjoint H I ∧ Disjoint H X ∧ Disjoint I X := by
  subst X
  refine ⟨disjoint_left.mpr fun _ h i => mem_compl.mp (sub i) h,
    disjoint_left.mpr fun _ h x => mem_compl.mp (mem_sdiff.mp x).1 h,
    disjoint_left.mpr fun _ i x => (mem_sdiff.mp x).2 i⟩

lemma highRow {H I X : Block} (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (sub : I ⊆ Hᶜ) (ex : X = Hᶜ \ I) (hi : stable G H) (ii : stable G I)
    (ic : I.card = 10) (nine : ∀ h ∈ H, G.degree h = 9)
    (h) (hh : h ∈ H) :
    let C := G.neighborFinset h ∩ X
    0 < C.card ∧ (∀ x ∈ C, G.neighborFinset x ∩ I ⊆ I \ G.neighborFinset h) ∧
    (I \ G.neighborFinset h).card = C.card + 1 := by
  let C := G.neighborFinset h ∩ X
  have e := parts G sub ex h
  rw [nine h hh,apart G H hi hh,zero_add] at e
  have rem : (I \ G.neighborFinset h).card = C.card + 1 := by
    have z := card_sdiff_add_card_inter I (G.neighborFinset h)
    rw [inter_comm,ic] at z
    unfold degIn at e
    unfold C
    omega
  have n : (I \ G.neighborFinset h).Nonempty := card_pos.mp (by omega)
  obtain ⟨i,im⟩ := n
  obtain ⟨iI,ih⟩ := mem_sdiff.mp im
  have ne : h ≠ i := fun ei => mem_compl.mp (sub iI) (ei ▸ hh)
  obtain ⟨x,hx,ix⟩ := sat h i ne (fun k => ih ((G.mem_neighborFinset h i).mpr k))
  have xx : x ∈ X := by
    rw [ex]
    exact mem_sdiff.mpr ⟨mem_compl.mpr (fun xh => hi h hh x xh hx),
      fun xi => ii i iI x xi ix⟩
  refine ⟨card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset h x).mpr hx,xx⟩⟩,?_,rem⟩
  intro u hu y hy
  exact mem_sdiff.mpr ⟨(mem_inter.mp hy).2,fun hy' =>
    independent_neighbors G tf h u (mem_inter.mp hu).1 y hy'
      ((G.mem_neighborFinset u y).mp (mem_inter.mp hy).1)⟩

lemma rowBudget {I X : Block} (tf : G.CliqueFree 3) (cap : cutCap G)
    (ii : stable G I) (ix : Disjoint I X) (h) :
    let C := G.neighborFinset h ∩ X
    wt G I + 26 + wt G C ≤ G.edgeFinset.card + 2 * ∑ x ∈ C, degIn G I x := by
  exact transfer G cap I _ ii (fun x hx y hy => independent_neighbors G tf h
    x (mem_inter.mp hx).1 y (mem_inter.mp hy).1) (ix.mono_right inter_subset_right)

/-- A cut around any vertex i in I, paired with a cut around H. -/
lemma doubleCut {H I X A T S M : Block} (tf : G.CliqueFree 3) (cap : cutCap G)
    (sub : I ⊆ Hᶜ) (ex : X = Hᶜ \ I) (ii : stable G I) (hi : stable G H)
    (i) (im : i ∈ I) (ea : A = G.neighborFinset i ∩ H)
    (et : T = G.neighborFinset i ∩ X) (es : S = X \ T)
    (mi : M ⊆ I) (avoid : ∀ h ∈ A, ∀ j ∈ M, ¬ G.Adj h j) :
    wt G H + wt G (G.neighborFinset i) + 52 + 2*(∑ x ∈ S, degIn G M x) ≤
      2*G.edgeFinset.card := by
  have hm := (noCross sub ex).1.mono_right mi
  have ni : Disjoint (G.neighborFinset i) M :=
    disjoint_left.mpr fun y yN ym => ii i im y (mi ym) ((G.mem_neighborFinset i y).mp yN)
  have st : stable G M := fun _ h _ k => ii _ (mi h) _ (mi k)
  have p := transfer G cap H M hi st hm
  have q := transfer G cap (G.neighborFinset i) M (independent_neighbors G tf i) st ni
  have eq : wt G M = (∑ j ∈ M, degIn G H j) +
      (∑ j ∈ M, degIn G (G.neighborFinset i) j) + ∑ x ∈ S, degIn G M x := by
    have sw : (∑ x ∈ S, degIn G M x) = ∑ j ∈ M, degIn G S j := sum_flip G S M
    rw [sw,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have a := parts G sub ex j
    rw [apart G I ii (mi hj),add_zero] at a
    have b := decompose G X T (show T ⊆ X by rw [et]; exact inter_subset_right) j
    rw [← es] at b
    have e : G.neighborFinset j ∩ G.neighborFinset i = G.neighborFinset j ∩ T := by
      rw [et]
      refine Subset.antisymm ?_ fun _ k => mem_inter.mpr
        ⟨(mem_inter.mp k).1,(mem_inter.mp (mem_inter.mp k).2).1⟩
      intro h k
      obtain ⟨jh,ih⟩ := mem_inter.mp k
      have out : h ∉ H := fun hh => avoid h (by rw [ea]; exact mem_inter.mpr ⟨ih,hh⟩)
        j hj ((G.mem_neighborFinset j h).mp jh).symm
      have hx : h ∈ X := by
        rw [ex]
        exact mem_sdiff.mpr ⟨mem_compl.mpr out,fun hh =>
          ii i im h hh ((G.mem_neighborFinset i h).mp ih)⟩
      exact mem_inter.mpr ⟨jh,mem_inter.mpr ⟨ih,hx⟩⟩
    unfold degIn at a ⊢
    rw [e]
    omega
  omega

lemma eight_neighborhood {H I X : Block} (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (bot : 97 ≤ G.edgeFinset.card) (top : G.edgeFinset.card ≤ 99)
    (cap : cutCap G) (hi : stable G H) (ii : stable G I)
    (sub : I ⊆ Hᶜ) (ex : X = Hᶜ \ I)
    (ic : I.card = 10) (xc : X.card = 8)
    (nine : ∀ h ∈ H, G.degree h = 9) (eight : ∀ x ∈ X, G.degree x ≤ 8)
    (hh : wt G H = 63) (total : wt G I + wt G X + 63 = 2*G.edgeFinset.card)
    (i) (im : i ∈ I) (di : G.degree i = 8)
    (lim : wt G (G.neighborFinset i) + 33 ≤ G.edgeFinset.card) :
    G.neighborFinset i = X := by
  let A := G.neighborFinset i ∩ H
  let T := G.neighborFinset i ∩ X
  let S := X \ T
  have ts : T ⊆ X := inter_subset_right
  have ss : S ⊆ X := sdiff_subset
  have ap : A ⊆ H := inter_subset_right
  have nT : T ⊆ G.neighborFinset i := inter_subset_left
  have ni := parts G sub ex i
  rw [di,apart G I ii im,add_zero] at ni
  change 8 = A.card + T.card at ni
  have sc : S.card = A.card := by
    unfold S
    rw [card_sdiff_of_subset ts,xc]
    omega
  have xsum : wt G S + wt G T = wt G X := sum_sdiff ts
  have ds := upper G X S eight ss
  have dt := upper G X T eight ts
  have size := card_le_card ts
  have eqN : A ∪ T = G.neighborFinset i := by
    apply eq_of_subset_of_card_le (union_subset (show A ⊆ G.neighborFinset i from inter_subset_left) nT)
    rw [card_union_of_disjoint ((noCross sub ex).2.1.mono ap ts),card_neighborFinset_eq_degree,di]
    omega
  have wN : wt G (G.neighborFinset i) = 9 * A.card + wt G T := by
    have d : Disjoint A T := (noCross sub ex).2.1.mono ap ts
    unfold wt
    rw [← eqN,sum_union d,sum_congr rfl (fun h ha => nine h (ap ha)),
      sum_const,smul_eq_mul,mul_comm A.card]
  have ib : wt G I + 26 ≤ G.edgeFinset.card :=
    independent_cap G cap I ii
  by_cases az : A.card = 0
  · have sz : T.card = X.card := by omega
    have te := eq_of_subset_of_card_le ts sz.ge
    have e := eq_of_subset_of_card_le nT (by rw [card_neighborFinset_eq_degree,di]; omega)
    exact e.symm.trans te
  have csub (h) (ha : h ∈ A) : G.neighborFinset h ∩ X ⊆ S := by
    intro x hx
    refine mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun xt => ?_⟩
    exact independent_neighbors G tf i h (mem_inter.mp ha).1 x (nT xt)
      ((G.mem_neighborFinset h x).mp (mem_inter.mp hx).1)
  have cmin (h) (ha : h ∈ A) : 3 ≤ (G.neighborFinset h ∩ X).card := by
    let C := G.neighborFinset h ∩ X
    obtain ⟨pos,rows,n⟩ := highRow G tf sat sub ex hi ii ic nine h (ap ha)
    have le : (∑ x ∈ C, degIn G I x) ≤ C.card*(C.card+1) := by
      have u := sum_le_sum (s := C) fun x hx => card_le_card (rows x hx)
      rw [sum_const,smul_eq_mul,n] at u
      exact u
    have cs := csub h ha
    have ct : Disjoint C T := disjoint_left.mpr fun _ h => (mem_sdiff.mp (cs h)).2
    have un := union_subset (show C ⊆ X from inter_subset_right) ts
    have l := upper G X (X \ (C ∪ T)) eight sdiff_subset
    have z : wt G (X \ (C ∪ T)) + wt G (C ∪ T) = wt G X := sum_sdiff un
    have wu : wt G (C ∪ T) = wt G C + wt G T := sum_union ct
    have cc := card_le_card un
    rw [card_sdiff_of_subset un,card_union_of_disjoint ct,xc] at l
    rw [card_union_of_disjoint ct,xc] at cc
    have pay := rowBudget G tf cap ii (noCross sub ex).2.2 h
    change wt G I + 26 + wt G C ≤ G.edgeFinset.card + 2 * ∑ x ∈ C, degIn G I x at pay
    change 0 < C.card at pos
    change 3 ≤ C.card
    by_contra! hsmall
    have oneOrTwo : C.card=1 ∨ C.card=2 := by omega
    rcases oneOrTwo with k | k <;> rw [k] at le <;> omega
  obtain ⟨h,ha,minh⟩ := exists_min_image A (fun h => (G.neighborFinset h ∩ X).card)
    (card_pos.mp (by omega))
  let C := G.neighborFinset h ∩ X
  let M := I.filter fun j => ∃ x ∈ C, G.Adj x j
  have mi : M ⊆ I := filter_subset _ _
  have cs : C ⊆ S := csub h ha
  have lo : 3 ≤ C.card := cmin h ha
  have up := card_le_card cs
  have small : S.card ≤ 4 := by omega
  have cx : C ⊆ X := inter_subset_right
  have move := rowBudget G tf cap ii (noCross sub ex).2.2 h
  change wt G I + 26 + wt G C ≤ G.edgeFinset.card + 2 * ∑ x ∈ C, degIn G I x at move
  have same (x) (hx : x ∈ C) : degIn G I x = degIn G M x := by
    apply congrArg Finset.card
    exact Subset.antisymm (fun j hj => mem_inter.mpr ⟨(mem_inter.mp hj).1,
      mem_filter.mpr ⟨(mem_inter.mp hj).2,x,hx,
        (G.mem_neighborFinset x j).mp (mem_inter.mp hj).1⟩⟩)
        (fun j hj => mem_inter.mpr ⟨(mem_inter.mp hj).1,mi (mem_inter.mp hj).2⟩)
  have finish (miss : ∀ g ∈ A, ∀ j ∈ M, ¬ G.Adj g j)
      (many : 12 ≤ ∑ x ∈ C, degIn G I x) : False := by
    rw [sum_congr rfl same] at many
    have pay := doubleCut G tf cap sub ex ii hi i im
      (A:=A) (T:=T) (S:=S) rfl rfl rfl mi miss
    have extra : (∑ x ∈ C, degIn G M x) ≤ ∑ x ∈ S, degIn G M x :=
      sum_le_sum_of_subset cs
    have bound : 12 ≤ ∑ x ∈ S, degIn G M x := le_trans many extra
    omega
  exfalso
  by_cases eq : C.card = 3
  · obtain ⟨_,rows,n⟩ := highRow G tf sat sub ex hi ii ic nine h (ap ha)
    change (I \ G.neighborFinset h).card = C.card + 1 at n
    have limits := upper G X (S \ C) eight (sdiff_subset.trans ss)
    rw [card_sdiff_of_subset cs] at limits
    have z : wt G (S \ C) + wt G C = wt G S := sum_sdiff cs
    have totalC : 12 ≤ ∑ x ∈ C, degIn G I x := by omega
    have one (x) (hx : x ∈ C) : G.neighborFinset x ∩ I = I \ G.neighborFinset h := by
      refine eq_of_subset_of_card_le (rows x hx) ?_
      by_contra! short
      have ineq := sum_lt_sum (s:=C) (fun u hu => card_le_card (rows u hu)) ⟨x,hx,short⟩
      rw [sum_const,smul_eq_mul,n,eq] at ineq
      unfold degIn at totalC
      omega
    refine finish ?_ totalC
    intro g ga j jm gj
    obtain ⟨ji,y,yc,yj⟩ := mem_filter.mp jm
    have many := cmin g ga
    have un := card_le_card (union_subset cs (csub g ga))
    have ov := card_union_add_card_inter C (G.neighborFinset g ∩ X)
    obtain ⟨x,hx⟩ := card_pos.mp
      (show 0 < (C ∩ (G.neighborFinset g ∩ X)).card by omega)
    obtain ⟨xx,xg⟩ := mem_inter.mp hx
    have jx : j ∈ G.neighborFinset x ∩ I := by
      rw [one x xx,← one y yc]
      exact mem_inter.mpr ⟨(G.mem_neighborFinset y j).mpr yj,ji⟩
    exact independent_neighbors G tf g x (mem_inter.mp xg).1 j
      ((G.mem_neighborFinset g j).mpr gj)
      ((G.mem_neighborFinset x j).mp (mem_inter.mp jx).1)
  · have c4 : C.card = 4 := by omega
    have ce := eq_of_subset_of_card_le cs (by omega)
    have many : 12 ≤ ∑ x ∈ C, degIn G I x := by
      have scw : wt G C = wt G S := congrArg (wt G) ce
      omega
    refine finish ?_ many
    intro g ga j jm gj
    obtain ⟨_,x,hx,xj⟩ := mem_filter.mp jm
    have t : C.card ≤ (G.neighborFinset g ∩ X).card := minh g ga
    have ge := eq_of_subset_of_card_le (csub g ga) (by omega)
    have xg : x ∈ G.neighborFinset g ∩ X := by rw [ge]; exact cs hx
    exact independent_neighbors G tf g x (mem_inter.mp xg).1 j
      ((G.mem_neighborFinset g j).mpr gj) xj

/-- The extra cut weight contributed by a member of the ten-set. -/
abbrev profit (H : Block) (j : V) := G.degree j - 2*degIn G H j
abbrev charge (H : Block) (j : V) := 7 - 2*degIn G H j

lemma weightBudget {H I X : Block} (cap : cutCap G)
    (hi : stable G H) (ii : stable G I)
    (sub : I ⊆ Hᶜ) (ex : X = Hᶜ \ I)
    (ic : I.card = 10) (hh : wt G H = 63)
    (a r : ℕ) (ma : G.edgeFinset.card = 97+a)
    (slack : wt G I + 26 + r = G.edgeFinset.card)
    (i) (im : i ∈ I) (nx : G.neighborFinset i = X) (di : G.degree i = 8)
    (seven : ∀ j ∈ I.erase i, G.degree j ≤ 7) :
    (∑ j ∈ I.erase i, charge G H j) ≤ r ∧
    (∑ x ∈ X, ∑ j ∈ G.neighborFinset x ∩ I.erase i, charge G H j) ≤ (3+a)*r := by
  let J := I.erase i
  have zz : degIn G H i = 0 := by
    unfold degIn
    rw [nx,disjoint_iff_inter_eq_empty.mp (noCross sub ex).2.1.symm,card_empty]
  have z : profit G H i = 8 := by simp [profit,zz,di]
  have bud : (∑ j ∈ J, profit G H j) ≤ a := by
    have e := transfer_pos G cap H I hi ii (noCross sub ex).1
    change wt G H + 26 + (∑ j ∈ I, profit G H j) ≤ G.edgeFinset.card at e
    rw [← sum_erase_add _ _ im,z,hh,ma] at e
    unfold J
    omega
  have sw : (∑ j ∈ J, charge G H j) ≤ r := by
    have term (j) (hj : j ∈ J) :
        charge G H j + G.degree j ≤ 7 + profit G H j := by
      have u := seven j hj
      unfold charge profit
      omega
    have y := sum_le_sum term
    have c : J.card = 9 := by unfold J; rw [card_erase_of_mem im,ic]
    have t : wt G J + G.degree i = wt G I := sum_erase_add _ _ im
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,c] at y
    unfold wt at t slack
    omega
  refine ⟨sw,?_⟩
  rw [exchange]
  have fee (j) (hj : j ∈ J) :
      degIn G X j * charge G H j ≤ (3+a) * charge G H j := by
    by_cases zero : charge G H j = 0
    · simp [zero]
    apply Nat.mul_le_mul_right
    have q := (single_le_sum (f:=profit G H) (fun _ _ => Nat.zero_le _) hj).trans bud
    have p := parts G sub ex j
    rw [apart G I ii (mem_of_mem_erase hj),add_zero] at p
    unfold charge at zero
    unfold profit at q
    omega
  exact (sum_le_sum fee).trans (by rw [← mul_sum]; exact Nat.mul_le_mul_left _ sw)

lemma weightLine {H I X : Block}
    (tf : G.CliqueFree 3) (cap : cutCap G)
    (ii : stable G I) (sub : I ⊆ Hᶜ) (ex : X = Hᶜ \ I)
    (hc : H.card = 7) (xc : X.card = 8) (eight : ∀ x ∈ X, G.degree x ≤ 8)
    (total : wt G I + wt G X + 63 = 2*G.edgeFinset.card)
    (bot : 97 ≤ G.edgeFinset.card)
    (r : ℕ) (slack : wt G I + 26 + r = G.edgeFinset.card)
    (i) (im : i ∈ I) (nx : G.neighborFinset i = X)
    (sw : (∑ j ∈ I.erase i, charge G H j) ≤ r)
    (x) (hx : x ∈ X) :
    let b := ∑ j ∈ G.neighborFinset x ∩ I.erase i, charge G H j
    3*degIn G H x + 3*G.degree x ≤ 33+b ∧
    (r ≤ 2 → 3*degIn G H x + G.degree x ≤ 17+b) := by
  let R := G.neighborFinset x ∩ I.erase i
  let b := ∑ j ∈ R, charge G H j
  have ub : b ≤ r := (sum_le_sum_of_subset
    (show R ⊆ I.erase i from inter_subset_right)).trans sw
  have qmin : 2 ≤ degIn G I x := by
    have d := lower G X {x} xc eight (singleton_subset_iff.mpr hx)
    have n : x ∉ I := fun xi => disjoint_left.mp (noCross sub ex).2.2 xi hx
    have e := transfer G cap I {x} ii
      (by simp [stable]) (disjoint_singleton_right.mpr n)
    simp only [wt,card_singleton,sum_singleton] at d e
    unfold wt at total
    omega
  have ri : R.card + 1 = degIn G I x := by
    have a : i ∈ G.neighborFinset x ∩ I := by
      have xi : x ∈ G.neighborFinset i := by rw [nx]; exact hx
      exact mem_inter.mpr ⟨(G.mem_neighborFinset x i).mpr
        ((G.mem_neighborFinset i x).mp xi).symm,im⟩
    have e : R = (G.neighborFinset x ∩ I).erase i := by
      ext z
      simp only [R,mem_inter,mem_erase]
      tauto
    rw [e]
    exact card_erase_add_one a
  have fee (n : ℕ) (hn : 7+n ≤ 2*degIn G H x) : R.card*n ≤ b := by
    have bound (j) (hj : j ∈ R) : n ≤ charge G H j := by
      have e := opposite_count G tf H ((G.mem_neighborFinset x j).mp (mem_inter.mp hj).1)
      unfold charge
      omega
    have le := sum_le_sum bound
    rw [sum_const,smul_eq_mul] at le
    exact le
  have e := common_full G nx sub ex x hx tf
  have d := eight x hx
  have up := upper G X X eight (fun _ h => h)
  have pl : degIn G H x ≤ 5 := by
    by_contra! h
    have f := fee 5 (by omega)
    omega
  change 3*degIn G H x + 3*G.degree x ≤ 33+b ∧
    (r ≤ 2 → 3*degIn G H x + G.degree x ≤ 17+b)
  by_cases p : degIn G H x ≤ 3
  · constructor <;> omega
  by_cases p' : degIn G H x = 4
  · have f := fee 1 (by omega)
    constructor <;> omega
  · have f := fee 3 (by omega)
    constructor <;> omega

lemma weightContradiction {H I X : Block}
    (tf : G.CliqueFree 3) (cap : cutCap G)
    (hi : stable G H) (ii : stable G I)
    (sub : I ⊆ Hᶜ) (ex : X = Hᶜ \ I)
    (hc : H.card = 7) (ic : I.card = 10) (xc : X.card = 8)
    (eight : ∀ x ∈ X, G.degree x ≤ 8) (hh : wt G H = 63)
    (total : wt G I + wt G X + 63 = 2*G.edgeFinset.card)
    (bal : wt G I + 2 * (∑ x ∈ X, degIn G H x) =
      (∑ x ∈ X, degIn G H x) + (∑ j ∈ I, degIn G X j) + 63)
    (bot : 97 ≤ G.edgeFinset.card) (top : G.edgeFinset.card ≤ 99)
    (i) (im : i ∈ I) (nx : G.neighborFinset i = X) (di : G.degree i = 8)
    (seven : ∀ j ∈ I.erase i, G.degree j ≤ 7) : False := by
  let a := G.edgeFinset.card - 97
  let r := G.edgeFinset.card - (wt G I + 26)
  have ib : wt G I + 26 ≤ G.edgeFinset.card := independent_cap G cap I ii
  have ma : G.edgeFinset.card = 97+a := by unfold a; omega
  have slack : wt G I + 26 + r = G.edgeFinset.card := by unfold r; omega
  have atMost : a=0 ∨ a=1 ∨ a=2 := by omega
  have eqX : wt G X = (∑ x ∈ X, degIn G H x) + (∑ j ∈ I, degIn G X j) := by
    have e : (∑ j ∈ I, degIn G X j) = ∑ x ∈ X, degIn G I x := sum_flip G I X
    rw [e,← sum_add_distrib]
    exact sum_congr rfl fun x hx => common_full G nx sub ex x hx tf
  have pe : (∑ x ∈ X, degIn G H x) = 26+r := by omega
  obtain ⟨sw,budget⟩ := weightBudget G cap hi ii sub ex ic hh a r ma slack i im nx di seven
  have row := weightLine G tf cap ii sub ex hc xc eight total bot r slack i im nx sw
  have WX : wt G X = (∑ x ∈ X, G.degree x) := rfl
  have r2 : r ≤ 2 := by
    have t := sum_le_sum (s:=X) fun x hx => (row x hx).1
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,pe,sum_const,smul_eq_mul,xc] at t
    rw [← WX] at t
    rcases atMost with k | k | k <;> rw [k] at budget <;> norm_num at budget <;> omega
  have t := sum_le_sum (s:=X) fun x hx => (row x hx).2 r2
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,pe,sum_const,smul_eq_mul,xc] at t
  rw [← WX] at t
  rcases atMost with k | k | k <;> rw [k] at budget <;> norm_num at budget <;> omega

/-- An independent exterior ten-set avoids every degree-eight vertex. -/
lemma sevenSet {H I X : Block} (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (bot : 97 ≤ G.edgeFinset.card) (top : G.edgeFinset.card ≤ 99)
    (cap : cutCap G) (hi : stable G H) (ii : stable G I)
    (sub : I ⊆ Hᶜ) (ex : X = Hᶜ \ I)
    (hc : H.card = 7) (ic : I.card = 10) (xc : X.card = 8)
    (nine : ∀ h ∈ H, G.degree h = 9)
    (eight : ∀ x ∈ X, G.degree x ≤ 8) (low : ∀ i ∈ I, G.degree i ≤ 8)
    (hh : wt G H = 63) (total : wt G I + wt G X + 63 = 2*G.edgeFinset.card)
    (bal : wt G I + 2 * (∑ x ∈ X, degIn G H x) =
      (∑ x ∈ X, degIn G H x) + (∑ j ∈ I, degIn G X j) + 63)
    (lim : ∀ i, G.degree i = 8 → wt G (G.neighborFinset i) + 33 ≤ G.edgeFinset.card) :
    ∀ i ∈ I, G.degree i ≤ 7 := by
  have eq (i) (im : i ∈ I) (di : G.degree i = 8) : G.neighborFinset i = X :=
    eight_neighborhood G tf sat bot top cap hi ii sub ex ic xc nine eight hh total i im di (lim i di)
  have pr (i) (im : i ∈ I) (di : G.degree i = 8) : profit G H i = 8 := by
    have z : degIn G H i = 0 := by
      unfold degIn
      rw [eq i im di,disjoint_iff_inter_eq_empty.mp (noCross sub ex).2.1.symm,card_empty]
    simp [profit,di,z]
  intro i im
  by_contra! h
  have di : G.degree i = 8 := le_antisymm (low i im) h
  refine weightContradiction G tf cap hi ii sub ex hc ic xc eight hh total bal bot top
    i im (eq i im di) di ?_
  intro j hj
  by_contra! h'
  have jm := mem_of_mem_erase hj
  have dj : G.degree j = 8 := le_antisymm (low j jm) h'
  have e := transfer_pos G cap H I hi ii (noCross sub ex).1
  change wt G H + 26 + (∑ j ∈ I, profit G H j) ≤ G.edgeFinset.card at e
  rw [hh,← sum_erase_add _ _ im,pr i im di,← sum_erase_add _ _ hj,pr j jm dj] at e
  omega

/- Counting common neighbors on opposite sides of the partition. -/

abbrev entry (x y : V) : ℕ := if G.Adj x y then 1 else 0
abbrev overlap (A : Block) (x y : V) := ∑ z ∈ A, entry G x z * entry G y z

lemma entry_symm (x y) : entry G x y = entry G y x := by
  simp only [entry,adj_comm G x y]

lemma entry_sum (A : Block) (x) : (∑ y ∈ A, entry G x y) = degIn G A x := by
  have e : A.filter (fun y => G.Adj x y) = G.neighborFinset x ∩ A := by
    ext y
    simp [and_comm]
  unfold degIn entry
  rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one]

lemma overlap_eq (A : Block) (x y) :
    overlap G A x y = degIn G (G.neighborFinset x ∩ A) y := by
  have e : A.filter (fun z => G.Adj x z) = G.neighborFinset x ∩ A := by
    ext z
    simp [and_comm]
  rw [← entry_sum,← e,sum_filter]
  exact sum_congr rfl fun z _ => by
    by_cases h : G.Adj x z <;> simp [entry,h]

lemma overlap_diag (A : Block) (x) : overlap G A x x = degIn G A x := by
  rw [← entry_sum]
  exact sum_congr rfl fun z _ => by
    by_cases h : G.Adj x z <;> simp [entry,h]

lemma firstMoment (A B : Block) :
    (∑ i ∈ A, ∑ j ∈ A, overlap G B i j) = ∑ y ∈ B, (degIn G A y)^2 := by
  have e : (∑ i ∈ A, ∑ j ∈ A, overlap G B i j) =
      ∑ u ∈ A ×ˢ A, ∑ y ∈ B, entry G u.1 y * entry G u.2 y := by
    exact (sum_product' A A (fun i j => overlap G B i j)).symm
  rw [e,sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_product,← entry_sum,pow_two,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [entry_symm G i y,entry_symm G j y]

lemma secondMoment (A B : Block) :
    (∑ i ∈ A, ∑ j ∈ A, (overlap G B i j)^2) =
      ∑ y ∈ B, ∑ z ∈ B, (overlap G A y z)^2 := by
  have e (U W : Block) :
      (∑ i ∈ U, ∑ j ∈ U, (overlap G W i j)^2) =
      ∑ p ∈ U ×ˢ U, ∑ q ∈ W ×ˢ W,
        (entry G p.1 q.1 * entry G p.2 q.1) * (entry G p.1 q.2 * entry G p.2 q.2) := by
    rw [← sum_product' U U (fun i j => (overlap G W i j)^2)]
    refine sum_congr rfl fun p _ => ?_
    unfold overlap
    rw [pow_two,sum_mul,sum_product]
    exact sum_congr rfl fun u _ => by rw [mul_sum]
  rw [e A B,e B A,sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  rw [entry_symm G p.1 q.1,entry_symm G p.2 q.1,
      entry_symm G p.1 q.2,entry_symm G p.2 q.2]
  ac_rfl

lemma natBound (d k : ℕ) (hd : d ≤ 7) (hk : k ≤ d) :
    4*d + k^2 ≤ 4*(d-2*k) + 11*k := by
  have t : ∀ a b : Fin 8, b.val ≤ a.val →
      4*a.val + b.val^2 ≤ 4*(a.val-2*b.val) + 11*b.val := by decide
  exact t ⟨d,by omega⟩ ⟨k,by omega⟩ hk

lemma diagBound (d : ℕ) (hd : d ≤ 7) :
    4*d + d^2 + d*(7-d) ≤ 4*(d-2*d) + 11*d := by
  have t : ∀ a : Fin 8, 4*a.val + a.val^2 + a.val*(7-a.val) ≤
      4*(a.val-2*a.val) + 11*a.val := by decide
  exact t ⟨d,by omega⟩

lemma oneMoment (tf : G.CliqueFree 3) (cap : cutCap G)
    (I : Block) (ii : stable G I) (seven : ∀ j ∈ I, G.degree j ≤ 7)
    (r : ℕ) (slack : wt G I + 26 + r = G.edgeFinset.card)
    (i) (im : i ∈ I) :
    4*wt G (G.neighborFinset i ∩ Iᶜ) +
      (∑ j ∈ I, (overlap G Iᶜ i j)^2) + G.degree i * (7-G.degree i) ≤
      4*r + 11*∑ j ∈ I, overlap G Iᶜ i j := by
  have ss := all_outside G I ii i im
  have ne : G.neighborFinset i ∩ Iᶜ = G.neighborFinset i := inter_eq_left.mpr ss
  have e (j) : overlap G Iᶜ i j = degIn G (G.neighborFinset i) j := by
    rw [overlap_eq,ne]
  have term (j) (jm : j ∈ I) :
      4*G.degree j + (overlap G Iᶜ i j)^2 +
        (if i = j then G.degree i*(7-G.degree i) else 0) ≤
      4*(G.degree j - 2*degIn G (G.neighborFinset i) j) +
        11*overlap G Iᶜ i j := by
    rw [← e]
    by_cases h : i = j
    · subst j
      have z : overlap G Iᶜ i i = G.degree i := by
        rw [overlap_diag]
        unfold degIn
        rw [ne,card_neighborFinset_eq_degree]
      rw [if_pos rfl,z]
      exact diagBound _ (seven i im)
    · rw [if_neg h,add_zero]
      apply natBound _ _ (seven j jm)
      rw [e]
      have p := part G (G.neighborFinset i) j
      omega
  have dd : (∑ j ∈ I, if i = j then G.degree i*(7-G.degree i) else 0) =
      G.degree i*(7-G.degree i) := by simp [im]
  have t := sum_le_sum term
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← mul_sum,dd] at t
  have dis : Disjoint (G.neighborFinset i) I :=
    disjoint_left.mpr fun _ h => mem_compl.mp (ss h)
  have bd := transfer_pos G cap _ I (independent_neighbors G tf i) ii dis
  rw [ne]
  unfold wt at slack bd ⊢
  omega

/-- A bound on the number of ordered rectangles across the partition I, Iᶜ.
Repeated rows and columns are allowed. -/
theorem rectangles (tf : G.CliqueFree 3) (cap : cutCap G)
    (I : Block) (ii : stable G I) (ic : I.card = 10)
    (seven : ∀ j ∈ I, G.degree j ≤ 7)
    (r : ℕ) (slack : wt G I + 26 + r = G.edgeFinset.card) :
    4*(∑ y ∈ Iᶜ, degIn G I y * G.degree y) +
      (∑ y ∈ Iᶜ, ∑ z ∈ Iᶜ, (overlap G I y z)^2) +
      (∑ i ∈ I, G.degree i * (7-G.degree i)) ≤
      40*r + 11*∑ y ∈ Iᶜ, (degIn G I y)^2 := by
  have e : (∑ i ∈ I, wt G (G.neighborFinset i ∩ Iᶜ)) =
      ∑ y ∈ Iᶜ, degIn G I y * G.degree y := exchange G I Iᶜ (fun y => G.degree y)
  have h := sum_le_sum (oneMoment G tf cap I ii seven r slack)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,e,
    secondMoment,sum_const,smul_eq_mul,ic,← mul_sum,firstMoment] at h
  omega

/-- Consequences of the assumptions of the independent ten-set case.
The estimate on each degree removes the 99-edge possibility.
The remaining six choices of edge count and cut slack are explicit. -/
theorem sixCases :
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 9) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 10 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8) →
    (∀ x, (G.degree x = 9 → (∑ y ∈ G.neighborFinset x, G.degree y) + 31 ≤ G.edgeFinset.card) ∧
      (G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) + 33 ≤ G.edgeFinset.card)) →
    let H := univ.filter fun z => G.degree z = 9
    H.card = 7 →
    ∀ I ⊆ Hᶜ, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card = 10 →
    let X := Hᶜ \ I
    let P := ∑ x ∈ X, (G.neighborFinset x ∩ H).card
    let Q := ∑ x ∈ I, (G.neighborFinset x ∩ X).card
    X.card = 8 → 44 ≤ P + Q →
    (∑ x ∈ I, G.degree x) + 2 * P = P + Q + 63 →
    2 * G.edgeFinset.card ≤ (∑ x ∈ I, G.degree x) + 127 →
    let r := G.edgeFinset.card - ((∑ x ∈ I, G.degree x) + 26)
    (∀ i ∈ I, G.degree i ≤ 7) ∧
      ((G.edgeFinset.card = 97 ∧ 1 ≤ r ∧ r ≤ 4) ∨
       (G.edgeFinset.card = 98 ∧ 2 ≤ r ∧ r ≤ 3)) := by
  intro G inst tf sat bot top degree ind cap sep lim H hc I sub ii ic X P Q xc big bal minD r
  change H.card = 7 at hc
  change I.card = 10 at ic
  change X.card = 8 at xc
  have nine (h) (hh : h ∈ H) : G.degree h = 9 := (mem_filter.mp hh).2
  have hi : stable G H := by
    intro x hx y hy adj
    have le := sep x y adj (nine x hx)
    rw [nine y hy] at le
    omega
  have low (x) (hx : x ∈ Hᶜ) : G.degree x ≤ 8 := by
    have ne : G.degree x ≠ 9 := fun h =>
      mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    have le := (degree x).2
    omega
  have hh : wt G H = 63 := by
    unfold wt
    rw [sum_congr rfl nine,sum_const,smul_eq_mul,hc]
  have total : wt G I + wt G X + 63 = 2*G.edgeFinset.card := by
    have a : wt G X + wt G I = wt G Hᶜ := sum_sdiff sub
    have b : wt G H + wt G Hᶜ = 2*G.edgeFinset.card := by
      unfold wt
      rw [sum_add_sum_compl,sum_degrees_eq_twice_card_edges]
    omega
  have seven := sevenSet G tf sat bot top cap hi ii sub (X:=X) rfl hc ic xc
    nine (fun x hx => low x (mem_sdiff.mp hx).1) (fun i h => low i (sub h)) hh total
    bal (fun i => (lim i).2)
  refine ⟨seven,?_⟩
  have d := sum_le_sum seven
  rw [sum_const,smul_eq_mul,ic] at d
  change 2*G.edgeFinset.card ≤ (∑ x ∈ I, G.degree x) + 127 at minD
  have num (m D : ℕ) (u : 97 ≤ m) (v : m ≤ 99) (a : 2*m ≤ D+127) (b : D ≤ 70) :
      let t := m - (D+26)
      (m=97 ∧ 1 ≤ t ∧ t ≤ 4) ∨ (m=98 ∧ 2 ≤ t ∧ t ≤ 3) := by
    dsimp only
    omega
  exact num G.edgeFinset.card _ bot top minD d

end TenSet

/- Bounds on the three types of common-neighbor counts. -/
namespace TenSet

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/- Adjacent vertices have no common neighbors. The graph sparsity
reduces the number of slots in the second moment estimate. -/

lemma zeroOver (tf : G.CliqueFree 3) {x y} (e : G.Adj x y) (I : Block) :
    overlap G I x y = 0 := by
  apply sum_eq_zero
  intro z _
  have o := disjoint_left.mp (opposite G tf e)
  by_cases a : G.Adj x z
  · have b : ¬ G.Adj y z := fun h =>
      o ((mem_neighborFinset G x z).mpr a) ((mem_neighborFinset G y z).mpr h)
    simp [entry,b]
  · simp [entry,a]

lemma mixedMoment (A B I : Block) :
    (∑ x ∈ A, ∑ y ∈ B, overlap G I x y) =
      ∑ i ∈ I, degIn G A i * degIn G B i := by
  have e : (∑ x ∈ A, ∑ y ∈ B, overlap G I x y) =
      ∑ u ∈ A ×ˢ B, ∑ i ∈ I, entry G u.1 i * entry G u.2 i :=
    (sum_product' A B (fun x y => overlap G I x y)).symm
  rw [e,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_product,← entry_sum,← entry_sum,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by rw [entry_symm G i x,entry_symm G i y]

abbrev sqOff (I : Block) (x y : V) : ℕ :=
  if x = y then 0 else (overlap G I x y)^2

abbrev slots (I A B : Block) := ∑ x ∈ A, ∑ y ∈ B, sqOff G I x y

lemma secant (u v : ℕ) : (2*u+1)*v ≤ v^2 + u*(u+1) := by
  have e : (0 : ℤ) ≤ ((v : ℤ) - u) * ((v : ℤ) - u - 1) := by
    by_cases h : v ≤ u
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  zify
  nlinarith

lemma oneSlot (tf : G.CliqueFree 3) (I : Block) (x y : V) (u : ℕ) :
    (2*u+1)*overlap G I x y + u*(u+1)*entry G x y +
        (if x = y then u*(u+1) else 0) ≤
      sqOff G I x y + u*(u+1) +
        (if x = y then (2*u+1)*degIn G I x else 0) := by
  by_cases eq : x = y
  · subst y
    simp [entry,sqOff,overlap_diag,add_comm]
  simp only [sqOff,if_neg eq,add_zero]
  by_cases e : G.Adj x y
  · simp [zeroOver G tf e I,entry,e]
  simpa only [entry,if_neg e,mul_zero,add_zero] using secant u (overlap G I x y)

lemma mixedSlots (tf : G.CliqueFree 3) (I A B : Block)
    (dis : Disjoint A B) (u : ℕ) :
    (2*u+1)*(∑ i ∈ I, degIn G A i * degIn G B i) +
        u*(u+1)*(∑ x ∈ A, degIn G B x) ≤
      slots G I A B + A.card * B.card * (u*(u+1)) := by
  have h (x) (hx : x ∈ A) :
      (2*u+1)*(∑ y ∈ B, overlap G I x y) + u*(u+1)*degIn G B x ≤
        (∑ y ∈ B, sqOff G I x y) + B.card * (u*(u+1)) := by
    have e := sum_le_sum (s:=B) (fun y _ => oneSlot G tf I x y u)
    have n : x ∉ B := disjoint_left.mp dis hx
    simp only [sum_add_distrib,sum_const,smul_eq_mul] at e
    rw [← mul_sum,← mul_sum,entry_sum] at e
    simpa [n] using e
  have t := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,mixedMoment,sum_const,
      smul_eq_mul,← mul_assoc] at t
  exact t

lemma selfSlots (tf : G.CliqueFree 3) (I A : Block) (u : ℕ) :
    (2*u+1)*(∑ i ∈ I, degIn G A i * (degIn G A i - 1)) +
        u*(u+1)*(∑ x ∈ A, degIn G A x) + A.card * (u*(u+1)) ≤
      slots G I A A + A.card * A.card * (u*(u+1)) := by
  have h (x) (hx : x ∈ A) :
      (2*u+1)*(∑ y ∈ A, overlap G I x y) + u*(u+1)*degIn G A x + u*(u+1) ≤
        (∑ y ∈ A, sqOff G I x y) + A.card * (u*(u+1)) + (2*u+1)*degIn G I x := by
    have e := sum_le_sum (s:=A) (fun y _ => oneSlot G tf I x y u)
    simp only [sum_add_distrib,sum_const,smul_eq_mul] at e
    rw [← mul_sum,← mul_sum,entry_sum] at e
    simpa [hx] using e
  have e (i) : degIn G A i * degIn G A i =
      degIn G A i * (degIn G A i - 1) + degIn G A i := by
    generalize degIn G A i = k
    cases k <;> simp [mul_add]
  have z : (∑ i ∈ I, degIn G A i) = ∑ x ∈ A, degIn G I x := sum_flip G I A
  have t := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
      ← mul_sum,← mul_sum,mixedMoment,sum_congr rfl (fun i (_ : i ∈ I) => e i),
      sum_add_distrib,z,mul_add,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      ← mul_sum] at t
  rw [mul_assoc A.card A.card]
  unfold slots
  omega

lemma sumSqOff (A I : Block) :
    (∑ x ∈ A, ∑ y ∈ A, (overlap G I x y)^2) =
      slots G I A A + ∑ x ∈ A, (degIn G I x)^2 := by
  unfold slots
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have e (y) : (overlap G I x y)^2 = sqOff G I x y +
      (if x = y then (degIn G I x)^2 else 0) := by
    by_cases h : x = y
    · subst y
      simp [sqOff,overlap_diag]
    simp [sqOff,h]
  rw [sum_congr rfl (fun y _ => e y),sum_add_distrib]
  simp [hx]

lemma slotSplit (H X I : Block) (hx : Disjoint H X) :
    slots G I (H ∪ X) (H ∪ X) =
    slots G I H H + 2 * slots G I H X + slots G I X X := by
  have e : slots G I X H = slots G I H X := by
    unfold slots
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have sym : overlap G I y x = overlap G I x y :=
      sum_congr rfl fun z _ => mul_comm _ _
    simp only [sqOff,eq_comm (a:=y) (b:=x),sym]
  unfold slots at *
  simp only [sum_union hx,sum_add_distrib]
  omega

lemma cover (H I X : Block) (sub : I ⊆ Hᶜ) (ex : X = Hᶜ \ I) :
    Iᶜ = H ∪ X := by
  subst X
  ext x
  simp only [mem_compl,mem_union,mem_sdiff]
  have h : x ∈ I → x ∉ H := fun k => mem_compl.mp (sub k)
  tauto

lemma tripleBound (tf : G.CliqueFree 3) (cap : cutCap G)
    {H I X : Block} (sub : I ⊆ Hᶜ) (ex : X = Hᶜ \ I)
    (ii : stable G I) (ic : I.card = 10) (seven : ∀ j ∈ I, G.degree j ≤ 7)
    (r : ℕ) (slack : wt G I + 26 + r = G.edgeFinset.card) :
    4*((∑ h ∈ H, degIn G I h * G.degree h) + (∑ x ∈ X, degIn G I x * G.degree x)) +
      (∑ i ∈ I, G.degree i * (7-G.degree i)) +
      slots G I H H + 2 * slots G I H X + slots G I X X ≤
      40*r + 10*((∑ h ∈ H, (degIn G I h)^2) + (∑ x ∈ X, (degIn G I x)^2)) := by
  have dj := (noCross sub ex).2.1
  have t := rectangles G tf cap I ii ic seven r slack
  rw [sumSqOff,cover H I X sub ex,slotSplit G H X I dj,
    sum_union dj,sum_union dj] at t
  omega

end TenSet

/- Gains from moving vertices between the two sides of a cut. -/

namespace TenSet

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev afterOne (A : Block) (x : V) := G.degree x + 2 - 2*degIn G A x

lemma gainSingle (cap : cutCap G) {A : Block} (ai : stable G A)
    {r : ℕ} (sl : wt G A + 26 + r = G.edgeFinset.card)
    (x : V) (out : x ∉ A) : profit G A x ≤ r := by
  have si : stable G {x} := by simp [stable]
  have z := transfer_pos G cap A {x} ai si (by simp [out])
  rw [sum_singleton] at z
  unfold profit
  omega

lemma gainEdge (cap : cutCap G) {A : Block} (ai : stable G A)
    {r : ℕ} (sl : wt G A + 26 + r = G.edgeFinset.card)
    {x y : V} (xo : x ∉ A) (yo : y ∉ A) (ne : x ≠ y)
    (bad : r < profit G A x + profit G A y) : G.Adj x y := by
  by_contra no
  have si : stable G {x,y} := by
    intro u hu v hv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact G.loopless.irrefl _
    · exact no
    · exact fun h => no h.symm
    · exact G.loopless.irrefl _
  have z := transfer_pos G cap A {x,y} ai si (by simp [xo,yo])
  rw [sum_pair ne] at z
  unfold profit at bad
  omega

lemma gainTop (tf : G.CliqueFree 3) (cap : cutCap G) {A : Block} (ai : stable G A)
    {r : ℕ} (sl : wt G A + 26 + r = G.edgeFinset.card) :
    (∑ x ∈ Aᶜ, if r < 2*profit G A x then 1 else 0) ≤ 2 := by
  let W := Aᶜ.filter fun x => r < 2*profit G A x
  have cl (x) (hx : x ∈ W) (y) (hy : y ∈ W) (ne : x ≠ y) : G.Adj x y := by
    obtain ⟨ox,bx⟩ := mem_filter.mp hx
    obtain ⟨oy,by'⟩ := mem_filter.mp hy
    exact gainEdge G cap ai sl (mem_compl.mp ox) (mem_compl.mp oy) ne (by omega)
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  change W.card ≤ 2
  by_contra! h
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := Finset.two_lt_card_iff.mp h
  exact independent_neighbors G tf x y ((G.mem_neighborFinset x y).mpr (cl x hx y hy xy))
    z ((G.mem_neighborFinset x z).mpr (cl x hx z hz xz)) (cl y hy z hz yz)

lemma gainNbr (tf : G.CliqueFree 3) (cap : cutCap G) {A : Block} (ai : stable G A)
    {r : ℕ} (sl : wt G A + 26 + r = G.edgeFinset.card)
    (v) : (∑ x ∈ G.neighborFinset v ∩ Aᶜ, profit G A x) ≤ r := by
  have e := transfer_pos G cap A (G.neighborFinset v ∩ Aᶜ) ai
    (fun x hx y hy => independent_neighbors G tf v x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)
    (disjoint_left.mpr fun _ h k => mem_compl.mp (mem_inter.mp k).2 h)
  unfold profit
  omega

lemma gainAll (tf : G.CliqueFree 3) (cap : cutCap G) {A : Block} (ai : stable G A)
    {r : ℕ} (sl : wt G A + 26 + r = G.edgeFinset.card)
    (W : Block) :
    (∑ x ∈ Aᶜ, degIn G W x * profit G A x) ≤ W.card * r := by
  have e := sum_le_sum (s:=W) (fun v _ => gainNbr G tf cap ai sl v)
  rw [exchange,sum_const,smul_eq_mul] at e
  exact e

lemma gainShift (tf : G.CliqueFree 3) (cap : cutCap G) {A : Block} (ai : stable G A)
    {r : ℕ} (sl : wt G A + 26 + r = G.edgeFinset.card)
    (v) (hv : v ∈ A) :
    (∑ x ∈ G.neighborFinset v ∩ Aᶜ, afterOne G A x) ≤ r + G.degree v := by
  have d : Disjoint A (G.neighborFinset v) :=
    disjoint_left.mpr fun x hx hy => ai v hv x hx ((G.mem_neighborFinset v x).mp hy)
  have z := shift_independent G A ai cap {v} (G.neighborFinset v)
    (singleton_subset_iff.mpr hv) d (independent_neighbors G tf v)
  have eq (x) (hx : x ∈ G.neighborFinset v) :
      G.degree x + 2*(G.neighborFinset x ∩ {v}).card - 2*(G.neighborFinset x ∩ A).card =
      afterOne G A x := by
    have ax := (G.mem_neighborFinset x v).mpr ((G.mem_neighborFinset v x).mp hx).symm
    rw [inter_eq_right.mpr (singleton_subset_iff.mpr ax),card_singleton,mul_one]
  rw [sum_congr rfl eq,sum_singleton] at z
  rw [inter_eq_left.mpr (all_outside G A ai v hv)]
  rw [← sl,add_assoc (wt G A + 26) r] at z
  exact Nat.le_of_add_le_add_left z

lemma gainTotal (tf : G.CliqueFree 3) (cap : cutCap G) {A : Block} (ai : stable G A)
    {r : ℕ} (sl : wt G A + 26 + r = G.edgeFinset.card) :
    (∑ x ∈ Aᶜ, degIn G A x * afterOne G A x) ≤ A.card * r + wt G A := by
  have e := sum_le_sum (gainShift G tf cap ai sl)
  rw [exchange,sum_add_distrib,sum_const,smul_eq_mul] at e
  exact e

lemma degInsert (W : Block) (x : V) (out : x ∉ W) (y : V) :
    degIn G (insert x W) y = entry G y x + degIn G W y := by
  rw [← entry_sum,← entry_sum,sum_insert out]

lemma gainAfter (cap : cutCap G) {A W : Block} (ai : stable G A) (wi : stable G W)
    (dj : Disjoint A W) {r : ℕ} (sl : wt G A + 26 + r = G.edgeFinset.card)
    {x} (out : x ∉ A) (xw : x ∉ W) :
    G.degree x + (∑ y ∈ W, (profit G A y - 2*entry G x y)) ≤
      r + 2*degIn G A x := by
  let T := W.filter fun y => 2*degIn G A y + 2*entry G x y ≤ G.degree y
  have ts : T ⊆ W := filter_subset _ _
  have xt : x ∉ T := fun h => xw (ts h)
  have ti : stable G T := fun _ h _ k => wi _ (ts h) _ (ts k)
  have ds : Disjoint A (insert x T) := by
    rw [disjoint_insert_right]
    exact ⟨out,dj.mono_right ts⟩
  have b := move_bound G A ai cap ∅ (insert x T) (empty_subset _) ds
  have e (y) (hy : y ∈ T) : degIn G (insert x T) y = entry G x y := by
    rw [degInsert G T x xt,apart G T ti hy,entry_symm,add_zero]
  have g : (∑ y ∈ W, (profit G A y - 2*entry G x y)) +
      (∑ y ∈ T, (2*degIn G A y + 2*entry G x y)) = ∑ y ∈ T, G.degree y := by
    unfold profit T
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> omega
  have i : (∑ y ∈ insert x T, degIn G (insert x T) y) = 2*degIn G T x := by
    rw [sum_insert xt,degInsert G T x xt,sum_congr rfl e,entry_sum]
    simp [entry,two_mul]
  simp only [inter_empty,card_empty,mul_zero,add_zero,sum_empty] at b
  change wt G A + 26 + (∑ y ∈ insert x T, G.degree y) ≤ G.edgeFinset.card +
    ∑ y ∈ insert x T, (2*degIn G A y + degIn G (insert x T) y) at b
  rw [sum_add_distrib,i,← mul_sum,sum_insert xt,sum_insert xt] at b
  rw [sum_add_distrib,← mul_sum,← mul_sum,entry_sum] at g
  omega

lemma gainPair (cap : cutCap G) {A : Block} (ai : stable G A)
    {r : ℕ} (sl : wt G A + 26 + r = G.edgeFinset.card)
    {x y} (xo : x ∉ A) (yo : y ∉ A) (ne : x ≠ y) :
    profit G A x + profit G A y ≤ r + 2 := by
  have e := gainAfter G (W:={y}) cap ai (by simp [stable]) (by simp [yo])
    sl xo (by simp [ne])
  rw [sum_singleton] at e
  have v := gainSingle G cap ai sl y yo
  have a : entry G x y ≤ 1 := by unfold entry; split <;> omega
  unfold profit at *
  omega

lemma gainBulk (cap : cutCap G) {A W : Block} (ai : stable G A) (wi : stable G W)
    (dj : Disjoint A W) {r : ℕ} (sl : wt G A + 26 + r = G.edgeFinset.card)
    {x} (out : x ∉ A) (xw : x ∉ W) :
    G.degree x + (∑ y ∈ W, (profit G A y - 2)) ≤ r + 2*degIn G A x := by
  apply le_trans _ (gainAfter G cap ai wi dj sl out xw)
  exact Nat.add_le_add_left (sum_le_sum fun y _ => by
    unfold entry
    split <;> omega) _

end TenSet

/- Parameters and constraints on vertex types in the six remaining cases. -/

namespace TenSet

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

variable (G : SimpleGraph V) [DecidableRel G.Adj]

structure Scene (H I X : Block) (m r : ℕ) : Prop where
  tf : G.CliqueFree 3
  sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z
  cap : cutCap G
  lim : ∀ x, (G.degree x = 9 → wt G (G.neighborFinset x) + 31 ≤ G.edgeFinset.card) ∧
    (G.degree x = 8 → wt G (G.neighborFinset x) + 33 ≤ G.edgeFinset.card)
  hi : stable G H
  ii : stable G I
  sub : I ⊆ Hᶜ
  ex : X = Hᶜ \ I
  hc : H.card = 7
  ic : I.card = 10
  xc : X.card = 8
  nine : ∀ h ∈ H, G.degree h = 9
  seven : ∀ i ∈ I, G.degree i ≤ 7
  eight : ∀ x ∈ X, G.degree x ≤ 8
  edges : G.edgeFinset.card = m
  choices : (m = 97 ∧ 1 ≤ r ∧ r ≤ 4) ∨ (m = 98 ∧ 2 ≤ r ∧ r ≤ 3)
  ih : wt G I + 26 + r = G.edgeFinset.card
  hh : wt G H = 63
  xh : wt G X = m + r - 37
  big : 44 ≤ (∑ x ∈ X, degIn G H x) + ∑ i ∈ I, degIn G X i
  bal : wt G I + 2 * (∑ x ∈ X, degIn G H x) =
    (∑ x ∈ X, degIn G H x) + (∑ i ∈ I, degIn G X i) + 63

lemma totalDebt {A : Block} {n : ℕ} (u : ∀ x ∈ A, G.degree x ≤ n) :
    (∑ x ∈ A, (n - G.degree x)) + wt G A = A.card*n := by
  unfold wt
  rw [← sum_add_distrib,sum_congr rfl (fun x hx => Nat.sub_add_cancel (u x hx)),
    sum_const,smul_eq_mul]

lemma pairDebt {A : Block} {n : ℕ} (u : ∀ x ∈ A, G.degree x ≤ n)
    {x y : V} (xm : x ∈ A) (ym : y ∈ A) (ne : x ≠ y) :
    n - G.degree x + (n - G.degree y) + wt G A ≤ A.card*n := by
  have t := totalDebt G u
  have j := sum_le_sum_of_subset (f:=fun a => n-G.degree a)
    (show ({x,y} : Block) ⊆ A from insert_subset xm (singleton_subset_iff.mpr ym))
  rw [sum_pair ne] at j
  omega

lemma subsetDebt {A B : Block} {n : ℕ} (u : ∀ x ∈ A, G.degree x ≤ n)
    (s : B ⊆ A) :
    B.card*n + wt G A ≤ A.card*n + wt G B := by
  have t := totalDebt G u
  have w := totalDebt G (A:=B) (fun x hx => u x (s hx))
  have j := sum_le_sum_of_subset (f:=fun a => n-G.degree a) s
  omega

namespace Scene

variable {G : SimpleGraph V} [DecidableRel G.Adj] {H I X : Block} {m r : ℕ}

lemma dis (C : Scene G H I X m r) : Disjoint H I ∧ Disjoint H X ∧ Disjoint I X := noCross C.sub C.ex

lemma splitI (C : Scene G H I X m r) : Iᶜ = H ∪ X := cover H I X C.sub C.ex

lemma splitH (C : Scene G H I X m r) : Hᶜ = I ∪ X := by
  rw [C.ex,union_comm,sdiff_union_of_subset C.sub]

lemma hSlack (C : Scene G H I X m r) : wt G H + 26 + (m-89) = G.edgeFinset.card := by
  rw [C.hh,C.edges]
  have z := C.choices
  omega

lemma iDebt (C : Scene G H I X m r) : (∑ i ∈ I, (7 - G.degree i)) = 96 + r - m := by
  have h := totalDebt G C.seven
  rw [C.ic] at h
  have a := C.ih
  rw [C.edges] at a
  omega

lemma xDebt (C : Scene G H I X m r) : (∑ x ∈ X, (8 - G.degree x)) = 101 - m - r := by
  have h := totalDebt G C.eight
  rw [C.xc,C.xh] at h
  have a := C.choices
  omega

lemma xFloor (C : Scene G H I X m r) (x) (hx : x ∈ X) : 8 ≤ G.degree x + (101 - m - r) := by
  have z := single_le_sum (f:=fun y => 8 - G.degree y) (fun y _ => Nat.zero_le _) hx
  rw [C.xDebt] at z
  omega

lemma iFloor (C : Scene G H I X m r) (i) (hi : i ∈ I) : 7 ≤ G.degree i + (96 + r - m) := by
  have z := single_le_sum (f:=fun y => 7 - G.degree y) (fun y _ => Nat.zero_le _) hi
  rw [C.iDebt] at z
  omega

lemma xProfit (C : Scene G H I X m r) (x) (hx : x ∈ X) : profit G I x ≤ r :=
  gainSingle G C.cap C.ii C.ih x (fun a => disjoint_left.mp C.dis.2.2 a hx)

lemma xOther (C : Scene G H I X m r) (x) (hx : x ∈ X) : profit G H x ≤ m-89 :=
  gainSingle G C.cap C.hi C.hSlack x (fun a => disjoint_left.mp C.dis.2.1 a hx)

lemma xTwo (C : Scene G H I X m r) (x) (hx : x ∈ X) : 2 ≤ degIn G I x := by
  have z := C.xProfit x hx
  unfold profit at z
  have u := C.xFloor x hx
  have a := C.choices
  omega

lemma xAll (C : Scene G H I X m r) (x) : G.degree x = degIn G H x + degIn G I x + degIn G X x :=
  parts G C.sub C.ex x

lemma iParts (C : Scene G H I X m r) (i) (hi : i ∈ I) : G.degree i = degIn G H i + degIn G X i := by
  have e := C.xAll i
  rwa [apart G I C.ii hi,add_zero] at e

lemma hParts (C : Scene G H I X m r) (h) (hh : h ∈ H) : 9 = degIn G I h + degIn G X h := by
  have e := C.xAll h
  rwa [C.nine h hh,apart G H C.hi hh,zero_add] at e

lemma iFull (C : Scene G H I X m r) (i) (hi : i ∈ I) (z : degIn G X i = 0) : G.neighborFinset i = H := by
  have sub : G.neighborFinset i ⊆ H := by
    intro x h
    by_contra no
    have xi := all_outside G I C.ii i hi h
    have xm : x ∈ X := by rw [C.ex]; exact mem_sdiff.mpr ⟨mem_compl.mpr no,mem_compl.mp xi⟩
    exact (Nat.ne_of_gt (card_pos.mpr ⟨x,mem_inter.mpr ⟨h,xm⟩⟩)) z
  refine Subset.antisymm sub ?_
  intro h hm
  by_contra no
  have ne : i ≠ h := fun e => mem_compl.mp (C.sub hi) (e ▸ hm)
  obtain ⟨y,iy,hy⟩ := C.sat i h ne (fun q => no ((G.mem_neighborFinset i h).mpr q))
  exact C.hi h hm y (sub ((G.mem_neighborFinset i y).mpr iy)) hy

lemma iSeven (C : Scene G H I X m r) (i) (hi : i ∈ I) (z : degIn G X i = 0) : degIn G H i = 7 := by
  unfold degIn
  rw [C.iFull i hi z,inter_self,C.hc]

lemma hMin (C : Scene G H I X m r) (h) (hh : h ∈ H) :
    1 ≤ degIn G X h ∧ (m = 98 → 3 ≤ degIn G X h) := by
  obtain ⟨pos,restr,sz⟩ := highRow G C.tf C.sat C.sub C.ex C.hi C.ii C.ic C.nine h hh
  refine ⟨pos,?_⟩
  intro me
  let W := G.neighborFinset h ∩ X
  have k : (∑ x ∈ W, degIn G I x) ≤ W.card * (W.card + 1) := by
    have e := sum_le_sum (s:=W) (fun x hx => (card_le_card (restr x hx)).trans_eq sz)
    rw [sum_const,smul_eq_mul] at e
    exact e
  have l := subsetDebt G C.eight (show W ⊆ X from inter_subset_right)
  rw [C.xc,C.xh] at l
  have t := rowBudget G C.tf C.cap C.ii C.dis.2.2 h
  have u := C.ih
  change wt G I + 26 + wt G W ≤ G.edgeFinset.card + 2 * ∑ x ∈ W, degIn G I x at t
  change 0 < W.card at pos
  change 3 ≤ W.card
  by_contra! no
  have a := C.choices
  have c : W.card = 1 ∨ W.card = 2 := by omega
  rcases c with c | c <;> rw [c] at k l <;> norm_num at k l <;> omega

lemma hMax (C : Scene G H I X m r) (h) (hh : h ∈ H) : degIn G X h + m ≤ 103 := by
  have u := (C.lim h).1 (C.nine h hh)
  rw [C.edges] at u
  have inj := all_outside G H C.hi h hh
  have e : wt G (G.neighborFinset h) =
      wt G (G.neighborFinset h ∩ X) + wt G (G.neighborFinset h ∩ I) := by
    have t : G.neighborFinset h =
        (G.neighborFinset h ∩ X) ∪ (G.neighborFinset h ∩ I) := by
      rw [← inter_union_distrib_left,union_comm,← C.splitH,inter_eq_left.mpr inj]
    exact (congrArg (wt G) t).trans
      (sum_union ((C.dis.2.2.symm).mono inter_subset_right inter_subset_right))
  have l := subsetDebt G C.eight (A:=X) (B:=G.neighborFinset h ∩ X) inter_subset_right
  have k := subsetDebt G C.seven (A:=I) (B:=G.neighborFinset h ∩ I) inter_subset_right
  have t := C.hParts h hh
  have a := C.ih
  rw [C.ic] at k
  rw [C.xc,C.xh] at l
  rw [C.edges] at a
  rw [e] at u
  unfold degIn at t ⊢
  omega

lemma xUpper (C : Scene G H I X m r) (x) (_hx : x ∈ X) (p : 0 < degIn G H x) :
    degIn G I x + m ≤ 104 := by
  obtain ⟨h,k⟩ := card_pos.mp p
  obtain ⟨xh,hh⟩ := mem_inter.mp k
  have a := C.hMax h hh
  have b := opposite_count G C.tf I ((G.mem_neighborFinset x h).mp xh)
  rw [C.ic] at b
  have e := C.hParts h hh
  omega

end Scene
end TenSet

/- A vertex outside both independent sets that misses one of them. -/

namespace TenSet

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev miss (A : Block) (x : V) : ℕ := if degIn G A x = 0 then 1 else 0
abbrev forced (A : Block) (k : ℕ) (x : V) : ℕ :=
  if 0 < degIn G A x ∧ k < profit G A x then 1 else 0

namespace Scene

variable {G : SimpleGraph V} [DecidableRel G.Adj] {H I X : Block} {m r : ℕ}

lemma xDebtPair (C : Scene G H I X m r) {z x} (hz : z ∈ X) (hx : x ∈ X) (ne : z ≠ x) :
    16 ≤ G.degree z + G.degree x + (101-m-r) := by
  have t := pairDebt G C.eight hz hx ne
  rw [C.xc,C.xh] at t
  omega

lemma zUnique (C : Scene G H I X m r) {z} (hz : z ∈ X) (nz : degIn G H z = 0) {x} (hx : x ∈ X) :
    degIn G H x = 0 ↔ z = x := by
  constructor
  · intro nx
    by_contra ne
    have d := C.xDebtPair hz hx ne
    have f := gainPair G C.cap C.hi C.hSlack
      (fun a => disjoint_left.mp C.dis.2.1 a hz)
      (fun a => disjoint_left.mp C.dis.2.1 a hx) ne
    unfold profit at f
    rw [nz,nx] at f
    have u := C.choices
    omega
  · exact fun e => e ▸ nz

lemma zSum (C : Scene G H I X m r) {z} (hz : z ∈ X) (nz : degIn G H z = 0) :
    (∑ x ∈ X, miss G H x) = 1 ∧
    (∑ x ∈ X, miss G H x * degIn G X x) = degIn G X z := by
  have e (x) (hx : x ∈ X) : miss G H x = if z=x then 1 else 0 := by
    unfold miss
    simp only [C.zUnique hz nz hx]
  have u (x) (hx : x ∈ X) :
      miss G H x * degIn G X x = if z=x then degIn G X x else 0 := by
    rw [e x hx]
    split <;> simp
  rw [sum_congr rfl e,sum_congr rfl u]
  simp [hz]

lemma zLimit (C : Scene G H I X m r) {z} (hz : z ∈ X) (nz : degIn G H z = 0)
    {x} (xo : x ∉ H) (ne : z ≠ x) :
    profit G H x ≤ m-89-G.degree z+2 := by
  have e := gainPair G C.cap C.hi C.hSlack
    (fun a => disjoint_left.mp C.dis.2.1 a hz) xo ne
  have t : profit G H z = G.degree z := by simp [profit,nz]
  rw [t] at e
  omega

lemma zForced (C : Scene G H I X m r) {z} (hz : z ∈ X) (nz : degIn G H z = 0) :
    (∑ x ∈ X, forced G H (m-89-G.degree z) x) ≤
      ∑ x ∈ X, miss G H x * degIn G X x := by
  rw [(C.zSum hz nz).2,← entry_sum]
  refine sum_le_sum fun x hx => ?_
  unfold forced
  split
  · rename_i h
    have ne : z ≠ x := fun e => (Nat.ne_of_gt h.1) ((C.zUnique hz nz hx).mpr e)
    have t : profit G H z = G.degree z := by simp [profit,nz]
    have adj := gainEdge G C.cap C.hi C.hSlack
      (fun a => disjoint_left.mp C.dis.2.1 a hz)
      (fun a => disjoint_left.mp C.dis.2.1 a hx) ne (by omega)
    simp [entry,adj]
  exact Nat.zero_le _

lemma zGain (C : Scene G H I X m r) {z} (hz : z ∈ X) (nz : degIn G H z = 0) :
    (∑ i ∈ I, (profit G H i - 2)) ≤ m-89-G.degree z := by
  have e := gainBulk G C.cap C.hi C.ii C.dis.1 C.hSlack
    (fun a => disjoint_left.mp C.dis.2.1 a hz)
    (fun a => disjoint_left.mp C.dis.2.2 a hz)
  rw [nz] at e
  omega

lemma iTouches (C : Scene G H I X m r) {z} (hz : z ∈ X) (nz : degIn G H z = 0) {i} (im : i ∈ I) :
    0 < degIn G X i := by
  by_contra! no
  have f := C.iFull i im (by omega)
  have missH (h) (hs : h ∈ H) (adj : G.Adj z h) : False :=
    (Nat.ne_of_gt (card_pos.mpr ⟨h,mem_inter.mpr ⟨(G.mem_neighborFinset z h).mpr adj,hs⟩⟩)) nz
  have ne : z ≠ i := fun e => disjoint_left.mp C.dis.2.2 im (e ▸ hz)
  have no' : ¬ G.Adj z i := by
    intro a
    have h := (G.mem_neighborFinset i z).mpr a.symm
    rw [f] at h
    exact disjoint_left.mp C.dis.2.1 h hz
  obtain ⟨h,zh,ih⟩ := C.sat z i ne no'
  exact missH h (by rw [← f]; exact (G.mem_neighborFinset i h).mpr ih) zh

lemma qSum (_C : Scene G H I X m r) : (∑ i ∈ I, degIn G X i) = ∑ x ∈ X, degIn G I x := sum_flip G I X

lemma pSum (_C : Scene G H I X m r) : (∑ h ∈ H, degIn G X h) = ∑ x ∈ X, degIn G H x := sum_flip G H X

lemma qMinusP (C : Scene G H I X m r) :
    (∑ x ∈ X, degIn G I x) + 63 = (∑ x ∈ X, degIn G H x) + wt G I := by
  have e := C.bal
  rw [C.qSum] at e
  omega

lemma tSum (C : Scene G H I X m r) :
    (∑ x ∈ X, degIn G X x) + (∑ x ∈ X, degIn G H x) + (∑ x ∈ X, degIn G I x) =
    wt G X := by
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [C.xAll x]; omega

end Scene
end TenSet

/- Combining the cut and rectangle bounds over the three sets. -/

namespace TenSet

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

namespace Scene

variable {G : SimpleGraph V} [DecidableRel G.Adj] {H I X : Block} {m r : ℕ}

lemma hProfit (C : Scene G H I X m r) (h) (hh : h ∈ H) : profit G I h ≤ r :=
  gainSingle G C.cap C.ii C.ih h (disjoint_left.mp C.dis.1 hh)

lemma hGain (C : Scene G H I X m r) : (∑ h ∈ H, profit G I h) ≤ r := by
  have t := transfer_pos G C.cap I H C.ii C.hi C.dis.1.symm
  rw [← C.ih] at t
  exact Nat.le_of_add_le_add_left t

lemma iGain (C : Scene G H I X m r) : (∑ i ∈ I, profit G H i) ≤ m-89 := by
  have t := transfer_pos G C.cap H I C.hi C.ii C.dis.1
  rw [← C.hSlack] at t
  exact Nat.le_of_add_le_add_left t

lemma fLarge (C : Scene G H I X m r) :
    (∑ h ∈ H, if r < 2*profit G I h then 1 else 0) +
    (∑ x ∈ X, if r < 2*profit G I x then 1 else 0) ≤ 2 := by
  have e := gainTop G C.tf C.cap C.ii C.ih
  rwa [C.splitI,sum_union C.dis.2.1] at e

lemma fTotal (C : Scene G H I X m r) :
    (∑ h ∈ H, degIn G I h * afterOne G I h) +
    (∑ x ∈ X, degIn G I x * afterOne G I x) ≤ 10*r + wt G I := by
  have e := gainTotal G C.tf C.cap C.ii C.ih
  rwa [C.splitI,sum_union C.dis.2.1,C.ic] at e

lemma gTotal (C : Scene G H I X m r) :
    (∑ i ∈ I, degIn G H i * afterOne G H i) +
    (∑ x ∈ X, degIn G H x * afterOne G H x) ≤ 7*(m-89) + 63 := by
  have e := gainTotal G C.tf C.cap C.hi C.hSlack
  rwa [C.splitH,sum_union C.dis.2.2,C.hc,C.hh] at e

lemma fSum (C : Scene G H I X m r) (W : Block) :
    (∑ h ∈ H, degIn G W h * profit G I h) +
    (∑ x ∈ X, degIn G W x * profit G I x) ≤ W.card*r := by
  have e := gainAll G C.tf C.cap C.ii C.ih W
  rwa [C.splitI,sum_union C.dis.2.1] at e

lemma fI (C : Scene G H I X m r) :
    (∑ h ∈ H, degIn G I h * profit G I h) +
    (∑ x ∈ X, degIn G I x * profit G I x) ≤ 10*r := by
  have e := C.fSum I
  rwa [C.ic] at e

lemma fH (C : Scene G H I X m r) : (∑ x ∈ X, degIn G H x * profit G I x) ≤ 7*r := by
  have e := C.fSum H
  rw [C.hc] at e
  exact le_trans (Nat.le_add_left _ _) e

lemma fX (C : Scene G H I X m r) :
    (∑ h ∈ H, degIn G X h * profit G I h) +
    (∑ x ∈ X, degIn G X x * profit G I x) ≤ 8*r := by
  have e := C.fSum X
  rwa [C.xc] at e

lemma hhSlots (C : Scene G H I X m r) (u : ℕ) :
    (2*u+1)*(∑ i ∈ I, degIn G H i * (degIn G H i - 1)) ≤
      slots G I H H + 42*(u*(u+1)) := by
  have e := selfSlots G C.tf I H u
  rw [C.hc] at e
  omega

lemma hxSlots (C : Scene G H I X m r) (u : ℕ) :
    (2*u+1)*(∑ i ∈ I, degIn G H i * degIn G X i) +
        u*(u+1)*(∑ x ∈ X, degIn G H x) ≤
      slots G I H X + 56*(u*(u+1)) := by
  have e := mixedSlots G C.tf I H X C.dis.2.1 u
  rw [C.hc,C.xc,C.pSum] at e
  exact e

lemma xxSlots (C : Scene G H I X m r) (u : ℕ) :
    (2*u+1)*(∑ i ∈ I, degIn G X i * (degIn G X i - 1)) +
        u*(u+1)*(∑ x ∈ X, degIn G X x) ≤
      slots G I X X + 56*(u*(u+1)) := by
  have e := selfSlots G C.tf I X u
  rw [C.xc] at e
  omega

lemma rect (C : Scene G H I X m r) :
    4*((∑ h ∈ H, degIn G I h * G.degree h) + (∑ x ∈ X, degIn G I x * G.degree x)) +
      (∑ i ∈ I, G.degree i * (7-G.degree i)) +
      slots G I H H + 2 * slots G I H X + slots G I X X ≤
      40*r + 10*((∑ h ∈ H, (degIn G I h)^2) + (∑ x ∈ X, (degIn G I x)^2)) :=
  tripleBound G C.tf C.cap C.sub C.ex C.ii C.ic C.seven r C.ih

lemma dSum (C : Scene G H I X m r) : wt G I = m - 26 - r := by
  have t := C.ih
  rw [C.edges] at t
  omega

end Scene
end TenSet

/- Combining the cut and rectangle bounds over the three sets. -/

namespace TenSet

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

namespace Scene

variable {G : SimpleGraph V} [DecidableRel G.Adj] {H I X : Block} {m r : ℕ}

set_option maxHeartbeats 3000000 in
lemma exclude9710 (C : Scene G H I X 97 1) : False := by
  have checkH : ∀ (a : Fin 9), 9 - 2*a.val ≤ 1 →
          614*(9 - a.val) +
          60*((a.val)^2) ≤
          2726 +
          81*(if 1 < 2*(9 - 2*a.val) then 1 else 0) +
          30*(a.val * (9 + 2 - 2*a.val)) +
          24*(a.val * 9) := by decide
  have rowH (h) (hh : h ∈ H) :
          614*(degIn G X h) +
          60*((degIn G I h)^2) ≤
          2726 +
          81*(if 1 < 2*profit G I h then 1 else 0) +
          30*(degIn G I h * afterOne G I h) +
          24*(degIn G I h * G.degree h) := by
    have e := C.hParts h hh
    have mi := C.hMin h hh
    have ma := C.hMax h hh
    have f := C.hProfit h hh
    unfold profit at f
    rw [C.nine h hh] at f
    have t : degIn G X h = 9 - degIn G I h := by omega
    simp only [profit,afterOne,C.nine h hh,t]
    apply checkH ⟨degIn G I h,by omega⟩
    all_goals simp only; omega
  have sumH := sum_le_sum rowH
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.hc] at sumH
  simp only [← mul_sum] at sumH
  have checkI : ∀ (a b : Fin 8), b.val ≤ a.val → 7 ≤ a.val →
          1764 ≤
          104*(a.val - b.val) +
          40*((a.val - 2*b.val)) +
          42*(b.val * (b.val - 1)) +
          70*(b.val * (a.val - b.val)) +
          18*((a.val - b.val) * ((a.val - b.val) - 1)) +
          6*(a.val * (7 - a.val)) := by decide
  have rowI (i) (hi : i ∈ I) :
          1764 ≤
          104*(degIn G X i) +
          40*(profit G H i) +
          42*(degIn G H i * (degIn G H i - 1)) +
          70*(degIn G H i * degIn G X i) +
          18*(degIn G X i * (degIn G X i - 1)) +
          6*(G.degree i * (7 - G.degree i)) := by
    have e := C.iParts i hi
    have hi' := C.seven i hi
    have mi := C.iFloor i hi
    have t : degIn G X i = G.degree i - degIn G H i := by omega
    simp only [t]
    apply checkI ⟨G.degree i,by omega⟩ ⟨degIn G H i,by omega⟩
    all_goals simp only; omega
  have sumI := sum_le_sum rowI
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.ic] at sumI
  simp only [← mul_sum] at sumI
  have checkX : ∀ (a b c : Fin 9), c.val + b.val ≤ a.val → 5 ≤ a.val → a.val - 2*b.val ≤ 1 →
          2496 +
          60*((b.val)^2) ≤
          333*(8 - a.val) +
          12*(c.val) +
          600*(b.val) +
          12*(a.val - c.val - b.val) +
          81*(if 1 < 2*(a.val - 2*b.val) then 1 else 0) +
          30*(b.val * (a.val + 2 - 2*b.val)) +
          24*(b.val * a.val) := by decide
  have rowX (x) (hx : x ∈ X) :
          2496 +
          60*((degIn G I x)^2) ≤
          333*(8 - G.degree x) +
          12*(degIn G H x) +
          600*(degIn G I x) +
          12*(degIn G X x) +
          81*(if 1 < 2*profit G I x then 1 else 0) +
          30*(degIn G I x * afterOne G I x) +
          24*(degIn G I x * G.degree x) := by
    have e := C.xAll x
    have ht := C.eight x hx
    have mi := C.xFloor x hx
    have f := C.xProfit x hx
    unfold profit at f
    have t : degIn G X x = G.degree x - degIn G H x - degIn G I x := by omega
    simp only [t]
    apply checkX ⟨G.degree x,by omega⟩ ⟨degIn G I x,by omega⟩ ⟨degIn G H x,by omega⟩
    all_goals simp only; omega
  have sumX := sum_le_sum rowX
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.xc] at sumX
  simp only [← mul_sum] at sumX
  have v0 := C.dSum
  have v1 := C.qMinusP
  have v2 := C.pSum
  have v3 := C.qSum
  have v4 := C.rect
  have v5 := C.xDebt
  have v6 := C.iGain
  have v7 := C.fLarge
  have v8 := C.fTotal
  have v9 := C.hhSlots 3
  have v10 := C.hxSlots 2
  have v11 := C.hxSlots 3
  have v12 := C.xxSlots 1
  omega

set_option maxHeartbeats 3000000 in
lemma exclude9820 (C : Scene G H I X 98 2)
    (pos : ∀ x ∈ X, 0 < degIn G H x) : False := by
  have checkH : ∀ (a : Fin 9), 4 ≤ a.val → a.val ≤ 6 →
          518*(9 - a.val) +
          70*((a.val)^2) ≤
          2562 +
          35*(a.val * (9 - 2*a.val)) +
          28*(a.val * 9) := by decide
  have rowH (h) (hh : h ∈ H) :
          518*(degIn G X h) +
          70*((degIn G I h)^2) ≤
          2562 +
          35*(degIn G I h * profit G I h) +
          28*(degIn G I h * G.degree h) := by
    have e := C.hParts h hh
    have mi := C.hMin h hh
    have ma := C.hMax h hh
    have f := C.hProfit h hh
    unfold profit at f
    rw [C.nine h hh] at f
    have t : degIn G X h = 9 - degIn G I h := by omega
    simp only [profit,C.nine h hh,t]
    apply checkH ⟨degIn G I h,by omega⟩
    all_goals simp only; omega
  have sumH := sum_le_sum rowH
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.hc] at sumH
  simp only [← mul_sum] at sumH
  have checkI : ∀ (a b : Fin 8), b.val ≤ a.val → 7 ≤ a.val →
          2058 ≤
          128*(a.val - b.val) +
          40*((a.val - 2*b.val)) +
          49*(b.val * (b.val - 1)) +
          80*(b.val * (a.val - b.val)) +
          21*((a.val - b.val) * ((a.val - b.val) - 1)) +
          7*(a.val * (7 - a.val)) := by decide
  have rowI (i) (hi : i ∈ I) :
          2058 ≤
          128*(degIn G X i) +
          40*(profit G H i) +
          49*(degIn G H i * (degIn G H i - 1)) +
          80*(degIn G H i * degIn G X i) +
          21*(degIn G X i * (degIn G X i - 1)) +
          7*(G.degree i * (7 - G.degree i)) := by
    have e := C.iParts i hi
    have hi' := C.seven i hi
    have mi := C.iFloor i hi
    have t : degIn G X i = G.degree i - degIn G H i := by omega
    simp only [t]
    apply checkI ⟨G.degree i,by omega⟩ ⟨degIn G H i,by omega⟩
    all_goals simp only; omega
  have sumI := sum_le_sum rowI
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.ic] at sumI
  simp only [← mul_sum] at sumI
  have checkX : ∀ (a b c : Fin 9), c.val + b.val ≤ a.val → 7 ≤ a.val → 0 < c.val → a.val - 2*b.val ≤ 2 → (0 < c.val → b.val ≤ 6) →
          1792 +
          70*((b.val)^2) ≤
          203*(8 - a.val) +
          14*(c.val) +
          490*(b.val) +
          14*(a.val - c.val - b.val) +
          35*(b.val * (a.val - 2*b.val)) +
          28*(b.val * a.val) := by decide
  have rowX (x) (hx : x ∈ X) :
          1792 +
          70*((degIn G I x)^2) ≤
          203*(8 - G.degree x) +
          14*(degIn G H x) +
          490*(degIn G I x) +
          14*(degIn G X x) +
          35*(degIn G I x * profit G I x) +
          28*(degIn G I x * G.degree x) := by
    have e := C.xAll x
    have ht := C.eight x hx
    have mi := C.xFloor x hx
    have f := C.xProfit x hx
    unfold profit at f
    have t : degIn G X x = G.degree x - degIn G H x - degIn G I x := by omega
    have mx := C.xUpper x hx
    have nn := pos x hx
    simp only [t]
    apply checkX ⟨G.degree x,by omega⟩ ⟨degIn G I x,by omega⟩ ⟨degIn G H x,by omega⟩
    all_goals simp only; omega
  have sumX := sum_le_sum rowX
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.xc] at sumX
  simp only [← mul_sum] at sumX
  have v0 := C.dSum
  have v1 := C.qMinusP
  have v2 := C.pSum
  have v3 := C.qSum
  have v4 := C.rect
  have v5 := C.xDebt
  have v6 := C.iGain
  have v7 := C.fI
  have v8 := C.hhSlots 3
  have v9 := C.hxSlots 2
  have v10 := C.hxSlots 3
  have v11 := C.xxSlots 1
  omega

set_option maxHeartbeats 3000000 in
lemma exclude9830 (C : Scene G H I X 98 3)
    (pos : ∀ x ∈ X, 0 < degIn G H x) : False := by
  have checkH : ∀ (a : Fin 9), 4 ≤ a.val → a.val ≤ 6 →
          448*(9 - a.val) +
          70*((a.val)^2) ≤
          2352 +
          210*(if 3 < 2*(9 - 2*a.val) then 1 else 0) +
          28*(a.val * 9) := by decide
  have rowH (h) (hh : h ∈ H) :
          448*(degIn G X h) +
          70*((degIn G I h)^2) ≤
          2352 +
          210*(if 3 < 2*profit G I h then 1 else 0) +
          28*(degIn G I h * G.degree h) := by
    have e := C.hParts h hh
    have mi := C.hMin h hh
    have ma := C.hMax h hh
    have f := C.hProfit h hh
    unfold profit at f
    rw [C.nine h hh] at f
    have t : degIn G X h = 9 - degIn G I h := by omega
    simp only [profit,C.nine h hh,t]
    apply checkH ⟨degIn G I h,by omega⟩
    all_goals simp only; omega
  have sumH := sum_le_sum rowH
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.hc] at sumH
  simp only [← mul_sum] at sumH
  have checkI : ∀ (a b : Fin 8), b.val ≤ a.val → (a.val = b.val → b.val = 7) →
          2058 ≤
          522*(7 - a.val) +
          88*(a.val - b.val) +
          80*((a.val - 2*b.val)) +
          49*(b.val * (b.val - 1)) +
          90*(b.val * (a.val - b.val)) +
          21*((a.val - b.val) * ((a.val - b.val) - 1)) +
          7*(a.val * (7 - a.val)) := by decide
  have rowI (i) (hi : i ∈ I) :
          2058 ≤
          522*(7 - G.degree i) +
          88*(degIn G X i) +
          80*(profit G H i) +
          49*(degIn G H i * (degIn G H i - 1)) +
          90*(degIn G H i * degIn G X i) +
          21*(degIn G X i * (degIn G X i - 1)) +
          7*(G.degree i * (7 - G.degree i)) := by
    have e := C.iParts i hi
    have hi' := C.seven i hi
    have mi := C.iFloor i hi
    have t : degIn G X i = G.degree i - degIn G H i := by omega
    have full := C.iSeven i hi
    simp only [t]
    apply checkI ⟨G.degree i,by omega⟩ ⟨degIn G H i,by omega⟩
    all_goals simp only; omega
  have sumI := sum_le_sum rowI
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.ic] at sumI
  simp only [← mul_sum] at sumI
  have checkX : ∀ (a b c : Fin 9), c.val + b.val ≤ a.val → 8 ≤ a.val → 0 < c.val → a.val - 2*b.val ≤ 3 → (0 < c.val → b.val ≤ 6) →
          1792 +
          70*((b.val)^2) ≤
          14*(c.val) +
          490*(b.val) +
          14*(a.val - c.val - b.val) +
          210*(if 3 < 2*(a.val - 2*b.val) then 1 else 0) +
          28*(b.val * a.val) := by decide
  have rowX (x) (hx : x ∈ X) :
          1792 +
          70*((degIn G I x)^2) ≤
          14*(degIn G H x) +
          490*(degIn G I x) +
          14*(degIn G X x) +
          210*(if 3 < 2*profit G I x then 1 else 0) +
          28*(degIn G I x * G.degree x) := by
    have e := C.xAll x
    have ht := C.eight x hx
    have mi := C.xFloor x hx
    have f := C.xProfit x hx
    unfold profit at f
    have t : degIn G X x = G.degree x - degIn G H x - degIn G I x := by omega
    have mx := C.xUpper x hx
    have nn := pos x hx
    simp only [t]
    apply checkX ⟨G.degree x,by omega⟩ ⟨degIn G I x,by omega⟩ ⟨degIn G H x,by omega⟩
    all_goals simp only; omega
  have sumX := sum_le_sum rowX
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.xc] at sumX
  simp only [← mul_sum] at sumX
  have v0 := C.dSum
  have v1 := C.qMinusP
  have v2 := C.pSum
  have v3 := C.qSum
  have v4 := C.rect
  have v5 := C.iDebt
  have v6 := C.iGain
  have v7 := C.fLarge
  have v8 := C.hhSlots 3
  have v9 := C.hxSlots 2
  have v10 := C.hxSlots 3
  have v11 := C.xxSlots 1
  omega

set_option maxHeartbeats 3000000 in
lemma exclude9827 (C : Scene G H I X 98 2) (z : V) (hz : z ∈ X)
    (nz : degIn G H z = 0) (dz : G.degree z = 7) : False := by
  have checkH : ∀ (a : Fin 9), 4 ≤ a.val → a.val ≤ 6 →
          980*(9 - a.val) +
          150*((a.val)^2) ≤
          5100 +
          438*(if 2 < 2*(9 - 2*a.val) then 1 else 0) +
          8*((9 - a.val) * (9 - 2*a.val)) +
          60*(a.val * 9) := by decide
  have rowH (h) (hh : h ∈ H) :
          980*(degIn G X h) +
          150*((degIn G I h)^2) ≤
          5100 +
          438*(if 2 < 2*profit G I h then 1 else 0) +
          8*(degIn G X h * profit G I h) +
          60*(degIn G I h * G.degree h) := by
    have e := C.hParts h hh
    have mi := C.hMin h hh
    have ma := C.hMax h hh
    have f := C.hProfit h hh
    unfold profit at f
    rw [C.nine h hh] at f
    have t : degIn G X h = 9 - degIn G I h := by omega
    simp only [profit,C.nine h hh,t]
    apply checkH ⟨degIn G I h,by omega⟩
    all_goals simp only; omega
  have sumH := sum_le_sum rowH
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.hc] at sumH
  simp only [← mul_sum] at sumH
  have checkI : ∀ (a b : Fin 8), b.val ≤ a.val → 7 ≤ a.val → b.val < a.val → a.val - 2*b.val ≤ 4 →
          4602 ≤
          192*(a.val - b.val) +
          144*((a.val - 2*b.val)) +
          105*(b.val * (b.val - 1)) +
          210*(b.val * (a.val - b.val)) +
          45*((a.val - b.val) * ((a.val - b.val) - 1)) +
          15*(a.val * (7 - a.val)) := by decide
  have rowI (i) (hi : i ∈ I) :
          4602 ≤
          192*(degIn G X i) +
          144*(profit G H i) +
          105*(degIn G H i * (degIn G H i - 1)) +
          210*(degIn G H i * degIn G X i) +
          45*(degIn G X i * (degIn G X i - 1)) +
          15*(G.degree i * (7 - G.degree i)) := by
    have e := C.iParts i hi
    have hi' := C.seven i hi
    have mi := C.iFloor i hi
    have t : degIn G X i = G.degree i - degIn G H i := by omega
    have touch := C.iTouches hz nz hi
    have a := C.zLimit hz nz (mem_compl.mp (C.sub hi))
      (show z ≠ i by intro e; exact disjoint_left.mp C.dis.2.2 hi (e ▸ hz))
    rw [dz] at a
    unfold profit at a
    simp only [t]
    apply checkI ⟨G.degree i,by omega⟩ ⟨degIn G H i,by omega⟩
    all_goals simp only; omega
  have sumI := sum_le_sum rowI
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.ic] at sumI
  simp only [← mul_sum] at sumI
  have checkX : ∀ (a b c : Fin 9), c.val + b.val ≤ a.val → a.val - 2*b.val ≤ 2 → (c.val = 0 → a.val = 7) → (0 < c.val → a.val - 2*c.val ≤ 4) →
          4112 +
          150*((b.val)^2) ≤
          696*(8 - a.val) +
          30*(c.val) +
          1118*(b.val) +
          30*(a.val - c.val - b.val) +
          8*(c.val * (a.val - 2*b.val)) +
          438*(if 2 < 2*(a.val - 2*b.val) then 1 else 0) +
          8*((a.val - c.val - b.val) * (a.val - 2*b.val)) +
          60*(b.val * a.val) := by decide
  have rowX (x) (hx : x ∈ X) :
          4112 +
          150*((degIn G I x)^2) ≤
          696*(8 - G.degree x) +
          30*(degIn G H x) +
          1118*(degIn G I x) +
          30*(degIn G X x) +
          8*(degIn G H x * profit G I x) +
          438*(if 2 < 2*profit G I x then 1 else 0) +
          8*(degIn G X x * profit G I x) +
          60*(degIn G I x * G.degree x) := by
    have e := C.xAll x
    have ht := C.eight x hx
    have mi := C.xFloor x hx
    have f := C.xProfit x hx
    unfold profit at f
    have t : degIn G X x = G.degree x - degIn G H x - degIn G I x := by omega
    have eq : degIn G H x = 0 → G.degree x = 7 := by
      intro h
      rw [← (C.zUnique hz nz hx).mp h,dz]
    have gl : 0 < degIn G H x → G.degree x - 2*degIn G H x ≤ 4 := by
      intro h
      have a := C.zLimit hz nz (fun t => disjoint_left.mp C.dis.2.1 t hx)
        (fun k => (Nat.ne_of_gt h) ((C.zUnique hz nz hx).mpr k))
      rw [dz] at a
      exact a
    simp only [t]
    apply checkX ⟨G.degree x,by omega⟩ ⟨degIn G I x,by omega⟩ ⟨degIn G H x,by omega⟩
    all_goals simp only; omega
  have sumX := sum_le_sum rowX
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.xc] at sumX
  simp only [← mul_sum] at sumX
  have v0 := C.dSum
  have v1 := C.qMinusP
  have v2 := C.pSum
  have v3 := C.qSum
  have v4 := C.rect
  have v5 := C.xDebt
  have v6 := C.iGain
  have v7 := C.fLarge
  have v8 := C.fH
  have v9 := C.fX
  have v10 := C.hhSlots 3
  have v11 := C.hxSlots 3
  have v12 := C.xxSlots 1
  omega

set_option maxHeartbeats 3000000 in
lemma exclude9828 (C : Scene G H I X 98 2) (z : V) (hz : z ∈ X)
    (nz : degIn G H z = 0) (dz : G.degree z = 8) : False := by
  have checkH : ∀ (a : Fin 9), 4 ≤ a.val → a.val ≤ 6 →
          26862*(9 - a.val) +
          3630*((a.val)^2) ≤
          132858 +
          990*(a.val * (9 - 2*a.val)) +
          660*((9 - a.val) * (9 - 2*a.val)) +
          1452*(a.val * 9) := by decide
  have rowH (h) (hh : h ∈ H) :
          26862*(degIn G X h) +
          3630*((degIn G I h)^2) ≤
          132858 +
          990*(degIn G I h * profit G I h) +
          660*(degIn G X h * profit G I h) +
          1452*(degIn G I h * G.degree h) := by
    have e := C.hParts h hh
    have mi := C.hMin h hh
    have ma := C.hMax h hh
    have f := C.hProfit h hh
    unfold profit at f
    rw [C.nine h hh] at f
    have t : degIn G X h = 9 - degIn G I h := by omega
    simp only [profit,C.nine h hh,t]
    apply checkH ⟨degIn G I h,by omega⟩
    all_goals simp only; omega
  have sumH := sum_le_sum rowH
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.hc] at sumH
  simp only [← mul_sum] at sumH
  have checkI : ∀ (a b : Fin 8), b.val ≤ a.val → 7 ≤ a.val → b.val < a.val → a.val - 2*b.val ≤ 3 →
          104102 ≤
          2420*(a.val - b.val) +
          4152*((a.val - 2*b.val)) +
          2373*(b.val * (b.val - 1)) +
          5082*(b.val * (a.val - b.val)) +
          1089*((a.val - b.val) * ((a.val - b.val) - 1)) +
          363*(a.val * (7 - a.val)) +
          220*(b.val * (a.val + 2 - 2*b.val)) := by decide
  have rowI (i) (hi : i ∈ I) :
          104102 ≤
          2420*(degIn G X i) +
          4152*(profit G H i) +
          2373*(degIn G H i * (degIn G H i - 1)) +
          5082*(degIn G H i * degIn G X i) +
          1089*(degIn G X i * (degIn G X i - 1)) +
          363*(G.degree i * (7 - G.degree i)) +
          220*(degIn G H i * afterOne G H i) := by
    have e := C.iParts i hi
    have hi' := C.seven i hi
    have mi := C.iFloor i hi
    have t : degIn G X i = G.degree i - degIn G H i := by omega
    have touch := C.iTouches hz nz hi
    have a := C.zLimit hz nz (mem_compl.mp (C.sub hi))
      (show z ≠ i by intro e; exact disjoint_left.mp C.dis.2.2 hi (e ▸ hz))
    rw [dz] at a
    unfold profit at a
    simp only [t]
    apply checkI ⟨G.degree i,by omega⟩ ⟨degIn G H i,by omega⟩
    all_goals simp only; omega
  have sumI := sum_le_sum rowI
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.ic] at sumI
  simp only [← mul_sum] at sumI
  have checkX : ∀ (a b c : Fin 9), c.val + b.val ≤ a.val → a.val - 2*b.val ≤ 2 → (0 < c.val → a.val - 2*c.val ≤ 3) →
          122760 +
          9768*((if c.val = 0 then 1 else 0) * (a.val - c.val - b.val)) +
          3630*((b.val)^2) ≤
          19140*(8 - a.val) +
          11374*(c.val) +
          21780*(b.val) +
          726*(a.val - c.val - b.val) +
          87912*((if c.val = 0 then 1 else 0)) +
          9768*((if 0 < c.val ∧ 1 < (a.val - 2*c.val) then 1 else 0)) +
          220*(c.val * (a.val + 2 - 2*c.val)) +
          990*(b.val * (a.val - 2*b.val)) +
          660*((a.val - c.val - b.val) * (a.val - 2*b.val)) +
          1452*(b.val * a.val) := by decide
  have rowX (x) (hx : x ∈ X) :
          122760 +
          9768*(miss G H x * degIn G X x) +
          3630*((degIn G I x)^2) ≤
          19140*(8 - G.degree x) +
          11374*(degIn G H x) +
          21780*(degIn G I x) +
          726*(degIn G X x) +
          87912*(miss G H x) +
          9768*(forced G H 1 x) +
          220*(degIn G H x * afterOne G H x) +
          990*(degIn G I x * profit G I x) +
          660*(degIn G X x * profit G I x) +
          1452*(degIn G I x * G.degree x) := by
    have e := C.xAll x
    have ht := C.eight x hx
    have mi := C.xFloor x hx
    have f := C.xProfit x hx
    unfold profit at f
    have t : degIn G X x = G.degree x - degIn G H x - degIn G I x := by omega
    have eq : degIn G H x = 0 → G.degree x = 8 := by
      intro h
      rw [← (C.zUnique hz nz hx).mp h,dz]
    have gl : 0 < degIn G H x → G.degree x - 2*degIn G H x ≤ 3 := by
      intro h
      have a := C.zLimit hz nz (fun t => disjoint_left.mp C.dis.2.1 t hx)
        (fun k => (Nat.ne_of_gt h) ((C.zUnique hz nz hx).mpr k))
      rw [dz] at a
      exact a
    simp only [forced,miss,profit,t]
    apply checkX ⟨G.degree x,by omega⟩ ⟨degIn G I x,by omega⟩ ⟨degIn G H x,by omega⟩
    all_goals simp only; omega
  have sumX := sum_le_sum rowX
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.xc] at sumX
  simp only [← mul_sum] at sumX
  have v0 := C.dSum
  have v1 := C.qMinusP
  have v2 := C.pSum
  have v3 := C.qSum
  have v4 := C.rect
  have v5 := C.xDebt
  have v6 := C.iGain
  have v7 := C.fI
  have v8 := C.fX
  have v9 := C.gTotal
  have v10 := C.zSum hz nz
  have v11 := C.zForced hz nz
  rw [dz, show 98 - 89 - (8:ℕ) = 1 by rfl] at v11
  have v12 := C.hhSlots 2
  have v13 := C.hhSlots 3
  have v14 := C.hxSlots 3
  have v15 := C.xxSlots 1
  omega

set_option maxHeartbeats 3000000 in
lemma exclude9838 (C : Scene G H I X 98 3) (z : V) (hz : z ∈ X)
    (nz : degIn G H z = 0) (dz : G.degree z = 8) : False := by
  have checkH : ∀ (a : Fin 9), 4 ≤ a.val → a.val ≤ 6 →
          326*(9 - a.val) +
          50*((a.val)^2) ≤
          1698 +
          248*(if 3 < 2*(9 - 2*a.val) then 1 else 0) +
          1*(a.val * (9 + 2 - 2*a.val)) +
          20*(a.val * 9) := by decide
  have rowH (h) (hh : h ∈ H) :
          326*(degIn G X h) +
          50*((degIn G I h)^2) ≤
          1698 +
          248*(if 3 < 2*profit G I h then 1 else 0) +
          1*(degIn G I h * afterOne G I h) +
          20*(degIn G I h * G.degree h) := by
    have e := C.hParts h hh
    have mi := C.hMin h hh
    have ma := C.hMax h hh
    have f := C.hProfit h hh
    unfold profit at f
    rw [C.nine h hh] at f
    have t : degIn G X h = 9 - degIn G I h := by omega
    simp only [profit,afterOne,C.nine h hh,t]
    apply checkH ⟨degIn G I h,by omega⟩
    all_goals simp only; omega
  have sumH := sum_le_sum rowH
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.hc] at sumH
  simp only [← mul_sum] at sumH
  have checkI : ∀ (a b : Fin 8), b.val ≤ a.val → a.val - 2*b.val ≤ 3 → b.val < a.val →
          1154 +
          16*(a.val - b.val) ≤
          302*(7 - a.val) +
          48*((a.val - 2*b.val)) +
          40*((a.val - 2*b.val) - 2) +
          25*(b.val * (b.val - 1)) +
          70*(b.val * (a.val - b.val)) +
          15*((a.val - b.val) * ((a.val - b.val) - 1)) +
          5*(a.val * (7 - a.val)) := by decide
  have rowI (i) (hi : i ∈ I) :
          1154 +
          16*(degIn G X i) ≤
          302*(7 - G.degree i) +
          48*(profit G H i) +
          40*(profit G H i - 2) +
          25*(degIn G H i * (degIn G H i - 1)) +
          70*(degIn G H i * degIn G X i) +
          15*(degIn G X i * (degIn G X i - 1)) +
          5*(G.degree i * (7 - G.degree i)) := by
    have e := C.iParts i hi
    have hi' := C.seven i hi
    have mi := C.iFloor i hi
    have t : degIn G X i = G.degree i - degIn G H i := by omega
    have touch := C.iTouches hz nz hi
    have a := C.zLimit hz nz (mem_compl.mp (C.sub hi))
      (show z ≠ i by intro e; exact disjoint_left.mp C.dis.2.2 hi (e ▸ hz))
    rw [dz] at a
    unfold profit at a
    simp only [t]
    apply checkI ⟨G.degree i,by omega⟩ ⟨degIn G H i,by omega⟩
    all_goals simp only; omega
  have sumI := sum_le_sum rowI
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.ic] at sumI
  simp only [← mul_sum] at sumI
  have checkX : ∀ (a b c : Fin 9), c.val + b.val ≤ a.val → 8 ≤ a.val → a.val - 2*b.val ≤ 3 →
          1696 +
          50*((b.val)^2) ≤
          10*(c.val) +
          452*(b.val) +
          10*(a.val - c.val - b.val) +
          248*(if 3 < 2*(a.val - 2*b.val) then 1 else 0) +
          1*(b.val * (a.val + 2 - 2*b.val)) +
          20*(b.val * a.val) := by decide
  have rowX (x) (hx : x ∈ X) :
          1696 +
          50*((degIn G I x)^2) ≤
          10*(degIn G H x) +
          452*(degIn G I x) +
          10*(degIn G X x) +
          248*(if 3 < 2*profit G I x then 1 else 0) +
          1*(degIn G I x * afterOne G I x) +
          20*(degIn G I x * G.degree x) := by
    have e := C.xAll x
    have ht := C.eight x hx
    have mi := C.xFloor x hx
    have f := C.xProfit x hx
    unfold profit at f
    have t : degIn G X x = G.degree x - degIn G H x - degIn G I x := by omega
    simp only [t]
    apply checkX ⟨G.degree x,by omega⟩ ⟨degIn G I x,by omega⟩ ⟨degIn G H x,by omega⟩
    all_goals simp only; omega
  have sumX := sum_le_sum rowX
  simp only [sum_add_distrib,sum_const,smul_eq_mul,C.xc] at sumX
  simp only [← mul_sum] at sumX
  have v0 := C.dSum
  have v1 := C.qMinusP
  have v2 := C.pSum
  have v3 := C.qSum
  have v4 := C.rect
  have v5 := C.iDebt
  have v6 := C.iGain
  have v7 := C.fLarge
  have v8 := C.fTotal
  have v9 := C.zGain hz nz
  rw [dz] at v9
  have v10 := C.hhSlots 2
  have v11 := C.hxSlots 3
  have v12 := C.xxSlots 1
  omega

end Scene
end TenSet

/- Combining the cut and rectangle bounds over the three sets. -/

namespace TenSet

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

namespace Scene

variable {G : SimpleGraph V} [DecidableRel G.Adj] {H I X : Block} {m r : ℕ}

lemma end98two (C : Scene G H I X 98 2) : False := by
  by_cases pos : ∀ x ∈ X, 0 < degIn G H x
  · exact C.exclude9820 pos
  push Not at pos
  obtain ⟨z,hz,n⟩ := pos
  have nz : degIn G H z = 0 := by omega
  have u := C.eight z hz
  have l := C.xFloor z hz
  have d : G.degree z = 7 ∨ G.degree z = 8 := by omega
  rcases d with d | d
  · exact C.exclude9827 z hz nz d
  exact C.exclude9828 z hz nz d

lemma end98three (C : Scene G H I X 98 3) : False := by
  by_cases pos : ∀ x ∈ X, 0 < degIn G H x
  · exact C.exclude9830 pos
  push Not at pos
  obtain ⟨z,hz,n⟩ := pos
  have u := C.eight z hz
  have l := C.xFloor z hz
  exact C.exclude9838 z hz (by omega) (by omega)

/-- There must be exactly 97 edges and at least two units of unused
cut capacity on I. -/
theorem remaining (C : Scene G H I X m r) : m=97 ∧ 2 ≤ r ∧ r ≤ 4 := by
  rcases C.choices with ⟨rfl,a,b⟩ | ⟨rfl,a,b⟩
  · by_cases u : r=1
    · subst r
      exact C.exclude9710.elim
    omega
  have e : r=2 ∨ r=3 := by omega
  rcases e with rfl | rfl
  · exact C.end98two.elim
  exact C.end98three.elim

end Scene
end TenSet

/- Combining the verified exclusions under the original hypotheses. -/

namespace TenSet

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

theorem onlyThree :
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 9) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 10 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8) →
    (∀ x, (G.degree x = 9 → (∑ y ∈ G.neighborFinset x, G.degree y) + 31 ≤ G.edgeFinset.card) ∧
      (G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) + 33 ≤ G.edgeFinset.card)) →
    let H := univ.filter fun z => G.degree z = 9
    H.card = 7 →
    ∀ I ⊆ Hᶜ, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card = 10 →
    let X := Hᶜ \ I
    let P := ∑ x ∈ X, (G.neighborFinset x ∩ H).card
    let Q := ∑ x ∈ I, (G.neighborFinset x ∩ X).card
    X.card = 8 → 44 ≤ P + Q →
    (∑ x ∈ I, G.degree x) + 2 * P = P + Q + 63 →
    2 * G.edgeFinset.card ≤ (∑ x ∈ I, G.degree x) + 127 →
    let r := G.edgeFinset.card - ((∑ x ∈ I, G.degree x) + 26)
    Scene G H I X G.edgeFinset.card r ∧ G.edgeFinset.card = 97 ∧ 2 ≤ r ∧ r ≤ 4 := by
  intro G inst tf sat bot top degree ind cap sep lim H hc I sub ii ic X P Q xc big bal minD r
  change H.card = 7 at hc
  change I.card = 10 at ic
  change X.card = 8 at xc
  have nine (h) (hh : h ∈ H) : G.degree h = 9 := (mem_filter.mp hh).2
  have hi : stable G H := by
    intro x hx y hy adj
    have le := sep x y adj (nine x hx)
    rw [nine y hy] at le
    omega
  have low (x) (hx : x ∈ Hᶜ) : G.degree x ≤ 8 := by
    have ne : G.degree x ≠ 9 := fun h =>
      mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    have le := (degree x).2
    omega
  have hh : wt G H = 63 := by
    unfold wt
    rw [sum_congr rfl nine,sum_const,smul_eq_mul,hc]
  have total : wt G I + wt G X + 63 = 2*G.edgeFinset.card := by
    have a : wt G X + wt G I = wt G Hᶜ := sum_sdiff sub
    have b : wt G H + wt G Hᶜ = 2*G.edgeFinset.card := by
      unfold wt
      rw [sum_add_sum_compl,sum_degrees_eq_twice_card_edges]
    omega
  have c := sixCases G tf sat bot top degree ind cap sep lim hc I sub ii ic xc big bal minD
  have slack : wt G I + 26 + r = G.edgeFinset.card := by
    have ub := independent_cap G cap I ii
    exact Nat.add_sub_of_le ub
  have tot : wt G X = G.edgeFinset.card + r - 37 := by omega
  have ctx : Scene G H I X G.edgeFinset.card r :=
    ⟨tf,sat,cap,lim,hi,ii,sub,rfl,hc,ic,xc,nine,c.1,
      fun x hx => low x (mem_sdiff.mp hx).1,rfl,c.2,slack,hh,tot,big,bal⟩
  exact ⟨ctx,ctx.remaining⟩

end TenSet

/- A finite certificate for marked partitions.
The five labels are H without A, the independent set I, X without S,
the distinguished part A of H and the distinguished part S of X.
The fields p, q and t count neighbors in H, I and X. The fields u and v
count neighbors in the marked and unmarked parts of I. On I itself they
give the respective membership indicators. -/

namespace TenSet
namespace Charts

structure Spec where
  r : ℕ
  l : ℕ
  k : ℕ
  c : ℕ
  low : ℕ
  qt : ℕ
  mode : ℕ

structure Kind where
  s : ℕ
  d : ℕ
  p : ℕ
  q : ℕ
  t : ℕ
  u : ℕ

namespace Kind

abbrev h (y : Kind) := y.s = 0 ∨ y.s = 3
abbrev i (y : Kind) := y.s = 1
abbrev x (y : Kind) := y.s = 2 ∨ y.s = 4
abbrev a (y : Kind) := y.s = 3
abbrev z (y : Kind) := y.s = 4
abbrev out (y : Kind) := y.s = 0 ∨ y.s = 2

def nh (y : Kind) : ℕ := if y.h then 1 else 0
def ni (y : Kind) : ℕ := if y.i then 1 else 0
def nx (y : Kind) : ℕ := if y.x then 1 else 0
def na (y : Kind) : ℕ := if y.a then 1 else 0
def nz (y : Kind) : ℕ := if y.z then 1 else 0
def v (y : Kind) := if y.i then 1-y.u else y.q-y.u
def f (y : Kind) := if y.i then 0 else y.d-2*y.q
def g (y : Kind) := if y.h then 0 else y.d-2*y.p
def f2 (y : Kind) := if y.i then 0 else y.d+2-2*y.q
def g2 (y : Kind) := if y.h then 0 else y.d+2-2*y.p

end Kind

def goodI (B : Spec) (y : Kind) : Bool := decide (
  (y.t = 0 → y.p = 7) ∧ B.k * y.v ≤ y.p ∧ y.p + B.k*y.u ≤ 7 ∧
  B.c*y.u ≤ y.t ∧ y.t+B.c*y.v ≤ 8 ∧
  (B.mode = 2 → 0 < y.t ∧ y.g ≤ 4-B.r+2))

def goodX (B : Spec) (y : Kind) : Bool := decide (
  (0 < y.p → y.q ≤ 7) ∧
  (B.mode = 1 → 0 < y.p) ∧
  (B.mode = 2 → 0 < y.p → y.g ≤ 4-B.r+2) ∧
  (y.d = 8 → y.p ≤ y.q+3) ∧
  (0 < B.c → ¬y.z → y.d = 8) ∧
  (0 < B.c → ¬y.z → y.p + B.k ≤ 7) ∧
  (0 < y.v → y.p + B.k ≤ 7) ∧
  (B.l = 2 → ¬y.z → y.q ≠ 2) ∧
  (0 < B.c → 0 < y.u → y.t+B.c ≤ 8))

def goodY (B : Spec) (y : Kind) : Bool := decide (
  (0 < B.c → 0 < B.k → ¬y.z → 0 < y.v) ∧
  (0 < B.c → 0 < y.u → ¬y.z → y.f = 0) ∧
  (B.l = 2 → ¬y.z → y.f ≤ 2))

def good (B : Spec) (y : Kind) : Bool :=
  decide (y.f ≤ B.r ∧ (y.a → 0 < B.k ∧ y.t = B.l-1 ∧ y.u=0) ∧
    (y.z → 0 < B.c ∧ y.q=B.l ∧ y.u=B.l ∧ B.k ≤ y.p)) &&
    (if y.i then goodI B y else goodY B y && (if y.x then goodX B y else true))

def interval (a b : ℕ) := (List.range (b+1)).filter fun k => decide (a ≤ k)

def candidates (B : Spec) (s : ℕ) : List Kind :=
  if s=0 ∨ s=3 then
    (interval B.low 6).flatMap fun t =>
      (interval (9-t-(10-B.l)) (min (9-t) B.l)).map fun u => ⟨s,9,0,9-t,t,u⟩
  else if s=1 then
    (interval (7-(B.r-1)) 7).flatMap fun d =>
      (List.range (d+1)).flatMap fun p =>
        [⟨1,d,p,0,d-p,0⟩,⟨1,d,p,0,d-p,1⟩]
  else
    (interval (8-(4-B.r)) 8).flatMap fun d =>
      (interval B.qt d).flatMap fun q =>
        (List.range (d-q+1)).flatMap fun p =>
          (interval (q-(10-B.l)) (min q B.l)).map fun u => ⟨s,d,p,q,d-p-q,u⟩

def types (B : Spec) : List Kind :=
  ((List.range 5).flatMap (candidates B)).filter (good B)

structure Global where
  h : ℤ
  i : ℤ
  x : ℤ
  a : ℤ
  z : ℤ
  m : ℤ
  dx : ℤ
  di : ℤ
  noH : ℤ
  cut : ℕ
  mom : ℕ

structure Rate where
  p : ℤ
  q : ℤ
  t : ℤ
  u : ℤ
  a : ℤ
  z : ℤ
  near : ℕ
  fi : ℕ
  gh : ℕ
  sm : ℕ
  sj : ℕ
  seen : ℕ
  lh : ℕ
  uh : ℕ
  lx : ℕ
  ux : ℕ

structure Row where
  y : Kind
  w : Rate

def budget (B : Spec) (w : Global) : ℤ :=
  w.h*7+w.i*10+w.x*8+w.a*B.k+w.z*B.c+w.m*B.l+w.dx*(↑(4-B.r):ℤ)+w.di*(↑(B.r-1):ℤ)+
  w.noH*(if B.mode=2 then 1 else 0)+w.cut*(↑B.l:ℤ)*B.r+w.mom*40*(↑B.r:ℤ)

def mixed (B : Spec) (y : Kind) : ℤ :=
  if y.i then -(B.l:ℤ)*y.d*y.u else y.u*((y.d:ℤ)-2*y.v)

def quartic (B : Spec) (y : Kind) : ℤ :=
  if y.i then (y.d:ℤ)*(7-y.d)
  else 4*(y.d:ℤ)*y.q-10*(y.q:ℤ)^2+
    (if y.a then (B.k:ℤ)-1 else if y.z then 0 else 2*(B.k:ℤ))*(y.v:ℤ)^2+
    (if y.z then (B.c:ℤ)-1 else if y.a then 0 else 2*(B.c:ℤ))*(y.u:ℤ)^2

def share (B : Spec) (w : Global) (y : Kind) : ℤ :=
  w.h*y.nh+w.i*y.ni+w.x*y.nx+w.a*y.na+w.z*y.nz+w.m*y.ni*y.u+
    w.dx*y.nx*(8-(y.d:ℤ))+w.di*y.ni*(7-(y.d:ℤ))+
    w.noH*(if B.mode=2 ∧ y.x ∧ y.p=0 then 1 else 0)+
    w.cut*mixed B y+w.mom*quartic B y

def oneCost (B : Spec) (y : Kind) (w : Rate) : ℤ :=
  -w.p*y.p-w.q*y.q-w.t*y.t-w.u*(if y.i then 0 else (y.u:ℤ))-
  w.a*B.k*(if y.i then (y.v:ℤ) else 1)-w.z*B.c*(if y.i then (y.u:ℤ) else 1)-
  (w.near:ℤ)*(if 8 ≤ y.d then (if y.h then 66 else 64) else 0)-
  (w.fi:ℤ)*(B.r+(if y.i then (y.d:ℤ) else 0))-
  (w.gh:ℤ)*(8+(if y.h then (y.d:ℤ) else 0))+
  (w.sm:ℤ)*(if y.i then (B.l:ℤ)+(y.d-1:ℤ)*y.u else (B.l:ℤ)-y.u)+
  (w.sj:ℤ)*(if y.i then (↑(10-B.l):ℤ)+(y.d-1:ℤ)*y.v else (↑(10-B.l):ℤ)-y.v)+
  (w.seen:ℤ)*(if 0 < B.c ∧ 0 < y.f ∧ ¬y.z then 1 else 0)

def slotCost (B : Spec) (y : Kind) (w : Rate) : ℤ :=
  if y.out then
    -(w.lh:ℤ)*y.q*y.nh-(w.lx:ℤ)*y.q*y.nx-
    (w.uh:ℤ)*(7-B.k-y.nh:ℤ)-(w.ux:ℤ)*(8-B.c-y.nx:ℤ)
  else 0

def pay (B : Spec) (y : Kind) (w : Rate) (v : Kind) : ℤ :=
  w.p*v.nh+w.q*v.ni+w.t*v.nx+w.u*(if y.i then 0 else (v.ni:ℤ)*v.u)+
  w.a*v.na+w.z*v.nz+
  (w.near:ℤ)*(if 8 ≤ y.d then (v.d:ℤ) else 0)+
  (w.fi:ℤ)*(if y.i then (v.f2:ℤ) else v.f)+
  (w.gh:ℤ)*(if y.h then (v.g2:ℤ) else v.g)-
  (w.sm:ℤ)*(if v.i then 0 else (v.u:ℤ))-
  (w.sj:ℤ)*(if v.i then 0 else (v.v:ℤ))-
  (w.seen:ℤ)*(if 0 < B.c ∧ 0 < y.f ∧ ¬y.z then (v.nz:ℤ) else 0)

def slotPay (B : Spec) (y : Kind) (w : Rate) (v : Kind) : ℤ :=
  if y.out then
    (w.lh:ℤ)*(if v.i then (v.p:ℤ)-B.k*v.v else 0)+
    (w.lx:ℤ)*(if v.i then (v.t:ℤ)-B.c*v.u else 0)+
    (w.uh:ℤ)*(if v.s=0 then 1 else 0)+(w.ux:ℤ)*(if v.s=2 then 1 else 0)
  else 0

def price (B : Spec) (r : Row) (y : Kind) := pay B r.y r.w y + slotPay B r.y r.w y

def affine (m a b : ℕ) : Bool :=
  (List.range 11).all fun l => decide (a*l ≤ b + m*l^2)

def testRow (B : Spec) (W : Global) (r : Row) : Bool :=
  decide ((r.y.i ∨ r.y.z ∨ 0 ≤ r.w.a) ∧ (r.y.i ∨ 0 ≤ r.w.z) ∧
    0 ≤ share B W r.y + oneCost B r.y r.w + slotCost B r.y r.w) &&
  affine W.mom r.w.lh r.w.uh && affine W.mom r.w.lx r.w.ux

def direct (B : Spec) (y w : Kind) : Bool :=
  ((w.s != 1) || (if w.u == 1 then y.u != 0 else y.v != 0)) &&
  (w.nh == 0 || y.p != 0) && (w.nx == 0 || y.t != 0) &&
  (y.s != 3 || w.nx == 0 || B.c == 0 || w.s == 4) &&
  (y.nh == 0 || w.d != 8 || Nat.ble (y.t+w.p) (w.q+6))

def touch (B : Spec) (y w : Kind) : Bool :=
  (y.s != 1 || w.s != 1) && (y.nh == 0 || w.nh == 0) &&
  (y.s != 4 || w.s != 4) &&
  Nat.ble (y.p+w.p) 7 && Nat.ble (y.q+w.q) 10 && Nat.ble (y.t+w.t) 8 &&
  (y.s == 1 || w.s == 1 || (Nat.ble (y.u+w.u) B.l && Nat.ble (y.v+w.v) (10-B.l))) &&
  (y.nx == 0 || w.nx == 0 || (Nat.ble (8-y.d+(8-w.d)) (4-B.r) &&
    (B.mode != 2 || y.p != 0 || w.p != 0))) &&
  Nat.ble (y.f+w.f) (B.r+2) && Nat.ble (y.g+w.g) 10 &&
  direct B y w && direct B w y

def testPair (B : Spec) (r t : Row) : Bool :=
  !(touch B r.y t.y) || decide (0 ≤ price B r t.y + price B t r.y)

def triangular (B : Spec) : List Row → Bool
  | [] => true
  | x::xs => (x::xs).all (testPair B x) && triangular B xs

def strip (B : Spec) : ℕ → List Row → Bool
  | 0, _ => true
  | _+1, [] => true
  | n+1, x::xs => (x::xs).all (testPair B x) && strip B n xs

lemma checkStrip (n : ℕ) {B : Spec} {xs : List Row}
    (a : strip B n xs = true) (b : triangular B (xs.drop n) = true) :
    triangular B xs = true := by
  induction n generalizing xs with
  | zero => simpa only [List.drop_zero] using b
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [strip,Bool.and_eq_true] at a
      rw [triangular,Bool.and_eq_true]
      exact ⟨a.1, ih a.2 b⟩

def test (B : Spec) (W : Global) (L : List Row) : Bool :=
  decide (budget B W < 0) && L.all (testRow B W) && triangular B L

end Charts
end TenSet

/- Interpretation of the finite checks. The price on an undirected edge
is the sum of its two directed prices. Those totals and the vertex
scores are all nonnegative. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical

def Certified (B : Spec) : Prop :=
  ∃ (W : Global) (L : List Row), L.map Row.y = types B ∧ test B W L = true

lemma pairwise_test {B : Spec} {L : List Row}
    (ok : triangular B L = true) {x y : Row} (a : x ∈ L) (b : y ∈ L) :
    testPair B x y = true ∨ testPair B y x = true := by
  induction L with
  | nil => simp at a
  | cons u us ih =>
    rw [triangular,Bool.and_eq_true,List.all_eq_true] at ok
    rcases List.mem_cons.mp a with e | a
    · subst x
      exact Or.inl (ok.1 y b)
    rcases List.mem_cons.mp b with e | b
    · subst y
      exact Or.inr (ok.1 x (List.mem_cons.mpr (Or.inr a)))
    exact ih ok.2 a b

def allowedRates (_B : Spec) (W : Global) (y : Kind) (w : Rate) : Prop :=
  (y.i ∨ y.z ∨ 0 ≤ w.a) ∧ (y.i ∨ 0 ≤ w.z) ∧
  (∀ j : ℕ, j ≤ 10 → w.lh*j ≤ w.uh+W.mom*j^2) ∧
  (∀ j : ℕ, j ≤ 10 → w.lx*j ≤ w.ux+W.mom*j^2)

def score (B : Spec) (W : Global) (y : Kind) (w : Rate) : ℤ :=
  share B W y + oneCost B y w + slotCost B y w

def invoice (B : Spec) (y : Kind) (w : Rate) (v : Kind) : ℤ :=
  pay B y w v + slotPay B y w v

lemma parseTest {B : Spec} {W : Global} {y : Kind} {w : Rate}
    (h : testRow B W ⟨y,w⟩ = true) :
    allowedRates B W y w ∧ 0 ≤ score B W y w := by
  have aff {m a b} (e : affine m a b = true) (j) (hj : j ≤ 10) :
      a*j ≤ b + m*j^2 := by
    exact of_decide_eq_true (List.all_eq_true.mp e j (List.mem_range.mpr (by omega)))
  rw [testRow,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨⟨h.1.1.1,h.1.1.2.1,aff h.1.2,aff h.2⟩,h.1.1.2.2⟩

lemma parsePair {B : Spec} {u v : Row} (e : touch B u.y v.y = true)
    (h : testPair B u v = true) : 0 ≤ price B u v.y + price B v u.y := by
  simpa only [testPair,e,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h

lemma charges {G : SimpleGraph V} [DecidableRel G.Adj] {B : Spec} (cert : Certified B)
    (kind : V → Kind)
    (all : ∀ x, kind x ∈ types B)
    (edges : ∀ x y, G.Adj x y → touch B (kind x) (kind y) = true) :
    ∃ (W : Global) (R : V → Rate),
      budget B W < 0 ∧ (∀ x, allowedRates B W (kind x) (R x)) ∧
      (∀ x, 0 ≤ score B W (kind x) (R x)) ∧
      (∀ x y, G.Adj x y → 0 ≤ invoice B (kind x) (R x) (kind y) +
        invoice B (kind y) (R y) (kind x)) := by
  obtain ⟨W,L,cover,ok⟩ := cert
  rw [test,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have found (x : V) : ∃ w, (⟨kind x,w⟩ : Row) ∈ L := by
    have h := all x
    rw [← cover,List.mem_map] at h
    obtain ⟨⟨y,w⟩,mem,e⟩ := h
    change y = kind x at e
    exact ⟨w,e ▸ mem⟩
  choose R hr using found
  have e (x) := parseTest (ok.1.2 _ (hr x))
  refine ⟨W,R,ok.1.1,fun x => (e x).1,fun x => (e x).2,?_⟩
  intro x y xy
  rcases pairwise_test ok.2 (hr x) (hr y) with q | q
  · exact parsePair (u:=⟨kind x,R x⟩) (v:=⟨kind y,R y⟩) (edges x y xy) q
  rw [add_comm]
  exact parsePair (u:=⟨kind y,R y⟩) (v:=⟨kind x,R x⟩) (edges y x xy.symm) q

lemma edgeSym (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℤ) :
    (∑ x, ∑ y ∈ G.neighborFinset x, f x y) =
      ∑ x, ∑ y ∈ G.neighborFinset x, f y x := by
  have e (g : V → V → ℤ) (x) : (∑ y ∈ G.neighborFinset x, g x y) =
      ∑ y, if G.Adj x y then g x y else 0 := by
    have h : univ.filter (G.Adj x) = G.neighborFinset x := by
      ext y
      simp
    rw [← sum_filter,h]
  rw [sum_congr rfl (fun x _ => e f x),
    sum_congr rfl (fun x _ => e (fun x y => f y x) x),sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [adj_comm G y x]

lemma edgeNonneg (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℤ)
    (hf : ∀ x y, G.Adj x y → 0 ≤ f x y + f y x) :
    0 ≤ ∑ x, ∑ y ∈ G.neighborFinset x, f x y := by
  have h : 0 ≤ ∑ x, ∑ y ∈ G.neighborFinset x, (f x y + f y x) :=
    sum_nonneg fun x _ => sum_nonneg fun y hy => hf x y ((G.mem_neighborFinset x y).mp hy)
  simp only [sum_add_distrib] at h
  rw [← edgeSym G f] at h
  omega

end Charts
end TenSet

/- The marked sets and the labels attached to the vertices. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

def mark (A : Block) (v : V) : ℕ := if v ∈ A then 1 else 0

structure Layout where
  B : Spec
  H : Block
  I : Block
  X : Block
  A : Block
  S : Block
  M : Block

namespace Layout

abbrev J (L : Layout) := L.I \ L.M
abbrev U (L : Layout) := L.H \ L.A
abbrev T (L : Layout) := L.X \ L.S
abbrev Y (L : Layout) := L.Iᶜ

def tag (L : Layout) (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Kind :=
  ⟨if v ∈ L.I then 1 else if v ∈ L.H then (if v ∈ L.A then 3 else 0)
     else if v ∈ L.S then 4 else 2,
   G.degree v, degIn G L.H v, degIn G L.I v, degIn G L.X v,
   if v ∈ L.I then mark L.M v else degIn G L.M v⟩

end Layout

structure Sound (G : SimpleGraph V) [DecidableRel G.Adj] (L : Layout) : Prop where
  C : Scene G L.H L.I L.X 97 L.B.r
  r2 : 2 ≤ L.B.r
  ms : L.M ⊆ L.I
  az : L.A ⊆ L.H
  sz : L.S ⊆ L.X
  ac : L.A.card = L.B.k
  sc : L.S.card = L.B.c
  mc : L.M.card = L.B.l
  kc : L.B.k ≤ 1
  lc : 2 ≤ L.B.l ∧ L.B.l ≤ 5
  l2 : L.B.l=2 → L.B.c=1
  stableS : stable G L.S
  aI : ∀ a ∈ L.A, G.neighborFinset a ∩ L.I = L.J
  sI : ∀ z ∈ L.S, G.neighborFinset z ∩ L.I = L.M
  aX : 0 < L.B.c → ∀ a ∈ L.A, G.neighborFinset a ∩ L.X = L.S
  minH : ∀ h ∈ L.H, L.B.low ≤ degIn G L.X h
  minQ : ∀ x ∈ L.X, L.B.qt ≤ degIn G L.I x
  full : 0 < L.B.c → (∑ z ∈ L.S, profit G L.I z) = L.B.r
  tight : 0 < L.B.c → ∀ x ∈ L.T, G.degree x = 8
  positive : L.B.mode = 1 → ∀ x ∈ L.X, 0 < degIn G L.H x
  witness : L.B.mode = 2 → ∃ z ∈ L.X, degIn G L.H z = 0

lemma markSum (A : Block) : (∑ v, (mark A v : ℤ)) = (A.card : ℤ) := by
  simp [mark]

lemma onSet (A : Block) (f : V → ℤ) :
    (∑ v, (mark A v : ℤ)*f v) = ∑ v ∈ A, f v := by
  simp only [mark,ite_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,one_mul,zero_mul]
  rw [← sum_filter]
  simp

lemma countMark (A W : Block) : (∑ y ∈ W, (mark A y : ℤ)) = ((W ∩ A).card : ℤ) := by
  have e : (∑ y ∈ W, mark A y) = (W ∩ A).card := by
    unfold mark
    rw [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one]
  rw [← e,Nat.cast_sum]

lemma markMinus (A W : Block) (d : W ⊆ A) (v) : mark (A \ W) v + mark W v = mark A v := by
  by_cases h : v ∈ W
  · simp [mark,h,d h]
  simp [mark,h]

namespace Sound

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout}

lemma hTag (F : Sound G L) (v) : (L.tag G v).h ↔ v ∈ L.H := by
  have t : v ∈ L.H → v ∉ L.I := fun b => Finset.disjoint_left.mp F.C.dis.1 b
  simp only [Layout.tag,Kind.h]
  split_ifs <;> simp_all

lemma iTag (_F : Sound G L) (v) : (L.tag G v).i ↔ v ∈ L.I := by
  simp only [Layout.tag,Kind.i]
  split_ifs <;> simp_all

lemma xTag (F : Sound G L) (v) : (L.tag G v).x ↔ v ∈ L.X := by
  simp only [Layout.tag,Kind.x,F.C.ex,mem_sdiff,mem_compl]
  split_ifs <;> simp_all

lemma aTag (F : Sound G L) (v) : (L.tag G v).a ↔ v ∈ L.A := by
  have t : v ∈ L.A → v ∈ L.H := fun h => F.az h
  have n : v ∈ L.H → v ∉ L.I := fun b => Finset.disjoint_left.mp F.C.dis.1 b
  simp only [Layout.tag,Kind.a]
  split_ifs <;> simp_all

lemma zTag (F : Sound G L) (v) : (L.tag G v).z ↔ v ∈ L.S := by
  have t : v ∈ L.S → v ∈ L.X := fun h => F.sz h
  have n : v ∈ L.X → v ∉ L.H := fun b => Finset.disjoint_left.mp F.C.dis.2.1.symm b
  have m : v ∈ L.X → v ∉ L.I := fun b => Finset.disjoint_left.mp F.C.dis.2.2.symm b
  simp only [Layout.tag,Kind.z]
  split_ifs <;> simp_all

lemma uTag (F : Sound G L) (v) : (L.tag G v).s=0 ↔ v ∈ L.U := by
  have n : v ∈ L.H → v ∉ L.I := fun b => Finset.disjoint_left.mp F.C.dis.1 b
  simp only [Layout.tag,Layout.U,mem_sdiff]
  split_ifs <;> simp_all

lemma tTag (F : Sound G L) (v) : (L.tag G v).s=2 ↔ v ∈ L.T := by
  simp only [Layout.tag,Layout.T,F.C.ex,mem_sdiff,mem_compl]
  split_ifs <;> simp_all

lemma outTag (F : Sound G L) (v) : (L.tag G v).out ↔ v ∈ L.U ∪ L.T := by
  rw [Kind.out,F.uTag,F.tTag,mem_union]

lemma counts (F : Sound G L) (v) :
    (L.tag G v).nh = mark L.H v ∧ (L.tag G v).ni = mark L.I v ∧
    (L.tag G v).nx = mark L.X v ∧ (L.tag G v).na = mark L.A v ∧
    (L.tag G v).nz = mark L.S v := by
  simp only [Kind.nh,Kind.ni,Kind.nx,Kind.na,Kind.nz,
    F.hTag,F.iTag,F.xTag,F.aTag,F.zTag,mark,and_self]

lemma lcJ (F : Sound G L) : L.J.card = 10-L.B.l := by
  rw [Layout.J,card_sdiff_of_subset F.ms,F.mc,F.C.ic]

lemma uLabel (_F : Sound G L) {y} (h : y ∉ L.I) :
    (L.tag G y).u = degIn G L.M y := by
  simp only [Layout.tag,if_neg h]

lemma vLabel (F : Sound G L) {y} (h : y ∉ L.I) :
    (L.tag G y).v = degIn G L.J y := by
  rw [Kind.v,if_neg (mt (F.iTag y).mp h),F.uLabel h]
  change degIn G L.I y - degIn G L.M y = degIn G L.J y
  have t : degIn G L.I y = degIn G L.M y + degIn G L.J y :=
    (decompose G L.I L.M F.ms y).symm
  omega

lemma groupU (_F : Sound G L) {i} (h : i ∈ L.I) :
    (L.tag G i).u = mark L.M i := by
  simp only [Layout.tag,if_pos h]

lemma groupV (F : Sound G L) {i} (h : i ∈ L.I) :
    (L.tag G i).v = mark L.J i := by
  rw [Kind.v,if_pos ((F.iTag i).mpr h),F.groupU h]
  have z := markMinus L.I L.M F.ms i
  have u : mark L.I i = 1 := if_pos h
  change mark L.J i + mark L.M i = mark L.I i at z
  omega

lemma fLabel (F : Sound G L) (y) :
    (L.tag G y).f = if y ∈ L.I then 0 else profit G L.I y := by
  rw [Kind.f]
  simp only [F.iTag]
  rfl

lemma gLabel (F : Sound G L) (y) :
    (L.tag G y).g = if y ∈ L.H then 0 else profit G L.H y := by
  rw [Kind.g]
  simp only [F.hTag]
  rfl

end Sound
end Charts
end TenSet

/- Selection of the distinguished sets and the fourteen cases. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

inductive Ready : Spec → Prop where
  | c210 : Ready ⟨2,2,0,1,1,2,0⟩
  | c220 : Ready ⟨2,3,1,2,2,3,0⟩
  | c230 : Ready ⟨2,4,1,0,3,3,0⟩
  | c240 : Ready ⟨2,5,1,0,4,3,0⟩
  | c310 : Ready ⟨3,2,0,1,1,2,0⟩
  | c320 : Ready ⟨3,3,1,2,2,3,0⟩
  | c330 : Ready ⟨3,4,1,0,3,3,0⟩
  | c340 : Ready ⟨3,5,1,0,4,3,0⟩
  | c400 : Ready ⟨4,2,1,1,1,2,0⟩
  | c410 : Ready ⟨4,2,0,1,2,2,0⟩
  | c420 : Ready ⟨4,3,1,2,2,3,0⟩
  | c431 : Ready ⟨4,4,1,0,3,3,1⟩
  | c432 : Ready ⟨4,4,1,0,3,3,2⟩
  | c440 : Ready ⟨4,5,1,0,4,3,0⟩

variable {G : SimpleGraph V} [DecidableRel G.Adj] {H I X S : Block} {r : ℕ}

/-- A marked singleton of I-degree two, or a marked independent pair of
I-degree three, uses up both the cut slack and the degree deficit on X. -/
lemma exhaust (C : Scene G H I X 97 r) (sub : S ⊆ X) (si : stable G S)
    (small : S.card=1 ∨ S.card=2) (same : ∀ z ∈ S, degIn G I z = S.card+1) :
    (∑ z ∈ S, profit G I z) = r ∧ ∀ x ∈ X \ S, G.degree x = 8 := by
  have dj := C.dis.2.2.mono_right sub
  have d := subsetDebt G C.eight sub
  rw [C.xc,C.xh] at d
  have q : 2 * (∑ z ∈ S, degIn G I z) + 4 = S.card*8 := by
    rw [sum_congr rfl same,sum_const,smul_eq_mul]
    rcases small with e | e <;> rw [e]
  have e := C.ih
  have a := transfer_pos G C.cap I S C.ii si dj
  have b := transfer G C.cap I S C.ii si dj
  have u : wt G S ≤ (∑ z ∈ S, profit G I z) + 2 * ∑ z ∈ S, degIn G I z := by
    unfold wt profit
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun z _ => by omega
  change wt G I + 26 + (∑ z ∈ S, profit G I z) ≤ _ at a
  refine ⟨by omega,?_⟩
  intro x hx
  have g : (∑ z ∈ X \ S, (8-G.degree z)) + (∑ z ∈ S, (8-G.degree z)) =
      (∑ z ∈ X, (8-G.degree z)) := sum_sdiff sub
  rw [C.xDebt] at g
  have f := totalDebt G (A:=S) (fun z hz => C.eight z (sub hz))
  have l := single_le_sum (f:=fun z => 8-G.degree z) (fun _ _ => Nat.zero_le _) hx
  have o := C.eight x (mem_sdiff.mp hx).1
  omega

lemma readyInfo {B : Spec} (D : Ready B) :
    2 ≤ B.r ∧ B.k ≤ 1 ∧ (2 ≤ B.l ∧ B.l ≤ 5) ∧ (B.l=2 → B.c=1) ∧
    (0 < B.c → (B.c=1 ∨ B.c=2) ∧ B.l=B.c+1) := by
  cases D <;> decide

lemma assemble {A M : Block} {B : Spec} (D : Ready B) (C : Scene G H I X 97 B.r)
    (ms : M ⊆ I) (az : A ⊆ H) (sz : S ⊆ X)
    (ac : A.card=B.k) (sc : S.card=B.c) (mc : M.card=B.l)
    (stableS : stable G S)
    (aI : ∀ a ∈ A, G.neighborFinset a ∩ I = I \ M)
    (sI : ∀ z ∈ S, G.neighborFinset z ∩ I = M)
    (aX : 0 < B.c → ∀ a ∈ A, G.neighborFinset a ∩ X = S)
    (minH : ∀ h ∈ H, B.low ≤ degIn G X h) (minQ : ∀ x ∈ X, B.qt ≤ degIn G I x)
    (positive : B.mode = 1 → ∀ x ∈ X, 0 < degIn G H x)
    (witness : B.mode = 2 → ∃ z ∈ X, degIn G H z = 0) :
    ∃ L, Ready L.B ∧ Sound G L := by
  obtain ⟨r2,kc,lc,l2,info⟩ := readyInfo D
  have ok (cp : 0 < B.c) :
      (∑ z ∈ S, profit G I z) = B.r ∧ ∀ x ∈ X \ S, G.degree x = 8 := by
    obtain ⟨cs,lc'⟩ := info cp
    apply exhaust C sz stableS (sc.symm ▸ cs)
    intro z hz
    rw [degIn,sI z hz,mc,sc,lc']
  exact ⟨⟨B,H,I,X,A,S,M⟩,D,C,r2,ms,az,sz,ac,sc,mc,kc,lc,l2,stableS,aI,sI,aX,minH,minQ,
    fun h => (ok h).1,fun h => (ok h).2,positive,witness⟩

lemma oneSmall (C : Scene G H I X 97 r) {x} (hx : x ∈ X) (q : degIn G I x = 2)
    {low} (D : Ready ⟨r,2,0,1,low,2,0⟩) (minH : ∀ h ∈ H, low ≤ degIn G X h) :
    ∃ L, Ready L.B ∧ Sound G L := by
  refine assemble (A:=∅) (S:={x}) (M:=G.neighborFinset x ∩ I) D C inter_subset_right
    (empty_subset _) (singleton_subset_iff.mpr hx) rfl (card_singleton _) q
    (by simp [stable]) (by simp) (by simp) (by simp) minH C.xTwo ?_ ?_ <;> simp

lemma markRow (C : Scene G H I X 97 r) {h t c qt mode} (hh : h ∈ H) (eq : degIn G X h = t)
    (minH : ∀ a ∈ H, t ≤ degIn G X a)
    (minQ : ∀ x ∈ X, qt ≤ degIn G I x) (pair : 0 < c → c=t ∧ qt=t+1)
    (D : Ready ⟨r,t+1,1,c,t,qt,mode⟩)
    (positive : mode = 1 → ∀ x ∈ X, 0 < degIn G H x)
    (witness : mode = 2 → ∃ z ∈ X, degIn G H z = 0) :
    ∃ L, Ready L.B ∧ Sound G L := by
  let M := I \ G.neighborFinset h
  let S := if 0 < c then G.neighborFinset h ∩ X else ∅
  obtain ⟨_,restr,sz⟩ := highRow G C.tf C.sat C.sub C.ex C.hi C.ii C.ic C.nine h hh
  have mc : M.card = t+1 := sz.trans (congrArg (· + 1) eq)
  have ss : S ⊆ G.neighborFinset h ∩ X := by unfold S; split <;> simp
  have sc : S.card = c := by
    unfold S
    split
    · rename_i cp
      exact eq.trans (pair cp).1.symm
    · simp_all
  refine assemble (A:={h}) D C sdiff_subset (singleton_subset_iff.mpr hh)
    (ss.trans inter_subset_right) (card_singleton _) sc mc
    (fun x hx y hy => independent_neighbors G C.tf h x (mem_inter.mp (ss hx)).1 y
      (mem_inter.mp (ss hy)).1) ?_ ?_ ?_ minH minQ positive witness
  · intro a ha
    rw [mem_singleton.mp ha]
    ext i
    simp only [mem_inter,mem_sdiff]
    tauto
  · intro z hz
    have cp : 0 < c := sc ▸ card_pos.mpr ⟨z,hz⟩
    refine eq_of_subset_of_card_le (restr z (ss hz)) ?_
    have d := minQ z (mem_inter.mp (ss hz)).2
    rw [(pair cp).2] at d
    exact mc.le.trans d
  · intro cp a ha
    rw [mem_singleton.mp ha]
    exact (if_pos cp).symm

lemma minSmall (C : Scene G H I X 97 r) :
    ∃ h ∈ H, degIn G X h ≤ 4 ∧ ∀ a ∈ H, degIn G X h ≤ degIn G X a := by
  obtain ⟨h,hh,hm⟩ := exists_min_image H (degIn G X) (card_pos.mp (by rw [C.hc]; decide))
  refine ⟨h,hh,?_,hm⟩
  have a := sum_le_sum hm
  rw [sum_const,smul_eq_mul,C.hc,C.pSum] at a
  have b := C.tSum
  rw [C.xh] at b
  have d := C.qMinusP
  rw [C.dSum] at d
  have z := C.choices
  omega

/-- A smallest H-row has one to four neighbors in X. If a column of
I-degree two exists we can mark the column itself. In the last slack
case we first mark an H-row of size one if there is such a row. -/
theorem classify (C : Scene G H I X 97 r) (r2 : 2 ≤ r) (r4 : r ≤ 4) :
    ∃ L, Ready L.B ∧ Sound G L := by
  obtain ⟨h,hh,le,minh⟩ := minSmall C
  have pos := (C.hMin h hh).1
  have casesr : r=2 ∨ r=3 ∨ r=4 := by omega
  by_cases small : ∃ x ∈ X, degIn G I x = 2
  · obtain ⟨x,hx,q⟩ := small
    have low (a) (ha : a ∈ H) := (C.hMin a ha).1
    rcases casesr with e | e | e <;> subst r
    · exact oneSmall C hx q Ready.c210 low
    · exact oneSmall C hx q Ready.c310 low
    by_cases one : degIn G X h = 1
    · rw [one] at minh
      exact markRow C hh one minh C.xTwo (by decide) Ready.c400 (by simp) (by simp)
    exact oneSmall C hx q Ready.c410 (fun a ha => (by omega : 2 ≤ degIn G X h).trans (minh a ha))
  have qt (x) (hx : x ∈ X) : 3 ≤ degIn G I x := by
    have n : degIn G I x ≠ 2 := fun e => small ⟨x,hx,e⟩
    have two := C.xTwo x hx
    omega
  obtain ⟨cp,sub,sz⟩ := highRow G C.tf C.sat C.sub C.ex C.hi C.ii C.ic C.nine h hh
  obtain ⟨x,hx⟩ := card_pos.mp cp
  have a : 3 ≤ degIn G X h + 1 :=
    (qt x (mem_inter.mp hx).2).trans ((card_le_card (sub x hx)).trans_eq sz)
  have opts : degIn G X h = 2 ∨ degIn G X h = 3 ∨ degIn G X h = 4 := by omega
  rcases opts with e | e | e <;> rw [e] at minh
  · have D : Ready ⟨r,3,1,2,2,3,0⟩ := by
      rcases casesr with u | u | u <;> subst r <;> constructor
    exact markRow C hh e minh qt (by decide) D (by simp) (by simp)
  · rcases casesr with u | u | u <;> subst r
    · exact markRow C hh e minh qt (by decide) Ready.c230 (by simp) (by simp)
    · exact markRow C hh e minh qt (by decide) Ready.c330 (by simp) (by simp)
    by_cases zero : ∃ z ∈ X, degIn G H z = 0
    · exact markRow C hh e minh qt (by decide) Ready.c432 (by simp) (fun _ => zero)
    exact markRow C hh e minh qt (by decide) Ready.c431
      (fun _ z hz => Nat.pos_of_ne_zero (fun e => zero ⟨z,hz,e⟩)) (by simp)
  · have D : Ready ⟨r,5,1,0,4,3,0⟩ := by
      rcases casesr with u | u | u <;> subst r <;> constructor
    exact markRow C hh e minh qt (by decide) D (by simp) (by simp)

end Charts
end TenSet

/- Counting neighbors in the marked parts. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout}

lemma inCount (D : Block) (v) : degIn G D v ≤ D.card := card_le_card inter_subset_right

lemma subCount {D E : Block} (d : E ⊆ D) (v) : degIn G E v ≤ degIn G D v :=
  card_le_card (inter_subset_inter_left d)

lemma avoidCount {D E : Block} (d : E ⊆ D) (v) (z : degIn G E v = 0) :
    degIn G D v + E.card ≤ D.card := by
  have a : degIn G E v + degIn G (D \ E) v = degIn G D v := decompose G D E d v
  have b := inCount (G:=G) (D \ E) v
  rw [card_sdiff_of_subset d] at b
  have c := card_le_card d
  omega

lemma adjCount {x y} (e : G.Adj x y) {A : Block} (h : y ∈ A) :
    0 < degIn G A x :=
  card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr e,h⟩⟩

lemma eqCount {D I M : Block} {x} (xi : x ∈ I)
    (sets : ∀ a ∈ D, G.neighborFinset a ∩ I = M) :
    degIn G D x = D.card * mark M x := by
  have eq (a) (ha : a ∈ D) : entry G x a = mark M x := by
    have same : x ∈ M ↔ G.Adj x a := by
      rw [← sets a ha]
      simp only [mem_inter,xi, and_true,mem_neighborFinset,adj_comm G a x]
    simp only [entry,mark,same]
  rw [← entry_sum,sum_congr rfl eq,sum_const,smul_eq_mul]

namespace Sound

lemma hOut (F : Sound G L) {h} (hh : h ∈ L.H) : h ∉ L.I :=
  Finset.disjoint_left.mp F.C.dis.1 hh

lemma xOut (F : Sound G L) {x} (hx : x ∈ L.X) : x ∉ L.I :=
  Finset.disjoint_left.mp F.C.dis.2.2.symm hx

lemma xLow (F : Sound G L) {x} (hx : x ∈ L.X) : x ∉ L.H :=
  Finset.disjoint_left.mp F.C.dis.2.1.symm hx

lemma sOut (F : Sound G L) {z} (hz : z ∈ L.S) : z ∉ L.I := F.xOut (F.sz hz)

lemma onA (F : Sound G L) {i} (hi : i ∈ L.I) :
    degIn G L.A i = L.B.k * mark L.J i :=
  (eqCount hi F.aI).trans (by rw [F.ac])

lemma onS (F : Sound G L) {i} (hi : i ∈ L.I) :
    degIn G L.S i = L.B.c * mark L.M i :=
  (eqCount hi F.sI).trans (by rw [F.sc])

lemma onZ (F : Sound G L) {z} (hz : z ∈ L.S) : degIn G L.A z = L.B.k := by
  have cp : 0 < L.B.c := F.sc ▸ card_pos.mpr ⟨z,hz⟩
  rw [eqCount (F.sz hz) (F.aX cp),F.ac,mark,if_pos hz,mul_one]

lemma markA (F : Sound G L) {a} (ha : a ∈ L.A) :
    degIn G L.I a = 10-L.B.l ∧ degIn G L.J a = 10-L.B.l ∧
    degIn G L.M a = 0 ∧ degIn G L.X a = L.B.l - 1 := by
  have d : degIn G L.I a = 10-L.B.l := by rw [degIn,F.aI a ha,F.lcJ]
  have e : L.J ⊆ G.neighborFinset a := by rw [← F.aI a ha]; exact inter_subset_left
  have j : degIn G L.J a = 10-L.B.l := by
    rw [degIn,inter_eq_right.mpr e,F.lcJ]
  have m : degIn G L.M a + degIn G L.J a = degIn G L.I a := decompose G L.I L.M F.ms a
  have p := F.C.hParts a (F.az ha)
  have l := F.lc
  exact ⟨d,j,by omega,by omega⟩

lemma markZ (F : Sound G L) {z} (hz : z ∈ L.S) :
    degIn G L.I z = L.B.l ∧ degIn G L.M z = L.B.l ∧ degIn G L.J z = 0 := by
  have d : degIn G L.I z = L.B.l := by rw [degIn,F.sI z hz,F.mc]
  have e : L.M ⊆ G.neighborFinset z := by rw [← F.sI z hz]; exact inter_subset_left
  have m : degIn G L.M z = L.B.l := by rw [degIn,inter_eq_right.mpr e,F.mc]
  have j : degIn G L.M z + degIn G L.J z = degIn G L.I z := decompose G L.I L.M F.ms z
  exact ⟨d,m,by omega⟩

lemma avoidA (F : Sound G L) {y} (p : 0 < degIn G L.J y) :
    degIn G L.A y = 0 := by
  by_contra! no
  obtain ⟨a,ma⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
  obtain ⟨ya,ha⟩ := mem_inter.mp ma
  have h := opposite_count G F.C.tf L.J ((G.mem_neighborFinset y a).mp ya)
  rw [(F.markA ha).2.1,F.lcJ] at h
  omega

lemma avoidS (F : Sound G L) {y} (p : 0 < degIn G L.M y) :
    degIn G L.S y = 0 := by
  by_contra! no
  obtain ⟨z,mz⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
  obtain ⟨yz,hz⟩ := mem_inter.mp mz
  have h := opposite_count G F.C.tf L.M ((G.mem_neighborFinset y z).mp yz)
  rw [(F.markZ hz).2.1,F.mc] at h
  omega

lemma onlyS (F : Sound G L) (cp : 0 < L.B.c) {y} (hy : y ∉ L.I) (ys : y ∉ L.S) :
    degIn G L.A y = 0 := by
  by_contra! no
  obtain ⟨a,ma⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
  obtain ⟨ya,ha⟩ := mem_inter.mp ma
  have ay := ((G.mem_neighborFinset y a).mp ya).symm
  have hx : y ∈ L.X := by
    rw [F.C.ex]
    exact mem_sdiff.mpr ⟨mem_compl.mpr (fun h => F.C.hi a (F.az ha) y h ay),hy⟩
  apply ys
  rw [← F.aX cp a ha]
  exact mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr ay,hx⟩

lemma moreI (F : Sound G L) {y} (hy : y ∉ L.I) : 0 < degIn G L.I y := by
  have d := mem_compl.mpr hy
  rw [F.C.splitI,mem_union] at d
  rcases d with d | d
  · have a := F.C.hMax y d
    have b := F.C.hParts y d
    omega
  · exact lt_of_lt_of_le (by decide : 0 < 2) (F.C.xTwo y d)

lemma remainingI (F : Sound G L) (cp : 0 < L.B.c) (kp : 0 < L.B.k)
    {y} (hy : y ∉ L.I) (ys : y ∉ L.S) : 0 < degIn G L.J y := by
  obtain ⟨a,ha⟩ := card_pos.mp (F.ac.symm ▸ kp)
  by_contra! no
  have p := F.moreI hy
  have j : degIn G L.M y + degIn G L.J y = degIn G L.I y := decompose G L.I L.M F.ms y
  have ss := F.avoidS (y:=y) (by omega)
  have aa := F.onlyS cp hy ys
  have ne : y ≠ a := by
    intro e
    subst y
    have v := (F.markA ha).2.1
    have l := F.lc
    omega
  obtain ⟨b,yb,ab⟩ := F.C.sat y a ne (fun e => (Nat.ne_of_gt (adjCount e ha)) aa)
  have u := (G.mem_neighborFinset a b).mpr ab
  have d := all_outside G L.H F.C.hi a (F.az ha) u
  rw [F.C.splitH,mem_union] at d
  rcases d with d | d
  · have bj : b ∈ L.J := by rw [← F.aI a ha]; exact mem_inter.mpr ⟨u,d⟩
    exact (not_lt.mpr no) (adjCount yb bj)
  · have bs : b ∈ L.S := by rw [← F.aX cp a ha]; exact mem_inter.mpr ⟨u,d⟩
    exact (Nat.ne_of_gt (adjCount yb bs)) ss

end Sound
end Charts
end TenSet

/- Further restrictions forced by cut slack and the total degree deficit. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

namespace Sound

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout}

lemma hitsS (F : Sound G L) {y} (cp : 0 < L.B.c) (hy : y ∉ L.I) (ys : y ∉ L.S)
    (pos : 0 < profit G L.I y) : 0 < degIn G L.S y := by
  by_contra! no
  have si : stable G (insert y L.S) := by
    intro x hx z hz a
    rcases mem_insert.mp hx with rfl | xS <;> rcases mem_insert.mp hz with rfl | zS
    · exact a.ne rfl
    · exact (not_lt.mpr no) (adjCount a zS)
    · exact (not_lt.mpr no) (adjCount a.symm xS)
    · exact F.stableS x xS z zS a
  have dj : Disjoint L.I (insert y L.S) := by
    refine Finset.disjoint_left.mpr fun x xi hx => ?_
    rcases mem_insert.mp hx with rfl | xs
    · contradiction
    · exact F.sOut xs xi
  have w := transfer_pos G F.C.cap L.I _ F.C.ii si dj
  change wt G L.I + 26 + (∑ z ∈ insert y L.S, profit G L.I z) ≤ _ at w
  rw [sum_insert ys,F.full cp,← F.C.ih] at w
  omega

lemma afterS (F : Sound G L) {y} (l : L.B.l=2) (hy : y ∉ L.I) (ys : y ∉ L.S) :
    profit G L.I y ≤ 2 := by
  have c := F.l2 l
  obtain ⟨z,e⟩ := card_eq_one.mp (F.sc.trans c)
  have f := F.full (by omega)
  rw [e,sum_singleton] at f
  have hz : z ∈ L.S := by rw [e]; exact mem_singleton_self _
  have a := gainPair G F.C.cap F.C.ii F.C.ih hy (F.sOut hz) (fun u => ys (u ▸ hz))
  omega

lemma noTwo (F : Sound G L) (l : L.B.l=2) {y} (hy : y ∈ L.X) (ys : y ∉ L.S) :
    degIn G L.I y ≠ 2 := by
  have f := F.afterS l (F.xOut hy) ys
  have d := F.tight (by rw [F.l2 l]; decide) y (mem_sdiff.mpr ⟨hy,ys⟩)
  unfold profit at f
  omega

def debt (G : SimpleGraph V) [DecidableRel G.Adj] (L : Layout) (v : V) :=
  (if v ∈ L.I then 7-G.degree v else 0) + (if v ∈ L.X then 8-G.degree v else 0)

lemma debtSum (F : Sound G L) : (∑ v, debt G L v) = 3 := by
  have a := F.C.iDebt
  have b := F.C.xDebt
  have c := F.C.choices
  simp only [debt,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]
  omega

lemma debtD (F : Sound G L) (v) : G.degree v + debt G L v + mark L.I v = 8 + mark L.H v := by
  by_cases i : v ∈ L.I
  · have h := mem_compl.mp (F.C.sub i)
    have x := Finset.disjoint_left.mp F.C.dis.2.2 i
    have d := F.C.seven v i
    simp only [debt,mark,if_pos i,if_neg h,if_neg x]
    omega
  by_cases h : v ∈ L.H
  · have x := Finset.disjoint_left.mp F.C.dis.2.1 h
    simp [debt,mark,h,i,x,F.C.nine v h]
  have x : v ∈ L.X := by rw [F.C.ex]; exact mem_sdiff.mpr ⟨mem_compl.mpr h,i⟩
  have d := F.C.eight v x
  simp only [debt,mark,if_neg i,if_neg h,if_pos x]
  omega

lemma debtN (F : Sound G L) (v) :
    wt G (G.neighborFinset v) + (∑ y ∈ G.neighborFinset v, debt G L y) + degIn G L.I v =
    G.degree v * 8 + degIn G L.H v := by
  have count (D : Block) : (∑ y ∈ G.neighborFinset v, mark D y) = degIn G D v := by
    unfold mark degIn
    rw [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one]
  have t := sum_congr (s₁:=G.neighborFinset v) rfl fun y _ => F.debtD y
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    card_neighborFinset_eq_degree,count,count] at t
  exact t

lemma bound8 (F : Sound G L) {v} (dv : G.degree v = 8) :
    degIn G L.H v ≤ degIn G L.I v + (∑ y ∈ G.neighborFinset v, debt G L y) := by
  have t := F.debtN v
  have w := (F.C.lim v).2 dv
  rw [F.C.edges] at w
  omega

lemma onEight (F : Sound G L) {v} (dv : G.degree v = 8) :
    degIn G L.H v ≤ degIn G L.I v + 3 :=
  (F.bound8 dv).trans (Nat.add_le_add_left
    ((sum_le_sum_of_subset (subset_univ _)).trans_eq F.debtSum) _)

lemma withNine (F : Sound G L) {h v} (hh : h ∈ L.H) (dv : G.degree v = 8)
    (e : G.Adj h v) : degIn G L.X h + degIn G L.H v ≤ degIn G L.I v + 6 := by
  have a := F.bound8 dv
  have b := F.debtN h
  have w := (F.C.lim h).1 (F.C.nine h hh)
  rw [F.C.edges] at w
  rw [F.C.nine h hh,apart G L.H F.C.hi hh] at b
  have d := F.C.hParts h hh
  have p := sum_le_sum_of_subset (f:=debt G L)
    (subset_univ (G.neighborFinset h ∪ G.neighborFinset v))
  rw [sum_union (opposite G F.C.tf e),F.debtSum] at p
  change (∑ y ∈ G.neighborFinset h, debt G L y) + (∑ y ∈ G.neighborFinset v, debt G L y) ≤ 3 at p
  omega

end Sound
end Charts
end TenSet

/- Completeness of the lists of possible degrees. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

lemma memInterval {a b k : ℕ} (p : a ≤ k) (q : k ≤ b) : k ∈ interval a b := by
  simp only [interval,List.mem_filter,List.mem_range,decide_eq_true_eq]
  omega

lemma markRange (A : Block) (v) : mark A v = 0 ∨ mark A v = 1 := by
  unfold mark
  split <;> simp

namespace Sound

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout}

lemma inRange (F : Sound G L) (y) :
    degIn G L.M y ∈ interval (degIn G L.I y - (10-L.B.l)) (min (degIn G L.I y) L.B.l) := by
  have t : degIn G L.M y + degIn G L.J y = degIn G L.I y := decompose G L.I L.M F.ms y
  have a := inCount (G:=G) L.J y
  have b := inCount (G:=G) L.M y
  rw [F.lcJ] at a
  rw [F.mc] at b
  apply memInterval <;> omega

lemma rangeH (F : Sound G L) {h} (hh : h ∈ L.H) :
    L.tag G h ∈ candidates L.B (L.tag G h).s := by
  have e := (F.hTag h).mpr hh
  have t := F.C.hParts h hh
  have b := F.C.hMax h hh
  have r := F.inRange h
  have i : 9 - degIn G L.X h = degIn G L.I h := by omega
  rw [candidates,if_pos e,List.mem_flatMap]
  refine ⟨_,memInterval (F.minH h hh) (by omega),?_⟩
  rw [i,List.mem_map]
  refine ⟨_,r,?_⟩
  simp only [Layout.tag,if_neg (F.hOut hh),apart G L.H F.C.hi hh,F.C.nine h hh]

lemma rangeI (F : Sound G L) {i} (hi : i ∈ L.I) :
    L.tag G i ∈ candidates L.B (L.tag G i).s := by
  have d := F.C.iFloor i hi
  have t := F.C.iParts i hi
  have p : G.degree i - degIn G L.H i = degIn G L.X i := by omega
  have e : (L.tag G i).s = 1 := (F.iTag i).mpr hi
  rw [e,candidates,if_neg (by decide),if_pos rfl,List.mem_flatMap]
  refine ⟨_,memInterval (by omega) (F.C.seven i hi),?_⟩
  rw [List.mem_flatMap]
  refine ⟨degIn G L.H i,List.mem_range.mpr (by omega),?_⟩
  rcases markRange L.M i with v | v <;>
    simp [p,Layout.tag,hi,apart G L.I F.C.ii hi,v]

lemma rangeX (F : Sound G L) {x} (hx : x ∈ L.X) :
    L.tag G x ∈ candidates L.B (L.tag G x).s := by
  have f := F.C.xFloor x hx
  have d := F.C.xAll x
  have t : G.degree x - degIn G L.H x - degIn G L.I x = degIn G L.X x := by omega
  have h : ¬ (L.tag G x).h := mt (F.hTag x).mp (F.xLow hx)
  have i : ¬ (L.tag G x).i := mt (F.iTag x).mp (F.xOut hx)
  rw [candidates,if_neg h,if_neg i,List.mem_flatMap]
  refine ⟨_,memInterval (by omega) (F.C.eight x hx),?_⟩
  rw [List.mem_flatMap]
  refine ⟨_,memInterval (F.minQ x hx) (by omega),?_⟩
  rw [List.mem_flatMap]
  refine ⟨degIn G L.H x,List.mem_range.mpr (by omega),?_⟩
  rw [List.mem_map]
  refine ⟨_,F.inRange x,?_⟩
  simp only [Layout.tag,t,if_neg (F.xOut hx)]

lemma possible (F : Sound G L) (y) : L.tag G y ∈ (List.range 5).flatMap (candidates L.B) := by
  rw [List.mem_flatMap]
  refine ⟨(L.tag G y).s,List.mem_range.mpr ?_,?_⟩
  · simp only [Layout.tag]
    split_ifs <;> decide
  by_cases i : y ∈ L.I
  · exact F.rangeI i
  have j := mem_compl.mpr i
  rw [F.C.splitI,mem_union] at j
  exact j.elim (fun h => F.rangeH h) (fun x => F.rangeX x)

end Sound
end Charts
end TenSet

/- Every vertex is on the checked list for its case. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

namespace Sound

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout}

lemma fixedRows (F : Sound G L) {i} (hi : i ∈ L.I) :
    L.B.k * mark L.J i ≤ degIn G L.H i ∧ degIn G L.H i + L.B.k * mark L.M i ≤ 7 ∧
    L.B.c * mark L.M i ≤ degIn G L.X i ∧ degIn G L.X i + L.B.c * mark L.J i ≤ 8 := by
  have t : mark L.J i + mark L.M i = 1 :=
    (markMinus L.I L.M F.ms i).trans (if_pos hi)
  have g : degIn G L.A i + degIn G L.U i = degIn G L.H i := decompose G L.H L.A F.az i
  have f : degIn G L.S i + degIn G L.T i = degIn G L.X i := decompose G L.X L.S F.sz i
  rw [F.onA hi] at g
  rw [F.onS hi] at f
  have k := congrArg (L.B.k * ·) t
  have c := congrArg (L.B.c * ·) t
  rw [mul_add,mul_one] at k c
  have a := inCount (G:=G) L.U i
  have b := inCount (G:=G) L.T i
  rw [Layout.U,card_sdiff_of_subset F.az,F.ac,F.C.hc] at a
  rw [Layout.T,card_sdiff_of_subset F.sz,F.sc,F.C.xc] at b
  have e := card_le_card F.sz
  rw [F.sc,F.C.xc] at e
  change degIn G L.U i ≤ 7-L.B.k at a
  change degIn G L.T i ≤ 8-L.B.c at b
  have u := F.kc
  omega

lemma missCase (F : Sound G L) {y} (h : y ∉ L.H) (mode : L.B.mode=2)
    (n : y ∈ L.X → 0 < degIn G L.H y) :
    (L.tag G y).g ≤ 4-L.B.r+2 := by
  rw [F.gLabel,if_neg h]
  obtain ⟨z,hz,nz⟩ := F.witness mode
  have ne : z ≠ y := by
    intro e
    subst z
    exact (Nat.ne_of_gt (n hz)) nz
  have d := F.C.zLimit hz nz h ne
  have u := F.C.xFloor z hz
  omega

lemma passesI (F : Sound G L) {i} (hi : i ∈ L.I) : goodI L.B (L.tag G i) = true := by
  rw [goodI,decide_eq_true_eq,F.groupV hi,F.groupU hi]
  obtain ⟨a,b,c,d⟩ := F.fixedRows hi
  refine ⟨F.C.iSeven i hi,a,b,c,d,?_⟩
  intro mode
  obtain ⟨z,hz,nz⟩ := F.witness mode
  exact ⟨F.C.iTouches hz nz hi,F.missCase (mem_compl.mp (F.C.sub hi)) mode
    (fun hx => (F.xOut hx hi).elim)⟩

lemma passesX (F : Sound G L) {x} (hx : x ∈ L.X) : goodX L.B (L.tag G x) = true := by
  have i := F.xOut hx
  have avoid (h : degIn G L.A x = 0) : degIn G L.H x + L.B.k ≤ 7 := by
    simpa only [F.C.hc,F.ac] using avoidCount F.az x h
  rw [goodX,decide_eq_true_eq,F.vLabel i,F.uLabel i]
  simp only [F.zTag]
  refine ⟨?_,fun m => F.positive m x hx,fun m p => F.missCase (F.xLow hx) m (fun _ => p),
    fun d => F.onEight (v:=x) d,fun c s => F.tight c x (mem_sdiff.mpr ⟨hx,s⟩),
    fun c s => avoid (F.onlyS c i s),fun v => avoid (F.avoidA v),fun l s => F.noTwo l hx s,?_⟩
  · intro p
    have d := F.C.xUpper x hx p
    change degIn G L.I x ≤ 7
    omega
  · intro _ u
    change degIn G L.X x + L.B.c ≤ 8
    simpa only [F.C.xc,F.sc] using avoidCount F.sz x (F.avoidS u)

lemma passesY (F : Sound G L) {y} (h : y ∉ L.I) : goodY L.B (L.tag G y) = true := by
  rw [goodY,decide_eq_true_eq,F.vLabel h,F.uLabel h,F.fLabel,if_neg h]
  simp only [F.zTag]
  refine ⟨fun c k s => F.remainingI c k h s,?_,fun l s => F.afterS l h s⟩
  intro c u s
  by_contra! no
  exact (Nat.ne_of_gt (F.hitsS c h s (Nat.pos_of_ne_zero no))) (F.avoidS u)

lemma passesA (F : Sound G L) {a} (ha : a ∈ L.A) :
    0 < L.B.k ∧ (L.tag G a).t = L.B.l-1 ∧ (L.tag G a).u=0 := by
  have p := F.markA ha
  rw [F.uLabel (F.hOut (F.az ha))]
  exact ⟨F.ac ▸ card_pos.mpr ⟨a,ha⟩,p.2.2.2,p.2.2.1⟩

lemma passesS (F : Sound G L) {z} (hz : z ∈ L.S) :
    0 < L.B.c ∧ (L.tag G z).q=L.B.l ∧ (L.tag G z).u=L.B.l ∧ L.B.k ≤ (L.tag G z).p := by
  have p := F.markZ hz
  rw [F.uLabel (F.sOut hz)]
  exact ⟨F.sc ▸ card_pos.mpr ⟨z,hz⟩,p.1,p.2.1,(F.onZ hz).symm.le.trans (subCount F.az z)⟩

lemma member (F : Sound G L) (y) : L.tag G y ∈ types L.B := by
  refine List.mem_filter.mpr ⟨F.possible y,?_⟩
  rw [good,Bool.and_eq_true,decide_eq_true_eq]
  simp only [F.iTag,F.xTag,F.aTag,F.zTag]
  refine ⟨⟨?_,fun h => F.passesA h,fun h => F.passesS h⟩,?_⟩
  · rw [F.fLabel]
    split
    · exact Nat.zero_le _
    · rename_i h
      exact gainSingle G F.C.cap F.C.ii F.C.ih y h
  · by_cases hi : y ∈ L.I
    · rw [if_pos hi]
      exact F.passesI hi
    rw [if_neg hi,F.passesY hi,Bool.true_and]
    split
    · exact F.passesX (by assumption)
    · rfl

end Sound
end Charts
end TenSet

/- Every adjacent pair is compatible in the table for its case. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout}

lemma maskedPair {x y} (e : G.Adj x y) (cap : cutCap G)
    {A : Block} (ai : stable G A) {r : ℕ} (sl : wt G A + 26 + r = G.edgeFinset.card) :
    (if x ∈ A then 0 else profit G A x) + (if y ∈ A then 0 else profit G A y) ≤ r+2 := by
  split_ifs with h k k
  · omega
  · have u := gainSingle G cap ai sl y k
    omega
  · have u := gainSingle G cap ai sl x h
    omega
  · exact gainPair G cap ai sl h k e.ne

namespace Sound

lemma hZero (F : Sound G L) (y) : (L.tag G y).nh = 0 ↔ y ∉ L.H := by
  rw [(F.counts y).1]
  simp [mark]

lemma xZero (F : Sound G L) (y) : (L.tag G y).nx = 0 ↔ y ∉ L.X := by
  rw [(F.counts y).2.2.1]
  simp [mark]

lemma orient (F : Sound G L) {x y} (e : G.Adj x y) :
    direct L.B (L.tag G x) (L.tag G y) = true := by
  have iy : (L.tag G y).s = 1 ↔ y ∈ L.I := F.iTag y
  have ax : (L.tag G x).s = 3 ↔ x ∈ L.A := F.aTag x
  have zy : (L.tag G y).s = 4 ↔ y ∈ L.S := F.zTag y
  simp only [direct,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,ne_eq,beq_iff_eq,
    Nat.ble_eq,F.hZero,F.xZero,iy,ax,zy]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · apply or_iff_not_imp_left.mpr
    intro hy
    have i := not_not.mp hy
    have o : x ∉ L.I := fun h => F.C.ii x h y i e
    rw [F.groupU i,F.uLabel o,F.vLabel o]
    by_cases m : y ∈ L.M
    · simp [mark,m,Nat.ne_of_gt (adjCount e m)]
    · have j : y ∈ L.J := mem_sdiff.mpr ⟨i,m⟩
      simp [mark,m,Nat.ne_of_gt (adjCount e j)]
  · exact or_iff_not_imp_left.mpr fun h => Nat.ne_of_gt (adjCount e (not_not.mp h))
  · exact or_iff_not_imp_left.mpr fun h => Nat.ne_of_gt (adjCount e (not_not.mp h))
  · by_cases a : x ∈ L.A
    · by_cases z : y ∈ L.X
      · by_cases c : L.B.c=0
        · exact Or.inl (Or.inr c)
        right
        rw [← F.aX (Nat.pos_of_ne_zero c) x a]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr e,z⟩
      exact Or.inl (Or.inl (Or.inr z))
    exact Or.inl (Or.inl (Or.inl a))
  · by_cases h : x ∈ L.H
    · by_cases d : (L.tag G y).d=8
      · exact Or.inr (F.withNine (v:=y) h d e)
      exact Or.inl (Or.inr d)
    exact Or.inl (Or.inl h)

lemma betweenX (F : Sound G L) {x y} (e : G.Adj x y) (hx : x ∈ L.X) (hy : y ∈ L.X) :
    8-(L.tag G x).d + (8-(L.tag G y).d) ≤ 4-L.B.r ∧
    ((L.B.mode ≠ 2 ∨ (L.tag G x).p ≠ 0) ∨ (L.tag G y).p ≠ 0) := by
  constructor
  · change 8-G.degree x + (8-G.degree y) ≤ 4-L.B.r
    have a := F.C.xDebtPair hx hy e.ne
    have b := F.C.eight x hx
    have c := F.C.eight y hy
    omega
  · by_cases z : degIn G L.H x = 0
    · exact Or.inr (fun u => e.ne ((F.C.zUnique hx z hy).mp u))
    exact Or.inl (Or.inr z)

lemma compatible (F : Sound G L) (x y) (e : G.Adj x y) :
    touch L.B (L.tag G x) (L.tag G y) = true := by
  have i (v) : (L.tag G v).s = 1 ↔ v ∈ L.I := F.iTag v
  have z (v) : (L.tag G v).s = 4 ↔ v ∈ L.S := F.zTag v
  have sep {D : Block} (s : stable G D) : x ∉ D ∨ y ∉ D :=
    or_iff_not_imp_left.mpr fun h k => s x (not_not.mp h) y k e
  rw [touch,F.orient e,F.orient e.symm]
  simp only [Bool.and_true,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,ne_eq,
    beq_iff_eq,Nat.ble_eq,F.hZero,F.xZero,i,z]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨sep F.C.ii,sep F.C.hi⟩,sep F.stableS⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · exact (opposite_count G F.C.tf L.H e).trans_eq F.C.hc
  · exact (opposite_count G F.C.tf L.I e).trans_eq F.C.ic
  · exact (opposite_count G F.C.tf L.X e).trans_eq F.C.xc
  · by_cases h : x ∈ L.I ∨ y ∈ L.I
    · exact Or.inl h
    obtain ⟨a,b⟩ := not_or.mp h
    right
    rw [F.uLabel a,F.uLabel b,F.vLabel a,F.vLabel b]
    exact ⟨(opposite_count G F.C.tf L.M e).trans_eq F.mc,
      (opposite_count G F.C.tf L.J e).trans_eq F.lcJ⟩
  · by_cases a : x ∈ L.X
    · by_cases b : y ∈ L.X
      · exact Or.inr (F.betweenX e a b)
      exact Or.inl (Or.inr b)
    exact Or.inl (Or.inl a)
  · rw [F.fLabel,F.fLabel]
    exact maskedPair e F.C.cap F.C.ii F.C.ih
  · rw [F.gLabel,F.gLabel]
    exact maskedPair e F.C.cap F.C.hi F.C.hSlack

end Sound
end Charts
end TenSet

/- Saturation and two-step walks into the independent set. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

namespace Sound

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout}

/-- A nonneighbor distinct from the starting vertex can be reached in
two steps. The starting vertex itself has one return walk per neighbor. -/
lemma twoSteps (F : Sound G L) (y) (D : Block) :
    (D.card:ℤ) + (G.degree y - 1:ℤ) * mark D y ≤
      (degIn G D y:ℤ) + ∑ v ∈ G.neighborFinset y, (degIn G D v:ℤ) := by
  have b (z) (_ : z ∈ D) :
      1 + (if y=z then (G.degree y - 1:ℤ) else 0) ≤
      (entry G y z:ℤ) + degIn G (G.neighborFinset y) z := by
    by_cases h : y=z
    · subst z
      rw [if_pos rfl,degIn,inter_self,card_neighborFinset_eq_degree]
      omega
    rw [if_neg h,add_zero]
    by_cases e : G.Adj y z
    · simp [entry,e]
    obtain ⟨v,yv,zv⟩ := F.C.sat y z h e
    have d := adjCount zv ((G.mem_neighborFinset y v).mpr yv)
    omega
  have t := sum_le_sum b
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq,sum_add_distrib,
    ← Nat.cast_sum,← Nat.cast_sum,entry_sum] at t
  have f : (∑ z ∈ D, degIn G (G.neighborFinset y) z) =
       ∑ v ∈ G.neighborFinset y, degIn G D v := sum_flip G D _
  rw [f,Nat.cast_sum] at t
  by_cases h : y ∈ D <;> simpa only [mark,h,if_true,if_false,Nat.cast_one,Nat.cast_zero,
    mul_one,mul_zero] using t

lemma noI (F : Sound G L) {D : Block} (d : D ⊆ L.I) {y} (h : y ∈ L.I) :
    degIn G D y = 0 :=
  Nat.eq_zero_of_le_zero ((subCount d y).trans_eq (apart G L.I F.C.ii h))

lemma pathPrice (F : Sound G L) (y) {D : Block} (d : D ⊆ L.I) (a : Kind → ℕ)
    (j : ∀ i ∈ L.I, a (L.tag G i) = mark D i)
    (u : ∀ v, v ∉ L.I → a (L.tag G v) = degIn G D v) :
    (if (L.tag G y).i then (D.card:ℤ) + ((L.tag G y).d - 1:ℤ) * a (L.tag G y)
      else (D.card:ℤ) - a (L.tag G y)) ≤
      ∑ v ∈ G.neighborFinset y, if (L.tag G v).i then 0 else (a (L.tag G v):ℤ) := by
  have h (v) (_ : v ∈ G.neighborFinset y) :
      (if (L.tag G v).i then 0 else (a (L.tag G v):ℤ)) = (degIn G D v:ℤ) := by
    by_cases i : v ∈ L.I
    · rw [if_pos ((F.iTag v).mpr i),F.noI d i,Nat.cast_zero]
    rw [if_neg (mt (F.iTag v).mp i),u v i]
  rw [sum_congr rfl h]
  have z := F.twoSteps y D
  by_cases i : y ∈ L.I
  · rw [if_pos ((F.iTag y).mpr i),j y i]
    rw [F.noI d i,Nat.cast_zero,zero_add] at z
    exact z
  rw [if_neg (mt (F.iTag y).mp i),u y i]
  have m : mark D y = 0 := if_neg (fun b => i (d b))
  rw [m,Nat.cast_zero,mul_zero] at z
  omega

lemma pathM (F : Sound G L) (y) :
    (if (L.tag G y).i then (L.B.l:ℤ) + ((L.tag G y).d - 1:ℤ) * (L.tag G y).u
      else (L.B.l:ℤ) - (L.tag G y).u) ≤
      ∑ v ∈ G.neighborFinset y, if (L.tag G v).i then 0 else ((L.tag G v).u:ℤ) := by
  rw [← F.mc]
  exact F.pathPrice y F.ms Kind.u (fun _ => F.groupU) (fun _ => F.uLabel)

lemma pathJ (F : Sound G L) (y) :
    (if (L.tag G y).i then (↑(10-L.B.l):ℤ) + ((L.tag G y).d - 1:ℤ) * (L.tag G y).v
      else (↑(10-L.B.l):ℤ) - (L.tag G y).v) ≤
      ∑ v ∈ G.neighborFinset y, if (L.tag G v).i then 0 else ((L.tag G v).v:ℤ) := by
  rw [← F.lcJ]
  exact F.pathPrice y sdiff_subset Kind.v (fun _ => F.groupV) (fun _ => F.vLabel)

end Sound
end Charts
end TenSet

/- Bounds for the terms in the price on one neighborhood. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

namespace Sound

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout}

lemma indH (F : Sound G L) (y) : (L.tag G y).nh = mark L.H y := (F.counts y).1
lemma indI (F : Sound G L) (y) : (L.tag G y).ni = mark L.I y := (F.counts y).2.1
lemma indX (F : Sound G L) (y) : (L.tag G y).nx = mark L.X y := (F.counts y).2.2.1
lemma indA (F : Sound G L) (y) : (L.tag G y).na = mark L.A y := (F.counts y).2.2.2.1
lemma indS (F : Sound G L) (y) : (L.tag G y).nz = mark L.S y := (F.counts y).2.2.2.2

lemma indM (F : Sound G L) (v) : ((L.tag G v).ni:ℤ)*(L.tag G v).u = (mark L.M v:ℤ) := by
  rw [F.indI]
  by_cases i : v ∈ L.I
  · rw [F.groupU i]
    simp [mark,i]
  have m : v ∉ L.M := fun h => i (F.ms h)
  simp [mark,i,m]

lemma sumU (F : Sound G L) (y) :
    (∑ v ∈ G.neighborFinset y, if (L.tag G y).i then 0 else
        ((L.tag G v).ni:ℤ)*(L.tag G v).u) =
      if (L.tag G y).i then 0 else ((L.tag G y).u:ℤ) := by
  by_cases i : y ∈ L.I
  · simp [F.iTag,i]
  simp only [F.iTag,if_neg i,F.indM,countMark,F.uLabel i]

lemma sumA (F : Sound G L) (y) {w : Rate}
    (ok : (L.tag G y).i ∨ (L.tag G y).z ∨ 0 ≤ w.a) :
    w.a * (∑ v ∈ G.neighborFinset y, ((L.tag G v).na:ℤ)) ≤
      w.a * L.B.k * (if (L.tag G y).i then ((L.tag G y).v:ℤ) else 1) := by
  simp only [F.indA,countMark,F.iTag]
  rw [← degIn]
  by_cases i : y ∈ L.I
  · rw [F.onA i,F.groupV i,if_pos i,Nat.cast_mul,mul_assoc]
  rw [if_neg i,mul_one]
  by_cases z : y ∈ L.S
  · rw [F.onZ z]
  have p := (ok.resolve_left (mt (F.iTag y).mp i)).resolve_left (mt (F.zTag y).mp z)
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ((inCount L.A y).trans_eq F.ac)) p

lemma sumS (F : Sound G L) (y) {w : Rate} (ok : (L.tag G y).i ∨ 0 ≤ w.z) :
    w.z * (∑ v ∈ G.neighborFinset y, ((L.tag G v).nz:ℤ)) ≤
      w.z * L.B.c * (if (L.tag G y).i then ((L.tag G y).u:ℤ) else 1) := by
  simp only [F.indS,countMark,F.iTag]
  rw [← degIn]
  by_cases i : y ∈ L.I
  · rw [F.onS i,F.groupU i,if_pos i,Nat.cast_mul,mul_assoc]
  rw [if_neg i,mul_one]
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ((inCount L.S y).trans_eq F.sc))
    (ok.resolve_left (mt (F.iTag y).mp i))

lemma nearBound (F : Sound G L) (y) :
    (∑ v ∈ G.neighborFinset y, if 8 ≤ (L.tag G y).d then ((L.tag G v).d:ℤ) else 0) ≤
      (if 8 ≤ (L.tag G y).d then (if (L.tag G y).h then 66 else 64) else 0) := by
  by_cases d : 8 ≤ G.degree y
  · have m : 8 ≤ (L.tag G y).d := d
    simp only [if_pos m,F.hTag,← Nat.cast_sum]
    change (↑(wt G (G.neighborFinset y)):ℤ) ≤ if y ∈ L.H then 66 else 64
    split
    · rename_i h
      have t := (F.C.lim y).1 (F.C.nine y h)
      rw [F.C.edges] at t
      omega
    · rename_i h
      have x : y ∈ L.X := by
        have i : y ∉ L.I := fun b => (by have z := F.C.seven y b; omega)
        rw [F.C.ex]
        exact mem_sdiff.mpr ⟨mem_compl.mpr h,i⟩
      have a := (F.C.lim y).2 (le_antisymm (F.C.eight y x) d)
      rw [F.C.edges] at a
      omega
  · have m : ¬8 ≤ (L.tag G y).d := d
    simp [m]

lemma seenBound (F : Sound G L) (y) :
    (if 0 < L.B.c ∧ 0 < (L.tag G y).f ∧ ¬(L.tag G y).z then 1 else 0) ≤
      ∑ v ∈ G.neighborFinset y,
        if 0 < L.B.c ∧ 0 < (L.tag G y).f ∧ ¬(L.tag G y).z then ((L.tag G v).nz:ℤ) else 0 := by
  by_cases p : 0 < L.B.c ∧ 0 < (L.tag G y).f ∧ ¬(L.tag G y).z
  · simp only [if_pos p,F.indS,countMark]
    obtain ⟨c,f,z⟩ := p
    have i : y ∉ L.I := by
      intro i
      rw [F.fLabel,if_pos i] at f
      omega
    rw [F.fLabel,if_neg i] at f
    have h := F.hitsS c i (mt (F.zTag y).mpr z) f
    exact Int.ofNat_le.mpr h
  simp [p]

end Sound
end Charts
end TenSet

/- The two cut bounds on each neighborhood. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout}

lemma maskSum (A W : Block) (f : V → ℕ) :
    (∑ v ∈ W, (↑(if v ∈ A then 0 else f v):ℤ)) =
    (↑(∑ v ∈ W ∩ Aᶜ, f v):ℤ) := by
  have h (v) : (if v ∈ A then 0 else f v) = (if v ∈ Aᶜ then f v else 0) := by
    by_cases t : v ∈ A <;> simp [t]
  simp only [← Nat.cast_sum,h,← sum_filter,filter_mem_eq_inter]

namespace Sound

lemma around (F : Sound G L) {A : Block} {r : ℕ} (ai : stable G A)
    (sl : wt G A + 26 + r = G.edgeFinset.card) (y) :
    (∑ v ∈ G.neighborFinset y, if y ∈ A then
      (↑(if v ∈ A then 0 else afterOne G A v):ℤ)
      else (↑(if v ∈ A then 0 else profit G A v):ℤ)) ≤
      (r:ℤ) + (if y ∈ A then (G.degree y:ℤ) else 0) := by
  by_cases h : y ∈ A
  · simp only [if_pos h,maskSum,← Nat.cast_add]
    exact Int.ofNat_le.mpr (gainShift G F.C.tf F.C.cap ai sl y h)
  simp only [if_neg h,maskSum,add_zero]
  exact Int.ofNat_le.mpr (gainNbr G F.C.tf F.C.cap ai sl y)

lemma aroundI (F : Sound G L) (y) :
    (∑ v ∈ G.neighborFinset y, if (L.tag G y).i then ((L.tag G v).f2:ℤ) else (L.tag G v).f) ≤
      (L.B.r:ℤ) + (if (L.tag G y).i then ((L.tag G y).d:ℤ) else 0) := by
  simp only [Kind.f2,F.fLabel,F.iTag]
  exact F.around F.C.ii F.C.ih y

lemma aroundH (F : Sound G L) (y) :
    (∑ v ∈ G.neighborFinset y, if (L.tag G y).h then ((L.tag G v).g2:ℤ) else (L.tag G v).g) ≤
      8 + (if (L.tag G y).h then ((L.tag G y).d:ℤ) else 0) := by
  simp only [Kind.g2,F.gLabel,F.hTag]
  exact F.around F.C.hi F.C.hSlack y

end Sound
end Charts
end TenSet

/- Summing the local inequalities with the weights from a row. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

namespace Sound

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout}

lemma totalH (F : Sound G L) (y) :
    (∑ v ∈ G.neighborFinset y, ((L.tag G v).nh:ℤ)) = ((L.tag G y).p:ℤ) := by
  simp only [F.indH,countMark]
  rfl

lemma totalI (F : Sound G L) (y) :
    (∑ v ∈ G.neighborFinset y, ((L.tag G v).ni:ℤ)) = ((L.tag G y).q:ℤ) := by
  simp only [F.indI,countMark]
  rfl

lemma totalX (F : Sound G L) (y) :
    (∑ v ∈ G.neighborFinset y, ((L.tag G v).nx:ℤ)) = ((L.tag G y).t:ℤ) := by
  simp only [F.indX,countMark]
  rfl

set_option maxHeartbeats 1500000 in
lemma localBound (F : Sound G L) (W : Global) (y : V) (w : Rate)
    (ok : allowedRates L.B W (L.tag G y) w) :
    oneCost L.B (L.tag G y) w + (∑ v ∈ G.neighborFinset y, pay L.B (L.tag G y) w (L.tag G v)) ≤ 0 := by
  have a := F.sumA y (w:=w) ok.1
  have b := F.sumS y (w:=w) ok.2.1
  have c := mul_le_mul_of_nonneg_left (F.nearBound y) (Int.natCast_nonneg w.near)
  have d := mul_le_mul_of_nonneg_left (F.aroundI y) (Int.natCast_nonneg w.fi)
  have e := mul_le_mul_of_nonneg_left (F.aroundH y) (Int.natCast_nonneg w.gh)
  have f := mul_le_mul_of_nonneg_left (F.pathM y) (Int.natCast_nonneg w.sm)
  have g := mul_le_mul_of_nonneg_left (F.pathJ y) (Int.natCast_nonneg w.sj)
  have h := mul_le_mul_of_nonneg_left (F.seenBound y) (Int.natCast_nonneg w.seen)
  simp only [pay,sum_add_distrib,sum_sub_distrib,← mul_sum,
    F.totalH,F.totalI,F.totalX,F.sumU,oneCost,neg_mul]
  omega

end Sound
end Charts
end TenSet

/- Estimating the square of a common-neighbor count on unmarked vertices. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

namespace Sound

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout}

lemma affineStep (F : Sound G L) {m a b : ℕ}
    (cut : ∀ j : ℕ, j ≤ 10 → a*j ≤ b+m*j^2) (y z : V) :
    a * overlap G L.I y z + b * entry G y z + (if y=z then b else 0) ≤
      m * sqOff G L.I y z + b + (if y=z then a*degIn G L.I y else 0) := by
  by_cases eq : y=z
  · subst z
    simp [entry,sqOff,overlap_diag,add_comm]
  simp only [sqOff,if_neg eq,add_zero]
  by_cases e : G.Adj y z
  · simp [zeroOver G F.C.tf e L.I,entry,e]
  have h : overlap G L.I y z ≤ 10 := by
    rw [overlap_eq]
    exact (subCount (G:=G) (D:=L.I) inter_subset_right z).trans
      ((inCount L.I z).trans_eq F.C.ic)
  rw [entry,if_neg e,mul_zero,add_zero,add_comm (m*_)]
  exact cut _ h

lemma affineSum (F : Sound G L) {m a b : ℕ}
    (cut : ∀ j : ℕ, j ≤ 10 → a*j ≤ b+m*j^2) (y) (D : Block) :
    (a:ℤ)*(↑(∑ v ∈ G.neighborFinset y ∩ L.I, degIn G D v):ℤ) + (b:ℤ)*degIn G D y -
      (a:ℤ)*degIn G L.I y*mark D y - (b:ℤ)*((D.card:ℤ)-mark D y) ≤
      (m:ℤ)*(↑(∑ z ∈ D, sqOff G L.I y z):ℤ) := by
  have e := sum_le_sum (s:=D) (fun z _ => F.affineStep cut y z)
  have f : (∑ z ∈ D, overlap G L.I y z) =
      ∑ v ∈ G.neighborFinset y ∩ L.I, degIn G D v := by
    simp only [overlap_eq]
    exact sum_flip G D _
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,
    entry_sum,f,sum_ite_eq] at e
  have t (w : ℕ) : (if y ∈ D then w else 0) = w * mark D y := by
    by_cases h : y ∈ D <;> simp [h,mark]
  rw [t b,t (a*_)] at e
  have k := Int.ofNat_le.mpr e
  simp only [Nat.cast_mul,Nat.cast_add] at k
  linarith only [k]

lemma otherU (F : Sound G L) {i} (hi : i ∈ L.I) :
    ((L.tag G i).p:ℤ) - L.B.k * ((L.tag G i).v:ℤ) = (degIn G L.U i:ℤ) := by
  have g : degIn G L.A i + degIn G L.U i = degIn G L.H i := decompose G L.H L.A F.az i
  rw [F.onA hi] at g
  rw [F.groupV hi,← Nat.cast_mul]
  change (degIn G L.H i:ℤ) - _ = _
  omega

lemma otherT (F : Sound G L) {i} (hi : i ∈ L.I) :
    ((L.tag G i).t:ℤ) - L.B.c * ((L.tag G i).u:ℤ) = (degIn G L.T i:ℤ) := by
  have g : degIn G L.S i + degIn G L.T i = degIn G L.X i := decompose G L.X L.S F.sz i
  rw [F.onS hi] at g
  rw [F.groupU hi,← Nat.cast_mul]
  change (degIn G L.X i:ℤ) - _ = _
  omega

lemma otherSum (F : Sound G L) (y) (D : Block) (f : V → ℤ)
    (h : ∀ i ∈ L.I, f i = (degIn G D i:ℤ)) :
    (∑ v ∈ G.neighborFinset y, if (L.tag G v).i then f v else 0) =
      (↑(∑ v ∈ G.neighborFinset y ∩ L.I, degIn G D v):ℤ) := by
  simp only [F.iTag,← sum_filter,filter_mem_eq_inter,Nat.cast_sum]
  exact sum_congr rfl fun v hv => h v (mem_inter.mp hv).2

end Sound
end Charts
end TenSet

/- Combining the two affine bounds in each row. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

abbrev Layout.O (L : Layout) := L.U ∪ L.T

namespace Sound

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout}

lemma UT (F : Sound G L) : Disjoint L.U L.T :=
  F.C.dis.2.1.mono sdiff_subset sdiff_subset

lemma cU (F : Sound G L) : (L.U.card:ℤ) = 7-(L.B.k:ℤ) := by
  have t := card_le_card F.az
  rw [F.ac,F.C.hc] at t
  rw [Layout.U,card_sdiff_of_subset F.az,F.ac,F.C.hc,Nat.cast_sub t]
  rfl

lemma cT (F : Sound G L) : (L.T.card:ℤ) = 8-(L.B.c:ℤ) := by
  have t := card_le_card F.sz
  rw [F.sc,F.C.xc] at t
  rw [Layout.T,card_sdiff_of_subset F.sz,F.sc,F.C.xc,Nat.cast_sub t]
  rfl

lemma unmarked (F : Sound G L) {y} (h : y ∈ L.O) :
    (L.tag G y).nh = mark L.U y ∧ (L.tag G y).nx = mark L.T y := by
  rw [F.indH,F.indX]
  rcases mem_union.mp h with u | t
  · have x := Finset.disjoint_left.mp F.C.dis.2.1 (mem_sdiff.mp u).1
    have d := Finset.disjoint_left.mp F.UT u
    simp only [mark,if_pos u,if_pos (mem_sdiff.mp u).1,if_neg d,if_neg x,and_self]
  · have n := F.xLow (mem_sdiff.mp t).1
    have d := Finset.disjoint_left.mp F.UT.symm t
    simp only [mark,if_pos t,if_pos (mem_sdiff.mp t).1,if_neg d,if_neg n,and_self]

lemma otherHsum (F : Sound G L) (y) :
    (∑ v ∈ G.neighborFinset y, if (L.tag G v).i then
      ((L.tag G v).p:ℤ)-L.B.k*(L.tag G v).v else 0) =
      (↑(∑ v ∈ G.neighborFinset y ∩ L.I, degIn G L.U v):ℤ) :=
  F.otherSum y L.U _ (fun _ => F.otherU)

lemma otherXsum (F : Sound G L) (y) :
    (∑ v ∈ G.neighborFinset y, if (L.tag G v).i then
      ((L.tag G v).t:ℤ)-L.B.c*(L.tag G v).u else 0) =
      (↑(∑ v ∈ G.neighborFinset y ∩ L.I, degIn G L.T v):ℤ) :=
  F.otherSum y L.T _ (fun _ => F.otherT)

lemma indicatorN (D : Block) (y) :
    (∑ v ∈ G.neighborFinset y, if v ∈ D then (1:ℤ) else 0) = (degIn G D y:ℤ) := by
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]

set_option maxHeartbeats 1500000 in
lemma slotBound (F : Sound G L) (W : Global) (y : V) (w : Rate)
    (ok : allowedRates L.B W (L.tag G y) w) :
    slotCost L.B (L.tag G y) w + (∑ v ∈ G.neighborFinset y, slotPay L.B (L.tag G y) w (L.tag G v)) ≤
      if y ∈ L.O then (W.mom:ℤ)*(↑(∑ z ∈ L.O, sqOff G L.I y z):ℤ) else 0 := by
  by_cases h : y ∈ L.O
  · have a := F.affineSum ok.2.2.1 y L.U
    have b := F.affineSum ok.2.2.2 y L.T
    rw [F.cU] at a
    rw [F.cT] at b
    have q : (L.tag G y).q = degIn G L.I y := rfl
    have m := F.unmarked h
    have o := (F.outTag y).mpr h
    simp only [slotCost,slotPay,if_pos o,if_pos h,sum_add_distrib,← mul_sum,
      F.uTag,F.tTag,indicatorN,F.otherHsum,F.otherXsum,m.1,m.2,q]
    rw [Layout.O,sum_union F.UT,Nat.cast_add]
    linarith only [a,b]
  · have o := mt (F.outTag y).mp h
    simp only [slotCost,slotPay,if_neg o,if_neg h,sum_const_zero,add_zero,le_refl]

lemma sumLocal (F : Sound G L) (W : Global) (R : V → Rate)
    (ok : ∀ y, allowedRates L.B W (L.tag G y) (R y)) :
    (∑ y, score L.B W (L.tag G y) (R y)) +
      (∑ y, ∑ v ∈ G.neighborFinset y, invoice L.B (L.tag G y) (R y) (L.tag G v)) ≤
    (∑ y, share L.B W (L.tag G y)) + (W.mom:ℤ)*(↑(slots G L.I L.O L.O):ℤ) := by
  have e (y) (_ : y ∈ (univ : Block)) :
      score L.B W (L.tag G y) (R y) +
        (∑ v ∈ G.neighborFinset y, invoice L.B (L.tag G y) (R y) (L.tag G v)) ≤
      share L.B W (L.tag G y) +
        if y ∈ L.O then (W.mom:ℤ)*(↑(∑ z ∈ L.O, sqOff G L.I y z):ℤ) else 0 := by
    have a := F.localBound W y (R y) (ok y)
    have b := F.slotBound W y (R y) (ok y)
    unfold score invoice
    rw [sum_add_distrib]
    omega
  have t := sum_le_sum e
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    ← mul_sum,← Nat.cast_sum] at t
  exact t

end Sound
end Charts
end TenSet

/- The cuts obtained by replacing the marked part of I by a neighborhood. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

namespace Sound

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout}

lemma cutReplace (F : Sound G L) {i} (hi : i ∈ L.M) :
    (∑ y ∈ G.neighborFinset i ∩ L.Y, G.degree y) ≤
      wt G L.M + L.B.r + 2 * ∑ y ∈ G.neighborFinset i ∩ L.Y, degIn G L.J y := by
  have n : G.neighborFinset i ⊆ L.Y := all_outside G L.I F.C.ii i (F.ms hi)
  have st : stable G L.J := fun x hx y hy => F.C.ii x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  have dj : Disjoint L.J (G.neighborFinset i) :=
    Finset.disjoint_left.mpr fun _ h k => mem_compl.mp (n k) (mem_sdiff.mp h).1
  have b := transfer G F.C.cap L.J _ st (independent_neighbors G F.C.tf i) dj
  have d : wt G L.J + wt G L.M = wt G L.I := sum_sdiff F.ms
  rw [← F.C.ih,← d] at b
  rw [inter_eq_left.mpr n]
  change wt G (G.neighborFinset i) ≤ _
  omega

lemma sumReplace (F : Sound G L) :
    (∑ y ∈ L.Y, degIn G L.M y * G.degree y) ≤ L.B.l * (wt G L.M + L.B.r) +
      2 * ∑ y ∈ L.Y, degIn G L.M y * degIn G L.J y := by
  have t := sum_le_sum (s:=L.M) (fun _ h => F.cutReplace h)
  rw [sum_add_distrib,← mul_sum,exchange,exchange,sum_const,smul_eq_mul,F.mc] at t
  exact t

lemma mixedI (F : Sound G L) :
    (∑ i ∈ L.I, mixed L.B (L.tag G i)) = -(L.B.l:ℤ)*wt G L.M := by
  have e (i) (hi : i ∈ L.I) : mixed L.B (L.tag G i) =
      -(L.B.l:ℤ) * (if i ∈ L.M then (G.degree i:ℤ) else 0) := by
    rw [mixed,if_pos ((F.iTag i).mpr hi),F.groupU hi]
    have d : (L.tag G i).d = G.degree i := rfl
    by_cases h : i ∈ L.M <;> simp [mark,h,d]
  rw [sum_congr rfl e,← mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr F.ms,
    ← Nat.cast_sum]

lemma mixedY (F : Sound G L) :
    (∑ y ∈ L.Y, mixed L.B (L.tag G y)) =
    (↑(∑ y ∈ L.Y, degIn G L.M y * G.degree y):ℤ) -
      2 * (↑(∑ y ∈ L.Y, degIn G L.M y * degIn G L.J y):ℤ) := by
  rw [Nat.cast_sum,Nat.cast_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun y hy => ?_
  have h := mem_compl.mp hy
  rw [mixed,if_neg (mt (F.iTag y).mp h),F.uLabel h,F.vLabel h,Nat.cast_mul,Nat.cast_mul]
  have d : (L.tag G y).d = G.degree y := rfl
  rw [d]
  ring

lemma mixedTotal (F : Sound G L) :
    (∑ y, mixed L.B (L.tag G y)) ≤ (L.B.l:ℤ)*L.B.r := by
  rw [← sum_add_sum_compl L.I,F.mixedI]
  change _ + (∑ y ∈ L.Y, mixed L.B (L.tag G y)) ≤ _
  rw [F.mixedY]
  have t := Int.ofNat_le.mpr F.sumReplace
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at t
  linarith only [t]

end Sound
end Charts
end TenSet

/- Accounting exactly for rectangles involving marked vertices. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout}

lemma fixedSquare {I D W : Block} (same : ∀ a ∈ D, G.neighborFinset a ∩ I = W) :
    (↑(slots G I D D):ℤ) = ∑ z ∈ D, ((D.card:ℤ)-1)*(degIn G W z:ℤ)^2 := by
  unfold slots
  rw [sum_comm,Nat.cast_sum]
  refine sum_congr rfl fun z hz => ?_
  have h (y) (hy : y ∈ D) :
      sqOff G I y z + (if y=z then (degIn G W z)^2 else 0) = (degIn G W z)^2 := by
    rw [sqOff,overlap_eq,same y hy]
    split <;> simp
  have n := sum_congr rfl h
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',if_pos hz] at n
  have t := congrArg (Nat.cast : ℕ → ℤ) n
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at t
  linarith only [t]

lemma fixedCross {I D W E : Block} (same : ∀ a ∈ D, G.neighborFinset a ∩ I = W)
    (dj : Disjoint D E) :
    (↑(slots G I D E):ℤ) = ∑ z ∈ E, (D.card:ℤ)*(degIn G W z:ℤ)^2 := by
  unfold slots
  rw [sum_comm,Nat.cast_sum]
  refine sum_congr rfl fun z hz => ?_
  have h (y) (hy : y ∈ D) : sqOff G I y z = (degIn G W z)^2 := by
    have ne : y ≠ z := fun e => Finset.disjoint_left.mp dj hy (e ▸ hz)
    rw [sqOff,if_neg ne,overlap_eq,same y hy]
  rw [sum_congr rfl h,sum_const,smul_eq_mul,Nat.cast_mul,Nat.cast_pow]

def correction (G : SimpleGraph V) [DecidableRel G.Adj] (L : Layout) (y : V) : ℤ :=
  (if y ∈ L.A then (L.B.k:ℤ)-1 else if y ∈ L.S then 0 else 2*(L.B.k:ℤ))*(degIn G L.J y:ℤ)^2 +
  (if y ∈ L.S then (L.B.c:ℤ)-1 else if y ∈ L.A then 0 else 2*(L.B.c:ℤ))*(degIn G L.M y:ℤ)^2

namespace Sound

lemma partsO (F : Sound G L) :
    L.Y = L.A ∪ L.S ∪ L.O ∧ Disjoint L.A L.S ∧ Disjoint (L.A ∪ L.S) L.O := by
  have ha : Disjoint L.A L.U :=
    Finset.disjoint_left.mpr fun _ h u => (mem_sdiff.mp u).2 h
  have xs : Disjoint L.S L.T :=
    Finset.disjoint_left.mpr fun _ h t => (mem_sdiff.mp t).2 h
  have as' := F.C.dis.2.1.mono F.az F.sz
  have at' := F.C.dis.2.1.mono F.az (show L.T ⊆ L.X from sdiff_subset)
  have su := F.C.dis.2.1.symm.mono F.sz (show L.U ⊆ L.H from sdiff_subset)
  refine ⟨?_,as',?_⟩
  · rw [Layout.Y,F.C.splitI,Layout.O,Layout.U,Layout.T,union_union_union_comm,
      union_sdiff_of_subset F.az,union_sdiff_of_subset F.sz]
  · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨ha,at'⟩,
      disjoint_union_right.mpr ⟨su,xs⟩⟩

lemma corrA (F : Sound G L) :
    (∑ a ∈ L.A, correction G L a) = (↑(slots G L.I L.A L.A):ℤ) := by
  rw [fixedSquare F.aI,F.ac]
  refine sum_congr rfl fun a ha => ?_
  have s := Finset.disjoint_left.mp F.partsO.2.1 ha
  simp only [correction,if_pos ha,if_neg s,zero_mul,add_zero]

lemma corrS (F : Sound G L) :
    (∑ z ∈ L.S, correction G L z) = (↑(slots G L.I L.S L.S):ℤ) := by
  rw [fixedSquare F.sI,F.sc]
  refine sum_congr rfl fun z hz => ?_
  have a := Finset.disjoint_left.mp F.partsO.2.1.symm hz
  simp only [correction,if_pos hz,if_neg a,zero_mul,zero_add]

lemma corrO (F : Sound G L) :
    (∑ y ∈ L.O, correction G L y) = 2*(↑(slots G L.I (L.A ∪ L.S) L.O):ℤ) := by
  obtain ⟨as',ao⟩ := F.partsO.2
  obtain ⟨a,s⟩ := disjoint_union_left.mp ao
  have e : slots G L.I (L.A ∪ L.S) L.O = slots G L.I L.A L.O + slots G L.I L.S L.O :=
    sum_union as'
  rw [e,Nat.cast_add,fixedCross F.aI a,fixedCross F.sI s,F.ac,F.sc,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have na := Finset.disjoint_left.mp a.symm hy
  have ns := Finset.disjoint_left.mp s.symm hy
  simp only [correction,if_neg na,if_neg ns,mul_add,mul_assoc]

lemma zeroAS (F : Sound G L) : (↑(slots G L.I L.A L.S):ℤ) = 0 := by
  rw [fixedCross F.aI F.partsO.2.1]
  refine sum_eq_zero fun z hz => ?_
  rw [(F.markZ hz).2.2]
  simp

lemma corrTotal (F : Sound G L) :
    (∑ y ∈ L.Y, correction G L y) + (↑(slots G L.I L.O L.O):ℤ) =
    (↑(slots G L.I L.Y L.Y):ℤ) := by
  obtain ⟨e,as',ao⟩ := F.partsO
  rw [e,sum_union ao,sum_union as',F.corrA,F.corrS,F.corrO,slotSplit G _ _ L.I ao,
    slotSplit G _ _ L.I as']
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,F.zeroAS]
  ring

end Sound
end Charts
end TenSet

/- An upper bound for the fourth-order expression. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

namespace Sound

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout}

lemma insideQuartic (F : Sound G L) :
    (∑ i ∈ L.I, quartic L.B (L.tag G i)) =
      (↑(∑ i ∈ L.I, G.degree i * (7-G.degree i)):ℤ) := by
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [quartic,if_pos ((F.iTag i).mpr hi),Nat.cast_mul,Nat.cast_sub (F.C.seven i hi)]
  rfl

lemma outsideQuartic (F : Sound G L) :
    (∑ y ∈ L.Y, quartic L.B (L.tag G y)) =
    4*(↑(∑ y ∈ L.Y, degIn G L.I y * G.degree y):ℤ) -
    10*(↑(∑ y ∈ L.Y, (degIn G L.I y)^2):ℤ) + (∑ y ∈ L.Y, correction G L y) := by
  rw [Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  have h := mem_compl.mp hy
  have d : (L.tag G y).d = G.degree y := rfl
  have q : (L.tag G y).q = degIn G L.I y := rfl
  simp only [quartic,F.iTag,if_neg h,F.aTag,F.zTag,F.vLabel h,F.uLabel h,
    Nat.cast_mul,Nat.cast_pow,d,q,correction]
  ring

lemma quarticBound (F : Sound G L) :
    (∑ y, quartic L.B (L.tag G y)) + (↑(slots G L.I L.O L.O):ℤ) ≤ 40*(L.B.r:ℤ) := by
  have z := rectangles G F.C.tf F.C.cap L.I F.C.ii F.C.ic F.C.seven L.B.r F.C.ih
  rw [sumSqOff] at z
  have h := Int.ofNat_le.mpr z
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at h
  rw [← sum_add_sum_compl L.I,F.insideQuartic]
  change (_ + (∑ y ∈ L.Y, quartic L.B (L.tag G y))) + _ ≤ _
  rw [F.outsideQuartic]
  have c := F.corrTotal
  unfold Layout.Y at c ⊢
  linarith only [c,h]

end Sound
end Charts
end TenSet

/- The negative budget contradicts the signs of all scores and edge totals. -/

namespace TenSet
namespace Charts

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2

namespace Sound

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Layout}

lemma totalDX (F : Sound G L) :
    (∑ y, ((L.tag G y).nx:ℤ)*(8-((L.tag G y).d:ℤ))) = (↑(4-L.B.r):ℤ) := by
  simp only [F.indX]
  rw [onSet]
  have e := F.C.xDebt
  rw [← show 101-97-L.B.r = 4-L.B.r from rfl,← e,Nat.cast_sum]
  exact sum_congr rfl fun y hy => by rw [Nat.cast_sub (F.C.eight y hy)]; rfl

lemma totalDI (F : Sound G L) :
    (∑ y, ((L.tag G y).ni:ℤ)*(7-((L.tag G y).d:ℤ))) = (↑(L.B.r-1):ℤ) := by
  simp only [F.indI]
  rw [onSet]
  rw [← show 96+L.B.r-97 = L.B.r-1 from by omega,← F.C.iDebt,Nat.cast_sum]
  exact sum_congr rfl fun y hy => by rw [Nat.cast_sub (F.C.seven y hy)]; rfl

lemma totalMiss (F : Sound G L) :
    (∑ y, if L.B.mode=2 ∧ (L.tag G y).x ∧ (L.tag G y).p=0 then (1:ℤ) else 0) =
      if L.B.mode=2 then 1 else 0 := by
  by_cases m : L.B.mode=2
  · obtain ⟨z,hz,nz⟩ := F.witness m
    have d (y) : (L.tag G y).p = degIn G L.H y := rfl
    have b (y) :
        (if L.B.mode=2 ∧ (L.tag G y).x ∧ (L.tag G y).p=0 then (1:ℤ) else 0) =
        if y ∈ L.X then (miss G L.H y:ℤ) else 0 := by
      by_cases h : y ∈ L.X <;> simp [miss,F.xTag,d,h,m]
    rw [sum_congr rfl (fun y _ => b y),← sum_filter,filter_mem_eq_inter,univ_inter,
      ← Nat.cast_sum,(F.C.zSum hz nz).1,if_pos m,Nat.cast_one]
  simp [m]

set_option maxHeartbeats 1500000 in
lemma totalBudget (F : Sound G L) (W : Global) :
    (∑ y, share L.B W (L.tag G y)) + (W.mom:ℤ)*(↑(slots G L.I L.O L.O):ℤ) ≤ budget L.B W := by
  have t := mul_le_mul_of_nonneg_left F.mixedTotal (Int.natCast_nonneg W.cut)
  have s := mul_le_mul_of_nonneg_left F.quarticBound (Int.natCast_nonneg W.mom)
  simp only [share,mul_assoc,sum_add_distrib,← mul_sum]
  rw [F.totalDX,F.totalDI,F.totalMiss]
  simp only [F.indM]
  simp only [F.indH,F.indI,F.indX,F.indA,F.indS,markSum,F.C.hc,F.C.ic,
    F.C.xc,F.ac,F.sc,F.mc,budget,Nat.cast_ofNat]
  linarith only [t,s]

theorem impossible (F : Sound G L) (cert : Certified L.B) : False := by
  obtain ⟨W,R,neg,ok,nonneg,pairs⟩ :=
    charges cert (L.tag G) F.member F.compatible
  have v := sum_nonneg (s:=univ) (fun y _ => nonneg y)
  have e := edgeNonneg G (fun y z => invoice L.B (L.tag G y) (R y) (L.tag G z)) pairs
  have b := (F.sumLocal W R ok).trans (F.totalBudget W)
  exact (not_lt.mpr ((add_nonneg v e).trans b)) neg

end Sound
end Charts
end TenSet

/- Integer checks for the marked partitions. -/

namespace TenSet.Charts

def spec210 : Spec := ⟨2,2,0,1,1,2,0⟩

def weights210 : Global := ⟨-5644,8626,-6280,0,-44,-662,1838,-567,0,47,18⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
def table210 : List Row :=
  [ ⟨⟨0,9,0,8,1,0⟩,⟨0,-2114,0,0,0,0,0,42,47,0,0,0,128,224,128,224⟩⟩,
    ⟨⟨0,9,0,8,1,1⟩,⟨0,-1858,-850,407,0,0,0,0,47,0,0,0,92,114,92,114⟩⟩,
    ⟨⟨0,9,0,8,1,2⟩,⟨0,-1601,0,370,0,0,0,0,47,0,964,0,55,38,55,38⟩⟩,
    ⟨⟨0,9,0,7,2,0⟩,⟨0,-1858,0,0,0,0,0,42,47,0,5,0,92,114,92,114⟩⟩,
    ⟨⟨0,9,0,7,2,1⟩,⟨0,-1601,-491,370,0,0,0,0,47,0,0,0,55,38,55,38⟩⟩,
    ⟨⟨0,9,0,7,2,2⟩,⟨0,-1858,-552,407,0,0,0,211,47,0,0,0,92,114,92,114⟩⟩,
    ⟨⟨0,9,0,6,3,0⟩,⟨0,-1757,-86,0,0,0,0,85,41,0,0,0,77,82,83,94⟩⟩,
    ⟨⟨0,9,0,6,3,1⟩,⟨0,-1907,-136,414,0,0,0,0,47,0,0,0,99,135,99,135⟩⟩,
    ⟨⟨0,9,0,6,3,2⟩,⟨0,-2114,-240,444,0,0,0,0,47,0,0,0,128,224,128,224⟩⟩,
    ⟨⟨0,9,0,5,4,0⟩,⟨0,-1867,-104,0,0,0,0,94,41,0,0,0,92,114,92,114⟩⟩,
    ⟨⟨0,9,0,5,4,1⟩,⟨0,-2122,-213,380,0,0,0,0,41,0,0,0,128,224,128,224⟩⟩,
    ⟨⟨0,9,0,5,4,2⟩,⟨0,-2104,-388,343,0,0,33,0,45,0,0,0,93,117,92,114⟩⟩,
    ⟨⟨0,9,0,4,5,0⟩,⟨0,-1886,-96,0,0,0,0,0,41,0,0,404,92,114,88,104⟩⟩,
    ⟨⟨1,6,0,0,6,0⟩,⟨0,0,1121,0,0,0,0,175,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,0,0,6,1⟩,⟨0,0,903,0,0,-383,0,235,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,0⟩,⟨1064,0,1211,0,0,0,0,125,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,1⟩,⟨748,0,992,0,0,-275,0,186,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,0⟩,⟨1158,0,1369,0,0,0,0,42,3,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,1⟩,⟨842,0,1141,0,0,-177,0,106,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,0⟩,⟨1252,0,1394,0,0,0,0,26,1,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,1⟩,⟨936,0,1175,0,0,-86,0,84,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,0⟩,⟨1347,0,1331,0,0,0,0,7,5,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,1⟩,⟨1035,0,1123,0,0,0,0,67,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,0⟩,⟨1349,0,1189,0,0,0,0,5,21,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,1⟩,⟨1030,0,1041,0,0,0,0,83,8,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,0,0,7,0⟩,⟨0,0,967,0,0,0,0,200,3,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,0,0,7,1⟩,⟨0,0,743,0,0,-331,0,262,6,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,0⟩,⟨889,0,1061,0,0,0,0,148,2,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,1⟩,⟨572,0,838,0,0,-239,0,210,4,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,0⟩,⟨983,0,1155,0,0,0,0,97,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,1⟩,⟨667,0,953,0,0,-157,0,149,2,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,0⟩,⟨1077,0,1287,0,0,0,0,26,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,1⟩,⟨761,0,1038,0,0,-56,0,103,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,0⟩,⟨1171,0,1259,0,0,0,0,15,2,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,1⟩,⟨855,0,1045,0,0,32,0,78,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,0⟩,⟨1218,0,3,0,0,0,0,12,301,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,1⟩,⟨902,0,959,0,0,113,0,75,9,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,0⟩,⟨1218,0,1209,0,0,0,0,11,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,1⟩,⟨902,0,977,0,0,0,0,74,29,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,7,0,0,0⟩,⟨1218,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,0⟩,⟨0,-1591,-174,0,0,0,0,0,0,0,0,871,55,38,13,0⟩⟩,
    ⟨⟨2,8,1,3,4,0⟩,⟨-375,-1593,-174,0,0,0,0,0,29,0,0,901,55,38,15,0⟩⟩,
    ⟨⟨2,8,2,3,3,0⟩,⟨-312,-1616,-116,0,0,0,0,0,29,0,0,1084,65,58,18,0⟩⟩,
    ⟨⟨2,8,3,3,2,0⟩,⟨-276,-1828,-152,0,0,0,0,0,62,0,0,1180,92,114,47,29⟩⟩,
    ⟨⟨2,8,4,3,1,0⟩,⟨-160,-1893,0,0,0,0,0,0,48,0,0,1254,79,86,55,38⟩⟩,
    ⟨⟨2,8,5,3,0,0⟩,⟨0,-1685,0,0,0,0,0,0,0,0,0,1357,38,20,18,0⟩⟩,
    ⟨⟨2,8,0,4,4,0⟩,⟨0,-1832,-211,0,0,0,0,23,0,0,0,0,92,114,55,38⟩⟩,
    ⟨⟨2,8,0,4,4,1⟩,⟨0,-1812,-208,153,0,0,0,0,0,0,0,0,89,106,52,34⟩⟩,
    ⟨⟨2,8,0,4,4,2⟩,⟨0,-1558,-174,102,0,0,0,0,0,0,0,0,55,38,18,0⟩⟩,
    ⟨⟨2,8,1,4,3,0⟩,⟨-448,-1830,-210,0,0,0,0,22,29,0,0,0,91,111,55,38⟩⟩,
    ⟨⟨2,8,1,4,3,1⟩,⟨-444,-1812,-207,151,0,0,0,0,29,0,0,0,90,108,52,34⟩⟩,
    ⟨⟨2,8,1,4,3,2⟩,⟨-376,-1575,-174,117,0,0,0,0,29,0,0,0,56,40,18,0⟩⟩,
    ⟨⟨2,8,2,4,2,0⟩,⟨-450,-1936,-138,0,0,0,0,1,27,0,0,0,120,198,54,36⟩⟩,
    ⟨⟨2,8,2,4,2,1⟩,⟨-464,-1957,-153,150,0,0,0,0,29,0,0,0,124,210,55,38⟩⟩,
    ⟨⟨2,8,2,4,2,2⟩,⟨-336,-1652,-66,107,0,0,0,0,21,0,0,0,77,82,18,0⟩⟩,
    ⟨⟨2,8,3,4,1,0⟩,⟨-386,-1975,-99,0,0,0,0,0,29,0,0,0,128,224,57,42⟩⟩,
    ⟨⟨2,8,3,4,1,1⟩,⟨-393,-1974,-99,151,0,0,0,0,29,0,0,0,128,224,57,42⟩⟩,
    ⟨⟨2,8,3,4,1,2⟩,⟨-264,-1697,0,117,0,0,0,0,21,0,0,0,82,92,26,8⟩⟩,
    ⟨⟨2,8,4,4,0,0⟩,⟨-295,-2101,0,0,0,0,0,0,13,0,0,0,128,224,92,114⟩⟩,
    ⟨⟨2,8,4,4,0,1⟩,⟨-310,-2100,0,190,0,0,0,0,13,0,0,0,128,224,92,114⟩⟩,
    ⟨⟨2,8,4,4,0,2⟩,⟨-135,-1709,0,148,0,0,0,0,0,0,0,0,59,46,49,31⟩⟩,
    ⟨⟨2,8,0,5,3,0⟩,⟨0,-1632,-165,0,0,0,0,0,0,0,10,0,65,58,38,20⟩⟩,
    ⟨⟨2,8,0,5,3,1⟩,⟨0,-1744,-210,303,0,0,0,0,0,0,0,0,81,90,54,36⟩⟩,
    ⟨⟨2,8,0,5,3,2⟩,⟨0,-1747,-211,303,0,0,0,0,0,0,0,0,81,90,55,38⟩⟩,
    ⟨⟨2,8,1,5,2,0⟩,⟨-343,-1757,-165,0,0,0,0,0,55,0,32,0,83,94,55,38⟩⟩,
    ⟨⟨2,8,1,5,2,1⟩,⟨-440,-1788,-275,283,0,0,0,0,60,0,0,0,88,104,56,40⟩⟩,
    ⟨⟨2,8,1,5,2,2⟩,⟨-438,-1778,-270,277,0,0,0,0,59,0,0,0,87,102,55,38⟩⟩,
    ⟨⟨2,8,2,5,1,0⟩,⟨-350,-1733,-165,0,0,0,0,0,50,0,0,0,84,96,55,38⟩⟩,
    ⟨⟨2,8,2,5,1,1⟩,⟨-444,-1927,-256,281,0,0,0,0,68,0,0,0,118,192,67,62⟩⟩,
    ⟨⟨2,8,2,5,1,2⟩,⟨-428,-1891,-245,275,0,0,0,0,68,0,0,0,112,174,62,52⟩⟩,
    ⟨⟨2,8,3,5,0,0⟩,⟨-261,-1764,0,0,0,0,0,0,58,0,0,0,84,96,55,38⟩⟩,
    ⟨⟨2,8,3,5,0,1⟩,⟨-393,-2009,0,297,0,0,0,0,70,0,0,0,128,224,78,84⟩⟩,
    ⟨⟨2,8,3,5,0,2⟩,⟨-393,-2009,0,297,0,0,0,0,70,0,0,0,128,224,78,84⟩⟩,
    ⟨⟨2,8,0,6,2,0⟩,⟨0,-1633,-165,0,0,0,0,0,0,0,15,0,65,58,39,21⟩⟩,
    ⟨⟨2,8,0,6,2,1⟩,⟨0,-1767,-216,306,0,0,0,0,0,0,0,0,84,96,58,44⟩⟩,
    ⟨⟨2,8,0,6,2,2⟩,⟨0,-1833,-235,315,0,0,0,0,0,0,0,0,93,117,67,62⟩⟩,
    ⟨⟨2,8,1,6,1,0⟩,⟨-162,-1782,0,0,0,0,0,0,60,0,145,0,87,102,55,38⟩⟩,
    ⟨⟨2,8,1,6,1,1⟩,⟨-517,-1782,0,282,0,0,0,0,60,0,91,0,87,102,55,38⟩⟩,
    ⟨⟨2,8,1,6,1,2⟩,⟨-498,-1931,-315,303,0,0,0,0,60,0,0,0,108,162,76,80⟩⟩,
    ⟨⟨2,8,2,6,0,0⟩,⟨-446,-1591,0,0,0,0,0,0,28,0,0,0,55,38,55,38⟩⟩,
    ⟨⟨2,8,2,6,0,1⟩,⟨0,-1102,0,0,0,0,0,0,28,0,1061,0,18,0,18,0⟩⟩,
    ⟨⟨2,8,2,6,0,2⟩,⟨-442,-1924,0,280,0,0,0,0,68,0,0,0,117,189,67,62⟩⟩,
    ⟨⟨2,8,0,7,1,0⟩,⟨0,-1764,0,0,0,0,0,0,0,83,0,0,83,94,57,42⟩⟩,
    ⟨⟨2,8,0,7,1,1⟩,⟨0,-1522,0,266,0,0,0,0,0,0,676,0,55,38,18,0⟩⟩,
    ⟨⟨2,8,0,7,1,2⟩,⟨0,-2071,0,343,0,0,0,0,23,0,179,0,128,224,95,123⟩⟩,
    ⟨⟨2,8,1,7,0,0⟩,⟨0,-1591,0,0,0,0,0,0,18,537,0,0,55,38,55,38⟩⟩,
    ⟨⟨2,8,1,7,0,1⟩,⟨0,-1522,0,212,0,0,0,0,48,0,874,0,55,38,23,5⟩⟩,
    ⟨⟨2,8,1,7,0,2⟩,⟨0,-1121,0,0,0,0,0,0,16,0,1219,0,18,0,18,0⟩⟩,
    ⟨⟨2,8,0,8,0,0⟩,⟨0,-1747,0,0,0,0,0,0,0,337,0,0,81,90,55,38⟩⟩,
    ⟨⟨2,8,0,8,0,1⟩,⟨0,-1822,0,314,0,0,0,0,0,998,0,0,92,114,66,60⟩⟩,
    ⟨⟨2,8,0,8,0,2⟩,⟨0,-1565,0,277,0,0,0,0,0,0,1093,0,55,38,29,11⟩⟩,
    ⟨⟨4,6,0,2,4,2⟩,⟨0,-1389,-84,0,0,0,0,525,15,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,6,1,2,3,2⟩,⟨-284,-1389,-14,0,0,0,0,538,11,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,6,2,2,2,2⟩,⟨-248,-1389,-1,0,0,0,0,584,21,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,6,3,2,1,2⟩,⟨-166,-1388,166,0,0,0,0,584,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,6,4,2,0,2⟩,⟨-83,-1388,0,0,0,0,0,584,0,0,0,0,0,0,0,0⟩⟩ ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma cover210 : table210.map Row.y = types spec210 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma check210 : test spec210 weights210 table210 = true := by
  rw [test,Bool.and_eq_true]
  constructor
  · decide +kernel
  apply checkStrip 16
  · decide +kernel
  apply checkStrip 20
  · decide +kernel
  apply checkStrip 26
  · decide +kernel
  decide +kernel

def spec220 : Spec := ⟨2,3,1,2,2,3,0⟩

def weights220 : Global := ⟨-2633,3577,-2472,1593,1302,-1231,530,-234,0,18,9⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
def table220 : List Row :=
  [ ⟨⟨0,9,0,7,2,0⟩,⟨0,-781,48,0,0,0,0,74,18,0,0,0,46,57,46,57⟩⟩,
    ⟨⟨0,9,0,7,2,1⟩,⟨0,-670,-208,160,0,0,0,0,18,0,0,0,28,20,28,20⟩⟩,
    ⟨⟨0,9,0,7,2,2⟩,⟨0,-558,-495,141,0,0,0,0,8,0,0,0,9,0,28,20⟩⟩,
    ⟨⟨0,9,0,7,2,3⟩,⟨0,-781,-408,178,0,0,0,149,18,0,0,0,46,57,46,57⟩⟩,
    ⟨⟨0,9,0,6,3,0⟩,⟨0,-754,0,0,0,72,0,54,14,0,126,0,42,48,46,57⟩⟩,
    ⟨⟨0,9,0,6,3,1⟩,⟨0,-802,-79,182,0,0,0,0,18,0,0,0,50,69,50,69⟩⟩,
    ⟨⟨0,9,0,6,3,2⟩,⟨0,-892,-166,197,0,0,0,0,18,0,0,0,65,116,65,116⟩⟩,
    ⟨⟨0,9,0,6,3,3⟩,⟨0,-892,-175,197,0,0,0,5,18,0,0,0,65,116,65,116⟩⟩,
    ⟨⟨0,9,0,5,4,0⟩,⟨0,-790,-122,0,0,195,0,55,12,0,0,0,48,63,46,57⟩⟩,
    ⟨⟨0,9,0,5,4,1⟩,⟨0,-892,-108,200,0,0,0,0,10,0,0,0,65,116,65,116⟩⟩,
    ⟨⟨0,9,0,5,4,2⟩,⟨0,-885,-150,193,0,0,0,2,16,0,0,0,64,112,61,102⟩⟩,
    ⟨⟨0,9,0,5,4,3⟩,⟨0,-773,-97,169,0,0,0,0,19,0,0,0,46,57,40,44⟩⟩,
    ⟨⟨0,9,0,4,5,0⟩,⟨0,-780,-76,0,0,30,0,30,9,0,0,0,46,57,38,40⟩⟩,
    ⟨⟨1,6,0,0,6,1⟩,⟨0,0,387,0,0,-628,0,92,2,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,0⟩,⟨459,0,473,0,-42,0,0,73,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,1⟩,⟨327,0,430,0,0,-589,0,63,2,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,0⟩,⟨495,0,530,0,-59,0,0,39,2,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,1⟩,⟨363,0,482,0,0,-563,0,31,7,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,0⟩,⟨533,0,560,0,-29,0,0,15,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,1⟩,⟨403,0,512,0,0,-519,0,10,5,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,0⟩,⟨567,0,552,0,-35,0,0,4,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,1⟩,⟨436,0,490,0,0,-480,0,1,7,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,0⟩,⟨567,0,487,0,-23,0,0,1,7,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,0,0,7,1⟩,⟨0,0,307,0,0,-612,0,108,6,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,0⟩,⟨379,0,406,0,-12,0,0,83,1,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,1⟩,⟨247,0,344,0,0,-581,0,82,8,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,0⟩,⟨415,0,441,0,0,0,0,59,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,1⟩,⟨283,0,392,0,0,-537,0,52,6,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,0⟩,⟨451,0,493,0,12,0,0,25,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,1⟩,⟨319,0,436,0,0,-492,0,22,6,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,0⟩,⟨487,0,495,0,24,0,0,11,1,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,1⟩,⟨355,0,443,0,0,-456,0,7,8,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,0⟩,⟨505,0,2,0,30,0,0,5,120,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,1⟩,⟨373,0,402,0,0,-419,0,2,14,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,0⟩,⟨505,0,481,0,30,0,0,3,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,7,0,0,0⟩,⟨505,0,0,0,30,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,0⟩,⟨0,-628,-84,0,0,0,0,42,0,0,0,183,28,20,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,0⟩,⟨-101,-629,-60,0,0,0,0,30,0,0,0,238,28,20,1,0⟩⟩,
    ⟨⟨2,8,2,3,3,0⟩,⟨-106,-704,-53,0,0,0,0,23,3,0,0,242,46,57,9,0⟩⟩,
    ⟨⟨2,8,3,3,2,0⟩,⟨-74,-762,-31,0,0,0,0,6,0,0,0,243,46,57,28,20⟩⟩,
    ⟨⟨2,8,4,3,1,0⟩,⟨-38,-795,32,0,0,0,0,0,0,0,0,293,46,57,28,20⟩⟩,
    ⟨⟨2,8,5,3,0,0⟩,⟨0,-764,0,0,0,0,6,0,0,0,0,412,9,0,9,0⟩⟩,
    ⟨⟨2,8,0,4,4,0⟩,⟨0,-743,-74,0,0,0,0,111,0,0,0,0,46,57,27,18⟩⟩,
    ⟨⟨2,8,0,4,4,1⟩,⟨0,-661,-78,0,0,0,0,34,9,0,0,0,33,30,14,5⟩⟩,
    ⟨⟨2,8,0,4,4,2⟩,⟨0,-592,-56,-3,0,0,0,34,0,0,0,0,21,12,2,0⟩⟩,
    ⟨⟨2,8,0,4,4,3⟩,⟨0,-530,0,-11,0,0,0,6,0,0,0,0,9,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,0⟩,⟨-129,-743,-36,0,0,12,0,68,0,0,1,0,46,57,28,20⟩⟩,
    ⟨⟨2,8,1,4,3,1⟩,⟨-104,-701,-67,22,0,0,0,27,9,0,0,0,39,42,21,12⟩⟩,
    ⟨⟨2,8,1,4,3,2⟩,⟨-48,-632,-55,10,0,0,0,27,9,0,0,0,28,20,9,0⟩⟩,
    ⟨⟨2,8,1,4,3,3⟩,⟨0,-546,1,-4,0,0,0,17,0,0,0,0,12,3,0,0⟩⟩,
    ⟨⟨2,8,2,4,2,0⟩,⟨-135,-775,-23,0,0,0,0,55,7,0,0,0,58,93,28,20⟩⟩,
    ⟨⟨2,8,2,4,2,1⟩,⟨-123,-767,-54,33,0,0,0,20,10,1,0,0,56,87,27,18⟩⟩,
    ⟨⟨2,8,2,4,2,2⟩,⟨-61,-717,-9,24,0,0,0,0,10,40,0,0,47,60,21,12⟩⟩,
    ⟨⟨2,8,2,4,2,3⟩,⟨-17,-564,0,0,0,0,0,1,10,0,0,0,21,12,0,0⟩⟩,
    ⟨⟨2,8,3,4,1,0⟩,⟨-114,-800,2,0,0,0,0,42,7,0,0,0,63,108,32,28⟩⟩,
    ⟨⟨2,8,3,4,1,1⟩,⟨-125,-802,-42,49,0,0,0,14,9,0,0,0,65,116,31,26⟩⟩,
    ⟨⟨2,8,3,4,1,2⟩,⟨-81,-782,0,45,0,0,0,0,9,35,0,0,61,102,28,20⟩⟩,
    ⟨⟨2,8,3,4,1,3⟩,⟨-2,-586,2,0,0,0,0,5,9,0,0,0,29,22,0,0⟩⟩,
    ⟨⟨2,8,4,4,0,0⟩,⟨-6,-723,0,0,0,0,0,0,0,0,0,0,35,34,28,20⟩⟩,
    ⟨⟨2,8,4,4,0,1⟩,⟨-93,-857,0,91,0,0,0,0,2,0,0,0,65,116,46,57⟩⟩,
    ⟨⟨2,8,4,4,0,2⟩,⟨-69,-793,0,54,0,0,0,0,11,66,0,0,65,116,28,20⟩⟩,
    ⟨⟨2,8,4,4,0,3⟩,⟨0,-623,0,0,0,0,0,0,8,0,0,0,40,44,9,0⟩⟩,
    ⟨⟨2,8,0,5,3,0⟩,⟨0,-631,0,0,0,0,0,50,0,0,52,0,26,17,22,13⟩⟩,
    ⟨⟨2,8,0,5,3,1⟩,⟨0,-641,-66,28,0,0,0,32,0,2,0,0,28,20,24,15⟩⟩,
    ⟨⟨2,8,0,5,3,2⟩,⟨0,-629,-67,22,0,0,0,34,0,0,0,0,28,20,21,12⟩⟩,
    ⟨⟨2,8,0,5,3,3⟩,⟨0,-577,0,0,0,0,0,6,0,0,0,0,26,17,9,0⟩⟩,
    ⟨⟨2,8,1,5,2,0⟩,⟨-26,-671,-29,0,0,0,0,47,20,0,51,0,33,30,28,20⟩⟩,
    ⟨⟨2,8,1,5,2,1⟩,⟨-76,-695,-69,32,0,0,0,5,26,20,0,0,38,40,28,20⟩⟩,
    ⟨⟨2,8,1,5,2,2⟩,⟨-73,-682,-64,27,0,0,0,3,27,44,0,0,36,36,26,17⟩⟩,
    ⟨⟨2,8,1,5,2,3⟩,⟨-13,-612,-30,6,0,0,0,0,31,0,7,0,28,20,10,1⟩⟩,
    ⟨⟨2,8,2,5,1,0⟩,⟨-87,-661,1,0,0,0,0,32,17,0,0,0,32,28,28,20⟩⟩,
    ⟨⟨2,8,2,5,1,1⟩,⟨-101,-719,-69,36,0,0,0,0,31,0,0,0,46,57,28,20⟩⟩,
    ⟨⟨2,8,2,5,1,2⟩,⟨-81,-736,-60,39,0,0,0,0,31,45,0,0,49,66,31,26⟩⟩,
    ⟨⟨2,8,2,5,1,3⟩,⟨-33,-640,-56,22,0,0,0,0,31,0,0,0,33,30,15,6⟩⟩,
    ⟨⟨2,8,3,5,0,0⟩,⟨-32,-637,0,0,0,0,0,0,13,0,0,0,20,11,28,20⟩⟩,
    ⟨⟨2,8,3,5,0,1⟩,⟨-101,-805,0,74,0,0,0,0,26,0,0,0,57,90,46,57⟩⟩,
    ⟨⟨2,8,3,5,0,2⟩,⟨-111,-827,0,66,0,0,0,0,31,43,0,0,65,116,46,57⟩⟩,
    ⟨⟨2,8,3,5,0,3⟩,⟨-37,-710,0,42,0,0,0,0,33,0,0,0,46,57,25,16⟩⟩,
    ⟨⟨2,8,0,6,2,0⟩,⟨0,-635,0,0,0,0,0,50,0,0,0,0,27,18,23,14⟩⟩,
    ⟨⟨2,8,0,6,2,1⟩,⟨0,-633,-68,24,0,0,0,0,0,0,0,0,28,20,21,12⟩⟩,
    ⟨⟨2,8,0,6,2,2⟩,⟨0,-687,-13,36,0,0,0,0,0,69,0,0,35,34,31,26⟩⟩,
    ⟨⟨2,8,0,6,2,3⟩,⟨0,-654,-4,30,0,0,0,0,0,0,0,0,30,24,26,17⟩⟩,
    ⟨⟨2,8,1,6,1,0⟩,⟨-45,-663,0,0,0,0,0,32,18,0,0,0,31,26,28,20⟩⟩,
    ⟨⟨2,8,1,6,1,1⟩,⟨-59,-695,0,32,0,0,0,0,26,55,0,0,38,40,28,20⟩⟩,
    ⟨⟨2,8,1,6,1,2⟩,⟨-282,-636,0,19,0,0,0,0,27,0,17,0,28,20,18,9⟩⟩,
    ⟨⟨2,8,1,6,1,3⟩,⟨0,-702,-4,28,0,0,0,0,29,0,20,0,40,44,28,20⟩⟩,
    ⟨⟨2,8,2,6,0,0⟩,⟨0,-534,0,0,0,0,0,0,14,123,0,0,9,0,9,0⟩⟩,
    ⟨⟨2,8,2,6,0,1⟩,⟨-255,-568,0,23,0,0,0,0,23,0,0,0,18,9,9,0⟩⟩,
    ⟨⟨2,8,2,6,0,2⟩,⟨0,-502,0,0,0,0,0,0,23,0,267,0,9,0,1,0⟩⟩,
    ⟨⟨2,8,2,6,0,3⟩,⟨-67,-700,0,32,0,0,0,0,32,0,0,0,43,50,25,16⟩⟩,
    ⟨⟨2,8,0,7,1,0⟩,⟨0,-652,0,0,0,0,0,50,0,0,0,0,30,24,25,16⟩⟩,
    ⟨⟨2,8,0,7,1,1⟩,⟨0,-585,0,0,0,0,0,0,0,216,0,0,28,20,9,0⟩⟩,
    ⟨⟨2,8,0,7,1,2⟩,⟨0,-585,0,0,0,0,0,0,0,0,263,0,28,20,9,0⟩⟩,
    ⟨⟨2,8,0,7,1,3⟩,⟨0,-861,0,59,0,0,0,0,9,0,32,0,65,116,58,93⟩⟩,
    ⟨⟨2,8,1,7,0,0⟩,⟨0,-544,0,0,0,0,0,0,0,149,0,0,9,0,19,10⟩⟩,
    ⟨⟨2,8,1,7,0,1⟩,⟨0,-617,0,9,0,0,0,0,31,244,0,0,28,20,12,3⟩⟩,
    ⟨⟨2,8,1,7,0,2⟩,⟨0,-609,0,5,0,0,0,0,32,0,310,0,28,20,9,0⟩⟩,
    ⟨⟨2,8,1,7,0,3⟩,⟨0,-530,0,0,0,0,0,0,19,0,287,0,9,0,9,0⟩⟩,
    ⟨⟨2,8,0,8,0,1⟩,⟨0,-641,0,28,0,0,0,0,0,253,0,0,28,20,24,15⟩⟩,
    ⟨⟨2,8,0,8,0,2⟩,⟨0,-753,0,47,0,0,0,0,0,381,0,0,46,57,42,48⟩⟩,
    ⟨⟨2,8,0,8,0,3⟩,⟨0,-585,0,0,0,0,0,0,0,0,447,0,28,20,9,0⟩⟩,
    ⟨⟨3,9,0,7,2,0⟩,⟨0,-532,1,0,0,0,0,66,24,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,6,1,3,2,3⟩,⟨1,-14,-39,0,-145,0,0,150,11,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,6,2,3,1,3⟩,⟨-119,-14,0,0,23,0,0,131,15,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,6,3,3,0,3⟩,⟨0,0,0,0,-48,0,0,28,15,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,7,1,3,3,3⟩,⟨-209,-46,-91,0,-25,0,0,176,6,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,7,2,3,2,3⟩,⟨-186,-30,-62,0,0,0,0,163,3,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,7,3,3,1,3⟩,⟨-163,-15,-37,0,25,0,0,153,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,7,4,3,0,3⟩,⟨-140,-9,0,0,49,0,0,147,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,1,3,4,3⟩,⟨-277,-53,-128,0,-48,0,0,195,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,2,3,3,3⟩,⟨-255,-40,-112,0,-13,0,0,188,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,3,3,2,3⟩,⟨-230,-27,-99,0,1,0,0,181,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,4,3,1,3⟩,⟨-207,-31,-64,0,26,0,0,175,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,5,3,0,3⟩,⟨-119,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0⟩⟩ ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma cover220 : table220.map Row.y = types spec220 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma check220 : test spec220 weights220 table220 = true := by
  rw [test,Bool.and_eq_true]
  constructor
  · decide +kernel
  apply checkStrip 14
  · decide +kernel
  apply checkStrip 16
  · decide +kernel
  apply checkStrip 19
  · decide +kernel
  apply checkStrip 24
  · decide +kernel
  apply checkStrip 39
  · decide +kernel
  decide +kernel

def spec230 : Spec := ⟨2,4,1,0,3,3,0⟩

def weights230 : Global := ⟨-3679,5161,-3743,-2924,0,886,1055,-270,0,51,15⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
def table230 : List Row :=
  [ ⟨⟨0,9,0,6,3,0⟩,⟨0,-1188,-23,0,0,0,0,45,38,0,0,0,76,93,76,93⟩⟩,
    ⟨⟨0,9,0,6,3,1⟩,⟨0,-1290,-198,43,0,0,0,115,38,0,192,0,93,144,93,144⟩⟩,
    ⟨⟨0,9,0,6,3,2⟩,⟨0,-1374,-338,29,0,0,0,97,38,0,0,0,107,188,107,188⟩⟩,
    ⟨⟨0,9,0,6,3,3⟩,⟨0,-1374,-280,29,0,0,0,68,38,0,0,0,107,188,107,188⟩⟩,
    ⟨⟨0,9,0,6,3,4⟩,⟨0,-1155,-94,24,0,0,0,21,38,0,0,0,76,93,76,93⟩⟩,
    ⟨⟨0,9,0,5,4,0⟩,⟨0,-1433,-300,0,0,0,35,46,36,0,243,0,76,93,76,93⟩⟩,
    ⟨⟨0,9,0,5,4,1⟩,⟨0,-1188,-211,34,0,0,0,180,36,0,15,0,76,93,76,93⟩⟩,
    ⟨⟨0,9,0,5,4,2⟩,⟨0,-1425,-403,32,0,0,32,48,38,0,0,0,79,102,76,93⟩⟩,
    ⟨⟨0,9,0,5,4,3⟩,⟨0,-1131,-88,42,0,0,0,33,41,0,0,0,68,76,61,62⟩⟩,
    ⟨⟨0,9,0,5,4,4⟩,⟨0,-864,-30,0,0,0,0,26,38,0,0,0,35,20,33,18⟩⟩,
    ⟨⟨0,9,0,4,5,0⟩,⟨0,-1436,-358,0,0,0,36,92,8,0,57,0,76,93,76,93⟩⟩,
    ⟨⟨0,9,0,4,5,1⟩,⟨0,-1237,-192,-8,0,0,7,118,10,0,0,0,76,93,76,93⟩⟩,
    ⟨⟨0,9,0,4,5,2⟩,⟨0,-1179,-198,-22,0,0,0,65,53,0,0,0,76,93,69,78⟩⟩,
    ⟨⟨0,9,0,4,5,3⟩,⟨0,-986,-1,0,0,0,0,15,31,0,0,0,45,30,40,25⟩⟩,
    ⟨⟨0,9,0,4,5,4⟩,⟨0,-686,0,0,0,0,0,25,33,0,0,0,2,0,0,0⟩⟩,
    ⟨⟨1,6,0,0,6,1⟩,⟨0,0,526,0,0,0,0,155,25,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,0⟩,⟨611,0,686,0,0,0,0,95,14,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,1⟩,⟨475,0,629,0,0,0,0,108,11,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,0⟩,⟨688,0,795,0,-48,0,0,44,13,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,1⟩,⟨551,0,707,0,0,0,0,71,14,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,0⟩,⟨766,0,847,0,-80,0,0,20,4,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,1⟩,⟨627,0,788,0,0,0,0,43,2,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,0⟩,⟨845,0,812,0,-111,0,0,2,6,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,1⟩,⟨709,0,742,0,0,0,0,26,10,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,0⟩,⟨847,0,783,0,-112,0,0,0,7,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,1⟩,⟨703,0,628,0,0,0,0,29,28,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,0,0,7,1⟩,⟨0,0,420,0,0,0,0,169,15,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,0⟩,⟨0,0,370,0,0,0,0,212,125,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,1⟩,⟨0,0,449,0,0,0,0,157,38,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,0⟩,⟨544,0,661,0,74,0,0,71,5,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,1⟩,⟨409,0,613,0,0,0,0,79,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,0⟩,⟨621,0,793,0,44,0,0,7,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,1⟩,⟨485,0,711,0,0,0,0,33,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,0⟩,⟨701,0,743,0,15,0,0,9,4,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,1⟩,⟨564,0,686,0,0,0,0,32,1,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,0⟩,⟨737,0,653,0,-2,0,0,0,19,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,1⟩,⟨599,0,654,0,0,0,0,28,5,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,0⟩,⟨734,0,735,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,1⟩,⟨599,0,553,0,0,0,0,26,27,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,7,0,0,0⟩,⟨732,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,0,3,3,0⟩,⟨0,-640,22,0,0,0,0,54,8,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,0,3,3,1⟩,⟨0,-597,0,0,0,0,0,77,2,0,29,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,0,3,3,2⟩,⟨0,-529,0,0,0,0,0,34,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,0,3,3,3⟩,⟨0,-369,0,0,0,0,0,34,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,1,3,2,0⟩,⟨0,-677,50,0,0,0,0,40,21,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,1,3,2,1⟩,⟨19,-676,0,0,0,0,0,97,10,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,1,3,2,2⟩,⟨26,-564,0,0,0,0,0,34,10,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,1,3,2,3⟩,⟨1515,-963,0,0,0,0,0,31,4,0,0,0,39,24,21,6⟩⟩,
    ⟨⟨2,6,2,3,1,0⟩,⟨2,-660,109,0,0,0,0,15,19,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,2,3,1,1⟩,⟨4,-763,0,0,0,0,0,126,34,0,0,0,18,3,0,0⟩⟩,
    ⟨⟨2,6,2,3,1,2⟩,⟨97,-674,0,0,0,0,0,34,30,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,2,3,1,3⟩,⟨-61,-1021,-15,0,1622,0,0,38,13,4,0,0,52,44,22,7⟩⟩,
    ⟨⟨2,6,3,3,0,0⟩,⟨44,-606,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,3,3,0,1⟩,⟨78,-704,0,0,0,0,0,71,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,3,3,0,2⟩,⟨173,-680,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,3,3,0,3⟩,⟨13,-1078,0,0,1594,0,0,0,0,0,0,0,48,36,46,32⟩⟩,
    ⟨⟨2,6,0,4,2,0⟩,⟨0,-597,22,0,0,0,0,54,8,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,0,4,2,1⟩,⟨0,-634,0,0,0,0,0,65,8,0,16,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,0,4,2,2⟩,⟨0,-601,0,0,0,0,0,34,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,0,4,2,3⟩,⟨0,-522,0,0,0,0,0,34,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,0,4,2,4⟩,⟨0,-376,0,0,0,0,0,34,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,1,4,1,0⟩,⟨0,-618,50,0,0,0,0,40,21,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,1,4,1,1⟩,⟨0,-671,0,0,0,0,0,65,21,0,0,0,2,0,0,0⟩⟩,
    ⟨⟨2,6,1,4,1,2⟩,⟨83,-640,0,0,0,0,0,34,10,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,1,4,1,3⟩,⟨26,-543,4,0,0,0,0,34,7,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,1,4,1,4⟩,⟨1515,-834,0,0,0,0,0,25,4,0,0,0,24,9,33,18⟩⟩,
    ⟨⟨2,6,2,4,0,0⟩,⟨0,-511,0,0,0,0,0,0,0,33,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,2,4,0,1⟩,⟨17,-645,0,0,0,0,0,0,13,0,0,0,0,0,15,0⟩⟩,
    ⟨⟨2,6,2,4,0,2⟩,⟨7,-709,0,0,0,0,0,126,22,0,0,0,3,0,15,0⟩⟩,
    ⟨⟨2,6,2,4,0,3⟩,⟨97,-569,0,0,0,0,0,0,2,0,0,0,0,0,15,0⟩⟩,
    ⟨⟨2,6,2,4,0,4⟩,⟨1,-904,0,0,1560,0,0,0,47,0,0,0,41,26,18,3⟩⟩,
    ⟨⟨2,6,0,5,1,0⟩,⟨0,-620,22,0,0,0,0,54,8,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,0,5,1,1⟩,⟨0,-711,0,0,0,0,0,65,8,0,0,0,0,0,15,0⟩⟩,
    ⟨⟨2,6,0,5,1,2⟩,⟨0,-706,0,0,0,0,0,34,0,0,0,0,15,0,13,0⟩⟩,
    ⟨⟨2,6,0,5,1,3⟩,⟨0,-675,0,0,0,0,0,34,0,0,0,0,0,0,13,0⟩⟩,
    ⟨⟨2,6,0,5,1,4⟩,⟨0,-578,0,0,0,0,0,34,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,1,5,0,0⟩,⟨0,-582,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,1,5,0,1⟩,⟨0,-669,0,0,0,0,0,0,0,0,0,0,0,0,12,0⟩⟩,
    ⟨⟨2,6,1,5,0,2⟩,⟨0,-695,0,0,0,0,0,0,0,0,0,0,4,0,15,0⟩⟩,
    ⟨⟨2,6,1,5,0,3⟩,⟨116,-686,0,0,0,0,0,0,0,0,0,0,2,0,14,0⟩⟩,
    ⟨⟨2,6,1,5,0,4⟩,⟨59,-576,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,0,6,0,0⟩,⟨0,-648,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,0,6,0,1⟩,⟨0,-717,0,0,0,0,0,0,0,72,0,0,15,0,15,0⟩⟩,
    ⟨⟨2,6,0,6,0,2⟩,⟨0,-862,0,0,0,0,0,0,0,0,0,0,19,4,43,28⟩⟩,
    ⟨⟨2,6,0,6,0,3⟩,⟨0,-717,0,0,0,0,0,0,0,0,167,0,15,0,15,0⟩⟩,
    ⟨⟨2,6,0,6,0,4⟩,⟨0,-717,0,0,0,0,0,0,0,0,61,0,15,0,15,0⟩⟩,
    ⟨⟨2,7,0,3,4,0⟩,⟨0,-809,-46,0,0,0,0,73,0,0,31,0,15,0,0,0⟩⟩,
    ⟨⟨2,7,0,3,4,1⟩,⟨0,-809,-37,0,0,0,0,64,0,0,28,0,15,0,0,0⟩⟩,
    ⟨⟨2,7,0,3,4,2⟩,⟨0,-765,0,0,0,0,0,3,0,0,0,0,7,0,0,0⟩⟩,
    ⟨⟨2,7,0,3,4,3⟩,⟨0,-588,0,0,0,0,0,3,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,1,3,3,0⟩,⟨-119,-854,3,0,0,0,0,38,6,0,23,0,27,12,0,0⟩⟩,
    ⟨⟨2,7,1,3,3,1⟩,⟨0,-926,0,0,0,0,0,33,7,0,20,0,42,27,6,0⟩⟩,
    ⟨⟨2,7,1,3,3,2⟩,⟨0,-765,0,0,0,0,0,3,0,0,0,0,7,0,0,0⟩⟩,
    ⟨⟨2,7,1,3,3,3⟩,⟨1395,-1038,-185,0,0,0,0,93,3,0,0,0,46,32,24,9⟩⟩,
    ⟨⟨2,7,2,3,2,0⟩,⟨-163,-838,1,0,0,0,0,28,16,0,0,0,32,17,0,0⟩⟩,
    ⟨⟨2,7,2,3,2,1⟩,⟨-91,-892,3,-49,0,0,0,58,6,0,0,0,46,32,0,0⟩⟩,
    ⟨⟨2,7,2,3,2,2⟩,⟨-20,-769,3,-24,0,0,0,3,12,0,0,0,15,0,0,0⟩⟩,
    ⟨⟨2,7,2,3,2,3⟩,⟨-277,-1225,-162,0,1718,0,0,69,5,0,0,0,76,93,46,32⟩⟩,
    ⟨⟨2,7,3,3,1,0⟩,⟨-73,-850,62,0,0,0,0,7,13,0,0,0,15,0,11,0⟩⟩,
    ⟨⟨2,7,3,3,1,1⟩,⟨-97,-970,0,-60,0,0,0,70,34,0,0,0,51,42,15,0⟩⟩,
    ⟨⟨2,7,3,3,1,2⟩,⟨28,-886,7,-47,0,0,0,0,29,0,0,0,38,23,0,0⟩⟩,
    ⟨⟨2,7,3,3,1,3⟩,⟨-258,-1220,-100,0,1745,0,0,67,0,0,0,0,76,93,46,32⟩⟩,
    ⟨⟨2,7,4,3,0,0⟩,⟨3,-858,0,0,0,0,0,0,0,0,0,0,15,0,4,0⟩⟩,
    ⟨⟨2,7,4,3,0,1⟩,⟨20,-898,0,0,0,0,0,10,0,0,0,0,15,0,14,0⟩⟩,
    ⟨⟨2,7,4,3,0,2⟩,⟨116,-916,0,-17,0,0,0,0,0,27,0,0,22,7,15,0⟩⟩,
    ⟨⟨2,7,4,3,0,3⟩,⟨-187,-1220,0,0,1721,0,0,16,0,0,0,0,76,93,46,32⟩⟩,
    ⟨⟨2,7,0,4,3,0⟩,⟨0,-801,0,0,0,0,0,56,13,0,0,0,14,0,0,0⟩⟩,
    ⟨⟨2,7,0,4,3,1⟩,⟨0,-831,0,0,0,0,0,56,13,0,35,0,18,3,13,0⟩⟩,
    ⟨⟨2,7,0,4,3,2⟩,⟨0,-778,0,0,0,0,0,3,0,0,0,0,7,0,15,0⟩⟩,
    ⟨⟨2,7,0,4,3,3⟩,⟨0,-670,0,0,0,0,0,3,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,0,4,3,4⟩,⟨0,-512,0,0,0,0,0,3,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,1,4,2,0⟩,⟨0,-808,18,0,0,0,0,29,24,0,20,0,15,0,0,0⟩⟩,
    ⟨⟨2,7,1,4,2,1⟩,⟨3,-867,0,0,0,0,0,46,23,0,27,0,27,12,13,0⟩⟩,
    ⟨⟨2,7,1,4,2,2⟩,⟨59,-798,1,0,0,0,0,14,1,2,0,0,15,0,15,0⟩⟩,
    ⟨⟨2,7,1,4,2,3⟩,⟨1,-676,3,0,0,0,0,14,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,1,4,2,4⟩,⟨2,-1026,-25,0,1490,0,0,1,5,0,0,0,46,32,46,32⟩⟩,
    ⟨⟨2,7,2,4,1,0⟩,⟨-67,-769,62,0,0,0,0,10,29,0,42,0,15,0,0,0⟩⟩,
    ⟨⟨2,7,2,4,1,1⟩,⟨0,-897,0,0,0,0,0,41,29,0,23,0,43,28,9,0⟩⟩,
    ⟨⟨2,7,2,4,1,2⟩,⟨0,-872,0,0,0,0,0,71,19,9,0,0,33,18,15,0⟩⟩,
    ⟨⟨2,7,2,4,1,3⟩,⟨59,-737,3,0,0,0,0,8,17,0,0,0,8,0,0,0⟩⟩,
    ⟨⟨2,7,2,4,1,4⟩,⟨-94,-1115,-24,0,1632,0,0,0,23,0,0,0,66,72,46,32⟩⟩,
    ⟨⟨2,7,3,4,0,0⟩,⟨0,-731,0,0,0,0,0,0,0,19,0,0,0,0,4,0⟩⟩,
    ⟨⟨2,7,3,4,0,1⟩,⟨2,-853,0,21,0,0,0,18,15,0,0,0,15,0,18,3⟩⟩,
    ⟨⟨2,7,3,4,0,2⟩,⟨18,-912,0,0,0,0,0,63,29,0,0,0,39,24,15,0⟩⟩,
    ⟨⟨2,7,3,4,0,3⟩,⟨135,-814,0,0,0,0,0,0,15,0,0,0,13,0,15,0⟩⟩,
    ⟨⟨2,7,3,4,0,4⟩,⟨-100,-1160,0,0,1684,0,0,0,34,0,0,0,76,93,46,32⟩⟩,
    ⟨⟨2,7,0,5,2,0⟩,⟨0,-783,46,0,0,0,0,10,13,0,0,0,9,0,8,0⟩⟩,
    ⟨⟨2,7,0,5,2,1⟩,⟨0,-875,32,12,0,0,0,10,13,0,71,0,22,7,34,19⟩⟩,
    ⟨⟨2,7,0,5,2,2⟩,⟨0,-874,4,0,0,0,0,0,0,55,8,0,20,5,45,30⟩⟩,
    ⟨⟨2,7,0,5,2,3⟩,⟨0,-835,0,0,0,0,0,0,0,0,6,0,15,0,39,24⟩⟩,
    ⟨⟨2,7,0,5,2,4⟩,⟨0,-690,0,0,0,0,0,3,0,0,0,0,2,0,15,0⟩⟩,
    ⟨⟨2,7,1,5,1,0⟩,⟨0,-790,23,0,0,0,0,19,28,0,0,0,11,0,2,0⟩⟩,
    ⟨⟨2,7,1,5,1,1⟩,⟨0,-858,24,40,0,0,0,18,29,0,71,0,22,7,15,0⟩⟩,
    ⟨⟨2,7,1,5,1,2⟩,⟨4,-911,3,0,0,0,0,0,8,18,7,0,30,15,43,28⟩⟩,
    ⟨⟨2,7,1,5,1,3⟩,⟨64,-872,3,0,0,0,0,0,0,0,0,0,24,9,43,28⟩⟩,
    ⟨⟨2,7,1,5,1,4⟩,⟨6,-693,0,0,0,0,0,9,0,0,0,0,4,0,15,0⟩⟩,
    ⟨⟨2,7,2,5,0,0⟩,⟨0,-705,0,0,0,0,0,0,0,41,0,0,0,0,6,0⟩⟩,
    ⟨⟨2,7,2,5,0,1⟩,⟨0,-854,0,13,0,0,0,0,39,64,0,0,29,14,15,0⟩⟩,
    ⟨⟨2,7,2,5,0,2⟩,⟨2,-934,0,0,0,0,0,0,45,34,0,0,46,32,22,7⟩⟩,
    ⟨⟨2,7,2,5,0,3⟩,⟨0,-928,0,0,0,0,0,58,47,0,0,0,46,32,20,5⟩⟩,
    ⟨⟨2,7,2,5,0,4⟩,⟨26,-738,0,0,0,0,0,6,24,0,0,0,8,0,15,0⟩⟩,
    ⟨⟨2,7,0,6,1,0⟩,⟨0,-802,46,0,0,0,0,10,13,0,0,0,12,0,11,0⟩⟩,
    ⟨⟨2,7,0,6,1,1⟩,⟨0,-983,10,0,0,0,0,8,21,0,0,0,41,26,46,32⟩⟩,
    ⟨⟨2,7,0,6,1,2⟩,⟨0,-999,2,0,0,0,0,0,24,0,74,0,44,29,46,32⟩⟩,
    ⟨⟨2,7,0,6,1,3⟩,⟨0,-1035,0,3,0,0,0,0,30,0,8,0,51,42,46,32⟩⟩,
    ⟨⟨2,7,0,6,1,4⟩,⟨0,-925,0,0,0,0,0,0,9,0,8,0,29,14,46,32⟩⟩,
    ⟨⟨2,7,1,6,0,0⟩,⟨1,-734,0,0,0,0,0,0,0,58,0,0,0,0,10,0⟩⟩,
    ⟨⟨2,7,1,6,0,1⟩,⟨0,-872,0,53,0,0,0,0,0,82,0,0,21,6,33,18⟩⟩,
    ⟨⟨2,7,1,6,0,2⟩,⟨0,-959,0,10,0,0,0,0,13,134,0,0,36,21,46,32⟩⟩,
    ⟨⟨2,7,1,6,0,3⟩,⟨4,-1018,0,10,0,0,0,0,24,0,20,0,48,36,46,32⟩⟩,
    ⟨⟨2,7,1,6,0,4⟩,⟨42,-952,0,0,0,0,0,0,38,0,0,0,46,32,27,12⟩⟩,
    ⟨⟨2,7,0,7,0,1⟩,⟨0,-824,0,31,0,0,0,0,25,321,0,0,15,0,15,0⟩⟩,
    ⟨⟨2,7,0,7,0,2⟩,⟨0,-1007,0,0,0,0,0,0,25,324,0,0,46,32,46,32⟩⟩,
    ⟨⟨2,7,0,7,0,3⟩,⟨0,-1007,0,0,0,0,0,0,25,0,384,0,46,32,46,32⟩⟩,
    ⟨⟨2,7,0,7,0,4⟩,⟨0,-793,0,0,0,0,0,0,25,0,503,0,15,0,15,0⟩⟩,
    ⟨⟨2,8,0,3,5,0⟩,⟨0,-969,-169,0,0,0,0,104,0,0,31,0,46,32,8,0⟩⟩,
    ⟨⟨2,8,0,3,5,1⟩,⟨0,-922,-165,-4,0,0,0,100,0,0,30,0,38,23,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,2⟩,⟨0,-732,-202,0,0,0,0,74,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,3⟩,⟨0,-735,-54,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,0⟩,⟨-335,-991,-146,0,0,0,0,69,14,0,15,0,49,38,15,0⟩⟩,
    ⟨⟨2,8,1,3,4,1⟩,⟨-289,-970,-89,-66,0,0,0,49,1,0,21,0,45,30,15,0⟩⟩,
    ⟨⟨2,8,1,3,4,2⟩,⟨0,-842,-146,-62,0,0,0,49,6,0,2,0,22,7,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,3⟩,⟨1275,-1071,-262,0,0,0,0,100,0,0,0,0,46,32,24,9⟩⟩,
    ⟨⟨2,8,2,3,3,0⟩,⟨-355,-1062,-115,0,0,0,0,29,19,0,0,0,74,88,19,4⟩⟩,
    ⟨⟨2,8,2,3,3,1⟩,⟨-275,-996,-171,-102,0,0,0,78,28,0,0,0,60,60,15,0⟩⟩,
    ⟨⟨2,8,2,3,3,2⟩,⟨-156,-871,-62,-91,0,0,0,5,13,0,0,0,34,19,4,0⟩⟩,
    ⟨⟨2,8,2,3,3,3⟩,⟨-419,-1229,-249,0,1740,0,0,84,10,0,0,0,72,84,42,27⟩⟩,
    ⟨⟨2,8,3,3,2,0⟩,⟨-283,-1151,-82,0,0,0,0,17,13,0,0,0,76,93,46,32⟩⟩,
    ⟨⟨2,8,3,3,2,1⟩,⟨-374,-1243,-221,-135,0,0,0,69,58,0,0,0,107,188,46,32⟩⟩,
    ⟨⟨2,8,3,3,2,2⟩,⟨-158,-1058,-34,-105,0,0,0,0,34,0,0,0,76,93,15,0⟩⟩,
    ⟨⟨2,8,3,3,2,3⟩,⟨-398,-1256,-204,0,1766,0,0,72,12,0,0,0,76,93,46,32⟩⟩,
    ⟨⟨2,8,4,3,1,0⟩,⟨-752,-1579,-462,0,0,0,61,0,0,0,0,0,76,93,46,32⟩⟩,
    ⟨⟨2,8,4,3,1,1⟩,⟨-298,-1256,-75,-128,0,0,0,9,40,0,0,0,107,188,46,32⟩⟩,
    ⟨⟨2,8,4,3,1,2⟩,⟨-178,-1251,0,-128,0,0,0,0,34,33,0,0,107,188,46,32⟩⟩,
    ⟨⟨2,8,4,3,1,3⟩,⟨-982,-1762,-597,0,1739,0,73,19,0,0,0,0,76,93,46,32⟩⟩,
    ⟨⟨2,8,5,3,0,0⟩,⟨-131,-1226,0,0,0,0,0,0,0,0,0,0,76,93,46,32⟩⟩,
    ⟨⟨2,8,5,3,0,1⟩,⟨-65,-1107,0,-29,0,0,0,0,0,0,0,0,41,26,25,10⟩⟩,
    ⟨⟨2,8,5,3,0,2⟩,⟨0,-1165,0,-64,0,0,0,0,0,58,0,0,69,78,33,18⟩⟩,
    ⟨⟨2,8,5,3,0,3⟩,⟨-177,-1223,0,0,1636,0,0,0,0,14,0,0,33,18,46,32⟩⟩,
    ⟨⟨2,8,0,4,4,0⟩,⟨0,-998,-27,0,0,0,0,88,0,0,121,0,48,36,24,9⟩⟩,
    ⟨⟨2,8,0,4,4,1⟩,⟨0,-1087,-112,-33,0,0,0,158,0,0,35,0,63,66,39,24⟩⟩,
    ⟨⟨2,8,0,4,4,2⟩,⟨0,-838,-127,0,0,0,0,37,0,0,0,0,21,6,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,3⟩,⟨0,-779,-54,0,0,0,0,0,0,0,0,0,9,0,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,4⟩,⟨0,-634,0,0,0,0,0,0,0,0,18,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,0⟩,⟨-236,-1044,0,0,0,0,0,54,10,0,58,0,56,52,31,16⟩⟩,
    ⟨⟨2,8,1,4,3,1⟩,⟨-220,-1131,-123,-41,0,0,0,146,16,0,15,0,71,82,46,32⟩⟩,
    ⟨⟨2,8,1,4,3,2⟩,⟨0,-948,-95,-7,0,0,0,29,10,0,0,0,40,25,15,0⟩⟩,
    ⟨⟨2,8,1,4,3,3⟩,⟨0,-837,3,-14,0,0,0,0,0,0,0,0,19,4,9,0⟩⟩,
    ⟨⟨2,8,1,4,3,4⟩,⟨2,-1032,-206,0,1467,0,0,87,4,0,0,0,46,32,32,17⟩⟩,
    ⟨⟨2,8,2,4,2,0⟩,⟨-278,-1005,29,0,0,0,0,18,32,0,0,0,62,64,15,0⟩⟩,
    ⟨⟨2,8,2,4,2,1⟩,⟨-269,-1189,-96,-67,0,0,0,111,24,0,0,0,92,141,46,32⟩⟩,
    ⟨⟨2,8,2,4,2,2⟩,⟨-68,-1035,-120,-47,0,0,0,34,30,0,0,0,70,80,17,2⟩⟩,
    ⟨⟨2,8,2,4,2,3⟩,⟨0,-884,0,-29,0,0,0,0,18,0,0,0,36,21,6,0⟩⟩,
    ⟨⟨2,8,2,4,2,4⟩,⟨-232,-1178,-216,0,1747,0,0,72,23,0,0,0,76,93,40,25⟩⟩,
    ⟨⟨2,8,3,4,1,0⟩,⟨-175,-967,128,0,0,0,0,42,9,0,0,0,51,42,16,1⟩⟩,
    ⟨⟨2,8,3,4,1,1⟩,⟨-237,-1223,-42,-66,0,0,0,56,26,0,0,0,106,184,46,32⟩⟩,
    ⟨⟨2,8,3,4,1,2⟩,⟨-120,-1210,-18,-85,0,0,0,12,31,24,0,0,102,171,46,32⟩⟩,
    ⟨⟨2,8,3,4,1,3⟩,⟨8,-1010,0,-39,0,0,4,0,21,0,0,0,56,52,15,0⟩⟩,
    ⟨⟨2,8,3,4,1,4⟩,⟨-293,-1274,-230,0,1853,0,0,87,27,0,0,0,97,156,46,32⟩⟩,
    ⟨⟨2,8,4,4,0,0⟩,⟨-70,-1004,0,0,0,0,0,70,0,0,0,0,30,15,35,20⟩⟩,
    ⟨⟨2,8,4,4,0,1⟩,⟨-163,-1233,0,-77,0,0,0,0,33,0,0,0,107,188,46,32⟩⟩,
    ⟨⟨2,8,4,4,0,2⟩,⟨-105,-1233,0,-77,0,0,0,0,33,0,0,0,107,188,46,32⟩⟩,
    ⟨⟨2,8,4,4,0,3⟩,⟨0,-1214,0,-41,0,0,10,0,15,0,0,0,71,82,46,32⟩⟩,
    ⟨⟨2,8,4,4,0,4⟩,⟨-329,-1310,0,0,1935,0,0,109,33,0,0,0,107,188,46,32⟩⟩,
    ⟨⟨2,8,0,5,3,0⟩,⟨0,-978,0,0,0,0,0,60,0,0,0,0,44,29,25,10⟩⟩,
    ⟨⟨2,8,0,5,3,1⟩,⟨0,-1012,0,32,0,0,0,54,0,0,126,0,50,40,30,15⟩⟩,
    ⟨⟨2,8,0,5,3,2⟩,⟨0,-941,-62,0,0,0,0,0,0,80,0,0,46,32,24,9⟩⟩,
    ⟨⟨2,8,0,5,3,3⟩,⟨0,-906,-54,0,0,0,0,0,0,0,0,0,45,30,15,0⟩⟩,
    ⟨⟨2,8,0,5,3,4⟩,⟨0,-771,0,0,0,0,0,0,0,0,18,0,15,0,7,0⟩⟩,
    ⟨⟨2,8,1,5,2,0⟩,⟨-19,-1000,2,0,0,0,0,22,23,0,162,0,46,32,39,24⟩⟩,
    ⟨⟨2,8,1,5,2,1⟩,⟨-193,-1096,1,16,0,0,0,0,35,0,87,0,63,66,48,36⟩⟩,
    ⟨⟨2,8,1,5,2,2⟩,⟨-73,-1085,-134,14,0,0,0,25,36,51,0,0,61,62,46,32⟩⟩,
    ⟨⟨2,8,1,5,2,3⟩,⟨-8,-1007,-96,5,0,0,0,6,24,41,0,0,46,32,46,32⟩⟩,
    ⟨⟨2,8,1,5,2,4⟩,⟨0,-856,-3,0,0,0,0,0,0,0,8,0,18,3,42,27⟩⟩,
    ⟨⟨2,8,2,5,1,0⟩,⟨-234,-891,23,0,0,0,0,18,34,0,0,0,33,18,15,0⟩⟩,
    ⟨⟨2,8,2,5,1,1⟩,⟨-262,-1024,0,3,0,0,0,19,32,0,0,0,53,46,42,27⟩⟩,
    ⟨⟨2,8,2,5,1,2⟩,⟨-167,-1115,-208,-5,0,0,0,62,44,0,0,0,74,88,46,32⟩⟩,
    ⟨⟨2,8,2,5,1,3⟩,⟨-25,-1087,-59,0,0,0,0,0,38,66,0,0,67,74,46,32⟩⟩,
    ⟨⟨2,8,2,5,1,4⟩,⟨0,-871,0,0,0,0,0,0,18,0,6,0,28,13,30,15⟩⟩,
    ⟨⟨2,8,3,5,0,0⟩,⟨-132,-872,0,0,0,0,0,0,18,0,0,0,15,0,27,12⟩⟩,
    ⟨⟨2,8,3,5,0,1⟩,⟨-164,-1085,0,0,0,0,0,0,45,0,0,0,67,74,46,32⟩⟩,
    ⟨⟨2,8,3,5,0,2⟩,⟨-279,-1293,0,-45,0,0,0,95,51,0,0,0,107,188,76,93⟩⟩,
    ⟨⟨2,8,3,5,0,3⟩,⟨-82,-1166,0,-31,0,0,0,0,61,55,0,0,94,147,46,32⟩⟩,
    ⟨⟨2,8,3,5,0,4⟩,⟨0,-912,0,0,0,0,0,0,45,0,0,0,42,27,21,6⟩⟩,
    ⟨⟨2,8,0,6,2,0⟩,⟨0,-947,0,0,0,0,0,65,0,0,0,0,39,24,19,4⟩⟩,
    ⟨⟨2,8,0,6,2,1⟩,⟨0,-1105,27,16,0,0,0,12,0,0,72,0,65,70,46,32⟩⟩,
    ⟨⟨2,8,0,6,2,2⟩,⟨0,-984,-223,36,0,0,0,0,0,0,0,0,46,32,25,10⟩⟩,
    ⟨⟨2,8,0,6,2,3⟩,⟨0,-1082,-80,20,0,0,0,0,0,0,0,0,61,62,42,27⟩⟩,
    ⟨⟨2,8,0,6,2,4⟩,⟨0,-968,0,0,0,0,0,0,0,0,22,0,48,36,29,14⟩⟩,
    ⟨⟨2,8,1,6,1,0⟩,⟨0,-1033,13,0,0,0,0,0,35,0,0,0,53,46,37,22⟩⟩,
    ⟨⟨2,8,1,6,1,1⟩,⟨-338,-1096,0,16,0,0,0,0,35,0,0,0,63,66,48,36⟩⟩,
    ⟨⟨2,8,1,6,1,2⟩,⟨-200,-1162,-66,0,0,0,0,0,39,57,41,0,76,93,56,52⟩⟩,
    ⟨⟨2,8,1,6,1,3⟩,⟨-121,-1268,-179,-13,0,0,0,17,35,74,0,0,92,141,76,93⟩⟩,
    ⟨⟨2,8,1,6,1,4⟩,⟨0,-1122,0,0,0,0,0,0,45,0,15,0,74,88,46,32⟩⟩,
    ⟨⟨2,8,2,6,0,0⟩,⟨0,-937,0,0,0,0,0,0,0,53,0,0,30,15,46,32⟩⟩,
    ⟨⟨2,8,2,6,0,1⟩,⟨-247,-1015,0,20,0,0,0,0,19,0,0,0,49,38,46,32⟩⟩,
    ⟨⟨2,8,2,6,0,2⟩,⟨-278,-1102,0,-2,0,0,0,0,41,0,0,0,71,82,46,32⟩⟩,
    ⟨⟨2,8,2,6,0,3⟩,⟨-197,-1298,0,-36,0,0,0,0,44,0,0,0,105,180,76,93⟩⟩,
    ⟨⟨2,8,2,6,0,4⟩,⟨-40,-1112,0,-4,0,0,0,0,44,0,0,0,73,86,46,32⟩⟩,
    ⟨⟨2,8,0,7,1,1⟩,⟨0,-1288,0,-14,0,0,0,0,0,3,0,0,96,153,76,93⟩⟩,
    ⟨⟨2,8,0,7,1,2⟩,⟨0,-1288,1,-14,0,0,0,0,0,166,0,0,96,153,76,93⟩⟩,
    ⟨⟨2,8,0,7,1,3⟩,⟨0,-1354,2,-25,0,0,0,0,0,0,200,0,107,188,87,126⟩⟩,
    ⟨⟨2,8,0,7,1,4⟩,⟨0,-1354,0,-25,0,0,0,0,0,0,59,0,107,188,87,126⟩⟩,
    ⟨⟨2,8,1,7,0,1⟩,⟨0,-824,0,35,0,0,0,0,24,510,0,0,15,0,15,0⟩⟩,
    ⟨⟨2,8,1,7,0,2⟩,⟨0,-1007,0,5,0,0,0,0,24,584,0,0,46,32,46,32⟩⟩,
    ⟨⟨2,8,1,7,0,3⟩,⟨0,-1007,0,5,0,0,0,0,24,0,622,0,46,32,46,32⟩⟩,
    ⟨⟨2,8,1,7,0,4⟩,⟨0,-788,0,0,0,0,0,0,24,0,651,0,15,0,15,0⟩⟩,
    ⟨⟨2,8,0,8,0,2⟩,⟨0,-1105,0,16,0,0,0,0,0,582,0,0,65,70,46,32⟩⟩,
    ⟨⟨2,8,0,8,0,3⟩,⟨0,-1171,0,5,0,0,0,0,0,1227,0,0,76,93,57,54⟩⟩,
    ⟨⟨2,8,0,8,0,4⟩,⟨0,-1105,0,16,0,0,0,0,0,0,699,0,65,70,46,32⟩⟩,
    ⟨⟨3,9,0,6,3,0⟩,⟨0,-732,-1652,0,0,0,0,97,23,0,0,0,0,0,0,0⟩⟩ ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma cover230 : table230.map Row.y = types spec230 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma check230 : test spec230 weights230 table230 = true := by
  rw [test,Bool.and_eq_true]
  constructor
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 9
  · decide +kernel
  apply checkStrip 9
  · decide +kernel
  apply checkStrip 10
  · decide +kernel
  apply checkStrip 11
  · decide +kernel
  apply checkStrip 12
  · decide +kernel
  apply checkStrip 13
  · decide +kernel
  apply checkStrip 14
  · decide +kernel
  apply checkStrip 17
  · decide +kernel
  apply checkStrip 21
  · decide +kernel
  apply checkStrip 29
  · decide +kernel
  decide +kernel

def spec240 : Spec := ⟨2,5,1,0,4,3,0⟩

def weights240 : Global := ⟨139,-557,517,-608,0,-31,128,332,0,4,5⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
def table240 : List Row :=
  [ ⟨⟨0,9,0,5,4,0⟩,⟨0,-121,-253,0,0,0,7,0,24,0,0,0,26,33,34,57⟩⟩,
    ⟨⟨0,9,0,5,4,1⟩,⟨0,-88,-226,19,0,0,2,2,20,0,43,0,26,33,37,68⟩⟩,
    ⟨⟨0,9,0,5,4,2⟩,⟨0,-74,-247,19,0,0,0,22,20,0,0,0,26,33,37,68⟩⟩,
    ⟨⟨0,9,0,5,4,3⟩,⟨0,-122,-296,14,0,0,6,0,22,0,0,0,27,36,37,68⟩⟩,
    ⟨⟨0,9,0,5,4,4⟩,⟨0,-80,-247,14,0,0,0,0,22,0,0,0,27,36,37,68⟩⟩,
    ⟨⟨0,9,0,5,4,5⟩,⟨0,-43,-229,0,0,0,0,4,26,0,0,0,26,33,29,42⟩⟩,
    ⟨⟨0,9,0,4,5,0⟩,⟨0,7,-116,0,0,0,0,0,31,0,0,0,16,12,16,12⟩⟩,
    ⟨⟨0,9,0,4,5,1⟩,⟨0,0,-140,24,0,0,0,0,33,0,0,0,18,16,16,12⟩⟩,
    ⟨⟨0,9,0,4,5,2⟩,⟨0,0,-150,24,0,0,0,0,33,0,0,0,18,16,16,12⟩⟩,
    ⟨⟨0,9,0,4,5,3⟩,⟨0,1,-167,0,0,0,0,0,38,0,0,0,22,24,16,12⟩⟩,
    ⟨⟨0,9,0,4,5,4⟩,⟨0,1,-156,0,0,0,0,0,38,0,0,0,22,24,16,12⟩⟩,
    ⟨⟨1,6,0,0,6,1⟩,⟨0,0,-96,0,0,0,0,22,3,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,0⟩,⟨-282,0,-27,0,0,0,0,22,3,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,1⟩,⟨-390,0,-13,0,0,0,0,11,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,0⟩,⟨-204,0,-33,0,36,0,0,32,5,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,1⟩,⟨-239,0,-19,0,0,0,0,22,2,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,0⟩,⟨-118,0,11,0,0,0,0,13,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,1⟩,⟨-176,0,17,0,0,0,0,13,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,0⟩,⟨-55,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,1⟩,⟨-97,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,0⟩,⟨-43,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,1⟩,⟨-72,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,0,0,7,1⟩,⟨0,0,-139,0,0,0,0,23,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,0⟩,⟨-515,0,-30,0,0,0,0,12,1,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,1⟩,⟨-428,0,-121,0,0,0,0,27,18,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,0⟩,⟨-336,0,1,0,0,0,0,16,0,0,5,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,1⟩,⟨-388,0,0,0,0,0,0,10,0,4,4,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,0⟩,⟨-191,0,-37,0,57,0,0,10,2,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,1⟩,⟨-235,0,-28,0,0,0,0,9,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,0⟩,⟨-130,0,-24,0,30,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,1⟩,⟨-174,0,-19,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,0⟩,⟨-99,0,-56,0,10,0,0,0,5,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,1⟩,⟨-143,0,-21,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,0⟩,⟨-92,0,-26,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,1⟩,⟨-121,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,7,0,0,0⟩,⟨-82,0,0,0,-10,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,6,0,3,3,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,6,1,3,0⟩⟩,
    ⟨⟨2,6,0,3,3,1⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,6,1,3,0⟩⟩,
    ⟨⟨2,6,0,3,3,2⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,6,1,3,0⟩⟩,
    ⟨⟨2,6,0,3,3,3⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0⟩⟩,
    ⟨⟨2,6,1,3,2,0⟩,⟨55,0,0,0,0,0,0,0,12,0,0,0,10,5,0,0⟩⟩,
    ⟨⟨2,6,1,3,2,1⟩,⟨55,0,0,0,0,0,0,0,7,0,0,0,10,5,0,0⟩⟩,
    ⟨⟨2,6,1,3,2,2⟩,⟨69,0,0,0,0,0,0,0,5,0,0,0,9,4,2,0⟩⟩,
    ⟨⟨2,6,1,3,2,3⟩,⟨303,0,0,0,0,0,0,0,8,0,0,0,5,0,0,0⟩⟩,
    ⟨⟨2,6,2,3,1,0⟩,⟨96,0,0,0,0,0,0,0,42,0,0,0,13,8,0,0⟩⟩,
    ⟨⟨2,6,2,3,1,1⟩,⟨101,0,0,0,0,0,0,0,44,0,0,0,13,8,0,0⟩⟩,
    ⟨⟨2,6,2,3,1,2⟩,⟨105,0,0,0,0,0,0,0,42,0,0,0,13,8,0,0⟩⟩,
    ⟨⟨2,6,2,3,1,3⟩,⟨107,0,0,0,218,0,0,0,34,0,0,0,5,0,0,0⟩⟩,
    ⟨⟨2,6,3,3,0,0⟩,⟨152,0,0,0,0,0,0,0,0,0,0,0,4,0,5,0⟩⟩,
    ⟨⟨2,6,3,3,0,1⟩,⟨148,2,0,0,0,0,0,0,4,0,0,0,0,0,9,4⟩⟩,
    ⟨⟨2,6,3,3,0,2⟩,⟨152,2,0,0,0,0,0,0,8,0,0,0,4,0,5,0⟩⟩,
    ⟨⟨2,6,3,3,0,3⟩,⟨145,2,0,0,202,0,0,0,8,0,0,0,1,0,5,0⟩⟩,
    ⟨⟨2,6,0,4,2,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,0⟩⟩,
    ⟨⟨2,6,0,4,2,1⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,0⟩⟩,
    ⟨⟨2,6,0,4,2,2⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,0⟩⟩,
    ⟨⟨2,6,0,4,2,3⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,0⟩⟩,
    ⟨⟨2,6,0,4,2,4⟩,⟨0,1,0,0,0,0,0,0,0,0,0,0,4,0,5,0⟩⟩,
    ⟨⟨2,6,1,4,1,0⟩,⟨42,1,0,0,0,0,0,0,9,0,0,0,10,5,1,0⟩⟩,
    ⟨⟨2,6,1,4,1,1⟩,⟨56,0,0,0,0,0,0,0,12,0,0,0,9,4,2,0⟩⟩,
    ⟨⟨2,6,1,4,1,2⟩,⟨57,6,0,0,0,0,0,0,8,0,0,0,8,3,5,0⟩⟩,
    ⟨⟨2,6,1,4,1,3⟩,⟨66,6,0,0,0,0,0,0,8,0,0,0,8,3,5,0⟩⟩,
    ⟨⟨2,6,1,4,1,4⟩,⟨303,6,0,0,0,0,0,0,8,0,0,0,2,0,5,0⟩⟩,
    ⟨⟨2,6,2,4,0,0⟩,⟨90,0,0,0,0,0,0,0,0,0,0,0,11,6,5,0⟩⟩,
    ⟨⟨2,6,2,4,0,1⟩,⟨99,0,0,0,0,0,0,0,15,0,0,0,10,5,5,0⟩⟩,
    ⟨⟨2,6,2,4,0,2⟩,⟨99,0,0,0,0,0,0,0,15,0,0,0,10,5,5,0⟩⟩,
    ⟨⟨2,6,2,4,0,3⟩,⟨104,0,0,0,0,0,0,0,15,0,0,0,10,5,5,0⟩⟩,
    ⟨⟨2,6,2,4,0,4⟩,⟨72,-8,0,0,253,0,0,0,16,0,0,0,5,0,5,0⟩⟩,
    ⟨⟨2,6,0,5,1,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,0⟩⟩,
    ⟨⟨2,6,0,5,1,1⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,0⟩⟩,
    ⟨⟨2,6,0,5,1,2⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,0⟩⟩,
    ⟨⟨2,6,0,5,1,3⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,0⟩⟩,
    ⟨⟨2,6,0,5,1,4⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,0⟩⟩,
    ⟨⟨2,6,0,5,1,5⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,4,0,5,0⟩⟩,
    ⟨⟨2,6,1,5,0,0⟩,⟨28,2,0,0,0,0,0,0,0,0,0,0,8,3,4,0⟩⟩,
    ⟨⟨2,6,1,5,0,1⟩,⟨44,6,0,0,0,0,0,0,8,0,0,0,8,3,5,0⟩⟩,
    ⟨⟨2,6,1,5,0,2⟩,⟨60,-12,0,0,0,0,0,0,11,0,0,0,11,6,5,0⟩⟩,
    ⟨⟨2,6,1,5,0,3⟩,⟨57,-24,0,0,0,0,0,0,13,0,0,0,14,9,5,0⟩⟩,
    ⟨⟨2,6,1,5,0,4⟩,⟨71,3,0,-21,0,0,0,0,12,0,0,0,8,3,5,0⟩⟩,
    ⟨⟨2,6,1,5,0,5⟩,⟨303,-90,0,0,0,0,0,0,13,0,0,0,16,12,16,12⟩⟩,
    ⟨⟨2,6,0,6,0,1⟩,⟨0,0,0,0,0,0,0,0,0,47,0,0,5,0,5,0⟩⟩,
    ⟨⟨2,6,0,6,0,2⟩,⟨0,0,0,0,0,0,0,0,0,95,0,0,5,0,5,0⟩⟩,
    ⟨⟨2,6,0,6,0,3⟩,⟨0,-5,0,-2,0,0,0,0,0,159,0,0,6,1,5,0⟩⟩,
    ⟨⟨2,6,0,6,0,4⟩,⟨0,0,0,-1,0,0,0,0,0,0,119,0,5,0,5,0⟩⟩,
    ⟨⟨2,6,0,6,0,5⟩,⟨0,0,0,-1,0,0,0,0,0,0,84,0,5,0,5,0⟩⟩,
    ⟨⟨2,7,0,3,4,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,6,1,3,0⟩⟩,
    ⟨⟨2,7,0,3,4,1⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,6,1,3,0⟩⟩,
    ⟨⟨2,7,0,3,4,2⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,6,1,3,0⟩⟩,
    ⟨⟨2,7,0,3,4,3⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0⟩⟩,
    ⟨⟨2,7,1,3,3,0⟩,⟨34,0,0,0,0,0,0,0,0,0,0,0,9,4,0,0⟩⟩,
    ⟨⟨2,7,1,3,3,1⟩,⟨34,0,0,0,0,0,0,0,0,0,0,0,9,4,0,0⟩⟩,
    ⟨⟨2,7,1,3,3,2⟩,⟨41,0,0,0,0,0,0,0,0,0,0,0,9,4,0,0⟩⟩,
    ⟨⟨2,7,1,3,3,3⟩,⟨27,0,0,0,260,0,0,0,0,0,0,0,5,0,0,0⟩⟩,
    ⟨⟨2,7,2,3,2,0⟩,⟨69,0,0,0,0,0,0,0,14,0,0,0,12,7,0,0⟩⟩,
    ⟨⟨2,7,2,3,2,1⟩,⟨75,0,0,0,0,0,0,0,10,0,0,0,12,7,0,0⟩⟩,
    ⟨⟨2,7,2,3,2,2⟩,⟨82,0,0,0,0,0,0,0,6,0,0,0,12,7,0,0⟩⟩,
    ⟨⟨2,7,2,3,2,3⟩,⟨274,0,0,0,35,0,0,0,10,0,0,0,5,0,0,0⟩⟩,
    ⟨⟨2,7,3,3,1,0⟩,⟨114,-26,0,0,0,0,0,0,42,0,0,0,16,12,2,0⟩⟩,
    ⟨⟨2,7,3,3,1,1⟩,⟨107,-45,0,-26,0,0,0,0,44,0,0,0,19,18,5,0⟩⟩,
    ⟨⟨2,7,3,3,1,2⟩,⟨118,-30,0,-22,0,0,0,0,42,0,0,0,16,12,3,0⟩⟩,
    ⟨⟨2,7,3,3,1,3⟩,⟨78,-87,0,0,253,0,0,0,34,0,0,0,23,26,5,0⟩⟩,
    ⟨⟨2,7,4,3,0,0⟩,⟨168,-2,0,0,0,0,0,0,0,0,0,0,5,0,1,0⟩⟩,
    ⟨⟨2,7,4,3,0,1⟩,⟨168,-61,0,0,0,0,0,0,4,0,0,0,5,0,15,10⟩⟩,
    ⟨⟨2,7,4,3,0,2⟩,⟨168,-63,0,0,0,0,0,0,4,0,0,0,5,0,15,10⟩⟩,
    ⟨⟨2,7,4,3,0,3⟩,⟨111,-153,0,0,242,0,0,0,16,0,0,0,26,33,16,12⟩⟩,
    ⟨⟨2,7,0,4,3,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,6,1,3,0⟩⟩,
    ⟨⟨2,7,0,4,3,1⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,6,1,3,0⟩⟩,
    ⟨⟨2,7,0,4,3,2⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,6,1,3,0⟩⟩,
    ⟨⟨2,7,0,4,3,3⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,6,1,3,0⟩⟩,
    ⟨⟨2,7,0,4,3,4⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,3,0,4,0⟩⟩,
    ⟨⟨2,7,1,4,2,0⟩,⟨28,1,0,0,0,0,0,0,0,0,0,0,8,3,2,0⟩⟩,
    ⟨⟨2,7,1,4,2,1⟩,⟨35,1,0,0,0,0,0,0,0,0,0,0,8,3,2,0⟩⟩,
    ⟨⟨2,7,1,4,2,2⟩,⟨43,1,0,0,0,0,0,0,0,0,0,0,8,3,2,0⟩⟩,
    ⟨⟨2,7,1,4,2,3⟩,⟨44,1,0,0,0,0,0,0,0,0,0,0,8,3,2,0⟩⟩,
    ⟨⟨2,7,1,4,2,4⟩,⟨292,0,0,0,0,0,0,0,0,0,0,0,3,0,4,0⟩⟩,
    ⟨⟨2,7,2,4,1,0⟩,⟨68,0,0,0,0,0,0,0,11,0,0,0,12,7,0,0⟩⟩,
    ⟨⟨2,7,2,4,1,1⟩,⟨70,4,0,0,0,0,0,0,14,0,0,0,11,6,2,0⟩⟩,
    ⟨⟨2,7,2,4,1,2⟩,⟨75,4,0,0,0,0,0,0,11,0,0,0,9,4,5,0⟩⟩,
    ⟨⟨2,7,2,4,1,3⟩,⟨87,4,0,0,0,0,0,0,11,0,0,0,9,4,5,0⟩⟩,
    ⟨⟨2,7,2,4,1,4⟩,⟨50,-3,0,0,264,0,0,0,14,0,0,0,4,0,3,0⟩⟩,
    ⟨⟨2,7,3,4,0,0⟩,⟨113,0,0,0,0,0,0,0,0,0,0,0,3,0,6,1⟩⟩,
    ⟨⟨2,7,3,4,0,1⟩,⟨121,-10,0,0,0,0,0,0,13,0,0,0,9,4,5,0⟩⟩,
    ⟨⟨2,7,3,4,0,2⟩,⟨124,-31,0,0,0,0,0,0,7,0,0,0,5,0,14,9⟩⟩,
    ⟨⟨2,7,3,4,0,3⟩,⟨125,-21,0,-17,0,0,0,0,17,0,0,0,11,6,5,0⟩⟩,
    ⟨⟨2,7,3,4,0,4⟩,⟨83,-73,0,0,253,0,0,0,11,0,0,0,11,6,16,12⟩⟩,
    ⟨⟨2,7,0,5,2,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,5,0,4,0⟩⟩,
    ⟨⟨2,7,0,5,2,1⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,5,0,4,0⟩⟩,
    ⟨⟨2,7,0,5,2,2⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,5,0,4,0⟩⟩,
    ⟨⟨2,7,0,5,2,3⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,5,0,4,0⟩⟩,
    ⟨⟨2,7,0,5,2,4⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,5,0,4,0⟩⟩,
    ⟨⟨2,7,0,5,2,5⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,4,0,5,0⟩⟩,
    ⟨⟨2,7,1,5,1,0⟩,⟨10,1,0,0,0,0,0,0,0,0,0,0,7,2,4,0⟩⟩,
    ⟨⟨2,7,1,5,1,1⟩,⟨23,1,0,0,0,0,0,0,0,0,0,0,7,2,4,0⟩⟩,
    ⟨⟨2,7,1,5,1,2⟩,⟨30,1,0,0,0,0,0,0,0,0,0,0,7,2,4,0⟩⟩,
    ⟨⟨2,7,1,5,1,3⟩,⟨44,1,0,0,0,0,0,0,0,0,0,0,7,2,4,0⟩⟩,
    ⟨⟨2,7,1,5,1,4⟩,⟨50,1,0,0,0,0,0,0,0,0,0,0,7,2,4,0⟩⟩,
    ⟨⟨2,7,1,5,1,5⟩,⟨292,-54,0,0,0,0,0,0,0,0,0,0,13,8,12,7⟩⟩,
    ⟨⟨2,7,2,5,0,0⟩,⟨59,0,0,0,0,0,0,0,0,0,0,0,9,4,5,0⟩⟩,
    ⟨⟨2,7,2,5,0,1⟩,⟨53,-49,0,0,0,0,0,0,22,0,0,0,21,22,5,0⟩⟩,
    ⟨⟨2,7,2,5,0,2⟩,⟨49,-85,0,0,0,0,0,0,17,0,0,0,26,33,15,10⟩⟩,
    ⟨⟨2,7,2,5,0,3⟩,⟨53,-75,0,-31,0,0,0,0,27,0,0,0,26,33,8,3⟩⟩,
    ⟨⟨2,7,2,5,0,4⟩,⟨80,-38,0,-40,0,0,0,0,18,0,0,0,16,12,13,8⟩⟩,
    ⟨⟨2,7,2,5,0,5⟩,⟨-1,-133,0,0,315,0,0,0,23,0,0,0,26,33,16,12⟩⟩,
    ⟨⟨2,7,0,6,1,1⟩,⟨0,-26,2,0,0,0,0,0,0,25,0,0,10,5,8,3⟩⟩,
    ⟨⟨2,7,0,6,1,2⟩,⟨0,-59,3,-9,0,0,0,0,0,27,0,0,15,10,14,9⟩⟩,
    ⟨⟨2,7,0,6,1,3⟩,⟨0,-72,2,-11,0,0,0,0,0,11,34,0,17,14,16,12⟩⟩,
    ⟨⟨2,7,0,6,1,4⟩,⟨0,-65,3,-10,0,0,0,0,0,0,37,0,16,12,15,10⟩⟩,
    ⟨⟨2,7,0,6,1,5⟩,⟨0,-63,0,-10,0,0,0,0,0,0,21,0,16,12,14,9⟩⟩,
    ⟨⟨2,7,1,6,0,1⟩,⟨1,-21,0,0,0,0,0,0,0,32,0,0,10,5,8,3⟩⟩,
    ⟨⟨2,7,1,6,0,2⟩,⟨0,-45,0,-11,0,0,0,0,0,40,0,0,15,10,12,7⟩⟩,
    ⟨⟨2,7,1,6,0,3⟩,⟨1,-65,0,-17,0,0,0,0,0,54,0,0,17,14,16,12⟩⟩,
    ⟨⟨2,7,1,6,0,4⟩,⟨0,-59,0,-17,0,0,0,0,0,0,39,0,17,14,15,10⟩⟩,
    ⟨⟨2,7,1,6,0,5⟩,⟨0,-47,0,-14,0,0,0,0,0,0,30,0,14,9,13,8⟩⟩,
    ⟨⟨2,7,0,7,0,2⟩,⟨0,-8,0,0,0,0,0,0,0,233,0,0,7,2,5,0⟩⟩,
    ⟨⟨2,7,0,7,0,3⟩,⟨0,-63,0,-10,0,0,0,0,0,277,0,0,16,12,14,9⟩⟩,
    ⟨⟨2,7,0,7,0,4⟩,⟨0,-63,0,-10,0,0,0,0,0,0,294,0,16,12,14,9⟩⟩,
    ⟨⟨2,7,0,7,0,5⟩,⟨0,-8,0,-1,0,0,0,0,0,0,276,0,7,2,5,0⟩⟩,
    ⟨⟨2,8,0,3,5,0⟩,⟨0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,1⟩,⟨0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,2⟩,⟨0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,3⟩,⟨0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,0⟩,⟨0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,1⟩,⟨0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,2⟩,⟨0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,3⟩,⟨217,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,3,3,0⟩,⟨0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,3,3,1⟩,⟨0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,3,3,2⟩,⟨0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,3,3,3⟩,⟨2,0,0,0,237,0,6,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,3,3,2,0⟩,⟨93,-16,0,0,0,0,0,0,42,0,0,0,9,4,5,0⟩⟩,
    ⟨⟨2,8,3,3,2,1⟩,⟨86,-37,0,-13,0,0,0,0,44,0,0,0,16,12,5,0⟩⟩,
    ⟨⟨2,8,3,3,2,2⟩,⟨94,-22,0,-22,0,0,0,0,42,0,0,0,16,12,0,0⟩⟩,
    ⟨⟨2,8,3,3,2,3⟩,⟨55,-51,0,0,260,0,0,0,34,0,0,0,14,9,5,0⟩⟩,
    ⟨⟨2,8,4,3,1,0⟩,⟨108,-156,0,0,0,0,0,0,41,0,0,0,26,33,16,12⟩⟩,
    ⟨⟨2,8,4,3,1,1⟩,⟨108,-163,-41,-32,0,0,0,0,48,0,0,0,26,33,16,12⟩⟩,
    ⟨⟨2,8,4,3,1,2⟩,⟨94,-125,0,-38,0,0,0,0,42,0,0,0,32,51,5,0⟩⟩,
    ⟨⟨2,8,4,3,1,3⟩,⟨71,-137,0,0,266,0,0,0,34,0,0,0,26,33,5,0⟩⟩,
    ⟨⟨2,8,5,3,0,0⟩,⟨0,-291,0,0,0,0,20,0,9,0,0,0,0,0,15,10⟩⟩,
    ⟨⟨2,8,5,3,0,1⟩,⟨151,-231,0,3,0,0,0,0,24,0,0,0,26,33,16,12⟩⟩,
    ⟨⟨2,8,5,3,0,2⟩,⟨150,-232,0,2,0,0,0,0,24,0,0,0,27,36,16,12⟩⟩,
    ⟨⟨2,8,5,3,0,3⟩,⟨109,-228,0,0,250,0,0,0,24,0,0,0,26,33,16,12⟩⟩,
    ⟨⟨2,8,0,4,4,0⟩,⟨0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,1⟩,⟨0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,2⟩,⟨0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,3⟩,⟨0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,4⟩,⟨0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,0⟩,⟨0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,1⟩,⟨0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,2⟩,⟨0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,3⟩,⟨0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,4⟩,⟨4,0,0,0,250,0,3,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,4,2,0⟩,⟨0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,4,2,1⟩,⟨0,0,0,0,0,0,6,0,4,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,4,2,2⟩,⟨18,4,0,0,0,0,5,0,1,0,0,0,1,0,0,0⟩⟩,
    ⟨⟨2,8,2,4,2,3⟩,⟨20,4,0,0,0,0,5,0,0,0,0,0,0,0,1,0⟩⟩,
    ⟨⟨2,8,2,4,2,4⟩,⟨11,0,0,0,274,0,2,0,5,0,0,0,2,0,0,0⟩⟩,
    ⟨⟨2,8,3,4,1,0⟩,⟨0,-51,0,0,0,0,11,0,0,0,0,0,1,0,0,0⟩⟩,
    ⟨⟨2,8,3,4,1,1⟩,⟨45,-46,0,0,0,0,6,0,9,0,0,0,5,0,5,0⟩⟩,
    ⟨⟨2,8,3,4,1,2⟩,⟨87,-24,0,0,0,0,2,0,10,0,0,0,8,3,5,0⟩⟩,
    ⟨⟨2,8,3,4,1,3⟩,⟨98,-7,3,-5,0,0,1,0,9,0,0,0,5,0,5,0⟩⟩,
    ⟨⟨2,8,3,4,1,4⟩,⟨61,-40,0,0,264,0,0,0,14,0,0,0,12,7,5,0⟩⟩,
    ⟨⟨2,8,4,4,0,0⟩,⟨0,-134,0,0,0,0,14,0,0,0,0,0,15,10,7,2⟩⟩,
    ⟨⟨2,8,4,4,0,1⟩,⟨76,-139,0,-44,0,0,0,0,24,0,0,0,37,68,16,12⟩⟩,
    ⟨⟨2,8,4,4,0,2⟩,⟨81,-139,0,-44,0,0,0,0,24,0,0,0,37,68,16,12⟩⟩,
    ⟨⟨2,8,4,4,0,3⟩,⟨63,-148,0,-32,0,0,6,0,17,0,0,0,24,28,16,12⟩⟩,
    ⟨⟨2,8,4,4,0,4⟩,⟨42,-184,0,0,305,0,0,0,24,0,0,0,37,68,16,12⟩⟩,
    ⟨⟨2,8,0,5,3,0⟩,⟨0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,5,3,1⟩,⟨0,0,0,0,0,0,2,0,0,0,0,0,2,0,2,0⟩⟩,
    ⟨⟨2,8,0,5,3,2⟩,⟨0,0,0,0,0,0,2,0,0,0,0,0,3,0,3,0⟩⟩,
    ⟨⟨2,8,0,5,3,3⟩,⟨0,0,0,0,0,0,1,0,0,0,0,0,4,0,3,0⟩⟩,
    ⟨⟨2,8,0,5,3,4⟩,⟨0,0,0,0,0,0,2,0,0,0,0,0,3,0,3,0⟩⟩,
    ⟨⟨2,8,0,5,3,5⟩,⟨0,0,0,0,0,0,2,0,0,0,0,0,0,0,4,0⟩⟩,
    ⟨⟨2,8,1,5,2,0⟩,⟨0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,5,2,1⟩,⟨0,0,0,0,0,0,2,0,0,0,0,0,2,0,2,0⟩⟩,
    ⟨⟨2,8,1,5,2,2⟩,⟨0,0,0,0,0,0,2,0,0,0,0,0,3,0,3,0⟩⟩,
    ⟨⟨2,8,1,5,2,3⟩,⟨17,0,0,0,0,0,1,0,0,0,0,0,5,0,3,0⟩⟩,
    ⟨⟨2,8,1,5,2,4⟩,⟨17,0,0,0,0,0,1,0,0,0,0,0,5,0,2,0⟩⟩,
    ⟨⟨2,8,1,5,2,5⟩,⟨4,-20,-33,0,277,0,0,0,0,0,0,0,10,5,5,0⟩⟩,
    ⟨⟨2,8,2,5,1,0⟩,⟨0,0,1,0,0,0,4,0,0,0,0,0,3,0,0,0⟩⟩,
    ⟨⟨2,8,2,5,1,1⟩,⟨46,-12,0,0,0,0,0,0,11,0,0,0,11,6,5,0⟩⟩,
    ⟨⟨2,8,2,5,1,2⟩,⟨40,-36,0,0,0,0,0,0,14,0,0,0,17,14,6,1⟩⟩,
    ⟨⟨2,8,2,5,1,3⟩,⟨48,-41,0,-19,0,0,0,0,19,0,0,0,19,18,5,0⟩⟩,
    ⟨⟨2,8,2,5,1,4⟩,⟨59,-27,0,-21,0,0,0,0,17,0,0,0,14,9,5,0⟩⟩,
    ⟨⟨2,8,2,5,1,5⟩,⟨3,-84,-12,0,300,0,0,0,14,0,0,0,16,12,14,9⟩⟩,
    ⟨⟨2,8,3,5,0,0⟩,⟨82,-13,0,0,0,0,0,0,0,0,0,0,12,7,7,2⟩⟩,
    ⟨⟨2,8,3,5,0,1⟩,⟨55,-130,0,-11,0,0,0,0,16,0,0,0,29,42,24,28⟩⟩,
    ⟨⟨2,8,3,5,0,2⟩,⟨33,-161,0,-43,0,0,0,0,23,0,0,0,37,68,26,33⟩⟩,
    ⟨⟨2,8,3,5,0,3⟩,⟨41,-161,0,-43,0,0,0,0,23,0,0,0,37,68,26,33⟩⟩,
    ⟨⟨2,8,3,5,0,4⟩,⟨67,-107,0,-34,0,0,0,0,24,0,0,0,29,42,16,12⟩⟩,
    ⟨⟨2,8,3,5,0,5⟩,⟨-17,-204,0,0,342,0,0,0,23,0,0,0,37,68,26,33⟩⟩,
    ⟨⟨2,8,0,6,2,1⟩,⟨0,-18,0,0,0,0,0,0,0,28,0,0,9,4,6,1⟩⟩,
    ⟨⟨2,8,0,6,2,2⟩,⟨0,-52,0,-6,0,0,0,0,0,30,0,0,14,9,12,7⟩⟩,
    ⟨⟨2,8,0,6,2,3⟩,⟨0,-36,-95,-3,0,0,0,0,0,0,0,0,11,6,9,4⟩⟩,
    ⟨⟨2,8,0,6,2,4⟩,⟨0,-56,0,-7,0,0,0,0,0,0,41,0,16,12,12,7⟩⟩,
    ⟨⟨2,8,0,6,2,5⟩,⟨0,-54,0,-7,0,0,0,0,0,0,23,0,16,12,12,7⟩⟩,
    ⟨⟨2,8,1,6,1,1⟩,⟨0,-45,0,0,0,0,0,0,0,12,0,0,13,8,12,7⟩⟩,
    ⟨⟨2,8,1,6,1,2⟩,⟨0,-66,7,-12,0,0,0,0,0,19,0,0,16,12,15,10⟩⟩,
    ⟨⟨2,8,1,6,1,3⟩,⟨-27,-68,2,-13,0,0,0,0,0,8,22,0,17,14,16,12⟩⟩,
    ⟨⟨2,8,1,6,1,4⟩,⟨-4,-68,0,-13,0,0,0,0,0,0,27,0,17,14,16,12⟩⟩,
    ⟨⟨2,8,1,6,1,5⟩,⟨0,-60,1,-12,0,0,0,0,0,0,16,0,16,12,14,9⟩⟩,
    ⟨⟨2,8,2,6,0,1⟩,⟨-71,-30,0,0,0,0,0,0,14,6,0,0,16,12,5,0⟩⟩,
    ⟨⟨2,8,2,6,0,2⟩,⟨-91,-66,0,0,0,0,0,0,9,0,0,0,20,20,16,12⟩⟩,
    ⟨⟨2,8,2,6,0,3⟩,⟨-82,-72,0,-36,0,0,0,0,16,0,0,0,21,22,16,12⟩⟩,
    ⟨⟨2,8,2,6,0,4⟩,⟨-83,-55,0,-35,0,0,0,0,13,0,0,0,17,14,16,12⟩⟩,
    ⟨⟨2,8,2,6,0,5⟩,⟨-28,-49,0,-35,0,0,0,0,14,0,16,0,16,12,14,9⟩⟩,
    ⟨⟨2,8,0,7,1,2⟩,⟨0,-139,4,-20,0,0,0,0,0,103,0,0,29,42,26,33⟩⟩,
    ⟨⟨2,8,0,7,1,3⟩,⟨0,-139,0,-20,0,0,0,0,0,183,0,0,29,42,26,33⟩⟩,
    ⟨⟨2,8,0,7,1,4⟩,⟨0,-139,1,-20,0,0,0,0,0,0,193,0,29,42,26,33⟩⟩,
    ⟨⟨2,8,0,7,1,5⟩,⟨0,-139,0,-20,0,0,0,0,0,0,123,0,29,42,26,33⟩⟩,
    ⟨⟨2,8,1,7,0,2⟩,⟨0,-5,0,0,0,0,0,0,0,231,0,0,6,1,5,0⟩⟩,
    ⟨⟨2,8,1,7,0,3⟩,⟨0,-63,0,-12,0,0,0,0,0,259,0,0,16,12,15,10⟩⟩,
    ⟨⟨2,8,1,7,0,4⟩,⟨0,-63,0,-12,0,0,0,0,0,0,274,0,16,12,15,10⟩⟩,
    ⟨⟨2,8,1,7,0,5⟩,⟨0,-5,0,-2,0,0,0,0,0,0,268,0,6,1,5,0⟩⟩,
    ⟨⟨2,8,0,8,0,3⟩,⟨0,-62,0,-7,0,0,0,0,0,514,0,0,16,12,14,9⟩⟩,
    ⟨⟨2,8,0,8,0,4⟩,⟨0,-125,0,-18,0,0,0,0,0,884,0,0,26,33,24,28⟩⟩,
    ⟨⟨2,8,0,8,0,5⟩,⟨0,-76,0,-10,0,0,0,0,0,0,528,0,18,16,16,12⟩⟩,
    ⟨⟨3,9,0,5,4,0⟩,⟨0,92,-369,0,0,0,0,5,11,0,0,0,0,0,0,0⟩⟩ ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma cover240 : table240.map Row.y = types spec240 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma check240 : test spec240 weights240 table240 = true := by
  rw [test,Bool.and_eq_true]
  constructor
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 9
  · decide +kernel
  apply checkStrip 9
  · decide +kernel
  apply checkStrip 10
  · decide +kernel
  apply checkStrip 10
  · decide +kernel
  apply checkStrip 11
  · decide +kernel
  apply checkStrip 12
  · decide +kernel
  apply checkStrip 13
  · decide +kernel
  apply checkStrip 15
  · decide +kernel
  apply checkStrip 18
  · decide +kernel
  apply checkStrip 23
  · decide +kernel
  apply checkStrip 34
  · decide +kernel
  decide +kernel

def spec310 : Spec := ⟨3,2,0,1,1,2,0⟩

def weights310 : Global := ⟨-17913,28185,-21074,0,11292,-1898,0,-1735,0,125,61⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
def table310 : List Row :=
  [ ⟨⟨0,9,0,8,1,0⟩,⟨0,-6997,0,0,0,0,0,102,182,0,0,0,429,740,429,740⟩⟩,
    ⟨⟨0,9,0,8,1,1⟩,⟨0,-6092,-2801,1422,0,0,0,0,177,0,0,0,296,348,307,372⟩⟩,
    ⟨⟨0,9,0,8,1,2⟩,⟨0,-5233,0,1299,0,0,0,0,177,0,3247,0,174,113,184,124⟩⟩,
    ⟨⟨0,9,0,7,2,0⟩,⟨0,-6088,0,0,0,0,0,104,177,0,0,0,296,348,306,369⟩⟩,
    ⟨⟨0,9,0,7,2,1⟩,⟨0,-5233,-1628,1299,0,0,0,0,177,0,0,0,174,113,184,124⟩⟩,
    ⟨⟨0,9,0,7,2,2⟩,⟨0,-6951,-1833,1544,0,0,0,522,177,0,0,0,419,708,429,740⟩⟩,
    ⟨⟨0,9,0,6,3,0⟩,⟨0,-5726,-271,0,0,0,0,194,177,0,0,0,244,244,254,264⟩⟩,
    ⟨⟨0,9,0,6,3,1⟩,⟨0,-6140,-374,1428,0,0,0,0,177,0,0,0,303,362,314,393⟩⟩,
    ⟨⟨0,9,0,6,3,2⟩,⟨0,-6951,-788,1544,0,0,0,0,177,0,0,0,419,708,429,740⟩⟩,
    ⟨⟨0,9,0,5,4,0⟩,⟨0,-6168,-404,0,0,0,0,247,152,0,0,0,307,372,333,450⟩⟩,
    ⟨⟨0,9,0,5,4,1⟩,⟨0,-7046,-864,1204,0,0,22,0,161,0,0,0,410,681,429,740⟩⟩,
    ⟨⟨0,9,0,5,4,2⟩,⟨0,-7017,-1411,1109,0,0,121,0,177,0,0,0,307,372,314,393⟩⟩,
    ⟨⟨0,9,0,4,5,0⟩,⟨0,-7077,-1356,0,0,0,129,26,152,0,0,1041,307,372,307,372⟩⟩,
    ⟨⟨1,5,0,0,5,0⟩,⟨0,0,3901,0,0,0,0,594,131,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,0,0,5,1⟩,⟨0,0,3392,0,0,-545,0,717,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,0⟩,⟨3942,0,4280,0,0,0,0,428,103,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,1⟩,⟨2816,0,3731,0,0,-157,0,572,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,0⟩,⟨4306,0,4693,0,0,0,0,246,57,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,1⟩,⟨3180,0,4019,0,0,0,0,452,16,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,0⟩,⟨4670,0,4795,0,0,0,0,178,29,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,1⟩,⟨3544,0,4079,0,0,0,0,403,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,0⟩,⟨4852,0,4247,0,0,0,0,22,185,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,1⟩,⟨3787,0,3606,0,0,0,0,305,120,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,0,0,6,0⟩,⟨0,0,3664,0,0,0,0,516,13,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,0,0,6,1⟩,⟨0,0,2843,0,0,-1132,0,796,38,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,0⟩,⟨3331,0,4238,0,0,0,0,255,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,1⟩,⟨2210,0,3336,0,0,-746,0,573,12,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,0⟩,⟨3695,0,4666,0,0,0,0,64,22,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,1⟩,⟨2574,0,3759,0,0,-342,0,387,10,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,0⟩,⟨4059,0,4770,0,0,0,0,35,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,1⟩,⟨2953,0,3884,0,0,-239,0,347,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,0⟩,⟨4423,0,4384,0,0,0,0,14,27,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,1⟩,⟨3334,0,3650,0,0,0,0,307,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,0⟩,⟨4432,0,3901,0,0,0,0,11,80,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,1⟩,⟨3322,0,3249,0,0,0,0,338,62,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,0,0,7,0⟩,⟨0,0,3116,0,0,0,0,594,51,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,0,0,7,1⟩,⟨0,0,2287,0,0,-914,0,878,79,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,0⟩,⟨2720,0,3491,0,0,0,0,431,24,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,1⟩,⟨1604,0,2662,0,0,-628,0,715,53,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,0⟩,⟨3084,0,4121,0,0,0,0,141,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,1⟩,⟨1968,0,3119,0,0,-324,0,512,26,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,0⟩,⟨3448,0,4415,0,0,0,0,17,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,1⟩,⟨2332,0,3412,0,0,0,0,388,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,0⟩,⟨3812,0,4206,0,0,0,0,22,11,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,1⟩,⟨2723,0,3456,0,0,199,0,306,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,0⟩,⟨3998,0,1,0,0,0,0,11,1009,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,1⟩,⟨2883,0,3254,0,0,175,0,330,15,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,0⟩,⟨4009,0,4048,0,0,0,0,7,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,1⟩,⟨2894,0,2630,0,0,225,0,335,119,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,7,0,0,0⟩,⟨4020,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,0⟩,⟨0,-5208,-731,0,0,0,0,0,0,0,0,2419,184,124,31,0⟩⟩,
    ⟨⟨2,8,1,3,4,0⟩,⟨-1457,-5219,-752,0,0,0,0,0,127,0,0,2626,184,124,41,0⟩⟩,
    ⟨⟨2,8,2,3,3,0⟩,⟨-1253,-5417,-518,0,0,0,0,6,127,0,0,3336,243,242,61,0⟩⟩,
    ⟨⟨2,8,3,3,2,0⟩,⟨-1025,-6077,-381,0,0,0,0,18,121,0,0,3511,307,372,178,117⟩⟩,
    ⟨⟨2,8,4,3,1,0⟩,⟨-671,-6190,321,0,0,0,0,0,52,0,0,4091,307,372,184,124⟩⟩,
    ⟨⟨2,8,5,3,0,0⟩,⟨0,-5213,0,0,0,0,0,0,0,0,0,5648,113,52,61,0⟩⟩,
    ⟨⟨2,8,0,4,4,0⟩,⟨0,-6077,-847,0,0,0,0,212,0,0,0,0,307,372,177,116⟩⟩,
    ⟨⟨2,8,0,4,4,1⟩,⟨0,-5655,-769,375,0,0,0,0,14,0,0,0,247,250,113,52⟩⟩,
    ⟨⟨2,8,0,4,4,2⟩,⟨0,-4974,-736,60,0,0,0,16,0,0,0,0,181,120,61,0⟩⟩,
    ⟨⟨2,8,1,4,3,0⟩,⟨-1716,-6110,-851,0,0,0,0,173,121,0,0,0,311,384,184,124⟩⟩,
    ⟨⟨2,8,1,4,3,1⟩,⟨-1545,-5797,-754,387,0,0,0,0,108,0,0,0,266,288,139,78⟩⟩,
    ⟨⟨2,8,1,4,3,2⟩,⟨-1380,-5225,-525,300,0,0,0,0,71,0,0,0,184,124,61,0⟩⟩,
    ⟨⟨2,8,2,4,2,0⟩,⟨-1720,-6523,-606,0,0,0,0,92,121,0,0,0,420,711,184,124⟩⟩,
    ⟨⟨2,8,2,4,2,1⟩,⟨-1589,-6367,-551,386,0,0,0,0,115,0,0,0,396,639,166,105⟩⟩,
    ⟨⟨2,8,2,4,2,2⟩,⟨-1233,-5492,-277,253,0,0,0,0,87,0,0,0,263,282,61,0⟩⟩,
    ⟨⟨2,8,3,4,1,0⟩,⟨-1393,-6539,-355,0,0,0,0,8,121,0,0,0,429,740,184,124⟩⟩,
    ⟨⟨2,8,3,4,1,1⟩,⟨-1385,-6569,-332,399,0,0,0,0,115,42,0,0,429,740,194,144⟩⟩,
    ⟨⟨2,8,3,4,1,2⟩,⟨-988,-5645,-141,274,0,0,0,0,108,0,0,0,292,340,69,8⟩⟩,
    ⟨⟨2,8,4,4,0,0⟩,⟨-1039,-7048,0,0,0,0,0,0,85,0,0,0,429,740,307,372⟩⟩,
    ⟨⟨2,8,4,4,0,1⟩,⟨-1082,-7048,0,569,0,0,0,0,85,24,0,0,429,740,307,372⟩⟩,
    ⟨⟨2,8,4,4,0,2⟩,⟨-511,-5836,0,446,0,0,0,0,35,0,0,0,206,168,184,124⟩⟩,
    ⟨⟨2,8,0,5,3,0⟩,⟨0,-5255,-737,0,0,0,0,175,0,0,0,0,190,136,68,7⟩⟩,
    ⟨⟨2,8,0,5,3,1⟩,⟨0,-5574,-741,1116,0,0,0,0,0,0,0,0,236,228,113,52⟩⟩,
    ⟨⟨2,8,0,5,3,2⟩,⟨0,-5673,-802,1130,0,0,0,16,0,0,0,0,250,256,127,66⟩⟩,
    ⟨⟨2,8,1,5,2,0⟩,⟨-1159,-5600,-332,0,0,0,0,0,121,0,146,0,238,232,128,67⟩⟩,
    ⟨⟨2,8,1,5,2,1⟩,⟨-1501,-5648,-779,975,0,0,0,0,123,0,0,0,245,246,135,74⟩⟩,
    ⟨⟨2,8,1,5,2,2⟩,⟨-1517,-5710,-789,977,0,0,0,0,121,0,0,0,253,262,148,87⟩⟩,
    ⟨⟨2,8,2,5,1,0⟩,⟨-1286,-5701,-333,0,0,0,0,0,150,0,0,0,260,276,184,124⟩⟩,
    ⟨⟨2,8,2,5,1,1⟩,⟨-1381,-6035,-748,908,0,0,0,0,204,12,0,0,326,429,184,124⟩⟩,
    ⟨⟨2,8,2,5,1,2⟩,⟨-1427,-6113,-773,923,0,0,0,0,216,0,0,0,342,477,184,124⟩⟩,
    ⟨⟨2,8,3,5,0,0⟩,⟨-886,-5724,0,0,0,0,0,0,174,0,0,0,237,230,184,124⟩⟩,
    ⟨⟨2,8,3,5,0,1⟩,⟨-1279,-6353,0,956,0,0,0,0,264,42,0,0,394,633,184,124⟩⟩,
    ⟨⟨2,8,3,5,0,2⟩,⟨-1385,-6528,0,967,0,0,0,0,278,0,0,0,429,740,195,146⟩⟩,
    ⟨⟨2,8,0,6,2,0⟩,⟨0,-5392,-211,0,0,0,0,0,0,0,273,0,210,176,87,26⟩⟩,
    ⟨⟨2,8,0,6,2,1⟩,⟨0,-5703,-760,1135,0,0,0,0,0,0,0,0,254,264,132,71⟩⟩,
    ⟨⟨2,8,0,6,2,2⟩,⟨0,-5945,-711,1169,0,0,0,0,0,0,32,0,289,334,166,105⟩⟩,
    ⟨⟨2,8,1,6,1,0⟩,⟨0,-5937,0,0,0,0,0,0,136,166,284,0,286,328,174,113⟩⟩,
    ⟨⟨2,8,1,6,1,1⟩,⟨-1072,-5994,0,1013,0,0,0,0,136,0,285,0,294,344,184,124⟩⟩,
    ⟨⟨2,8,1,6,1,2⟩,⟨-1360,-6047,-644,1019,0,0,0,0,147,0,66,0,307,372,184,124⟩⟩,
    ⟨⟨2,8,2,6,0,0⟩,⟨-1841,-5077,0,0,0,0,0,0,188,0,0,0,184,124,61,0⟩⟩,
    ⟨⟨2,8,2,6,0,1⟩,⟨0,-3679,0,0,0,0,0,0,88,0,3514,0,61,0,61,0⟩⟩,
    ⟨⟨2,8,2,6,0,2⟩,⟨-1486,-6210,0,942,0,0,0,0,232,0,0,0,362,537,184,124⟩⟩,
    ⟨⟨2,8,0,7,1,0⟩,⟨0,-5857,0,0,0,0,0,0,0,106,0,0,276,308,154,93⟩⟩,
    ⟨⟨2,8,0,7,1,1⟩,⟨0,-5210,0,1064,0,0,0,0,0,0,1844,0,184,124,61,0⟩⟩,
    ⟨⟨2,8,0,7,1,2⟩,⟨0,-6928,0,1310,0,0,0,0,0,0,357,0,429,740,307,372⟩⟩,
    ⟨⟨2,8,1,7,0,0⟩,⟨0,-5264,0,0,0,0,0,0,68,1554,0,0,184,124,115,54⟩⟩,
    ⟨⟨2,8,1,7,0,1⟩,⟨0,-5222,0,917,0,0,0,0,124,0,2300,0,184,124,73,12⟩⟩,
    ⟨⟨2,8,1,7,0,2⟩,⟨0,-3710,0,0,0,0,0,0,23,0,4027,0,61,0,61,0⟩⟩,
    ⟨⟨2,8,0,8,0,0⟩,⟨0,-6069,0,0,0,0,0,0,0,449,0,0,307,372,184,124⟩⟩,
    ⟨⟨2,8,0,8,0,1⟩,⟨0,-6069,0,1187,0,0,0,0,0,2714,0,0,307,372,184,124⟩⟩,
    ⟨⟨2,8,0,8,0,2⟩,⟨0,-5210,0,1064,0,0,0,0,0,0,3486,0,184,124,61,0⟩⟩,
    ⟨⟨4,7,0,2,5,2⟩,⟨0,-5183,-516,0,0,0,0,1962,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,7,1,2,4,2⟩,⟨-1400,-5122,-273,0,0,0,0,1893,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,7,2,2,3,2⟩,⟨-1096,-5122,-31,0,0,0,0,1823,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,7,3,2,2,2⟩,⟨-792,-5183,212,0,0,0,0,1754,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,7,4,2,1,2⟩,⟨-488,-5350,333,0,0,0,0,1754,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,7,5,2,0,2⟩,⟨-306,-5350,0,0,0,0,0,1723,0,0,0,0,0,0,0,0⟩⟩ ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma cover310 : table310.map Row.y = types spec310 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma check310 : test spec310 weights310 table310 = true := by
  rw [test,Bool.and_eq_true]
  constructor
  · decide +kernel
  apply checkStrip 14
  · decide +kernel
  apply checkStrip 17
  · decide +kernel
  apply checkStrip 21
  · decide +kernel
  apply checkStrip 29
  · decide +kernel
  decide +kernel

def spec320 : Spec := ⟨3,3,1,2,2,3,0⟩

def weights320 : Global := ⟨-3230,5118,-3178,1277,-1619,-1277,1369,-319,0,73,9⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
def table320 : List Row :=
  [ ⟨⟨0,9,0,7,2,0⟩,⟨0,-886,68,0,0,0,0,179,34,0,0,0,27,18,27,18⟩⟩,
    ⟨⟨0,9,0,7,2,1⟩,⟨0,-855,-171,512,0,0,0,0,30,0,0,0,22,13,27,18⟩⟩,
    ⟨⟨0,9,0,7,2,2⟩,⟨0,-776,-557,492,0,0,0,0,24,0,0,0,9,0,27,18⟩⟩,
    ⟨⟨0,9,0,7,2,3⟩,⟨0,-995,-1008,529,0,0,0,428,34,0,0,0,46,57,46,57⟩⟩,
    ⟨⟨0,9,0,6,3,0⟩,⟨0,-914,0,0,0,68,0,179,34,0,200,0,32,28,32,28⟩⟩,
    ⟨⟨0,9,0,6,3,1⟩,⟨0,-973,-71,525,0,0,0,0,34,0,0,0,42,48,42,48⟩⟩,
    ⟨⟨0,9,0,6,3,2⟩,⟨0,-1105,-221,547,0,0,0,7,34,0,0,0,64,112,64,112⟩⟩,
    ⟨⟨0,9,0,6,3,3⟩,⟨0,-1105,-207,547,0,0,0,0,34,0,0,0,64,112,64,112⟩⟩,
    ⟨⟨0,9,0,5,4,0⟩,⟨0,-995,-205,0,0,273,0,191,22,0,0,0,46,57,47,60⟩⟩,
    ⟨⟨0,9,0,5,4,1⟩,⟨0,-1089,-99,569,0,0,0,0,17,0,0,0,61,102,64,112⟩⟩,
    ⟨⟨0,9,0,5,4,2⟩,⟨0,-1105,-207,547,0,0,0,0,34,15,0,0,64,112,64,112⟩⟩,
    ⟨⟨0,9,0,5,4,3⟩,⟨0,-875,-110,505,0,0,0,0,34,0,0,0,27,18,22,13⟩⟩,
    ⟨⟨0,9,0,4,5,0⟩,⟨0,-1486,-674,0,0,241,70,58,6,0,0,0,46,57,46,57⟩⟩,
    ⟨⟨0,9,0,3,6,0⟩,⟨0,-1527,-744,0,0,0,76,6,20,0,0,0,46,57,46,57⟩⟩,
    ⟨⟨1,5,0,0,5,1⟩,⟨0,0,352,0,0,-266,0,118,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,0⟩,⟨679,0,732,0,0,0,0,90,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,1⟩,⟨196,0,438,0,0,-159,0,67,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,0⟩,⟨747,0,763,0,0,0,0,67,24,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,1⟩,⟨264,0,517,0,0,-48,0,20,3,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,0⟩,⟨815,0,818,0,0,0,0,49,9,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,1⟩,⟨332,0,525,0,0,0,0,8,7,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,0⟩,⟨850,0,795,0,0,0,0,35,9,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,0,0,6,1⟩,⟨0,0,256,0,0,-296,0,141,1,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,0⟩,⟨581,0,624,0,0,0,0,119,7,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,1⟩,⟨98,0,335,0,0,-202,0,95,1,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,0⟩,⟨649,0,716,0,0,0,0,68,2,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,1⟩,⟨166,0,433,0,0,-94,0,38,1,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,0⟩,⟨717,0,794,0,-45,0,0,37,1,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,1⟩,⟨234,0,485,0,0,-11,0,5,6,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,0⟩,⟨788,0,769,0,-25,0,0,17,2,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,1⟩,⟨302,0,505,0,0,0,0,0,1,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,0⟩,⟨785,0,760,0,-25,0,0,17,1,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,0,0,7,1⟩,⟨0,0,156,0,0,-271,0,168,5,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,0⟩,⟨486,0,565,0,-28,0,0,127,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,1⟩,⟨3,0,244,0,0,-199,0,117,5,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,0⟩,⟨554,0,663,0,-9,0,0,69,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,1⟩,⟨68,0,317,0,0,-104,0,74,4,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,0⟩,⟨622,0,705,0,10,0,0,42,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,1⟩,⟨136,0,402,0,0,0,0,23,4,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,0⟩,⟨690,0,742,0,29,0,0,9,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,1⟩,⟨206,0,421,0,0,77,0,0,6,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,0⟩,⟨724,0,3,0,38,0,0,0,180,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,1⟩,⟨239,0,298,0,0,105,0,0,34,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,0⟩,⟨724,0,724,0,38,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,7,0,0,0⟩,⟨724,0,0,0,38,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,0⟩,⟨0,-858,-97,0,0,0,0,49,0,0,0,196,27,18,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,0⟩,⟨-166,-858,-75,0,0,0,0,35,2,0,0,194,27,18,0,0⟩⟩,
    ⟨⟨2,8,2,3,3,0⟩,⟨-164,-922,-58,0,0,0,0,25,4,0,0,192,46,57,9,0⟩⟩,
    ⟨⟨2,8,3,3,2,0⟩,⟨-96,-996,-38,0,0,0,0,11,0,0,0,180,46,57,27,18⟩⟩,
    ⟨⟨2,8,4,3,1,0⟩,⟨-424,-1378,1,0,0,0,44,0,0,0,0,496,46,57,27,18⟩⟩,
    ⟨⟨2,8,5,3,0,0⟩,⟨0,-1067,0,0,0,0,11,0,0,0,0,516,9,0,9,0⟩⟩,
    ⟨⟨2,8,0,4,4,0⟩,⟨0,-977,-115,0,0,0,0,207,0,0,0,0,46,57,27,18⟩⟩,
    ⟨⟨2,8,0,4,4,1⟩,⟨0,-868,-54,291,0,0,0,38,0,14,0,0,27,18,9,0⟩⟩,
    ⟨⟨2,8,0,4,4,2⟩,⟨0,-815,-40,239,0,0,0,31,0,0,0,0,27,18,9,0⟩⟩,
    ⟨⟨2,8,0,4,4,3⟩,⟨0,-469,0,0,0,0,0,11,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,0⟩,⟨-219,-941,-69,0,0,0,0,189,0,0,0,0,40,44,21,12⟩⟩,
    ⟨⟨2,8,1,4,3,1⟩,⟨-46,-941,-28,307,0,0,0,11,7,36,0,0,40,44,21,12⟩⟩,
    ⟨⟨2,8,1,4,3,2⟩,⟨-20,-857,-16,288,0,0,0,11,7,6,0,0,27,18,6,0⟩⟩,
    ⟨⟨2,8,1,4,3,3⟩,⟨3,-477,0,0,0,0,0,6,6,0,0,0,6,0,0,0⟩⟩,
    ⟨⟨2,8,2,4,2,0⟩,⟨-219,-1027,-90,0,0,0,0,198,10,0,0,0,64,112,27,18⟩⟩,
    ⟨⟨2,8,2,4,2,1⟩,⟨-96,-1031,-26,315,0,0,0,5,11,32,0,0,64,112,27,18⟩⟩,
    ⟨⟨2,8,2,4,2,2⟩,⟨-27,-907,2,291,0,0,0,0,11,8,0,0,42,48,9,0⟩⟩,
    ⟨⟨2,8,2,4,2,3⟩,⟨14,-494,1,0,0,0,0,3,10,0,0,0,13,4,0,0⟩⟩,
    ⟨⟨2,8,3,4,1,0⟩,⟨-96,-971,341,0,0,0,0,15,7,0,0,0,46,57,25,16⟩⟩,
    ⟨⟨2,8,3,4,1,1⟩,⟨-79,-1027,-1,320,0,0,0,0,10,28,0,0,64,112,27,18⟩⟩,
    ⟨⟨2,8,3,4,1,2⟩,⟨-50,-1027,6,320,0,0,0,0,10,9,0,0,64,112,27,18⟩⟩,
    ⟨⟨2,8,3,4,1,3⟩,⟨0,-576,1,0,0,0,4,0,8,0,0,0,30,24,0,0⟩⟩,
    ⟨⟨2,8,4,4,0,0⟩,⟨0,-867,0,0,0,0,3,5,0,0,0,0,13,4,9,0⟩⟩,
    ⟨⟨2,8,4,4,0,1⟩,⟨-67,-1098,0,365,0,0,0,0,2,0,0,0,64,112,46,57⟩⟩,
    ⟨⟨2,8,4,4,0,2⟩,⟨-6,-1032,0,329,0,0,0,0,11,148,0,0,64,112,27,18⟩⟩,
    ⟨⟨2,8,4,4,0,3⟩,⟨0,-661,0,0,0,0,3,0,15,0,0,0,54,81,9,0⟩⟩,
    ⟨⟨2,8,0,5,3,0⟩,⟨0,-831,0,0,0,0,0,149,0,0,58,0,17,8,24,15⟩⟩,
    ⟨⟨2,8,0,5,3,1⟩,⟨0,-832,-9,296,0,0,0,0,9,58,0,0,18,9,21,12⟩⟩,
    ⟨⟨2,8,0,5,3,2⟩,⟨0,-842,-85,277,0,0,0,31,19,0,0,0,27,18,17,8⟩⟩,
    ⟨⟨2,8,0,5,3,3⟩,⟨0,-684,-16,134,0,0,0,0,19,0,0,0,27,18,9,0⟩⟩,
    ⟨⟨2,8,1,5,2,0⟩,⟨0,-853,0,0,0,0,0,135,20,0,66,0,22,13,22,13⟩⟩,
    ⟨⟨2,8,1,5,2,1⟩,⟨0,-870,-75,293,0,0,0,0,44,47,0,0,26,17,18,9⟩⟩,
    ⟨⟨2,8,1,5,2,2⟩,⟨-17,-902,-80,298,0,0,0,0,44,41,0,0,31,26,23,14⟩⟩,
    ⟨⟨2,8,1,5,2,3⟩,⟨3,-722,-70,149,0,0,0,0,51,0,3,0,27,18,9,0⟩⟩,
    ⟨⟨2,8,2,5,1,0⟩,⟨-116,-845,0,0,0,0,0,135,26,0,0,0,18,9,26,17⟩⟩,
    ⟨⟨2,8,2,5,1,1⟩,⟨-52,-872,-65,312,0,0,0,0,37,30,0,0,27,18,21,12⟩⟩,
    ⟨⟨2,8,2,5,1,2⟩,⟨-60,-1021,-5,321,0,0,0,0,46,131,0,0,54,81,41,46⟩⟩,
    ⟨⟨2,8,2,5,1,3⟩,⟨3,-775,-76,214,0,0,0,0,49,0,0,0,27,18,9,0⟩⟩,
    ⟨⟨2,8,3,5,0,0⟩,⟨-39,-740,0,0,0,0,0,0,25,0,0,0,0,0,9,0⟩⟩,
    ⟨⟨2,8,3,5,0,1⟩,⟨-80,-949,0,313,0,0,0,10,48,0,0,0,45,54,27,18⟩⟩,
    ⟨⟨2,8,3,5,0,2⟩,⟨-79,-1042,0,321,0,0,0,0,50,110,0,0,64,112,41,46⟩⟩,
    ⟨⟨2,8,3,5,0,3⟩,⟨4,-881,0,261,0,0,0,0,60,0,0,0,46,57,9,0⟩⟩,
    ⟨⟨2,8,0,6,2,0⟩,⟨0,-774,0,0,0,0,0,149,0,0,0,0,9,0,14,5⟩⟩,
    ⟨⟨2,8,0,6,2,1⟩,⟨0,-762,-93,281,0,0,0,0,0,0,0,0,12,3,9,0⟩⟩,
    ⟨⟨2,8,0,6,2,2⟩,⟨0,-885,-34,299,0,0,0,0,19,50,0,0,27,18,27,18⟩⟩,
    ⟨⟨2,8,0,6,2,3⟩,⟨0,-826,0,269,0,0,0,0,19,0,6,0,27,18,12,3⟩⟩,
    ⟨⟨2,8,1,6,1,0⟩,⟨0,-794,0,0,0,0,0,135,20,0,0,0,12,3,12,3⟩⟩,
    ⟨⟨2,8,1,6,1,1⟩,⟨0,-844,0,289,0,0,0,0,44,82,0,0,22,13,14,5⟩⟩,
    ⟨⟨2,8,1,6,1,2⟩,⟨-50,-927,-24,303,0,0,0,0,44,41,20,0,36,36,27,18⟩⟩,
    ⟨⟨2,8,1,6,1,3⟩,⟨3,-878,-53,294,0,0,0,0,44,0,3,0,27,18,19,10⟩⟩,
    ⟨⟨2,8,2,6,0,0⟩,⟨0,-719,0,0,0,0,0,0,20,0,0,0,0,0,9,0⟩⟩,
    ⟨⟨2,8,2,6,0,1⟩,⟨-188,-776,0,297,0,0,0,0,34,0,0,0,9,0,9,0⟩⟩,
    ⟨⟨2,8,2,6,0,2⟩,⟨-81,-939,0,307,0,0,0,0,46,27,0,0,41,46,27,18⟩⟩,
    ⟨⟨2,8,2,6,0,3⟩,⟨-17,-916,0,304,0,0,0,0,46,0,0,0,37,38,24,15⟩⟩,
    ⟨⟨2,8,0,7,1,0⟩,⟨0,-751,0,0,0,0,0,149,0,0,0,0,9,0,8,0⟩⟩,
    ⟨⟨2,8,0,7,1,1⟩,⟨0,-757,0,281,0,0,0,0,0,148,0,0,9,0,9,0⟩⟩,
    ⟨⟨2,8,0,7,1,2⟩,⟨0,-757,0,281,0,0,0,0,0,0,334,0,9,0,9,0⟩⟩,
    ⟨⟨2,8,0,7,1,3⟩,⟨0,-1068,0,299,0,0,0,0,55,0,48,0,64,112,46,57⟩⟩,
    ⟨⟨2,8,1,7,0,0⟩,⟨0,-683,0,0,0,0,0,0,0,0,0,0,0,0,4,0⟩⟩,
    ⟨⟨2,8,1,7,0,1⟩,⟨0,-878,0,294,0,0,0,0,44,23,0,0,27,18,19,10⟩⟩,
    ⟨⟨2,8,1,7,0,2⟩,⟨0,-844,0,271,0,0,0,0,51,0,276,0,27,18,9,0⟩⟩,
    ⟨⟨2,8,1,7,0,3⟩,⟨0,-1059,0,306,0,0,0,0,55,0,62,0,64,112,44,52⟩⟩,
    ⟨⟨2,8,0,8,0,1⟩,⟨0,-867,0,318,0,0,0,0,0,21,0,0,27,18,27,18⟩⟩,
    ⟨⟨2,8,0,8,0,2⟩,⟨0,-989,0,305,0,0,0,0,37,366,0,0,46,57,40,44⟩⟩,
    ⟨⟨2,8,0,8,0,3⟩,⟨0,-812,0,263,0,0,0,0,19,0,502,0,27,18,9,0⟩⟩,
    ⟨⟨3,9,0,7,2,0⟩,⟨0,-760,0,0,0,0,0,159,44,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,7,1,3,3,3⟩,⟨0,-508,-255,0,-467,0,0,221,25,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,7,2,3,2,3⟩,⟨-354,-504,-231,0,-21,0,0,209,24,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,7,3,3,1,3⟩,⟨-321,-492,-188,0,34,0,0,188,19,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,7,4,3,0,3⟩,⟨-277,-489,0,0,78,0,0,156,19,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,1,3,4,3⟩,⟨0,-510,-460,0,-670,0,0,305,24,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,2,3,3,3⟩,⟨-577,-508,-453,0,0,0,0,298,28,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,3,3,2,3⟩,⟨-534,-505,-345,0,44,0,0,267,6,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,4,3,1,3⟩,⟨-490,-491,-270,0,88,0,0,235,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,5,3,0,3⟩,⟨-318,-448,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩ ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma cover320 : table320.map Row.y = types spec320 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma check320 : test spec320 weights320 table320 = true := by
  rw [test,Bool.and_eq_true]
  constructor
  · decide +kernel
  apply checkStrip 13
  · decide +kernel
  apply checkStrip 14
  · decide +kernel
  apply checkStrip 17
  · decide +kernel
  apply checkStrip 21
  · decide +kernel
  apply checkStrip 29
  · decide +kernel
  decide +kernel

def spec330 : Spec := ⟨3,4,1,0,3,3,0⟩

def weights330 : Global := ⟨-19313,28348,-20868,-10959,0,3762,6022,-1591,0,197,77⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
def table330 : List Row :=
  [ ⟨⟨0,9,0,6,3,0⟩,⟨0,-5748,-50,0,0,0,0,328,218,0,0,0,284,260,284,260⟩⟩,
    ⟨⟨0,9,0,6,3,1⟩,⟨0,-6350,-656,259,0,0,0,531,218,0,530,0,384,460,384,460⟩⟩,
    ⟨⟨0,9,0,6,3,2⟩,⟨0,-6487,-1137,236,0,0,0,432,218,0,0,0,407,528,407,528⟩⟩,
    ⟨⟨0,9,0,6,3,3⟩,⟨0,-7274,-1220,105,0,0,0,279,218,0,0,0,538,921,538,921⟩⟩,
    ⟨⟨0,9,0,6,3,4⟩,⟨0,-6560,-317,224,0,0,0,6,218,0,0,0,419,564,419,564⟩⟩,
    ⟨⟨0,9,0,5,4,0⟩,⟨0,-6320,-110,0,0,0,0,310,187,0,636,0,379,450,375,442⟩⟩,
    ⟨⟨0,9,0,5,4,1⟩,⟨0,-6350,-1037,169,0,0,0,867,119,0,0,0,384,460,432,603⟩⟩,
    ⟨⟨0,9,0,5,4,2⟩,⟨0,-6296,-729,106,0,0,0,279,218,0,0,0,375,442,367,426⟩⟩,
    ⟨⟨0,9,0,5,4,3⟩,⟨0,-6608,-627,29,0,0,0,211,269,0,0,0,444,639,384,460⟩⟩,
    ⟨⟨0,9,0,5,4,4⟩,⟨0,-5190,-26,0,0,0,0,66,218,0,0,0,231,154,225,148⟩⟩,
    ⟨⟨0,9,0,4,5,0⟩,⟨0,-8170,-2486,0,0,0,260,407,94,0,255,0,384,460,384,460⟩⟩,
    ⟨⟨0,9,0,4,5,1⟩,⟨0,-8023,-2657,-203,0,0,239,488,148,0,0,0,384,460,366,424⟩⟩,
    ⟨⟨0,9,0,4,5,2⟩,⟨0,-6350,-919,-251,0,0,0,342,257,0,0,0,384,460,359,410⟩⟩,
    ⟨⟨0,9,0,4,5,3⟩,⟨0,-5430,-153,-66,0,0,0,170,187,0,0,0,231,154,205,128⟩⟩,
    ⟨⟨0,9,0,4,5,4⟩,⟨0,-4280,0,0,0,0,0,173,172,0,0,0,49,0,47,0⟩⟩,
    ⟨⟨0,9,0,3,6,0⟩,⟨0,-8627,-4370,0,0,0,436,145,196,0,0,0,255,202,231,154⟩⟩,
    ⟨⟨0,9,0,3,6,1⟩,⟨0,-7721,-2964,-592,0,0,196,0,340,0,0,0,384,460,342,376⟩⟩,
    ⟨⟨0,9,0,3,6,2⟩,⟨0,-5189,-1066,-433,0,0,0,0,374,0,0,0,226,149,77,0⟩⟩,
    ⟨⟨0,9,0,3,6,3⟩,⟨0,-4296,-902,0,0,0,0,0,333,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,0,0,5,1⟩,⟨0,0,3757,0,0,0,0,662,47,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,0⟩,⟨4033,0,4293,0,0,0,0,394,70,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,1⟩,⟨3390,0,3846,0,0,0,0,655,214,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,0⟩,⟨4469,0,4627,0,0,0,0,272,115,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,1⟩,⟨3826,0,4343,0,0,0,0,454,178,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,0⟩,⟨4905,0,5106,0,0,0,0,114,10,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,1⟩,⟨4262,0,4541,0,0,0,0,351,132,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,0⟩,⟨5125,0,4637,0,-254,0,0,71,59,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,1⟩,⟨4480,0,4106,0,0,0,0,217,245,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,0,0,6,1⟩,⟨0,0,3026,0,0,0,0,817,90,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,0⟩,⟨3279,0,3702,0,233,0,0,478,43,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,1⟩,⟨2634,0,3568,0,0,0,0,583,31,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,0⟩,⟨3714,0,4078,0,-24,0,0,327,67,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,1⟩,⟨3070,0,4039,0,0,0,0,390,53,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,0⟩,⟨4152,0,4575,0,-281,0,0,118,31,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,1⟩,⟨3506,0,4422,0,0,0,0,247,28,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,0⟩,⟨4586,0,4337,0,-538,0,0,40,45,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,1⟩,⟨3942,0,4184,0,0,0,0,195,42,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,0⟩,⟨4585,0,4335,0,-538,0,0,35,20,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,1⟩,⟨3942,0,3422,0,0,0,0,188,175,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,0,0,7,1⟩,⟨0,0,2431,0,0,0,0,903,65,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,0⟩,⟨0,0,2582,0,0,0,0,827,325,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,1⟩,⟨0,0,2709,0,0,0,0,803,143,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,0⟩,⟨2959,0,3518,0,642,0,0,399,26,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,1⟩,⟨2315,0,3503,0,0,0,0,444,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,0⟩,⟨3429,0,4246,0,350,0,0,72,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,1⟩,⟨2751,0,4092,0,0,0,0,196,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,0⟩,⟨3830,0,4105,0,128,0,0,41,20,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,1⟩,⟨3187,0,3886,0,0,0,0,195,28,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,0⟩,⟨4048,0,3639,0,0,0,0,17,81,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,1⟩,⟨3405,0,3479,0,0,0,0,187,91,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,0⟩,⟨4048,0,3965,0,0,0,0,8,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,1⟩,⟨3405,0,2910,0,0,0,0,179,182,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,7,0,0,0⟩,⟨4046,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,0,3,4,0⟩,⟨0,-4371,-536,0,0,0,0,550,0,0,123,0,77,0,0,0⟩⟩,
    ⟨⟨2,7,0,3,4,1⟩,⟨0,-4371,-558,0,0,0,0,560,0,0,123,0,77,0,0,0⟩⟩,
    ⟨⟨2,7,0,3,4,2⟩,⟨0,-4371,0,0,0,0,0,96,0,207,0,0,77,0,0,0⟩⟩,
    ⟨⟨2,7,0,3,4,3⟩,⟨0,-3838,0,0,0,0,0,96,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,1,3,3,0⟩,⟨-893,-4671,0,0,0,0,0,330,0,0,156,0,144,67,0,0⟩⟩,
    ⟨⟨2,7,1,3,3,1⟩,⟨-207,-4597,-218,-488,0,0,0,439,0,0,156,0,120,43,12,0⟩⟩,
    ⟨⟨2,7,1,3,3,2⟩,⟨0,-4371,0,-207,0,0,0,96,0,0,0,0,77,0,0,0⟩⟩,
    ⟨⟨2,7,1,3,3,3⟩,⟨2,-5700,-800,0,5576,0,0,485,0,0,0,0,208,131,100,23⟩⟩,
    ⟨⟨2,7,2,3,2,0⟩,⟨-907,-4648,0,0,0,0,0,283,40,0,0,0,179,102,0,0⟩⟩,
    ⟨⟨2,7,2,3,2,1⟩,⟨-597,-4854,0,-483,0,0,0,282,40,0,0,0,231,154,0,0⟩⟩,
    ⟨⟨2,7,2,3,2,2⟩,⟨-128,-4239,1,-456,0,0,0,96,45,0,0,0,77,0,0,0⟩⟩,
    ⟨⟨2,7,2,3,2,3⟩,⟨-1357,-6147,-570,0,7113,0,0,359,29,0,0,0,319,330,121,44⟩⟩,
    ⟨⟨2,7,3,3,1,0⟩,⟨-629,-4567,291,0,0,0,0,354,21,0,0,0,77,0,30,0⟩⟩,
    ⟨⟨2,7,3,3,1,1⟩,⟨-306,-5094,153,-455,0,0,0,205,93,0,0,0,205,128,77,0⟩⟩,
    ⟨⟨2,7,3,3,1,2⟩,⟨-358,-4478,3,-327,0,0,0,264,141,0,0,0,77,0,0,0⟩⟩,
    ⟨⟨2,7,3,3,1,3⟩,⟨-1235,-6686,-235,0,7170,0,0,403,0,0,0,0,384,460,217,140⟩⟩,
    ⟨⟨2,7,4,3,0,0⟩,⟨-192,-4807,0,0,0,0,0,356,0,0,0,0,77,0,49,0⟩⟩,
    ⟨⟨2,7,4,3,0,1⟩,⟨-56,-4953,0,-314,0,0,0,305,0,0,0,0,94,17,77,0⟩⟩,
    ⟨⟨2,7,4,3,0,2⟩,⟨-21,-4612,0,-106,0,0,0,299,0,0,0,0,77,0,0,0⟩⟩,
    ⟨⟨2,7,4,3,0,3⟩,⟨-1012,-6753,0,0,7125,0,0,476,0,0,0,0,384,460,231,154⟩⟩,
    ⟨⟨2,7,0,4,3,0⟩,⟨0,-4396,0,0,0,0,0,463,0,0,52,0,77,0,45,0⟩⟩,
    ⟨⟨2,7,0,4,3,1⟩,⟨0,-4604,0,0,0,0,0,453,7,0,197,0,110,33,84,7⟩⟩,
    ⟨⟨2,7,0,4,3,2⟩,⟨0,-4384,0,0,0,0,0,168,0,0,0,0,71,0,60,0⟩⟩,
    ⟨⟨2,7,0,4,3,3⟩,⟨0,-4005,0,0,0,0,0,168,0,0,0,0,5,0,10,0⟩⟩,
    ⟨⟨2,7,0,4,3,4⟩,⟨0,-3394,0,0,0,0,0,168,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,1,4,2,0⟩,⟨0,-4395,79,0,0,0,0,419,81,0,331,0,85,8,5,0⟩⟩,
    ⟨⟨2,7,1,4,2,1⟩,⟨-18,-4826,0,0,0,0,0,457,81,0,161,0,156,79,77,0⟩⟩,
    ⟨⟨2,7,1,4,2,2⟩,⟨0,-4519,3,-6,0,0,0,114,87,0,0,0,106,29,22,0⟩⟩,
    ⟨⟨2,7,1,4,2,3⟩,⟨0,-4130,3,0,0,0,0,114,87,0,0,0,32,0,0,0⟩⟩,
    ⟨⟨2,7,1,4,2,4⟩,⟨5717,-5434,0,0,0,0,0,60,105,0,0,0,215,138,149,72⟩⟩,
    ⟨⟨2,7,2,4,1,0⟩,⟨-664,-4205,398,0,0,0,0,258,106,0,0,0,77,0,0,0⟩⟩,
    ⟨⟨2,7,2,4,1,1⟩,⟨-535,-4684,0,0,0,0,0,457,106,0,64,0,167,90,59,0⟩⟩,
    ⟨⟨2,7,2,4,1,2⟩,⟨3,-4733,3,0,0,0,0,144,106,0,0,0,176,99,66,0⟩⟩,
    ⟨⟨2,7,2,4,1,3⟩,⟨0,-4199,0,0,0,0,0,112,123,0,0,0,75,0,0,0⟩⟩,
    ⟨⟨2,7,2,4,1,4⟩,⟨-123,-5884,71,0,6018,0,0,0,138,0,0,0,310,312,199,122⟩⟩,
    ⟨⟨2,7,3,4,0,0⟩,⟨1,-4148,0,0,0,0,0,65,0,0,0,0,0,0,69,0⟩⟩,
    ⟨⟨2,7,3,4,0,1⟩,⟨1,-4608,0,0,0,0,0,193,96,78,0,0,71,0,77,0⟩⟩,
    ⟨⟨2,7,3,4,0,2⟩,⟨360,-4775,0,0,0,0,0,74,70,200,0,0,77,0,127,50⟩⟩,
    ⟨⟨2,7,3,4,0,3⟩,⟨77,-4208,0,0,0,0,0,167,39,0,0,0,0,0,77,0⟩⟩,
    ⟨⟨2,7,3,4,0,4⟩,⟨-417,-5721,0,0,6488,0,0,281,101,0,0,0,231,154,231,154⟩⟩,
    ⟨⟨2,7,0,5,2,0⟩,⟨0,-4326,0,0,0,0,0,442,7,0,0,0,77,0,106,29⟩⟩,
    ⟨⟨2,7,0,5,2,1⟩,⟨0,-4514,0,0,0,0,0,411,7,0,644,0,77,0,168,91⟩⟩,
    ⟨⟨2,7,0,5,2,2⟩,⟨0,-4465,0,0,0,0,0,75,72,472,0,0,77,0,119,42⟩⟩,
    ⟨⟨2,7,0,5,2,3⟩,⟨0,-4594,0,0,0,0,0,67,72,0,0,0,99,22,136,59⟩⟩,
    ⟨⟨2,7,0,5,2,4⟩,⟨0,-4096,0,0,0,0,0,96,72,0,0,0,13,0,71,0⟩⟩,
    ⟨⟨2,7,1,5,1,0⟩,⟨0,-4396,67,0,0,0,0,419,81,0,0,0,77,0,86,9⟩⟩,
    ⟨⟨2,7,1,5,1,1⟩,⟨0,-4809,4,7,0,0,0,417,81,0,331,0,138,61,156,79⟩⟩,
    ⟨⟨2,7,1,5,1,2⟩,⟨0,-4828,2,0,0,0,0,62,105,35,0,0,144,67,145,68⟩⟩,
    ⟨⟨2,7,1,5,1,3⟩,⟨0,-4623,0,0,0,0,0,77,105,0,0,0,115,38,116,39⟩⟩,
    ⟨⟨2,7,1,5,1,4⟩,⟨0,-4122,0,0,0,0,0,96,105,0,0,0,43,0,44,0⟩⟩,
    ⟨⟨2,7,2,5,0,0⟩,⟨0,-3761,0,0,0,0,0,0,0,215,0,0,0,0,34,0⟩⟩,
    ⟨⟨2,7,2,5,0,1⟩,⟨2,-4383,0,44,0,0,0,0,168,258,119,0,87,10,77,0⟩⟩,
    ⟨⟨2,7,2,5,0,2⟩,⟨1,-4782,0,0,0,0,0,26,231,317,0,0,187,110,77,0⟩⟩,
    ⟨⟨2,7,2,5,0,3⟩,⟨117,-4858,0,0,0,0,0,0,242,0,0,0,206,129,77,0⟩⟩,
    ⟨⟨2,7,2,5,0,4⟩,⟨0,-4204,0,0,0,0,0,62,149,0,0,0,60,0,77,0⟩⟩,
    ⟨⟨2,7,0,6,1,0⟩,⟨0,-4432,0,0,0,0,0,431,7,0,0,0,77,0,127,50⟩⟩,
    ⟨⟨2,7,0,6,1,1⟩,⟨0,-5180,0,0,0,0,0,380,44,0,0,0,198,121,231,154⟩⟩,
    ⟨⟨2,7,0,6,1,2⟩,⟨0,-5015,2,0,0,0,0,0,11,0,288,0,165,88,231,154⟩⟩,
    ⟨⟨2,7,0,6,1,3⟩,⟨0,-5244,0,-14,0,0,0,23,72,0,0,0,212,135,224,147⟩⟩,
    ⟨⟨2,7,0,6,1,4⟩,⟨0,-4957,0,0,0,0,0,43,72,0,0,0,162,85,183,106⟩⟩,
    ⟨⟨2,7,1,6,0,0⟩,⟨0,-4030,0,0,0,0,0,0,0,102,0,0,0,0,77,0⟩⟩,
    ⟨⟨2,7,1,6,0,1⟩,⟨0,-4410,0,68,0,0,0,0,101,428,0,0,77,0,77,0⟩⟩,
    ⟨⟨2,7,1,6,0,2⟩,⟨0,-4909,0,0,0,0,0,0,0,459,0,0,145,68,224,147⟩⟩,
    ⟨⟨2,7,1,6,0,3⟩,⟨0,-5121,0,-41,0,0,0,0,46,0,104,0,186,109,231,154⟩⟩,
    ⟨⟨2,7,1,6,0,4⟩,⟨3,-4906,0,0,0,0,0,0,0,0,3,0,144,67,223,146⟩⟩,
    ⟨⟨2,7,0,7,0,1⟩,⟨0,-4423,0,0,0,0,0,0,128,1184,0,0,77,0,77,0⟩⟩,
    ⟨⟨2,7,0,7,0,2⟩,⟨0,-5345,0,0,0,0,0,0,88,868,0,0,231,154,231,154⟩⟩,
    ⟨⟨2,7,0,7,0,3⟩,⟨0,-5345,0,-33,0,0,0,0,88,0,1215,0,231,154,231,154⟩⟩,
    ⟨⟨2,7,0,7,0,4⟩,⟨0,-4423,0,0,0,0,0,0,128,0,1976,0,77,0,77,0⟩⟩,
    ⟨⟨2,8,0,3,5,0⟩,⟨0,-4831,-1442,0,0,0,0,732,0,0,38,0,167,90,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,1⟩,⟨0,-4799,-1442,0,0,0,0,732,0,0,38,0,161,84,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,2⟩,⟨0,-4380,-1333,0,0,0,0,621,0,0,0,0,77,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,3⟩,⟨0,-5092,-91,0,0,0,0,0,0,0,0,0,51,0,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,0⟩,⟨-2151,-5183,-1214,0,0,0,0,561,96,0,0,0,231,154,35,0⟩⟩,
    ⟨⟨2,8,1,3,4,1⟩,⟨-1989,-5120,-839,-562,0,0,0,430,15,0,37,0,218,141,35,0⟩⟩,
    ⟨⟨2,8,1,3,4,2⟩,⟨0,-5031,-900,-737,0,0,0,404,11,0,0,0,192,115,77,0⟩⟩,
    ⟨⟨2,8,1,3,4,3⟩,⟨0,-6269,-1678,0,5348,0,0,745,11,0,0,0,231,154,173,96⟩⟩,
    ⟨⟨2,8,2,3,3,0⟩,⟨-1973,-5630,-859,0,0,0,0,383,56,0,0,0,360,412,81,4⟩⟩,
    ⟨⟨2,8,2,3,3,1⟩,⟨-1560,-5246,-919,-801,0,0,0,414,68,0,0,0,266,224,77,0⟩⟩,
    ⟨⟨2,8,2,3,3,2⟩,⟨-1341,-4644,-264,-714,0,0,0,87,23,0,0,0,154,77,0,0⟩⟩,
    ⟨⟨2,8,2,3,3,3⟩,⟨-2450,-6921,-1402,0,7981,0,0,578,2,0,0,0,374,440,231,154⟩⟩,
    ⟨⟨2,8,3,3,2,0⟩,⟨-1583,-6153,-719,0,0,0,0,261,33,0,0,0,384,460,231,154⟩⟩,
    ⟨⟨2,8,3,3,2,1⟩,⟨-2040,-6614,-1016,-950,0,0,0,385,180,0,0,0,538,921,231,154⟩⟩,
    ⟨⟨2,8,3,3,2,2⟩,⟨-1217,-5231,-302,-643,0,0,0,241,177,0,0,0,231,154,77,0⟩⟩,
    ⟨⟨2,8,3,3,2,3⟩,⟨-2157,-6949,-1079,0,7866,0,0,453,0,0,0,0,384,460,231,154⟩⟩,
    ⟨⟨2,8,4,3,1,0⟩,⟨-3705,-8212,-2333,0,0,0,284,0,0,0,0,0,384,460,231,154⟩⟩,
    ⟨⟨2,8,4,3,1,1⟩,⟨-2589,-7466,-1506,-882,0,0,109,141,175,0,0,0,538,921,231,154⟩⟩,
    ⟨⟨2,8,4,3,1,2⟩,⟨-753,-5276,1,-485,0,0,0,0,157,0,0,0,141,64,77,0⟩⟩,
    ⟨⟨2,8,4,3,1,3⟩,⟨-4503,-9082,-3199,0,7646,0,305,350,0,0,0,0,384,460,231,154⟩⟩,
    ⟨⟨2,8,5,3,0,0⟩,⟨-1152,-6986,0,0,0,0,49,0,0,0,0,0,384,460,231,154⟩⟩,
    ⟨⟨2,8,5,3,0,1⟩,⟨-353,-6438,0,-342,0,0,0,0,0,0,0,0,175,98,231,154⟩⟩,
    ⟨⟨2,8,5,3,0,2⟩,⟨-254,-5512,0,-184,0,0,0,0,0,0,0,0,18,0,77,0⟩⟩,
    ⟨⟨2,8,5,3,0,3⟩,⟨-954,-6760,0,0,7017,0,0,0,0,0,0,0,166,89,231,154⟩⟩,
    ⟨⟨2,8,0,4,4,0⟩,⟨0,-6102,-722,0,0,0,0,623,139,0,529,0,384,460,202,125⟩⟩,
    ⟨⟨2,8,0,4,4,1⟩,⟨0,-5958,-874,-447,0,0,0,830,0,0,184,0,353,398,216,139⟩⟩,
    ⟨⟨2,8,0,4,4,2⟩,⟨0,-5120,-199,-308,0,0,0,251,0,589,0,0,213,136,77,0⟩⟩,
    ⟨⟨2,8,0,4,4,3⟩,⟨0,-4440,-378,-580,0,0,0,341,0,0,0,0,77,0,77,0⟩⟩,
    ⟨⟨2,8,0,4,4,4⟩,⟨0,-4383,0,0,0,0,0,152,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,0⟩,⟨-1716,-6122,-399,0,0,0,0,437,155,0,364,0,384,460,221,144⟩⟩,
    ⟨⟨2,8,1,4,3,1⟩,⟨-1819,-6001,-911,-501,0,0,0,754,129,0,14,0,364,420,201,124⟩⟩,
    ⟨⟨2,8,1,4,3,2⟩,⟨-609,-5313,-730,-386,0,0,0,418,126,99,0,0,249,190,87,10⟩⟩,
    ⟨⟨2,8,1,4,3,3⟩,⟨-76,-5208,0,-386,0,0,0,64,120,0,0,0,231,154,77,0⟩⟩,
    ⟨⟨2,8,1,4,3,4⟩,⟨1,-6234,-1245,0,5625,0,0,710,48,0,0,0,275,242,231,154⟩⟩,
    ⟨⟨2,8,2,4,2,0⟩,⟨-1752,-5762,92,0,0,0,0,260,148,0,0,0,384,460,115,38⟩⟩,
    ⟨⟨2,8,2,4,2,1⟩,⟨-1812,-6457,-780,-555,0,0,0,620,157,0,0,0,500,807,231,154⟩⟩,
    ⟨⟨2,8,2,4,2,2⟩,⟨-766,-6029,-369,-613,0,0,0,221,105,0,0,0,393,486,231,154⟩⟩,
    ⟨⟨2,8,2,4,2,3⟩,⟨-414,-4934,1,-430,0,0,0,113,105,0,0,0,211,134,48,0⟩⟩,
    ⟨⟨2,8,2,4,2,4⟩,⟨-1642,-6592,-1042,0,7450,0,0,564,99,0,0,0,384,460,228,151⟩⟩,
    ⟨⟨2,8,3,4,1,0⟩,⟨-1109,-5640,610,0,0,0,0,282,50,0,0,0,308,308,163,86⟩⟩,
    ⟨⟨2,8,3,4,1,1⟩,⟨-1489,-6532,-138,-562,0,0,0,297,159,0,0,0,538,921,231,154⟩⟩,
    ⟨⟨2,8,3,4,1,2⟩,⟨-960,-6532,-262,-642,0,0,0,119,186,0,0,0,538,921,231,154⟩⟩,
    ⟨⟨2,8,3,4,1,3⟩,⟨-242,-5217,176,-358,0,0,0,0,163,0,0,0,254,200,77,0⟩⟩,
    ⟨⟨2,8,3,4,1,4⟩,⟨-1999,-7174,-1320,0,7985,0,0,648,186,0,0,0,538,921,231,154⟩⟩,
    ⟨⟨2,8,4,4,0,0⟩,⟨-437,-5808,0,0,0,0,0,278,38,0,0,0,231,154,231,154⟩⟩,
    ⟨⟨2,8,4,4,0,1⟩,⟨-1052,-6576,0,-615,0,0,0,157,191,0,0,0,538,921,231,154⟩⟩,
    ⟨⟨2,8,4,4,0,2⟩,⟨-701,-6576,0,-615,0,0,0,48,191,21,0,0,538,921,231,154⟩⟩,
    ⟨⟨2,8,4,4,0,3⟩,⟨0,-5739,0,-223,0,0,25,16,0,0,0,0,146,69,222,145⟩⟩,
    ⟨⟨2,8,4,4,0,4⟩,⟨-1455,-7219,0,0,7620,0,0,292,201,0,0,0,538,921,231,154⟩⟩,
    ⟨⟨2,8,0,5,3,0⟩,⟨0,-5251,0,0,0,0,0,433,0,0,1066,0,231,154,137,60⟩⟩,
    ⟨⟨2,8,0,5,3,1⟩,⟨0,-5783,-189,-165,0,0,0,483,0,0,668,0,319,330,225,148⟩⟩,
    ⟨⟨2,8,0,5,3,2⟩,⟨0,-5454,0,-110,0,0,0,105,0,664,0,0,264,220,170,93⟩⟩,
    ⟨⟨2,8,0,5,3,3⟩,⟨0,-5251,-511,-76,0,0,0,377,0,0,0,0,231,154,137,60⟩⟩,
    ⟨⟨2,8,0,5,3,4⟩,⟨0,-4817,0,-47,0,0,0,152,0,0,0,0,156,79,77,0⟩⟩,
    ⟨⟨2,8,1,5,2,0⟩,⟨-800,-5461,0,0,0,0,0,237,159,0,1116,0,258,208,211,134⟩⟩,
    ⟨⟨2,8,1,5,2,1⟩,⟨-1313,-6138,-503,-213,0,0,0,455,270,0,566,0,384,460,254,200⟩⟩,
    ⟨⟨2,8,1,5,2,2⟩,⟨-847,-5988,-245,-188,0,0,0,0,268,426,0,0,359,410,231,154⟩⟩,
    ⟨⟨2,8,1,5,2,3⟩,⟨-648,-5840,-242,-158,0,0,0,0,229,219,0,0,330,352,231,154⟩⟩,
    ⟨⟨2,8,1,5,2,4⟩,⟨0,-5249,0,-76,0,0,0,0,230,0,50,0,231,154,134,57⟩⟩,
    ⟨⟨2,8,2,5,1,0⟩,⟨-1402,-5047,32,0,0,0,0,251,159,0,0,0,196,119,151,74⟩⟩,
    ⟨⟨2,8,2,5,1,1⟩,⟨-1599,-5715,0,-202,0,0,0,228,207,0,0,0,323,338,231,154⟩⟩,
    ⟨⟨2,8,2,5,1,2⟩,⟨-1076,-5960,-601,-264,0,0,0,178,268,129,0,0,384,460,231,154⟩⟩,
    ⟨⟨2,8,2,5,1,3⟩,⟨-536,-5894,-205,-250,0,0,0,0,251,169,0,0,368,428,231,154⟩⟩,
    ⟨⟨2,8,2,5,1,4⟩,⟨-481,-4947,0,-77,0,0,0,0,204,0,0,0,195,118,104,27⟩⟩,
    ⟨⟨2,8,3,5,0,0⟩,⟨-592,-5066,0,0,0,0,0,54,90,0,0,0,77,0,231,154⟩⟩,
    ⟨⟨2,8,3,5,0,1⟩,⟨-927,-5778,0,-110,0,0,0,89,248,0,0,0,314,320,231,154⟩⟩,
    ⟨⟨2,8,3,5,0,2⟩,⟨-1301,-6697,0,-380,0,0,0,109,317,0,0,0,538,921,329,350⟩⟩,
    ⟨⟨2,8,3,5,0,3⟩,⟨-724,-6270,0,-358,0,0,0,0,350,119,0,0,499,804,231,154⟩⟩,
    ⟨⟨2,8,3,5,0,4⟩,⟨-150,-5328,0,0,0,0,0,0,165,0,0,0,174,97,231,154⟩⟩,
    ⟨⟨2,8,0,6,2,0⟩,⟨0,-5374,0,0,0,0,0,423,0,0,0,0,251,194,157,80⟩⟩,
    ⟨⟨2,8,0,6,2,1⟩,⟨0,-5815,0,0,0,0,0,386,0,0,1166,0,325,342,231,154⟩⟩,
    ⟨⟨2,8,0,6,2,2⟩,⟨0,-5490,-677,-116,0,0,0,0,0,0,0,0,270,232,176,99⟩⟩,
    ⟨⟨2,8,0,6,2,3⟩,⟨0,-5815,0,-170,0,0,0,75,0,604,0,0,325,342,231,154⟩⟩,
    ⟨⟨2,8,0,6,2,4⟩,⟨0,-5536,0,-123,0,0,0,98,0,0,0,0,278,248,184,107⟩⟩,
    ⟨⟨2,8,1,6,1,0⟩,⟨-726,-5579,0,0,0,0,0,228,159,0,0,0,277,246,231,154⟩⟩,
    ⟨⟨2,8,1,6,1,1⟩,⟨-358,-5946,455,-180,0,0,0,0,257,0,1507,0,351,394,231,154⟩⟩,
    ⟨⟨2,8,1,6,1,2⟩,⟨-967,-5995,-163,-189,0,0,0,0,270,434,63,0,361,414,231,154⟩⟩,
    ⟨⟨2,8,1,6,1,3⟩,⟨-1318,-6186,-309,-221,0,0,0,0,270,28,0,0,392,483,262,216⟩⟩,
    ⟨⟨2,8,1,6,1,4⟩,⟨-113,-5995,0,-189,0,0,0,0,270,0,82,0,361,414,231,154⟩⟩,
    ⟨⟨2,8,2,6,0,0⟩,⟨3,-5105,0,0,0,0,0,0,54,282,0,0,170,93,231,154⟩⟩,
    ⟨⟨2,8,2,6,0,1⟩,⟨-1250,-5345,0,-110,0,0,0,0,114,0,0,0,231,154,231,154⟩⟩,
    ⟨⟨2,8,2,6,0,2⟩,⟨-1378,-5757,0,-213,0,0,0,0,217,0,0,0,333,358,231,154⟩⟩,
    ⟨⟨2,8,2,6,0,3⟩,⟨-1130,-6039,0,-277,0,0,0,62,268,0,0,0,398,501,244,180⟩⟩,
    ⟨⟨2,8,2,6,0,4⟩,⟨-482,-5783,0,-222,0,0,0,0,224,0,0,0,341,374,231,154⟩⟩,
    ⟨⟨2,8,0,7,1,1⟩,⟨0,-6995,148,-379,0,0,0,0,159,0,0,0,530,897,384,460⟩⟩,
    ⟨⟨2,8,0,7,1,2⟩,⟨0,-6168,0,-230,0,0,0,0,17,705,0,0,384,460,285,262⟩⟩,
    ⟨⟨2,8,0,7,1,3⟩,⟨0,-7028,4,-383,0,0,0,0,171,0,692,0,538,921,384,460⟩⟩,
    ⟨⟨2,8,0,7,1,4⟩,⟨0,-7028,0,-383,0,0,0,0,171,0,167,0,538,921,384,460⟩⟩,
    ⟨⟨2,8,1,7,0,1⟩,⟨3,-5929,0,0,0,0,0,0,252,717,0,0,347,386,231,154⟩⟩,
    ⟨⟨2,8,1,7,0,2⟩,⟨1,-6626,0,-295,0,0,0,0,270,1316,0,0,466,705,336,364⟩⟩,
    ⟨⟨2,8,1,7,0,3⟩,⟨5,-6989,0,-367,0,0,0,0,286,0,1313,0,538,921,384,460⟩⟩,
    ⟨⟨2,8,1,7,0,4⟩,⟨0,-6989,0,-367,0,0,0,0,286,0,586,0,538,921,384,460⟩⟩,
    ⟨⟨2,8,0,8,0,2⟩,⟨0,-5251,0,0,0,0,0,0,0,3452,0,0,231,154,137,60⟩⟩,
    ⟨⟨2,8,0,8,0,3⟩,⟨0,-6168,0,-230,0,0,0,0,17,4760,0,0,384,460,285,262⟩⟩,
    ⟨⟨2,8,0,8,0,4⟩,⟨0,-5815,0,-170,0,0,0,0,0,0,2875,0,325,342,231,154⟩⟩,
    ⟨⟨3,9,0,6,3,0⟩,⟨0,-4046,-6338,0,0,0,0,139,89,0,0,0,0,0,0,0⟩⟩ ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma cover330 : table330.map Row.y = types spec330 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma check330 : test spec330 weights330 table330 = true := by
  rw [test,Bool.and_eq_true]
  constructor
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 9
  · decide +kernel
  apply checkStrip 9
  · decide +kernel
  apply checkStrip 10
  · decide +kernel
  apply checkStrip 11
  · decide +kernel
  apply checkStrip 12
  · decide +kernel
  apply checkStrip 13
  · decide +kernel
  apply checkStrip 15
  · decide +kernel
  apply checkStrip 17
  · decide +kernel
  apply checkStrip 21
  · decide +kernel
  apply checkStrip 30
  · decide +kernel
  decide +kernel

def spec340 : Spec := ⟨3,5,1,0,4,3,0⟩

def weights340 : Global := ⟨-446,-712,870,-4775,0,504,625,721,0,23,17⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
def table340 : List Row :=
  [ ⟨⟨0,9,0,5,4,0⟩,⟨0,-802,-826,0,0,0,57,0,32,0,0,0,86,105,103,156⟩⟩,
    ⟨⟨0,9,0,5,4,1⟩,⟨0,-410,-396,121,0,0,0,2,17,0,253,0,86,105,111,180⟩⟩,
    ⟨⟨0,9,0,5,4,2⟩,⟨0,-410,-597,121,0,0,0,102,17,0,0,0,86,105,111,180⟩⟩,
    ⟨⟨0,9,0,5,4,3⟩,⟨0,-540,-691,49,0,0,10,0,38,0,0,0,96,135,121,212⟩⟩,
    ⟨⟨0,9,0,5,4,4⟩,⟨0,-510,-609,46,0,0,0,0,49,0,0,0,104,159,121,212⟩⟩,
    ⟨⟨0,9,0,5,4,5⟩,⟨0,-304,-506,0,0,0,0,0,65,0,0,0,86,105,86,105⟩⟩,
    ⟨⟨0,9,0,4,5,0⟩,⟨0,0,-151,0,0,0,0,0,16,0,0,0,18,1,42,25⟩⟩,
    ⟨⟨0,9,0,4,5,1⟩,⟨0,0,-277,130,0,0,0,0,36,0,0,0,18,1,42,25⟩⟩,
    ⟨⟨0,9,0,4,5,2⟩,⟨0,-78,-430,0,0,0,0,29,78,0,0,0,52,36,52,36⟩⟩,
    ⟨⟨0,9,0,4,5,3⟩,⟨0,0,-515,0,0,0,0,0,114,0,0,0,30,13,43,26⟩⟩,
    ⟨⟨0,9,0,4,5,4⟩,⟨0,0,-393,0,0,0,0,0,93,0,0,0,29,12,52,36⟩⟩,
    ⟨⟨0,9,0,3,6,0⟩,⟨0,0,-302,0,0,0,0,0,107,0,0,0,28,11,17,0⟩⟩,
    ⟨⟨0,9,0,3,6,1⟩,⟨0,1,-450,0,0,0,0,0,156,0,0,0,28,11,17,0⟩⟩,
    ⟨⟨0,9,0,3,6,2⟩,⟨0,1,-469,0,0,0,0,0,168,0,0,0,28,11,17,0⟩⟩,
    ⟨⟨0,9,0,3,6,3⟩,⟨0,1,-488,0,0,0,0,0,190,0,0,0,28,11,17,0⟩⟩,
    ⟨⟨1,5,0,0,5,1⟩,⟨0,0,2,0,0,0,0,72,30,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,0⟩,⟨0,0,1,0,0,0,0,61,32,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,1⟩,⟨-187,0,117,0,0,0,0,44,22,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,0⟩,⟨0,0,50,0,0,0,0,49,42,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,1⟩,⟨-43,0,296,0,0,0,0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,0⟩,⟨101,0,111,0,0,0,0,8,36,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,1⟩,⟨0,0,302,0,0,0,0,4,22,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,0⟩,⟨158,0,115,0,0,0,0,0,17,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,1⟩,⟨0,0,146,0,0,0,0,0,83,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,0,0,6,1⟩,⟨0,0,-144,0,0,0,0,86,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,0⟩,⟨-424,0,0,0,0,0,0,40,19,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,1⟩,⟨-782,0,0,0,0,0,0,51,28,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,0⟩,⟨-223,0,-77,0,61,0,0,59,32,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,1⟩,⟨-420,0,102,0,0,0,0,28,12,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,0⟩,⟨-79,0,67,0,0,0,0,0,15,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,1⟩,⟨-292,0,261,0,0,0,0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,0⟩,⟨-2,0,37,0,-78,0,0,0,13,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,1⟩,⟨-147,0,203,0,0,0,0,0,11,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,0⟩,⟨15,0,2,0,-103,0,0,0,15,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,1⟩,⟨-106,0,3,0,0,0,0,0,54,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,0,0,7,1⟩,⟨0,0,-336,0,0,0,0,124,10,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,0⟩,⟨-812,0,-93,0,0,0,0,41,27,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,1⟩,⟨-1115,0,-188,0,0,0,0,80,51,0,1,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,0⟩,⟨-499,0,2,0,0,0,0,18,10,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,1⟩,⟨-760,0,2,0,0,0,0,35,19,0,3,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,0⟩,⟨-255,0,-61,0,150,0,0,0,17,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,1⟩,⟨-460,0,91,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,0⟩,⟨-194,0,-48,0,91,0,0,0,13,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,1⟩,⟨-359,0,141,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,0⟩,⟨-145,0,-110,0,41,0,0,0,22,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,1⟩,⟨-323,0,0,0,0,0,0,30,36,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,0⟩,⟨-130,0,2,0,24,0,0,0,2,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,1⟩,⟨-191,0,0,0,0,0,0,1,13,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,7,0,0,0⟩,⟨-106,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,0,3,4,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,0,3,4,1⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,0,3,4,2⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,0,3,4,3⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,1,3,3,0⟩,⟨144,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,1,3,3,1⟩,⟨196,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,1,3,3,2⟩,⟨348,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,1,3,3,3⟩,⟨1734,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,2,3,2,0⟩,⟨223,0,0,0,0,0,0,33,8,0,0,0,11,0,0,0⟩⟩,
    ⟨⟨2,7,2,3,2,1⟩,⟨231,0,0,0,0,0,0,33,8,0,0,0,11,0,0,0⟩⟩,
    ⟨⟨2,7,2,3,2,2⟩,⟨382,0,0,0,0,0,0,33,0,0,0,0,11,0,0,0⟩⟩,
    ⟨⟨2,7,2,3,2,3⟩,⟨231,-51,0,0,1503,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,3,3,1,0⟩,⟨298,1,62,0,0,0,0,127,38,0,0,0,12,0,0,0⟩⟩,
    ⟨⟨2,7,3,3,1,1⟩,⟨298,1,278,0,0,0,0,18,39,0,0,0,12,0,0,0⟩⟩,
    ⟨⟨2,7,3,3,1,2⟩,⟨419,-14,315,-134,0,0,0,0,42,0,0,0,17,0,0,0⟩⟩,
    ⟨⟨2,7,3,3,1,3⟩,⟨229,-458,0,0,1505,0,0,0,67,0,0,0,53,38,36,19⟩⟩,
    ⟨⟨2,7,4,3,0,0⟩,⟨375,2,0,0,0,0,0,0,0,0,0,0,0,0,16,0⟩⟩,
    ⟨⟨2,7,4,3,0,1⟩,⟨375,0,0,0,0,0,0,0,0,0,0,0,5,0,14,0⟩⟩,
    ⟨⟨2,7,4,3,0,2⟩,⟨454,-16,0,-102,0,0,0,0,0,0,0,0,17,0,12,0⟩⟩,
    ⟨⟨2,7,4,3,0,3⟩,⟨197,-580,0,0,1537,0,0,0,26,0,0,0,86,105,52,36⟩⟩,
    ⟨⟨2,7,0,4,3,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,0,4,3,1⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,0,4,3,2⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,0,4,3,3⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,0,4,3,4⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,1,4,2,0⟩,⟨61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,1,4,2,1⟩,⟨144,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,1,4,2,2⟩,⟨298,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,1,4,2,3⟩,⟨351,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,1,4,2,4⟩,⟨98,-124,0,0,1642,0,0,0,0,0,0,0,12,0,0,0⟩⟩,
    ⟨⟨2,7,2,4,1,0⟩,⟨158,0,0,0,0,0,0,33,8,0,0,0,11,0,0,0⟩⟩,
    ⟨⟨2,7,2,4,1,1⟩,⟨223,0,0,0,0,0,0,33,9,0,0,0,3,0,17,0⟩⟩,
    ⟨⟨2,7,2,4,1,2⟩,⟨333,-7,0,0,0,0,0,33,10,0,0,0,5,0,17,0⟩⟩,
    ⟨⟨2,7,2,4,1,3⟩,⟨384,0,0,0,0,0,0,0,9,0,0,0,3,0,17,0⟩⟩,
    ⟨⟨2,7,2,4,1,4⟩,⟨131,-273,0,0,1608,0,0,0,44,0,0,0,19,2,21,4⟩⟩,
    ⟨⟨2,7,3,4,0,0⟩,⟨256,1,0,0,0,0,0,0,0,0,0,0,0,0,12,0⟩⟩,
    ⟨⟨2,7,3,4,0,1⟩,⟨298,-36,0,0,0,0,0,0,17,0,0,0,8,0,17,0⟩⟩,
    ⟨⟨2,7,3,4,0,2⟩,⟨344,-169,0,0,0,0,0,0,26,0,0,0,42,25,27,10⟩⟩,
    ⟨⟨2,7,3,4,0,3⟩,⟨421,-62,0,-135,0,0,0,0,40,0,0,0,17,0,17,0⟩⟩,
    ⟨⟨2,7,3,4,0,4⟩,⟨161,-402,0,0,1579,0,0,0,42,0,0,0,32,15,45,28⟩⟩,
    ⟨⟨2,7,0,5,2,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,0,5,2,1⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,0,5,2,2⟩,⟨0,-21,0,0,0,0,0,0,0,0,0,0,1,0,0,0⟩⟩,
    ⟨⟨2,7,0,5,2,3⟩,⟨0,-24,0,0,0,0,0,0,0,0,0,0,2,0,0,0⟩⟩,
    ⟨⟨2,7,0,5,2,4⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,0,5,2,5⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,1,5,1,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,1,5,1,1⟩,⟨61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,7,1,5,1,2⟩,⟨147,-48,0,0,0,0,0,0,0,0,0,0,13,0,1,0⟩⟩,
    ⟨⟨2,7,1,5,1,3⟩,⟨299,-78,0,-17,0,0,0,0,0,0,0,0,17,0,6,0⟩⟩,
    ⟨⟨2,7,1,5,1,4⟩,⟨351,-42,0,-26,0,0,0,0,0,0,0,0,11,0,0,0⟩⟩,
    ⟨⟨2,7,1,5,1,5⟩,⟨1739,-415,0,0,0,0,0,0,14,0,0,0,52,36,39,22⟩⟩,
    ⟨⟨2,7,2,5,0,0⟩,⟨76,0,0,0,0,0,0,0,0,0,0,0,10,0,2,0⟩⟩,
    ⟨⟨2,7,2,5,0,1⟩,⟨130,-170,0,0,0,0,0,0,51,0,0,0,45,28,17,0⟩⟩,
    ⟨⟨2,7,2,5,0,2⟩,⟨148,-317,0,0,0,0,0,0,51,0,0,0,72,76,38,21⟩⟩,
    ⟨⟨2,7,2,5,0,3⟩,⟨288,-233,0,-210,0,0,0,0,81,0,0,0,57,46,26,9⟩⟩,
    ⟨⟨2,7,2,5,0,4⟩,⟨363,-145,0,-193,0,0,0,0,75,0,0,0,40,23,17,0⟩⟩,
    ⟨⟨2,7,2,5,0,5⟩,⟨7,-646,0,0,1732,0,0,0,81,0,0,0,86,105,55,42⟩⟩,
    ⟨⟨2,7,0,6,1,1⟩,⟨0,-179,0,0,0,0,0,0,0,45,0,0,30,13,16,0⟩⟩,
    ⟨⟨2,7,0,6,1,2⟩,⟨0,-223,0,-71,0,0,0,0,0,63,0,0,38,21,23,6⟩⟩,
    ⟨⟨2,7,0,6,1,3⟩,⟨0,-230,0,-72,0,0,0,0,0,112,0,0,39,22,24,7⟩⟩,
    ⟨⟨2,7,0,6,1,4⟩,⟨0,-189,0,-65,0,0,0,0,0,0,88,0,32,15,17,0⟩⟩,
    ⟨⟨2,7,0,6,1,5⟩,⟨0,-135,0,-85,0,0,0,0,0,0,40,0,21,4,17,0⟩⟩,
    ⟨⟨2,7,1,6,0,1⟩,⟨0,-168,0,0,0,0,0,0,0,77,0,0,32,15,21,4⟩⟩,
    ⟨⟨2,7,1,6,0,2⟩,⟨1,-215,0,-62,0,0,0,0,0,111,0,0,40,23,29,12⟩⟩,
    ⟨⟨2,7,1,6,0,3⟩,⟨0,-282,0,-80,0,0,0,0,4,0,93,0,52,36,38,21⟩⟩,
    ⟨⟨2,7,1,6,0,4⟩,⟨0,-256,0,-120,0,0,0,0,14,0,10,0,49,32,32,15⟩⟩,
    ⟨⟨2,7,1,6,0,5⟩,⟨1,-175,0,-112,0,0,0,0,11,0,1,0,34,17,22,5⟩⟩,
    ⟨⟨2,7,0,7,0,2⟩,⟨0,-185,0,0,0,0,0,0,0,606,0,0,31,14,17,0⟩⟩,
    ⟨⟨2,7,0,7,0,3⟩,⟨0,-307,0,-85,0,0,0,0,0,675,0,0,52,36,37,20⟩⟩,
    ⟨⟨2,7,0,7,0,4⟩,⟨0,-307,0,-85,0,0,0,0,0,0,674,0,52,36,37,20⟩⟩,
    ⟨⟨2,7,0,7,0,5⟩,⟨0,-185,0,-65,0,0,0,0,0,0,580,0,31,14,17,0⟩⟩,
    ⟨⟨2,8,0,3,5,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,1⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,2⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,3⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,0⟩,⟨0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,1⟩,⟨0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,2⟩,⟨185,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,3⟩,⟨77,-50,-29,0,1653,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,3,3,0⟩,⟨2,0,0,0,0,0,19,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,3,3,1⟩,⟨19,0,0,0,0,0,17,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,3,3,2⟩,⟨268,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,3,3,3⟩,⟨111,-126,0,0,1618,0,0,0,0,0,0,0,12,0,0,0⟩⟩,
    ⟨⟨2,8,3,3,2,0⟩,⟨35,-195,0,0,0,0,24,0,22,0,0,0,17,0,1,0⟩⟩,
    ⟨⟨2,8,3,3,2,1⟩,⟨1,-346,0,0,0,0,24,0,50,0,0,0,52,36,16,0⟩⟩,
    ⟨⟨2,8,3,3,2,2⟩,⟨118,-398,0,-188,0,0,24,0,58,0,0,0,68,68,17,0⟩⟩,
    ⟨⟨2,8,3,3,2,3⟩,⟨112,-396,-113,0,1617,0,0,0,83,0,0,0,52,36,17,0⟩⟩,
    ⟨⟨2,8,4,3,1,0⟩,⟨209,-293,0,0,0,0,2,0,42,0,0,0,86,105,33,16⟩⟩,
    ⟨⟨2,8,4,3,1,1⟩,⟨223,-276,0,-241,0,0,0,0,73,0,0,0,86,105,24,7⟩⟩,
    ⟨⟨2,8,4,3,1,2⟩,⟨227,-464,-30,-275,0,0,0,0,81,0,0,0,121,212,52,36⟩⟩,
    ⟨⟨2,8,4,3,1,3⟩,⟨77,-679,-473,0,1652,0,0,0,124,0,0,0,86,105,52,36⟩⟩,
    ⟨⟨2,8,5,3,0,0⟩,⟨48,-630,0,0,0,0,36,0,0,0,0,0,52,36,52,36⟩⟩,
    ⟨⟨2,8,5,3,0,1⟩,⟨33,-629,0,-91,0,0,37,0,0,0,0,0,50,33,50,33⟩⟩,
    ⟨⟨2,8,5,3,0,2⟩,⟨277,-552,0,-170,0,0,0,0,36,0,0,0,116,195,52,36⟩⟩,
    ⟨⟨2,8,5,3,0,3⟩,⟨112,-633,0,0,1617,0,0,0,21,0,0,0,86,105,52,36⟩⟩,
    ⟨⟨2,8,0,4,4,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,1⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,2⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,3⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,4⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,0⟩,⟨0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,1⟩,⟨14,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,2⟩,⟨236,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,3⟩,⟨273,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,4⟩,⟨80,-157,-47,0,1659,0,0,0,0,0,0,0,17,0,4,0⟩⟩,
    ⟨⟨2,8,2,4,2,0⟩,⟨0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,4,2,1⟩,⟨122,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,4,2,2⟩,⟨288,-50,0,0,0,0,3,0,1,0,0,0,13,0,0,0⟩⟩,
    ⟨⟨2,8,2,4,2,3⟩,⟨369,-8,0,0,0,0,0,0,0,0,0,0,8,0,0,0⟩⟩,
    ⟨⟨2,8,2,4,2,4⟩,⟨115,-228,-78,0,1624,0,0,0,16,0,0,0,17,0,18,1⟩⟩,
    ⟨⟨2,8,3,4,1,0⟩,⟨0,-169,0,0,0,0,23,3,0,0,0,0,17,0,1,0⟩⟩,
    ⟨⟨2,8,3,4,1,1⟩,⟨3,-328,0,0,0,0,24,0,14,0,0,0,52,36,19,2⟩⟩,
    ⟨⟨2,8,3,4,1,2⟩,⟨141,-422,0,-55,0,0,20,0,7,0,0,0,51,34,52,36⟩⟩,
    ⟨⟨2,8,3,4,1,3⟩,⟨402,-77,3,-156,0,0,0,0,26,0,0,0,17,0,17,0⟩⟩,
    ⟨⟨2,8,3,4,1,4⟩,⟨126,-442,0,0,1613,0,0,0,21,0,0,0,42,25,52,36⟩⟩,
    ⟨⟨2,8,4,4,0,0⟩,⟨0,-383,0,0,0,0,28,0,0,0,0,0,61,54,33,16⟩⟩,
    ⟨⟨2,8,4,4,0,1⟩,⟨119,-447,0,-275,0,0,0,0,64,0,0,0,121,212,52,36⟩⟩,
    ⟨⟨2,8,4,4,0,2⟩,⟨179,-447,0,-275,0,0,0,0,64,0,0,0,121,212,52,36⟩⟩,
    ⟨⟨2,8,4,4,0,3⟩,⟨137,-499,0,-224,0,0,26,0,38,0,0,0,69,70,52,36⟩⟩,
    ⟨⟨2,8,4,4,0,4⟩,⟨-22,-722,0,0,1761,0,0,0,64,0,0,0,121,212,52,36⟩⟩,
    ⟨⟨2,8,0,5,3,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,5,3,1⟩,⟨0,-38,0,0,0,0,0,0,0,0,0,0,4,0,0,0⟩⟩,
    ⟨⟨2,8,0,5,3,2⟩,⟨0,-68,0,0,0,0,0,0,0,0,0,0,10,0,0,0⟩⟩,
    ⟨⟨2,8,0,5,3,3⟩,⟨0,-66,0,0,0,0,0,0,0,0,0,0,10,0,0,0⟩⟩,
    ⟨⟨2,8,0,5,3,4⟩,⟨0,-32,0,0,0,0,0,0,0,0,0,0,3,0,0,0⟩⟩,
    ⟨⟨2,8,0,5,3,5⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,5,2,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,5,2,1⟩,⟨12,-40,0,0,0,0,0,0,0,0,0,0,6,0,0,0⟩⟩,
    ⟨⟨2,8,1,5,2,2⟩,⟨98,-92,0,0,0,0,0,0,0,0,0,0,17,0,5,0⟩⟩,
    ⟨⟨2,8,1,5,2,3⟩,⟨281,-84,0,-68,0,0,0,0,0,0,0,0,17,0,3,0⟩⟩,
    ⟨⟨2,8,1,5,2,4⟩,⟨334,-52,0,-59,0,0,0,0,0,0,0,0,8,0,0,0⟩⟩,
    ⟨⟨2,8,1,5,2,5⟩,⟨1739,-395,-67,0,0,0,0,0,0,0,0,0,52,36,38,21⟩⟩,
    ⟨⟨2,8,2,5,1,0⟩,⟨2,0,3,0,0,0,1,0,6,0,0,0,4,0,0,0⟩⟩,
    ⟨⟨2,8,2,5,1,1⟩,⟨86,-174,0,0,0,0,0,0,36,0,0,0,41,24,17,0⟩⟩,
    ⟨⟨2,8,2,5,1,2⟩,⟨112,-318,0,0,0,0,0,0,37,0,0,0,65,62,40,23⟩⟩,
    ⟨⟨2,8,2,5,1,3⟩,⟨276,-278,0,-205,0,0,0,0,63,0,0,0,54,40,42,25⟩⟩,
    ⟨⟨2,8,2,5,1,4⟩,⟨341,-189,0,-171,0,0,0,0,67,0,0,0,45,28,17,0⟩⟩,
    ⟨⟨2,8,2,5,1,5⟩,⟨0,-501,-219,0,1739,0,0,0,56,0,0,0,52,36,52,36⟩⟩,
    ⟨⟨2,8,3,5,0,0⟩,⟨141,-85,0,0,0,0,0,0,0,0,0,0,17,0,21,4⟩⟩,
    ⟨⟨2,8,3,5,0,1⟩,⟨0,-494,0,-184,0,0,0,0,90,0,0,0,121,212,52,36⟩⟩,
    ⟨⟨2,8,3,5,0,2⟩,⟨43,-567,0,-279,0,0,0,0,89,0,0,0,121,212,77,86⟩⟩,
    ⟨⟨2,8,3,5,0,3⟩,⟨144,-597,0,-284,0,0,0,0,85,0,0,0,121,212,86,105⟩⟩,
    ⟨⟨2,8,3,5,0,4⟩,⟨321,-359,0,-239,0,0,0,0,79,0,0,0,76,84,52,36⟩⟩,
    ⟨⟨2,8,3,5,0,5⟩,⟨-121,-881,0,0,1860,0,0,0,85,0,0,0,121,212,86,105⟩⟩,
    ⟨⟨2,8,0,6,2,1⟩,⟨0,-214,0,0,0,0,0,0,0,51,0,0,36,19,17,0⟩⟩,
    ⟨⟨2,8,0,6,2,2⟩,⟨0,-260,0,-60,0,0,0,0,0,73,0,0,44,27,25,8⟩⟩,
    ⟨⟨2,8,0,6,2,3⟩,⟨0,-214,-171,-52,0,0,0,0,0,0,37,0,36,19,17,0⟩⟩,
    ⟨⟨2,8,0,6,2,4⟩,⟨0,-215,0,-53,0,0,0,0,0,0,101,0,37,20,17,0⟩⟩,
    ⟨⟨2,8,0,6,2,5⟩,⟨0,-163,0,-73,0,0,0,0,0,0,46,0,26,9,17,0⟩⟩,
    ⟨⟨2,8,1,6,1,1⟩,⟨0,-316,0,0,0,0,0,0,0,9,0,0,52,36,44,27⟩⟩,
    ⟨⟨2,8,1,6,1,2⟩,⟨0,-343,0,-110,0,0,0,0,0,10,0,0,57,46,49,32⟩⟩,
    ⟨⟨2,8,1,6,1,3⟩,⟨0,-330,0,-107,0,0,0,0,0,0,29,0,54,40,46,29⟩⟩,
    ⟨⟨2,8,1,6,1,4⟩,⟨0,-270,0,-102,0,0,0,0,0,0,21,0,51,34,32,15⟩⟩,
    ⟨⟨2,8,1,6,1,5⟩,⟨3,-190,0,-91,0,0,0,0,0,0,7,0,40,23,18,1⟩⟩,
    ⟨⟨2,8,2,6,0,1⟩,⟨-234,-287,0,0,0,0,0,0,20,0,0,0,52,36,52,36⟩⟩,
    ⟨⟨2,8,2,6,0,2⟩,⟨-281,-389,0,0,0,0,0,0,37,0,0,0,77,86,52,36⟩⟩,
    ⟨⟨2,8,2,6,0,3⟩,⟨-158,-389,0,-211,0,0,0,0,72,0,0,0,77,86,52,36⟩⟩,
    ⟨⟨2,8,2,6,0,4⟩,⟨-38,-369,0,-213,0,0,0,0,69,0,0,0,73,78,52,36⟩⟩,
    ⟨⟨2,8,2,6,0,5⟩,⟨2,-227,0,-198,0,0,0,0,59,0,0,0,45,28,36,19⟩⟩,
    ⟨⟨2,8,0,7,1,2⟩,⟨0,-628,1,-121,0,0,0,0,0,219,0,0,105,162,86,105⟩⟩,
    ⟨⟨2,8,0,7,1,3⟩,⟨0,-628,0,-121,0,0,0,0,0,377,0,0,105,162,86,105⟩⟩,
    ⟨⟨2,8,0,7,1,4⟩,⟨0,-628,0,-121,0,0,0,0,0,0,346,0,105,162,86,105⟩⟩,
    ⟨⟨2,8,0,7,1,5⟩,⟨0,-628,0,-121,0,0,0,0,0,0,157,0,105,162,86,105⟩⟩,
    ⟨⟨2,8,1,7,0,2⟩,⟨1,-388,0,-116,0,0,0,0,0,365,0,0,65,62,55,42⟩⟩,
    ⟨⟨2,8,1,7,0,3⟩,⟨0,-511,0,-142,0,0,0,0,6,490,0,0,86,105,75,82⟩⟩,
    ⟨⟨2,8,1,7,0,4⟩,⟨0,-511,0,-142,0,0,0,0,6,0,449,0,86,105,75,82⟩⟩,
    ⟨⟨2,8,1,7,0,5⟩,⟨0,-511,0,-142,0,0,0,0,6,0,219,0,86,105,75,82⟩⟩,
    ⟨⟨2,8,0,8,0,3⟩,⟨0,-421,0,-87,0,0,0,0,0,1274,0,0,71,74,52,36⟩⟩,
    ⟨⟨2,8,0,8,0,4⟩,⟨0,-515,0,-102,0,0,0,0,0,2355,0,0,86,105,67,66⟩⟩,
    ⟨⟨2,8,0,8,0,5⟩,⟨0,-421,0,-87,0,0,0,0,0,0,1281,0,71,74,52,36⟩⟩,
    ⟨⟨3,9,0,5,4,0⟩,⟨0,106,-1739,0,0,0,0,5,0,0,0,0,0,0,0,0⟩⟩ ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma cover340 : table340.map Row.y = types spec340 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma check340 : test spec340 weights340 table340 = true := by
  rw [test,Bool.and_eq_true]
  constructor
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 8
  · decide +kernel
  apply checkStrip 9
  · decide +kernel
  apply checkStrip 9
  · decide +kernel
  apply checkStrip 10
  · decide +kernel
  apply checkStrip 11
  · decide +kernel
  apply checkStrip 11
  · decide +kernel
  apply checkStrip 13
  · decide +kernel
  apply checkStrip 14
  · decide +kernel
  apply checkStrip 16
  · decide +kernel
  apply checkStrip 20
  · decide +kernel
  apply checkStrip 26
  · decide +kernel
  decide +kernel

def spec400 : Spec := ⟨4,2,1,1,1,2,0⟩

def weights400 : Global := ⟨-11959,18992,-11910,-5984,919,-2107,0,-1748,0,258,6⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
def table400 : List Row :=
  [ ⟨⟨0,9,0,8,1,0⟩,⟨0,-1776,1,0,0,0,0,212,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨0,9,0,8,1,1⟩,⟨0,-2181,0,1320,0,0,0,0,69,0,0,0,6,0,19,14⟩⟩,
    ⟨⟨0,9,0,8,1,2⟩,⟨0,-2465,0,1604,0,0,0,0,69,0,0,0,6,0,19,14⟩⟩,
    ⟨⟨0,9,0,7,2,0⟩,⟨0,-1955,0,0,0,0,0,212,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨0,9,0,7,2,1⟩,⟨0,-2353,0,1530,0,0,0,0,65,0,0,0,0,0,19,14⟩⟩,
    ⟨⟨0,9,0,7,2,2⟩,⟨0,-2623,-81,1688,0,0,0,0,70,0,26,0,19,14,29,34⟩⟩,
    ⟨⟨0,9,0,6,3,0⟩,⟨0,-2292,0,0,0,0,0,146,44,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨0,9,0,6,3,1⟩,⟨0,-2562,-107,1747,0,0,0,0,62,0,0,0,0,0,19,14⟩⟩,
    ⟨⟨0,9,0,6,3,2⟩,⟨0,-2895,-200,1876,0,0,0,0,70,0,0,0,33,45,43,76⟩⟩,
    ⟨⟨0,9,0,5,4,0⟩,⟨0,-2706,-55,0,0,0,0,154,56,0,0,0,1,0,19,14⟩⟩,
    ⟨⟨0,9,0,5,4,1⟩,⟨0,-2949,-242,1252,0,0,9,0,62,0,0,0,31,39,43,76⟩⟩,
    ⟨⟨0,9,0,5,4,2⟩,⟨0,-2917,-229,1247,0,0,5,0,70,0,0,0,31,39,39,63⟩⟩,
    ⟨⟨0,9,0,4,5,0⟩,⟨0,-4528,-2085,0,0,0,244,0,62,0,0,921,20,16,31,39⟩⟩,
    ⟨⟨1,4,0,0,4,1⟩,⟨0,0,1113,0,0,-186,0,672,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,1,0,3,0⟩,⟨2486,0,2743,0,0,0,0,320,66,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,1,0,3,1⟩,⟨620,0,1092,0,0,0,0,696,10,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,2,0,2,0⟩,⟨2636,0,2780,0,0,0,0,308,64,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,2,0,2,1⟩,⟨770,0,1145,0,0,0,0,685,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,3,0,1,0⟩,⟨2787,0,2819,0,0,0,0,295,33,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,3,0,1,1⟩,⟨921,0,1121,0,0,0,0,691,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,0,0,5,1⟩,⟨0,0,1013,0,0,-534,0,694,9,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,0⟩,⟨2373,0,2827,0,-14,0,0,208,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,1⟩,⟨514,0,1095,0,0,-56,0,669,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,0⟩,⟨2523,0,2816,0,0,0,0,208,22,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,1⟩,⟨657,0,1087,0,0,0,0,687,5,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,0⟩,⟨2673,0,2852,0,0,0,0,196,6,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,1⟩,⟨808,0,1102,0,0,0,0,685,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,0⟩,⟨2776,0,2750,0,0,0,0,148,45,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,1⟩,⟨889,0,1014,0,0,0,0,670,32,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,0,0,6,1⟩,⟨0,0,953,0,0,-777,0,700,17,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,0⟩,⟨2260,0,2781,0,-185,0,0,129,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,1⟩,⟨394,0,1072,0,0,-260,0,655,3,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,0⟩,⟨2410,0,2793,0,-32,0,0,123,10,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,1⟩,⟨546,0,1092,0,0,0,0,659,2,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,0⟩,⟨2560,0,2846,0,-20,0,0,107,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,1⟩,⟨694,0,1112,0,0,0,0,664,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,0⟩,⟨2894,0,2821,0,-118,0,0,17,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,1⟩,⟨847,0,1060,0,0,255,0,630,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,0⟩,⟨2722,0,2694,0,52,0,0,77,17,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,1⟩,⟨856,0,823,0,0,81,0,642,57,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,0,0,7,1⟩,⟨0,0,936,0,0,-790,0,681,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,0⟩,⟨1959,0,2732,0,0,0,0,57,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,1⟩,⟨281,0,972,0,0,-408,0,679,12,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,0⟩,⟨2297,0,2771,0,-47,0,0,52,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,1⟩,⟨431,0,1073,0,0,-39,0,643,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,0⟩,⟨2466,0,2903,0,-39,0,0,1,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,1⟩,⟨581,0,1064,0,0,-26,0,662,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,0⟩,⟨2600,0,2831,0,59,0,0,3,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,1⟩,⟨734,0,1037,0,0,282,0,629,2,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,0⟩,⟨2680,0,0,0,95,0,0,0,686,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,1⟩,⟨813,0,1,0,0,144,0,632,261,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,0⟩,⟨2689,0,2755,0,85,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,1⟩,⟨825,0,759,0,0,316,0,624,46,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,7,0,0,0⟩,⟨2700,0,0,0,74,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,0⟩,⟨0,-2846,-179,0,0,0,0,0,0,0,0,2438,19,14,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,0⟩,⟨-416,-2846,-246,0,0,0,0,0,61,0,0,2413,19,14,0,0⟩⟩,
    ⟨⟨2,8,2,3,3,0⟩,⟨-317,-2878,-60,0,0,0,0,2,14,0,0,2705,31,39,6,0⟩⟩,
    ⟨⟨2,8,3,3,2,0⟩,⟨-192,-2990,-123,0,0,0,0,38,27,0,0,2717,31,39,19,14⟩⟩,
    ⟨⟨2,8,4,3,1,0⟩,⟨-3157,-5460,-2525,0,0,0,345,0,0,0,0,2696,31,39,19,14⟩⟩,
    ⟨⟨2,8,5,3,0,0⟩,⟨0,-3174,0,0,0,0,14,0,1,0,0,3305,0,0,19,14⟩⟩,
    ⟨⟨2,8,0,4,4,0⟩,⟨0,-2890,-179,0,0,0,0,38,0,0,0,0,27,30,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,1⟩,⟨0,-2913,-178,468,0,0,0,37,0,0,0,0,31,39,6,0⟩⟩,
    ⟨⟨2,8,0,4,4,2⟩,⟨0,-2384,-154,0,0,0,0,26,0,0,0,0,19,14,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,0⟩,⟨-439,-2907,-96,0,0,0,0,0,24,0,0,0,31,39,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,1⟩,⟨-459,-2947,-99,479,0,0,0,0,25,0,0,0,38,60,6,0⟩⟩,
    ⟨⟨2,8,1,4,3,2⟩,⟨-366,-2462,0,70,0,0,0,0,0,0,0,0,19,14,6,0⟩⟩,
    ⟨⟨2,8,2,4,2,0⟩,⟨-354,-2948,-11,0,0,0,0,2,0,0,0,0,43,76,17,11⟩⟩,
    ⟨⟨2,8,2,4,2,1⟩,⟨-354,-2952,-12,442,0,0,0,2,0,0,0,0,43,76,19,14⟩⟩,
    ⟨⟨2,8,2,4,2,2⟩,⟨-278,-2376,0,0,0,0,0,2,0,0,0,0,19,14,0,0⟩⟩,
    ⟨⟨2,8,3,4,1,0⟩,⟨-193,-2984,155,0,0,0,0,1,6,0,0,0,31,39,19,14⟩⟩,
    ⟨⟨2,8,3,4,1,1⟩,⟨-229,-3022,5,514,0,0,0,0,20,1,0,0,43,76,19,14⟩⟩,
    ⟨⟨2,8,3,4,1,2⟩,⟨-192,-2480,19,47,0,0,0,0,20,0,0,0,31,39,6,0⟩⟩,
    ⟨⟨2,8,4,4,0,0⟩,⟨-52,-3106,0,0,0,0,0,0,15,0,0,0,31,39,31,39⟩⟩,
    ⟨⟨2,8,4,4,0,1⟩,⟨-105,-3136,0,506,0,0,0,0,21,0,0,0,43,76,31,39⟩⟩,
    ⟨⟨2,8,4,4,0,2⟩,⟨-43,-2551,0,70,0,0,0,0,21,0,0,0,19,14,6,0⟩⟩,
    ⟨⟨2,8,0,5,3,0⟩,⟨0,-2438,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,5,3,1⟩,⟨0,-2737,-103,1598,0,0,0,0,0,0,0,0,19,14,6,0⟩⟩,
    ⟨⟨2,8,0,5,3,2⟩,⟨0,-2988,-224,1738,0,0,0,54,0,0,0,0,43,76,19,14⟩⟩,
    ⟨⟨2,8,1,5,2,0⟩,⟨0,-2438,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,5,2,1⟩,⟨0,-2815,-4,1680,0,0,0,0,1,0,0,0,19,14,6,0⟩⟩,
    ⟨⟨2,8,1,5,2,2⟩,⟨-446,-2929,-103,1728,0,0,0,0,25,0,0,0,33,45,10,4⟩⟩,
    ⟨⟨2,8,2,5,1,0⟩,⟨0,-2439,0,0,0,0,0,2,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,5,1,1⟩,⟨-78,-2776,0,1699,0,0,0,0,5,0,2,0,6,0,6,0⟩⟩,
    ⟨⟨2,8,2,5,1,2⟩,⟨-352,-2952,-59,1703,0,0,0,0,26,0,0,0,43,76,19,14⟩⟩,
    ⟨⟨2,8,3,5,0,0⟩,⟨0,-2438,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,3,5,0,1⟩,⟨-154,-2724,0,1648,0,0,0,0,15,0,0,0,6,0,6,0⟩⟩,
    ⟨⟨2,8,3,5,0,2⟩,⟨-229,-2988,0,1738,0,0,0,0,29,0,0,0,43,76,19,14⟩⟩,
    ⟨⟨2,8,0,6,2,0⟩,⟨0,-2089,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,6,2,1⟩,⟨0,-2409,0,1271,0,0,0,0,0,0,34,0,19,14,6,0⟩⟩,
    ⟨⟨2,8,0,6,2,2⟩,⟨0,-2607,0,1469,0,0,0,0,0,0,34,0,19,14,6,0⟩⟩,
    ⟨⟨2,8,1,6,1,0⟩,⟨0,-2089,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,6,1,1⟩,⟨0,-2429,0,1302,0,0,0,0,0,0,0,0,17,11,5,0⟩⟩,
    ⟨⟨2,8,1,6,1,2⟩,⟨0,-2644,0,1515,0,0,0,0,0,0,0,0,17,11,6,0⟩⟩,
    ⟨⟨2,8,2,6,0,0⟩,⟨0,-2089,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,6,0,1⟩,⟨0,-1081,0,0,0,0,0,0,5,0,2257,0,6,0,6,0⟩⟩,
    ⟨⟨2,8,2,6,0,2⟩,⟨2,-2593,0,1513,0,0,0,0,5,0,70,0,6,0,6,0⟩⟩,
    ⟨⟨2,8,0,7,1,0⟩,⟨0,-1854,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,7,1,1⟩,⟨0,-2190,0,1052,0,0,0,0,0,0,0,0,19,14,6,0⟩⟩,
    ⟨⟨2,8,0,7,1,2⟩,⟨0,-2399,0,1261,0,0,0,0,0,0,34,0,19,14,6,0⟩⟩,
    ⟨⟨2,8,1,7,0,0⟩,⟨0,-1854,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,7,0,1⟩,⟨0,-2189,0,1063,0,0,0,0,0,0,0,0,17,11,5,0⟩⟩,
    ⟨⟨2,8,1,7,0,2⟩,⟨0,-1127,0,0,0,0,0,0,0,0,2158,0,17,11,5,0⟩⟩,
    ⟨⟨2,8,0,8,0,0⟩,⟨0,-1690,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,8,0,1⟩,⟨0,-2033,0,895,0,0,0,0,0,0,0,0,19,14,6,0⟩⟩,
    ⟨⟨2,8,0,8,0,2⟩,⟨0,-2289,0,1150,0,0,0,0,0,0,0,0,19,14,6,0⟩⟩,
    ⟨⟨3,9,0,8,1,0⟩,⟨0,-2774,0,0,0,0,0,37,117,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,1,2,5,2⟩,⟨-848,-5095,-387,0,-234,0,0,1425,98,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,2,2,4,2⟩,⟨-848,-4981,-236,0,0,0,0,1349,60,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,3,2,3,2⟩,⟨-596,-5095,-343,0,-16,0,0,1402,87,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,4,2,2,2⟩,⟨-672,-5095,0,0,291,0,0,1224,120,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,5,2,1,2⟩,⟨-584,-4881,1,0,436,0,0,0,689,0,0,0,0,0,0,0⟩⟩ ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma cover400 : table400.map Row.y = types spec400 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma check400 : test spec400 weights400 table400 = true := by
  rw [test,Bool.and_eq_true]
  constructor
  · decide +kernel
  apply checkStrip 14
  · decide +kernel
  apply checkStrip 16
  · decide +kernel
  apply checkStrip 19
  · decide +kernel
  apply checkStrip 25
  · decide +kernel
  decide +kernel

def spec410 : Spec := ⟨4,2,0,1,2,2,0⟩

def weights410 : Global := ⟨-206765,315468,-235610,0,127433,-11042,0,-16032,0,0,750⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
def table410 : List Row :=
  [ ⟨⟨0,9,0,7,2,0⟩,⟨0,-71323,0,0,0,0,0,1158,2452,0,17180,0,3751,4503,3751,4503⟩⟩,
    ⟨⟨0,9,0,7,2,1⟩,⟨0,-60819,-21389,7720,0,0,0,0,2452,0,0,0,2251,1502,2251,1502⟩⟩,
    ⟨⟨0,9,0,7,2,2⟩,⟨0,-81826,-11744,10721,0,0,0,0,2452,0,0,0,5252,9008,5252,9008⟩⟩,
    ⟨⟨0,9,0,6,3,0⟩,⟨0,-71323,-7114,0,0,0,0,2936,2452,0,0,0,3751,4503,3751,4503⟩⟩,
    ⟨⟨0,9,0,6,3,1⟩,⟨0,-73336,-6156,9508,0,0,0,0,2452,0,0,0,4039,5367,4039,5367⟩⟩,
    ⟨⟨0,9,0,6,3,2⟩,⟨0,-73549,-7876,9539,0,0,0,0,2452,0,0,0,4069,5457,4069,5457⟩⟩,
    ⟨⟨0,9,0,5,4,0⟩,⟨0,-84707,-21865,0,0,0,1912,2879,2066,0,0,0,3751,4503,3826,4728⟩⟩,
    ⟨⟨0,9,0,5,4,1⟩,⟨0,-82990,-12200,8572,0,0,475,0,1754,0,0,0,4943,8079,5252,9008⟩⟩,
    ⟨⟨0,9,0,5,4,2⟩,⟨0,-81394,-18110,7461,0,0,1439,0,2291,0,0,0,3751,4503,3751,4503⟩⟩,
    ⟨⟨0,9,0,4,5,0⟩,⟨0,-87318,-24238,0,0,0,2285,0,1969,0,0,6155,3751,4503,3751,4503⟩⟩,
    ⟨⟨1,4,0,0,4,0⟩,⟨0,0,48750,0,0,0,0,6959,886,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,0,0,4,1⟩,⟨0,0,45472,0,0,0,0,9197,957,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,1,0,3,0⟩,⟨51012,0,53053,0,0,0,0,5066,1178,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,1,0,3,1⟩,⟨45543,0,50024,0,0,0,0,7181,1126,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,2,0,2,0⟩,⟨55917,0,59986,0,0,0,0,1857,155,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,2,0,2,1⟩,⟨50446,0,53972,0,0,0,0,5464,1595,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,3,0,1,0⟩,⟨60819,0,56571,0,0,0,0,2816,363,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,3,0,1,1⟩,⟨55350,0,53537,0,0,0,0,4931,312,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,0,0,5,0⟩,⟨0,0,44324,0,0,0,0,6790,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,0,0,5,1⟩,⟨0,0,41190,0,0,-6724,0,8958,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,0⟩,⟨43309,0,47150,0,0,0,0,5636,1031,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,1⟩,⟨37840,0,50154,0,0,-1220,0,4734,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,0⟩,⟨48212,0,52213,0,0,0,0,3363,944,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,1⟩,⟨42743,0,52021,0,0,0,0,4060,220,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,0⟩,⟨53116,0,54820,0,0,0,0,1815,113,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,1⟩,⟨47646,0,52605,0,0,0,0,3522,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,0⟩,⟨55909,0,48203,0,0,0,0,410,1921,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,1⟩,⟨50108,0,45231,0,0,0,0,2163,1840,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,0,0,6,0⟩,⟨0,0,38107,0,0,0,0,7519,11,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,0,0,6,1⟩,⟨0,0,34994,0,0,-13843,0,9675,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,0⟩,⟨35606,0,48202,0,0,0,0,2731,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,1⟩,⟨30136,0,45881,0,0,-11572,0,4490,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,0⟩,⟨40509,0,50738,0,0,0,0,1722,342,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,1⟩,⟨35418,0,48397,0,0,-8098,0,3492,204,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,0⟩,⟨45660,0,53272,0,0,0,0,713,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,1⟩,⟨39943,0,50329,0,0,-5781,0,2784,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,0⟩,⟨50318,0,49568,0,0,0,0,262,113,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,1⟩,⟨44846,0,47028,0,0,2458,0,1698,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,0⟩,⟨50431,0,45208,0,0,0,0,224,555,56,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,1⟩,⟨44846,0,41592,0,0,0,0,2140,706,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,0,0,7,0⟩,⟨0,0,31925,0,0,0,0,8230,181,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,0,0,7,1⟩,⟨0,0,28929,0,0,-11702,0,10328,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,0⟩,⟨27902,0,36772,0,0,0,0,6065,25,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,1⟩,⟨22433,0,33687,0,0,-10431,0,8207,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,0⟩,⟨32807,0,45639,0,0,0,0,1891,106,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,1⟩,⟨27337,0,43821,0,0,-6764,0,3400,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,0⟩,⟨37711,0,48222,0,0,0,0,858,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,1⟩,⟨32241,0,44778,0,0,-6400,0,3180,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,0⟩,⟨42615,0,47745,0,0,0,0,161,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,1⟩,⟨37181,0,44409,0,0,1755,0,1882,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,0⟩,⟨45067,0,2,0,0,0,0,0,11266,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,1⟩,⟨39597,0,3,0,0,6319,0,1759,10095,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,0⟩,⟨45067,0,45066,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,1⟩,⟨39597,0,37839,0,0,0,0,1840,1095,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,7,0,0,0⟩,⟨45066,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,0⟩,⟨0,-59158,-10457,0,0,0,0,1136,0,0,0,18210,2251,1502,590,0⟩⟩,
    ⟨⟨2,8,1,3,4,0⟩,⟨-13502,-59158,-12627,0,0,0,0,0,2468,0,0,21687,2251,1502,590,0⟩⟩,
    ⟨⟨2,8,2,3,3,0⟩,⟨-15630,-65321,-7197,0,0,0,0,845,1377,0,0,30496,3751,4503,750,0⟩⟩,
    ⟨⟨2,8,3,3,2,0⟩,⟨-11567,-70144,-951,0,0,0,0,2829,247,0,0,44679,3751,4503,2251,1502⟩⟩,
    ⟨⟨2,8,4,3,1,0⟩,⟨-26637,-87444,3,0,0,0,2219,0,0,0,0,51574,3751,4503,2251,1502⟩⟩,
    ⟨⟨2,8,5,3,0,0⟩,⟨0,-62419,0,0,0,0,138,0,0,0,0,65476,2251,1502,750,0⟩⟩,
    ⟨⟨2,8,0,4,4,0⟩,⟨0,-68632,-11070,0,0,0,0,3607,0,359,0,0,3581,4162,2081,1331⟩⟩,
    ⟨⟨2,8,0,4,4,1⟩,⟨0,-69822,-11240,2144,0,0,0,3607,0,0,0,0,3751,4503,2251,1502⟩⟩,
    ⟨⟨2,8,0,4,4,2⟩,⟨0,-67071,-10847,1751,0,0,0,3607,0,0,0,0,3358,3716,1858,1108⟩⟩,
    ⟨⟨2,8,1,4,3,0⟩,⟨-18909,-69021,-11126,0,0,0,0,2238,1623,0,0,0,3637,4274,2136,1386⟩⟩,
    ⟨⟨2,8,1,4,3,1⟩,⟨-19034,-69459,-6630,2092,0,0,0,1091,484,0,0,0,3699,4398,2199,1449⟩⟩,
    ⟨⟨2,8,1,4,3,2⟩,⟨-18569,-67001,-6153,1614,0,0,0,1091,484,0,0,0,3443,3886,1722,972⟩⟩,
    ⟨⟨2,8,2,4,2,0⟩,⟨-20093,-75735,-7977,0,0,0,0,1451,1623,0,0,0,5239,8967,2238,1488⟩⟩,
    ⟨⟨2,8,2,4,2,1⟩,⟨-19557,-75824,-6649,3416,0,0,0,192,1613,574,0,0,5252,9008,2251,1502⟩⟩,
    ⟨⟨2,8,2,4,2,2⟩,⟨-19044,-74628,-6477,3245,0,0,0,192,1613,0,0,0,5081,8493,2080,1330⟩⟩,
    ⟨⟨2,8,3,4,1,0⟩,⟨-16068,-75824,-4745,0,0,0,0,643,1623,0,0,0,5252,9008,2251,1502⟩⟩,
    ⟨⟨2,8,3,4,1,1⟩,⟨-15425,-75824,-3549,2144,0,0,0,0,1623,1198,0,0,5252,9008,2251,1502⟩⟩,
    ⟨⟨2,8,3,4,1,2⟩,⟨-14195,-74184,-2109,2144,0,0,0,0,1383,0,0,0,4842,7776,2251,1502⟩⟩,
    ⟨⟨2,8,4,4,0,0⟩,⟨-11486,-81704,0,0,0,0,0,0,1009,0,0,0,5252,9008,3751,4503⟩⟩,
    ⟨⟨2,8,4,4,0,1⟩,⟨-11294,-81704,0,2551,0,0,0,0,1009,1821,0,0,5252,9008,3751,4503⟩⟩,
    ⟨⟨2,8,4,4,0,2⟩,⟨-10906,-76001,0,1051,0,0,0,0,1695,0,0,0,5122,8616,2251,1502⟩⟩,
    ⟨⟨2,8,0,5,3,0⟩,⟨0,-63360,-9733,0,0,0,0,3122,0,843,0,0,2764,2528,1712,962⟩⟩,
    ⟨⟨2,8,0,5,3,1⟩,⟨0,-65911,-3852,5521,0,0,0,0,0,7213,0,0,3129,3258,2076,1326⟩⟩,
    ⟨⟨2,8,0,5,3,2⟩,⟨0,-67134,-10336,5695,0,0,0,3155,0,0,0,0,3303,3606,2251,1502⟩⟩,
    ⟨⟨2,8,1,5,2,0⟩,⟨-15044,-66894,-1214,0,0,0,0,0,1383,0,1601,0,3310,3620,1970,1220⟩⟩,
    ⟨⟨2,8,1,5,2,1⟩,⟨-17131,-64650,-4920,4405,0,0,0,0,777,336,0,0,2917,2834,2085,1335⟩⟩,
    ⟨⟨2,8,1,5,2,2⟩,⟨-17175,-64803,-4953,4427,0,0,0,0,782,0,0,0,2939,2878,2107,1357⟩⟩,
    ⟨⟨2,8,2,5,1,0⟩,⟨-15981,-67902,-4472,0,0,0,0,0,2772,0,0,0,3667,4334,2251,1502⟩⟩,
    ⟨⟨2,8,2,5,1,1⟩,⟨-16175,-70509,-9415,6935,0,0,0,0,3189,767,0,0,4189,5817,2251,1502⟩⟩,
    ⟨⟨2,8,2,5,1,2⟩,⟨-18021,-73586,-10400,6935,0,0,0,0,3681,0,0,0,4804,7662,2251,1502⟩⟩,
    ⟨⟨2,8,3,5,0,0⟩,⟨-11040,-68246,0,0,0,0,0,0,2886,0,0,0,3488,3976,2251,1502⟩⟩,
    ⟨⟨2,8,3,5,0,1⟩,⟨-13474,-72698,0,5385,0,0,0,0,3554,1198,0,0,4601,7053,2251,1502⟩⟩,
    ⟨⟨2,8,3,5,0,2⟩,⟨-15425,-75301,0,5385,0,0,0,0,3945,0,0,0,5252,9008,2251,1502⟩⟩,
    ⟨⟨2,8,0,6,2,0⟩,⟨0,-65385,0,0,0,0,0,268,0,0,5854,0,3053,3106,2001,1251⟩⟩,
    ⟨⟨2,8,0,6,2,1⟩,⟨0,-67134,-4027,5695,0,0,0,0,0,2778,0,0,3303,3606,2251,1502⟩⟩,
    ⟨⟨2,8,0,6,2,2⟩,⟨0,-69452,-4689,6026,0,0,0,0,0,0,0,0,3634,4268,2582,2164⟩⟩,
    ⟨⟨2,8,1,6,1,0⟩,⟨0,-68982,0,0,0,0,0,0,1510,860,5159,0,3645,4290,2219,1469⟩⟩,
    ⟨⟨2,8,1,6,1,1⟩,⟨-15943,-65809,0,4571,0,0,0,0,818,0,1723,0,3082,3164,2251,1502⟩⟩,
    ⟨⟨2,8,1,6,1,2⟩,⟨-10123,-68062,0,5244,0,0,0,0,1283,0,2032,0,3477,3954,2251,1502⟩⟩,
    ⟨⟨2,8,2,6,0,0⟩,⟨-26253,-57818,0,0,0,0,0,0,2839,0,0,0,2251,1502,750,0⟩⟩,
    ⟨⟨2,8,2,6,0,1⟩,⟨0,-44882,0,0,0,0,0,0,1339,0,35373,0,750,0,750,0⟩⟩,
    ⟨⟨2,8,2,6,0,2⟩,⟨-17178,-72181,0,6935,0,0,0,0,3456,0,0,0,4523,6819,2251,1502⟩⟩,
    ⟨⟨2,8,0,7,1,0⟩,⟨0,-70270,0,0,0,0,0,268,0,0,9183,0,3751,4503,2699,2398⟩⟩,
    ⟨⟨2,8,0,7,1,1⟩,⟨0,-59767,0,4643,0,0,0,0,0,0,20788,0,2251,1502,1198,448⟩⟩,
    ⟨⟨2,8,0,7,1,2⟩,⟨0,-78982,0,7196,0,0,0,0,0,0,2343,0,5252,9008,3751,4503⟩⟩,
    ⟨⟨2,8,1,7,0,0⟩,⟨0,-60274,0,0,0,0,0,0,324,22034,0,0,2251,1502,1705,955⟩⟩,
    ⟨⟨2,8,1,7,0,1⟩,⟨0,-59920,0,3807,0,0,0,0,796,0,24013,0,2251,1502,1351,601⟩⟩,
    ⟨⟨2,8,1,7,0,2⟩,⟨0,-48909,0,0,0,0,0,0,196,0,31226,0,750,0,750,0⟩⟩,
    ⟨⟨2,8,0,8,0,0⟩,⟨0,-67134,0,0,0,0,0,0,0,19462,0,0,3303,3606,2251,1502⟩⟩,
    ⟨⟨2,8,0,8,0,1⟩,⟨0,-70270,0,6143,0,0,0,0,0,33712,0,0,3751,4503,2699,2398⟩⟩,
    ⟨⟨2,8,0,8,0,2⟩,⟨0,-67134,0,5695,0,0,0,0,0,0,22157,0,3303,3606,2251,1502⟩⟩,
    ⟨⟨4,8,0,2,6,2⟩,⟨0,-57294,-10811,0,0,0,0,22315,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,1,2,5,2⟩,⟨-24244,-55448,-7565,0,0,0,0,20692,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,2,2,4,2⟩,⟨-17343,-57256,-4318,0,0,0,0,19069,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,3,2,3,2⟩,⟨-33144,-72961,-18789,0,0,0,2215,17446,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,4,2,2,2⟩,⟨-43234,-84019,2,0,0,0,3795,1976,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,5,2,1,2⟩,⟨-4630,-67836,0,0,0,0,0,0,8579,0,0,0,0,0,0,0⟩⟩ ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma cover410 : table410.map Row.y = types spec410 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma check410 : test spec410 weights410 table410 = true := by
  rw [test,Bool.and_eq_true]
  constructor
  · decide +kernel
  apply checkStrip 14
  · decide +kernel
  apply checkStrip 16
  · decide +kernel
  apply checkStrip 19
  · decide +kernel
  apply checkStrip 25
  · decide +kernel
  decide +kernel

def spec420 : Spec := ⟨4,3,1,2,2,3,0⟩

def weights420 : Global := ⟨-4476,7548,-3765,-1504,-2786,-2830,0,-616,0,228,1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
def table420 : List Row :=
  [ ⟨⟨0,9,0,7,2,0⟩,⟨0,-845,0,0,0,0,0,233,21,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨0,9,0,7,2,1⟩,⟨0,-949,0,1044,0,0,0,0,15,0,0,0,0,0,1,0⟩⟩,
    ⟨⟨0,9,0,7,2,2⟩,⟨0,-1080,-86,1169,0,0,0,0,15,0,0,0,1,0,3,2⟩⟩,
    ⟨⟨0,9,0,7,2,3⟩,⟨0,-1103,-80,1173,0,0,0,0,15,0,0,0,5,6,7,12⟩⟩,
    ⟨⟨0,9,0,6,3,0⟩,⟨0,-974,0,0,0,0,0,233,21,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨0,9,0,6,3,1⟩,⟨0,-985,-60,1101,0,0,0,0,10,0,0,0,0,0,3,2⟩⟩,
    ⟨⟨0,9,0,6,3,2⟩,⟨0,-1103,-80,1173,0,0,0,0,15,0,0,0,5,6,7,12⟩⟩,
    ⟨⟨0,9,0,6,3,3⟩,⟨0,-952,-68,1041,0,0,0,0,15,0,0,0,1,0,3,2⟩⟩,
    ⟨⟨0,9,0,5,4,0⟩,⟨0,-1312,-423,0,0,0,30,322,21,0,0,0,5,6,5,6⟩⟩,
    ⟨⟨0,9,0,5,4,1⟩,⟨0,-1095,-76,1148,0,0,0,0,15,0,0,0,4,4,6,9⟩⟩,
    ⟨⟨0,9,0,5,4,2⟩,⟨0,-1103,-80,1150,0,0,0,0,15,0,0,0,5,6,7,12⟩⟩,
    ⟨⟨0,9,0,5,4,3⟩,⟨0,-641,-68,701,0,0,0,0,15,0,0,0,3,2,1,0⟩⟩,
    ⟨⟨0,9,0,4,5,0⟩,⟨0,-2263,-1393,0,0,0,166,81,9,0,0,0,5,6,5,6⟩⟩,
    ⟨⟨0,9,0,3,6,0⟩,⟨0,-2085,-1206,0,0,0,142,2,13,0,0,617,3,2,5,6⟩⟩,
    ⟨⟨1,4,0,0,4,1⟩,⟨0,0,-49,0,0,-109,0,62,8,0,2,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,1,0,3,0⟩,⟨1023,0,917,0,0,0,0,197,43,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,1,0,3,1⟩,⟨-131,0,9,0,0,0,0,29,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,2,0,2,0⟩,⟨1055,0,987,0,0,0,0,179,23,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,2,0,2,1⟩,⟨-72,0,18,0,0,0,0,32,0,0,3,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,3,0,1,0⟩,⟨1087,0,1016,0,0,0,0,171,6,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,0,0,5,1⟩,⟨0,0,-101,0,0,-151,0,82,16,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,0⟩,⟨1001,0,906,0,0,0,0,152,39,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,1⟩,⟨-163,0,-39,0,0,-59,0,51,5,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,0⟩,⟨1033,0,989,0,0,0,0,131,12,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,1⟩,⟨-118,0,1,0,0,0,0,33,1,0,2,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,0⟩,⟨1065,0,1060,0,-21,0,0,113,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,1⟩,⟨-92,0,2,0,0,0,0,36,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,0⟩,⟨1191,0,1092,0,-102,0,0,74,0,36,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,0,0,6,1⟩,⟨0,0,-97,0,0,-151,0,77,12,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,0⟩,⟨979,0,957,0,0,0,0,92,4,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,1⟩,⟨-185,0,-67,0,0,-90,0,61,9,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,0⟩,⟨1011,0,955,0,0,0,0,92,20,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,1⟩,⟨-153,0,-29,0,0,-19,0,41,4,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,0⟩,⟨1043,0,1023,0,-26,0,0,75,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,1⟩,⟨-121,0,0,0,0,41,0,26,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,0⟩,⟨1089,0,1008,0,0,0,0,51,5,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,1⟩,⟨-89,0,51,0,0,0,0,23,1,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,0⟩,⟨1077,0,980,0,10,0,0,55,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,0,0,7,1⟩,⟨0,0,-86,0,0,-144,0,69,5,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,0⟩,⟨957,0,946,0,-145,0,0,94,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,1⟩,⟨-204,0,-70,0,0,-90,0,60,7,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,0⟩,⟨991,0,1134,0,-119,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,1⟩,⟨-173,0,-42,0,0,-35,0,45,5,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,0⟩,⟨1022,0,1132,0,-64,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,1⟩,⟨-142,0,-6,0,0,32,0,27,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,0⟩,⟨1053,0,1088,0,-9,0,0,6,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,1⟩,⟨-111,0,-9,0,0,61,0,23,1,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,0⟩,⟨1073,0,3,0,17,0,0,0,270,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,1⟩,⟨-86,0,0,0,0,0,0,15,22,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,0⟩,⟨1072,0,1084,0,15,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,7,0,0,0⟩,⟨1074,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,0⟩,⟨0,-1098,-3,0,0,0,0,2,0,2,0,471,3,2,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,0⟩,⟨-20,-1098,-1,0,0,0,0,0,1,3,0,457,3,2,0,0⟩⟩,
    ⟨⟨2,8,2,3,3,0⟩,⟨-26,-1101,0,0,0,0,0,0,0,0,0,447,4,4,1,0⟩⟩,
    ⟨⟨2,8,3,3,2,0⟩,⟨2,-1135,-2,0,0,0,0,0,0,0,0,425,5,6,3,2⟩⟩,
    ⟨⟨2,8,4,3,1,0⟩,⟨-1642,-2455,-1471,0,0,0,186,0,0,0,0,324,5,6,3,2⟩⟩,
    ⟨⟨2,8,5,3,0,0⟩,⟨0,-1193,0,0,0,0,8,0,0,0,0,681,1,0,1,0⟩⟩,
    ⟨⟨2,8,0,4,4,0⟩,⟨0,-1089,0,0,0,0,0,140,0,0,0,0,1,0,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,1⟩,⟨0,-1107,0,1046,0,0,0,0,0,0,0,0,5,6,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,2⟩,⟨0,-952,0,898,0,0,0,0,3,0,0,0,3,2,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,3⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,0⟩,⟨-12,-1098,0,0,0,0,0,150,0,0,1,0,3,2,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,1⟩,⟨-13,-1098,0,1046,0,0,0,0,0,0,0,0,3,2,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,2⟩,⟨7,-956,2,901,0,0,0,0,0,0,0,0,3,2,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,3⟩,⟨0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,4,2,0⟩,⟨-34,-1111,1,0,0,0,0,160,0,0,0,0,7,12,1,0⟩⟩,
    ⟨⟨2,8,2,4,2,1⟩,⟨-7,-1111,3,1043,0,0,0,0,0,2,0,0,7,12,1,0⟩⟩,
    ⟨⟨2,8,2,4,2,2⟩,⟨36,-1001,0,937,0,0,1,0,0,0,0,0,5,6,0,0⟩⟩,
    ⟨⟨2,8,2,4,2,3⟩,⟨6,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,3,4,1,0⟩,⟨0,-1112,279,0,0,0,1,32,23,0,0,0,1,0,1,0⟩⟩,
    ⟨⟨2,8,3,4,1,1⟩,⟨3,-1135,8,1059,0,0,0,0,0,6,0,0,9,20,3,2⟩⟩,
    ⟨⟨2,8,3,4,1,2⟩,⟨73,-1084,0,1016,0,0,1,0,0,0,0,0,7,12,0,0⟩⟩,
    ⟨⟨2,8,3,4,1,3⟩,⟨84,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,4,4,0,0⟩,⟨2,-1017,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,4,4,0,1⟩,⟨29,-1164,0,1088,0,0,0,0,0,0,0,0,7,12,5,6⟩⟩,
    ⟨⟨2,8,4,4,0,2⟩,⟨111,-1166,0,1086,0,0,2,0,0,93,0,0,5,6,3,2⟩⟩,
    ⟨⟨2,8,4,4,0,3⟩,⟨89,-87,0,0,0,0,5,0,0,0,0,0,2,1,0,0⟩⟩,
    ⟨⟨2,8,0,5,3,0⟩,⟨0,-879,0,0,0,0,0,140,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,5,3,1⟩,⟨0,-963,0,968,0,0,0,0,0,0,0,0,1,0,0,0⟩⟩,
    ⟨⟨2,8,0,5,3,2⟩,⟨0,-989,0,982,0,0,0,0,3,0,0,0,3,2,1,0⟩⟩,
    ⟨⟨2,8,0,5,3,3⟩,⟨0,-555,0,552,0,0,0,0,0,0,0,0,3,2,1,0⟩⟩,
    ⟨⟨2,8,1,5,2,0⟩,⟨0,-887,0,0,0,0,0,150,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,5,2,1⟩,⟨0,-968,0,969,0,0,0,0,3,0,2,0,1,0,1,0⟩⟩,
    ⟨⟨2,8,1,5,2,2⟩,⟨0,-990,0,984,0,0,0,0,4,0,1,0,3,2,1,0⟩⟩,
    ⟨⟨2,8,1,5,2,3⟩,⟨7,-560,-8,552,0,0,0,0,4,0,0,0,3,2,1,0⟩⟩,
    ⟨⟨2,8,2,5,1,0⟩,⟨0,-895,1,0,0,0,0,160,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,5,1,1⟩,⟨1,-974,1,977,0,0,0,0,7,0,5,0,1,0,1,0⟩⟩,
    ⟨⟨2,8,2,5,1,2⟩,⟨-7,-1006,-17,985,0,0,0,0,11,0,0,0,7,12,1,0⟩⟩,
    ⟨⟨2,8,2,5,1,3⟩,⟨45,-622,-18,608,0,0,0,0,10,0,0,0,5,6,1,0⟩⟩,
    ⟨⟨2,8,3,5,0,0⟩,⟨0,-779,0,0,0,0,1,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,3,5,0,1⟩,⟨9,-997,0,1001,0,0,0,1,13,0,0,0,1,0,0,0⟩⟩,
    ⟨⟨2,8,3,5,0,2⟩,⟨11,-1043,0,1022,0,0,0,0,17,11,0,0,7,12,2,1⟩⟩,
    ⟨⟨2,8,3,5,0,3⟩,⟨87,-742,0,729,0,0,0,0,16,0,0,0,5,6,1,0⟩⟩,
    ⟨⟨2,8,0,6,2,0⟩,⟨0,-742,0,0,0,0,0,140,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,6,2,1⟩,⟨0,-874,0,879,0,0,0,0,0,0,0,0,1,0,0,0⟩⟩,
    ⟨⟨2,8,0,6,2,2⟩,⟨0,-986,0,980,0,0,0,0,3,0,0,0,3,2,1,0⟩⟩,
    ⟨⟨2,8,0,6,2,3⟩,⟨0,-849,0,846,0,0,0,0,0,0,0,0,3,2,1,0⟩⟩,
    ⟨⟨2,8,1,6,1,0⟩,⟨0,-749,0,0,0,0,0,150,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,6,1,1⟩,⟨0,-879,0,879,0,0,0,0,3,0,0,0,1,0,1,0⟩⟩,
    ⟨⟨2,8,1,6,1,2⟩,⟨0,-986,0,984,0,0,0,0,3,0,0,0,2,1,1,0⟩⟩,
    ⟨⟨2,8,1,6,1,3⟩,⟨0,-853,1,845,0,0,0,0,4,0,3,0,3,2,1,0⟩⟩,
    ⟨⟨2,8,2,6,0,0⟩,⟨0,-648,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,6,0,1⟩,⟨0,-885,0,888,0,0,0,0,7,0,0,0,1,0,1,0⟩⟩,
    ⟨⟨2,8,2,6,0,2⟩,⟨-7,-988,0,985,0,0,0,0,8,0,3,0,3,2,1,0⟩⟩,
    ⟨⟨2,8,2,6,0,3⟩,⟨3,-866,0,863,0,0,0,0,8,0,0,0,3,2,1,0⟩⟩,
    ⟨⟨2,8,0,7,1,0⟩,⟨0,-646,0,0,0,0,0,140,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,7,1,1⟩,⟨0,-817,0,822,0,0,0,0,0,0,0,0,1,0,0,0⟩⟩,
    ⟨⟨2,8,0,7,1,2⟩,⟨0,-983,0,982,0,0,0,0,0,0,0,0,3,2,0,0⟩⟩,
    ⟨⟨2,8,0,7,1,3⟩,⟨0,-1006,0,991,0,0,0,0,0,0,0,0,7,12,1,0⟩⟩,
    ⟨⟨2,8,1,7,0,0⟩,⟨0,-566,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,7,0,1⟩,⟨0,-821,0,823,0,0,0,0,4,0,0,0,1,0,0,0⟩⟩,
    ⟨⟨2,8,1,7,0,2⟩,⟨0,-986,0,984,0,0,0,0,4,0,5,0,2,1,0,0⟩⟩,
    ⟨⟨2,8,1,7,0,3⟩,⟨1,-997,0,984,0,0,0,0,6,0,15,0,4,4,1,0⟩⟩,
    ⟨⟨2,8,0,8,0,1⟩,⟨0,-779,0,782,0,0,0,0,0,0,0,0,1,0,0,0⟩⟩,
    ⟨⟨2,8,0,8,0,2⟩,⟨0,-987,0,986,0,0,0,0,0,0,0,0,3,2,0,0⟩⟩,
    ⟨⟨2,8,0,8,0,3⟩,⟨0,-999,0,990,0,0,0,0,0,0,240,0,5,6,1,0⟩⟩,
    ⟨⟨3,9,0,7,2,0⟩,⟨0,-1087,0,0,0,0,0,165,43,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,1,3,4,3⟩,⟨3,-145,-504,0,-677,0,0,420,46,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,2,3,3,3⟩,⟨-585,-145,-561,0,0,0,0,434,60,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,3,3,2,3⟩,⟨-517,-143,-360,0,18,0,0,384,10,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,4,3,1,3⟩,⟨-503,-145,-379,0,90,0,0,388,15,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨4,8,5,3,0,3⟩,⟨-189,0,0,0,0,0,0,0,0,0,20,0,0,0,0,0⟩⟩ ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma cover420 : table420.map Row.y = types spec420 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma check420 : test spec420 weights420 table420 = true := by
  rw [test,Bool.and_eq_true]
  constructor
  · decide +kernel
  apply checkStrip 13
  · decide +kernel
  apply checkStrip 14
  · decide +kernel
  apply checkStrip 16
  · decide +kernel
  apply checkStrip 20
  · decide +kernel
  apply checkStrip 27
  · decide +kernel
  decide +kernel

def spec431 : Spec := ⟨4,4,1,0,3,3,1⟩

def weights431 : Global := ⟨-14024,26307,-19968,-29657,0,1556,0,-919,0,486,81⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
def table431 : List Row :=
  [ ⟨⟨0,9,0,6,3,0⟩,⟨0,-5499,923,0,0,0,0,84,289,0,0,0,291,258,291,258⟩⟩,
    ⟨⟨0,9,0,6,3,1⟩,⟨0,-7155,-1338,1761,0,0,0,857,289,0,1341,0,567,972,567,972⟩⟩,
    ⟨⟨0,9,0,6,3,2⟩,⟨0,-7155,-1761,1761,0,0,0,398,289,0,0,0,567,972,567,972⟩⟩,
    ⟨⟨0,9,0,6,3,3⟩,⟨0,-7155,-1253,1761,0,0,0,146,289,0,0,0,567,972,567,972⟩⟩,
    ⟨⟨0,9,0,6,3,4⟩,⟨0,-5510,-351,1344,0,0,0,0,308,0,0,0,405,486,367,410⟩⟩,
    ⟨⟨0,9,0,5,4,0⟩,⟨0,-6629,3,0,0,0,105,84,289,0,1341,0,369,414,331,338⟩⟩,
    ⟨⟨0,9,0,5,4,1⟩,⟨0,-6150,-1242,1813,0,0,0,1068,289,0,0,0,405,486,388,452⟩⟩,
    ⟨⟨0,9,0,5,4,2⟩,⟨0,-5392,-457,1953,0,0,0,146,289,0,0,0,286,248,248,172⟩⟩,
    ⟨⟨0,9,0,5,4,3⟩,⟨0,-5585,-204,1841,0,0,0,0,383,0,0,0,324,324,267,210⟩⟩,
    ⟨⟨0,9,0,5,4,4⟩,⟨0,-2515,0,0,0,0,0,0,308,0,0,0,131,50,140,59⟩⟩,
    ⟨⟨0,9,0,4,5,0⟩,⟨0,-8536,-2307,0,0,0,345,339,145,0,719,0,395,466,405,486⟩⟩,
    ⟨⟨0,9,0,4,5,1⟩,⟨0,-8451,-3502,1623,0,0,324,785,282,0,0,0,405,486,405,486⟩⟩,
    ⟨⟨0,9,0,4,5,2⟩,⟨0,-5754,-830,1459,0,0,0,93,533,0,0,0,379,434,243,162⟩⟩,
    ⟨⟨0,9,0,4,5,3⟩,⟨0,-3095,-353,0,0,0,0,0,440,0,0,0,181,100,138,57⟩⟩,
    ⟨⟨0,9,0,4,5,4⟩,⟨0,-838,0,0,0,0,0,0,323,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨0,9,0,3,6,0⟩,⟨0,-9369,-6196,0,0,0,594,43,720,0,107,0,243,162,243,162⟩⟩,
    ⟨⟨0,9,0,3,6,1⟩,⟨0,-9369,-7236,1584,0,0,594,0,1081,0,0,0,243,162,243,162⟩⟩,
    ⟨⟨0,9,0,3,6,2⟩,⟨0,-4044,-2474,99,0,0,0,0,1077,0,0,0,243,162,243,162⟩⟩,
    ⟨⟨0,9,0,3,6,3⟩,⟨0,-893,-1725,0,0,0,0,0,797,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,0,0,4,1⟩,⟨0,0,2239,0,0,0,0,798,367,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,1,0,3,0⟩,⟨4299,0,4071,0,0,0,0,649,349,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,1,0,3,1⟩,⟨1971,0,3198,0,0,0,0,449,169,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,2,0,2,0⟩,⟨4877,0,4913,0,0,0,0,406,208,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,2,0,2,1⟩,⟨2549,0,3777,0,0,0,0,291,160,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,3,0,1,0⟩,⟨5455,0,5027,0,0,0,0,337,51,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,3,0,1,1⟩,⟨3127,0,3291,0,0,0,0,372,241,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,0,0,5,1⟩,⟨0,0,2057,0,0,0,0,621,115,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,0⟩,⟨3443,0,3676,0,0,0,0,609,203,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,1⟩,⟨1115,0,2635,0,0,0,0,463,107,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,0⟩,⟨4021,0,4539,0,0,0,0,353,52,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,1⟩,⟨1693,0,3215,0,0,0,0,304,98,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,0⟩,⟨4599,0,4927,0,-216,0,0,202,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,1⟩,⟨2271,0,3261,0,0,0,0,265,135,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,0⟩,⟨4888,0,4283,0,-276,0,0,112,86,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,1⟩,⟨2562,0,2614,0,0,0,0,208,296,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,0,0,6,1⟩,⟨0,0,1496,0,0,0,0,635,54,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,0⟩,⟨2588,0,2974,0,13,0,0,669,211,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,1⟩,⟨259,0,2074,0,0,0,0,476,45,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,0⟩,⟨3166,0,3943,0,-181,0,0,387,8,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,1⟩,⟨837,0,2651,0,0,0,0,318,37,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,0⟩,⟨3743,0,4523,0,-374,0,0,143,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,1⟩,⟨1416,0,3231,0,0,0,0,159,28,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,0⟩,⟨4323,0,4097,0,-567,0,0,54,49,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,1⟩,⟨1995,0,2807,0,0,0,0,154,78,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,0⟩,⟨4321,0,4266,0,-567,0,0,54,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,1⟩,⟨1993,0,1556,0,0,0,0,154,336,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,0,0,7,1⟩,⟨0,0,886,0,0,0,0,671,81,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,0⟩,⟨0,0,2646,0,0,0,0,741,93,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,1⟩,⟨-582,0,1467,0,0,0,0,513,49,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,0⟩,⟨2310,0,3272,0,483,0,0,438,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,1⟩,⟨-19,0,2045,0,0,0,0,354,21,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,0⟩,⟨2887,0,4103,0,290,0,0,83,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,1⟩,⟨559,0,2668,0,0,0,0,172,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,0⟩,⟨3467,0,3957,0,97,0,0,38,5,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,1⟩,⟨1137,0,2586,0,0,0,0,128,67,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,0⟩,⟨3756,0,3,0,0,0,0,0,938,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,1⟩,⟨1426,0,1,0,0,0,0,164,664,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,0⟩,⟨3754,0,3755,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,1⟩,⟨1426,0,0,0,0,0,0,164,486,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,7,0,0,0⟩,⟨3753,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,0⟩,⟨-2068,-5020,-989,0,0,0,0,580,0,0,137,0,243,162,51,0⟩⟩,
    ⟨⟨2,8,1,3,4,1⟩,⟨-1821,-4953,-871,568,0,0,0,486,35,0,160,0,224,143,81,0⟩⟩,
    ⟨⟨2,8,1,3,4,2⟩,⟨0,-3957,-706,0,0,0,0,162,36,0,0,0,81,0,81,0⟩⟩,
    ⟨⟨2,8,1,3,4,3⟩,⟨2,-4972,-2514,0,9996,0,0,866,184,0,0,0,230,149,186,105⟩⟩,
    ⟨⟨2,8,2,3,3,0⟩,⟨-2225,-5536,-630,0,0,0,0,435,0,0,0,0,405,486,81,0⟩⟩,
    ⟨⟨2,8,2,3,3,1⟩,⟨-1858,-5478,-989,182,0,0,0,515,40,0,0,0,310,296,243,162⟩⟩,
    ⟨⟨2,8,2,3,3,2⟩,⟨-1064,-3759,1,0,0,0,0,0,62,0,135,0,81,0,25,0⟩⟩,
    ⟨⟨2,8,2,3,3,3⟩,⟨-3566,-5709,-2044,0,13949,0,0,618,168,0,0,0,405,486,243,162⟩⟩,
    ⟨⟨2,8,3,3,2,0⟩,⟨-1647,-6060,0,0,0,0,0,74,0,0,0,0,405,486,243,162⟩⟩,
    ⟨⟨2,8,3,3,2,1⟩,⟨-1809,-6220,-666,429,0,0,0,407,88,0,0,0,459,648,243,162⟩⟩,
    ⟨⟨2,8,3,3,2,2⟩,⟨-1161,-3482,0,0,0,0,0,0,52,0,0,0,63,0,0,0⟩⟩,
    ⟨⟨2,8,3,3,2,3⟩,⟨-2929,-5576,-1046,0,13697,0,0,253,35,0,0,0,405,486,243,162⟩⟩,
    ⟨⟨2,8,4,3,1,0⟩,⟨-4643,-9012,-2756,0,0,0,397,0,16,0,0,0,405,486,243,162⟩⟩,
    ⟨⟨2,8,4,3,1,1⟩,⟨-2743,-7597,-1342,512,0,0,132,118,134,0,0,0,567,972,243,162⟩⟩,
    ⟨⟨2,8,4,3,1,2⟩,⟨-612,-4117,2,0,0,0,0,0,109,0,0,0,110,29,81,0⟩⟩,
    ⟨⟨2,8,4,3,1,3⟩,⟨-4152,-7085,-2358,0,13387,0,213,39,53,0,0,0,405,486,243,162⟩⟩,
    ⟨⟨2,8,5,3,0,0⟩,⟨-2468,-8181,0,0,0,0,220,0,0,0,0,0,405,486,243,162⟩⟩,
    ⟨⟨2,8,5,3,0,1⟩,⟨-1749,-7807,0,998,0,0,86,0,134,0,0,0,567,972,243,162⟩⟩,
    ⟨⟨2,8,5,3,0,2⟩,⟨-187,-5177,0,0,0,0,0,0,0,0,0,0,252,180,243,162⟩⟩,
    ⟨⟨2,8,5,3,0,3⟩,⟨-3334,-6810,0,0,13369,0,167,0,53,0,0,0,405,486,243,162⟩⟩,
    ⟨⟨2,8,1,4,3,0⟩,⟨-2458,-5230,-47,0,0,0,0,246,98,0,142,0,272,220,118,37⟩⟩,
    ⟨⟨2,8,1,4,3,1⟩,⟨-2043,-5621,-1289,724,0,0,0,788,144,0,111,0,337,350,183,102⟩⟩,
    ⟨⟨2,8,1,4,3,2⟩,⟨-862,-5142,-744,409,0,0,0,41,300,43,0,0,243,162,173,92⟩⟩,
    ⟨⟨2,8,1,4,3,3⟩,⟨0,-3777,-164,0,0,0,0,0,199,0,0,0,81,0,81,0⟩⟩,
    ⟨⟨2,8,1,4,3,4⟩,⟨11490,-4885,-2840,0,0,0,0,1010,327,0,0,0,243,162,224,143⟩⟩,
    ⟨⟨2,8,2,4,2,0⟩,⟨-2074,-4898,0,0,0,0,0,141,232,0,0,0,246,168,81,0⟩⟩,
    ⟨⟨2,8,2,4,2,1⟩,⟨-2340,-6402,-236,575,0,0,0,178,232,0,0,0,541,894,243,162⟩⟩,
    ⟨⟨2,8,2,4,2,2⟩,⟨-814,-5778,-55,448,0,0,0,0,193,211,0,0,385,446,243,162⟩⟩,
    ⟨⟨2,8,2,4,2,3⟩,⟨-111,-3927,0,0,0,0,0,0,188,0,0,0,166,85,58,0⟩⟩,
    ⟨⟨2,8,2,4,2,4⟩,⟨-3053,-5457,-2090,0,14927,0,0,763,258,0,0,0,405,486,243,162⟩⟩,
    ⟨⟨2,8,3,4,1,0⟩,⟨-1406,-4875,390,0,0,0,0,0,289,0,0,0,197,116,81,0⟩⟩,
    ⟨⟨2,8,3,4,1,1⟩,⟨-1840,-6469,-28,515,0,0,0,164,271,0,0,0,567,972,243,162⟩⟩,
    ⟨⟨2,8,3,4,1,2⟩,⟨-565,-5921,1,661,0,0,0,0,187,144,0,0,405,486,223,142⟩⟩,
    ⟨⟨2,8,3,4,1,3⟩,⟨244,-4700,2,0,0,0,0,0,175,0,0,0,316,308,155,74⟩⟩,
    ⟨⟨2,8,3,4,1,4⟩,⟨-2398,-5849,-556,0,14655,0,0,0,256,0,0,0,537,882,243,162⟩⟩,
    ⟨⟨2,8,4,4,0,0⟩,⟨-674,-4743,0,0,0,0,0,278,0,0,0,0,81,0,103,22⟩⟩,
    ⟨⟨2,8,4,4,0,1⟩,⟨-1259,-6668,0,691,0,0,0,150,293,0,0,0,567,972,243,162⟩⟩,
    ⟨⟨2,8,4,4,0,2⟩,⟨-760,-6668,0,691,0,0,0,0,293,0,0,0,567,972,243,162⟩⟩,
    ⟨⟨2,8,4,4,0,3⟩,⟨158,-6668,0,691,0,0,0,0,293,0,0,0,567,972,243,162⟩⟩,
    ⟨⟨2,8,4,4,0,4⟩,⟨-2726,-5978,0,0,15372,0,0,532,293,0,0,0,567,972,243,162⟩⟩,
    ⟨⟨2,8,1,5,2,0⟩,⟨-1362,-5145,0,0,0,0,0,41,250,0,832,0,243,162,176,95⟩⟩,
    ⟨⟨2,8,1,5,2,1⟩,⟨-2761,-6079,-100,696,0,0,0,0,301,0,396,0,405,486,300,276⟩⟩,
    ⟨⟨2,8,1,5,2,2⟩,⟨-2157,-5728,-731,750,0,0,0,0,300,43,0,0,346,368,243,162⟩⟩,
    ⟨⟨2,8,1,5,2,3⟩,⟨-807,-5212,-514,596,0,0,0,0,248,0,3,0,243,162,243,162⟩⟩,
    ⟨⟨2,8,1,5,2,4⟩,⟨0,-3449,0,0,0,0,0,0,237,0,106,0,81,0,81,0⟩⟩,
    ⟨⟨2,8,2,5,1,0⟩,⟨-1935,-4523,0,0,0,0,0,141,232,0,0,0,152,71,81,0⟩⟩,
    ⟨⟨2,8,2,5,1,1⟩,⟨-2453,-5062,172,866,0,0,0,0,232,0,0,0,232,151,191,110⟩⟩,
    ⟨⟨2,8,2,5,1,2⟩,⟨-1706,-5762,-572,722,0,0,0,0,312,0,0,0,381,438,243,162⟩⟩,
    ⟨⟨2,8,2,5,1,3⟩,⟨-683,-5515,0,779,0,0,0,0,262,533,0,0,319,314,243,162⟩⟩,
    ⟨⟨2,8,2,5,1,4⟩,⟨0,-3522,1,0,0,0,0,0,247,0,119,0,141,60,81,0⟩⟩,
    ⟨⟨2,8,3,5,0,0⟩,⟨-1291,-4251,0,0,0,0,0,0,187,0,0,0,15,0,81,0⟩⟩,
    ⟨⟨2,8,3,5,0,1⟩,⟨-1511,-5041,0,1117,0,0,0,0,181,0,0,0,129,48,230,149⟩⟩,
    ⟨⟨2,8,3,5,0,2⟩,⟨-1676,-6382,0,665,0,0,0,0,443,0,0,0,567,972,243,162⟩⟩,
    ⟨⟨2,8,3,5,0,3⟩,⟨-498,-5796,0,860,0,0,0,0,313,288,0,0,372,420,243,162⟩⟩,
    ⟨⟨2,8,3,5,0,4⟩,⟨-207,-3285,0,0,0,0,0,0,239,0,147,0,81,0,81,0⟩⟩,
    ⟨⟨2,8,1,6,1,0⟩,⟨-879,-5546,14,0,0,0,0,0,250,0,0,0,310,296,243,162⟩⟩,
    ⟨⟨2,8,1,6,1,1⟩,⟨-2878,-6068,-77,715,0,0,0,0,316,0,832,0,405,486,289,254⟩⟩,
    ⟨⟨2,8,1,6,1,2⟩,⟨-4081,-6068,-909,715,0,0,0,0,316,0,0,0,405,486,289,254⟩⟩,
    ⟨⟨2,8,1,6,1,3⟩,⟨-2699,-6797,-1164,588,0,0,0,0,327,0,0,0,532,867,405,486⟩⟩,
    ⟨⟨2,8,1,6,1,4⟩,⟨0,-5751,0,755,0,0,0,0,305,0,250,0,351,378,243,162⟩⟩,
    ⟨⟨2,8,2,6,0,0⟩,⟨0,-4941,0,0,0,0,0,0,93,508,0,0,176,95,243,162⟩⟩,
    ⟨⟨2,8,2,6,0,1⟩,⟨-2554,-5309,0,831,0,0,0,0,218,0,0,0,267,210,243,162⟩⟩,
    ⟨⟨2,8,2,6,0,2⟩,⟨-2907,-5644,0,747,0,0,0,0,288,0,0,0,351,378,243,162⟩⟩,
    ⟨⟨2,8,2,6,0,3⟩,⟨-2213,-6633,0,618,0,0,0,0,385,0,0,0,558,945,333,342⟩⟩,
    ⟨⟨2,8,2,6,0,4⟩,⟨-855,-5514,0,346,0,0,0,0,338,0,0,0,405,486,243,162⟩⟩,
    ⟨⟨2,8,1,7,0,1⟩,⟨2,-6068,0,715,0,0,0,0,316,1713,0,0,405,486,289,254⟩⟩,
    ⟨⟨2,8,1,7,0,2⟩,⟨0,-6705,0,608,0,0,0,0,317,3554,0,0,511,804,395,466⟩⟩,
    ⟨⟨2,8,1,7,0,3⟩,⟨0,-6797,0,588,0,0,0,0,327,0,3596,0,532,867,405,486⟩⟩,
    ⟨⟨2,8,1,7,0,4⟩,⟨7,-6797,0,588,0,0,0,0,327,0,1677,0,532,867,405,486⟩⟩,
    ⟨⟨3,9,0,6,3,0⟩,⟨0,-3753,-13025,0,0,0,0,746,192,0,0,0,0,0,0,0⟩⟩ ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma cover431 : table431.map Row.y = types spec431 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma check431 : test spec431 weights431 table431 = true := by
  rw [test,Bool.and_eq_true]
  constructor
  · decide +kernel
  apply checkStrip 12
  · decide +kernel
  apply checkStrip 13
  · decide +kernel
  apply checkStrip 15
  · decide +kernel
  apply checkStrip 17
  · decide +kernel
  apply checkStrip 21
  · decide +kernel
  apply checkStrip 30
  · decide +kernel
  decide +kernel

def spec432 : Spec := ⟨4,4,1,0,3,3,2⟩

def weights432 : Global := ⟨-16458,23822,-12250,-35202,0,1171,0,-1954,-3411,444,39⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
def table432 : List Row :=
  [ ⟨⟨0,9,0,6,3,0⟩,⟨0,-3992,4,0,0,0,0,318,99,0,0,0,70,31,148,140⟩⟩,
    ⟨⟨0,9,0,6,3,1⟩,⟨0,-4742,-1526,2202,0,0,0,919,99,0,1207,0,195,234,273,468⟩⟩,
    ⟨⟨0,9,0,6,3,2⟩,⟨0,-4742,-1894,2202,0,0,0,499,99,0,0,0,195,234,273,468⟩⟩,
    ⟨⟨0,9,0,6,3,3⟩,⟨0,-4742,-1536,2202,0,0,0,319,99,0,0,0,195,234,273,468⟩⟩,
    ⟨⟨0,9,0,6,3,4⟩,⟨0,-3798,-665,1805,0,0,0,0,99,0,0,0,117,78,195,234⟩⟩,
    ⟨⟨0,9,0,5,4,0⟩,⟨0,-4212,-149,0,0,0,0,393,99,0,927,0,114,75,148,140⟩⟩,
    ⟨⟨0,9,0,5,4,1⟩,⟨0,-4698,-1763,2094,0,0,0,1102,99,0,0,0,195,234,229,336⟩⟩,
    ⟨⟨0,9,0,5,4,2⟩,⟨0,-3850,-1143,2055,0,0,0,317,99,0,0,0,48,9,117,78⟩⟩,
    ⟨⟨0,9,0,5,4,3⟩,⟨0,-3605,-651,1321,0,0,0,0,99,0,0,0,117,78,188,220⟩⟩,
    ⟨⟨0,9,0,5,4,4⟩,⟨0,-1390,-110,0,0,0,0,0,0,0,0,0,16,0,115,76⟩⟩,
    ⟨⟨0,9,0,4,5,0⟩,⟨0,-6165,-2081,0,0,0,216,550,5,0,510,0,195,234,188,220⟩⟩,
    ⟨⟨0,9,0,4,5,1⟩,⟨0,-6143,-2871,1732,0,0,216,923,50,0,0,0,195,234,165,174⟩⟩,
    ⟨⟨0,9,0,4,5,2⟩,⟨0,-3464,-674,794,0,0,0,131,75,0,0,0,117,78,117,78⟩⟩,
    ⟨⟨0,9,0,4,5,3⟩,⟨0,-1884,-34,0,0,0,0,0,0,0,0,0,0,0,36,0⟩⟩,
    ⟨⟨0,9,0,4,5,4⟩,⟨0,-239,-34,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨0,9,0,3,6,0⟩,⟨0,-7255,-4331,0,0,0,437,641,0,0,39,0,117,78,117,78⟩⟩,
    ⟨⟨0,9,0,3,6,1⟩,⟨0,-3922,-1013,383,0,0,0,629,71,0,0,0,86,47,39,0⟩⟩,
    ⟨⟨0,9,0,3,6,2⟩,⟨0,-3116,-34,0,0,0,0,0,0,0,0,0,22,0,0,0⟩⟩,
    ⟨⟨0,9,0,3,6,3⟩,⟨0,-1196,-34,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,1,0,3,0⟩,⟨3527,0,3405,0,0,0,0,398,91,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,1,0,3,1⟩,⟨1130,0,2061,0,0,0,0,514,131,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,2,0,2,0⟩,⟨3803,0,3231,0,0,0,0,411,131,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,2,0,2,1⟩,⟨1406,0,1958,0,0,0,0,488,135,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,3,0,1,0⟩,⟨4079,0,3626,0,0,0,0,293,24,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,3,0,1,1⟩,⟨1682,0,1864,0,0,0,0,457,135,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,0⟩,⟨3431,0,3300,0,0,0,0,315,47,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,1⟩,⟨1034,0,1974,0,0,0,0,421,77,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,0⟩,⟨3707,0,3607,0,0,0,0,215,2,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,1⟩,⟨1310,0,1763,0,0,0,0,449,135,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,0⟩,⟨3884,0,3329,0,-94,0,0,144,27,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,1⟩,⟨1487,0,1602,0,0,0,0,334,252,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,0⟩,⟨3059,0,3409,0,277,0,0,201,6,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,1⟩,⟨662,0,2218,0,0,0,0,241,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,0⟩,⟨3335,0,3367,0,0,0,0,191,8,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,1⟩,⟨938,0,2134,0,0,0,0,333,7,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,0⟩,⟨3611,0,3334,0,-126,0,0,108,2,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,1⟩,⟨1214,0,1824,0,0,0,0,381,36,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,0⟩,⟨3689,0,0,0,-355,0,0,72,409,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,1⟩,⟨1292,0,2,0,0,0,0,356,254,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,0⟩,⟨2964,0,3273,0,373,0,0,132,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,1⟩,⟨566,0,1787,0,0,0,0,321,23,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,0⟩,⟨3240,0,3261,0,96,0,0,88,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,1⟩,⟨842,0,1918,0,0,0,0,312,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,0⟩,⟨3429,0,0,0,0,0,0,32,388,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,1⟩,⟨1019,0,1,0,0,0,0,403,233,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,0⟩,⟨3494,0,0,0,-160,0,0,0,375,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,1⟩,⟨1097,0,4,0,0,0,0,378,226,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,0⟩,⟨0,-3974,-1153,0,0,0,0,384,0,0,0,0,195,234,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,1⟩,⟨0,-3193,-1004,0,0,0,0,310,0,0,0,0,39,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,2⟩,⟨0,-2706,-384,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,3⟩,⟨0,-957,-384,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,3,3,2,0⟩,⟨-198,-4549,307,0,0,0,0,0,0,0,0,0,195,234,117,78⟩⟩,
    ⟨⟨2,8,3,3,2,1⟩,⟨-243,-4594,308,240,0,0,0,0,143,0,0,0,210,279,117,78⟩⟩,
    ⟨⟨2,8,3,3,2,2⟩,⟨36,-2909,0,0,0,0,0,0,249,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,3,3,2,3⟩,⟨-1404,-4294,-1146,0,13833,0,0,215,128,0,0,0,195,234,117,78⟩⟩,
    ⟨⟨2,8,4,3,1,0⟩,⟨-1934,-6162,-1155,0,0,0,215,0,0,0,0,0,195,234,117,78⟩⟩,
    ⟨⟨2,8,4,3,1,1⟩,⟨2,-4600,303,540,0,0,0,0,157,0,0,0,194,232,64,25⟩⟩,
    ⟨⟨2,8,4,3,1,2⟩,⟨0,-3357,0,0,0,0,26,0,223,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,4,3,1,3⟩,⟨-1621,-4570,-1085,0,13635,0,46,0,128,0,0,0,195,234,117,78⟩⟩,
    ⟨⟨2,8,5,3,0,0⟩,⟨197,-4874,0,0,0,0,0,0,0,0,0,0,195,234,117,78⟩⟩,
    ⟨⟨2,8,5,3,0,1⟩,⟨0,-4508,0,650,0,0,22,0,0,0,0,0,195,234,39,0⟩⟩,
    ⟨⟨2,8,5,3,0,2⟩,⟨0,-3233,0,0,0,0,48,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,5,3,0,3⟩,⟨-966,-3994,0,0,13392,0,0,0,0,0,0,0,173,190,117,78⟩⟩,
    ⟨⟨2,8,0,4,4,0⟩,⟨0,-3728,-50,0,0,0,0,48,0,0,788,0,146,136,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,1⟩,⟨0,-3729,-1036,519,0,0,0,501,39,0,0,0,138,120,39,0⟩⟩,
    ⟨⟨2,8,0,4,4,2⟩,⟨0,-2695,-384,0,0,0,0,0,0,374,0,0,39,0,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,3⟩,⟨0,-2055,0,0,0,0,0,0,0,0,128,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,4⟩,⟨0,-489,0,0,0,0,0,0,0,0,128,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,3,4,1,0⟩,⟨0,-3614,762,0,0,0,9,217,0,0,0,0,39,0,0,0⟩⟩,
    ⟨⟨2,8,3,4,1,1⟩,⟨204,-4607,432,791,0,0,0,98,56,0,0,0,273,468,117,78⟩⟩,
    ⟨⟨2,8,3,4,1,2⟩,⟨801,-4423,5,669,0,0,0,0,195,52,0,0,228,333,101,62⟩⟩,
    ⟨⟨2,8,3,4,1,3⟩,⟨1754,-3184,1,0,0,0,0,0,144,0,0,0,138,120,39,0⟩⟩,
    ⟨⟨2,8,3,4,1,4⟩,⟨-668,-3983,-1355,0,13099,0,0,319,224,0,0,0,273,468,117,78⟩⟩,
    ⟨⟨2,8,4,4,0,0⟩,⟨0,-3694,0,0,0,0,26,213,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,4,4,0,1⟩,⟨406,-4551,0,838,0,0,0,0,0,0,0,0,273,468,117,78⟩⟩,
    ⟨⟨2,8,4,4,0,2⟩,⟨761,-4551,0,838,0,0,0,0,0,0,0,0,273,468,117,78⟩⟩,
    ⟨⟨2,8,4,4,0,3⟩,⟨1603,-4551,0,838,0,0,0,0,0,0,0,0,273,468,117,78⟩⟩,
    ⟨⟨2,8,4,4,0,4⟩,⟨-653,-3713,0,0,13083,0,0,314,0,0,0,0,273,468,117,78⟩⟩,
    ⟨⟨2,8,0,5,3,0⟩,⟨0,-3573,0,0,0,0,0,23,0,0,0,0,111,72,20,0⟩⟩,
    ⟨⟨2,8,0,5,3,1⟩,⟨0,-3698,0,1170,0,0,0,22,0,0,788,0,132,108,41,2⟩⟩,
    ⟨⟨2,8,0,5,3,2⟩,⟨0,-3387,-410,810,0,0,0,0,0,569,0,0,117,78,64,25⟩⟩,
    ⟨⟨2,8,0,5,3,3⟩,⟨0,-2781,-439,0,0,0,0,0,0,0,0,0,146,136,93,54⟩⟩,
    ⟨⟨2,8,0,5,3,4⟩,⟨0,-1693,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,3,5,0,0⟩,⟨0,-2815,0,0,0,0,4,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,3,5,0,1⟩,⟨1,-3432,0,1095,0,0,0,217,0,0,0,0,117,78,39,0⟩⟩,
    ⟨⟨2,8,3,5,0,2⟩,⟨490,-3890,0,1070,0,0,0,50,0,0,0,0,195,234,101,62⟩⟩,
    ⟨⟨2,8,3,5,0,3⟩,⟨900,-3314,0,494,0,0,0,0,0,103,0,0,195,234,101,62⟩⟩,
    ⟨⟨2,8,3,5,0,4⟩,⟨4,-1846,0,0,0,0,60,84,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,6,2,0⟩,⟨0,-3268,0,0,0,0,0,23,0,0,0,0,54,15,0,0⟩⟩,
    ⟨⟨2,8,0,6,2,1⟩,⟨0,-4082,-23,1096,0,0,0,0,0,0,270,0,195,234,108,69⟩⟩,
    ⟨⟨2,8,0,6,2,2⟩,⟨0,-3622,-1126,1146,0,0,0,0,0,0,0,0,117,78,39,0⟩⟩,
    ⟨⟨2,8,0,6,2,3⟩,⟨0,-3802,-435,1045,0,0,0,0,0,0,0,0,143,130,90,51⟩⟩,
    ⟨⟨2,8,0,6,2,4⟩,⟨0,-2527,0,0,0,0,0,0,0,0,132,0,117,78,52,13⟩⟩,
    ⟨⟨2,8,0,7,1,1⟩,⟨0,-4227,0,1080,0,0,0,0,38,37,0,0,222,315,118,80⟩⟩,
    ⟨⟨2,8,0,7,1,2⟩,⟨0,-4125,2,1082,0,0,0,0,0,1036,0,0,202,255,117,78⟩⟩,
    ⟨⟨2,8,0,7,1,3⟩,⟨0,-4559,0,965,0,0,0,0,25,0,907,0,273,468,195,234⟩⟩,
    ⟨⟨2,8,0,7,1,4⟩,⟨0,-4010,0,1036,0,0,0,0,0,0,154,0,179,202,117,78⟩⟩,
    ⟨⟨2,8,0,8,0,2⟩,⟨0,-4082,0,1096,0,0,0,0,0,1851,0,0,195,234,108,69⟩⟩,
    ⟨⟨2,8,0,8,0,3⟩,⟨0,-4125,0,1082,0,0,0,0,0,4640,0,0,202,255,117,78⟩⟩,
    ⟨⟨2,8,0,8,0,4⟩,⟨0,-4091,0,1068,0,0,0,0,0,0,1929,0,195,234,117,78⟩⟩,
    ⟨⟨3,9,0,6,3,0⟩,⟨0,-3333,-12426,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩ ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma cover432 : table432.map Row.y = types spec432 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma check432 : test spec432 weights432 table432 = true := by
  rw [test,Bool.and_eq_true]
  constructor
  · decide +kernel
  apply checkStrip 15
  · decide +kernel
  apply checkStrip 18
  · decide +kernel
  apply checkStrip 23
  · decide +kernel
  apply checkStrip 35
  · decide +kernel
  decide +kernel

def spec440 : Spec := ⟨4,5,1,0,4,3,0⟩

def weights440 : Global := ⟨-655,335,-218,-3617,0,592,0,396,0,14,13⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
def table440 : List Row :=
  [ ⟨⟨0,9,0,5,4,0⟩,⟨0,-522,-224,0,0,0,14,0,20,0,0,0,64,76,64,76⟩⟩,
    ⟨⟨0,9,0,5,4,1⟩,⟨0,-497,-198,101,0,0,8,0,1,0,212,0,64,76,81,126⟩⟩,
    ⟨⟨0,9,0,5,4,2⟩,⟨0,-490,-374,101,0,0,7,78,0,0,0,0,64,76,81,126⟩⟩,
    ⟨⟨0,9,0,5,4,3⟩,⟨0,-568,-424,39,0,0,13,0,15,0,0,0,70,93,90,153⟩⟩,
    ⟨⟨0,9,0,5,4,4⟩,⟨0,-465,-328,-8,0,0,1,0,27,0,0,0,67,84,90,153⟩⟩,
    ⟨⟨0,9,0,5,4,5⟩,⟨0,-330,-240,0,0,0,0,0,32,0,0,0,51,50,64,76⟩⟩,
    ⟨⟨0,9,0,4,5,0⟩,⟨0,-220,-55,0,0,0,0,0,20,0,0,0,30,17,30,17⟩⟩,
    ⟨⟨0,9,0,4,5,1⟩,⟨0,-248,-37,83,0,0,0,0,1,0,0,0,38,25,39,26⟩⟩,
    ⟨⟨0,9,0,4,5,2⟩,⟨0,-271,-145,72,0,0,0,12,29,0,0,0,39,26,39,26⟩⟩,
    ⟨⟨0,9,0,4,5,3⟩,⟨0,-176,-282,0,0,0,0,0,71,0,0,0,22,9,39,26⟩⟩,
    ⟨⟨0,9,0,4,5,4⟩,⟨0,-87,-255,0,0,0,0,0,66,0,0,0,13,0,23,10⟩⟩,
    ⟨⟨0,9,0,3,6,0⟩,⟨0,-124,-81,0,0,0,0,0,34,0,0,0,14,1,14,1⟩⟩,
    ⟨⟨0,9,0,3,6,1⟩,⟨0,-271,-173,-34,0,0,0,0,68,0,0,0,39,26,39,26⟩⟩,
    ⟨⟨0,9,0,3,6,2⟩,⟨0,-34,-339,0,0,0,0,0,113,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨0,9,0,3,6,3⟩,⟨0,-14,-378,0,0,0,0,0,132,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,0,0,4,1⟩,⟨0,0,277,0,0,0,0,39,25,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,1,0,3,0⟩,⟨148,0,81,0,81,0,0,74,75,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,1,0,3,1⟩,⟨13,0,267,0,0,0,0,68,76,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,2,0,2,0⟩,⟨202,0,201,0,63,0,0,38,61,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,2,0,2,1⟩,⟨71,0,351,0,0,0,0,60,81,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,3,0,1,0⟩,⟨256,0,190,0,13,0,0,34,53,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,4,3,0,1,1⟩,⟨110,0,291,0,0,0,0,71,98,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,0,0,5,1⟩,⟨0,0,181,0,0,0,0,42,10,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,0⟩,⟨122,0,0,0,0,0,0,72,55,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,1,0,4,1⟩,⟨0,0,249,0,0,0,0,32,23,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,0⟩,⟨120,0,135,0,42,0,0,32,34,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,2,0,3,1⟩,⟨0,0,328,0,0,0,0,27,31,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,0⟩,⟨163,0,173,0,15,0,0,16,31,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,3,0,2,1⟩,⟨24,0,322,0,0,0,0,39,52,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,0⟩,⟨207,0,131,0,0,0,0,0,36,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,5,4,0,1,1⟩,⟨110,0,187,0,0,0,0,0,105,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,0,0,6,1⟩,⟨0,0,78,0,0,0,0,49,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,0⟩,⟨0,0,5,0,0,0,0,51,38,6,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,1,0,5,1⟩,⟨-346,0,164,0,0,0,0,31,22,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,0⟩,⟨23,0,18,0,22,0,0,40,32,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,2,0,4,1⟩,⟨-116,0,251,0,0,0,0,13,8,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,0⟩,⟨81,0,148,0,4,0,0,0,14,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,3,0,3,1⟩,⟨-63,0,359,0,0,0,0,8,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,0⟩,⟨121,0,112,0,-36,0,0,0,16,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,4,0,2,1⟩,⟨6,0,269,0,0,0,0,14,32,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,0⟩,⟨124,0,130,0,-38,0,0,0,12,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,6,5,0,1,1⟩,⟨13,0,0,0,0,0,0,29,75,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,0,0,7,1⟩,⟨0,0,-43,0,0,0,0,65,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,0⟩,⟨-202,0,0,0,0,0,0,41,31,38,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,1,0,6,1⟩,⟨-420,0,43,0,0,0,0,46,8,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,0⟩,⟨-147,0,2,0,0,0,0,35,28,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,2,0,5,1⟩,⟨-351,0,129,0,0,0,0,28,20,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,0⟩,⟨-8,0,58,0,-16,0,0,0,17,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,3,0,4,1⟩,⟨-173,0,237,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,0⟩,⟨23,0,56,0,-47,0,0,0,15,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,4,0,3,1⟩,⟨-98,0,271,0,0,0,0,0,0,0,1,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,0⟩,⟨43,0,1,0,-67,0,0,0,23,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,5,0,2,1⟩,⟨-61,0,3,0,0,0,0,19,63,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,0⟩,⟨40,0,89,0,-67,0,0,0,7,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,6,0,1,1⟩,⟨0,0,0,0,0,0,0,7,42,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨1,7,7,0,0,0⟩,⟨57,0,0,0,-84,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,0⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,1⟩,⟨0,0,-10,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,2⟩,⟨0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,3,5,3⟩,⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,0⟩,⟨53,0,-7,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,1⟩,⟨53,0,-25,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,2⟩,⟨218,-44,-25,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,3,4,3⟩,⟨41,-281,-82,0,1204,0,0,0,8,0,0,0,13,0,0,0⟩⟩,
    ⟨⟨2,8,2,3,3,0⟩,⟨83,-70,0,0,0,0,0,0,9,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,3,3,1⟩,⟨83,-91,2,0,0,0,0,0,8,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,3,3,2⟩,⟨220,-143,2,-46,0,0,0,0,8,0,0,0,13,0,0,0⟩⟩,
    ⟨⟨2,8,2,3,3,3⟩,⟨41,-347,-107,0,1204,0,0,0,22,0,0,0,13,0,13,0⟩⟩,
    ⟨⟨2,8,3,3,2,0⟩,⟨5,-318,27,0,0,0,10,6,0,0,0,0,31,18,24,11⟩⟩,
    ⟨⟨2,8,3,3,2,1⟩,⟨8,-297,55,-181,0,0,9,0,17,0,0,0,37,24,13,0⟩⟩,
    ⟨⟨2,8,3,3,2,2⟩,⟨26,-484,0,-213,0,0,13,0,24,0,0,0,64,76,39,26⟩⟩,
    ⟨⟨2,8,3,3,2,3⟩,⟨-35,-630,-143,0,1281,0,0,0,49,0,0,0,64,76,39,26⟩⟩,
    ⟨⟨2,8,4,3,1,0⟩,⟨-383,-692,-308,0,0,0,50,0,0,0,0,0,64,76,39,26⟩⟩,
    ⟨⟨2,8,4,3,1,1⟩,⟨8,-347,5,-239,0,0,7,0,24,0,0,0,62,72,23,10⟩⟩,
    ⟨⟨2,8,4,3,1,2⟩,⟨41,-433,4,-267,0,0,3,0,34,0,0,0,90,153,35,22⟩⟩,
    ⟨⟨2,8,4,3,1,3⟩,⟨-467,-986,-671,0,1281,0,48,0,67,0,0,0,64,76,39,26⟩⟩,
    ⟨⟨2,8,5,3,0,0⟩,⟨91,-396,0,0,0,0,0,0,0,0,0,0,64,76,39,26⟩⟩,
    ⟨⟨2,8,5,3,0,1⟩,⟨0,-452,0,-124,0,0,16,0,0,0,0,0,36,23,36,23⟩⟩,
    ⟨⟨2,8,5,3,0,2⟩,⟨0,-533,0,-187,0,0,16,0,20,0,0,0,64,76,39,26⟩⟩,
    ⟨⟨2,8,5,3,0,3⟩,⟨-40,-622,0,0,1281,0,0,0,20,0,0,0,64,76,39,26⟩⟩,
    ⟨⟨2,8,0,4,4,0⟩,⟨0,-46,0,0,0,0,0,0,0,21,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,1⟩,⟨0,-109,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,2⟩,⟨0,-3,-117,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,3⟩,⟨0,0,-97,0,0,0,0,0,0,0,7,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,4,4,4⟩,⟨0,-20,0,0,0,0,0,0,0,0,33,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,0⟩,⟨0,-61,0,0,0,0,0,0,0,8,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,1⟩,⟨49,-122,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,2⟩,⟨194,-168,0,0,0,0,0,0,0,0,0,0,8,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,3⟩,⟨218,-158,0,0,0,0,0,0,0,0,0,0,6,0,0,0⟩⟩,
    ⟨⟨2,8,1,4,3,4⟩,⟨1363,-378,-117,0,0,0,0,0,17,0,0,0,25,12,13,0⟩⟩,
    ⟨⟨2,8,2,4,2,0⟩,⟨0,-97,0,0,0,0,1,0,9,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,2,4,2,1⟩,⟨71,-173,2,0,0,0,0,0,8,0,0,0,20,7,0,0⟩⟩,
    ⟨⟨2,8,2,4,2,2⟩,⟨173,-248,2,-32,0,0,0,0,8,0,0,0,34,21,13,0⟩⟩,
    ⟨⟨2,8,2,4,2,3⟩,⟨220,-160,1,-94,0,0,0,0,4,0,0,0,13,0,9,0⟩⟩,
    ⟨⟨2,8,2,4,2,4⟩,⟨0,-467,-128,0,1363,0,0,0,25,0,0,0,38,25,24,11⟩⟩,
    ⟨⟨2,8,3,4,1,0⟩,⟨4,-209,84,0,0,0,6,0,0,0,0,0,14,1,13,0⟩⟩,
    ⟨⟨2,8,3,4,1,1⟩,⟨0,-372,41,-16,0,0,9,0,0,0,0,0,42,32,35,22⟩⟩,
    ⟨⟨2,8,3,4,1,2⟩,⟨71,-474,33,-235,0,0,5,0,30,0,0,0,64,76,54,56⟩⟩,
    ⟨⟨2,8,3,4,1,3⟩,⟨203,-216,0,-198,0,0,0,0,34,0,0,0,31,18,13,0⟩⟩,
    ⟨⟨2,8,3,4,1,4⟩,⟨-16,-529,-142,0,1379,0,0,0,25,0,0,0,39,26,39,26⟩⟩,
    ⟨⟨2,8,4,4,0,0⟩,⟨89,-265,0,0,0,0,0,0,0,0,0,0,38,25,33,20⟩⟩,
    ⟨⟨2,8,4,4,0,1⟩,⟨-16,-442,0,-267,0,0,0,0,50,0,0,0,90,153,39,26⟩⟩,
    ⟨⟨2,8,4,4,0,2⟩,⟨40,-442,0,-267,0,0,0,0,50,0,0,0,90,153,39,26⟩⟩,
    ⟨⟨2,8,4,4,0,3⟩,⟨11,-452,0,-216,0,0,21,0,26,0,0,0,39,26,37,24⟩⟩,
    ⟨⟨2,8,4,4,0,4⟩,⟨-141,-709,0,0,1506,0,0,0,50,0,0,0,90,153,39,26⟩⟩,
    ⟨⟨2,8,0,5,3,0⟩,⟨0,-142,0,0,0,0,0,0,0,18,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,0,5,3,1⟩,⟨0,-206,0,0,0,0,0,0,0,0,0,0,13,0,0,0⟩⟩,
    ⟨⟨2,8,0,5,3,2⟩,⟨0,-206,-40,0,0,0,0,0,0,0,0,0,13,0,0,0⟩⟩,
    ⟨⟨2,8,0,5,3,3⟩,⟨0,-206,-9,0,0,0,0,0,0,0,36,0,13,0,0,0⟩⟩,
    ⟨⟨2,8,0,5,3,4⟩,⟨0,-206,0,0,0,0,0,0,0,0,11,0,13,0,0,0⟩⟩,
    ⟨⟨2,8,0,5,3,5⟩,⟨0,-175,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩⟩,
    ⟨⟨2,8,1,5,2,0⟩,⟨0,-152,0,0,0,0,0,0,0,8,0,0,5,0,0,0⟩⟩,
    ⟨⟨2,8,1,5,2,1⟩,⟨0,-208,0,0,0,0,0,0,0,8,0,0,15,2,7,0⟩⟩,
    ⟨⟨2,8,1,5,2,2⟩,⟨37,-258,-18,0,0,0,0,0,0,0,0,0,25,12,13,0⟩⟩,
    ⟨⟨2,8,1,5,2,3⟩,⟨189,-227,0,-100,0,0,0,0,0,0,0,0,18,5,10,0⟩⟩,
    ⟨⟨2,8,1,5,2,4⟩,⟨218,-186,0,-91,0,0,0,0,0,0,0,0,13,0,1,0⟩⟩,
    ⟨⟨2,8,1,5,2,5⟩,⟨0,-520,-140,0,1363,0,0,0,15,0,0,0,39,26,39,26⟩⟩,
    ⟨⟨2,8,2,5,1,0⟩,⟨0,-191,0,0,0,0,0,0,9,0,0,0,22,9,6,0⟩⟩,
    ⟨⟨2,8,2,5,1,1⟩,⟨-18,-280,0,0,0,0,0,0,10,0,0,0,36,23,24,11⟩⟩,
    ⟨⟨2,8,2,5,1,2⟩,⟨8,-412,-6,-54,0,0,0,0,26,0,0,0,61,70,39,26⟩⟩,
    ⟨⟨2,8,2,5,1,3⟩,⟨141,-369,0,-213,0,0,0,0,48,0,0,0,52,52,36,23⟩⟩,
    ⟨⟨2,8,2,5,1,4⟩,⟨194,-274,0,-187,0,0,0,0,52,0,0,0,39,26,15,2⟩⟩,
    ⟨⟨2,8,2,5,1,5⟩,⟨-154,-654,-158,0,1519,0,0,0,50,0,0,0,62,72,46,40⟩⟩,
    ⟨⟨2,8,3,5,0,0⟩,⟨21,-264,0,0,0,0,0,0,0,0,0,0,28,15,39,26⟩⟩,
    ⟨⟨2,8,3,5,0,1⟩,⟨-94,-531,0,-272,0,0,0,0,62,0,0,0,90,153,59,66⟩⟩,
    ⟨⟨2,8,3,5,0,2⟩,⟨-46,-531,0,-272,0,0,0,0,62,0,0,0,90,153,59,66⟩⟩,
    ⟨⟨2,8,3,5,0,3⟩,⟨40,-531,0,-272,0,0,0,0,62,0,0,0,90,153,59,66⟩⟩,
    ⟨⟨2,8,3,5,0,4⟩,⟨177,-343,0,-232,0,0,0,0,50,0,0,0,48,44,39,26⟩⟩,
    ⟨⟨2,8,3,5,0,5⟩,⟨-195,-821,0,0,1560,0,0,0,60,0,0,0,90,153,64,76⟩⟩,
    ⟨⟨2,8,0,6,2,1⟩,⟨0,-340,0,0,0,0,0,0,0,22,0,0,36,23,19,6⟩⟩,
    ⟨⟨2,8,0,6,2,2⟩,⟨0,-301,0,-65,0,0,0,0,0,90,0,0,29,16,13,0⟩⟩,
    ⟨⟨2,8,0,6,2,3⟩,⟨0,-301,0,-73,0,0,0,0,0,139,0,0,29,16,13,0⟩⟩,
    ⟨⟨2,8,0,6,2,4⟩,⟨0,-316,0,-80,0,0,0,0,0,0,39,0,37,24,13,0⟩⟩,
    ⟨⟨2,8,0,6,2,5⟩,⟨0,-253,0,-92,0,0,0,0,0,0,33,0,20,7,13,0⟩⟩,
    ⟨⟨2,8,1,6,1,1⟩,⟨0,-399,1,-34,0,0,0,0,0,15,0,0,46,40,39,26⟩⟩,
    ⟨⟨2,8,1,6,1,2⟩,⟨0,-394,0,-128,0,0,0,0,0,16,0,0,45,38,38,25⟩⟩,
    ⟨⟨2,8,1,6,1,3⟩,⟨0,-370,1,-124,0,0,0,0,0,0,36,0,42,32,34,21⟩⟩,
    ⟨⟨2,8,1,6,1,4⟩,⟨0,-339,0,-117,0,0,0,0,0,0,6,0,39,26,26,13⟩⟩,
    ⟨⟨2,8,1,6,1,5⟩,⟨0,-264,0,-104,0,0,0,0,0,0,14,0,26,13,14,1⟩⟩,
    ⟨⟨2,8,2,6,0,1⟩,⟨-199,-369,0,0,0,0,0,0,10,0,0,0,50,48,39,26⟩⟩,
    ⟨⟨2,8,2,6,0,2⟩,⟨-242,-415,0,-57,0,0,0,0,27,0,0,0,62,72,39,26⟩⟩,
    ⟨⟨2,8,2,6,0,3⟩,⟨-130,-423,0,-214,0,0,0,0,55,0,0,0,64,76,39,26⟩⟩,
    ⟨⟨2,8,2,6,0,4⟩,⟨-47,-381,0,-215,0,0,0,0,48,0,0,0,53,54,39,26⟩⟩,
    ⟨⟨2,8,2,6,0,5⟩,⟨2,-261,0,-195,0,0,0,0,48,0,26,0,33,20,18,5⟩⟩,
    ⟨⟨2,8,0,7,1,2⟩,⟨0,-609,0,-124,0,0,0,0,0,116,0,0,81,126,64,76⟩⟩,
    ⟨⟨2,8,0,7,1,3⟩,⟨0,-609,0,-124,0,0,0,0,0,199,0,0,81,126,64,76⟩⟩,
    ⟨⟨2,8,0,7,1,4⟩,⟨0,-609,1,-124,0,0,0,0,0,0,170,0,81,126,64,76⟩⟩,
    ⟨⟨2,8,0,7,1,5⟩,⟨0,-598,2,-122,0,0,0,0,0,0,64,0,79,120,62,72⟩⟩,
    ⟨⟨2,8,1,7,0,2⟩,⟨3,-411,0,-127,0,0,0,0,0,243,0,0,50,48,39,26⟩⟩,
    ⟨⟨2,8,1,7,0,3⟩,⟨0,-493,0,-147,0,0,0,0,3,317,0,0,62,72,54,56⟩⟩,
    ⟨⟨2,8,1,7,0,4⟩,⟨3,-546,0,-161,0,0,0,0,7,0,248,0,71,96,63,74⟩⟩,
    ⟨⟨2,8,1,7,0,5⟩,⟨6,-546,0,-161,0,0,0,0,7,0,98,0,71,96,63,74⟩⟩,
    ⟨⟨2,8,0,8,0,3⟩,⟨0,-357,0,-82,0,0,0,0,0,977,0,0,39,26,22,9⟩⟩,
    ⟨⟨2,8,0,8,0,4⟩,⟨0,-511,0,-108,0,0,0,0,0,1441,0,0,64,76,48,44⟩⟩,
    ⟨⟨2,8,0,8,0,5⟩,⟨0,-455,0,-98,0,0,0,0,0,0,774,0,55,58,39,26⟩⟩,
    ⟨⟨3,9,0,5,4,0⟩,⟨0,-736,-2235,0,0,0,109,61,0,0,0,0,0,0,0,0⟩⟩ ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma cover440 : table440.map Row.y = types spec440 := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma check440 : test spec440 weights440 table440 = true := by
  rw [test,Bool.and_eq_true]
  constructor
  · decide +kernel
  apply checkStrip 10
  · decide +kernel
  apply checkStrip 10
  · decide +kernel
  apply checkStrip 11
  · decide +kernel
  apply checkStrip 12
  · decide +kernel
  apply checkStrip 14
  · decide +kernel
  apply checkStrip 16
  · decide +kernel
  apply checkStrip 19
  · decide +kernel
  apply checkStrip 25
  · decide +kernel
  decide +kernel

end TenSet.Charts

namespace TenSet.Charts

theorem prepared {B : Spec} (d : Ready B) : Certified B := by
  cases d with
  | c210 => exact ⟨weights210,table210,cover210,check210⟩
  | c220 => exact ⟨weights220,table220,cover220,check220⟩
  | c230 => exact ⟨weights230,table230,cover230,check230⟩
  | c240 => exact ⟨weights240,table240,cover240,check240⟩
  | c310 => exact ⟨weights310,table310,cover310,check310⟩
  | c320 => exact ⟨weights320,table320,cover320,check320⟩
  | c330 => exact ⟨weights330,table330,cover330,check330⟩
  | c340 => exact ⟨weights340,table340,cover340,check340⟩
  | c400 => exact ⟨weights400,table400,cover400,check400⟩
  | c410 => exact ⟨weights410,table410,cover410,check410⟩
  | c420 => exact ⟨weights420,table420,cover420,check420⟩
  | c431 => exact ⟨weights431,table431,cover431,check431⟩
  | c432 => exact ⟨weights432,table432,cover432,check432⟩
  | c440 => exact ⟨weights440,table440,cover440,check440⟩

end TenSet.Charts

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2.H1 := by
  intro G inst tf sat bot top degree ind cap sep lim H hc I sub ii ic X P Q xc big bal minD
  obtain ⟨C,e,rr,r4⟩ :=
    TenSet.onlyThree G tf sat bot top degree ind cap sep lim hc I sub ii ic xc big bal minD
  rw [e] at C rr r4
  obtain ⟨L,D,F⟩ := TenSet.Charts.classify C rr r4
  exact F.impossible (TenSet.Charts.prepared D)
