import OMAReductions.R_arxiv_2204_04299_R1_H2_R1_H2_R2
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# The six-factor case of the Brualdi and Busch et al. conjecture

The main declaration is `K6.six`. It is unconditional for k = 6 and all even n.
Credit: @planet-poler-egion
Mathematics, certificates and Lean formalization by Codex with GPT-6.3 Astra
Persistent Fast. Codex with GPT-6.3 Astra Persistent Standard performed the
post-merge verification and prepared the submission.
Registration by @lightsmite. The adjacent-shift reduction in PR #388235 imports
the step by @zxcipo753 and incorporates the switch from @Cameron-Lyons.
See James M. Shook, arXiv:2204.04299, Conjecture 1, and arXiv:2205.01645,
and Seacrest, arXiv:1508.00079, for the problem and previous bounds.
The method builds on alternating switches and on the public discussion of
row transfers (LTS note 2469005 by @bravehon8690 and the R2 reduction by
@Cameron-Lyons). This file makes no claim concerning k > 6.

The minimizing argument uses repeated edges in a packing of eight colors.
`Star.rectangle` and `Quartet.named` give a four-vertex obstruction.
`Named.panel` forces an eight-vertex configuration. `Panel.impossible` uses
32 replacement certificates, with matching degrees and coverage checked
in the kernel, and splits into the three possible kinds of paths.
-/

/-! Core definitions for the six matching packing argument. -/
namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
abbrev C := Fin 8
abbrev Pack (n : ℕ) := C → SimpleGraph (Fin n)
abbrev Mid (i : C) := i ≠ 0 ∧ i ≠ 7
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n

def pal (G : Pack n) (x y : V n) : Finset C := univ.filter fun i => (G i).Adj x y
abbrev mult (G : Pack n) (x y : V n) : ℕ := #(pal G x y)
def Gap (G : Pack n) (x y : V n) : Prop := x ≠ y ∧ pal G x y = ∅
def Dbl (G : Pack n) (x y : V n) : Prop := 2 ≤ mult G x y

variable {G H : Pack n} {u v x y : V n} {i j : C}
@[simp] lemma mem_pal : i ∈ pal G x y ↔ (G i).Adj x y := by simp [pal]
lemma pal_comm (G : Pack n) (x y : V n) : pal G x y = pal G y x := by
  ext i; rw [mem_pal,mem_pal,adj_comm]
@[simp] lemma pal_self (G : Pack n) (x : V n) : pal G x x = ∅ := by
  ext i; simp
lemma Gap.symm (h : Gap G x y) : Gap G y x :=
  ⟨h.1.symm, (pal_comm G y x).trans h.2⟩
lemma Gap.mz (h : Gap G x y) : mult G x y = 0 := card_eq_zero.mpr h.2
lemma Gap.avoid (h : Gap G x y) (t : C) : ¬ (G t).Adj x y := by
  rw [← mem_pal,h.2]; simp
lemma Dbl.symm (h : Dbl G x y) : Dbl G y x := by
  unfold Dbl mult; rw [pal_comm]; exact h
lemma Dbl.ne (h : Dbl G x y) : x ≠ y := by
  rintro rfl; simp [Dbl,mult] at h
lemma Dbl.notgap (h : Dbl G x y) : ¬ Gap G x y := by
  intro q; have := q.mz; unfold Dbl at h; omega
lemma Gap.ne_dbl (h : Gap G x y) (d : Dbl G x u) : y ≠ u := by
  rintro rfl;exact d.notgap h

structure Plan (n : ℕ) where
  size : V n → C → ℕ
  bal : ∀ x, size x 0 + size x 7 + 7 = n
  single : ∀ x i, Mid i → size x i = 1
abbrev rank (p : Plan n) (x : V n) := p.size x 0
variable {p : Plan n}
def Good (p : Plan n) (G : Pack n) :=
  ∀ (i : C) (x : V n), ((G i).neighborSet x).ncard = p.size x i
def holes (G : Pack n) : Finset (Sym2 (V n)) :=
  univ.filter (Sym2.lift ⟨Gap G, fun _ _ => propext ⟨Gap.symm,Gap.symm⟩⟩)
@[simp] lemma mem_holes : s(x,y) ∈ holes G ↔ Gap G x y := by
  simp [holes]
def wt (p : Plan n) (x : V n) := 3 ^ (n - rank p x)
def price (p : Plan n) : Sym2 (V n) → ℕ :=
  Sym2.lift ⟨fun x y => wt p x + wt p y,fun _ _ => Nat.add_comm ..⟩
@[simp] lemma price_pair : price p s(x,y) = wt p x + wt p y := rfl
def bill (p : Plan n) (G : Pack n) := ∑ s ∈ holes G, price p s
structure Best (p : Plan n) (G : Pack n) : Prop where
  good : Good p G
  low : ∀ H : Pack n, Good p H → #(holes G) ≤ #(holes H)
structure Star (p : Plan n) (G : Pack n) : Prop extends Best p G where
  lowpay : ∀ H : Pack n, Best p H → bill p G ≤ bill p H

theorem exists_star (z : ∃ G, Good p G) : ∃ G, Star p G := by
  obtain ⟨G,hG⟩ := z
  let T := univ.filter (Good p)
  obtain ⟨H,hH,h⟩ := exists_min_image T (fun K => #(holes K)) ⟨G, by simp [T,hG]⟩
  have hbest : Best p H := ⟨(mem_filter.mp hH).2,fun K hk => h K (by simp [T,hk])⟩
  let T' := univ.filter (Best p)
  obtain ⟨K,hK,h'⟩ := exists_min_image T' (bill p) ⟨H, by simp [T',hbest]⟩
  exact ⟨K,(mem_filter.mp hK).2,fun L hl => h' L (by simp [T',hl])⟩

lemma wt_gap (h : rank p x < rank p y) : 3 * wt p y ≤ wt p x := by
  unfold wt
  rw [Nat.mul_comm, ← Nat.pow_succ]
  have := p.bal y
  apply Nat.pow_le_pow_right (by decide)
  unfold rank at *;omega

lemma Best.same (b : Best p G) (h : Good p H) (hs : holes H ⊆ holes G) :
    holes H = holes G ∧ Best p H := by
  have e := eq_of_subset_of_card_le hs (b.low H h)
  exact ⟨e,h,fun K hk => by rw [e]; exact b.low K hk⟩
lemma Star.same (b : Star p G) (h : Good p H) (hs : holes H ⊆ holes G) :
    holes H = holes G ∧ Star p H := by
  obtain ⟨e,he⟩ := b.toBest.same h hs
  exact ⟨e,he,fun K hk => by unfold bill;rw [e];exact b.lowpay K hk⟩
lemma Best.noDelete (b : Best p G) (h : Good p H) (hs : holes H ⊆ holes G)
    (a : Gap G x y) (k : ¬Gap H x y) : False := by
  apply k; rw [← mem_holes,(b.same h hs).1,mem_holes];exact a

lemma Best.exchange (b : Best p G) (h : Good p H) {a d : Sym2 (V n)}
    (ha : a ∈ holes G) (hd : d ∉ holes G)
    (hs : holes H ⊆ insert d ((holes G).erase a)) :
    holes H = insert d ((holes G).erase a) ∧ Best p H := by
  have hda : d ∉ (holes G).erase a := fun t => hd (mem_of_mem_erase t)
  have e : #(insert d ((holes G).erase a)) = #(holes G) := by
    rw [card_insert_of_notMem hda,card_erase_add_one ha]
  have hs' := eq_of_subset_of_card_le hs (e.le.trans (b.low H h))
  exact ⟨hs',h,fun K hk => by rw [hs',e]; exact b.low K hk⟩

lemma Star.exchange (b : Star p G) (h : Good p H) {a d : Sym2 (V n)}
    (ha : a ∈ holes G) (hd : d ∉ holes G)
    (hs : holes H ⊆ insert d ((holes G).erase a)) : price p a ≤ price p d := by
  obtain ⟨e,k⟩ := b.toBest.exchange h ha hd hs
  have hda : d ∉ (holes G).erase a := fun t => hd (mem_of_mem_erase t)
  have b' := b.lowpay H k
  unfold bill at b'
  rw [e,sum_insert hda,← sum_erase_add _ _ ha] at b'
  omega

lemma Good.count (h : Good p G) (x : V n) (i : C) :
    #(univ.filter (fun y => (G i).Adj x y)) = p.size x i := by
  have e : (↑(univ.filter fun y => (G i).Adj x y) : Set (V n)) = (G i).neighborSet x := by
    ext y; simp
  rw [← Set.ncard_coe_finset,e,h]
lemma Good.mate (h : Good p G) (a : Mid i) (x : V n) : ∃! y, (G i).Adj x y :=
  by
    obtain ⟨y,e⟩ := Set.ncard_eq_one.mp ((h i x).trans (p.single x i a))
    simp only [← SimpleGraph.mem_neighborSet, e, Set.mem_singleton_iff]
    exact ⟨y,rfl,fun t q => q⟩
lemma Good.uniq (h : Good p G) (a : Mid i) (e : (G i).Adj x y)
    (f : (G i).Adj x u) : y = u :=
  (h.mate a x).unique e f

lemma Good.sum (h : Good p G) (x : V n) : ∑ y, mult G x y = n - 1 := by
  unfold mult pal
  simp only [card_filter]
  rw [sum_comm]
  simp_rw [← card_filter,h.count]
  have eq : (∑ i, p.size x i) = p.size x 0 + p.size x 7 + 6 := by
    have ex : (univ : Finset C) = {0,7,1,2,3,4,5,6} := by decide
    rw [ex]; simp [show p.size x 1 = 1 from p.single x _ (by decide),
       show p.size x 2 = 1 from p.single x _ (by decide),
       show p.size x 3 = 1 from p.single x _ (by decide),
       show p.size x 4 = 1 from p.single x _ (by decide),
       show p.size x 5 = 1 from p.single x _ (by decide),
       show p.size x 6 = 1 from p.single x _ (by decide)]
    omega
  have := p.bal x;omega

lemma Good.some_excess (h : Good p G) (g : Gap G x y) : ∃ u, Dbl G x u := by
  by_contra! bad
  let S : Finset (V n) := (univ.erase x).erase y
  have e : ∑ u ∈ S, mult G x u = n - 1 := by
    have a : y ∈ univ.erase x := by simp [g.1.symm]
    have b := sum_erase_add (univ.erase x) (mult G x) a
    rw [g.mz,Nat.add_zero] at b
    have c := sum_erase_add univ (mult G x) (mem_univ x)
    have h0 : mult G x x = 0 := by simp [mult]
    rw [h0,Nat.add_zero,h.sum] at c
    exact b.trans c
  have le : ∑ u ∈ S, mult G x u ≤ ∑ _u ∈ S, 1 := by
    apply sum_le_sum;intro u _
    have := bad u;unfold Dbl at this;omega
  have se : #S + 2 = n := by
    have a : y ∈ univ.erase x := by simp [g.1.symm]
    have := card_erase_add_one a
    have h' := card_erase_add_one (mem_univ x)
    rw [card_univ,Fintype.card_fin] at h'
    unfold S;omega
  rw [e,sum_const_nat (m := 1) (fun _ _ => rfl)] at le
  omega
end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

/-- A single exchange, decreasing us and vt and increasing ut and vs. -/
structure Edit (G H : Pack n) (u v s t : V n) (i : C) : Prop where
  ne : u ≠ v
  dif : s ≠ t
  loss : pal H u s = (pal G u s).erase i
  loss' : pal H v t = (pal G v t).erase i
  gain : pal H u t = insert i (pal G u t)
  gain' : pal H v s = insert i (pal G v s)
  keep : ∀ x y, s(x,y) ≠ s(u,s) → s(x,y) ≠ s(v,t) → s(x,y) ≠ s(u,t) →
    s(x,y) ≠ s(v,s) → pal H x y = pal G x y
  rest : ∀ j, j ≠ i → H j = G j

lemma Good.edit (h : Good p G)
    (hus : (G i).Adj u s) (hvt : (G i).Adj v t)
    (hut : ¬ (G i).Adj u t) (hvs : ¬ (G i).Adj v s)
    (nu : u ≠ t) (nv : v ≠ s) :
    ∃ H, Good p H ∧ Edit G H u v s t i := by
  have huv : u ≠ v := by rintro rfl;exact hvs hus
  have hst : s ≠ t := by rintro rfl;exact hut hus
  have h1 := hus.ne
  have h2 := hvt.ne
  obtain ⟨A,ha,he⟩ := OMA.R_arxiv_2204_04299_R1_H2_R1_H2_R2.LocalKundu.twoSwitch_isRealization
    (G := G i) (d := fun x => p.size x i) (h i) h1 nu huv hst nv.symm h2.symm
    hus hvt.symm hut (fun l => hvs l.symm)
  let H : Pack n := fun k => if k = i then A else G k
  have good : Good p H := by
    intro k x
    by_cases e : k = i
    · subst k; simp only [H,if_true];exact ha x
    · simpa only [H,if_neg e] using h k x
  have hp (x y : V n) (k : C) : k ∈ pal H x y ↔
      if k = i then (¬ (s(x,y) = s(u,s) ∨ s(x,y) = s(t,v))) ∧
        (s(x,y) = s(u,t) ∨ s(x,y) = s(s,v) ∨ k ∈ pal G x y) else k ∈ pal G x y := by
    by_cases e : k = i
    · subst k; simp only [mem_pal,H,if_true,he]
    · simp only [mem_pal,H,if_neg e]
  refine ⟨H,good,huv,hst,?_,?_,?_,?_,?_,?_⟩
  · ext k; rw [hp,mem_erase];split <;> grind
  · ext k; rw [hp,mem_erase];simp only [Sym2.eq_iff];split <;> grind
  · ext k; rw [hp,mem_insert];simp only [Sym2.eq_iff];split <;> grind
  · ext k; rw [hp,mem_insert];simp only [Sym2.eq_iff];split <;> grind
  · intro x y a b c d
    ext k;rw [hp];rw [Sym2.eq_swap (a := t) (b := v),Sym2.eq_swap (a := s) (b := v)]
    simp [a,b,c,d]
  · intro j hj;simp [H,hj]

lemma Edit.off (h : Edit G H u v s t i) (a : x ≠ u) (b : x ≠ v)
    (c : y ≠ u) (d : y ≠ v) : pal H x y = pal G x y :=
  h.keep x y (by simp [a,c]) (by simp [b,d])
    (by simp [a,c]) (by simp [b,d])

lemma Edit.away (h : Edit G H u v s t i) (a : s ≠ u) (b : s ≠ v)
    (c : t ≠ u) (d : t ≠ v) (e : y ≠ s) (f : y ≠ t) :
    pal H u y = pal G u y ∧ pal H v y = pal G v y := by
  constructor <;> apply h.keep <;> simp only [Ne,Sym2.eq_iff] <;> grind

lemma erase_ne (a : Dbl G u s) (l : (G i).Adj u s) : (pal G u s).erase i ≠ ∅ := by
  have h := card_erase_add_one (mem_pal.mpr l)
  intro e;rw [e,card_empty] at h;unfold Dbl mult at a;omega

lemma noGap_of_ne (h : pal G x y ≠ ∅) : ¬Gap G x y := fun g => h g.2

lemma Edit.only_loss (e : Edit G H u v s t i) (a : Dbl G u s) (l : (G i).Adj u s) :
    ∀ x y, Gap H x y → s(x,y) = s(v,t) ∨ Gap G x y := by
  intro x y g
  by_cases f : s(x,y) = s(v,t)
  · exact Or.inl f
  right
  have a1 : ¬ Gap H u s := noGap_of_ne (e.loss.symm ▸ erase_ne a l)
  have a2 : ¬ Gap H u t := noGap_of_ne (by rw [e.gain];simp)
  have a3 : ¬ Gap H v s := noGap_of_ne (by rw [e.gain'];simp)
  have p1 : s(x,y) ≠ s(u,s) := by
    intro p; rw [← mem_holes,p,mem_holes] at g; contradiction
  have p2 : s(x,y) ≠ s(u,t) := by
    intro p; rw [← mem_holes,p,mem_holes] at g; contradiction
  have p3 : s(x,y) ≠ s(v,s) := by
    intro p; rw [← mem_holes,p,mem_holes] at g; contradiction
  exact ⟨g.1,(e.keep x y p1 f p2 p3).symm.trans g.2⟩

lemma Edit.sub (e : Edit G H u v s t i) (a : Dbl G u s) (l : (G i).Adj u s)
    (b : Dbl G v t) (m : (G i).Adj v t) : holes H ⊆ holes G := by
  have h : ¬Gap H v t := noGap_of_ne (e.loss'.symm ▸ erase_ne b m)
  intro f
  induction f using Sym2.inductionOn with
  | _ x y =>
    rw [mem_holes,mem_holes]
    intro g
    rcases e.only_loss a l x y g with r|r
    · rw [← mem_holes,r,mem_holes] at g;contradiction
    exact r

lemma Best.shared (k : Best p G) (a : Dbl G u s) (b : Dbl G v t)
    (g : Gap G v s) (mi : Mid i) (l : (G i).Adj u s) (m : (G i).Adj v t) : False := by
  have uv := (g.symm.ne_dbl a.symm).symm
  have nu : u ≠ t := by
    intro e
    subst t; exact g.1 (k.good.uniq mi m.symm l)
  have hut : ¬ (G i).Adj u t := fun h => uv (k.good.uniq mi h.symm m.symm)
  obtain ⟨H,hH,e⟩ := k.good.edit l m hut (g.avoid i) nu g.1
  exact k.noDelete hH (e.sub a l b m) g (noGap_of_ne (by rw [e.gain'];simp))

lemma Edit.move (e : Edit G H u v s t i) (a : Dbl G u s) (l : (G i).Adj u s) :
    holes H ⊆ insert s(v,t) ((holes G).erase s(v,s)) := by
  intro f
  induction f using Sym2.inductionOn with
  | _ x y =>
    intro h
    have g := mem_holes.mp h
    have hvs : ¬Gap H v s := noGap_of_ne (by rw [e.gain'];simp)
    by_cases r : s(x,y) = s(v,t)
    · exact mem_insert.mpr (.inl r)
    refine mem_insert.mpr (.inr (mem_erase.mpr ⟨?_,mem_holes.mpr ((e.only_loss a l _ _ g).resolve_left r)⟩))
    intro f;rw [f,mem_holes] at h;contradiction


/-- One step of moving an excess/empty pair along two rows. -/
structure Rolled (p : Plan n) (G H : Pack n) (u v s t : V n) (i : C) : Prop
    extends Edit G H u v s t i where
  best : Best p H
  gaps : holes H = insert s(v,t) ((holes G).erase s(v,s))
  singleton : pal G v t = {i}
  nonzero : pal G u t ≠ ∅
  rep : Dbl H u t
  hole : Gap H v t

lemma Best.roll (k : Best p G) (a : Dbl G u s) (g : Gap G v s)
    (l : (G i).Adj u s) (m : (G i).Adj v t) (q : ¬(G i).Adj u t)
    (ht : t ≠ u) : ∃ H, Rolled p G H u v s t i := by
  obtain ⟨H,hH,e⟩ := k.good.edit l m q (g.avoid i) ht.symm g.1
  have no : s(v,t) ∉ holes G := by rw [mem_holes]; exact fun h => h.avoid i m
  obtain ⟨he,hb⟩ := k.exchange hH (mem_holes.mpr g) no (e.move a l)
  have hole : Gap H v t := by rw [← mem_holes,he]; simp
  have nz : pal G u t ≠ ∅ := by
    intro empt
    have h : s(u,t) ∈ holes G := mem_holes.mpr ⟨ht.symm,empt⟩
    have r : s(u,t) ≠ s(v,s) := by
      have := e.ne
      have := e.dif
      have := a.ne
      simp only [Ne,Sym2.eq_iff];grind
    have g' : Gap H u t := by
      rw [← mem_holes,he]
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨r,h⟩))
    exact (noGap_of_ne (by rw [e.gain];simp)) g'
  have eq : pal G v t = {i} := by
    have f := e.loss'.symm.trans hole.2
    rw [← insert_erase (mem_pal.mpr m),f];simp
  have rep : Dbl H u t := by
    unfold Dbl mult
    rw [e.gain,card_insert_of_notMem (mt mem_pal.mp q)]
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr nz)
    omega
  exact ⟨H,e,hb,he,eq,nz,rep,hole⟩

end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

/-- Directed site step through a single color. -/
def Arc (G : Pack n) (u v s t : V n) (i : C) : Prop :=
  (G i).Adj u s ∧ ¬(G i).Adj v s ∧ (G i).Adj v t ∧ ¬(G i).Adj u t ∧ t ≠ u
abbrev Path (G : Pack n) (u v : V n) (f : C → Prop) :=
  Relation.ReflTransGen (fun s t => ∃ i, f i ∧ Arc G u v s t i)
structure Reached (p : Plan n) (G : Pack n) (u v s t : V n) (f : C → Prop)
    (A : Set (V n)) : Prop where
  quality : t ≠ s → pal G u t ≠ ∅ ∧ ∃ i, f i ∧ pal G v t = {i}
  witness : ∃ H, Best p H ∧ Dbl H u t ∧ Gap H v t ∧ pal G u t ⊆ pal H u t ∧
    holes H = insert s(v,t) ((holes G).erase s(v,s)) ∧
    (∀ z ∈ A, z ≠ t → pal H u z = pal G u z ∧ pal H v z = pal G v z) ∧
    (∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v → pal H x y = pal G x y)

variable {A B : Set (V n)} {f : C → Prop}
lemma Reached.shrink (h : Reached p G u v s t f A) (h' : B ⊆ A) :
    Reached p G u v s t f B := by
  obtain ⟨H,b,d,g,o,e,k,l⟩ := h.witness
  exact ⟨h.quality,H,b,d,g,o,e,fun z a => k z (h' a),l⟩

lemma Reached.step (g0 : Gap G v s) (_hu : u ≠ v)
    (h : Reached p G u v s x f (insert t A)) (hi : f i) (z : Arc G u v x t i)
    (ha : x ∉ A) : Reached p G u v s t f A := by
  obtain ⟨H,b,d,g,o,e,k,l⟩ := h.witness
  obtain ⟨e1,e2,e3,e4,e5⟩ := z
  have hxt : x ≠ t := fun eq => e4 (eq ▸ e1)
  obtain ⟨et,et'⟩ := k t (Set.mem_insert t A) hxt.symm
  have hs : t ≠ s := by rintro rfl;exact g0.avoid _ e3
  have start : (H i).Adj u x := mem_pal.mp (o (mem_pal.mpr e1))
  obtain ⟨K,r⟩ := b.roll d g start
    (show (H i).Adj v t by rw [← mem_pal,et',mem_pal];exact e3)
    (show ¬ (H i).Adj u t by rw [← mem_pal,et,mem_pal];exact e4) e5
  refine ⟨fun _ => ⟨by rw [← et];exact r.nonzero,i,hi,by rw [← et'];exact r.singleton⟩,
    K,r.best,r.rep,r.hole,?_,?_,?_,?_⟩
  · rw [r.gain,et];exact subset_insert _ _
  · rw [r.gaps,e]
    have hdel : s(v,x) ∉ (holes G).erase s(v,s) := by
      by_cases eq : x = s
      · rw [eq];simp
      rw [mem_erase,mem_holes]
      obtain ⟨i,_,q⟩ := (h.quality eq).2
      rintro ⟨_,w⟩
      have := w.2;rw [q] at this;simp at this
    rw [erase_insert hdel]
  · intro z hz hzt
    obtain ⟨p1,p2⟩ := k z (Set.mem_insert_of_mem _ hz) (by rintro rfl;contradiction)
    obtain ⟨q1,q2⟩ := r.toEdit.away e1.ne.symm g.1.symm e5 e3.ne.symm
      (by rintro rfl;contradiction : z ≠ x) hzt
    exact ⟨q1.trans p1,q2.trans p2⟩
  · intro a b ha hb hc hd
    exact (r.toEdit.off ha hb hc hd).trans (l a b ha hb hc hd)

lemma Best.reachPrefix (k : Best p G) (d : Dbl G u s) (g : Gap G v s)
    (h : Path G u v f s t) (A : Set (V n)) :
    ∃ x, (x = t ∨ x ∈ A) ∧ Reached p G u v s x f A := by
  induction h generalizing A with
  | refl =>
    exact ⟨_,.inl rfl,fun hn => (hn rfl).elim,G,k,d,g,Subset.rfl,
      (insert_erase (mem_holes.mpr g)).symm,fun _ _ _ => ⟨rfl,rfl⟩,fun _ _ _ _ _ _ => rfl⟩
  | @tail x y r a ih =>
    obtain ⟨w,hw,h⟩ := ih (insert y A)
    have sub : Reached p G u v s w f A := h.shrink (Set.subset_insert ..)
    by_cases ha : w ∈ A
    · exact ⟨_,.inr ha,sub⟩
    by_cases hb : w = y
    · exact ⟨_,.inl hb,sub⟩
    have he : w = x := hw.resolve_right (by simpa [hb] using ha)
    subst w
    obtain ⟨i,f,z⟩ := a
    exact ⟨_,.inl rfl,h.step g (g.symm.ne_dbl d.symm).symm f z ha⟩

lemma Best.reach (k : Best p G) (d : Dbl G u s) (g : Gap G v s)
    (h : Path G u v f s t) : Reached p G u v s t f ∅ := by
  obtain ⟨w,hw,c⟩ := k.reachPrefix d g h ∅
  obtain rfl : w = t := hw.resolve_right (by simp)
  exact c

abbrev Full (G : Pack n) (u v : V n) := Path G u v (fun _ => True)
abbrev MP (G : Pack n) (u v : V n) := Path G u v Mid
def useAt (G : Pack n) (u v x : V n) (i : C) :=
  (G i).Adj u x ∧ ¬ (G i).Adj v x
lemma Path.wide (h : Path G u v f s t) : Full G u v s t := by
  induction h with
  | refl => exact .refl
  | tail _ a ih =>
    obtain ⟨k,_,z⟩ := a
    exact ih.tail ⟨k,trivial,z⟩
lemma Best.no_cross (k : Best p G) (d : Dbl G u s) (g : Gap G v s)
    (q : Gap G u t) (a : Dbl G v t) (h : Path G u v f s t) : False := by
  have e := (k.reach d g h).quality (g.ne_dbl a).symm
  exact e.1 q.2

end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

variable {f : C → Prop} {S : Finset (V n)}
def zone (G : Pack n) (u v s : V n) (f : C → Prop) :=
  univ.filter (Path G u v f s)
@[simp] lemma mem_zone : x ∈ zone G u v s f ↔ Path G u v f s x := by simp [zone]
lemma zero_zone (G : Pack n) (u v s : V n) (f : C → Prop) : s ∈ zone G u v s f :=
  mem_zone.mpr .refl
lemma Path.ne (h : Path G u v f s t) (a : Dbl G u s) (g : Gap G v s) : t ≠ u ∧ t ≠ v := by
  cases h with
  | refl => exact ⟨a.ne.symm,g.1.symm⟩
  | tail _ b =>
    obtain ⟨i,_,_,_,e,_,n⟩ := b
    exact ⟨n,e.ne.symm⟩

def hits (G : Pack n) (u : V n) (S : Finset (V n)) (i : C) :=
  #(S.filter ((G i).Adj u))

lemma hits_cut (G : Pack n) (u : V n) (S : Finset (V n)) (i : C) :
    hits G u S i + hits G u Sᶜ i = hits G u univ i := by
  unfold hits
  simp only [card_filter]
  exact sum_add_sum_compl _ _

lemma hits_or (k : Good p G) (d : Dbl G u s) (g : Gap G v s)
    (hi : f i) (a : Path G u v f s x) (h : useAt G u v x i) :
    hits G u (zone G u v s f) i + p.size v i ≤ hits G v (zone G u v s f) i + p.size u i := by
  let S := zone G u v s f
  have out : hits G v Sᶜ i ≤ hits G u Sᶜ i := by
    unfold hits
    apply card_le_card_of_injOn (Equiv.swap u v) _ (Equiv.swap u v).injective.injOn
    intro t ht
    obtain ⟨ht,ad⟩ := mem_filter.mp ht
    by_cases he : t = u
    · subst t
      rw [Equiv.swap_apply_left]
      refine mem_filter.mpr ⟨mem_compl.mpr (fun r => ((mem_zone.mp r).ne d g).2 rfl),ad.symm⟩
    rw [Equiv.swap_apply_of_ne_of_ne he ad.ne.symm]
    refine mem_filter.mpr ⟨ht,?_⟩
    by_contra hn
    exact (mem_compl.mp ht) (mem_zone.mpr (a.tail ⟨i,hi,h.1,h.2,ad,hn,he⟩))
  have hu := hits_cut G u S i
  have hv := hits_cut G v S i
  have hu' : hits G u univ i = p.size u i := k.count u i
  have hv' : hits G v univ i = p.size v i := k.count v i
  change hits G u S i + _ ≤ hits G v S i + _
  omega

lemma hits_no (h : ¬∃ x, Path G u v f s x ∧ useAt G u v x i) :
    hits G u (zone G u v s f) i ≤ hits G v (zone G u v s f) i := by
  apply card_le_card
  intro y hy
  obtain ⟨m,l⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨m, Classical.byContradiction fun q => h ⟨y,mem_zone.mp m,l,q⟩⟩

lemma hits_mid (k : Good p G) (d : Dbl G u s) (g : Gap G v s)
    (hi : f i) (mi : Mid i) :
    hits G u (zone G u v s f) i ≤ hits G v (zone G u v s f) i := by
  by_cases h : ∃ x, Path G u v f s x ∧ useAt G u v x i
  · obtain ⟨x,hx,hm⟩ := h
    have e := hits_or k d g hi hx hm
    rw [p.single v i mi,p.single u i mi] at e; omega
  exact hits_no h

lemma hits_sum (G : Pack n) (u : V n) (S : Finset (V n)) :
    ∑ i, hits G u S i = ∑ y ∈ S, mult G u y := by
  unfold hits mult pal
  simp only [card_filter]
  exact sum_comm

lemma hits_parts (G : Pack n) (u : V n) (S : Finset (V n)) :
    ∑ i, hits G u S i = (∑ i ∈ univ.filter Mid, hits G u S i) +
      hits G u S 0 + hits G u S 7 := by
  have e : (univ : Finset C) = insert 7 (insert 0 (univ.filter Mid)) := by decide
  conv_lhs => rw [e]
  rw [sum_insert (by decide),sum_insert (by decide)]
  omega

lemma hits_gap (k : Best p G) (d : Dbl G u s) (g : Gap G v s)
    (hf : ∀ i, Mid i → f i) :
    let S := zone G u v s f
    hits G v S 0 + hits G v S 7 + mult G u s ≤ hits G u S 0 + hits G u S 7 := by
  let S := zone G u v s f
  have m : s ∈ S := zero_zone .. 
  have md : (∑ i ∈ univ.filter Mid, hits G u S i) ≤ ∑ i ∈ univ.filter Mid, hits G v S i := by
    apply sum_le_sum
    intro i hi
    have mi := (mem_filter.mp hi).2
    exact hits_mid k.good d g (hf i mi) mi
  have e : ∑ x ∈ S.erase s, mult G v x ≤ ∑ x ∈ S.erase s, mult G u x := by
    apply sum_le_sum
    intro t ht
    obtain ⟨hn,ht⟩ := mem_erase.mp ht
    obtain ⟨q,i,_,eq⟩ := (k.reach d g (mem_zone.mp ht)).quality hn
    unfold mult
    rw [eq,card_singleton]
    exact card_pos.mpr (nonempty_iff_ne_empty.mpr q)
  have a := hits_parts G u S
  have b := hits_parts G v S
  rw [hits_sum,← sum_erase_add _ _ m] at a b
  rw [g.mz] at b
  change hits G v S 0 + hits G v S 7 + _ ≤ hits G u S 0 + hits G u S 7
  omega

/-- A repeated edge and an empty edge with a common endpoint orient the
reachable neutral colors, with a gap of at least two. -/
lemma Best.sign (k : Best p G) (d : Dbl G u s) (g : Gap G v s) :
   (rank p v + 2 ≤ rank p u ∧ ¬ ∃ x, Full G u v s x ∧ useAt G u v x 7) ∨
   (rank p u + 2 ≤ rank p v ∧ ¬ ∃ x, Full G u v s x ∧ useAt G u v x 0) := by
  let f : C → Prop := fun _ => True
  let S := zone G u v s f
  have e := hits_gap k d g (f := f) (fun _ _ => trivial)
  change hits G v S 0 + hits G v S 7 + mult G u s ≤ hits G u S 0 + hits G u S 7 at e
  have hu := p.bal u
  have hv := p.bal v
  have dd : 2 ≤ mult G u s := d
  unfold rank
  by_cases h : ∃ x, Full G u v s x ∧ useAt G u v x 0
  · obtain ⟨x,hx,hm⟩ := h
    have h0 := hits_or k.good d g (f := f) trivial hx hm
    change hits G u S 0 + _ ≤ hits G v S 0 + _ at h0
    have hn : ¬ ∃ x, Full G u v s x ∧ useAt G u v x 7 := by
      rintro ⟨y,hy,hm'⟩
      have h7 := hits_or k.good d g (f := f) trivial hy hm'
      change hits G u S 7 + _ ≤ hits G v S 7 + _ at h7
      omega
    have h7 : hits G u S 7 ≤ hits G v S 7 := hits_no hn
    exact .inl ⟨by omega,hn⟩
  have h0 : hits G u S 0 ≤ hits G v S 0 := hits_no h
  have h7 : hits G u S 7 + p.size v 7 ≤ hits G v S 7 + p.size u 7 := by
    by_cases j : ∃ x, Full G u v s x ∧ useAt G u v x 7
    · obtain ⟨x,hx,hm⟩ := j
      exact hits_or k.good d g (f := f) trivial hx hm
    have : hits G u S 7 ≤ hits G v S 7 := hits_no j
    omega
  exact .inr ⟨by omega,h⟩
end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

lemma Best.sign0 (k : Best p G) (d : Dbl G u s) (g : Gap G v s)
    (z : (G 0).Adj u s) : rank p v + 2 ≤ rank p u := by
  exact (k.sign d g).resolve_right (fun q => q.2 ⟨_,.refl,z,g.avoid 0⟩) |>.1

lemma Best.sign7 (k : Best p G) (d : Dbl G u s) (g : Gap G v s)
    (z : (G 7).Adj u s) : rank p u + 2 ≤ rank p v := by
  exact (k.sign d g).resolve_left (fun q => q.2 ⟨_,.refl,z,g.avoid 7⟩) |>.1

lemma Best.oneMid (k : Best p G) (d : Dbl G u s) (g : Gap G v s) :
    ∃ i, Mid i ∧ (G i).Adj u s := by
  by_contra! no
  rcases k.sign d g with h|h
  · have e : pal G u s ⊆ {0} := by
      intro i hi
      rw [mem_singleton]
      have a := mem_pal.mp hi
      by_contra f
      have z : i = 7 := Classical.byContradiction fun y => no i ⟨f,y⟩ a
      subst i; exact h.2 ⟨_,.refl,a,g.avoid 7⟩
    have m := card_le_card e
    unfold Dbl mult at d;rw [card_singleton] at m;omega
  · have e : pal G u s ⊆ {7} := by
      intro i hi
      rw [mem_singleton]
      have a := mem_pal.mp hi
      by_contra f
      have z : i = 0 := Classical.byContradiction fun y => no i ⟨y,f⟩ a
      subst i; exact h.2 ⟨_,.refl,a,g.avoid 0⟩
    have m := card_le_card e
    unfold Dbl mult at d;rw [card_singleton] at m;omega

lemma Best.terminalHigh (k : Best p G) (d : Dbl G u s) (g : Gap G v s)
    (q : Gap G u t) (r : MP G u v s x) (z : (G 0).Adj u x) :
    rank p t + 2 ≤ rank p x := by
  obtain ⟨H,hb,hd,_,hk,he,_⟩ := (k.reach d g r).witness
  have gn := (g.symm.ne_dbl d.symm).symm
  have hn : s(u,t) ≠ s(v,s) := by
    have := d.ne
    simp only [Ne,Sym2.eq_iff];grind
  have q' : Gap H u t := by
    rw [← mem_holes,he];exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hn,mem_holes.mpr q⟩))
  exact hb.sign0 hd.symm q'.symm (mem_pal.mp (hk (mem_pal.mpr z))).symm

lemma Best.terminalLow (k : Best p G) (d : Dbl G u s) (g : Gap G v s)
    (q : Gap G u t) (r : MP G u v s x) (z : (G 7).Adj u x) :
    rank p x + 2 ≤ rank p t := by
  obtain ⟨H,hb,hd,_,hk,he,_⟩ := (k.reach d g r).witness
  have gn := (g.symm.ne_dbl d.symm).symm
  have hn : s(u,t) ≠ s(v,s) := by
    have := d.ne
    simp only [Ne,Sym2.eq_iff];grind
  have q' : Gap H u t := by
    rw [← mem_holes,he];exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hn,mem_holes.mpr q⟩))
  exact hb.sign7 hd.symm q'.symm (mem_pal.mp (hk (mem_pal.mpr z))).symm

def exits (G : Pack n) (u v s : V n) (i : C) :=
  (zone G u v s Mid).filter ((G i).Adj u)
@[simp] lemma mem_exits : x ∈ exits G u v s i ↔ MP G u v s x ∧ (G i).Adj u x := by
  simp [exits,MP]

lemma Best.neutralFree (k : Best p G) (d : Dbl G u s) (g : Gap G v s)
    (r : MP G u v s x) (q : ¬ Mid i) : ¬ (G i).Adj v x := by
  by_cases e : x = s
  · subst x;exact g.avoid i
  obtain ⟨j,jm,eq⟩ := ((k.reach d g r).quality e).2
  rw [← mem_pal,eq,mem_singleton]
  intro f;subst j;contradiction

lemma Best.forbid7 (k : Best p G) (d : Dbl G u s) (g : Gap G v s)
    (hr : rank p v ≤ rank p u) (r : MP G u v s x) : ¬(G 7).Adj u x := by
  intro a
  rcases k.sign d g with h|h
  · exact h.2 ⟨x,r.wide,a,k.neutralFree d g r (by decide)⟩
  omega

lemma Best.forbid0 (k : Best p G) (d : Dbl G u s) (g : Gap G v s)
    (hr : rank p u ≤ rank p v) (r : MP G u v s x) : ¬(G 0).Adj u x := by
  intro a
  rcases k.sign d g with h|h
  · omega
  exact h.2 ⟨x,r.wide,a,k.neutralFree d g r (by decide)⟩

lemma Best.exitCount0 (k : Best p G) (d : Dbl G u s) (g : Gap G v s)
    (hr : rank p v ≤ rank p u) :
    mult G u s ≤ #(exits G u v s 0) := by
  have e := hits_gap k d g (f := Mid) (fun _ h => h)
  have q : hits G u (zone G u v s Mid) 7 = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨r,z⟩ := mem_filter.mp hx
    exact k.forbid7 d g hr (mem_zone.mp r) z
  change mult G u s ≤ hits G u (zone G u v s Mid) 0
  dsimp only at e; omega
lemma Best.exitCount7 (k : Best p G) (d : Dbl G u s) (g : Gap G v s)
    (hr : rank p u ≤ rank p v) :
    mult G u s ≤ #(exits G u v s 7) := by
  have e := hits_gap k d g (f := Mid) (fun _ h => h)
  have q : hits G u (zone G u v s Mid) 0 = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨r,z⟩ := mem_filter.mp hx
    exact k.forbid0 d g hr (mem_zone.mp r) z
  change mult G u s ≤ hits G u (zone G u v s Mid) 7
  dsimp only at e; omega

def Pure (G : Pack n) (u s : V n) := ∀ i, (G i).Adj u s → Mid i
lemma Pure.symm (h : Pure G u s) : Pure G s u := fun i e => h i e.symm
lemma Pure.no0 (h : Pure G u s) : ¬(G 0).Adj u s := fun a => (h 0 a).1 rfl
lemma Pure.no7 (h : Pure G u s) : ¬(G 7).Adj u s := fun a => (h 7 a).2 rfl
lemma Best.pure (k : Best p G) (d : Dbl G u s) (g : Gap G v s)
    (q : Gap G u t) (hr : rank p u < rank p v) (hr' : rank p t < rank p s) :
    Pure G u s := by
  intro i hi
  constructor
  · intro e;subst i
    have := k.sign0 d g hi; omega
  · intro e;subst i
    have := k.sign7 d.symm q.symm hi.symm;omega

lemma Star.upward (k : Star p G) (d : Dbl G u s) (g : Gap G v s)
    (q : Gap G u t)
    (hi : rank p v ≤ rank p u) (r : rank p s ≤ rank p t) : False := by
  have h := k.toBest.exitCount0 d g hi
  have d' : 2 ≤ mult G u s := d
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(exits G u v s 0) by omega)
  obtain ⟨p1,p2⟩ := mem_exits.mp hx
  have hi := k.toBest.terminalHigh d g q p1 p2
  have hs : s ≠ x := by intro eq;rw [eq] at r;omega
  obtain ⟨H,hb,hd,gh,hk,he,_⟩ := (k.toBest.reach d g p1).witness
  have h0 : s(v,x) ∉ holes G := by
    obtain ⟨i,_,h⟩ := ((k.toBest.reach d g p1).quality hs.symm).2
    rw [mem_holes];exact noGap_of_ne (by rw [h];simp)
  have y := k.exchange hb.good (mem_holes.mpr g) h0 he.le
  simp only [price_pair] at y
  have m := wt_gap (p := p) (x := s) (y := x) (by omega)
  have pos : 0 < wt p x := by unfold wt;exact pow_pos (by decide) _
  omega
end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

variable {S : Finset (V n)}
/-- The matching of color i crosses S exactly in a–u (a on the inside). -/
structure Cut (G : Pack n) (i : C) (S : Finset (V n)) (a u : V n) : Prop where
  inS : a ∈ S
  outS : u ∉ S
  edge : (G i).Adj a u
  only : ∀ x ∈ S, ∀ y ∉ S, (G i).Adj x y → x = a ∧ y = u

lemma Cut.flip (h : Cut G i S a u) : Cut G i Sᶜ u a := by
  refine ⟨mem_compl.mpr h.outS,fun t => mem_compl.mp t h.inS,h.edge.symm,?_⟩
  intro x hx y hy e
  simp only [mem_compl,not_not] at hx hy
  exact (h.only _ hy _ hx e.symm).symm

lemma Cut.singleton (g : Good p G) (m : Mid i) (e : (G i).Adj a u) :
    Cut G i {a} a u := by
  refine ⟨by simp,by simp [e.ne.symm],e,?_⟩
  intro x hx y _ d
  obtain rfl : x = a := mem_singleton.mp hx
  exact ⟨rfl,g.uniq m d e⟩

def sew (X Y : SimpleGraph (V n)) (S : Finset (V n)) (a z : V n) (haz : a ≠ z) :
    SimpleGraph (V n) where
  Adj x y := (x ∈ S ∧ y ∈ S ∧ X.Adj x y) ∨ (x ∉ S ∧ y ∉ S ∧ Y.Adj x y) ∨
    (x = a ∧ y = z) ∨ (x = z ∧ y = a)
  symm := ⟨by
    intro x y h
    rcases h with h|h|h|h
    · exact .inl ⟨h.2.1,h.1,h.2.2.symm⟩
    · exact .inr (.inl ⟨h.2.1,h.1,h.2.2.symm⟩)
    · exact .inr (.inr (.inr h.symm))
    · exact .inr (.inr (.inl h.symm))⟩
  loopless := ⟨by
    intro x
    rintro (h|h|h|h)
    · exact h.2.2.ne rfl
    · exact h.2.2.ne rfl
    · exact haz (h.1.symm.trans h.2)
    · exact haz (h.2.symm.trans h.1)⟩

lemma Cut.ne {y : V n} (q : Cut G i S a u) (hy : y ∉ S) : a ≠ y :=
  fun e => hy (e ▸ q.inS)
lemma cut_internal (q : Cut G i S a u) (r : Cut G j S b v)
    (hx : x ∈ S) (y : V n) :
    (sew (G i) (G j) S a v (q.ne r.outS)).Adj x y ↔
      (y ∈ S ∧ (G i).Adj x y) ∨ (x = a ∧ y = v) := by
  have e : x ≠ v := fun he => r.outS (he ▸ hx)
  simp [sew,hx,e]

lemma Cut.hasInside (g : Good p G) (m : Mid i) (q : Cut G i S a u)
    (hx : x ∈ S) : ∃! y, (y ∈ S ∧ (G i).Adj x y) ∨ (x = a ∧ y = v) := by
  by_cases e : x = a
  · subst x
    refine ⟨v, .inr ⟨rfl,rfl⟩,?_⟩
    intro y hy
    rcases hy with h|h
    · have eq := g.uniq m h.2 q.edge
      exact (q.outS (eq ▸ h.1)).elim
    exact h.2
  obtain ⟨y,h,hy⟩ := g.mate m x
  have mem : y ∈ S := Classical.byContradiction fun l => e (q.only x hx y l h).1
  exact ⟨y,.inl ⟨mem,h⟩,fun z r => hy z ((r.resolve_right fun f => e f.1).2)⟩

lemma sew_degree (g : Good p G) (mi : Mid i) (mj : Mid j) (q : Cut G i S a u)
    (r : Cut G j S b v) (x : V n) :
    ((sew (G i) (G j) S a v (q.ne r.outS)).neighborSet x).ncard = 1 := by
  apply Set.ncard_eq_one.mpr
  by_cases hx : x ∈ S
  · obtain ⟨w,hw,hu⟩ := Cut.hasInside (v := v) g mi q hx
    refine ⟨w,?_⟩
    ext y;rw [mem_neighborSet,cut_internal q r hx,Set.mem_singleton_iff]
    exact ⟨hu y,fun e => e.symm ▸ hw⟩
  obtain ⟨w,hw,hu⟩ := Cut.hasInside (v := a) g mj r.flip (mem_compl.mpr hx)
  have hxa : x ≠ a := fun e => hx (e.symm ▸ q.inS)
  refine ⟨w,?_⟩
  ext y
  rw [mem_neighborSet,Set.mem_singleton_iff]
  simp only [mem_compl] at hw hu
  simp only [sew,hx,hxa,not_false_eq_true,false_and,true_and,false_or]
  exact ⟨hu y,fun e => e.symm ▸ hw⟩

def toggled (q : Cut G i S a u) (r : Cut G j S b v) : Pack n :=
  fun k =>
    if k = i then sew (G j) (G i) S b u (r.ne q.outS)
    else if k = j then sew (G i) (G j) S a v (q.ne r.outS)
    else G k

lemma Good.toggle (g : Good p G) (mi : Mid i) (mj : Mid j)
    (q : Cut G i S a u) (r : Cut G j S b v) : Good p (toggled q r) := by
  intro k x
  by_cases e : k = i
  · subst k; rw [p.single x i mi];simp only [toggled,if_true];exact sew_degree g mj mi r q x
  by_cases f : k = j
  · subst k; rw [p.single x j mj];simp only [toggled,if_neg e,if_true];exact sew_degree g mi mj q r x
  simp only [toggled,if_neg e,if_neg f];exact g k x

lemma toggle_left (q : Cut G i S a u) (r : Cut G j S b v) :
    (toggled q r i).Adj b u := by simp [toggled,sew]
lemma toggle_right (q : Cut G i S a u) (r : Cut G j S b v) (ne : i ≠ j) :
    (toggled q r j).Adj a v := by simp [toggled,sew,ne.symm]
lemma toggle_rest (q : Cut G i S a u) (r : Cut G j S b v)
    {k : C} (a : k ≠ i) (b : k ≠ j) : toggled q r k = G k := by simp [toggled,a,b]

lemma toggle_inside (q : Cut G i S a u) (r : Cut G j S b v) (ne : i ≠ j)
    (hx : x ∈ S) (hy : y ∈ S) :
    pal (toggled q r) x y = (pal G x y).map (Equiv.swap i j).toEmbedding := by
  have hx1 := q.outS
  have hx2 := r.outS
  have e : x ≠ u := by grind
  have f : x ≠ v := by grind
  have e' : y ≠ u := by grind
  have f' : y ≠ v := by grind
  ext k
  rw [mem_map_equiv,mem_pal,mem_pal]
  by_cases a : k = i
  · subst k; simp [toggled,sew,hx,hy,e,e']
  by_cases b : k = j
  · subst k; simp [toggled,sew,hx,hy,ne.symm,f,f']
  simp [toggled,a,b,Equiv.swap_apply_of_ne_of_ne]

lemma toggle_outside (q : Cut G i S a u) (r : Cut G j S b v)
    (hx : x ∉ S) (hy : y ∉ S) : pal (toggled q r) x y = pal G x y := by
  have h := q.inS;have h' := r.inS
  have e : x ≠ a := by grind
  have f : x ≠ b := by grind
  have e' : y ≠ a := by grind
  have f' : y ≠ b := by grind
  ext k; rw [mem_pal,mem_pal]
  by_cases a : k = i
  · subst k;simp [toggled,sew,hx,hy,f,f']
  by_cases b : k = j
  · subst k;simp [toggled,sew,hx,hy,a,e,e']
  simp [toggled,a,b]


def inc (G : Pack n) (i : C) (x y : V n) : ℕ := if (G i).Adj x y then 1 else 0
lemma mult_two (nq : i ≠ j) (G : Pack n) (x y : V n) :
    mult G x y = (∑ t ∈ (univ.erase i).erase j, inc G t x y) +
      inc G j x y + inc G i x y := by
  rw [sum_erase_add _ _ (by simp [nq.symm] : j ∈ (univ : Finset C).erase i),
    sum_erase_add _ _ (mem_univ i)]
  unfold mult pal;rw [card_filter];rfl

lemma mult_compare (nq : i ≠ j) (rest : ∀ t, t ≠ i → t ≠ j → H t = G t)
    (x y : V n) : mult H x y + inc G i x y + inc G j x y =
      mult G x y + inc H i x y + inc H j x y := by
  have h : (∑ t ∈ (univ.erase i).erase j, inc H t x y) =
      ∑ t ∈ (univ.erase i).erase j, inc G t x y := by
    apply sum_congr rfl
    intro t ht
    rw [mem_erase,mem_erase] at ht
    unfold inc;rw [rest t ht.2.1 ht.1]
  rw [mult_two nq H,mult_two nq G,h];omega

def key (x y a u : V n) : ℕ := if s(x,y) = s(a,u) then 1 else 0
lemma key_flip (x y a u : V n) : key x y a u = key y x a u := by
  unfold key;rw [Sym2.eq_swap (a := x)]
@[simp] lemma key_refl (x y : V n) : key x y x y = 1 := by simp [key]
lemma key_zero (h : s(x,y) ≠ s(a,u)) : key x y a u = 0 := by simp [key,h]

lemma Cut.inc_cross (q : Cut G i S a u) (hx : x ∈ S) (hy : y ∉ S) :
    inc G i x y = key x y a u := by
  have n : x ≠ u := by intro e;exact q.outS (e ▸ hx)
  have e : (G i).Adj x y ↔ (x=a ∧ y=u) := by
    refine ⟨q.only x hx y hy,?_⟩
    rintro ⟨rfl,rfl⟩;exact q.edge
  unfold inc key
  simp only [Sym2.eq_iff,e,n,false_and,or_false]

lemma toggle_delta (q : Cut G i S a u) (r : Cut G j S b v) (ne : i ≠ j) (x y : V n) :
    mult (toggled q r) x y + key x y a u + key x y b v =
      mult G x y + key x y b u + key x y a v := by
  have same (x y : V n) (hx : x ∈ S ↔ y ∈ S) :
      mult (toggled q r) x y + key x y a u + key x y b v =
      mult G x y + key x y b u + key x y a v := by
    have hm : mult (toggled q r) x y = mult G x y := by
      unfold mult
      by_cases h : x ∈ S
      · rw [toggle_inside q r ne h (hx.mp h),card_map]
      rw [toggle_outside q r h (mt hx.mpr h)]
    have no (w z : V n) (hw : w ∈ S) (hz : z ∉ S) : key x y w z = 0 := by
      apply key_zero; simp only [Ne,Sym2.eq_iff];grind
    rw [hm,no a u q.inS q.outS,no b v r.inS r.outS,no b u r.inS q.outS,no a v q.inS r.outS]
  have cross (x y : V n) (hx : x ∈ S) (hy : y ∉ S) :
      mult (toggled q r) x y + key x y a u + key x y b v =
      mult G x y + key x y b u + key x y a v := by
    have h := mult_compare ne (G := G) (H := toggled q r)
      (fun _ a b => toggle_rest q r a b) x y
    rw [q.inc_cross hx hy,r.inc_cross hx hy] at h
    have e : x ≠ u := fun w => q.outS (w ▸ hx)
    have f : x ≠ v := fun w => r.outS (w ▸ hx)
    have e1 : inc (toggled q r) i x y = key x y b u := by
      unfold inc key
      simp [toggled,sew,hx,hy,e]
    have e2 : inc (toggled q r) j x y = key x y a v := by
      unfold inc key
      simp [toggled,sew,hx,hy,f,ne.symm]
    rwa [e1,e2] at h
  by_cases h : x ∈ S
  · by_cases e : y ∈ S
    · exact same _ _ (iff_of_true h e)
    exact cross _ _ h e
  by_cases e : y ∈ S
  · have d := cross y x e h
    unfold mult at *
    rw [pal_comm _ x y,pal_comm G x y,key_flip x y a u,key_flip x y b v,
        key_flip x y b u,key_flip x y a v]
    exact d
  exact same _ _ (iff_of_false h e)

end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

lemma Gap.nz (h : x ≠ y) (k : ¬Gap G x y) : 0 < mult G x y :=
  Nat.pos_of_ne_zero (fun q => k ⟨h,card_eq_zero.mp q⟩)
lemma keyD (d : Dbl G a u) (e : s(x,y) = s(a,u)) : 2 ≤ mult G x y := by
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact d
  · exact d.symm
lemma keygap (d : Gap G a u) (e : s(x,y) = s(a,u)) : mult G x y = 0 := by
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact d.mz
  · exact d.symm.mz
lemma slack (da : Dbl G a u) (db : Dbl G b v) (nd : s(a,u) ≠ s(b,v)) (x y : V n) :
    key x y a u + key x y b v ≤ mult G x y ∧
    (0 < mult G x y → key x y a u + key x y b v < mult G x y) := by
  by_cases h : s(x,y) = s(a,u)
  · have := keyD da h
    rw [key_zero (show s(x,y) ≠ s(b,v) from fun d => nd (h.symm.trans d))]
    unfold key;rw [if_pos h];omega
  by_cases d : s(x,y) = s(b,v)
  · have := keyD db d
    unfold key;rw [if_neg h,if_pos d];omega
  rw [key_zero h,key_zero d];omega

def Rewire (G H : Pack n) (a u b v : V n) : Prop :=
  ∀ x y, mult H x y + key x y a u + key x y b v =
      mult G x y + key x y b u + key x y a v

lemma Rewire.bound (r : Rewire G H a u b v) (da : Dbl G a u) (db : Dbl G b v)
    (nd : s(a,u) ≠ s(b,v)) (x y : V n) :
    key x y b u + key x y a v ≤ mult H x y ∧
    (0 < mult G x y → key x y b u + key x y a v < mult H x y) := by
  have := r x y;have := slack da db nd x y;omega

lemma Rewire.sub (r : Rewire G H a u b v) (da : Dbl G a u) (db : Dbl G b v)
    (nd : s(a,u) ≠ s(b,v)) : holes H ⊆ holes G := by
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [mem_holes,mem_holes]; intro g
    by_contra k
    have := (r.bound da db nd x y).2 (Gap.nz g.1 k)
    have := g.mz;omega

lemma Rewire.both (r : Rewire G H a u b v) (da : Dbl G a u) (db : Dbl G b v)
    (nd : s(a,u) ≠ s(b,v)) (eq : holes H = holes G) : Dbl H b u ∧ Dbl H a v := by
  have aux (x y : V n) (h : 1 ≤ key x y b u + key x y a v) : Dbl H x y := by
    obtain ⟨e,f⟩ := r.bound da db nd x y
    have hne : x ≠ y := by rintro rfl;unfold mult at e;simp at e;omega
    have hng : ¬ Gap G x y := by
      rw [← mem_holes,← eq,mem_holes]
      intro q;have := q.mz;omega
    have := f (Gap.nz hne hng)
    unfold Dbl;omega
  exact ⟨aux _ _ (by rw [key_refl];omega),aux _ _ (by rw [key_refl];omega)⟩

variable {S : Finset (V n)}
lemma Edit.rewire (h : Edit G H a b u v i)
    (e1 : (G i).Adj a u) (e2 : (G i).Adj b v)
    (e3 : ¬(G i).Adj a v) (e4 : ¬(G i).Adj b u) : Rewire G H a u b v := by
  have ne1 := h.ne
  have ne2 := h.dif
  have n1 := e1.ne
  have n2 := e2.ne
  have n3 : a ≠ v := by
    exact (show (H i).Adj a v by rw [←mem_pal,h.gain];simp).ne
  have n4 : b ≠ u := (show (H i).Adj b u by rw [←mem_pal,h.gain'];simp).ne
  have dif (x y : V n) (f : s(x,y) = s(a,u) ∨ s(x,y) = s(b,v)) :
      mult H x y + 1 = mult G x y := by
    rcases f with r|r
    · have z : mult H a u + 1 = mult G a u := by
        unfold mult;rw [h.loss,card_erase_add_one (mem_pal.mpr e1)]
      rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact z
      unfold mult;rw [pal_comm H,pal_comm G];exact z
    · have z : mult H b v + 1 = mult G b v := by
        unfold mult;rw [h.loss',card_erase_add_one (mem_pal.mpr e2)]
      rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact z
      unfold mult;rw [pal_comm H,pal_comm G];exact z
  have inc' (x y : V n) (f : s(x,y) = s(b,u) ∨ s(x,y) = s(a,v)) :
      mult H x y = mult G x y + 1 := by
    rcases f with r|r
    · have z : mult H b u = mult G b u + 1 := by
        unfold mult;rw [h.gain',card_insert_of_notMem (mt mem_pal.mp e4)]
      rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact z
      unfold mult;rw [pal_comm H,pal_comm G];exact z
    · have z : mult H a v = mult G a v + 1 := by
        unfold mult;rw [h.gain,card_insert_of_notMem (mt mem_pal.mp e3)]
      rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact z
      unfold mult;rw [pal_comm H,pal_comm G];exact z
  intro x y
  have same : s(x,y) ≠ s(a,u) → s(x,y) ≠ s(b,v) → s(x,y) ≠ s(a,v) → s(x,y) ≠ s(b,u) →
      mult H x y = mult G x y := by
    intro q w e r
    unfold mult;rw [h.keep _ _ q w e r]
  have a' := dif x y
  have b' := inc' x y
  unfold key
  have k1 : s(a,u) ≠ s(b,v) := by simp [ne1,n3]
  have k2 : s(a,u) ≠ s(a,v) := by simp [ne2,n3]
  have k3 : s(a,u) ≠ s(b,u) := by simp [ne1,n1]
  have k4 : s(b,v) ≠ s(a,v) := by simp [ne1.symm,n2]
  have k5 : s(b,v) ≠ s(b,u) := by simp [ne2.symm,n4]
  have k6 : s(b,u) ≠ s(a,v) := by simp [ne1.symm,n2]
  by_cases e1 : s(x,y) = s(a,u)
  · rw [e1];simp [k1,k2,k3,a' (.inl e1)]
  by_cases e2 : s(x,y) = s(b,v)
  · rw [if_neg e1,e2];simp [k4,k5,a' (.inr e2)]
  rw [if_neg e1,if_neg e2]
  by_cases e3 : s(x,y) = s(b,u)
  · rw [e3];simp [k6,b' (.inl e3)]
  by_cases e4 : s(x,y) = s(a,v)
  · rw [if_neg e3,if_pos e4];simp [b' (.inr e4)]
  simp [e3,e4,same e1 e2 e4 e3]

lemma Best.singleRewire (k : Best p G)
    (mi : Mid i) (da : Dbl G a u) (db : Dbl G b v)
    (l : (G i).Adj a u) (m : (G i).Adj b v) (e : a ≠ b) (d : a ≠ v) :
    ∃ H, Best p H ∧ holes H = holes G ∧ Dbl H b u ∧ Dbl H a v ∧
      ∀ j, j ≠ i → H j = G j := by
  have h1 : u ≠ v := by rintro rfl;exact e (k.good.uniq mi l.symm m.symm)
  have h2 : b ≠ u := by rintro rfl;exact d (k.good.uniq mi l.symm m)
  have av : ¬ (G i).Adj a v := fun z => h1 (k.good.uniq mi l z)
  have bu : ¬ (G i).Adj b u := fun z => e (k.good.uniq mi l.symm z.symm)
  obtain ⟨H,g,ed⟩ := k.good.edit l m av bu d h2
  have nd : s(a,u) ≠ s(b,v) := by simp [e,d]
  have r := ed.rewire l m av bu
  obtain ⟨eq,be⟩ := k.same g (r.sub da db nd)
  exact ⟨H,be,eq,(r.both da db nd eq).1,(r.both da db nd eq).2,ed.rest⟩

end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

variable {S : Finset (V n)}
lemma Cut.expand_one (g : Good p G) (m : Mid i)
    (q : Cut G i S a u) (hx : x ∉ S) (hy : y ∉ S) (e : (G i).Adj x y) :
    Cut G i (insert x (insert y S)) a u := by
  have hu := q.outS
  have ha := q.inS
  have h1 : u ≠ x := by
    intro h;subst x;exact hy ((g.uniq m e q.edge.symm).symm ▸ ha)
  have h2 : u ≠ y := by
    intro h;subst y;exact hx ((g.uniq m e.symm q.edge.symm).symm ▸ ha)
  refine ⟨by simp [ha],by simp [h1,h2,hu],q.edge,?_⟩
  intro w hw t ht f
  simp only [mem_insert] at hw ht
  rcases hw with rfl|rfl|h
  · exact (ht (.inr (.inl (g.uniq m f e)))).elim
  · exact (ht (.inl (g.uniq m f e.symm))).elim
  exact q.only w h t (fun h => ht (.inr (.inr h))) f

lemma Cut.expand_two (g : Good p G) (m : Mid i)
    (q : Cut G i S a u) (hx : x ∉ S) (hu : u ≠ x)
    (h : (G i).Adj x y) : Cut G i (insert u (insert x S)) x y := by
  have hy : y ∉ S := by intro e; exact hu (q.only y e x hx h.symm).2.symm
  have hya : y ≠ u := by
    intro e;subst y;exact hx ((g.uniq m h.symm q.edge.symm).symm ▸ q.inS)
  refine ⟨by simp,by simp [hy,hya,h.ne.symm],h,?_⟩
  intro z hz t ht e
  simp only [mem_insert] at hz ht
  rcases hz with rfl | rfl | hz
  · exact (ht (.inr (.inr ((g.uniq m e q.edge.symm).symm ▸ q.inS)))).elim
  · exact ⟨rfl,g.uniq m e h⟩
  have := q.only z hz t (fun h => ht (.inr (.inr h))) e
  exact (ht (.inl this.2)).elim

lemma Cut.next (g : Good p G) (mi : Mid i) (mj : Mid j)
    (q : Cut G i S a u) (r : Cut G j S x y) (hu : y ≠ u) :
    ∃ t w, (G i).Adj y t ∧ t ∉ S ∧
      Cut G i (insert y (insert t S)) a u ∧ Cut G j (insert y (insert t S)) t w := by
  obtain ⟨t,e,_⟩ := g.mate mi y
  have ht : t ∉ S := fun h => hu (q.only t h y r.outS e.symm).2
  obtain ⟨w,f,_⟩ := g.mate mj t
  exact ⟨t,w,e,ht,q.expand_one g mi r.outS ht e,r.expand_two g mj ht e.ne f⟩

lemma cuts_exist (g : Good p G) (mi : Mid i) (mj : Mid j)
    (e : (G i).Adj a u) (l : (G j).Adj b v) :
    (∃ S, Cut G i S a u ∧ Cut G j S b v) ∨
    (∃ S, Cut G i S a u ∧ Cut G j S v b) ∨
    (∃ S x, Cut G i S a u ∧ Cut G j S x u ∧ b ∉ S ∧ v ∉ S) := by
  let P := fun S : Finset (V n) => ∃ x y, Cut G i S a u ∧ Cut G j S x y ∧
      (b ∈ S → b = x) ∧ (v ∈ S → v = x)
  obtain ⟨d,hd,_⟩ := g.mate mj a
  have st : P {a} := ⟨a,d,Cut.singleton g mi e,Cut.singleton g mj hd,
    mem_singleton.mp,mem_singleton.mp⟩
  obtain ⟨S,hS,big⟩ := exists_max_image (univ.filter P) Finset.card
    ⟨{a},mem_filter.mpr ⟨mem_univ _,st⟩⟩
  obtain ⟨x,y,q,r,hb,hv⟩ := (mem_filter.mp hS).2
  by_cases f : b = x
  · subst x;have := g.uniq mj r.edge l;subst y
    exact .inl ⟨S,q,r⟩
  by_cases t : v = x
  · subst x;have := g.uniq mj r.edge l.symm;subst y
    exact .inr (.inl ⟨S,q,r⟩)
  by_cases z : y = u
  · subst y;exact .inr (.inr ⟨S,x,q,r,mt hb f,mt hv t⟩)
  obtain ⟨x',y',_,_,q',r'⟩ := Cut.next g mi mj q r z
  have h1 : b ≠ y := by
    intro d;subst y;exact t (g.uniq mj l r.edge.symm)
  have h2 : v ≠ y := by
    intro d;subst y;exact f (g.uniq mj l.symm r.edge.symm)
  have st' : P (insert y (insert x' S)) :=
    ⟨x',y',q',r',by simp [h1,mt hb f],by simp [h2,mt hv t]⟩
  have le := big _ (mem_filter.mpr ⟨mem_univ _,st'⟩)
  exact ((card_lt_card (show S ⊂ insert y (insert x' S) from
    ⟨fun _ hy => mem_insert_of_mem (mem_insert_of_mem hy),
      fun h => r.outS (h (mem_insert_self ..))⟩)).not_ge le).elim

lemma Best.joinCut (k : Best p G) (mi : Mid i) (mj : Mid j)
    (d : Dbl G a u) (e : Dbl G b v) (w : Gap G a b)
    (l : (G i).Adj a u) (h : (G j).Adj b v) :
    ∃ S, Cut G i S a u ∧ Cut G j S b v := by
  have nij : i ≠ j := by rintro rfl;exact k.shared d.symm e w.symm mi l.symm h
  have ab := w.1
  have av := w.symm.ne_dbl e
  rcases cuts_exist k.good mi mj l h with done | ⟨S,q,r⟩ | ⟨S,x,q,r,bx,vx⟩
  · exact done
  · have tr : Rewire G (toggled q r) a u v b := toggle_delta q r nij
    have nd : s(a,u) ≠ s(v,b) := by simp [ab,av]
    have sm := tr.sub d e.symm nd
    exact (k.noDelete (k.good.toggle mi mj q r) sm w
      (fun g => g.avoid j (toggle_right q r nij))).elim
  · have tr : Rewire G (toggled q r) a u x u := toggle_delta q r nij
    have same (p t : V n) : mult (toggled q r) p t = mult G p t := by
      have := tr p t;omega
    have eq : holes (toggled q r) = holes G := by
      ext z
      induction z using Sym2.inductionOn with
      | _ p t =>
        rw [mem_holes,mem_holes]
        unfold Gap
        rw [← card_eq_zero,← card_eq_zero];exact and_congr_right fun _ => by rw [show
          #(pal (toggled q r) p t) = #(pal G p t) from same p t]
    have best : Best p (toggled q r) := (k.same (k.good.toggle mi mj q r) eq.le).2
    have d' : Dbl (toggled q r) u a := by unfold Dbl;rw [same];exact d.symm
    have e' : Dbl (toggled q r) b v := by unfold Dbl;rw [same];exact e
    have w' : Gap (toggled q r) b a := by rw [← mem_holes,eq,mem_holes];exact w.symm
    have m : (toggled q r j).Adj b v := by
      rw [←mem_pal,toggle_outside q r bx vx,mem_pal];exact h
    exact (best.shared d' e' w' mj (toggle_right q r nij).symm m).elim

end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

lemma sameGap (e : holes H = holes G) (g : Gap G a b) : Gap H a b :=
  mem_holes.mp (e.symm ▸ mem_holes.mpr g)

lemma pack_ne (_d : Dbl G a u) (e : Dbl G b v) (w : Gap G a b) : s(a,u) ≠ s(b,v) := by
  have h := w.symm.ne_dbl e; simp [w.1,h]

structure Moved (p : Plan n) (G H : Pack n) (a u b v : V n) (i j : C) : Prop where
  best : Best p H
  eq : holes H = holes G
  first : Dbl H b u
  second : Dbl H a v
  left : (H i).Adj b u
  right : (H j).Adj a v
  keep : ∀ k, k ≠ i → k ≠ j → H k = G k
  delta : Rewire G H a u b v

lemma Best.transpose (k : Best p G) (mi : Mid i) (mj : Mid j)
    (d : Dbl G a u) (e : Dbl G b v) (w : Gap G a b)
    (l : (G i).Adj a u) (h : (G j).Adj b v) :
    ∃ H, Moved p G H a u b v i j := by
  obtain ⟨S,q,r⟩ := k.joinCut mi mj d e w l h
  have ne : i ≠ j := by rintro rfl;exact k.shared d.symm e w.symm mi l.symm h
  have tr : Rewire G (toggled q r) a u b v := toggle_delta q r ne
  have nd := pack_ne d e w
  obtain ⟨eq,bh⟩ := k.same (k.good.toggle mi mj q r) (tr.sub d e nd)
  obtain ⟨d1,d2⟩ := tr.both d e nd eq
  exact ⟨_,bh,eq,d1,d2,toggle_left q r,toggle_right q r ne,fun _ => toggle_rest q r,tr⟩

lemma Best.turn (k : Best p G) (d : Dbl G a u) (e : Dbl G b v) (w : Gap G a b) :
    ∃ H i j, Mid i ∧ Mid j ∧ (G i).Adj a u ∧ (G j).Adj b v ∧ Moved p G H a u b v i j := by
  obtain ⟨i,mi,l⟩ := k.oneMid d.symm w.symm
  obtain ⟨j,mj,h⟩ := k.oneMid e.symm w
  obtain ⟨H,T⟩ := k.transpose mi mj d e w l.symm h.symm
  exact ⟨H,i,j,mi,mj,l.symm,h.symm,T⟩

lemma Moved.promote (m : Moved p G H a u b v i j) (g : Star p G) : Star p H :=
  (g.same m.best.good m.eq.le).2

lemma Moved.remain (m : Moved p G H a u b v i j) (d : Dbl G x y)
    (h1 : s(x,y) ≠ s(a,u)) (h2 : s(x,y) ≠ s(b,v)) : Dbl H x y := by
  have s := m.delta x y
  rw [key_zero h1,key_zero h2] at s
  unfold Dbl at d ⊢; omega

lemma Moved.fixed (m : Moved p G H a u b v i j) (mi : Mid i) (mj : Mid j)
    (r : Pure H x y) : Pure G x y := by
  intro t ht
  by_cases f : t = i
  · exact f.symm ▸ mi
  by_cases g : t = j
  · exact g.symm ▸ mj
  rw [← m.keep _ f g] at ht
  exact r _ ht

def ShiftLaw (G H : Pack n) (a u b v x y : V n) : Prop :=
  ∀ z t, mult H z t + key z t a u + key z t b v + key z t x y =
      mult G z t + key z t x u + key z t y v + key z t a b

lemma ShiftLaw.flip (h : ShiftLaw G H a u b v x y) : ShiftLaw G H b v a u y x := by
  intro z t
  have := h z t
  have h1 : key z t y x = key z t x y := by unfold key;rw [Sym2.eq_swap (a:=y) (b:=x)]
  have h2 : key z t b a = key z t a b := by unfold key;rw [Sym2.eq_swap (a:=b) (b:=a)]
  omega

lemma ShiftLaw.bound (r : ShiftLaw G H a u b v x y)
    (da : Dbl G a u) (db : Dbl G b v) (ab : Gap G a b)
    (z t : V n) (e : s(z,t) ≠ s(x,y)) :
    key z t x u + key z t y v + key z t a b ≤ mult H z t ∧
    (0 < mult G z t → key z t x u + key z t y v + key z t a b < mult H z t) := by
  have h := r z t; rw [key_zero e] at h
  have := slack da db (pack_ne da db ab) z t
  omega

lemma ShiftLaw.sub (r : ShiftLaw G H a u b v x y)
    (da : Dbl G a u) (db : Dbl G b v) (ab : Gap G a b) :
    holes H ⊆ insert s(x,y) ((holes G).erase s(a,b)) := by
  intro f
  induction f using Sym2.inductionOn with
  | _ z t =>
    intro g
    rw [mem_insert,mem_erase,mem_holes]
    rw [mem_holes] at g
    by_cases e : s(z,t) = s(x,y)
    · exact .inl e
    have h := r.bound da db ab z t e
    have q := g.mz
    right
    constructor
    · intro e'
      have : key z t a b = 1 := by simp [key,e']
      omega
    · by_contra bad; have := h.2 (Gap.nz g.1 bad);omega

lemma ShiftLaw.make (r : ShiftLaw G H a u b v x y)
    (da : Dbl G a u) (db : Dbl G b v) (ab : Gap G a b)
    (hv : x ≠ u) (ny : y ≠ u) (eq : holes H = insert s(x,y) ((holes G).erase s(a,b))) :
    Dbl H x u := by
  have e : s(x,u) ≠ s(x,y) := by simp [ny.symm,hv.symm]
  have l := r.bound da db ab x u e
  rw [key_refl] at l
  have pos : 0 < mult G x u := by
    refine Gap.nz hv ?_
    intro g
    have h : s(x,u) ≠ s(a,b) := by
      have h1 := da.ne
      have h2 := ab.symm.ne_dbl db
      have h3 := ab.ne_dbl da
      simp only [Ne,Sym2.eq_iff];grind
    have z : s(x,u) ∈ holes H := by
      rw [eq];exact mem_insert.mpr (.inr (mem_erase.mpr ⟨h,mem_holes.mpr g⟩))
    have := (mem_holes.mp z).mz;omega
  unfold Dbl;omega

end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

structure Slide (G : Pack n) (i j : C) (a u b v x y : V n) (S : Finset (V n)) : Prop where
  q : Cut G i S a u
  r : Cut G j S x y
  nb : b ∉ S
  nv : v ∉ S
  yu : y ≠ u
  yv : y ≠ v

variable {S T : Finset (V n)}
lemma Slide.law (h : Slide G i j a u b v x y S) (g : Good p G)
    (mi : Mid i) (mj : Mid j) (ej : (G j).Adj b v) (ne : i ≠ j) :
    ∃ H, Good p H ∧ ShiftLaw G H a u b v x y := by
  let K := toggled h.q h.r
  have kg : Good p K := g.toggle mi mj h.q h.r
  have ay : (K j).Adj a y := toggle_right h.q h.r ne
  have vb : (K j).Adj v b := by
    unfold K;rw [← mem_pal,toggle_outside h.q h.r h.nv h.nb,mem_pal]
    exact ej.symm
  have yb : y ≠ b := by
    intro e;subst y; exact h.nv ((g.uniq mj h.r.edge.symm ej) ▸ h.r.inS)
  have ab : ¬(K j).Adj a b := fun d => yb (kg.uniq mj ay d)
  have vy : ¬(K j).Adj v y := fun d => yb (kg.uniq mj d vb)
  obtain ⟨H,hg,e⟩ := kg.edit ay vb ab vy (h.q.ne h.nb) h.yv.symm
  refine ⟨H,hg,?_⟩
  have a1 := e.rewire ay vb ab vy
  intro z t
  have a2 := a1 z t
  have a3 : mult K z t + key z t a u + key z t x y =
      mult G z t + key z t x u + key z t a y := toggle_delta h.q h.r ne z t
  have m1 : key z t v b = key z t b v := by unfold key;rw [Sym2.eq_swap (a:=v) (b:=b)]
  have m2 : key z t v y = key z t y v := by unfold key;rw [Sym2.eq_swap (a:=v) (b:=y)]
  omega

lemma Slide.improve (h : Slide G i j a u b v x y S) (k : Star p G)
    (mi : Mid i) (mj : Mid j) (ej : (G j).Adj b v) (ne : i ≠ j)
    (d : Dbl G a u) (e : Dbl G b v) (w : Gap G a b) :
    wt p a + wt p b ≤ wt p x + wt p y ∧
    ∃ H, Best p H ∧ holes H = insert s(x,y) ((holes G).erase s(a,b)) ∧
      Dbl H x u ∧ Dbl H y v := by
  obtain ⟨H,hg,r⟩ := h.law k.good mi mj ej ne
  have no : s(x,y) ∉ holes G := fun f => (mem_holes.mp f).avoid j h.r.edge
  have sub := r.sub d e w
  obtain ⟨eq,best⟩ := k.toBest.exchange hg (mem_holes.mpr w) no sub
  have h1 : Dbl H x u := r.make d e w (h.r.ne h.q.outS) h.yu eq
  have h2 : Dbl H y v := by
    apply r.flip.make e d w.symm h.yv (h.r.ne h.nv)
    rw [Sym2.eq_swap (a:=y) (b:=x),Sym2.eq_swap (a:=b) (b:=a)];exact eq
  exact ⟨k.exchange hg (mem_holes.mpr w) no sub,H,best,eq,h1,h2⟩

lemma Cut.close_in (q : Cut G i S a u) (hx : x ∈ S) (h : x ≠ a) (e : (G i).Adj x y) :
    y ∈ S :=
  Classical.byContradiction fun v => h (q.only x hx y v e).1

lemma Cut.close_out (q : Cut G i S a u) (hx : x ∉ S) (h : x ≠ u) (e : (G i).Adj x y) :
    y ∉ S :=
  fun v => h (q.only y v x hx e.symm).2

lemma Cut.reverse_slide (g : Good p G) (mi : Mid i) (mj : Mid j)
    (q : Cut G i S a u) (r : Cut G j S b v)
    (f : Cut G i T a u) (l : Cut G j T x y)
    (hsub : T ⊆ S) (nb : b ∉ T) (ny : y ∈ S)
    (yt : (G i).Adj y t) (nt : t ∉ T) (ht : t ∈ S) :
    Slide G j i b v a u t y (S \ insert y T) := by
  have yb : y ≠ b := by
    intro e;subst y
    exact r.outS ((g.uniq mj l.edge.symm r.edge) ▸ hsub l.inS)
  have tm : t ∈ S \ insert y T := by simp [ht,yt.ne.symm,nt]
  have bm : b ∈ S \ insert y T := by simp [r.inS,yb.symm,nb]
  have q1 : Cut G j (S \ insert y T) b v := by
    refine ⟨bm,fun h => r.outS (mem_sdiff.mp h).1,r.edge,?_⟩
    intro c hc d hd e
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hc
    by_cases h : d ∈ S
    · have h' : d ∈ insert y T := Classical.byContradiction fun no => hd (mem_sdiff.mpr ⟨h,no⟩)
      rcases mem_insert.mp h' with rfl|p'
      · exact (hn (mem_insert_of_mem ((g.uniq mj l.edge.symm e.symm) ▸ l.inS))).elim
      have z := l.only _ p' _ (fun h => hn (mem_insert_of_mem h)) e.symm
      exact (hn (mem_insert.mpr (.inl z.2))).elim
    exact r.only _ hs _ h e
  have q2 : Cut G i (S \ insert y T) t y := by
    refine ⟨tm,by simp,yt.symm,?_⟩
    intro c hc d hd e
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hc
    have ha : c ≠ a := by intro z;subst c;exact hn (mem_insert_of_mem f.inS)
    have hdS := q.close_in hs ha e
    have hdT : d ∈ insert y T := Classical.byContradiction fun no => hd (mem_sdiff.mpr ⟨hdS,no⟩)
    rcases mem_insert.mp hdT with rfl|p'
    · exact ⟨g.uniq mi e.symm yt,rfl⟩
    have z := f.only _ p' _ (fun h => hn (mem_insert_of_mem h)) e.symm
    exact (q.outS (z.2 ▸ hs)).elim
  exact ⟨q1,q2,by simp [f.inS],fun h => q.outS (mem_sdiff.mp h).1,
    fun l => r.outS (l ▸ ny),fun l => q.outS (l ▸ ny)⟩

end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

lemma Star.slide_small (k : Star p G)
    (d : Dbl G a u) (e : Dbl G b v) (w : Gap G a b) (ab : rank p a < rank p b) :
    ∃ H x y, Best p H ∧ holes H = insert s(x,y) ((holes G).erase s(a,b)) ∧
      Dbl H x u ∧ Dbl H y v ∧ rank p x ≤ rank p a ∧ rank p y ≤ rank p a := by
  obtain ⟨i,mi,l⟩ := k.toBest.oneMid d.symm w.symm
  obtain ⟨j,mj,h⟩ := k.toBest.oneMid e.symm w
  have ne : i ≠ j := by rintro rfl; exact k.toBest.shared d.symm e w.symm mi l h.symm
  obtain ⟨S,q,r⟩ := k.toBest.joinCut mi mj d e w l.symm h.symm
  let P := fun T : Finset (V n) => T ⊆ S ∧ b ∉ T ∧ Cut G i T a u ∧
    ∃ x y, Cut G j T x y ∧ rank p x ≤ rank p a
  obtain ⟨y,ay,_⟩ := k.good.mate mj a
  have st : P {a} := ⟨singleton_subset_iff.mpr q.inS,by simp [w.1.symm],
    Cut.singleton k.good mi l.symm,a,y,Cut.singleton k.good mj ay, le_rfl⟩
  obtain ⟨T,mt,big⟩ := exists_max_image (univ.filter P) Finset.card
    ⟨{a},mem_filter.mpr ⟨mem_univ _,st⟩⟩
  obtain ⟨sub,nb,f,x,y,L,hx⟩ := (mem_filter.mp mt).2
  have xy := L.edge
  have ys : y ∈ S := r.close_in (sub L.inS) (fun eq => nb (eq ▸ L.inS)) xy
  have yu : y ≠ u := fun eq => q.outS (eq ▸ ys)
  have yv : y ≠ v := fun eq => r.outS (eq ▸ ys)
  have yb : y ≠ b := by
    intro z;subst y;exact r.outS ((k.good.uniq mj xy.symm h.symm) ▸ sub L.inS)
  by_cases hy : rank p y ≤ rank p a
  · have sw : Slide G i j a u b v x y T := ⟨f,L,nb,fun z => r.outS (sub z),yu,yv⟩
    obtain ⟨_,H,bh,eq,r1,r2⟩ := sw.improve k mi mj h.symm ne d e w
    exact ⟨H,x,y,bh,eq,r1,r2,hx,hy⟩
  obtain ⟨t,w',yt,nt,f',L'⟩ := Cut.next k.good mi mj f L yu
  have ts : t ∈ S := q.close_in ys (fun z => L.outS (z.symm ▸ f.inS)) yt
  by_cases ht : rank p t ≤ rank p a
  · have tb : t ≠ b := fun z => by rw [z] at ht;omega
    have st' : P (insert y (insert t T)) :=
      ⟨insert_subset ys (insert_subset ts sub),by simp [yb.symm,tb.symm,nb],f',t,w',L',ht⟩
    have le := big _ (mem_filter.mpr ⟨mem_univ _,st'⟩)
    exact ((card_lt_card (show T ⊂ insert y (insert t T) from
      ⟨fun _ hy => mem_insert_of_mem (mem_insert_of_mem hy),
        fun h => L.outS (h (mem_insert_self ..))⟩)).not_ge le).elim
  have sw := Cut.reverse_slide k.good mi mj q r f L sub nb ys yt nt ts
  have bound := (sw.improve k mj mi l.symm ne.symm e d w.symm).1
  have a1 := wt_gap (lt_of_not_ge ht)
  have a2 := wt_gap (lt_of_not_ge hy)
  have pos : 0 < wt p t := by unfold wt;exact pow_pos (by decide) _
  omega

def Smallest (p : Plan n) (G : Pack n) (a : V n) : Prop :=
  ∀ x y, Gap G x y → rank p a ≤ rank p x

lemma Star.inner (k : Star p G) (w : Gap G a b) (s0 : Smallest p G a)
    (q : Dbl G a u) (h : Gap G u x) :
    rank p a < rank p u ∧ rank p a < rank p x ∧ rank p u < rank p b := by
  have hx := s0 _ _ h.symm
  have hu := s0 _ _ h
  have ub : rank p u < rank p b := lt_of_not_ge fun bad => k.upward q.symm w.symm h bad hx
  have ax : rank p a < rank p x := by
    rcases k.toBest.sign q h.symm with t|t <;> omega
  have au : rank p a < rank p u := by
    obtain ⟨y,yh⟩ := k.good.some_excess h.symm
    obtain ⟨H,i,j,_,_,_,_,tr⟩ := k.toBest.turn q.symm yh h
    rcases tr.best.sign tr.first.symm (sameGap tr.eq h) with t|t <;> omega
  exact ⟨au,ax,ub⟩

lemma Star.outer (k : Star p G) (w : Gap G a b) (s0 : Smallest p G a)
    (q : Dbl G a u) (h : Gap G u x) :
    rank p a < rank p b := by
  obtain ⟨l,_,m⟩ := k.inner w s0 q h
  exact lt_trans l m

lemma Star.tall (k : Star p G) (w : Gap G a b) (s0 : Smallest p G a)
    (q : Dbl G b v) (h : Gap G v x) :
    rank p a < rank p v ∧ rank p a < rank p x := by
  have hv := s0 _ _ h
  have hx := s0 _ _ h.symm
  have av : rank p a < rank p v := by
    rcases k.toBest.sign q.symm w with t|t <;> omega
  obtain ⟨y,yh⟩ := k.good.some_excess h.symm
  obtain ⟨H,i,j,_,_,_,_,tr⟩ := k.toBest.turn q.symm yh h
  rcases tr.best.sign tr.first (sameGap tr.eq w) with t|t <;> omega

end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

lemma Good.someGap (h : Good p G) (q : Dbl G x y) : ∃ u, Gap G x u := by
  by_contra! bad
  let S : Finset (V n) := (univ.erase x).erase y
  have e : ∑ u ∈ S, mult G x u + mult G x y = n - 1 := by
    have a : y ∈ univ.erase x := by simp [q.ne.symm]
    have b := sum_erase_add (univ.erase x) (mult G x) a
    have c := sum_erase_add univ (mult G x) (mem_univ x)
    have h0 : mult G x x = 0 := by simp [mult]
    rw [h0,Nat.add_zero,h.sum] at c
    exact b.trans c
  have le : (∑ _u ∈ S, 1) ≤ ∑ u ∈ S, mult G x u := by
    apply sum_le_sum;intro u hu
    simp only [S,mem_erase] at hu
    exact Gap.nz hu.2.1.symm (bad u)
  have se : #S + 2 = n := by
    have a : y ∈ univ.erase x := by simp [q.ne.symm]
    have := card_erase_add_one a
    have h' := card_erase_add_one (mem_univ x)
    rw [card_univ,Fintype.card_fin] at h'
    unfold S;omega
  rw [sum_const_nat (m := 1) (fun _ _ => rfl)] at le
  unfold Dbl at q; omega

/-- A high vertex with a high partner across an empty edge. -/
structure Opp (p : Plan n) (G : Pack n) (x y u a : V n) : Prop where
  gap : Gap G u a
  xu : rank p x < rank p u
  yu : rank p y < rank p u
  xa : rank p x < rank p a
  ya : rank p y < rank p a
lemma Opp.flip (h : Opp p G x y u a) : Opp p G y x u a :=
  ⟨h.gap,h.yu,h.xu,h.ya,h.xa⟩
lemma Opp.rev (h : Opp p G x y u a) : Opp p G x y a u :=
  ⟨h.gap.symm,h.xa,h.ya,h.xu,h.yu⟩
lemma Opp.pass (h : Opp p G x y u a) (e : holes H = holes G) : Opp p H x y u a :=
  ⟨sameGap e h.gap,h.xu,h.yu,h.xa,h.ya⟩
lemma Opp.xne (h : Opp p G x y u a) : x ≠ u := ne_of_apply_ne _ h.xu.ne
lemma Opp.yne (h : Opp p G x y u a) : y ≠ u := ne_of_apply_ne _ h.yu.ne

structure Fork (p : Plan n) (G : Pack n) (x y u v a b : V n) : Prop where
  opt : Best p G
  low : Gap G x y
  l : Dbl G x u
  r : Dbl G y v
  left : Opp p G x y u a
  right : Opp p G x y v b

lemma Fork.flip (h : Fork p G x y u v a b) : Fork p G y x v u b a :=
  ⟨h.opt,h.low.symm,h.r,h.l,h.right.flip,h.left.flip⟩
lemma Fork.cross (h : Fork p G x y u v a b) (m : Moved p G H x u y v i j) :
    Fork p H y x u v a b :=
  ⟨m.best,sameGap m.eq h.low.symm,m.first,m.second,h.left.flip.pass m.eq,h.right.flip.pass m.eq⟩
lemma Fork.pureLeft (h : Fork p G x y u v a b) : Pure G x u :=
  h.opt.pure h.l h.left.gap.symm h.low h.left.xa h.left.yu

lemma Star.fork (k : Star p G) (g0 : ∃ x y, Gap G x y) :
    ∃ H x y u v a b, Fork p H x y u v a b := by
  let S := univ.filter fun x => ∃ y, Gap G x y
  obtain ⟨i,j,ij⟩ := g0
  obtain ⟨l,lm,ll⟩ := exists_min_image S (rank p) ⟨i,mem_filter.mpr ⟨mem_univ _,j,ij⟩⟩
  obtain ⟨r,lr⟩ := (mem_filter.mp lm).2
  have h0 : Smallest p G l := fun x y h => ll x (mem_filter.mpr ⟨mem_univ _,y,h⟩)
  obtain ⟨u,lu⟩ := k.good.some_excess lr
  obtain ⟨v,rv⟩ := k.good.some_excess lr.symm
  obtain ⟨a,ua⟩ := k.good.someGap lu.symm
  obtain ⟨b,vb⟩ := k.good.someGap rv.symm
  obtain ⟨hu,ha,h1⟩ := k.inner lr h0 lu ua
  obtain ⟨hv,hb⟩ := k.tall lr h0 rv vb
  obtain ⟨H,x,y,opt,eq,xu,yv,hx,hy⟩ := k.slide_small lu rv lr (lt_trans hu h1)
  have keep (c d : V n) (q : Gap G c d) (mc : rank p l < rank p c) (md : rank p l < rank p d) :
      Gap H c d := by
    have ec : c ≠ l := ne_of_apply_ne _ mc.ne.symm
    have ed : d ≠ l := ne_of_apply_ne _ md.ne.symm
    rw [←mem_holes,eq]
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨by simp [ec,ed],mem_holes.mpr q⟩))
  have low : Gap H x y := by rw [←mem_holes,eq];simp
  exact ⟨H,x,y,u,v,a,b,opt,low,xu,yv,
    ⟨keep _ _ ua hu ha,by omega,by omega,by omega,by omega⟩,
    ⟨keep _ _ vb hv hb,by omega,by omega,by omega,by omega⟩⟩
end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

/-- A six-color saturating rectangle of matching incidences. -/
structure Cover (G : Pack n) (x y u v : V n) : Prop where
  ab : Disjoint (pal G x u) (pal G y v)
  cd : Disjoint (pal G y u) (pal G x v)
  both : Disjoint (pal G x u ∪ pal G y v) (pal G y u ∪ pal G x v)
  clean : pal G x u ∪ pal G y v ∪ (pal G y u ∪ pal G x v) = univ.filter Mid
  ac : mult G x u = 2
  bc : mult G y v = 2
  cc : mult G y u = 1
  dc : mult G x v = 1

lemma Fork.old_disj (f : Fork p G x y u v a b) :
    Disjoint (pal G x u) (pal G y v) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  rw [mem_pal] at hi hj
  exact f.opt.shared f.l.symm f.r f.low.symm (f.pureLeft _ hi) hi.symm hj

lemma Good.meet_same (g : Good p G) (h : Pure G x u) (uv : u ≠ v) :
    Disjoint (pal G x u) (pal G x v) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  rw [mem_pal] at hi hj
  exact uv (g.uniq (h i hi) hi hj)
lemma Good.meet_end (g : Good p G) (h : Pure G x u) (xy : x ≠ y) :
    Disjoint (pal G x u) (pal G y u) := by
  rw [pal_comm G x u,pal_comm G y u]; exact g.meet_same h.symm xy

lemma Fork.diags (f : Fork p G x y u v a b) (uv : u ≠ v) :
    Disjoint (pal G x u ∪ pal G y v) (pal G y u ∪ pal G x v) := by
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨f.opt.good.meet_end f.pureLeft f.low.1,f.opt.good.meet_same f.pureLeft uv⟩,
    ⟨f.opt.good.meet_same f.flip.pureLeft uv.symm,f.opt.good.meet_end f.flip.pureLeft f.low.1.symm⟩⟩

lemma Fork.cover (f : Fork p G x y u v a b) (uv : u ≠ v) : Cover G x y u v := by
  obtain ⟨H,i,j,mi,mj,ei,ej,tr⟩ := f.opt.turn f.l f.r f.low
  have h := f.cross tr
  have dp := f.diags uv
  have rem (z : C) (h : z ∈ pal G y u ∪ pal G x v) : H z = G z := by
    refine tr.keep z ?_ ?_
    · rintro rfl
      exact Finset.disjoint_left.mp dp (mem_union.mpr (.inl (mem_pal.mpr ei))) h
    rintro rfl
    exact Finset.disjoint_left.mp dp (mem_union.mpr (.inr (mem_pal.mpr ej))) h
  have dn : Disjoint (pal G y u) (pal G x v) := by
    apply Finset.disjoint_left.mpr
    intro t p q
    have hz := rem t (mem_union.mpr (.inl p))
    have hh : t ∈ pal H y u := by rw [mem_pal,hz,← mem_pal];exact p
    apply Finset.disjoint_left.mp h.old_disj hh
    rw [mem_pal,hz,← mem_pal];exact q
  have sub : pal G x u ∪ pal G y v ∪ (pal G y u ∪ pal G x v) ⊆ univ.filter Mid := by
    intro k hk
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [mem_union,mem_pal] at hk
    rcases hk with (z|z)|(z|z)
    · exact f.pureLeft k z
    · exact f.flip.pureLeft k z
    · exact tr.fixed mi mj h.pureLeft k z
    exact tr.fixed mi mj h.flip.pureLeft k z
  have l1 : 2 ≤ #(pal G x u) := f.l
  have l2 : 2 ≤ #(pal G y v) := f.r
  have l3 : 0 < #(pal G y u) :=
    Gap.nz f.left.yne (fun g => tr.first.notgap (sameGap tr.eq g))
  have l4 : 0 < #(pal G x v) :=
    Gap.nz f.right.xne (fun g => tr.second.notgap (sameGap tr.eq g))
  have six : #(univ.filter Mid) = 6 := by decide
  have card := card_le_card sub
  rw [card_union_of_disjoint dp,card_union_of_disjoint f.old_disj,card_union_of_disjoint dn,six] at card
  refine ⟨f.old_disj,dn,dp,eq_of_subset_of_card_le sub ?_,?_,?_,?_,?_⟩
  · rw [card_union_of_disjoint dp,card_union_of_disjoint f.old_disj,card_union_of_disjoint dn,six]
    omega
  all_goals unfold mult;omega

lemma Cover.place (f : Cover G x y u v) (mi : Mid i) :
    (G i).Adj x u ∨ (G i).Adj y v ∨ (G i).Adj y u ∨ (G i).Adj x v := by
  have h := mem_filter.mpr ⟨mem_univ i,mi⟩
  rw [← f.clean] at h
  simpa only [mem_union,mem_pal,or_assoc] using h

end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

abbrev Quad (p : Plan n) (G : Pack n) (x y u v : V n) := Fork p G x y u v v u
structure Quartet (p : Plan n) (G : Pack n) (x y u v : V n) : Prop extends
    Fork p G x y u v v u where
  xy : rank p x ≤ rank p y
  uv : rank p u ≤ rank p v

lemma Fork.easyQuad (f : Fork p G x y u v a b) (dt : Dbl G a t)
    (mi : Mid i) (e : (G i).Adj a t) (l : (G i).Adj y v) (av : a ≠ v) :
    ∃ H x' y' u' v', Quad p H x' y' u' v' := by
  obtain ⟨H,k,r,_,h,keep⟩ := f.opt.singleRewire mi dt f.r.symm e l.symm av f.left.rev.yne.symm
  have kx : Dbl H x u := by
    apply le_trans f.l
    apply card_le_card
    intro z hz
    rw [mem_pal] at hz ⊢
    rw [keep _ (by rintro rfl;exact f.opt.shared f.l dt f.left.gap.symm mi hz e)]
    exact hz
  exact ⟨H,x,y,u,a,k,sameGap r f.low,kx,h.symm,f.left.pass r,f.left.rev.pass r⟩

lemma Fork.getQuad (f : Fork p G x y u v a b) :
    ∃ H x' y' u' v', Quad p H x' y' u' v' := by
  obtain ⟨t,dt⟩ := f.opt.good.some_excess f.left.gap.symm
  by_cases uv : u = v
  · subst v
    obtain ⟨H,i,j,_,_,_,_,r⟩ := f.opt.turn f.l.symm dt f.left.gap
    have h := f.low.1
    have e := f.left.yne
    have q := f.left.rev.yne
    have m := f.left.gap.1
    have z := r.remain f.r (by simp [e,h.symm]) (by simp [q,m])
    exact ⟨H,x,y,a,u,r.best,sameGap r.eq f.low,r.first.symm,z,
      f.left.rev.pass r.eq,f.left.pass r.eq⟩
  by_cases av : a = v
  · subst v
    exact ⟨G,x,y,u,a,f.opt,f.low,f.l,f.r,f.left,f.left.rev⟩
  obtain ⟨m,mm,em⟩ := f.opt.oneMid dt.symm f.left.gap
  have nx : ¬(G m).Adj x u := fun z => f.opt.shared f.l dt f.left.gap.symm mm z em.symm
  by_cases ny : (G m).Adj y v
  · exact f.easyQuad dt mm em.symm ny av
  obtain ⟨H,i,j,_,_,l,h,tr⟩ := f.opt.turn f.l f.r f.low
  have hm := tr.keep m (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  have dat : Dbl H a t := tr.remain dt (by simp [f.left.rev.xne.symm,f.left.gap.1.symm])
    (by simp [f.left.rev.yne.symm,av])
  have at' : (H m).Adj a t := by rw [hm];exact em.symm
  rcases (f.cover uv).place mm with z|z|z|z
  · contradiction
  · contradiction
  · exact (tr.best.shared tr.first dat (sameGap tr.eq f.left.gap.symm) mm
      (by rw [hm];exact z) at').elim
  exact (f.cross tr).easyQuad dat mm at' (by rw [hm];exact z) av

lemma Quad.arrange (f : Quad p G x y u v) (uv : rank p u ≤ rank p v) :
    ∃ H x' y' u' v', Quartet p H x' y' u' v' := by
  rcases le_total (rank p x) (rank p y) with l|l
  · exact ⟨G,x,y,u,v,f,l,uv⟩
  obtain ⟨H,i,j,_,_,_,_,tr⟩ := f.opt.turn f.l f.r f.low
  exact ⟨H,y,x,u,v,f.cross tr,l,uv⟩

lemma Star.rectangle (k : Star p G) (hole : ∃ x y, Gap G x y) :
    ∃ H x' y' u' v', Quartet p H x' y' u' v' := by
  obtain ⟨_,_,_,_,_,_,_,f⟩ := k.fork hole
  obtain ⟨H,x,y,u,v,q⟩ := f.getQuad
  rcases le_total (rank p u) (rank p v) with l|l
  · exact q.arrange l
  exact Quad.arrange q.flip l
end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

structure Named (p : Plan n) (G : Pack n) (x y u v : V n) : Prop extends
    Quartet p G x y u v where
  a1 : (G 1).Adj u x
  a2 : (G 2).Adj u x
  b3 : (G 3).Adj y v
  b4 : (G 4).Adj y v
  c5 : (G 5).Adj u y
  d6 : (G 6).Adj x v
  sepL : ∀ z, (G 6).Adj u z → ¬(G 2).Adj y z
  sepR : ∀ z, (G 6).Adj y z → ¬(G 4).Adj u z

lemma order_pair (k : Best p G) (d : Dbl G x u) (gap : Gap G y x) (s : #(pal G x u) = 2)
    (h : Pure G x u) (c : C) (mc : Mid c) (z : V n) :
    ∃ i j, pal G x u = {i,j} ∧ ∀ t, (G c).Adj z t → ¬(G j).Adj y t := by
  obtain ⟨i,j,ne,pj⟩ := card_eq_two.mp s
  by_cases no : ∀ t, (G c).Adj z t → ¬(G j).Adj y t
  · exact ⟨i,j,pj,no⟩
  push Not at no
  obtain ⟨t,ct,jt⟩ := no
  refine ⟨j,i,pj.trans (pair_comm ..),?_⟩
  intro a ca ia
  obtain rfl := k.good.uniq mc ct ca
  have mt : Mid i := h i (by rw [← mem_pal,pj];simp)
  have d' : Dbl G y t := by
    apply le_trans (show 2 ≤ #({i,j} : Finset C) by simp [ne])
    exact card_le_card (by simp [insert_subset_iff,ia,jt])
  exact k.shared d.symm d' gap mt (by rw [← mem_pal,pal_comm,pj];simp) ia

lemma Quartet.permute (f : Quartet p G x y u v) (σ : C ≃ C)
    (h0 : σ 0 = 0) (h7 : σ 7 = 7) : Quartet p (fun i => G (σ i)) x y u v := by
  let H := fun i => G (σ i)
  have h : Good p H := by
    intro i z
    change ((G (σ i)).neighborSet z).ncard = _
    rw [f.opt.good]
    by_cases a : i = 0
    · rw [a,h0]
    by_cases b : i = 7
    · rw [b,h7]
    have m : Mid (σ i) :=
      ⟨fun e => a (σ.injective (e.trans h0.symm)),fun e => b (σ.injective (e.trans h7.symm))⟩
    rw [p.single _ _ m,p.single _ _ ⟨a,b⟩]
  have mp (s t : V n) : (pal H s t).map σ.toEmbedding = pal G s t := by
    ext i
    rw [mem_map_equiv,mem_pal,mem_pal];simp [H]
  have cm (s t : V n) : mult H s t = mult G s t := by
    unfold mult;rw [←mp,card_map]
  have eq : holes H = holes G := by
    ext a
    induction a using Sym2.inductionOn with
    | _ s t => rw [mem_holes,mem_holes,Gap,Gap,←mp,map_eq_empty]
  refine ⟨⟨(f.opt.same h eq.le).2,sameGap eq f.low,?_,?_,f.left.pass eq,f.right.pass eq⟩,f.xy,f.uv⟩
  · change 2 ≤ mult H x u;rw [cm];exact f.l
  change 2 ≤ mult H y v;rw [cm];exact f.r

lemma Quartet.named (f : Quartet p G x y u v) : ∃ H, Named p H x y u v := by
  have cv := f.cover f.left.gap.1
  obtain ⟨c,hc⟩ := card_eq_one.mp cv.cc
  obtain ⟨d,hd⟩ := card_eq_one.mp cv.dc
  have md : Mid d := by
    have hh : d ∈ univ.filter Mid := by rw [←cv.clean,hd];simp
    exact (mem_filter.mp hh).2
  obtain ⟨a,b,a0,L⟩ := order_pair f.opt f.l f.low.symm cv.ac f.pureLeft d md u
  obtain ⟨e,h,e0,R⟩ := order_pair f.opt f.r.symm f.left.gap (by rw [pal_comm];exact cv.bc)
    f.flip.pureLeft.symm d md y
  rw [pal_comm G v y] at e0
  let r : C → C := fun i => ([0,a,b,e,h,c,d,7] : List C).get i
  have sr : Function.Surjective r := by
    intro i
    by_cases l : i = 0
    · subst i; exact ⟨0,rfl⟩
    by_cases m : i = 7
    · subst i; exact ⟨7,rfl⟩
    have hi : i ∈ univ.filter Mid := mem_filter.mpr ⟨mem_univ _,l,m⟩
    rw [←cv.clean,a0,e0,hc,hd] at hi
    simp only [mem_union,mem_insert,mem_singleton] at hi
    rcases hi with ((rfl|rfl)|(rfl|rfl))|(rfl|rfl)
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨6,rfl⟩
  let σ := Equiv.ofBijective r ((Fintype.bijective_iff_surjective_and_card r).mpr ⟨sr,rfl⟩)
  refine ⟨_,f.permute σ rfl rfl,?_,?_,?_,?_,?_,?_,L,R⟩
  · change (G a).Adj u x; rw [← mem_pal,pal_comm,a0];simp
  · change (G b).Adj u x; rw [← mem_pal,pal_comm,a0];simp
  · change (G e).Adj y v; rw [← mem_pal,e0];simp
  · change (G h).Adj y v; rw [← mem_pal,e0];simp
  · change (G c).Adj u y; rw [← mem_pal,pal_comm,hc];simp
  change (G d).Adj x v; rw [← mem_pal,hd];simp
end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

variable {a₁ a₂ b₁ b₂ k l : C}

def Ahead (p : Plan n) (k : C) (u v : V n) : Prop :=
  (k = 0 ∧ rank p v < rank p u) ∨ (k = 7 ∧ rank p u < rank p v)

lemma Ahead.stop (h : Ahead p k u v) (b : Best p G)
    (d : Dbl G u s) (g : Gap G v s) (q : Gap G u t)
    (r : MP G u v s z) (e : (G k).Adj u z) : Ahead p k z t := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · have := b.terminalHigh d g q r e;left;exact ⟨rfl,by omega⟩
  have := b.terminalLow d g q r e;right;exact ⟨rfl,by omega⟩

lemma Ahead.must (h : Ahead p k u v) (b : Best p G)
    (d : Dbl G u s) (g : Gap G v s) (r : MP G u v s z)
    (m : (G i).Adj u z) : Mid i ∨ i = k := by
  rcases h with ⟨rfl,e⟩|⟨rfl,e⟩
  · by_cases q : i = 0
    · exact .inr q
    exact .inl ⟨q,by rintro rfl; exact b.forbid7 d g e.le r m⟩
  by_cases q : i = 7
  · exact .inr q
  exact .inl ⟨by rintro rfl; exact b.forbid0 d g e.le r m,q⟩

lemma Good.arc (g : Good p G) (ne : u ≠ v) (m : Mid i)
    (l : (G i).Adj u s) (h : (G i).Adj v t) (nt : t ≠ u) :
    Arc G u v s t i :=
  ⟨l,fun e => ne (g.uniq m l.symm e.symm),h,fun e => ne (g.uniq m e.symm h.symm),nt⟩

lemma Good.follow (g : Good p G) (ne : u ≠ v) (m : Mid i)
    (l : (G i).Adj u x) (h : (G i).Adj v t) (nt : t ≠ u)
    (r : MP G u v s x) : MP G u v s t :=
  r.tail ⟨i,m,g.arc ne m l h nt⟩

/-- A row comparison with two matching colors at each end. -/
structure Lane (p : Plan n) (G : Pack n) (u v s t : V n)
    (a₁ a₂ b₁ b₂ k : C) : Prop where
  opt : Best p G
  src : Dbl G u s
  gap : Gap G v s
  far : Dbl G v t
  endgap : Gap G u t
  pair : pal G u v = {5}
  first : (G a₁).Adj u s
  other : (G a₂).Adj u s
  rev1 : (G b₁).Adj v t
  rev2 : (G b₂).Adj v t
  ma : Mid a₁
  na : a₁ ≠ 5
  dir : Ahead p k u v
  allC : ∀ j, Mid j → j = a₁ ∨ j = a₂ ∨ j = b₁ ∨ j = b₂ ∨ j = 5 ∨ j = 6

lemma Lane.ne (h : Lane p G u v s t a₁ a₂ b₁ b₂ k) : u ≠ v :=
  (h.gap.symm.ne_dbl h.src.symm).symm

lemma Lane.out (h : Lane p G u v s t a₁ a₂ b₁ b₂ k)
    (ni : i ≠ 5) (q : (G i).Adj v z) : z ≠ u := by
  rintro rfl
  apply ni;rw [←mem_pal,pal_comm,h.pair,mem_singleton] at q;exact q

lemma Lane.terminal (h : Lane p G u v s t a₁ a₂ b₁ b₂ k)
    (r : MP G u v s z) (ns : z ≠ s) (nz : z ≠ v) (q : ¬ (G 6).Adj u z) :
    (G k).Adj u z := by
  have e := ((h.opt.reach h.src h.gap r).quality ns).1
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr e
  rw [mem_pal] at hi
  rcases h.dir.must h.opt h.src h.gap r hi with mi|rfl
  · rcases h.allC i mi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (ns (h.opt.good.uniq mi hi h.first)).elim
    · exact (ns (h.opt.good.uniq mi hi h.other)).elim
    · exact (h.opt.no_cross h.src h.gap h.endgap h.far
        (h.opt.good.follow h.ne mi hi h.rev1 h.endgap.1.symm r)).elim
    · exact (h.opt.no_cross h.src h.gap h.endgap h.far
        (h.opt.good.follow h.ne mi hi h.rev2 h.endgap.1.symm r)).elim
    · have c : (G 5).Adj u v := by rw [← mem_pal,h.pair];simp
      exact (nz (h.opt.good.uniq mi hi c)).elim
    exact (q hi).elim
  exact hi
end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}
variable {a₁ a₂ b₁ b₂ k l c d : C}

/-- One matching step or two, the latter through color 6. -/
structure Arm (G : Pack n) (u v s z : V n) (i k : C) : Prop where
  first : (G i).Adj u s
  last : (G k).Adj v z
  src : Mid i
  dst : Mid k
  term : z ≠ u
  route : k = i ∨ (k = 6 ∧ ∃ r, (G i).Adj v r ∧ (G k).Adj u r)

lemma Lane.arm (h : Lane p G u v s t a₁ a₂ b₁ b₂ k) :
    ∃ z i, Arm G u v s z a₁ i ∧ (G k).Adj u z := by
  obtain ⟨r,vr,_⟩ := h.opt.good.mate h.ma v
  have pr := h.opt.good.follow h.ne h.ma h.first vr (h.out h.na vr) (.refl (a := s))
  by_cases rel : (G 6).Adj u r
  · obtain ⟨z,vz,_⟩ := h.opt.good.mate (show Mid 6 by decide) v
    have zu := h.out (by decide) vz
    have pz := h.opt.good.follow h.ne (by decide) rel vz zu pr
    exact ⟨z,6,⟨h.first,vz,h.ma,by decide,zu,.inr ⟨rfl,r,vr,rel⟩⟩,
      h.terminal pz (by rintro rfl;exact h.gap.avoid _ vz) vz.ne.symm
        (fun q => h.ne (h.opt.good.uniq (by decide) q.symm vz.symm))⟩
  exact ⟨r,a₁,⟨h.first,vr,h.ma,h.ma,h.out h.na vr,.inl rfl⟩,
    h.terminal pr (by rintro rfl;exact h.gap.avoid _ vr) vr.ne.symm rel⟩

lemma Arm.exclusive (h : Arm G u v s z i k) (f : ∀ r, (G 6).Adj u r → ¬(G i).Adj v r) :
    k = i := by
  rcases h.route with e|⟨rfl,r,q,j⟩
  · exact e
  exact (f r j q).elim

lemma Arm.interlock (a : Arm G u v s z i k) (b : Arm G v u t w j l)
    (opt : Best p G) (d : Dbl G u s) (g : Gap G v s) (e : Dbl G v t) (q : Gap G u t) :
    k = i ∨ l = j := by
  have ne := (g.symm.ne_dbl d.symm).symm
  rcases a.route with h|⟨rfl,r,ra,rb⟩
  · exact .inl h
  rcases b.route with h|⟨rfl,f,fa,fb⟩
  · exact .inr h
  have l1 : MP G u v s r :=
    opt.good.follow ne a.src a.first ra rb.ne.symm .refl
  have l2 := opt.good.follow ne a.dst rb fb fa.ne.symm l1
  exact (opt.no_cross d g q e (opt.good.follow ne b.src fa b.first q.1.symm l2)).elim

lemma Arm.path (a : Arm G u v s z i k) (g : Good p G) (ne : u ≠ v) :
    MP G u v s z := by
  rcases a.route with rfl|⟨_,r,h,q⟩
  · exact g.follow ne a.src a.first a.last a.term .refl
  exact g.follow ne a.dst q a.last a.term (g.follow ne a.src a.first h q.ne.symm .refl)

lemma Arm.separate (a : Arm G u v s z i k) (b : Arm G u v s w j l)
    (opt : Best p G) (d : Dbl G u s) (g : Gap G v s) (ni : k ≠ l) : z ≠ w := by
  rintro rfl
  have mp := a.path opt.good (g.symm.ne_dbl d.symm).symm
  obtain ⟨c,_,eq⟩ := ((opt.reach d g mp).quality
    (by rintro rfl;exact g.avoid _ a.last)).2
  have hk := mem_pal.mpr a.last
  have hl := mem_pal.mpr b.last
  rw [eq,mem_singleton] at hk hl
  exact ni (hk.trans hl.symm)

lemma Arm.transfer (a : Arm G u v s z i k) (hi : H i = G i) (hk : H k = G k) :
    Arm H u v s z i k := by
  refine ⟨hi.symm ▸ a.first,hk.symm ▸ a.last,a.src,a.dst,a.term,?_⟩
  rcases a.route with h|⟨h,r,e,f⟩
  · exact .inl h
  exact .inr ⟨h,r,hi.symm ▸ e,hk.symm ▸ f⟩
end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}
variable {a₁ a₂ b₁ b₂ k l c d : C}

structure Run (p : Plan n) (G H : Pack n) (u v s z : V n) (i k : C) : Prop where
  opt : Best p H
  rep : Dbl H u z
  gap : Gap H v z
  active : (H k).Adj u z
  keep : ∀ j, j ≠ i → j ≠ k → H j = G j
  outer : ∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v → pal H x y = pal G x y
  retain : ∀ x y, Gap G x y → s(x,y) ≠ s(v,s) → Gap H x y

lemma Rolled.retain (h : Rolled p G H u v s z i)
    (q : Gap G x y) (e : s(x,y) ≠ s(v,s)) : Gap H x y := by
  rw [←mem_holes,h.gaps]
  exact mem_insert.mpr (.inr (mem_erase.mpr ⟨e,mem_holes.mpr q⟩))

lemma Good.rollStep (g : Best p G) (d : Dbl G u s) (e : Gap G v s)
    (mi : Mid i) (a : (G i).Adj u s) (b : (G i).Adj v z) (ne : z ≠ u) :
    ∃ H, Rolled p G H u v s z i := by
  have uv := (e.symm.ne_dbl d.symm).symm
  exact g.roll d e a b (fun q => uv (g.good.uniq mi q.symm b.symm)) ne

lemma Arm.run (h : Arm G u v s z i k) (opt : Best p G) (d : Dbl G u s)
    (g : Gap G v s) (mi : i ≠ 6) :
    ∃ H, Run p G H u v s z i k := by
  rcases h.route with rfl|⟨rfl,r,l,m⟩
  · obtain ⟨H,q⟩ := Good.rollStep opt d g h.src h.first h.last h.term
    exact ⟨H,q.best,q.rep,q.hole,by rw [←mem_pal,q.gain];simp,fun j e _ => q.rest j e,
      fun _ _ => q.toEdit.off,fun _ _ => q.retain⟩
  obtain ⟨H,q⟩ := Good.rollStep opt d g h.src h.first l m.ne.symm
  have eq := q.rest 6 mi.symm
  obtain ⟨K,f⟩ := Good.rollStep q.best q.rep q.hole h.dst (eq.symm ▸ m) (eq.symm ▸ h.last) h.term
  refine ⟨K,f.best,f.rep,f.hole,by rw [←mem_pal,f.gain];simp,
    fun j a b => (f.rest j b).trans (q.rest j a),
    fun x y a b c d => (f.toEdit.off a b c d).trans (q.toEdit.off a b c d),?_⟩
  intro x y xy ng
  apply f.retain (q.retain xy ng)
  intro e
  have h0 := mem_holes.mpr xy
  rw [e,mem_holes] at h0
  exact h0.avoid _ l

lemma twoHits (a : (G i).Adj u v) (b : (G j).Adj u v) (ne : i ≠ j) : Dbl G u v := by
  apply le_trans (show 2 ≤ #({i,j} : Finset C) by simp [ne])
  exact card_le_card (by simp [insert_subset_iff,a,b])

lemma Gap.near (g : Gap G v s) (d : Dbl G u s) (_q : Gap G u t) :
    s(u,t) ≠ s(v,s) := by
  have h1 := (g.symm.ne_dbl d.symm).symm
  have h2 := d.ne
  simp [h1,h2]

structure Depart (p : Plan n) (G H : Pack n) (u v z w : V n) (i j k l : C) : Prop where
  opt : Best p H
  pos : Dbl H u z
  neg : Dbl H v w
  gp : Gap H v z
  gn : Gap H u w
  left : (H k).Adj u z
  right : (H l).Adj v w
  keep : ∀ c, c ≠ i → c ≠ k → c ≠ j → c ≠ l → H c = G c
  outer : ∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v → pal H x y = pal G x y

lemma depart (opt : Best p G)
    (d : Dbl G u s) (g : Gap G v s) (q : Gap G u t)
    (f : Arm G u v s z i k) (h : Arm G v u t w j l)
    (red : (G 0).Adj u z) (oth : (G c).Adj v t) (ic : i ≠ 6) (jc : j ≠ 6)
    (ij : i ≠ j) (il : i ≠ l) (kj : k ≠ j) (kl : k ≠ l)
    (co : c ≠ i) (ck : c ≠ k) (cj : c ≠ j) :
    ∃ H, Depart p G H u v z w i j k l := by
  obtain ⟨H,u1⟩ := f.run opt d g ic
  have v1 := u1.keep j ij.symm kj.symm
  have arm := h.transfer v1 (u1.keep l il.symm kl.symm)
  have rep := twoHits (show (H c).Adj v t by rw [u1.keep c co ck];exact oth) arm.first cj
  obtain ⟨K,v2⟩ := arm.run u1.opt rep (u1.retain _ _ q (g.near d q)) jc
  have save := v2.keep k kj kl
  have pos : Dbl K u z := by
    have kr : (K 0).Adj u z := by
      rw [v2.keep 0 h.src.1.symm h.dst.1.symm,u1.keep 0 f.src.1.symm f.dst.1.symm]
      exact red
    exact twoHits kr (show (K k).Adj u z by rw [save];exact u1.active) f.dst.1.symm
  exact ⟨K,v2.opt,pos,v2.rep,v2.retain _ _ u1.gap (u1.gap.near u1.rep
    (u1.retain _ _ q (g.near d q)) |>.symm),v2.gap,save.symm ▸ u1.active,v2.active,
    fun _ a b c d => (v2.keep _ c d).trans (u1.keep _ a b),
    fun _ _ a b c d => (v2.outer _ _ b a d c).trans (u1.outer _ _ a b c d)⟩
end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}
variable {a₁ a₂ b₁ b₂ k l c d : C}

lemma Dbl.another (d : Dbl G x y) (k : C) : ∃ i, i ≠ k ∧ (G i).Adj x y := by
  by_contra! bad
  have sub : pal G x y ⊆ {k} := by
    intro i hi
    rw [mem_singleton]
    by_contra ne;exact bad i ne (mem_pal.mp hi)
  have h := card_le_card sub
  rw [card_singleton] at h
  unfold Dbl mult at d;omega

/-- The two opposite repeats after the two row exchanges and the transposition. -/
structure Cross (p : Plan n) (G : Pack n) (u v z w : V n) : Prop where
  opt : Best p G
  near : Dbl G u v
  far : Dbl G z w
  gw : Gap G u w
  gz : Gap G z v

lemma Cross.flip (r : Cross p G u v z w) : Cross p G v u w z :=
  ⟨r.opt,r.near.symm,r.far.symm,r.gz.symm,r.gw.symm⟩

lemma Cross.other (r : Cross p G u v z w)
    (hi : rank p u < rank p z) (lo : rank p w < rank p v) (l : C) :
    ∃ j, Mid j ∧ j ≠ l ∧ (G j).Adj z w ∧ ¬(G j).Adj u v := by
  obtain ⟨j,e,m⟩ := r.far.another l
  have mj := r.opt.pure r.far.symm r.gz.symm r.gw.symm lo hi j m.symm
  exact ⟨j,mj,e,m,fun a => r.opt.shared r.far r.near r.gw mj m a⟩

lemma Cross.step (r : Cross p G u v z w) (h : Ahead p k z u)
    (low : ¬ Ahead p k s v) (sz : s ≠ z) (sw : s ≠ w)
    (mi : Mid i) (l : (G i).Adj z w) (a : (G i).Adj u s) :
    ∃ j, Mid j ∧ (G j).Adj z s ∧ ¬(G j).Adj u v ∧ ¬(G j).Adj z w := by
  have zu := (r.gw.symm.ne_dbl r.far.symm).symm
  have q : MP G z u w s := r.opt.good.follow zu mi l a sz .refl
  have nz := ((r.opt.reach r.far r.gw q).quality sw).1
  obtain ⟨j,b⟩ := nonempty_iff_ne_empty.mpr nz
  rw [mem_pal] at b
  have mj : Mid j := by
    rcases h.must r.opt r.far r.gw q b with y|rfl
    · exact y
    exact (low (h.stop r.opt r.far r.gw r.gz q b)).elim
  refine ⟨j,mj,b,?_,fun e => sw (r.opt.good.uniq mj b e)⟩
  intro e
  exact r.opt.no_cross r.far r.gw r.gz r.near
    (r.opt.good.follow zu mj b e r.gz.1.symm q)

structure Spun (p : Plan n) (G H : Pack n) (u v z w : V n) (i j k l : C) : Prop
    extends Cross p H u v z w where
  took : (H k).Adj u v
  gave : (H l).Adj z w
  keep : ∀ c, c ≠ i → c ≠ k → c ≠ j → c ≠ l → H c = G c
  off : ∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
    ∀ c, c ≠ k → c ≠ l → (H c).Adj x y → (G c).Adj x y

lemma Depart.spin (q : Depart p G H u v z w i j k l) (mk : Mid k) (ml : Mid l) :
    ∃ K, Spun p G K u v z w i j k l := by
  obtain ⟨T,e⟩ := q.opt.transpose mk ml q.pos.symm q.neg q.gp.symm q.left.symm q.right
  refine ⟨T,⟨e.best,e.first.symm,e.second,sameGap e.eq q.gn,sameGap e.eq q.gp.symm⟩,
    e.left.symm,e.right,fun c a b d f => (e.keep c b f).trans (q.keep c a b d f),?_⟩
  intro x y xu xv yu yv c ck cl a
  rw [e.keep c ck cl,← mem_pal,q.outer x y xu xv yu yv,mem_pal] at a
  exact a

lemma notColor {A : Pack n} (h : ¬(A i).Adj x y) (e : (A j).Adj x y) :
    i ≠ j := fun eq => h (eq.symm ▸ e)

end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}
variable {a₁ a₂ b₁ b₂ k l c d : C}

def Cell (G : Pack n) (x v z w : V n) (k l a₂ b₂ : C) : Prop :=
  ∃ t, Mid t ∧ t ≠ 5 ∧ t ≠ k ∧ t ≠ l ∧ (G t).Adj z w ∧
    (t = a₂ → (G 3).Adj x z ∨ (G 4).Adj x z) ∧
    (t = b₂ → (G 1).Adj v w ∨ (G 2).Adj v w)

lemma Named.forceX (f : Named p G x y u v) (h : rank p v < rank p z)
    (m : Mid c) (nc : c ≠ 5) (e : (G c).Adj z x) :
    (G 3).Adj x z ∨ (G 4).Adj x z := by
  have zu : z ≠ u := ne_of_apply_ne (rank p) (lt_of_le_of_lt f.uv h).ne.symm
  have zv := ne_of_apply_ne (rank p) h.ne.symm
  have n1 : c ≠ 1 := by rintro rfl;exact zu (f.opt.good.uniq m e.symm f.a1.symm)
  have n2 : c ≠ 2 := by rintro rfl;exact zu (f.opt.good.uniq m e.symm f.a2.symm)
  have n6 : c ≠ 6 := by rintro rfl;exact zv (f.opt.good.uniq m e.symm f.d6)
  have t : c = 3 ∨ c = 4 := by unfold Mid C at *;omega
  rcases t with rfl|rfl
  · exact .inl e.symm
  exact .inr e.symm

lemma Named.forceY (f : Named p G x y u v) (h : rank p w < rank p x)
    (m : Mid c) (nc : c ≠ 5) (e : (G c).Adj w v) :
    (G 1).Adj v w ∨ (G 2).Adj v w := by
  have wy := ne_of_apply_ne (rank p) (lt_of_lt_of_le h f.xy).ne
  have wx := ne_of_apply_ne (rank p) h.ne
  have n3 : c ≠ 3 := by rintro rfl;exact wy (f.opt.good.uniq m e.symm f.b3.symm)
  have n4 : c ≠ 4 := by rintro rfl;exact wy (f.opt.good.uniq m e.symm f.b4.symm)
  have n6 : c ≠ 6 := by rintro rfl;exact wx (f.opt.good.uniq m e.symm f.d6.symm)
  have t : c = 1 ∨ c = 2 := by unfold Mid C at *;omega
  rcases t with rfl|rfl
  · exact .inl e.symm
  exact .inr e.symm

def Split (a₁ a₂ b₁ b₂ k l : C) : Prop :=
  a₁ ≠ 6 ∧ b₁ ≠ 6 ∧ a₁ ≠ b₁ ∧ a₁ ≠ l ∧ k ≠ b₁ ∧ k ≠ l ∧
  b₂ ≠ a₁ ∧ b₂ ≠ k ∧ b₂ ≠ b₁ ∧ b₂ ≠ l ∧
  a₂ ≠ a₁ ∧ a₂ ≠ k ∧ a₂ ≠ b₁ ∧ a₂ ≠ l ∧
  (5 : C) ≠ a₁ ∧ (5 : C) ≠ k ∧ (5 : C) ≠ b₁ ∧ (5 : C) ≠ l

lemma Named.cell (f : Named p G x y u v)
    (a : Arm G u y x z a₁ k) (b : Arm G y u v w b₁ l)
    (hz : rank p v < rank p z) (hw : rank p w < rank p x)
    (red : (G 0).Adj u z)
    (a' : (G a₂).Adj u x) (b' : (G b₂).Adj y v)
    (sep : Split a₁ a₂ b₁ b₂ k l) : Cell G x v z w k l a₂ b₂ := by
  obtain ⟨a6,b6,ab,al,kb,kl,ba,bk,bb,bl,aa,ak,ab',al',f1,f2,f3,f4⟩ := sep
  obtain ⟨H,r⟩ := depart f.opt f.l.symm f.low.symm f.left.gap a b red b' a6 b6 ab al kb kl ba bk bb
  obtain ⟨T,q⟩ := r.spin a.dst b.dst
  have hu := lt_of_le_of_lt f.uv hz
  have hy := lt_of_lt_of_le hw f.xy
  have wy := ne_of_apply_ne (rank p) hy.ne
  have zu := ne_of_apply_ne (rank p) hu.ne.symm
  have zy := ne_of_apply_ne (rank p) (lt_trans f.left.yu hu).ne.symm
  have wu := ne_of_apply_ne (rank p) (lt_trans hw f.left.xu).ne
  have zx := ne_of_apply_ne (rank p) (lt_trans f.left.xu hu).ne.symm
  have vw := ne_of_apply_ne (rank p) (lt_trans hw f.left.xa).ne.symm
  have z5 : (T 5).Adj u y := by rw [q.keep 5 f1 f2 f3 f4];exact f.c5
  obtain ⟨t,mt,tl,tw,tu⟩ := q.other hu hy l
  have tk := notColor tu q.took
  refine ⟨t,mt,notColor tu z5,tk,tl,q.off z w zu zy wu wy t tk tl tw,?_,?_⟩
  · rintro rfl
    have ax : (T t).Adj u x := by rw [q.keep t aa ak ab' al'];exact a'
    have nh : ¬Ahead p 0 x y := by simp [Ahead,not_lt_of_ge f.xy]
    obtain ⟨m,mm,mz,m1,m2⟩ := q.step (k := 0) (.inl ⟨rfl,hu⟩) nh zx.symm
      (ne_of_apply_ne _ hw.ne.symm) mt tw ax
    exact f.forceX hz mm (notColor m1 z5) (q.off z x zu zy f.left.xne f.low.1 _
      (notColor m1 q.took) (notColor m2 q.gave) mz)
  rintro rfl
  have by' : (T t).Adj y v := by rw [q.keep t ba bk bb bl];exact b'
  have nh : ¬Ahead p 7 v u := by simp [Ahead,not_lt_of_ge f.uv]
  obtain ⟨m,mm,mz,m1,m2⟩ := q.toCross.flip.step (k := 7) (.inr ⟨rfl,hy⟩) nh vw
    (ne_of_apply_ne _ hz.ne) mt tw.symm by'
  exact f.forceY hw mm (notColor m1 z5.symm) (q.off w v wu wy f.left.gap.1.symm
    f.left.rev.yne.symm _ (notColor m1 q.took.symm) (notColor m2 q.gave.symm) mz)
end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}
variable {a₁ a₂ b₁ b₂ k l c d : C}

lemma Named.pair (f : Named p G x y u v) : pal G u y = {5} := by
  rw [pal_comm]
  apply (eq_of_subset_of_card_le (s := ({5} : Finset C)) ?_ ?_).symm
  · exact singleton_subset_iff.mpr (mem_pal.mpr f.c5.symm)
  rw [card_singleton];exact (f.cover f.left.gap.1).cc.le

lemma Named.laneA (f : Named p G x y u v) : Lane p G u y x v 1 2 3 4 0 :=
  ⟨f.opt,f.l.symm,f.low.symm,f.r,f.left.gap,f.pair,
    f.a1,f.a2,f.b3,f.b4,by decide,by decide,.inl ⟨rfl,f.left.yu⟩,by decide⟩
lemma Named.laneB (f : Named p G x y u v) : Lane p G u y x v 2 1 3 4 0 :=
  ⟨f.opt,f.l.symm,f.low.symm,f.r,f.left.gap,f.pair,
    f.a2,f.a1,f.b3,f.b4,by decide,by decide,.inl ⟨rfl,f.left.yu⟩,by decide⟩
lemma Named.laneC (f : Named p G x y u v) : Lane p G y u v x 3 4 1 2 7 :=
  ⟨f.opt,f.r,f.left.gap,f.l.symm,f.low.symm,(pal_comm ..).trans f.pair,
    f.b3,f.b4,f.a1,f.a2,by decide,by decide,.inr ⟨rfl,f.left.yu⟩,by decide⟩
lemma Named.laneD (f : Named p G x y u v) : Lane p G y u v x 4 3 1 2 7 :=
  ⟨f.opt,f.r,f.left.gap,f.l.symm,f.low.symm,(pal_comm ..).trans f.pair,
    f.b4,f.b3,f.a1,f.a2,by decide,by decide,.inr ⟨rfl,f.left.yu⟩,by decide⟩

def Domain (k l : C) : Prop := (k = 1 ∧ l = 3) ∨ (k = 6 ∧ l = 3) ∨ (k = 1 ∧ l = 6)
lemma Domain.splits (h : Domain k l) :
    Split 1 2 3 4 k l ∧ Split 1 2 4 3 k 4 ∧ Split 2 1 3 4 2 l ∧ Split 2 1 4 3 2 4 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp +decide [Split]

structure Panel (p : Plan n) (G : Pack n) (X : C → V n) (k l : C) : Prop where
  opt : Best p G
  inj : Function.Injective X
  domain : Domain k l
  hole : Gap G (X 0) (X 1)
  e1 : (G 1).Adj (X 0) (X 2)
  e2 : (G 2).Adj (X 0) (X 2)
  e3 : (G 3).Adj (X 1) (X 3)
  e4 : (G 4).Adj (X 1) (X 3)
  e5 : (G 5).Adj (X 1) (X 2)
  e6 : (G 6).Adj (X 0) (X 3)
  e7 : (G k).Adj (X 1) (X 4)
  e8 : (G 2).Adj (X 1) (X 5)
  e9 : (G l).Adj (X 2) (X 6)
  e10 : (G 4).Adj (X 2) (X 7)
  t00 : Cell G (X 0) (X 3) (X 4) (X 6) k l 2 4
  t01 : Cell G (X 0) (X 3) (X 4) (X 7) k 4 2 3
  t10 : Cell G (X 0) (X 3) (X 5) (X 6) 2 l 1 4
  t11 : Cell G (X 0) (X 3) (X 5) (X 7) 2 4 1 3

lemma Named.inj (f : Named p G x y u v)
    (h1 : rank p v < rank p z) (h2 : rank p v < rank p w)
    (h3 : rank p a < rank p x) (h4 : rank p b < rank p x) (e : z ≠ w) (d : a ≠ b) :
    Function.Injective (fun i : C => [x,y,u,v,z,w,a,b].get i) := by
  have hl := f.xy
  have hr := f.uv
  have hm := f.left.yu
  have hxy := f.low.1
  have huv := f.left.gap.1
  have nd : [x,y,u,v,z,w,a,b].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind (splits := 60)
  exact List.nodup_iff_injective_get.mp nd


lemma Named.panel (f : Named p G x y u v) :
    ∃ X k l, Panel p G X k l := by
  obtain ⟨z,i,A,rz⟩ := f.laneA.arm
  obtain ⟨w,i',B,rw⟩ := f.laneB.arm
  obtain ⟨a,j,D,ba⟩ := f.laneC.arm
  obtain ⟨b,j',E,bb⟩ := f.laneD.arm
  have iq := B.exclusive f.sepL
  have jq := E.exclusive f.sepR
  subst i' j'
  have ia : i = 1 ∨ i = 6 := A.route.imp_right And.left
  have jb : j = 3 ∨ j = 6 := D.route.imp_right And.left
  have de := A.interlock D f.opt f.l.symm f.low.symm f.r f.left.gap
  have h : Domain i j := by unfold Domain;grind
  have nu := f.laneA.ne
  have h1 := f.opt.terminalHigh f.l.symm f.low.symm f.left.gap (A.path f.opt.good nu) rz
  have h2 := f.opt.terminalHigh f.l.symm f.low.symm f.left.gap (B.path f.opt.good nu) rw
  have h3 := f.opt.terminalLow f.r f.left.gap f.low.symm (D.path f.opt.good nu.symm) ba
  have h4 := f.opt.terminalLow f.r f.left.gap f.low.symm (E.path f.opt.good nu.symm) bb
  have l1 : rank p v < rank p z := by omega
  have l2 : rank p v < rank p w := by omega
  have l3 : rank p a < rank p x := by omega
  have l4 : rank p b < rank p x := by omega
  have hzw := A.separate B f.opt f.l.symm f.low.symm (by rcases ia with rfl|rfl <;> decide)
  have hab := D.separate E f.opt f.r f.left.gap (by rcases jb with rfl|rfl <;> decide)
  obtain ⟨s1,s2,s3,s4⟩ := h.splits
  exact ⟨(fun i : C => [x,y,u,v,z,w,a,b].get i),i,j,
    f.opt,f.inj l1 l2 l3 l4 hzw hab,h,f.low,
    f.a1.symm,f.a2.symm,f.b3,f.b4,f.c5.symm,f.d6,A.last,B.last,D.last,E.last,
    f.cell A D l1 l3 rz f.a2 f.b4 s1,f.cell A E l1 l4 rz f.a2 f.b3 s2,
    f.cell B D l2 l3 rw f.a1 f.b4 s3,f.cell B E l2 l4 rw f.a1 f.b3 s4⟩
end
end K6

namespace K6
open Finset SimpleGraph
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}
variable {a₁ a₂ b₁ b₂ k l c d : C}

abbrev Triple := C × C × C
abbrev Drawing := List Triple
def revEdge (e : Triple) : Triple := (e.2.1,e.1,e.2.2)
def arcs (A : Drawing) : Drawing := A ++ A.map revEdge
abbrev Covers (A : Drawing) (x y : C) : Prop :=
  ∃ e ∈ arcs A, e.1 = x ∧ e.2.1 = y
abbrev Uses (A : Drawing) (x c : C) : Prop :=
  ∃ e ∈ arcs A, e.1 = x ∧ e.2.2 = c
abbrev Valid (A B : Drawing) : Prop :=
  (∀ e ∈ arcs A, Mid e.2.2 ∧ Uses B e.1 e.2.2 ∧ Covers B e.1 e.2.1) ∧
  (∀ e ∈ arcs B, e.1 ≠ e.2.1 ∧ Uses A e.1 e.2.2 ∧
    ∀ f ∈ arcs B, f.1 = e.1 → f.2.2 = e.2.2 → f.2.1 = e.2.1) ∧
  Covers B 0 1
abbrev Fit (E : C → C → C → Prop) (A : Drawing) : Prop :=
  ∀ e ∈ A, E e.1 e.2.1 e.2.2
abbrev Reads (G : Pack n) (X : C → V n) (a b i : C) := (G i).Adj (X a) (X b)

variable {A B : Drawing} {X : C → V n}
lemma mem_arcs (e : Triple) : e ∈ arcs A ↔ e ∈ A ∨ revEdge e ∈ A := by
  simp only [arcs,List.mem_append,List.mem_map]
  constructor
  · rintro (m|⟨a,b,rfl⟩)
    · exact .inl m
    exact .inr b
  rintro (m|m)
  · exact .inl m
  exact .inr ⟨_,m,rfl⟩

def InDraw (X : C → V n) (A : Drawing) (i : C) (u v : V n) : Prop :=
  ∃ e ∈ arcs A, i = e.2.2 ∧ u = X e.1 ∧ v = X e.2.1

lemma InDraw.symm (h : InDraw X A i x y) : InDraw X A i y x := by
  obtain ⟨e,m,h,u,v⟩ := h
  exact ⟨revEdge e,(mem_arcs _).mpr ((mem_arcs _).mp m).symm,h,v,u⟩
lemma InDraw.edge (h : InDraw X A i x y) (q : Fit (Reads G X) A) : (G i).Adj x y := by
  obtain ⟨e,m,rfl,rfl,rfl⟩ := h
  rcases (mem_arcs _).mp m with m|m
  · exact q e m
  exact (q _ m).symm

lemma Valid.mid (h : Valid A B) (m : InDraw X A i x y) : Mid i := by
  obtain ⟨e,m,rfl,_⟩ := m
  exact (h.1 e m).1
lemma Valid.put (h : Valid A B) (m : InDraw X A i x y) : ∃ j, InDraw X B j x y := by
  obtain ⟨e,m,rfl,rfl,rfl⟩ := m
  obtain ⟨f,fm,a,b⟩ := (h.1 e m).2.2
  exact ⟨_,f,fm,rfl,congrArg X a.symm,congrArg X b.symm⟩
lemma Valid.forward (h : Valid A B) (m : InDraw X A i x y) : ∃ z, InDraw X B i x z := by
  obtain ⟨e,m,rfl,rfl,rfl⟩ := m
  obtain ⟨f,fm,a,b⟩ := (h.1 e m).2.1
  exact ⟨_,f,fm,b.symm,congrArg X a.symm,rfl⟩
lemma Valid.reverse (h : Valid A B) (m : InDraw X B i x y) : ∃ z, InDraw X A i x z := by
  obtain ⟨e,m,rfl,rfl,rfl⟩ := m
  obtain ⟨f,fm,a,b⟩ := (h.2.1 e m).2.1
  exact ⟨_,f,fm,b.symm,congrArg X a.symm,rfl⟩
lemma Valid.out (h : Valid A B) (hx : Function.Injective X)
    (m : InDraw X B i x y) : x ≠ y := by
  obtain ⟨e,m,rfl,rfl,rfl⟩ := m
  exact fun eq => (h.2.1 e m).1 (hx eq)
lemma Valid.unique (h : Valid A B) (hx : Function.Injective X)
    (m : InDraw X B i x y) (s : InDraw X B i x z) : y = z := by
  obtain ⟨e,m,rfl,rfl,rfl⟩ := m
  obtain ⟨f,l,hc,he,rfl⟩ := s
  exact congrArg X ((h.2.1 e m).2.2 f l (hx he.symm) hc.symm).symm

def rebox (h : Valid A B) (hx : Function.Injective X) (G : Pack n) : Pack n :=
  fun i => {
    Adj := fun x y => InDraw X B i x y ∨ (G i).Adj x y ∧ ¬InDraw X A i x y
    symm := ⟨by
      intro x y h
      rcases h with l|⟨e,q⟩
      · exact .inl l.symm
      exact .inr ⟨e.symm,fun m => q m.symm⟩⟩
    loopless := ⟨by
      intro x k
      rcases k with l|r
      · exact h.out hx l rfl
      exact r.1.ne rfl⟩ }

end
end K6

namespace K6
open Finset SimpleGraph
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}
variable {a₁ a₂ b₁ b₂ k l c d : C}

variable {A B : Drawing} {X : C → V n}

lemma Good.rebox (g : Good p G) (h : Valid A B) (hx : Function.Injective X)
    (fa : Fit (Reads G X) A) : Good p (K6.rebox h hx G) := by
  intro i x
  by_cases m : ∃ y, InDraw X A i x y
  · obtain ⟨w,q⟩ := m
    have mi := h.mid q
    obtain ⟨y,l⟩ := h.forward q
    rw [p.single x i mi]
    apply Set.ncard_eq_one.mpr
    refine ⟨y,?_⟩
    ext u
    rw [mem_neighborSet,Set.mem_singleton_iff]
    constructor
    · rintro (s|⟨e,r⟩)
      · exact h.unique hx s l
      have := g.uniq mi e (q.edge fa)
      exact (r (this.symm ▸ q)).elim
    rintro rfl;exact .inl l
  have eq : ((K6.rebox h hx G i).neighborSet x) = (G i).neighborSet x := by
    ext y
    rw [mem_neighborSet,mem_neighborSet]
    constructor
    · rintro (q|⟨e,_⟩)
      · exact (m (h.reverse q)).elim
      exact e
    intro e;exact .inr ⟨e,fun h => m ⟨_,h⟩⟩
  rw [eq];exact g i x

lemma Best.reject (r : Best p G) (hx : Function.Injective X)
    (g : Gap G (X 0) (X 1)) (A B : Drawing) (h : Valid A B)
    (f : Fit (Reads G X) A) : False := by
  let H := K6.rebox h hx G
  have sub : holes H ⊆ holes G := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_holes,mem_holes]
      intro m
      refine ⟨m.1,eq_empty_iff_forall_notMem.mpr ?_⟩
      intro i l
      by_cases a : InDraw X A i x y
      · obtain ⟨j,z⟩ := h.put a
        exact m.avoid j (.inl z)
      exact m.avoid i (.inr ⟨mem_pal.mp l,a⟩)
  apply r.noDelete (r.good.rebox h hx f) sub g
  obtain ⟨e,m,l,q⟩ := h.2.2
  exact fun u => u.avoid e.2.2 (.inl ⟨e,m,rfl,congrArg X l.symm,congrArg X q.symm⟩)

/-- A predicate on the eight labels permits extraction of a concrete replacement. -/
def Blocked (E : C → C → C → Prop) : Prop :=
  ∃ A B : Drawing, Valid A B ∧ Fit E A

lemma Panel.blocked {X : C → V n} (h : Panel p G X k l)
    (m : Blocked (Reads G X)) : False := by
  obtain ⟨a,b,e,f⟩ := m
  exact h.opt.reject h.inj h.hole a b e f

end
end K6

namespace K6
noncomputable section
abbrev LabelEdges := C → C → C → Prop
def fitTest (A B : Drawing) : Bool :=
  (arcs A).all (fun e => decide (Mid e.2.2) &&
    (arcs B).any (fun f => f.1 == e.1 && f.2.2 == e.2.2) &&
    (arcs B).any (fun f => f.1 == e.1 && f.2.1 == e.2.1)) &&
  (arcs B).all (fun e => (!(e.1 == e.2.1)) &&
    (arcs A).any (fun f => f.1 == e.1 && f.2.2 == e.2.2) &&
    (arcs B).all (fun f => !(f.1 == e.1 && f.2.2 == e.2.2) || f.2.1 == e.2.1)) &&
  (arcs B).any (fun e => e.1 == 0 && e.2.1 == 1)

lemma fitTest_ok (A B : Drawing) (h : fitTest A B = true) : Valid A B := by
  simp only [fitTest,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq,
    beq_iff_eq,Bool.not_eq_true',Bool.or_eq_true,Bool.and_eq_false_imp,
    beq_eq_false_iff_ne] at h
  unfold Valid Uses Covers
  obtain ⟨⟨ha,hb⟩,hc⟩ := h
  refine ⟨fun e m => ⟨(ha e m).1.1,(ha e m).1.2,(ha e m).2⟩,?_,hc⟩
  intro e m
  obtain ⟨⟨d,u⟩,j⟩ := hb e m
  exact ⟨d,u,by intro f mf a b; specialize j f mf; grind⟩

/-- Kernel-checked local replacements. -/
lemma mend0 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 1 3 3) (e3 : E 1 3 4) (e4 : E 1 5 2) (e5 : E 3 7 2) (e6 : E 5 7 3) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(1,3,3),(1,3,4),(1,5,2),(3,7,2),(5,7,3)],
    [(0,1,2),(0,2,1),(1,3,4),(1,5,3),(2,3,2),(3,7,3),(5,7,2)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6]

lemma mend1 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 5 4) (e3 : E 1 3 3) (e4 : E 1 3 4) (e5 : E 2 7 4) (e6 : E 5 7 1) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,5,4),(1,3,3),(1,3,4),(2,7,4),(5,7,1)],
    [(0,1,4),(0,2,2),(0,5,1),(1,3,3),(2,3,4),(2,7,1),(5,7,4)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6]

lemma mend2 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 4 4) (e3 : E 1 3 3) (e4 : E 1 3 4) (e5 : E 2 7 4) (e6 : E 4 7 2) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,4,4),(1,3,3),(1,3,4),(2,7,4),(4,7,2)],
    [(0,1,4),(0,2,1),(0,4,2),(1,3,3),(2,3,4),(2,7,2),(4,7,4)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6]

lemma mend3 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 1 3 3) (e3 : E 1 3 4) (e4 : E 1 4 1) (e5 : E 3 7 1) (e6 : E 4 7 3) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(1,3,3),(1,3,4),(1,4,1),(3,7,1),(4,7,3)],
    [(0,1,1),(0,2,2),(1,3,4),(1,4,3),(2,3,1),(3,7,3),(4,7,1)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6]

lemma mend4 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 4 4) (e3 : E 1 3 3) (e4 : E 1 3 4) (e5 : E 2 6 3) (e6 : E 2 7 4) (e7 : E 4 6 2) (e8 : E 4 7 3) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,4,4),(1,3,3),(1,3,4),(2,6,3),(2,7,4),(4,6,2),(4,7,3)],
    [(0,1,4),(0,2,1),(0,4,2),(1,3,3),(2,3,4),(2,6,2),(2,7,3),(4,6,3),(4,7,4)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8]

lemma mend5 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 1 3 3) (e3 : E 1 3 4) (e4 : E 1 5 2) (e5 : E 3 6 2) (e6 : E 5 6 4) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(1,3,3),(1,3,4),(1,5,2),(3,6,2),(5,6,4)],
    [(0,1,2),(0,2,1),(1,3,3),(1,5,4),(2,3,2),(3,6,4),(5,6,2)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6]

lemma mend6 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 4 3) (e3 : E 1 3 3) (e4 : E 1 3 4) (e5 : E 2 6 3) (e6 : E 2 7 4) (e7 : E 4 6 4) (e8 : E 4 7 2) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,4,3),(1,3,3),(1,3,4),(2,6,3),(2,7,4),(4,6,4),(4,7,2)],
    [(0,1,3),(0,2,1),(0,4,2),(1,3,4),(2,3,3),(2,6,4),(2,7,2),(4,6,3),(4,7,4)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8]

lemma mend7 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 5 3) (e3 : E 1 3 3) (e4 : E 1 3 4) (e5 : E 2 6 3) (e6 : E 5 6 1) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,5,3),(1,3,3),(1,3,4),(2,6,3),(5,6,1)],
    [(0,1,3),(0,2,2),(0,5,1),(1,3,4),(2,3,3),(2,6,1),(5,6,3)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6]

lemma mend8 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 4 3) (e3 : E 1 3 3) (e4 : E 1 3 4) (e5 : E 2 6 3) (e6 : E 4 6 2) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,4,3),(1,3,3),(1,3,4),(2,6,3),(4,6,2)],
    [(0,1,3),(0,2,1),(0,4,2),(1,3,4),(2,3,3),(2,6,2),(4,6,3)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6]

lemma mend9 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 1 3 3) (e3 : E 1 3 4) (e4 : E 1 4 1) (e5 : E 3 6 1) (e6 : E 4 6 4) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(1,3,3),(1,3,4),(1,4,1),(3,6,1),(4,6,4)],
    [(0,1,1),(0,2,2),(1,3,3),(1,4,4),(2,3,1),(3,6,4),(4,6,1)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6]

lemma mend10 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 1 3 3) (e3 : E 1 3 4) (e4 : E 1 4 1) (e5 : E 1 5 2) (e6 : E 3 6 1) (e7 : E 4 6 2) (e8 : E 5 6 4) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(1,3,3),(1,3,4),(1,4,1),(1,5,2),(3,6,1),(4,6,2),(5,6,4)],
    [(0,1,1),(0,2,2),(1,3,3),(1,4,2),(1,5,4),(2,3,1),(3,6,4),(4,6,1),(5,6,2)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8]

lemma mend11 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 1 3 3) (e3 : E 1 3 4) (e4 : E 1 4 1) (e5 : E 1 5 2) (e6 : E 3 6 2) (e7 : E 4 6 4) (e8 : E 5 6 1) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(1,3,3),(1,3,4),(1,4,1),(1,5,2),(3,6,2),(4,6,4),(5,6,1)],
    [(0,1,2),(0,2,1),(1,3,3),(1,4,4),(1,5,1),(2,3,2),(3,6,4),(4,6,1),(5,6,2)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8]

lemma mend12 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 5 3) (e3 : E 1 3 3) (e4 : E 1 3 4) (e5 : E 1 5 2) (e6 : E 2 6 3) (e7 : E 3 6 1) (e8 : E 3 7 2) (e9 : E 5 7 1) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,5,3),(1,3,3),(1,3,4),(1,5,2),(2,6,3),(3,6,1),(3,7,2),(5,7,1)],
    [(0,1,2),(0,2,3),(0,5,1),(1,3,4),(1,5,3),(2,3,2),(2,6,1),(3,6,3),(3,7,1),(5,7,2)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9]

lemma mend13 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 4 3) (e3 : E 0 5 4) (e4 : E 1 3 3) (e5 : E 1 3 4) (e6 : E 1 4 1) (e7 : E 2 7 4) (e8 : E 3 7 1) (e9 : E 5 7 3) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,4,3),(0,5,4),(1,3,3),(1,3,4),(1,4,1),(2,7,4),(3,7,1),(5,7,3)],
    [(0,1,4),(0,2,2),(0,4,1),(0,5,3),(1,3,1),(1,4,3),(2,3,4),(2,7,1),(3,7,3),(5,7,4)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9]

lemma mend14 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 4 3) (e3 : E 1 3 3) (e4 : E 1 3 4) (e5 : E 2 6 3) (e6 : E 4 6 1) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,4,3),(1,3,3),(1,3,4),(2,6,3),(4,6,1)],
    [(0,1,3),(0,2,2),(0,4,1),(1,3,4),(2,3,3),(2,6,1),(4,6,3)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6]

lemma mend15 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 4 4) (e3 : E 1 3 3) (e4 : E 1 3 4) (e5 : E 2 7 4) (e6 : E 4 7 1) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,4,4),(1,3,3),(1,3,4),(2,7,4),(4,7,1)],
    [(0,1,4),(0,2,2),(0,4,1),(1,3,3),(2,3,4),(2,7,1),(4,7,4)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6]

lemma mend16 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 1 3 3) (e3 : E 1 3 4) (e4 : E 1 4 1) (e5 : E 3 6 1) (e6 : E 4 6 3) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(1,3,3),(1,3,4),(1,4,1),(3,6,1),(4,6,3)],
    [(0,1,1),(0,2,2),(1,3,4),(1,4,3),(2,3,1),(3,6,3),(4,6,1)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6]

lemma mend17 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 1 3 3) (e3 : E 1 3 4) (e4 : E 1 5 2) (e5 : E 3 6 2) (e6 : E 5 6 3) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(1,3,3),(1,3,4),(1,5,2),(3,6,2),(5,6,3)],
    [(0,1,2),(0,2,1),(1,3,4),(1,5,3),(2,3,2),(3,6,3),(5,6,2)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6]

lemma mend18 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 3 6) (e3 : E 0 5 3) (e4 : E 1 3 3) (e5 : E 1 3 4) (e6 : E 1 5 2) (e7 : E 3 7 2) (e8 : E 5 7 6) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,3,6),(0,5,3),(1,3,3),(1,3,4),(1,5,2),(3,7,2),(5,7,6)],
    [(0,1,2),(0,2,1),(0,3,3),(0,5,6),(1,3,4),(1,5,3),(2,3,2),(3,7,6),(5,7,2)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8]

lemma mend19 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 3 6) (e3 : E 0 4 4) (e4 : E 1 3 3) (e5 : E 1 3 4) (e6 : E 1 4 1) (e7 : E 3 7 1) (e8 : E 4 7 6) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,3,6),(0,4,4),(1,3,3),(1,3,4),(1,4,1),(3,7,1),(4,7,6)],
    [(0,1,1),(0,2,2),(0,3,4),(0,4,6),(1,3,3),(1,4,4),(2,3,1),(3,7,6),(4,7,1)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8]

lemma mend20 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 3 6) (e3 : E 0 5 4) (e4 : E 1 3 3) (e5 : E 1 3 4) (e6 : E 2 7 4) (e7 : E 3 7 1) (e8 : E 5 7 6) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,3,6),(0,5,4),(1,3,3),(1,3,4),(2,7,4),(3,7,1),(5,7,6)],
    [(0,1,4),(0,2,2),(0,3,1),(0,5,6),(1,3,3),(2,3,4),(2,7,1),(3,7,6),(5,7,4)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8]

lemma mend21 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 3 6) (e3 : E 0 5 3) (e4 : E 1 3 3) (e5 : E 1 3 4) (e6 : E 1 5 2) (e7 : E 3 6 2) (e8 : E 5 6 6) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,3,6),(0,5,3),(1,3,3),(1,3,4),(1,5,2),(3,6,2),(5,6,6)],
    [(0,1,2),(0,2,1),(0,3,3),(0,5,6),(1,3,4),(1,5,3),(2,3,2),(3,6,6),(5,6,2)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8]

lemma mend22 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 3 6) (e3 : E 0 4 3) (e4 : E 1 3 3) (e5 : E 1 3 4) (e6 : E 1 4 1) (e7 : E 3 6 1) (e8 : E 4 6 6) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,3,6),(0,4,3),(1,3,3),(1,3,4),(1,4,1),(3,6,1),(4,6,6)],
    [(0,1,1),(0,2,2),(0,3,3),(0,4,6),(1,3,4),(1,4,3),(2,3,1),(3,6,6),(4,6,1)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8]

lemma mend23 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 3 6) (e3 : E 0 5 4) (e4 : E 1 3 3) (e5 : E 1 3 4) (e6 : E 1 5 2) (e7 : E 3 7 2) (e8 : E 5 7 6) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,3,6),(0,5,4),(1,3,3),(1,3,4),(1,5,2),(3,7,2),(5,7,6)],
    [(0,1,2),(0,2,1),(0,3,4),(0,5,6),(1,3,3),(1,5,4),(2,3,2),(3,7,6),(5,7,2)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8]

lemma mend24 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 5 3) (e3 : E 1 3 3) (e4 : E 1 3 4) (e5 : E 2 6 3) (e6 : E 4 6 1) (e7 : E 4 7 3) (e8 : E 5 7 1) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,5,3),(1,3,3),(1,3,4),(2,6,3),(4,6,1),(4,7,3),(5,7,1)],
    [(0,1,3),(0,2,2),(0,5,1),(1,3,4),(2,3,3),(2,6,1),(4,6,3),(4,7,1),(5,7,3)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8]

lemma mend25 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 5 4) (e3 : E 1 3 3) (e4 : E 1 3 4) (e5 : E 2 7 4) (e6 : E 4 6 4) (e7 : E 4 7 1) (e8 : E 5 6 1) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,5,4),(1,3,3),(1,3,4),(2,7,4),(4,6,4),(4,7,1),(5,6,1)],
    [(0,1,4),(0,2,2),(0,5,1),(1,3,3),(2,3,4),(2,7,1),(4,6,1),(4,7,4),(5,6,4)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8]

lemma mend26 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 1 3 3) (e3 : E 1 3 4) (e4 : E 1 5 2) (e5 : E 3 7 2) (e6 : E 4 6 2) (e7 : E 4 7 3) (e8 : E 5 6 3) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(1,3,3),(1,3,4),(1,5,2),(3,7,2),(4,6,2),(4,7,3),(5,6,3)],
    [(0,1,2),(0,2,1),(1,3,4),(1,5,3),(2,3,2),(3,7,3),(4,6,3),(4,7,2),(5,6,2)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8]

lemma mend27 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 1 3 3) (e3 : E 1 3 4) (e4 : E 1 4 1) (e5 : E 3 7 1) (e6 : E 4 6 3) (e7 : E 5 6 1) (e8 : E 5 7 3) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(1,3,3),(1,3,4),(1,4,1),(3,7,1),(4,6,3),(5,6,1),(5,7,3)],
    [(0,1,1),(0,2,2),(1,3,4),(1,4,3),(2,3,1),(3,7,3),(4,6,1),(5,6,3),(5,7,1)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8]

lemma mend28 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 5 3) (e3 : E 1 3 3) (e4 : E 1 3 4) (e5 : E 1 4 1) (e6 : E 1 5 2) (e7 : E 2 6 3) (e8 : E 4 6 2) (e9 : E 4 7 6) (e10 : E 5 6 6) (e11 : E 5 7 1) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,5,3),(1,3,3),(1,3,4),(1,4,1),(1,5,2),(2,6,3),(4,6,2),(4,7,6),(5,6,6),(5,7,1)],
    [(0,1,3),(0,2,1),(0,5,2),(1,3,4),(1,4,2),(1,5,1),(2,3,3),(2,6,2),(4,6,6),(4,7,1),(5,6,3),(5,7,6)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]

lemma mend29 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 1 3 3) (e3 : E 1 3 4) (e4 : E 1 5 2) (e5 : E 2 6 3) (e6 : E 2 7 4) (e7 : E 3 6 2) (e8 : E 4 6 4) (e9 : E 4 7 6) (e10 : E 5 6 6) (e11 : E 5 7 3) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(1,3,3),(1,3,4),(1,5,2),(2,6,3),(2,7,4),(3,6,2),(4,6,4),(4,7,6),(5,6,6),(5,7,3)],
    [(0,1,2),(0,2,1),(1,3,4),(1,5,3),(2,3,2),(2,6,4),(2,7,3),(3,6,3),(4,6,6),(4,7,4),(5,6,2),(5,7,6)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]

lemma mend30 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 0 5 4) (e3 : E 1 3 3) (e4 : E 1 3 4) (e5 : E 1 4 1) (e6 : E 1 5 2) (e7 : E 2 7 4) (e8 : E 4 6 6) (e9 : E 4 7 2) (e10 : E 5 6 1) (e11 : E 5 7 6) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(0,5,4),(1,3,3),(1,3,4),(1,4,1),(1,5,2),(2,7,4),(4,6,6),(4,7,2),(5,6,1),(5,7,6)],
    [(0,1,4),(0,2,1),(0,5,2),(1,3,3),(1,4,2),(1,5,1),(2,3,4),(2,7,2),(4,6,1),(4,7,6),(5,6,6),(5,7,4)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]

lemma mend31 {E : LabelEdges}
    (e0 : E 0 2 1) (e1 : E 0 2 2) (e2 : E 1 3 3) (e3 : E 1 3 4) (e4 : E 1 5 2) (e5 : E 2 6 3) (e6 : E 2 7 4) (e7 : E 3 7 2) (e8 : E 4 6 6) (e9 : E 4 7 3) (e10 : E 5 6 4) (e11 : E 5 7 6) : Blocked E := by
  refine ⟨[(0,2,1),(0,2,2),(1,3,3),(1,3,4),(1,5,2),(2,6,3),(2,7,4),(3,7,2),(4,6,6),(4,7,3),(5,6,4),(5,7,6)],
    [(0,1,2),(0,2,1),(1,3,3),(1,5,4),(2,3,2),(2,6,4),(2,7,3),(3,7,4),(4,6,3),(4,7,6),(5,6,6),(5,7,2)],?_,?_⟩
  · apply fitTest_ok; decide +kernel
  simp [Fit,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]

end
end K6

namespace K6
open Finset SimpleGraph
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n}  {i j : C}
variable {a₁ a₂ b₁ b₂ k l c d : C}

structure Rule (E : LabelEdges) : Prop where
  row : ∀ a b c i, Mid i → b ≠ c → E a b i → E a c i → False
  col : ∀ a b c i, Mid i → a ≠ b → E a c i → E b c i → False
  adj : ∀ a b c i, Mid i → a ≠ c → E a b i → E b c i → False

lemma Good.rule {X : C → V n} (g : Good p G) (f : Function.Injective X) :
    Rule (Reads G X) :=
  ⟨fun _ _ _ _ m d a b => d (f (g.uniq m a b)),
   fun _ _ _ _ m d a b => d (f (g.uniq m a.symm b.symm)),
   fun _ _ _ _ m d a b => d (f (g.uniq m a.symm b))⟩

def Tile (E : LabelEdges) (z w a b t : C) : Prop :=
  E z w t ∧ (t = a → E 0 z 3 ∨ E 0 z 4) ∧ (t = b → E 3 w 1 ∨ E 3 w 2)
def AnyTile (E : LabelEdges) (z w k l a b : C) : Prop :=
  ∃ t, Mid t ∧ t ≠ 5 ∧ t ≠ k ∧ t ≠ l ∧ Tile E z w a b t
variable {E : LabelEdges} {a b z w α β γ : C}
lemma AnyTile.three (t : AnyTile E z w k l a b)
    (all : ∀ i : C, Mid i → i ≠ 5 → i ≠ k → i ≠ l → i = α ∨ i = β ∨ i = γ) :
    Tile E z w a b α ∨ Tile E z w a b β ∨ Tile E z w a b γ := by
  obtain ⟨i,m,n5,nk,nl,f⟩ := t
  rcases all i m n5 nk nl with rfl|rfl|rfl
  · exact .inl f
  · exact .inr (.inl f)
  exact .inr (.inr f)

structure Board (E : LabelEdges) (k l : C) : Prop where
  rule : Rule E
  f1 : E 0 2 1
  f2 : E 0 2 2
  f3 : E 1 3 3
  f4 : E 1 3 4
  f6 : E 0 3 6
  f7 : E 1 4 k
  f8 : E 1 5 2
  f9 : E 2 6 l
  f10 : E 2 7 4
  a : AnyTile E 4 6 k l 2 4
  b : AnyTile E 4 7 k 4 2 3
  c : AnyTile E 5 6 2 l 1 4
  d : AnyTile E 5 7 2 4 1 3

lemma Panel.board {X : C → V n} (h : Panel p G X k l) : Board (Reads G X) k l :=
  ⟨h.opt.good.rule h.inj,h.e1,h.e2,h.e3,h.e4,h.e6,h.e7,h.e8,h.e9,h.e10,
    h.t00,h.t01,h.t10,h.t11⟩

end
end K6

namespace K6
set_option maxHeartbeats 1000000 in
lemma Board.case0 {E : LabelEdges} (h : Board E 1 3) : Blocked E := by
  by_contra no
  have a := h.a.three (α := 2) (β := 4) (γ := 6) (by intro i; fin_cases i <;> simp +decide)
  have b := h.b.three (α := 2) (β := 3) (γ := 6) (by intro i; fin_cases i <;> simp +decide)
  have c := h.c.three (α := 1) (β := 4) (γ := 6) (by intro i; fin_cases i <;> simp +decide)
  have d := h.d.three (α := 1) (β := 3) (γ := 6) (by intro i; fin_cases i <;> simp +decide)
  simp +decide [Tile] at a b c d
  have r0 : E 3 7 2 → E 5 7 3 → False :=
    fun z0 z1 => no (mend0 h.f1 h.f2 h.f3 h.f4 h.f8 z0 z1)
  have r1 : E 0 5 4 → E 5 7 1 → False :=
    fun z0 z1 => no (mend1 h.f1 h.f2 z0 h.f3 h.f4 h.f10 z1)
  have r2 : E 0 4 4 → E 4 7 2 → False :=
    fun z0 z1 => no (mend2 h.f1 h.f2 z0 h.f3 h.f4 h.f10 z1)
  have r3 : E 3 7 1 → E 4 7 3 → False :=
    fun z0 z1 => no (mend3 h.f1 h.f2 h.f3 h.f4 h.f7 z0 z1)
  have r4 : E 0 4 4 → E 4 6 2 → E 4 7 3 → False :=
    fun z0 z1 z2 => no (mend4 h.f1 h.f2 z0 h.f3 h.f4 h.f9 h.f10 z1 z2)
  have r5 : E 3 6 2 → E 5 6 4 → False :=
    fun z0 z1 => no (mend5 h.f1 h.f2 h.f3 h.f4 h.f8 z0 z1)
  have r6 : E 0 4 3 → E 4 6 4 → E 4 7 2 → False :=
    fun z0 z1 z2 => no (mend6 h.f1 h.f2 z0 h.f3 h.f4 h.f9 h.f10 z1 z2)
  have r7 : E 0 5 3 → E 5 6 1 → False :=
    fun z0 z1 => no (mend7 h.f1 h.f2 z0 h.f3 h.f4 h.f9 z1)
  have r8 : E 0 4 3 → E 4 6 2 → False :=
    fun z0 z1 => no (mend8 h.f1 h.f2 z0 h.f3 h.f4 h.f9 z1)
  have r9 : E 3 6 1 → E 4 6 4 → False :=
    fun z0 z1 => no (mend9 h.f1 h.f2 h.f3 h.f4 h.f7 z0 z1)
  have r10 : E 3 6 1 → E 4 6 2 → E 5 6 4 → False :=
    fun z0 z1 z2 => no (mend10 h.f1 h.f2 h.f3 h.f4 h.f7 h.f8 z0 z1 z2)
  have r11 : E 3 6 2 → E 4 6 4 → E 5 6 1 → False :=
    fun z0 z1 z2 => no (mend11 h.f1 h.f2 h.f3 h.f4 h.f7 h.f8 z0 z1 z2)
  have r12 : E 0 5 3 → E 3 6 1 → E 3 7 2 → E 5 7 1 → False :=
    fun z0 z1 z2 z3 => no (mend12 h.f1 h.f2 z0 h.f3 h.f4 h.f8 h.f9 z1 z2 z3)
  have r13 : E 0 4 3 → E 0 5 4 → E 3 7 1 → E 5 7 3 → False :=
    fun z0 z1 z2 z3 => no (mend13 h.f1 h.f2 z0 z1 h.f3 h.f4 h.f7 h.f10 z2 z3)
  have r18 : E 0 5 3 → E 3 7 2 → E 5 7 6 → False :=
    fun z0 z1 z2 => no (mend18 h.f1 h.f2 h.f6 z0 h.f3 h.f4 h.f8 z1 z2)
  have r19 : E 0 4 4 → E 3 7 1 → E 4 7 6 → False :=
    fun z0 z1 z2 => no (mend19 h.f1 h.f2 h.f6 z0 h.f3 h.f4 h.f7 z1 z2)
  have r20 : E 0 5 4 → E 3 7 1 → E 5 7 6 → False :=
    fun z0 z1 z2 => no (mend20 h.f1 h.f2 h.f6 z0 h.f3 h.f4 h.f10 z1 z2)
  have r21 : E 0 5 3 → E 3 6 2 → E 5 6 6 → False :=
    fun z0 z1 z2 => no (mend21 h.f1 h.f2 h.f6 z0 h.f3 h.f4 h.f8 z1 z2)
  have r22 : E 0 4 3 → E 3 6 1 → E 4 6 6 → False :=
    fun z0 z1 z2 => no (mend22 h.f1 h.f2 h.f6 z0 h.f3 h.f4 h.f7 z1 z2)
  have r23 : E 0 5 4 → E 3 7 2 → E 5 7 6 → False :=
    fun z0 z1 z2 => no (mend23 h.f1 h.f2 h.f6 z0 h.f3 h.f4 h.f8 z1 z2)
  have r28 : E 0 5 3 → E 4 6 2 → E 4 7 6 → E 5 6 6 → E 5 7 1 → False :=
    fun z0 z1 z2 z3 z4 => no (mend28 h.f1 h.f2 z0 h.f3 h.f4 h.f7 h.f8 h.f9 z1 z2 z3 z4)
  have r29 : E 3 6 2 → E 4 6 4 → E 4 7 6 → E 5 6 6 → E 5 7 3 → False :=
    fun z0 z1 z2 z3 z4 => no (mend29 h.f1 h.f2 h.f3 h.f4 h.f8 h.f9 h.f10 z0 z1 z2 z3 z4)
  have r30 : E 0 5 4 → E 4 6 6 → E 4 7 2 → E 5 6 1 → E 5 7 6 → False :=
    fun z0 z1 z2 z3 z4 => no (mend30 h.f1 h.f2 z0 h.f3 h.f4 h.f7 h.f8 h.f10 z1 z2 z3 z4)
  have r31 : E 3 7 2 → E 4 6 6 → E 4 7 3 → E 5 6 4 → E 5 7 6 → False :=
    fun z0 z1 z2 z3 z4 => no (mend31 h.f1 h.f2 h.f3 h.f4 h.f8 h.f9 h.f10 z0 z1 z2 z3 z4)
  have q1 := h.rule.row 0 4 5 3 (by decide) (by decide)
  have q2 := h.rule.adj 0 4 7 3 (by decide) (by decide)
  have q3 := h.rule.row 0 4 5 4 (by decide) (by decide)
  have q4 := h.rule.adj 0 4 6 4 (by decide) (by decide)
  have q5 := h.rule.adj 0 5 7 3 (by decide) (by decide)
  have q6 := h.rule.adj 0 5 6 4 (by decide) (by decide)
  have q7 := h.rule.row 3 6 7 1 (by decide) (by decide)
  have q8 := h.rule.col 3 5 6 1 (by decide) (by decide)
  have q9 := h.rule.row 3 6 7 2 (by decide) (by decide)
  have q10 := h.rule.col 3 4 6 2 (by decide) (by decide)
  have q11 := h.rule.col 3 5 7 1 (by decide) (by decide)
  have q12 := h.rule.col 3 4 7 2 (by decide) (by decide)
  have q13 := h.rule.row 4 6 7 2 (by decide) (by decide)
  have q14 := h.rule.col 4 5 6 4 (by decide) (by decide)
  have q15 := h.rule.row 4 6 7 6 (by decide) (by decide)
  have q16 := h.rule.col 4 5 6 6 (by decide) (by decide)
  have q17 := h.rule.col 4 5 7 3 (by decide) (by decide)
  have q18 := h.rule.col 4 5 7 6 (by decide) (by decide)
  have q19 := h.rule.row 5 6 7 1 (by decide) (by decide)
  have q20 := h.rule.row 5 6 7 6 (by decide) (by decide)
  clear h no
  grind (splits := 100) only
end K6

namespace K6
set_option maxHeartbeats 1000000 in
lemma Board.case1 {E : LabelEdges} (h : Board E 6 3) : Blocked E := by
  by_contra no
  have a := h.a.three (α := 1) (β := 2) (γ := 4) (by intro i; fin_cases i <;> simp +decide)
  have b := h.b.three (α := 1) (β := 2) (γ := 3) (by intro i; fin_cases i <;> simp +decide)
  have c := h.c.three (α := 1) (β := 4) (γ := 6) (by intro i; fin_cases i <;> simp +decide)
  have d := h.d.three (α := 1) (β := 3) (γ := 6) (by intro i; fin_cases i <;> simp +decide)
  simp +decide [Tile] at a b c d
  have r0 : E 3 7 2 → E 5 7 3 → False :=
    fun z0 z1 => no (mend0 h.f1 h.f2 h.f3 h.f4 h.f8 z0 z1)
  have r1 : E 0 5 4 → E 5 7 1 → False :=
    fun z0 z1 => no (mend1 h.f1 h.f2 z0 h.f3 h.f4 h.f10 z1)
  have r2 : E 0 4 4 → E 4 7 2 → False :=
    fun z0 z1 => no (mend2 h.f1 h.f2 z0 h.f3 h.f4 h.f10 z1)
  have r4 : E 0 4 4 → E 4 6 2 → E 4 7 3 → False :=
    fun z0 z1 z2 => no (mend4 h.f1 h.f2 z0 h.f3 h.f4 h.f9 h.f10 z1 z2)
  have r5 : E 3 6 2 → E 5 6 4 → False :=
    fun z0 z1 => no (mend5 h.f1 h.f2 h.f3 h.f4 h.f8 z0 z1)
  have r6 : E 0 4 3 → E 4 6 4 → E 4 7 2 → False :=
    fun z0 z1 z2 => no (mend6 h.f1 h.f2 z0 h.f3 h.f4 h.f9 h.f10 z1 z2)
  have r7 : E 0 5 3 → E 5 6 1 → False :=
    fun z0 z1 => no (mend7 h.f1 h.f2 z0 h.f3 h.f4 h.f9 z1)
  have r8 : E 0 4 3 → E 4 6 2 → False :=
    fun z0 z1 => no (mend8 h.f1 h.f2 z0 h.f3 h.f4 h.f9 z1)
  have r12 : E 0 5 3 → E 3 6 1 → E 3 7 2 → E 5 7 1 → False :=
    fun z0 z1 z2 z3 => no (mend12 h.f1 h.f2 z0 h.f3 h.f4 h.f8 h.f9 z1 z2 z3)
  have r14 : E 0 4 3 → E 4 6 1 → False :=
    fun z0 z1 => no (mend14 h.f1 h.f2 z0 h.f3 h.f4 h.f9 z1)
  have r15 : E 0 4 4 → E 4 7 1 → False :=
    fun z0 z1 => no (mend15 h.f1 h.f2 z0 h.f3 h.f4 h.f10 z1)
  have r18 : E 0 5 3 → E 3 7 2 → E 5 7 6 → False :=
    fun z0 z1 z2 => no (mend18 h.f1 h.f2 h.f6 z0 h.f3 h.f4 h.f8 z1 z2)
  have r20 : E 0 5 4 → E 3 7 1 → E 5 7 6 → False :=
    fun z0 z1 z2 => no (mend20 h.f1 h.f2 h.f6 z0 h.f3 h.f4 h.f10 z1 z2)
  have r21 : E 0 5 3 → E 3 6 2 → E 5 6 6 → False :=
    fun z0 z1 z2 => no (mend21 h.f1 h.f2 h.f6 z0 h.f3 h.f4 h.f8 z1 z2)
  have r23 : E 0 5 4 → E 3 7 2 → E 5 7 6 → False :=
    fun z0 z1 z2 => no (mend23 h.f1 h.f2 h.f6 z0 h.f3 h.f4 h.f8 z1 z2)
  have r24 : E 0 5 3 → E 4 6 1 → E 4 7 3 → E 5 7 1 → False :=
    fun z0 z1 z2 z3 => no (mend24 h.f1 h.f2 z0 h.f3 h.f4 h.f9 z1 z2 z3)
  have r25 : E 0 5 4 → E 4 6 4 → E 4 7 1 → E 5 6 1 → False :=
    fun z0 z1 z2 z3 => no (mend25 h.f1 h.f2 z0 h.f3 h.f4 h.f10 z1 z2 z3)
  have q1 := h.rule.row 0 4 5 3 (by decide) (by decide)
  have q2 := h.rule.adj 0 4 7 3 (by decide) (by decide)
  have q3 := h.rule.row 0 4 5 4 (by decide) (by decide)
  have q4 := h.rule.adj 0 4 6 4 (by decide) (by decide)
  have q5 := h.rule.adj 0 5 7 3 (by decide) (by decide)
  have q6 := h.rule.adj 0 5 6 4 (by decide) (by decide)
  have q7 := h.rule.row 3 6 7 1 (by decide) (by decide)
  have q8 := h.rule.col 3 4 6 1 (by decide) (by decide)
  have q9 := h.rule.col 3 5 6 1 (by decide) (by decide)
  have q10 := h.rule.row 3 6 7 2 (by decide) (by decide)
  have q11 := h.rule.col 3 4 6 2 (by decide) (by decide)
  have q12 := h.rule.col 3 4 7 1 (by decide) (by decide)
  have q13 := h.rule.col 3 5 7 1 (by decide) (by decide)
  have q14 := h.rule.col 3 4 7 2 (by decide) (by decide)
  have q15 := h.rule.row 4 6 7 1 (by decide) (by decide)
  have q16 := h.rule.col 4 5 6 1 (by decide) (by decide)
  have q17 := h.rule.row 4 6 7 2 (by decide) (by decide)
  have q18 := h.rule.col 4 5 6 4 (by decide) (by decide)
  have q19 := h.rule.col 4 5 7 1 (by decide) (by decide)
  have q20 := h.rule.col 4 5 7 3 (by decide) (by decide)
  have q21 := h.rule.row 5 6 7 1 (by decide) (by decide)
  have q22 := h.rule.row 5 6 7 6 (by decide) (by decide)
  clear h no
  grind (splits := 100) only
end K6

namespace K6
set_option maxHeartbeats 1000000 in
lemma Board.case2 {E : LabelEdges} (h : Board E 1 6) : Blocked E := by
  by_contra no
  have a := h.a.three (α := 2) (β := 3) (γ := 4) (by intro i; fin_cases i <;> simp +decide)
  have b := h.b.three (α := 2) (β := 3) (γ := 6) (by intro i; fin_cases i <;> simp +decide)
  have c := h.c.three (α := 1) (β := 3) (γ := 4) (by intro i; fin_cases i <;> simp +decide)
  have d := h.d.three (α := 1) (β := 3) (γ := 6) (by intro i; fin_cases i <;> simp +decide)
  simp +decide [Tile] at a b c d
  have r0 : E 3 7 2 → E 5 7 3 → False :=
    fun z0 z1 => no (mend0 h.f1 h.f2 h.f3 h.f4 h.f8 z0 z1)
  have r1 : E 0 5 4 → E 5 7 1 → False :=
    fun z0 z1 => no (mend1 h.f1 h.f2 z0 h.f3 h.f4 h.f10 z1)
  have r2 : E 0 4 4 → E 4 7 2 → False :=
    fun z0 z1 => no (mend2 h.f1 h.f2 z0 h.f3 h.f4 h.f10 z1)
  have r3 : E 3 7 1 → E 4 7 3 → False :=
    fun z0 z1 => no (mend3 h.f1 h.f2 h.f3 h.f4 h.f7 z0 z1)
  have r5 : E 3 6 2 → E 5 6 4 → False :=
    fun z0 z1 => no (mend5 h.f1 h.f2 h.f3 h.f4 h.f8 z0 z1)
  have r9 : E 3 6 1 → E 4 6 4 → False :=
    fun z0 z1 => no (mend9 h.f1 h.f2 h.f3 h.f4 h.f7 z0 z1)
  have r10 : E 3 6 1 → E 4 6 2 → E 5 6 4 → False :=
    fun z0 z1 z2 => no (mend10 h.f1 h.f2 h.f3 h.f4 h.f7 h.f8 z0 z1 z2)
  have r11 : E 3 6 2 → E 4 6 4 → E 5 6 1 → False :=
    fun z0 z1 z2 => no (mend11 h.f1 h.f2 h.f3 h.f4 h.f7 h.f8 z0 z1 z2)
  have r13 : E 0 4 3 → E 0 5 4 → E 3 7 1 → E 5 7 3 → False :=
    fun z0 z1 z2 z3 => no (mend13 h.f1 h.f2 z0 z1 h.f3 h.f4 h.f7 h.f10 z2 z3)
  have r16 : E 3 6 1 → E 4 6 3 → False :=
    fun z0 z1 => no (mend16 h.f1 h.f2 h.f3 h.f4 h.f7 z0 z1)
  have r17 : E 3 6 2 → E 5 6 3 → False :=
    fun z0 z1 => no (mend17 h.f1 h.f2 h.f3 h.f4 h.f8 z0 z1)
  have r18 : E 0 5 3 → E 3 7 2 → E 5 7 6 → False :=
    fun z0 z1 z2 => no (mend18 h.f1 h.f2 h.f6 z0 h.f3 h.f4 h.f8 z1 z2)
  have r19 : E 0 4 4 → E 3 7 1 → E 4 7 6 → False :=
    fun z0 z1 z2 => no (mend19 h.f1 h.f2 h.f6 z0 h.f3 h.f4 h.f7 z1 z2)
  have r20 : E 0 5 4 → E 3 7 1 → E 5 7 6 → False :=
    fun z0 z1 z2 => no (mend20 h.f1 h.f2 h.f6 z0 h.f3 h.f4 h.f10 z1 z2)
  have r23 : E 0 5 4 → E 3 7 2 → E 5 7 6 → False :=
    fun z0 z1 z2 => no (mend23 h.f1 h.f2 h.f6 z0 h.f3 h.f4 h.f8 z1 z2)
  have r26 : E 3 7 2 → E 4 6 2 → E 4 7 3 → E 5 6 3 → False :=
    fun z0 z1 z2 z3 => no (mend26 h.f1 h.f2 h.f3 h.f4 h.f8 z0 z1 z2 z3)
  have r27 : E 3 7 1 → E 4 6 3 → E 5 6 1 → E 5 7 3 → False :=
    fun z0 z1 z2 z3 => no (mend27 h.f1 h.f2 h.f3 h.f4 h.f7 z0 z1 z2 z3)
  have q1 := h.rule.row 0 4 5 3 (by decide) (by decide)
  have q2 := h.rule.adj 0 4 6 3 (by decide) (by decide)
  have q3 := h.rule.adj 0 4 7 3 (by decide) (by decide)
  have q4 := h.rule.row 0 4 5 4 (by decide) (by decide)
  have q5 := h.rule.adj 0 4 6 4 (by decide) (by decide)
  have q6 := h.rule.adj 0 5 6 3 (by decide) (by decide)
  have q7 := h.rule.adj 0 5 7 3 (by decide) (by decide)
  have q8 := h.rule.adj 0 5 6 4 (by decide) (by decide)
  have q9 := h.rule.row 3 6 7 1 (by decide) (by decide)
  have q10 := h.rule.col 3 5 6 1 (by decide) (by decide)
  have q11 := h.rule.row 3 6 7 2 (by decide) (by decide)
  have q12 := h.rule.col 3 4 6 2 (by decide) (by decide)
  have q13 := h.rule.col 3 5 7 1 (by decide) (by decide)
  have q14 := h.rule.col 3 4 7 2 (by decide) (by decide)
  have q15 := h.rule.row 4 6 7 2 (by decide) (by decide)
  have q16 := h.rule.row 4 6 7 3 (by decide) (by decide)
  have q17 := h.rule.col 4 5 6 3 (by decide) (by decide)
  have q18 := h.rule.col 4 5 6 4 (by decide) (by decide)
  have q19 := h.rule.col 4 5 7 3 (by decide) (by decide)
  have q20 := h.rule.col 4 5 7 6 (by decide) (by decide)
  have q21 := h.rule.row 5 6 7 1 (by decide) (by decide)
  have q22 := h.rule.row 5 6 7 3 (by decide) (by decide)
  clear h no
  grind (splits := 100) only
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

lemma Panel.impossible {X : C → V n} (h : Panel p G X i j) : False := by
  apply h.blocked
  have b := h.board
  rcases h.domain with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact b.case0
  · exact b.case1
  exact b.case2

theorem Star.no_gap (k : Star p G) (g : Gap G x y) : False := by
  obtain ⟨H,u,v,s,t,h⟩ := k.rectangle ⟨x,y,g⟩
  obtain ⟨K,q⟩ := h.named
  obtain ⟨X,i,j,b⟩ := q.panel
  exact b.impossible

theorem Star.disjoint (d : Star p G) (ne : i ≠ j) : Disjoint (G i) (G j) := by
  apply SimpleGraph.disjoint_left.mpr
  intro x y a b
  obtain ⟨z,g⟩ := d.good.someGap (twoHits a b ne)
  exact d.no_gap g

/-- Any two graphic lists with complementary labeled sums n-7 can be packed
    together with six perfect matchings, with no overlap. -/
theorem minimize (z : ∃ G, Good p G) :
    ∃ G, Good p G ∧ Pairwise (fun i j => Disjoint (G i) (G j)) := by
  obtain ⟨G,s⟩ := exists_star z
  exact ⟨G,s.good,fun _ _ h => s.disjoint h⟩

end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

open OMA.S_arxiv_2204_04299

lemma seed_matching (e : Even n) : ∃ M : SimpleGraph (V n), ∀ v, (M.neighborSet v).ncard = 1 := by
  obtain ⟨a,h⟩ := e
  let mate : V n → V n := fun v =>
    if hv : v.val < a then ⟨v.val + a, by omega⟩ else ⟨v.val - a, by omega⟩
  have inv (v : V n) : mate (mate v) = v := by
    ext
    by_cases hv : v.val < a
    · simp [mate,hv,show ¬v.val + a < a by omega]
    simp [mate,hv,show v.val - a < a by omega];omega
  have ne (v : V n) : mate v ≠ v := by
    intro he
    have := congrArg Fin.val he
    dsimp [mate] at this;split at this <;> simp only at this <;> omega
  let M : SimpleGraph (V n) :=
    { Adj := fun x y => mate x = y
      symm := ⟨by rintro x _ rfl;exact inv x⟩
      loopless := ⟨ne⟩ }
  refine ⟨M,fun x => Set.ncard_eq_one.mpr ⟨mate x,?_⟩⟩
  ext y
  rw [mem_neighborSet,Set.mem_singleton_iff]
  exact eq_comm

lemma complement_size (R : SimpleGraph (V n)) (x : V n) :
    (R.neighborSet x).ncard + (Rᶜ.neighborSet x).ncard + 1 = n := by
  rw [← R.coe_neighborFinset,← Rᶜ.coe_neighborFinset,Set.ncard_coe_finset, Set.ncard_coe_finset,
    card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,degree_compl,Fintype.card_fin]
  have z := R.degree_lt_card_verts x
  rw [Fintype.card_fin] at z
  omega

def nthColor (i : Fin 6) : C := ⟨i.val + 1,by omega⟩
lemma nthMid (i : Fin 6) : Mid (nthColor i) := by fin_cases i <;> decide
lemma nthInj : Function.Injective nthColor := by
  intro i j h
  have := congrArg Fin.val h
  dsimp [nthColor] at this
  exact Fin.ext (by omega)

theorem supply (even : Even n) (d : V n → ℕ) (hg : IsGraphic d)
    (hd : ∀ x, 6 ≤ d x) (hr : IsGraphic (fun x => d x - 6)) :
    ∃ G, IsRealization G d ∧ HasDisjointOneFactors G 6 := by
  obtain ⟨D,hD⟩ := hg
  obtain ⟨R,hR⟩ := hr
  obtain ⟨M,hM⟩ := seed_matching even
  let p : Plan n :=
    { size := fun x c => if c = 0 then d x - 6 else if c = 7 then (Dᶜ.neighborSet x).ncard else 1
      bal := by
        intro x; simp
        have := complement_size D x
        rw [hD] at this
        have := hd x
        omega
      single := fun x i m => by simp [m.1,m.2] }
  let F : Pack n := fun c => if c = 0 then R else if c = 7 then Dᶜ else M
  have ok : Good p F := by
    intro i x
    by_cases h : i = 0
    · simp [F,p,h,hR x]
    by_cases k : i = 7
    · simp [F,p,k]
    simp [F,p,h,k,hM]
  obtain ⟨G,g,dis⟩ := minimize ⟨F,ok⟩
  refine ⟨(G 7)ᶜ,?_,(fun i => G (nthColor i)),?_,
    fun _ _ h => dis (nthInj.ne h)⟩
  · intro x
    have u := complement_size (G 7) x
    have v := complement_size D x
    rw [hD] at v
    have eq : ((G 7).neighborSet x).ncard = (Dᶜ.neighborSet x).ncard := by
      rw [g];simp [p]
    omega
  intro i
  refine ⟨?_,fun v => g.mate (nthMid i) v⟩
  intro a b ha
  exact ((G 7).compl_adj a b).mpr ⟨ha.ne,SimpleGraph.disjoint_left.mp
    (dis (nthMid i).2) _ _ ha⟩

end
end K6

namespace K6
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {G H K : Pack n} {u v s t x y z w a b : V n} {i j : C}

open OMA.S_arxiv_2204_04299

/-- Necessity by deleting the union of the matching graphs, as in the R1 and R2 reductions. -/
theorem remove_matchings {k : ℕ} {d : V n → ℕ} {G : SimpleGraph (V n)}
    (r : IsRealization G d) (f : HasDisjointOneFactors G k) :
    (∀ i, k ≤ d i) ∧ IsGraphic (fun i => d i - k) := by
  obtain ⟨M,hm,hdis⟩ := f
  let U := ⨆ i, M i
  have sub : U ≤ G := iSup_le fun i => (hm i).1
  have du (v : V n) : (U.neighborSet v).ncard = k := by
    choose t et using fun i => ((hm i).2 v).exists
    have inj : Function.Injective t := by
      intro a b h
      by_contra ne
      exact SimpleGraph.disjoint_left.mp (hdis ne) _ _ (et a) (h.symm ▸ et b)
    have eq : U.neighborSet v = ↑(univ.image t) := by
      ext y
      simp only [mem_neighborSet,U,iSup_adj,mem_coe,mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨i,((hm i).2 v).unique (et i) hi⟩
      rintro ⟨i,rfl⟩
      exact ⟨i,et i⟩
    rw [eq,Set.ncard_coe_finset,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have eq (x : V n) : ((G \ U).neighborSet x).ncard + k = d x := by
    rw [SimpleGraph.neighborSet_sdiff,←du x,←r x]
    exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h => sub h)
  exact ⟨fun i => by have := eq i;omega,G \ U,fun i => by
    change ((G \ U).neighborSet i).ncard = d i - k
    have := eq i;omega⟩

/-- The six-factor case of the Brualdi and Busch–Ferrara–Hartke–Jacobson–Kaul–West
    conjecture for every even order, stated using the public LTS definitions. -/
theorem six :
    ∀ n : ℕ, Even n → ∀ d : Fin n → ℕ, IsGraphic d →
      ((∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G 6) ↔
        ((∀ i, 6 ≤ d i) ∧ IsGraphic fun i => d i - 6)) := by
  intro n e d hg
  exact ⟨fun ⟨_,g,m⟩ => remove_matchings g m,fun ⟨h,r⟩ => supply e d hg h r⟩

end
end K6

theorem OMA.solution : OMA.R_arxiv_2204_04299_R1_H2_R1_H2_R2.H1 := by
  exact K6.six
