import OMAReductions.R_Erdos556_erdos_556_R3

/-
本文件改编自 vinnor 编写并发布的三色圈 Ramsey 数上界 Lean 证明。
https://github.com/vinnor/proof-ledger/tree/76eb2acc6d9888f388fe8d6e65523c21ba123f00/erdos/erdos-556/lean
MIT License

Copyright (c) 2026 vinnor

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- Spec
section
namespace Erdos556

abbrev Vertex (m : Nat) := Fin m
abbrev Color := Fin 3

structure Coloring (m : Nat) where
  color : Vertex m → Vertex m → Color
  symm : ∀ x y, color x y = color y x

def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def HasMonoCycle {m : Nat} (c : Coloring m) (n : Nat) : Prop :=
  ∃ (f : Fin n → Vertex m) (k : Color),
    (∀ i j, f i = f j → i = j) ∧
    ∀ i, c.color (f i) (f (next i)) = k

def RamseyCycle (n m : Nat) : Prop :=
  ∀ c : Coloring m, HasMonoCycle c n

def Statement : Prop :=
  ∀ n : Nat, 4 ≤ n → RamseyCycle n (4 * n - 3)

end Erdos556
end

-- Foundation
section
namespace Erdos556
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Coloring.symmetric {m : Nat} (c : Coloring m) (x y : Vertex m) :
    c.color x y = c.color y x :=
  c.symm x y

variable {n : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_val_of_lt {i : Fin n} (h : i.val + 1 < n) :
    (next i).val = i.val + 1 :=
  Nat.mod_eq_of_lt h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_val_of_last {i : Fin n} (h : i.val + 1 = n) :
    (next i).val = 0 := by
  change (i.val + 1) % n = 0
  rw [h, Nat.mod_self]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_ne_self (hn : 2 ≤ n) (i : Fin n) : next i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  by_cases hi : i.val + 1 < n
  · rw [next_val_of_lt hi] at he
    omega
  · have hl : i.val + 1 = n := by omega
    rw [next_val_of_last hl] at he
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem statement_iff_int :
    Statement ↔ ∀ z : Int, 4 ≤ z → RamseyCycle z.toNat (4 * z - 3).toNat := by
  constructor
  · intro h z hz
    have hm : (4 * z - 3).toNat = 4 * z.toNat - 3 := by omega
    rw [hm]
    exact h z.toNat (by omega)
  · intro h n hn
    have hm : (4 * (n : Int) - 3).toNat = 4 * n - 3 := by omega
    have hc := h n (by omega)
    rw [hm, Int.toNat_natCast] at hc
    exact hc

end Erdos556
end

-- GraphBridge
section
namespace Erdos556

variable {n : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_eq_add_one (hn : 2 ≤ n) [NeZero n] (i : Fin n) : next i = i + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n from hn)]
  rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cycleGraph_adj_iff_next (hn : 2 ≤ n) (a b : Fin n) :
    (SimpleGraph.cycleGraph n).Adj a b ↔ a = next b ∨ b = next a := by
  match n with
  | 0 | 1 => omega
  | t + 2 =>
    rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add',
      next_eq_add_one hn b, next_eq_add_one hn a]

variable {m : Nat}

def Coloring.colourGraph (c : Coloring m) (k : Color) : SimpleGraph (Vertex m) where
  Adj x y := x ≠ y ∧ c.color x y = k
  symm := ⟨fun x y h => ⟨Ne.symm h.1, (c.symm y x).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance Coloring.decidableColourGraph (c : Coloring m) (k : Color) :
    DecidableRel (c.colourGraph k).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ c.color x y = k))

end Erdos556
end

-- GraphPartition
section
namespace Erdos556

variable {m : Nat}

def IsCompletePartition (G : Color → SimpleGraph (Vertex m)) : Prop :=
  ⊤ = (⨆ k, G k) ∧ Pairwise (fun k l => Disjoint (G k) (G l))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Coloring.isCompletePartition (c : Coloring m) : IsCompletePartition c.colourGraph := by
  constructor
  · apply SimpleGraph.ext
    funext x y
    apply propext
    rw [SimpleGraph.top_adj, SimpleGraph.iSup_adj]
    exact ⟨fun h => ⟨c.color x y, h, rfl⟩, fun ⟨_, h⟩ => h.1⟩
  · intro k l hkl
    apply SimpleGraph.disjoint_left.mpr
    intro x y hk hl
    exact hkl (hk.2.symm.trans hl.2)

end Erdos556
end

-- ColourCount
section
namespace Erdos556

variable {m B : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Coloring.sum_colour_edges (c : Coloring m) :
    (∑ k : Color, (c.colourGraph k).edgeFinset.card) = m.choose 2 := by
  let E := fun k => (c.colourGraph k).edgeFinset
  obtain ⟨cover, separated⟩ := c.isCompletePartition
  have hd : (↑(Finset.univ : Finset Color) : Set Color).PairwiseDisjoint E := by
    intro k _ l _ hkl
    exact SimpleGraph.disjoint_edgeFinset.mpr (separated hkl)
  have hu : Finset.univ.biUnion E = (⊤ : SimpleGraph (Vertex m)).edgeFinset := by
    apply Finset.ext
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rw [cover, SimpleGraph.iSup_adj]
  calc
    _ = (Finset.univ.biUnion E).card := (Finset.card_biUnion hd).symm
    _ = m.choose 2 := by
      rw [hu, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem exists_colour_above (c : Coloring m) (hB : 3 * B < m.choose 2) :
    ∃ k, B < (c.colourGraph k).edgeFinset.card := by
  by_contra h
  apply (not_le.mpr hB)
  rw [← c.sum_colour_edges]
  calc
    _ ≤ ∑ _k : Color, B := Finset.sum_le_sum fun k _ => le_of_not_gt fun hk => h ⟨k, hk⟩
    _ = 3 * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Erdos556
end

-- SixBase
section
namespace Erdos556.Six
open Finset

variable {V : Type}

def NoSix (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, ∀ e ∈ U, ∀ f ∈ U,
    [a,b,c,d,e,f].Nodup → G.Adj a b → G.Adj b c → G.Adj c d →
      G.Adj d e → G.Adj e f → G.Adj f a → False

def NoFive (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ e ∈ A,
    [a,b,c,d,e].Nodup → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → False

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def N (U : Finset V) (v : V) := U.filter (G.Adj v)
def d (U : Finset V) (v : V) : ℕ := (N G U v).card

def Protected (A T : Finset V) : Prop :=
  T ⊆ A ∧ (∑ x ∈ A, d G A x) ≤ 2 * A.card + T.card ∧
  (∀ x ∈ T, N G A x ⊆ T) ∧
  (∀ x ∈ T, d G A x ≤ 3) ∧
  ∀ x ∈ T, ∀ y ∈ A, x ≠ y → ∃ a ∈ A, ∃ b ∈ A,
    [x,y,a,b].Nodup ∧ G.Adj x a ∧ (G.Adj a b ∨ G.Adj y b)

def H (A B : Finset V) := B.filter fun y => 2 ≤ d G A y
def excess (A B : Finset V) := ∑ y ∈ H G A B, (d G A y - 2)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sum_cross_weighted (L R : Finset V) (w : V → ℕ) :
    ∑ x ∈ L, ∑ y ∈ N G R x, w y = ∑ y ∈ R, d G L y * w y := by
  simp only [N, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  change _ = (L.filter (G.Adj y)).card * w y
  rw [← smul_eq_mul, ← sum_const, sum_filter]
  exact sum_congr rfl fun x _ => if_congr (G.adj_comm _ _) rfl rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sum_cross (L R : Finset V) :
    ∑ x ∈ L, d G R x = ∑ y ∈ R, d G L y := by
  simpa [d] using sum_cross_weighted G L R (fun _ => 1)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem five_free {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {v : V}
    (hv : v ∈ U) (h : NoSix G U) : NoFive G (N G U v) := by
  intro a ha b hb c hc d hd e he nd ab bc cd de
  simp only [N, mem_filter] at ha hb hc hd he
  refine h v hv a ha.1 b hb.1 c hc.1 d hd.1 e he.1 ?_ ha.2 ab bc cd de he.2.symm
  exact List.nodup_cons.mpr ⟨by simp [ha.2.ne, hb.2.ne, hc.2.ne, hd.2.ne, he.2.ne], nd⟩

variable [DecidableEq V]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem d_union (L R : Finset V) (x : V) (h : Disjoint L R) :
    d G (L ∪ R) x = d G L x + d G R x := by
  unfold d N
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem d_cut (U T : Finset V) (x : V) (h : T ⊆ U) :
    d G U x = d G (U \ T) x + d G T x := by
  rw [← d_union _ _ _ _ disjoint_sdiff.symm, sdiff_union_of_subset h]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem degrees_cut (G : SimpleGraph V) [DecidableRel G.Adj] (U T : Finset V) (h : T ⊆ U) :
    ∑ x ∈ U, d G U x = ∑ x ∈ U \ T, d G (U \ T) x + ∑ x ∈ T, d G T x +
      2 * ∑ x ∈ T, d G (U \ T) x := by
  rw [← sum_sdiff h]
  simp only [d_cut G U T _ h, sum_add_distrib]
  rw [sum_cross G (U \ T) T]
  omega

end Erdos556.Six
end

-- Cut
section
namespace Erdos556.Levels

def pairs (m : ℕ) : ℕ := m * (m - 1) / 2
end Erdos556.Levels
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def edges (U : Finset V) := (∑ x ∈ U, d G U x) / 2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem hand (U : Finset V) : ∑ x ∈ U, d G U x = 2 * edges G U := by
  unfold edges
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have e := degrees_cut G (insert a U) {a} (by simp)
    have s : insert a U \ {a} = U := by ext x; simp; grind
    have z : d G {a} a = 0 := by simp [d,N]
    rw [s, sum_singleton, z] at e
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bound_edges (U : Finset V) : edges G U ≤ pairs #U := by
  have h : (∑ x ∈ U, d G U x) ≤ ∑ _ ∈ U, (#U - 1) := by
    refine sum_le_sum fun x hx => ?_
    rw [← card_erase_of_mem hx]
    apply card_le_card
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨hxy.ne.symm,hy⟩
  rw [hand,sum_const] at h; change 2 * edges G U ≤ #U * (#U - 1) at h
  unfold pairs
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem split_edges {U Q : Finset V} (hq : Q ⊆ U) :
    edges G U = edges G (U \ Q) + edges G Q + ∑ x ∈ Q, d G (U \ Q) x := by
  have he := degrees_cut G U Q hq
  rw [hand, hand, hand] at he
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem split_d {U Q : Finset V} (hq : Q ⊆ U) (x : V) :
    d G U x = d G Q x + d G (U \ Q) x := by
  have h : N G U x = N G Q x ∪ N G (U \ Q) x := by
    simp only [N,← filter_union,union_sdiff_of_subset hq]
  unfold d
  rw [h]; apply card_union_of_disjoint; exact disjoint_sdiff.mono (filter_subset ..) (filter_subset ..)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem cross_bound (A B : Finset V) :
    (∑ x ∈ A, d G B x) ≤ #B * #A := by
  have h : (∑ x ∈ A, d G B x) ≤ ∑ _ ∈ A, #B :=
    sum_le_sum fun _ _ => card_le_card (filter_subset ..)
  simpa [Nat.mul_comm] using h
end Erdos556.Levels
end

-- Pentagon
section
namespace Erdos556.Pentagon
open Finset SimpleGraph Six Levels

abbrev V := Fin 17
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B C D S U : Finset V}
    {a b c d e x y z : V} {n m : ℕ}

def Free (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

def Off (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x ≠ y ∧ ¬ G.Adj x y

def Strip (G : SimpleGraph V) (A : Finset V) (n : ℕ) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.length = n ∧ (∀ x ∈ l, x ∈ A) ∧
    ∀ i j : ℕ, ∀ hi : i < l.length, ∀ hj : j < l.length, i+1 < j → ¬G.Adj l[i] l[j]

structure Bad (G : SimpleGraph V) : Prop where
  stop : ∀ {a b c d e : V}, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
    G.Adj e a → [a,b,c,d,e].Nodup → False
  cap : ∀ {A n}, Strip G A n → n ≤ 8
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Strip.join (f : Strip G A n) (g : Strip G B m) (sep : Off G A B) :
    Strip G (A ∪ B) (n+m) := by
  obtain ⟨l,ln,ll,lm,le⟩ := f
  obtain ⟨r,rn,rl,rm,re⟩ := g
  refine ⟨l++r,List.nodup_append.mpr ⟨ln,rn,fun x hx y hy => (sep x (lm x hx) y (rm y hy)).1⟩,
    by simp [ll,rl],?_,?_⟩
  · intro x hx
    exact mem_union.mpr ((List.mem_append.mp hx).imp (lm _) (rm _))
  intro i j hi hj ij
  simp only [List.length_append] at hi hj
  by_cases h : j < l.length
  · rw [List.getElem_append_left h,List.getElem_append_left (by omega : i < l.length)]
    exact le _ _ _ _ ij
  rw [List.getElem_append_right (by omega : l.length ≤ j)]
  by_cases t : i < l.length
  · rw [List.getElem_append_left t]
    exact (sep _ (lm _ (List.getElem_mem ..)) _ (rm _ (List.getElem_mem ..))).2
  rw [List.getElem_append_right (by omega : l.length ≤ i)]
  exact re _ _ _ _ (by omega)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Off.flip (h : Off G A B) : Off G B A :=
  fun x hx y hy => ⟨(h _ hy _ hx).1.symm,fun a => (h _ hy _ hx).2 a.symm⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Off.union (h : Off G A B) (k : Off G A C) : Off G A (B ∪ C) :=
  fun x hx y hy => (mem_union.mp hy).elim (h x hx y) (k x hx y)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Free.strip (h : Free G A) : Strip G A #A :=
  ⟨A.toList,A.nodup_toList,A.length_toList,fun _ hx => mem_toList.mp hx,
   fun _ _ _ _ _ => h _ (mem_toList.mp (List.getElem_mem ..)) _ (mem_toList.mp (List.getElem_mem ..))⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem two (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b) : Strip G A 2 := by
  refine ⟨[a,b],by simp [ab],rfl,by simp [ha,hb],?_⟩
  intro i j hi hj h
  simp at hj
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem pair (h : 2 ≤ #A) : Strip G A 2 := by
  obtain ⟨x,hx,y,hy,n⟩ := one_lt_card.mp h
  exact two hx hy n
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem three (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (ab : a ≠ b)
    (bc : b ≠ c) (ac : a ≠ c) (no : ¬G.Adj a c) : Strip G A 3 := by
  refine ⟨[a,b,c],by simp [ab,ac,bc],rfl,by simp [ha,hb,hc],?_⟩
  intro i j hi hj h
  simp only [List.length_cons,List.length_nil] at hj
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 2 := by omega
  exact no
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.freeCap (h : Bad G) (i : Free G A) : #A ≤ 8 := h.cap i.strip
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.clique (h : Bad G) (no : ¬Strip G A 3) (sz : 3 ≤ #A) :
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b := by
  intro x hx y hy ne
  have q := card_erase_of_mem hx
  have w := card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩ : y ∈ A.erase x)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #((A.erase x).erase y) by omega)
  simp only [mem_erase] at hz
  exact Classical.byContradiction fun n => no (three hx hz.2.2 hy hz.2.1.symm hz.1 ne n)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.smallClique (h : Bad G) (cl : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b) :
    #A ≤ 4 := by
  by_contra! big
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp (show 2 < #A by omega)
  have sz : #({a,b,c} : Finset V) = 3 := by simp [ab,ac,bc]
  have sub : ({a,b,c} : Finset V) ⊆ A := by simp [insert_subset_iff,ha,hb,hc]
  obtain ⟨d,hd,e,he,de⟩ := one_lt_card.mp (show 1 < #(A \ {a,b,c}) by
    rw [card_sdiff_of_subset sub,sz];omega)
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hd he
  apply h.stop (cl _ ha _ hb ab) (cl _ hb _ hc bc) (cl _ hc _ hd.1 (Ne.symm hd.2.2.2))
    (cl _ hd.1 _ he.1 de) (cl _ he.1 _ ha he.2.1)
  simp; grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Strip.weaken (f : Strip G A n) (s : A ⊆ B) : Strip G B n := by
  obtain ⟨l,a,b,c,d⟩ := f
  exact ⟨l,a,b,fun x hx => s (c x hx),d⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem four (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (nd : [a,b,c,d].Nodup) (ac : ¬ G.Adj a c) (ad : ¬G.Adj a d) (bd : ¬G.Adj b d) :
    Strip G A 4 := by
  refine ⟨[a,b,c,d],nd,rfl,by simp [ha,hb,hc,hd],?_⟩
  intro i j hi hj h
  simp only [List.length_cons,List.length_nil] at hj
  rcases show i = 0 ∧ j = 2 ∨ i = 0 ∧ j = 3 ∨ i = 1 ∧ j = 3 by omega with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ac
  · exact ad
  · exact bd

def Short (G : SimpleGraph V) (A : Finset V) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, G.Adj a b → G.Adj b c →
    G.Adj c d → [a,b,c,d].Nodup → False
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem shortFour (sh : Short G A) (sz : 5 ≤ #A) : Strip G A 4 := by
  by_cases path : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ c ∧ G.Adj a b ∧ G.Adj b c
  · obtain ⟨a,ha,b,hb,c,hc,ac,ab,bc⟩ := path
    have sub : ({a,b,c} : Finset V) ⊆ A := by simp [insert_subset_iff,ha,hb,hc]
    obtain ⟨d,hd,e,he,de⟩ := one_lt_card.mp (show 1 < #(A \ {a,b,c}) by
      rw [card_sdiff_of_subset sub];simp [ab.ne,bc.ne,ac];omega)
    simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hd he
    have h1 := ab.ne
    have h2 := bc.ne
    refine four ha hc hd.1 he.1 (by simp;grind) ?_ ?_ ?_
    · intro edge; apply sh _ hc _ hb _ ha _ hd.1 bc.symm ab.symm edge; simp;grind
    · intro edge; apply sh _ hc _ hb _ ha _ he.1 bc.symm ab.symm edge; simp;grind
    · intro edge; apply sh _ ha _ hb _ hc _ he.1 ab bc edge; simp;grind
  by_cases ed : ∃ a ∈ A, ∃ b ∈ A, G.Adj a b
  · obtain ⟨a,ha,b,hb,ab⟩ := ed
    obtain ⟨c,hc,d,hd,cd⟩ := one_lt_card.mp (show 1 < #(A \ {a,b}) by
      rw [card_sdiff_of_subset (by simp [insert_subset_iff,ha,hb] : ({a,b} : Finset V) ⊆ A)]
      simp [ab.ne];omega)
    simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hc hd
    have h1 := ab.ne
    refine four ha hb hc.1 hd.1 (by simp;grind) ?_ ?_ ?_
    · exact fun e => path ⟨b,hb,a,ha,c,hc.1,(Ne.symm hc.2.2),ab.symm,e⟩
    · exact fun e => path ⟨b,hb,a,ha,d,hd.1,(Ne.symm hd.2.2),ab.symm,e⟩
    · exact fun e => path ⟨a,ha,b,hb,d,hd.1,(Ne.symm hd.2.1),ab,e⟩
  have f : Free G A := fun a ha b hb h => ed ⟨a,ha,b,hb,h⟩
  obtain ⟨B,s,k⟩ := exists_subset_card_eq (show 4 ≤ #A by omega)
  have fb : Free G B := fun _ x _ y => f _ (s x) _ (s y)
  exact k ▸ fb.strip.weaken s
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem shortThree (sh : Short G A) (sz : 4 ≤ #A) : Strip G A 3 := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp (show 2 < #A by omega)
  by_cases w : G.Adj a b
  · by_cases g : G.Adj b c
    · obtain ⟨d,hd⟩ := card_pos.mp (show 0 < #(A \ {a,b,c}) by
        rw [card_sdiff_of_subset (by simp [insert_subset_iff,ha,hb,hc] : ({a,b,c} : Finset V) ⊆ A)]
        simp [ab,ac,bc];omega)
      simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hd
      exact three ha hb hd.1 ab (Ne.symm hd.2.2.1) (Ne.symm hd.2.1)
        (fun e => sh _ hc _ hb _ ha _ hd.1 g.symm w.symm e (by simp;grind))
    exact three hb ha hc ab.symm ac bc g
  exact three ha hc hb ac bc.symm ab w
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.ext6 (h : Bad G) (f : Free G A) (sz : #A = 6) (hx : x ∉ A)
    (hy : y ∉ A) (hz : z ∉ A) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (q : Six.d G A x ≤ 1)
    (ny : ∀ i ∈ A, ¬G.Adj y i) (nz : ∀ i ∈ A, ¬G.Adj z i) : G.Adj x y := by
  by_contra no
  obtain ⟨U,s,sub,u⟩ := exists_subsuperset_card_eq
    (filter_subset (G.Adj x) A) (show #(A.filter (G.Adj x)) ≤ 1 from q) (by omega : 1 ≤ #A)
  obtain ⟨a,rfl⟩ := card_eq_one.mp u
  have ha : a ∈ A := sub (mem_singleton_self _)
  have ax : a ≠ x := by grind
  have az : a ≠ z := by grind
  have ay : a ≠ y := by grind
  let R := A \ {a}
  have fr : Free G R := fun _ m _ n => f _ (mem_sdiff.mp m).1 _ (mem_sdiff.mp n).1
  have l : Strip G {a,x,z,y} 4 := four (by simp : a ∈ ({a,x,z,y} : Finset V))
    (by simp : x ∈ _) (by simp : z ∈ _) (by simp : y ∈ _) (by simp;grind)
    (fun e => nz _ ha e.symm) (fun e => ny _ ha e.symm) no
  have off : Off G {a,x,z,y} R := by
    intro t ht j hj
    obtain ⟨mj,ne⟩ := mem_sdiff.mp hj
    have nx : ¬G.Adj x j := fun e => ne (s (mem_filter.mpr ⟨mj,e⟩))
    have na := f a ha j mj
    have yj := ny j mj
    have zj := nz j mj
    simp only [mem_insert,mem_singleton] at ht ne
    grind
  have size : #R = 5 := by rw [card_sdiff_of_subset sub,card_singleton,sz]
  have := h.cap (l.join fr.strip off)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.ext8 (h : Bad G) (f : Free G A) (sz : #A = 8) (hx : x ∉ A) :
    3 ≤ Six.d G A x := by
  by_contra! q
  obtain ⟨U,s,sub,u⟩ := exists_subsuperset_card_eq
    (filter_subset (G.Adj x) A) (show #(A.filter (G.Adj x)) ≤ 2 from Nat.le_of_lt_succ q)
    (by omega : 2 ≤ #A)
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < #U by omega)
  have l : Strip G (insert x U) 3 :=
    three (mem_insert_of_mem ha) (mem_insert_self ..) (mem_insert_of_mem hb)
      (fun e => hx (e ▸ sub ha)) (fun e => hx (e.symm ▸ sub hb)) ab (f a (sub ha) b (sub hb))
  have fr : Free G (A \ U) := fun _ m _ n => f _ (mem_sdiff.mp m).1 _ (mem_sdiff.mp n).1
  have off : Off G (insert x U) (A \ U) := by
    intro t ht j hj
    obtain ⟨mj,ne⟩ := mem_sdiff.mp hj
    rcases mem_insert.mp ht with rfl|m
    · exact ⟨fun e => hx (e.symm ▸ mj),fun e => ne (s (mem_filter.mpr ⟨mj,e⟩))⟩
    exact ⟨fun e => ne (e ▸ m),f _ (sub m) _ mj⟩
  have k := h.cap (l.join fr.strip off)
  rw [card_sdiff_of_subset sub,u,sz] at k
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.ext7 (h : Bad G) (f : Free G A) (sz : #A = 7) (hx : x ∉ A)
    (hy : y ∉ A) (xy : x ≠ y) (qx : Six.d G A x ≤ 1) (qy : Six.d G A y ≤ 1)
    (sep : ∀ i ∈ A, G.Adj x i → ¬G.Adj y i) : False := by
  obtain ⟨U,s,sub,u⟩ := exists_subsuperset_card_eq
    (show N G A x ⊆ A \ N G A y from fun i m =>
      mem_sdiff.mpr ⟨(mem_filter.mp m).1,fun e =>
        sep _ (mem_filter.mp m).1 (mem_filter.mp m).2 (mem_filter.mp e).2⟩)
    (show #(N G A x) ≤ 1 from qx) (show 1 ≤ #(A \ N G A y) by
      rw [card_sdiff_of_subset (show N G A y ⊆ A from filter_subset ..)]
      change #(N G A y) ≤ 1 at qy;omega)
  obtain ⟨a,rfl⟩ := card_eq_one.mp u
  obtain ⟨ha,na⟩ := mem_sdiff.mp (sub (mem_singleton_self _))
  obtain ⟨W,t,sb,w⟩ := exists_subsuperset_card_eq
    (show N G A y ⊆ A.erase a from fun i m =>
      mem_erase.mpr ⟨fun e => na (e ▸ m),(mem_filter.mp m).1⟩)
    (show #(N G A y) ≤ 1 from qy) (show 1 ≤ #(A.erase a) by rw [card_erase_of_mem ha,sz];decide)
  obtain ⟨b,rfl⟩ := card_eq_one.mp w
  obtain ⟨ba,hb⟩ := mem_erase.mp (sb (mem_singleton_self _))
  have nx (i) (hi : i ∈ A) (ia : i ≠ a) : ¬G.Adj x i :=
    fun e => ia (mem_singleton.mp (s (mem_filter.mpr ⟨hi,e⟩)))
  have ny (i) (hi : i ∈ A) (ib : i ≠ b) : ¬G.Adj y i :=
    fun e => ib (mem_singleton.mp (t (mem_filter.mpr ⟨hi,e⟩)))
  have l : Strip G {a,x,y,b} 4 :=
    four (by simp : a ∈ ({a,x,y,b} : Finset V)) (by simp : x ∈ _) (by simp : y ∈ _)
      (by simp : b ∈ _) (by simp;grind) (fun e => ny _ ha ba.symm e.symm) (f _ ha _ hb) (nx _ hb ba)
  let R := A \ {a,b}
  have fr : Free G R := fun _ m _ n => f _ (mem_sdiff.mp m).1 _ (mem_sdiff.mp n).1
  have off : Off G {a,x,y,b} R := by
    intro i hi j hj
    obtain ⟨mj,ne⟩ := mem_sdiff.mp hj
    simp only [mem_insert,mem_singleton,not_or] at hi ne
    have := nx _ mj ne.1
    have := ny _ mj ne.2
    have := f a ha j mj
    have := f b hb j mj
    grind
  have size : #R = 5 := by
    rw [card_sdiff_of_subset (by simp [insert_subset_iff,ha,hb] : ({a,b} : Finset V) ⊆ A)]
    simp [ba.symm,sz]
  have := h.cap (l.join fr.strip off)
  omega

def low (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (j : ℕ) :=
  (univ \ A).filter (fun x => Six.d G A x = j)

def high (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (j : ℕ) :=
  (univ \ A).filter (fun x => j ≤ Six.d G A x)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem low_iff {j : ℕ} : x ∈ low G A j ↔ x ∉ A ∧ Six.d G A x = j := by
  simp [low]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem high_iff {j : ℕ} : x ∈ high G A j ↔ x ∉ A ∧ j ≤ Six.d G A x := by
  simp [high]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem nilN (h : x ∈ low G A 0) : ∀ i ∈ A, ¬G.Adj x i := by
  have t : N G A x = ∅ := card_eq_zero.mp (low_iff.mp h).2
  intro i hi adj
  have m : i ∈ N G A x := mem_filter.mpr ⟨hi,adj⟩
  simp [t] at m
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem counts (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    #A + #(high G A 2) + #(low G A 0) + #(low G A 1) = 17 := by
  let I := univ \ A
  have a := card_filter_add_card_filter_not (s:=I) (fun i => 2 ≤ Six.d G A i)
  let T := I.filter fun i => ¬ 2 ≤ Six.d G A i
  have b := card_filter_add_card_filter_not (s:=T) (fun i => Six.d G A i = 0)
  have e : T.filter (fun i => Six.d G A i = 0) = low G A 0 := by
    ext i; simp only [T,I,low,mem_filter];grind only
  have f : T.filter (fun i => ¬Six.d G A i = 0) = low G A 1 := by
    ext i; simp only [T,I,low,mem_filter];grind only
  rw [e,f] at b
  change #(high G A 2) + #T = #I at a
  have u : #I + #A = 17 := by
    unfold I
    rw [card_sdiff_of_subset (subset_univ A)]
    have t := card_le_univ A
    simp only [card_univ,Fintype.card_fin] at *
    omega
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.cl0 (h : Bad G) (fr : Free G A) (sz : #A = 6) (hx : x ∈ low G A 0)
    (hy : y ∈ low G A 0) (ne : x ≠ y) (zbig : 3 ≤ #(low G A 0)) : G.Adj x y := by
  apply h.clique _ zbig _ hx _ hy ne
  intro strip
  have sep : Off G (low G A 0) A := fun _ m _ n =>
    ⟨fun e => (low_iff.mp m).1 (e.symm ▸ n),nilN m _ n⟩
  have := h.cap (strip.join fr.strip sep)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.cl1 (h : Bad G) (fr : Free G A) (sz : #A = 6) (hx : x ∈ low G A 1)
    (hy : y ∈ low G A 0) (zbig : 2 ≤ #(low G A 0)) : G.Adj x y := by
  obtain ⟨z,mz⟩ := card_pos.mp (show 0 < #((low G A 0).erase y) by
    rw [card_erase_of_mem hy]; omega)
  obtain ⟨zy,hz⟩ := mem_erase.mp mz
  obtain ⟨mx,dx⟩ := low_iff.mp hx
  obtain ⟨my,dy⟩ := low_iff.mp hy
  obtain ⟨mz,dz⟩ := low_iff.mp hz
  exact h.ext6 fr sz mx my mz (by grind) (by grind) zy.symm dx.le (nilN hy) (nilN hz)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.same (h : Bad G) (ha : ∀ i ∈ A, G.Adj a i)
    (u : x ∉ A) (v : y ∉ A) (e : G.Adj x y) (xa : x ≠ a) (ya : y ≠ a)
    (mi : b ∈ A) (mj : c ∈ A) (xi : G.Adj x b) (yj : G.Adj y c) : b = c := by
  by_contra bc
  have ab := ha b mi
  have ac := ha c mj
  have := ab.ne
  have := ac.ne
  have := e.ne
  apply h.stop xi ab.symm ac yj.symm e.symm
  simp;grind

def Rich (G : SimpleGraph V) (A : Finset V) (a : V) :=
  ∀ i ∈ A, ∃ j ∈ A, ∃ x ∉ A, a ≠ x ∧ i ≠ j ∧ ¬G.Adj a x ∧ G.Adj i x ∧ G.Adj j x
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.blocks (h : Bad G) (ha : ∀ i ∈ A, G.Adj a i) (sz : #A = 6)
    (rich : Rich G A a) :
    Free G (high G A 2) ∧ Off G (low G A 1) (high G A 2) ∧ Short G (low G A 1) := by
  have da : Six.d G A a = 6 := by
    unfold Six.d N
    rwa [filter_true_of_mem ha]
  have noTri (x : V) (xo : x ∉ A) (dx : 1 ≤ Six.d G A x) (ax : G.Adj a x) : False := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(N G A x) from dx)
    obtain ⟨mi,xi⟩ := mem_filter.mp hi
    obtain ⟨j,mj,y,yo,ay,ij,non,iy,jy⟩ := rich i mi
    have aj := ha j mj
    have ai := ha i mi
    have xy : x ≠ y := fun eq => non (eq ▸ ax)
    apply h.stop ax xi iy jy.symm aj.symm
    have := ax.ne
    have := aj.ne
    have := ai.ne
    simp;grind
  have dis (x) (xo : x ∉ A) (dx : 1 ≤ Six.d G A x)
      (y) (yo : y ∉ A) (dy : 2 ≤ Six.d G A y) : ¬G.Adj x y := by
    intro xy
    have xa : x ≠ a := fun r => noTri y yo (by omega) (r ▸ xy)
    have ya : y ≠ a := fun r => noTri x xo dx (r ▸ xy.symm)
    obtain ⟨b,hb⟩ := card_pos.mp dx
    obtain ⟨mb,eb⟩ := mem_filter.mp hb
    obtain ⟨c,hc,d,hd,cd⟩ := one_lt_card.mp dy
    obtain ⟨mc,ec⟩ := mem_filter.mp hc
    obtain ⟨md,ed⟩ := mem_filter.mp hd
    exact cd ((h.same ha xo yo xy xa ya mb mc eb ec).symm.trans (h.same ha xo yo xy xa ya mb md eb ed))
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨mx,dx⟩ := high_iff.mp hx
    obtain ⟨my,dy⟩ := high_iff.mp hy
    exact dis x mx (by omega) y my dy
  · intro x hx y hy
    obtain ⟨mx,dx⟩ := low_iff.mp hx
    obtain ⟨my,dy⟩ := high_iff.mp hy
    exact ⟨by grind,dis x mx dx.ge y my dy⟩
  intro x hx y hy z hz w hw xy yz zw nd
  obtain ⟨mx,dx⟩ := low_iff.mp hx
  obtain ⟨my,dy⟩ := low_iff.mp hy
  obtain ⟨mz,dz⟩ := low_iff.mp hz
  obtain ⟨mw,dw⟩ := low_iff.mp hw
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #(N G A x) from show 0 < Six.d G A x by omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < #(N G A y) from show 0 < Six.d G A y by omega)
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < #(N G A z) from show 0 < Six.d G A z by omega)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < #(N G A w) from show 0 < Six.d G A w by omega)
  obtain ⟨mb,eb⟩ := mem_filter.mp hb
  obtain ⟨mc,ec⟩ := mem_filter.mp hc
  obtain ⟨md,ed⟩ := mem_filter.mp hd
  obtain ⟨me,ee⟩ := mem_filter.mp he
  have bc := h.same ha mx my xy (by grind) (by grind) mb mc eb ec
  have cd := h.same ha my mz yz (by grind) (by grind) mc md ec ed
  have de := h.same ha mz mw zw (by grind) (by grind) md me ed ee
  subst c d e
  apply h.stop xy yz zw ee eb.symm
  simp at nd ⊢; grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.largeLow (h : Bad G) (sz : #A = 6)
    (hy : Free G (high G A 2)) (sep : Off G (low G A 1) (high G A 2))
    (short : Short G (low G A 1)) (big : 5 ≤ #(high G A 2)) :
    2 ≤ #(low G A 0) := by
  have count := counts G A
  have cap := h.freeCap hy
  by_contra! low0
  by_cases yt : #(high G A 2) = 5
  · have := h.cap ((shortFour short (by omega)).join hy.strip sep)
    omega
  by_cases ys : #(high G A 2) = 6
  · have := h.cap ((shortThree short (by omega)).join hy.strip sep)
    omega
  have up := h.cap ((pair (by omega : 2 ≤ #(low G A 1))).join hy.strip sep)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.outside (h : Bad G) (fr : Free G A) (sz : #A = 6)
    (hy : Free G (high G A 2)) (sep : Off G (low G A 1) (high G A 2))
    (short : Short G (low G A 1)) (big : 5 ≤ #(high G A 2)) :
    let D := low G A 0 ∪ low G A 1
    (#D = 3 ∨ #D = 4) ∧ #D + #(high G A 2) = 11 ∧
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → G.Adj x y) := by
  let D := low G A 0 ∪ low G A 1
  have zd := h.largeLow sz hy sep short big
  have size := counts G A
  have card : #D = #(low G A 0) + #(low G A 1) := by
    apply card_union_of_disjoint
    exact disjoint_left.mpr fun x hx hy => by
      have := (low_iff.mp hx).2
      have := (low_iff.mp hy).2
      omega
  have cap := h.freeCap hy
  have l1 : #(low G A 1) ≤ 1 := by
    by_contra! hi
    have p := h.cap ((pair hi).join hy.strip sep)
    by_cases z3 : 3 ≤ #(low G A 0)
    · obtain ⟨a,ma,b,mb,c,mc,ab,ac,bc⟩ := two_lt_card.mp z3
      obtain ⟨x,mx,y,my,xy⟩ := one_lt_card.mp hi
      have dif : ∀ i ∈ low G A 0, ∀ j ∈ low G A 1, i ≠ j := by
        intro i mi j mj eq
        subst j
        have := (low_iff.mp mi).2
        have := (low_iff.mp mj).2
        omega
      apply h.stop (h.cl0 fr sz ma mb ab z3) (h.cl1 fr sz mx mb zd).symm
        (h.cl1 fr sz mx mc zd) (h.cl1 fr sz my mc zd).symm (h.cl1 fr sz my ma zd)
      simp;grind
    have z2 : #(low G A 0) = 2 := by omega
    have free : Free G (low G A 1) := by
      intro x mx y my e
      obtain ⟨a,ma,b,mb,ab⟩ := one_lt_card.mp zd
      obtain ⟨nx,dx⟩ := low_iff.mp mx
      obtain ⟨ny,dy⟩ := low_iff.mp my
      obtain ⟨na,da⟩ := low_iff.mp ma
      obtain ⟨nb,db⟩ := low_iff.mp mb
      have xa := h.cl1 fr sz mx ma zd
      have xb := h.cl1 fr sz mx mb zd
      have ya := h.cl1 fr sz my ma zd
      have yb := h.cl1 fr sz my mb zd
      have := e.ne
      have ext : ∀ i ∈ low G A 1, i ≠ x → i ≠ y → False := by
        intro i mi ix iy
        obtain ⟨ni,di⟩ := low_iff.mp mi
        apply h.stop e ya (h.cl1 fr sz mi ma zd).symm (h.cl1 fr sz mi mb zd) xb.symm
        simp;grind
      have sub : low G A 1 ⊆ ({x,y} : Finset V) := by
        intro i mi
        simp; by_contra! g;exact ext _ mi g.1 g.2
      have q := card_le_card sub
      simp [e.ne] at q
      omega
    have := h.cap (free.strip.join hy.strip sep)
    omega
  have z3 : 3 ≤ #(low G A 0) := by
    by_contra! no
    have w : #(low G A 1) = 1 := by omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(low G A 1) by omega)
    have one : Strip G (low G A 1) 1 := by
      refine ⟨[x],by simp,rfl,by simp [hx],?_⟩
      intro i j hi hj g
      simp at hj
      omega
    have := h.cap (one.join hy.strip sep)
    omega
  have cl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → G.Adj x y := by
    intro x mx y my ne
    rcases mem_union.mp mx with mx|mx <;> rcases mem_union.mp my with my|my
    · exact h.cl0 fr sz mx my ne z3
    · exact (h.cl1 fr sz my mx zd).symm
    · exact h.cl1 fr sz mx my zd
    · exact False.elim (ne (card_le_one.mp l1 _ mx _ my))
  have := h.smallClique cl
  refine ⟨show #D = 3 ∨ #D = 4 by omega, show #D + #(high G A 2) = 11 by omega, cl⟩

def Complete (G : SimpleGraph V) (D : Finset V) :=
  ∀ a ∈ D, ∀ b ∈ D, a ≠ b → G.Adj a b
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.unique4 (h : Bad G) (cl : Complete G D) (sz : #D = 4)
    (xo : x ∉ D) (ma : a ∈ D) (mb : b ∈ D) (xa : G.Adj x a) (xb : G.Adj x b) :
    a = b := by
  by_contra ab
  obtain ⟨c,hc,d,hd,cd⟩ := one_lt_card.mp (show 1 < #(D \ {a,b}) by
    rw [card_sdiff_of_subset (by simp [insert_subset_iff,ma,mb] : ({a,b} : Finset V) ⊆ D)]
    simp [sz,ab])
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hc hd
  apply h.stop xa (cl _ ma _ hc.1 (Ne.symm hc.2.1)) (cl _ hc.1 _ hd.1 cd)
    (cl _ hd.1 _ mb hd.2.2) xb.symm
  simp; grind only
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.noRich (h : Bad G) (ha : ∀ i ∈ A, G.Adj a i) (fr : Free G A)
    (sz : #A = 6) (rich : Rich G A a) (y5 : 5 ≤ #(high G A 2)) (big : 4 ≤ #(high G A 3)) : False := by
  let Y := high G A 2
  let D := low G A 0 ∪ low G A 1
  let L := Y \ high G A 3
  have sub : high G A 3 ⊆ Y := fun x hx =>
    high_iff.mpr ⟨(high_iff.mp hx).1, le_trans (by decide : 2 ≤ 3) (high_iff.mp hx).2⟩
  obtain ⟨fy,off,short⟩ := h.blocks ha sz rich
  obtain ⟨dc,tot,cl⟩ := h.outside fr sz fy off short y5
  change #D = 3 ∨ #D = 4 at dc
  change #D + #Y = 11 at tot
  change Complete G D at cl
  have lsize : #L = #Y - #(high G A 3) := card_sdiff_of_subset sub
  have dout {x} (m : x ∈ D) : x ∉ A ∧ x ∉ Y := by
    rcases mem_union.mp m with m|m <;> simp only [Y,high_iff,low_iff] at * <;> grind only
  have sep {i j x y} (mi : i ∈ D) (mj : j ∈ D) (ij : i ≠ j)
      (mx : x ∈ Y) (my : y ∈ Y) (xy : x ≠ y) (ix : G.Adj i x) (jy : G.Adj j y) :
      Disjoint (N G A x) (N G A y) := by
    refine disjoint_left.mpr ?_
    intro p p₁ p₂
    obtain ⟨mp,xp⟩ := mem_filter.mp p₁
    obtain ⟨_,yp⟩ := mem_filter.mp p₂
    have oi := dout mi
    have oj := dout mj
    have ox := (high_iff.mp mx).1
    have oy := (high_iff.mp my).1
    apply h.stop ix xp yp.symm jy.symm (cl _ mj _ mi ij.symm)
    simp;grind only
  have force {i j k x y z} (mi : i ∈ D) (mj : j ∈ D) (mk : k ∈ D) (ij : i ≠ j)
      (ik : i ≠ k) (jk : j ≠ k) (mx : x ∈ Y) (my : y ∈ Y) (mz : z ∈ Y)
      (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
      (ix : G.Adj i x) (jy : G.Adj j y) (kz : G.Adj k z) : x ∈ L := by
    have d1 := sep mi mj ij mx my xy ix jy
    have d2 := sep mi mk ik mx mz xz ix kz
    have d3 := sep mj mk jk my mz yz jy kz
    have q := card_le_card (show N G A x ∪ N G A y ∪ N G A z ⊆ A from
      union_subset (union_subset (filter_subset ..) (filter_subset ..)) (filter_subset ..))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d2,d3⟩),card_union_of_disjoint d1,sz] at q
    have dy : 2 ≤ #(N G A y) := (high_iff.mp my).2
    have dz : 2 ≤ #(N G A z) := (high_iff.mp mz).2
    refine mem_sdiff.mpr ⟨mx,fun e => ?_⟩
    have dx : 3 ≤ #(N G A x) := (high_iff.mp e).2
    omega
  rcases dc with dc|dc
  · have dd {i} (mi : i ∈ D) : 3 ≤ #(N G Y i) := h.ext8 fy (by change #Y = 8;omega) (dout mi).2
    have all {i j k} (mi : i ∈ D) (mj : j ∈ D) (mk : k ∈ D)
        (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : N G Y i ⊆ L := by
      intro x hx
      obtain ⟨mx,ix⟩ := mem_filter.mp hx
      obtain ⟨y,hy⟩ := exists_mem_notMem_of_card_lt_card
        (show #({x} : Finset V) < #(N G Y j) by rw [card_singleton];have := dd mj;omega)
      obtain ⟨hy,yx⟩ := hy
      obtain ⟨my,jy⟩ := mem_filter.mp hy
      have xy := (show y ≠ x from fun e => yx (by simp [e])).symm
      obtain ⟨z,hz,zn⟩ := exists_mem_notMem_of_card_lt_card
        (show #({x,y} : Finset V) < #(N G Y k) by simp [xy];have := dd mk; omega)
      simp only [mem_insert,mem_singleton,not_or] at zn
      obtain ⟨mz,kz⟩ := mem_filter.mp hz
      exact force mi mj mk ij ik jk mx my mz xy (Ne.symm zn.1) (Ne.symm zn.2) ix jy kz
    obtain ⟨i,mi,j,mj,k,mk,ij,ik,jk⟩ := two_lt_card.mp (show 2 < #D by omega)
    have ei := all mi mj mk ij ik jk
    have ej := all mj mi mk ij.symm jk ik
    have ek := all mk mi mj ik.symm jk.symm ij
    have both {u v} (mu : u ∈ D) (mv : v ∈ D) (su : N G Y u ⊆ L)
        (sv : N G Y v ⊆ L) : 2 ≤ #(N G Y u ∩ N G Y v) := by
      have t := card_le_card (union_subset su sv)
      have b := card_union_add_card_inter (N G Y u) (N G Y v)
      have r := dd mu
      have q := dd mv
      omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(N G Y i ∩ N G Y j) from
      lt_of_lt_of_le (by decide : 0 < 2) (both mi mj ei ej))
    obtain ⟨y,hy,yn⟩ := exists_mem_notMem_of_card_lt_card
      (show #({x} : Finset V) < #(N G Y j ∩ N G Y k) by rw [card_singleton];exact both mj mk ej ek)
    have xy : x ≠ y := fun e => yn (by simp [e])
    obtain ⟨mx,ix⟩ := mem_filter.mp (mem_inter.mp hx).1
    obtain ⟨my,ky⟩ := mem_filter.mp (mem_inter.mp hy).2
    have jx := (mem_filter.mp (mem_inter.mp hx).2).2
    have jy := (mem_filter.mp (mem_inter.mp hy).1).2
    have oi := dout mi
    have oj := dout mj
    have ok := dout mk
    apply h.stop ix jx.symm jy ky.symm (cl _ mk _ mi ik.symm)
    simp;grind only
  have neq {i j x} (mi : i ∈ D) (mj : j ∈ D) (ij : i ≠ j) (mx : x ∈ Y)
      (ix : G.Adj i x) (jx : G.Adj j x) : False :=
    ij (h.unique4 cl dc (fun m => (dout m).2 mx) mi mj ix.symm jx.symm)
  let T := D.filter (fun i => 2 ≤ Six.d G Y i)
  have t : 2 < #T := by
    have c := card_filter_add_card_filter_not (s:=D) (fun i => 2 ≤ Six.d G Y i)
    by_contra! no
    change #T + _ = _ at c
    obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < #(D.filter (fun i => ¬ 2 ≤ Six.d G Y i)) by omega)
    obtain ⟨mi,di⟩ := mem_filter.mp hi
    obtain ⟨mj,dj⟩ := mem_filter.mp hj
    exact h.ext7 fy (by change #Y = 7;omega) (dout mi).2 (dout mj).2 ij (Nat.le_of_lt_succ (lt_of_not_ge di)) (Nat.le_of_lt_succ (lt_of_not_ge dj))
      (fun _ mx => neq mi mj ij mx)
  have touch {i} (hi : i ∈ T) : ∃ x ∈ Y, G.Adj i x := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(N G Y i) from Nat.lt_of_lt_of_le (by decide : 0 < 2) (mem_filter.mp hi).2)
    exact ⟨x,mem_filter.mp hx⟩
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp t
  obtain ⟨x,mx,ix⟩ := touch hi
  obtain ⟨y,my,jy⟩ := touch hj
  obtain ⟨z,mz,kz⟩ := touch hk
  have mi := (mem_filter.mp hi).1
  have mj := (mem_filter.mp hj).1
  have mk := (mem_filter.mp hk).1
  have xy : x ≠ y := fun e => neq mi mj ij mx ix (e.symm ▸ jy)
  have xz : x ≠ z := fun e => neq mi mk ik mx ix (e.symm ▸ kz)
  have yz : y ≠ z := fun e => neq mj mk jk my jy (e.symm ▸ kz)
  have lx := force mi mj mk ij ik jk mx my mz xy xz yz ix jy kz
  have ly := force mj mi mk ij.symm jk ik my mx mz xy.symm yz xz jy ix kz
  have lz := force mk mi mj ik.symm jk.symm ij mz mx my xz.symm yz.symm xy kz ix jy
  obtain ⟨w,hw,wn⟩ := exists_mem_notMem_of_card_lt_card
    (show #({x} : Finset V) < #(N G Y i) by rw [card_singleton];exact (mem_filter.mp hi).2)
  obtain ⟨mw,iw⟩ := mem_filter.mp hw
  have wx : w ≠ x := fun e => wn (by simp [e])
  have wy : w ≠ y := fun e => neq mi mj ij mw iw (e.symm ▸ jy)
  have wz : w ≠ z := fun e => neq mi mk ik mw iw (e.symm ▸ kz)
  have lw := force mi mj mk ij ik jk mw my mz wy wz yz iw jy kz
  have sz4 := card_le_card (show ({w,x,y,z} : Finset V) ⊆ L by simp [insert_subset_iff,lw,lx,ly,lz])
  simp [wx,wy,wz,xy,xz,yz] at sz4
  omega

def TriFree (G : SimpleGraph V) (S : Finset V) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj a c → G.Adj b c → False

def Thick (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  ∀ x ∈ S, 4 ≤ Six.d G S x

def Dense (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  5 ≤ #S ∧ 3 * #S ≤ edges G S + 5 ∧
  (#S = 10 → 26 ≤ edges G S ∨ ∃ x ∉ S, 2 ≤ Six.d G S x)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.fiveCap (h : Bad G) (sz : #S = 5) : edges G S ≤ 9 := by
  by_contra! more
  have cl : Complete G S := by
    intro a ma b mb ab
    by_contra no
    have cut := split_edges G (singleton_subset_iff.mpr ma)
    rw [sum_singleton] at cut
    have z : edges G {a} = 0 := by simpa [pairs] using bound_edges G {a}
    have size : #(S \ {a}) = 4 := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr ma),sz,card_singleton]
    have bound := bound_edges G (S \ {a})
    rw [size] at bound
    have deg : Six.d G (S \ {a}) a ≤ 3 := by
      have sb : N G (S \ {a}) a ⊆ (S \ {a}).erase b := by
        intro i mi
        obtain ⟨m,e⟩ := mem_filter.mp mi
        exact mem_erase.mpr ⟨fun eq => no (eq ▸ e),m⟩
      have t := card_le_card sb
      rw [card_erase_of_mem (by simp [mb,ab.symm] : b ∈ S \ {a}),size] at t
      exact t
    norm_num [pairs] at bound
    omega
  have := h.smallClique cl
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.core (h : Bad G) (many : 46 ≤ edges G univ) :
    ∃ S, Dense G S ∧ Thick G S ∧ (∀ T ⊆ S, #T < #S → Dense G T → False) := by
  classical
  let F := (univ : Finset V).powerset.filter (Dense G)
  have m : univ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), by
    have a : #(univ : Finset V) = 17 := by simp [V]
    unfold Dense;omega⟩
  obtain ⟨S,hs,best⟩ := exists_min_image F Finset.card ⟨_,m⟩
  have dd := (mem_filter.mp hs).2
  have mn : ∀ T ⊆ S, #T < #S → Dense G T → False := fun T _ lt d =>
    Nat.not_le.mpr lt (best T (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),d⟩))
  refine ⟨S,dd,?_,mn⟩
  obtain ⟨lo,hi,extra⟩ := dd
  have gt : 5 < #S := by
    by_contra! l
    have := h.fiveCap (show #S = 5 by omega)
    omega
  intro x mx
  by_contra! low
  have cut := split_edges G (singleton_subset_iff.mpr mx)
  rw [sum_singleton] at cut
  have z : edges G {x} = 0 := by simpa [pairs] using bound_edges G {x}
  have u : #(S \ {x}) = #S - 1 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr mx),card_singleton]
  have r := d_cut G S {x} x (singleton_subset_iff.mpr mx)
  apply mn _ sdiff_subset (by omega : #(S \ {x}) < #S)
  exact ⟨by omega,by omega,fun eq => or_iff_not_imp_left.mpr fun bad =>
    ⟨x,by simp,by omega⟩⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem nSub (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    N G S x ⊆ S := filter_subset ..
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem degreeBound (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    Six.d G S x ≤ #S := card_le_card (nSub G S x)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem TriFree.neigh (tf : TriFree G S) (ma : a ∈ S) : Free G (N G S a) := by
  intro i hi j hj
  obtain ⟨mi,ai⟩ := mem_filter.mp hi
  obtain ⟨mj,aj⟩ := mem_filter.mp hj
  exact tf _ ma _ mi _ mj ai aj
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem freeZero (fr : Free G A) : edges G A = 0 := by
  have q := hand G A
  have t : ∀ i ∈ A, Six.d G A i = 0 := by
    intro i hi
    unfold Six.d N
    simp [filter_eq_empty_iff.mpr (fr i hi)]
  rw [sum_eq_zero t] at q
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem countTo (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (fr : Free G A) (s : A ⊆ S) (mx : ∀ i ∈ S, Six.d G S i ≤ n)
    (eq : B = S \ A) :
    edges G S + edges G B ≤ #B * n := by
  subst B
  have t := split_edges G s
  rw [freeZero fr, sum_cross] at t
  have r : (∑ i ∈ S \ A, Six.d G S i) ≤ ∑ _ ∈ S \ A, n :=
    sum_le_sum fun _ mi => mx _ (mem_sdiff.mp mi).1
  simp only [d_cut G S A _ s,sum_add_distrib,hand,sum_const,smul_eq_mul] at r
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.highDegree (h : Bad G) (tf : TriFree G S) (dd : Dense G S)
    (th : Thick G S) :
    (11 ≤ #S ∧ ∃ a ∈ S, 6 ≤ Six.d G S a) ∨
    (∃ A B, #A = 5 ∧ #B = 5 ∧ Disjoint A B ∧ Free G A ∧ Free G B ∧
      (∀ i ∈ A, ∀ j ∈ B, G.Adj i j) ∧
      ∃ x ∉ A ∪ B, 2 ≤ Six.d G (A ∪ B) x) := by
  obtain ⟨lo,hi,extra⟩ := dd
  obtain ⟨a,ma,mx⟩ := exists_max_image S (Six.d G S) (card_pos.mp (by omega))
  let A := N G S a
  let B := S \ A
  have s := nSub G S a
  have fr := tf.neigh ma
  have w : #A = Six.d G S a := rfl
  have r : #A + #B = #S := by
    dsimp [B,A]
    rw [card_sdiff_of_subset s]
    have := card_le_card s
    omega
  have l := th a ma
  have t := countTo G B fr s mx rfl
  have sm : (∑ i ∈ S, Six.d G S i) ≤ ∑ _ ∈ S, Six.d G S a :=
    sum_le_sum mx
  rw [hand,sum_const,smul_eq_mul] at sm
  by_cases size : 11 ≤ #S
  · left
    refine ⟨size,a,ma,?_⟩
    by_contra! nb
    have := Nat.mul_le_mul_left #S (show Six.d G S a ≤ 5 by omega)
    omega
  have k : #S = 10 ∧ #A = 5 ∧ #B = 5 ∧ edges G S = 25 := by
    have bound : #A ≤ 10 := by omega
    rw [← w] at t
    interval_cases #A <;> omega
  obtain ⟨ss,asize,bsize,ec⟩ := k
  have full : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j := by
    have all : ∀ i ∈ S, Six.d G S i = 5 := by
      intro i mi
      by_contra ne
      have est : (∑ j ∈ S.erase i, Six.d G S j) ≤ ∑ _ ∈ S.erase i, 5 :=
        sum_le_sum fun _ m => (mx _ (mem_erase.mp m).2).trans (by omega)
      rw [sum_const,smul_eq_mul,card_erase_of_mem mi] at est
      have g := add_sum_erase S (Six.d G S) mi
      rw [hand] at g
      have := mx _ mi
      omega
    intro i mi j mj
    have sub : N G S i ⊆ B := by
      intro k mk
      obtain ⟨mk,ik⟩ := mem_filter.mp mk
      exact mem_sdiff.mpr ⟨mk,fun m => fr _ mi _ m ik⟩
    have ee := eq_of_subset_of_card_le sub (show #B ≤ Six.d G S i by rw [all i (s mi),bsize])
    exact (mem_filter.mp (ee.symm ▸ mj : j ∈ N G S i)).2
  have fb : Free G B := by
    obtain ⟨i,mi⟩ := card_pos.mp (show 0 < #A by omega)
    exact fun j mj k mk => tf _ (s mi) _ (mem_sdiff.mp mj).1 _ (mem_sdiff.mp mk).1
      (full _ mi _ mj) (full _ mi _ mk)
  right
  refine ⟨A,B,asize,bsize,disjoint_sdiff,fr,fb,full,?_⟩
  rw [show A ∪ B = S from union_sdiff_of_subset s]
  exact (extra ss).resolve_left (by omega)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.twoAnchors (h : Bad G) (sz : #A = 6) (fr : Free G A)
    (ha : ∀ i ∈ A, G.Adj a i) (hb : ∀ i ∈ A, G.Adj b i)
    (ab : a ≠ b) (na : ¬G.Adj a b) (y5 : 5 ≤ #(high G A 2)) (big : 4 ≤ #(high G A 3)) :
    False := by
  apply h.noRich ha fr sz _ y5 big
  intro i mi
  obtain ⟨j,mj⟩ := card_pos.mp (show 0 < #(A.erase i) by rw [card_erase_of_mem mi,sz];decide)
  obtain ⟨ji,mj⟩ := mem_erase.mp mj
  exact ⟨j,mj,b,fun e => (hb b e).ne rfl,ab,ji.symm,na,(hb i mi).symm,(hb j mj).symm⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.extra7 (h : Bad G) (fr : Free G A) (sz : #A = 7)
    (ss : 5 ≤ #B) (sb : Disjoint B A) :
    ∃ x ∈ B, 2 ≤ Six.d G A x := by
  by_contra! no
  have cl : Complete G B := by
    intro x hx y hy xy
    have xo := disjoint_left.mp sb hx
    have yo := disjoint_left.mp sb hy
    by_contra ne
    by_cases common : ∃ i ∈ A, G.Adj x i ∧ G.Adj y i
    · obtain ⟨i,mi,xi,yi⟩ := common
      have t : Strip G {x,i,y} 3 :=
        three (by simp : x ∈ ({x,i,y} : Finset V)) (by simp : i ∈ _) (by simp : y ∈ _)
          xi.ne yi.ne.symm xy ne
      have f : Free G (A.erase i) := fun _ m _ n => fr _ (mem_erase.mp m).2 _ (mem_erase.mp n).2
      have sep : Off G {x,i,y} (A.erase i) := by
        intro z mz j mj
        obtain ⟨ji,mj⟩ := mem_erase.mp mj
        have nx : ¬G.Adj x j := fun e => ji (card_le_one.mp
          (show #(N G A x) ≤ 1 from Nat.le_of_lt_succ (no x hx)) _ (mem_filter.mpr ⟨mj,e⟩)
          _ (mem_filter.mpr ⟨mi,xi⟩))
        have ny : ¬G.Adj y j := fun e => ji (card_le_one.mp
          (show #(N G A y) ≤ 1 from Nat.le_of_lt_succ (no y hy)) _ (mem_filter.mpr ⟨mj,e⟩)
          _ (mem_filter.mpr ⟨mi,yi⟩))
        have ni := fr _ mi _ mj
        simp only [mem_insert,mem_singleton] at mz
        grind only
      have q := h.cap (t.join f.strip sep)
      rw [card_erase_of_mem mi,sz] at q
      omega
    exact h.ext7 fr sz xo yo xy (Nat.le_of_lt_succ (no _ hx)) (Nat.le_of_lt_succ (no _ hy))
      (fun i mi xi yi => common ⟨i,mi,xi,yi⟩)
  have := h.smallClique cl
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.expand (h : Bad G) (fr : Free G A) (sz : #A = 6)
    (fy : Free G B) (bs : #B = 4) (full : ∀ y ∈ B, ∀ i ∈ A, G.Adj y i)
    (mz : z ∈ low G A 0) (touch : 2 ≤ Six.d G B z) : False := by
  let U := insert z A
  have za := (low_iff.mp mz).1
  have us : #U = 7 := by rw [card_insert_of_notMem za,sz]
  have fu : Free G U := by
    intro i mi j mj
    rcases mem_insert.mp mi with rfl|ri <;> rcases mem_insert.mp mj with rfl|rj
    · simp
    · exact nilN mz _ rj
    · exact fun e => nilN mz _ ri e.symm
    exact fr _ ri _ rj
  have q : #(univ \ (U ∪ B)) ≥ 5 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have := card_union_le U B
    omega
  obtain ⟨x,mx,dx⟩ := h.extra7 fu us q (disjoint_left.mpr fun _ m n =>
    (mem_sdiff.mp m).2 (mem_union_left _ n))
  obtain ⟨xu,xb⟩ := not_or.mp (mt mem_union.mpr (mem_sdiff.mp mx).2)
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < #(N G U x) from dx)
  obtain ⟨mi,xi⟩ := mem_filter.mp hi
  obtain ⟨mj,xj⟩ := mem_filter.mp hj
  obtain ⟨T,ijT,tu,ts⟩ := exists_subsuperset_card_eq
    (show ({i,j} : Finset V) ⊆ U by simp [insert_subset_iff,mi,mj])
    (by simp [ij] : #({i,j} : Finset V) ≤ 6) (by omega : 6 ≤ #U)
  have ft : Free G T := fun _ m _ n => fu _ (tu m) _ (tu n)
  obtain ⟨a,ma,b,mb,ab⟩ := one_lt_card.mp (show 1 < #(N G B z) from touch)
  have anch {a} (m : a ∈ N G B z) : ∀ i ∈ T, G.Adj a i := by
    obtain ⟨ma,za⟩ := mem_filter.mp m
    intro i mi
    rcases mem_insert.mp (tu mi) with rfl|n
    · exact za.symm
    exact full _ ma _ n
  have hi3 : B ⊆ high G T 3 := by
    intro y my
    have sub : T.erase z ⊆ N G T y := by
      intro w mw
      obtain ⟨wz,mt⟩ := mem_erase.mp mw
      exact mem_filter.mpr ⟨mt,full _ my _ ((mem_insert.mp (tu mt)).resolve_left wz)⟩
    have t : 3 ≤ #(N G T y) :=
      le_trans (by have := pred_card_le_card_erase (s:=T) (a:=z);omega) (card_le_card sub)
    refine high_iff.mpr ⟨?_,t⟩
    intro m
    obtain ⟨w,mw⟩ := card_pos.mp (show 0 < #(N G T y) by omega)
    exact ft _ m _ (mem_filter.mp mw).1 (mem_filter.mp mw).2
  have hi2 : insert x B ⊆ high G T 2 := by
    intro y my
    rcases mem_insert.mp my with rfl|m
    · exact high_iff.mpr ⟨fun e => xu (tu e),one_lt_card.mpr
        ⟨i,mem_filter.mpr ⟨ijT (by simp),xi⟩,j,mem_filter.mpr ⟨ijT (by simp),xj⟩,ij⟩⟩
    obtain ⟨o,d⟩ := high_iff.mp (hi3 m)
    exact high_iff.mpr ⟨o,by omega⟩
  apply h.twoAnchors ts ft (anch ma) (anch mb) ab (fy _ (mem_filter.mp ma).1 _ (mem_filter.mp mb).1)
  · have := card_le_card hi2
    rw [card_insert_of_notMem xb,bs] at this
    exact this
  exact le_trans bs.ge (card_le_card hi3)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.tfLarge (h : Bad G) (tf : TriFree G S) (th : Thick G S) (sz : 11 ≤ #S)
    (ma : a ∈ S) (large : 6 ≤ Six.d G S a) : False := by
  obtain ⟨A,sa,asize⟩ := exists_subset_card_eq (show 6 ≤ #(N G S a) from large)
  have sub : A ⊆ S := sa.trans (nSub G S a)
  have full : ∀ i ∈ A, G.Adj a i := fun _ m => (mem_filter.mp (sa m)).2
  have fr : Free G A := fun _ m _ n => tf.neigh ma _ (sa m) _ (sa n)
  let Z := S ∩ low G A 0
  let Y := S ∩ high G A 2
  have zl : #Z ≤ 2 := by
    by_contra! big
    obtain ⟨i,mi,j,mj,k,mk,ij,ik,jk⟩ := two_lt_card.mp big
    have zb : 3 ≤ #(low G A 0) := le_trans big (card_le_card inter_subset_right)
    have cl {x y} (u : x ∈ Z) (v : y ∈ Z) (ne : x ≠ y) :=
      h.cl0 fr asize (mem_inter.mp u).2 (mem_inter.mp v).2 ne zb
    exact tf _ (mem_inter.mp mi).1 _ (mem_inter.mp mj).1 _ (mem_inter.mp mk).1
      (cl mi mj ij) (cl mi mk ik) (cl mj mk jk)
  have da : Six.d G A a = 6 := by unfold Six.d N; rwa [filter_true_of_mem full]
  have nz {x} (mx : x ∈ S) (xo : x ∉ A) (nx : x ∉ Z) : ∃ i ∈ A, G.Adj x i := by
    have dx : Six.d G A x ≠ 0 := fun e => nx (mem_inter.mpr ⟨mx,low_iff.mpr ⟨xo,e⟩⟩)
    obtain ⟨i,mi⟩ := card_pos.mp (show 0 < #(N G A x) from Nat.pos_of_ne_zero dx)
    exact ⟨i,mem_filter.mp mi⟩
  have cut {x} (mx : x ∈ S) (xo : x ∉ A) (nx : x ∉ Z) : N G S x ⊆ N G A x ∪ Z := by
    obtain ⟨i,mi,xi⟩ := nz mx xo nx
    intro y my
    obtain ⟨my,xy⟩ := mem_filter.mp my
    by_cases m : y ∈ A
    · exact mem_union_left _ (mem_filter.mpr ⟨m,xy⟩)
    refine mem_union_right _ ?_
    by_contra no
    obtain ⟨j,mj,yj⟩ := nz my m no
    have xa : x ≠ a := fun e => tf _ ma _ my _ (sub mj) (e ▸ xy) (full _ mj) yj
    have ya : y ≠ a := fun e => tf _ ma _ mx _ (sub mi) (e ▸ xy.symm) (full _ mi) xi
    have eq := h.same full xo m xy xa ya mi mj xi yj
    exact tf _ mx _ my _ (sub mi) xy xi (eq.symm ▸ yj)
  have cover {x} (mx : x ∈ S) (xo : x ∉ A) (nx : x ∉ Z) : x ∈ Y := by
    have q := (th x mx).trans ((card_le_card (cut mx xo nx)).trans (card_union_le ..))
    exact mem_inter.mpr ⟨mx,high_iff.mpr ⟨xo,show 2 ≤ #(N G A x) by omega⟩⟩
  have iY {i} (mi : i ∈ A) : N G S i ⊆ Y := by
    intro x m
    obtain ⟨mx,ix⟩ := mem_filter.mp m
    exact cover mx (fun m => fr i mi x m ix) (fun m => nilN (mem_inter.mp m).2 i mi ix.symm)
  have rich : Rich G A a := by
    intro i mi
    obtain ⟨x,mx,xa⟩ := exists_mem_notMem_of_card_lt_card
      (show #({a} : Finset V) < #(N G S i) by rw [card_singleton];have := th i (sub mi);unfold Six.d at this;omega)
    obtain ⟨xo,dx⟩ := high_iff.mp (mem_inter.mp (iY mi mx)).2
    obtain ⟨j,mj,ji⟩ := exists_mem_notMem_of_card_lt_card
      (show #({i} : Finset V) < #(N G A x) by rw [card_singleton];exact dx)
    obtain ⟨ms,ix⟩ := mem_filter.mp mx
    obtain ⟨mj,xj⟩ := mem_filter.mp mj
    exact ⟨j,mj,x,xo,fun e => xa (by simp [e]),fun e => ji (by simp [e]),
      fun e => tf _ ma _ (sub mi) _ ms (full _ mi) e ix,ix,xj.symm⟩
  obtain ⟨fy,sep,short⟩ := h.blocks full asize rich
  have fy' : Free G Y := fun _ m _ n => fy _ (mem_inter.mp m).2 _ (mem_inter.mp n).2
  have xZ {x} (mx : x ∈ Y) : x ∉ Z := by
    intro m
    have := (low_iff.mp (mem_inter.mp m).2).2
    have := (high_iff.mp (mem_inter.mp mx).2).2
    omega
  by_cases big : 5 ≤ #Y
  · have g := big.trans (card_le_card (show Y ⊆ high G A 2 from inter_subset_right))
    obtain ⟨_,_,cl⟩ := h.outside fr asize fy sep short g
    have incl : Y ⊆ high G A 3 := by
      intro y my
      obtain ⟨sm,hy⟩ := mem_inter.mp my
      have yo := (high_iff.mp hy).1
      have one : #(N G Z y) ≤ 1 := by
        refine card_le_one.mpr ?_
        intro i mi j mj
        by_contra ne
        obtain ⟨mi,yi⟩ := mem_filter.mp mi
        obtain ⟨mj,yj⟩ := mem_filter.mp mj
        exact tf _ sm _ (mem_inter.mp mi).1 _ (mem_inter.mp mj).1 yi yj
          (cl _ (mem_union_left _ (mem_inter.mp mi).2) _ (mem_union_left _ (mem_inter.mp mj).2) ne)
      have incl : N G S y ⊆ N G A y ∪ N G Z y := by
        intro i mi
        exact (mem_union.mp (cut sm yo (xZ my) mi)).elim (mem_union_left _)
          (fun e => mem_union_right _ (mem_filter.mpr ⟨e,(mem_filter.mp mi).2⟩))
      have b := (th y sm).trans ((card_le_card incl).trans (card_union_le ..))
      exact high_iff.mpr ⟨yo,show 3 ≤ #(N G A y) by omega⟩
    exact h.noRich full fr asize rich g (le_trans (by omega : 4 ≤ #Y) (card_le_card incl))
  have all : ∀ y ∈ Y, ∀ i ∈ A, G.Adj y i := by
    intro y my i mi
    have eq := eq_of_subset_of_card_le (iY mi) (by
      have t : 4 ≤ #(N G S i) := th i (sub mi)
      omega)
    exact (mem_filter.mp (eq.symm ▸ my : y ∈ N G S i)).2.symm
  obtain ⟨i,mi⟩ := card_pos.mp (show 0 < #A by omega)
  have ys : #Y = 4 := by
    have := (th i (sub mi)).trans (card_le_card (iY mi))
    omega
  obtain ⟨z,mz,no⟩ := exists_mem_notMem_of_card_lt_card (show #(A ∪ Y) < #S by
    have := card_union_le A Y;omega)
  obtain ⟨za,zy⟩ := not_or.mp (mt mem_union.mpr no)
  have z0 : z ∈ Z := Classical.byContradiction fun e => zy (cover mz za e)
  have subz : N G S z ⊆ N G Y z ∪ Z := by
    intro x m
    obtain ⟨mx,zx⟩ := mem_filter.mp m
    by_cases u : x ∈ Z
    · exact mem_union_right _ u
    exact mem_union_left _ (mem_filter.mpr
      ⟨cover mx (fun e => nilN (mem_inter.mp z0).2 _ e zx) u,zx⟩)
  have := (th z mz).trans ((card_le_card subz).trans (card_union_le ..))
  exact h.expand fr asize fy' ys all (mem_inter.mp z0).2 (show 2 ≤ #(N G Y z) by omega)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.extend55 (h : Bad G) (sa : #A = 5) (sb : #B = 5) (dis : Disjoint A B)
    (fa : Free G A) (fb : Free G B) (full : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j)
    (xo : x ∉ A ∪ B) (dx : 2 ≤ Six.d G B x) : False := by
  obtain ⟨xa,xb⟩ := not_or.mp (mt mem_union.mpr xo)
  have size : #(insert x A) = 6 := by rw [card_insert_of_notMem xa,sa]
  obtain ⟨a,ma,b,mb,ab⟩ := one_lt_card.mp (show 1 < #(N G B x) from dx)
  obtain ⟨ma,ax⟩ := mem_filter.mp ma
  obtain ⟨mb,bx⟩ := mem_filter.mp mb
  have non : ∀ i ∈ A, ¬G.Adj x i := by
    intro i mi xi
    obtain ⟨j,mj⟩ := card_pos.mp (show 0 < #(A.erase i) by rw [card_erase_of_mem mi,sa];decide)
    obtain ⟨ji,mj⟩ := mem_erase.mp mj
    apply h.stop xi (full _ mi _ ma) (full _ mj _ ma).symm (full _ mj _ mb) bx.symm
    have ia := (full _ mi _ ma).ne
    have ib := (full _ mi _ mb).ne
    have ja := (full _ mj _ ma).ne
    have jb := (full _ mj _ mb).ne
    simp;grind only
  have f : Free G (insert x A) := by
    intro i mi j mj
    rcases mem_insert.mp mi with rfl|ri <;> rcases mem_insert.mp mj with rfl|rj
    · simp
    · exact non _ rj
    · exact fun e => non _ ri e.symm
    exact fa _ ri _ rj
  have anchor {y} (my : y ∈ B) (xy : G.Adj x y) : ∀ i ∈ insert x A, G.Adj y i := by
    intro i mi
    rcases mem_insert.mp mi with rfl|m
    · exact xy.symm
    exact (full _ m _ my).symm
  have hit (k : ℕ) (hk : k ≤ 5) : 5 ≤ #(high G (insert x A) k) := by
    apply le_trans sb.ge
    apply card_le_card
    intro y my
    refine high_iff.mpr ⟨?_,le_trans (hk.trans sa.ge) (card_le_card ?_)⟩
    · intro e; rcases mem_insert.mp e with rfl|mi
      · exact xb my
      exact disjoint_left.mp dis mi my
    exact fun i mi => mem_filter.mpr ⟨mem_insert_of_mem mi,(full i mi y my).symm⟩
  exact h.twoAnchors size f (anchor ma ax) (anchor mb bx) ab (fb _ ma _ mb)
    (hit 2 (by decide)) (le_trans (by decide : 4 ≤ 5) (hit 3 (by decide)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.tf (h : Bad G) (tf : TriFree G S) (dd : Dense G S) (th : Thick G S) : False := by
  rcases h.highDegree tf dd th with ⟨sz,a,ma,la⟩ | ⟨A,B,sa,sb,dis,fa,fb,full,x,xo,dx⟩
  · exact h.tfLarge tf th sz ma la
  rw [d_union G A B x dis] at dx
  by_cases l : 2 ≤ Six.d G B x
  · exact h.extend55 sa sb dis fa fb full xo l
  by_cases r : 2 ≤ Six.d G A x
  · rw [union_comm] at xo
    exact h.extend55 sb sa dis.symm fb fa (fun _ m _ n => (full _ n _ m).symm) xo r
  obtain ⟨a,ma⟩ := card_pos.mp (show 0 < #(N G A x) from show 0 < Six.d G A x by omega)
  obtain ⟨b,mb⟩ := card_pos.mp (show 0 < #(N G B x) from show 0 < Six.d G B x by omega)
  obtain ⟨ma,xa⟩ := mem_filter.mp ma
  obtain ⟨mb,xb⟩ := mem_filter.mp mb
  obtain ⟨i,mi⟩ := card_pos.mp (show 0 < #(A.erase a) by rw [card_erase_of_mem ma,sa];decide)
  obtain ⟨j,mj⟩ := card_pos.mp (show 0 < #(B.erase b) by rw [card_erase_of_mem mb,sb];decide)
  obtain ⟨ia,mi⟩ := mem_erase.mp mi
  obtain ⟨jb,mj⟩ := mem_erase.mp mj
  obtain ⟨ox,oy⟩ := not_or.mp (mt mem_union.mpr xo)
  have ab := (full _ ma _ mb).ne
  have aj := (full _ ma _ mj).ne
  have ib := (full _ mi _ mb).ne
  have ij := (full _ mi _ mj).ne
  apply h.stop xa (full _ ma _ mj) (full _ mi _ mj).symm (full _ mi _ mb) xb.symm
  simp;grind only

structure Hub (G : SimpleGraph V) (S D : Finset V) : Prop where
  sub : D ⊆ S
  unique : ∀ {x i j}, x ∈ S \ D → i ∈ D → j ∈ D → G.Adj i x → G.Adj j x → i = j
  via : ∀ {i j}, i ∈ D → j ∈ D → i ≠ j → ∃ k ∈ D, G.Adj i k ∧ G.Adj j k

def fan (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) (i : V) :=
  N G (S \ D) i

def zone (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) (i : V) :=
  (S \ D).filter (fun z => ∃ x ∈ fan G S D i, z = x ∨ G.Adj x z)

variable {i j k w : V}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem fanSub : fan G S D i ⊆ zone G S D i :=
  fun x m => mem_filter.mpr ⟨(mem_filter.mp m).1,x,m,Or.inl rfl⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Hub.size (r : Hub G S D) (th : Thick G S) (mi : i ∈ D)
    (q : Six.d G D i ≤ n) : 4 - n ≤ #(fan G S D i) := by
  have a := th i (r.sub mi)
  have b := d_cut G S D i r.sub
  change 4 - n ≤ Six.d G (S \ D) i
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Hub.off (r : Hub G S D) (h : Bad G) (mi : i ∈ D) (mj : j ∈ D) (ij : i ≠ j) :
    Off G (fan G S D i) (fan G S D j) := by
  obtain ⟨k,mk,ik,jk⟩ := r.via mi mj ij
  intro x mx y my
  obtain ⟨ox,ix⟩ := mem_filter.mp mx
  obtain ⟨oy,jy⟩ := mem_filter.mp my
  have ne : x ≠ y := fun e => ij (r.unique ox mi mj ix (e.symm ▸ jy))
  refine ⟨ne,?_⟩
  intro xy
  have nx := (mem_sdiff.mp ox).2
  have ny := (mem_sdiff.mp oy).2
  have ie := ik.ne
  have je := jk.ne
  apply h.stop ix xy jy.symm jk ik.symm
  simp;grind only
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Hub.apart (r : Hub G S D) (h : Bad G) (mi : i ∈ D) (mj : j ∈ D) (ij : i ≠ j) :
    Disjoint (zone G S D i) (fan G S D j) := by
  refine disjoint_left.mpr ?_
  intro z mz nz
  obtain ⟨x,mx,e⟩ := (mem_filter.mp mz).2
  exact e.elim (fun t => (r.off h mi mj ij _ mx _ nz).1 t.symm) (r.off h mi mj ij _ mx _ nz).2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Hub.split (r : Hub G S D) (h : Bad G) (mi : i ∈ D) (mj : j ∈ D)
    (ij : G.Adj i j) : Disjoint (zone G S D i) (zone G S D j) := by
  refine disjoint_left.mpr ?_
  intro z mz nz
  obtain ⟨x,mx,ex⟩ := (mem_filter.mp mz).2
  obtain ⟨y,my,ey⟩ := (mem_filter.mp nz).2
  have zx : z ≠ x := fun e => disjoint_left.mp (r.apart h mj mi ij.ne.symm) nz (e.symm ▸ mx)
  have zy : z ≠ y := fun e => disjoint_left.mp (r.apart h mi mj ij.ne) mz (e.symm ▸ my)
  have xy := (r.off h mi mj ij.ne _ mx _ my).1
  have ox := (mem_sdiff.mp (mem_filter.mp mx).1).2
  have oy := (mem_sdiff.mp (mem_filter.mp my).1).2
  have oz := (mem_sdiff.mp (mem_filter.mp mz).1).2
  have ne := ij.ne
  apply h.stop ij (mem_filter.mp my).2 (ey.resolve_left zy) (ex.resolve_left zx).symm
    (mem_filter.mp mx).2.symm
  simp;grind only
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Hub.large (r : Hub G S D) (th : Thick G S) (mi : i ∈ D) (mx : x ∈ fan G S D i) :
    4 ≤ #(insert x (N G (S \ D) x)) ∧ insert x (N G (S \ D) x) ⊆ zone G S D i := by
  obtain ⟨ox,ix⟩ := mem_filter.mp mx
  have q : #(N G D x) ≤ 1 := by
    apply card_le_one.mpr
    intro a ma b mb
    exact r.unique ox (mem_filter.mp ma).1 (mem_filter.mp mb).1 (mem_filter.mp ma).2.symm
      (mem_filter.mp mb).2.symm
  have size := th x (mem_sdiff.mp ox).1
  rw [d_cut G S D x r.sub] at size
  change Six.d G D x ≤ 1 at q
  constructor
  · rw [card_insert_of_notMem (by simp [N] : x ∉ N G (S \ D) x)]
    change 4 ≤ Six.d G (S \ D) x + 1
    omega
  intro z mz
  rcases mem_insert.mp mz with rfl|m
  · exact fanSub mx
  exact mem_filter.mpr ⟨(mem_filter.mp m).1,x,mx,Or.inr (mem_filter.mp m).2⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Hub.large4 (r : Hub G S D) (th : Thick G S) (mi : i ∈ D) (q : Six.d G D i ≤ 3) :
    4 ≤ #(zone G S D i) := by
  obtain ⟨x,mx⟩ := card_pos.mp (r.size th mi q)
  obtain ⟨a,b⟩ := r.large th mi mx
  exact a.trans (card_le_card b)

def Single (G : SimpleGraph V) (S : Finset V) :=
  ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∀ x ∈ S, ∀ y ∈ S,
    G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Hub.large5 (r : Hub G S D) (th : Thick G S) (mi : i ∈ D)
    (q : Six.d G D i ≤ 2) (one : Single G S) : 5 ≤ #(zone G S D i) := by
  obtain ⟨x,mx,y,my,xy⟩ := one_lt_card.mp (r.size th mi q)
  by_contra! no
  have f {w} (mw : w ∈ fan G S D i) : insert w (N G (S \ D) w) = zone G S D i := by
    obtain ⟨p,s⟩ := r.large th mi mw
    exact eq_of_subset_of_card_le s (by omega)
  have adj {w z} (mw : w ∈ fan G S D i) (mz : z ∈ zone G S D i) (wz : w ≠ z) :
      G.Adj w z := by
    rw [← f mw] at mz
    exact (mem_filter.mp ((mem_insert.mp mz).resolve_left wz.symm)).2
  have lb := (r.large th mi mx).1
  rw [f mx] at lb
  obtain ⟨z,mz,zn⟩ := exists_mem_notMem_of_card_lt_card
    (show #({x,y} : Finset V) < #(zone G S D i) by simp [xy];omega)
  simp only [mem_insert,mem_singleton,not_or] at zn
  obtain ⟨ms,zo⟩ := mem_sdiff.mp (mem_filter.mp mz).1
  have xs := (mem_sdiff.mp (mem_filter.mp mx).1).1
  have ys := (mem_sdiff.mp (mem_filter.mp my).1).1
  have id := one _ xs _ ys (adj mx (fanSub my) xy) _ (r.sub mi) _ ms
    (mem_filter.mp mx).2.symm (mem_filter.mp my).2.symm (adj mx mz (Ne.symm zn.1))
    (adj my mz (Ne.symm zn.2))
  exact zo (id ▸ mi)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Hub.count (r : Hub G S D) (h : Bad G) (mi : i ∈ D) (mj : j ∈ D) (mk : k ∈ D)
    (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (extra : U ⊆ S \ D) (di : Disjoint (zone G S D i) U)
    (dj : Disjoint (zone G S D j) U) (dk : Disjoint (zone G S D k) U) :
    #D + #(zone G S D i) + #(zone G S D j) + #(zone G S D k) + #U ≤ 17 := by
  have ds (i : V) : Disjoint D (zone G S D i) :=
    disjoint_left.mpr fun _ m n => (mem_sdiff.mp (mem_filter.mp n).1).2 m
  have du : Disjoint D U := disjoint_left.mpr fun _ m n => (mem_sdiff.mp (extra n)).2 m
  have e := card_le_univ (D ∪ zone G S D i ∪ zone G S D j ∪ zone G S D k ∪ U)
  rw [card_union_of_disjoint (by simp only [disjoint_union_left];exact ⟨⟨⟨du,di⟩,dj⟩,dk⟩),
      card_union_of_disjoint (by simp only [disjoint_union_left]
                                 exact ⟨⟨ds k,r.split h mi mk ik⟩,r.split h mj mk jk⟩),
      card_union_of_disjoint (disjoint_union_left.mpr ⟨ds j,r.split h mi mj ij⟩),
      card_union_of_disjoint (ds i),Fintype.card_fin] at e
  exact e
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem degreeLess (G : SimpleGraph V) [DecidableRel G.Adj] (mi : i ∈ D) :
    Six.d G D i ≤ #D - 1 := by
  rw [← card_erase_of_mem mi]
  apply card_le_card
  intro j mj
  exact mem_erase.mpr ⟨(mem_filter.mp mj).2.ne.symm,(mem_filter.mp mj).1⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.noQuad (h : Bad G) (th : Thick G S) (s : D ⊆ S) (sz : #D = 4)
    (cl : Complete G D) : False := by
  have r : Hub G S D := by
    refine ⟨s,fun mx mi mj e f => h.unique4 cl sz (mem_sdiff.mp mx).2 mi mj e.symm f.symm,?_⟩
    intro i j mi mj ij
    obtain ⟨k,mk,no⟩ := exists_mem_notMem_of_card_lt_card
      (show #({i,j} : Finset V) < #D by simp [ij,sz])
    simp only [mem_insert,mem_singleton,not_or] at no
    exact ⟨k,mk,cl _ mi _ mk (Ne.symm no.1),cl _ mj _ mk (Ne.symm no.2)⟩
  obtain ⟨i,mi,j,mj,k,mk,ij,ik,jk⟩ := two_lt_card.mp (show 2 < #D by omega)
  obtain ⟨w,mw,no⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i,j,k} : Finset V) < #D by simp [ij,ik,jk,sz])
  simp only [mem_insert,mem_singleton,not_or] at no
  have t := r.count h mi mj mk (cl _ mi _ mj ij) (cl _ mi _ mk ik) (cl _ mj _ mk jk)
    (show zone G S D w ⊆ S \ D from filter_subset ..)
    (r.split h mi mw (cl _ mi _ mw (Ne.symm no.1)))
    (r.split h mj mw (cl _ mj _ mw (Ne.symm no.2.1)))
    (r.split h mk mw (cl _ mk _ mw (Ne.symm no.2.2)))
  have b {x} (mx : x ∈ D) := r.large4 th mx ((degreeLess G mx).trans (by omega))
  have := b mi
  have := b mj
  have := b mk
  have := b mw
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.noSingle (h : Bad G) (th : Thick G S) (one : Single G S)
    (ma : a ∈ S) (mb : b ∈ S) (mc : c ∈ S) (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) :
    False := by
  let D : Finset V := {a,b,c}
  have sz : #D = 3 := by simp [D,ab.ne,ac.ne,bc.ne]
  have sub : D ⊆ S := by simp [D,insert_subset_iff,ma,mb,mc]
  have cl : Complete G D := by
    intro i mi j mj ij
    simp only [D,mem_insert,mem_singleton] at mi mj
    have := ab.symm
    have := ac.symm
    have := bc.symm
    grind only
  have r : Hub G S D := by
    have via : ∀ {i j}, i ∈ D → j ∈ D → i ≠ j → ∃ k ∈ D, G.Adj i k ∧ G.Adj j k := by
      intro i j mi mj ij
      obtain ⟨k,mk,no⟩ := exists_mem_notMem_of_card_lt_card
        (show #({i,j} : Finset V) < #D by simp [ij,sz])
      simp only [mem_insert,mem_singleton,not_or] at no
      exact ⟨k,mk,cl _ mi _ mk (Ne.symm no.1),cl _ mj _ mk (Ne.symm no.2)⟩
    refine ⟨sub,?_,via⟩
    intro x i j mx mi mj ix jx
    by_contra ij
    obtain ⟨k,mk,ik,jk⟩ := via mi mj ij
    have eq := one _ (sub mi) _ (sub mj) (cl _ mi _ mj ij) _ (mem_sdiff.mp mx).1 _ (sub mk) ix jx ik jk
    exact (mem_sdiff.mp mx).2 (eq.symm ▸ mk)
  have t := r.count h (by simp [D] : a ∈ D) (by simp [D] : b ∈ D) (by simp [D] : c ∈ D)
    ab ac bc (empty_subset _) (by simp) (by simp) (by simp)
  have bnd {x} (mx : x ∈ D) := r.large5 th mx ((degreeLess G mx).trans (by omega)) one
  have := bnd (show a ∈ D by simp [D])
  have := bnd (show b ∈ D by simp [D])
  have := bnd (show c ∈ D by simp [D])
  omega

structure Book (G : SimpleGraph V) (S D P : Finset V) (a b : V) : Prop where
  r : Hub G S D
  shape : D = insert a (insert b P)
  ab : G.Adj a b
  both : ∀ i ∈ P, G.Adj a i ∧ G.Adj b i
  fr : Free G P

variable {P : Finset V}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.book (h : Bad G) (th : Thick G S) (ma : a ∈ S) (mb : b ∈ S)
    (ab : G.Adj a b) (sz : 2 ≤ #(N G S a ∩ N G S b)) :
    Book G S (insert a (insert b (N G S a ∩ N G S b))) (N G S a ∩ N G S b) a b := by
  let P := N G S a ∩ N G S b
  let D := insert a (insert b P)
  have sub : P ⊆ S := fun _ m => (mem_filter.mp (mem_inter.mp m).1).1
  have both : ∀ i ∈ P, G.Adj a i ∧ G.Adj b i := fun _ m =>
    ⟨(mem_filter.mp (mem_inter.mp m).1).2,(mem_filter.mp (mem_inter.mp m).2).2⟩
  have fr : Free G P := by
    intro i mi j mj ij
    obtain ⟨ai,bi⟩ := both i mi
    obtain ⟨aj,bj⟩ := both j mj
    apply h.noQuad th (show ({a,b,i,j} : Finset V) ⊆ S by
      simp [insert_subset_iff,ma,mb,sub mi,sub mj])
      (by simp [ab.ne,ai.ne,bi.ne,aj.ne,bj.ne,ij.ne])
    intro x mx y my xy
    simp only [mem_insert,mem_singleton] at mx my
    have := ab.symm
    have := ai.symm
    have := aj.symm
    have := bi.symm
    have := bj.symm
    have := ij.symm
    grind only
  have ds : D ⊆ S := insert_subset ma (insert_subset mb sub)
  have an : a ∉ P := fun m => ((both a m).1.ne rfl)
  have bn : b ∉ P := fun m => ((both b m).2.ne rfl)
  have ma' : a ∈ D := mem_insert_self ..
  have mb' : b ∈ D := mem_insert_of_mem (mem_insert_self ..)
  have ps : P ⊆ D := fun _ m => mem_insert_of_mem (mem_insert_of_mem m)
  refine ⟨⟨ds,?_,?_⟩,rfl,ab,both,fr⟩
  · intro x i j mx mi mj ix jx
    obtain ⟨xm,xo⟩ := mem_sdiff.mp mx
    have xa : x ≠ a := fun e => xo (e.symm ▸ ma')
    have xb : x ≠ b := fun e => xo (e.symm ▸ mb')
    have xp : x ∉ P := fun m => xo (ps m)
    have no : G.Adj a x → G.Adj b x → False := fun ax bx =>
      xp (mem_inter.mpr ⟨mem_filter.mpr ⟨xm,ax⟩,mem_filter.mpr ⟨xm,bx⟩⟩)
    have same {i j} (mi : i ∈ P) (mj : j ∈ P) (ix : G.Adj i x) (jx : G.Adj j x) : i = j := by
      by_contra ne
      have e := ab.ne
      apply h.stop ix jx.symm (both j mj).1.symm ab (both i mi).2
      simp;grind only
    have side {i} (mi : i ∈ P) (ix : G.Adj i x) : ¬G.Adj a x ∧ ¬G.Adj b x := by
      obtain ⟨j,mj,ji⟩ := exists_mem_notMem_of_card_lt_card
        (show #({i} : Finset V) < #P by rw [card_singleton];exact sz)
      have ne : j ≠ i := fun e => ji (by simp [e])
      have e := ab.ne
      constructor
      · intro ax
        apply h.stop ax ix.symm (both i mi).2.symm (both j mj).2 (both j mj).1.symm
        simp;grind only
      intro bx
      apply h.stop bx ix.symm (both i mi).1.symm (both j mj).1 (both j mj).2.symm
      simp;grind only
    simp only [D,mem_insert] at mi mj
    rcases mi with rfl|rfl|u <;> rcases mj with rfl|rfl|v
    · rfl
    · exact (no ix jx).elim
    · exact ((side v jx).1 ix).elim
    · exact (no jx ix).elim
    · rfl
    · exact ((side v jx).2 ix).elim
    · exact ((side u ix).1 jx).elim
    · exact ((side u ix).2 jx).elim
    exact same u v ix jx
  intro i j mi mj ij
  obtain ⟨k,mk⟩ := card_pos.mp (show 0 < #P from Nat.lt_of_lt_of_le (by decide : 0 < 2) sz)
  simp only [D,mem_insert] at mi mj
  rcases mi with rfl|rfl|u <;> rcases mj with rfl|rfl|v
  · contradiction
  · exact ⟨k,ps mk,both k mk⟩
  · exact ⟨b,mb',ab,(both _ v).2.symm⟩
  · exact ⟨k,ps mk,(both k mk).2,(both k mk).1⟩
  · contradiction
  · exact ⟨a,ma',ab.symm,(both _ v).1.symm⟩
  · exact ⟨b,mb',(both _ u).2.symm,ab⟩
  · exact ⟨a,ma',(both _ u).1.symm,ab.symm⟩
  exact ⟨a,ma',(both _ u).1.symm,(both _ v).1.symm⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Book.flip (p : Book G S D P a b) : Book G S D P b a :=
  ⟨p.r,p.shape.trans (insert_comm ..),p.ab.symm,fun _ m => (p.both _ m).symm,p.fr⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Book.ma (p : Book G S D P a b) : a ∈ D := p.shape.symm ▸ mem_insert_self ..
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem Book.out (p : Book G S D P a b) : a ∉ P := fun m => (p.both _ m).1.ne rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem Book.inc (p : Book G S D P a b) : P ⊆ D := by
  rw [p.shape]
  exact fun _ m => mem_insert_of_mem (mem_insert_of_mem m)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem Book.card (p : Book G S D P a b) : #D = #P + 2 := by
  rw [p.shape,card_insert_of_notMem (by simp [p.ab.ne,p.out] : a ∉ insert b P),
    card_insert_of_notMem p.flip.out]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem Book.two (p : Book G S D P a b) (th : Thick G S) (mi : i ∈ P) :
    2 ≤ #(fan G S D i) := by
  apply p.r.size th (p.inc mi) (n:=2)
  have s : N G D i ⊆ {a,b} := by
    intro j m
    obtain ⟨mj,ij⟩ := mem_filter.mp m
    rw [p.shape] at mj
    simp only [mem_insert,mem_singleton] at mj ⊢
    exact mj.imp_right fun r => r.resolve_right fun e => p.fr _ mi _ e ij
  exact (card_le_card s).trans (by simp [p.ab.ne])
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Book.clear (p : Book G S D P a b) (mi : i ∈ P) :
    Off G (fan G S D i) {a,b} := by
  intro x mx y my
  obtain ⟨ox,ix⟩ := mem_filter.mp mx
  have my' : y ∈ D := (show ({a,b} : Finset V) ⊆ D by simp [insert_subset_iff,p.ma,p.flip.ma]) my
  refine ⟨fun e => (mem_sdiff.mp ox).2 (e.symm ▸ my'),?_⟩
  intro xy
  have eq := p.r.unique ox (p.inc mi) my' ix xy.symm
  have out : y ∉ P := by
    rcases mem_insert.mp my with t|t
    · exact t.symm ▸ p.out
    exact (mem_singleton.mp t).symm ▸ p.flip.out
  exact out (eq ▸ mi)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Book.addSize (p : Book G S D P a b) (h : Bad G) (th : Thick G S)
    (mi : i ∈ P) (mj : j ∈ P) (mk : k ∈ P) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (s : Strip G (fan G S D i) n) (t : Strip G U m) (oi : Off G (fan G S D i) U)
    (oj : Off G (fan G S D j) U) (ok : Off G (fan G S D k) U) : n + 2 + 2 + m ≤ 8 := by
  have r := p.r.off h (p.inc mi) (p.inc mj) ij
  have q := p.r.off h (p.inc mi) (p.inc mk) ik
  have z := p.r.off h (p.inc mj) (p.inc mk) jk
  have w := (pair (p.two th mk)).join t ok
  have v := (pair (p.two th mj)).join w (z.union oj)
  have := h.cap (s.join v (r.union (q.union oi)))
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Book.smallFan (p : Book G S D P a b) (h : Bad G) (th : Thick G S)
    (mi : i ∈ P) (mj : j ∈ P) (mk : k ∈ P) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    #(fan G S D i) ≤ 2 := by
  by_contra! big
  have cl : Complete G (fan G S D i) := by
    apply h.clique _ big
    intro st
    have := p.addSize h th mi mj mk ij ik jk st
      (Erdos556.Pentagon.two (by simp : a ∈ ({a,b} : Finset V)) (by simp) p.ab.ne)
      (p.clear mi) (p.clear mj) (p.clear mk)
    omega
  obtain ⟨x,mx,y,my,z,mz,xy,xz,yz⟩ := two_lt_card.mp big
  have fs : fan G S D i ⊆ S := fun _ m => (mem_sdiff.mp (mem_filter.mp m).1).1
  have ix := (mem_filter.mp mx).2
  have iy := (mem_filter.mp my).2
  have iz := (mem_filter.mp mz).2
  have sub : ({i,x,y,z} : Finset V) ⊆ S := by
    simp [insert_subset_iff,p.r.sub (p.inc mi),fs mx,fs my,fs mz]
  apply h.noQuad th sub (by simp [ix.ne,iy.ne,iz.ne,xy,xz,yz])
  intro u mu v mv uv
  have xy' := cl _ mx _ my xy
  have xz' := cl _ mx _ mz xz
  have yz' := cl _ my _ mz yz
  have := xy'.symm
  have := xz'.symm
  have := yz'.symm
  have := ix.symm
  have := iy.symm
  have := iz.symm
  simp only [mem_insert,mem_singleton] at mu mv
  grind only
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Book.only (p : Book G S D P a b) (h : Bad G) (th : Thick G S)
    (mi : i ∈ P) (mj : j ∈ P) (mk : k ∈ P) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (mw : w ∈ D) (wi : w ≠ i) (wj : w ≠ j) (wk : w ≠ k) : #(fan G S D w) = 0 := by
  by_contra! no
  obtain ⟨x,mx⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
  have xo := (mem_sdiff.mp (mem_filter.mp mx).1).2
  have xa : x ≠ a := fun e => xo (e.symm ▸ p.ma)
  have xb : x ≠ b := fun e => xo (e.symm ▸ p.flip.ma)
  have strip : Strip G ({a,b} ∪ {x}) 3 := by
    by_cases e : G.Adj x a
    · exact three (by simp : x ∈ (({a,b} : Finset V) ∪ {x})) (by simp) (by simp)
        xa p.ab.ne xb (fun f => p.ab.ne
          (p.r.unique (mem_filter.mp mx).1 p.ma p.flip.ma e.symm f.symm))
    exact three (by simp : x ∈ (({a,b} : Finset V) ∪ {x})) (by simp) (by simp)
      xb p.ab.ne.symm xa e
  have off {u} (mu : u ∈ P) (wu : w ≠ u) : Off G (fan G S D u) ({a,b} ∪ {x}) := by
    apply (p.clear mu).union
    intro y my z mz
    obtain rfl := mem_singleton.mp mz
    exact p.r.off h (p.inc mu) mw wu.symm _ my _ mx
  have := p.addSize h th mi mj mk ij ik jk (pair (p.two th mi)) strip
    (off mi wi) (off mj wj) (off mk wk)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Book.reduce (p : Book G S D P a b) (h : Bad G) (th : Thick G S)
    (dd : Dense G S) (mi : i ∈ P) (mj : j ∈ P) (mk : k ∈ P)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    #(S \ D) < #S ∧ Dense G (S \ D) := by
  have only {w} := p.only (w:=w) h th mi mj mk ij ik jk
  have three : P = {i,j,k} := by
    refine Subset.antisymm ?_ (by simp [insert_subset_iff,mi,mj,mk])
    intro x mx
    by_contra m
    simp only [mem_insert,mem_singleton,not_or] at m
    have sz := only (p.inc mx) m.1 m.2.1 m.2.2
    have := p.two th mx
    omega
  have ps : #P = 3 := by simp [three,ij,ik,jk]
  have ds := p.card
  have rem := card_sdiff_of_subset p.r.sub
  have q : 6 ≤ #(S \ D) := by
    have incl {x} : fan G S D x ⊆ S \ D := filter_subset ..
    have sep {x y} (mx : x ∈ P) (my : y ∈ P) (xy : x ≠ y) :
        Disjoint (fan G S D x) (fan G S D y) :=
      (p.r.apart h (p.inc mx) (p.inc my) xy).mono_left fanSub
    have t := card_le_card (show fan G S D i ∪ fan G S D j ∪ fan G S D k ⊆ S \ D from
      union_subset (union_subset incl incl) incl)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨sep mi mk ik,sep mj mk jk⟩),
      card_union_of_disjoint (sep mi mj ij)] at t
    have := p.two th mi
    have := p.two th mj
    have := p.two th mk
    omega
  have sm : edges G D ≤ 7 := by
    have r := split_edges G p.inc
    have eq : D \ P = {a,b} := by
      ext y
      simp only [p.shape,mem_sdiff,mem_insert,mem_singleton]
      have := p.out
      have := p.flip.out
      grind only
    rw [eq,freeZero p.fr] at r
    have t := cross_bound G P {a,b}
    have e := bound_edges G {a,b}
    simp [pairs,p.ab.ne,ps] at e t
    omega
  have c : (∑ x ∈ D, Six.d G (S \ D) x) ≤ 6 := by
    have za : Six.d G (S \ D) a = 0 := only p.ma (p.both i mi).1.ne (p.both j mj).1.ne (p.both k mk).1.ne
    have zb : Six.d G (S \ D) b = 0 := only p.flip.ma (p.both i mi).2.ne (p.both j mj).2.ne (p.both k mk).2.ne
    have l : ∀ x ∈ P, Six.d G (S \ D) x ≤ 2 := by
      intro x mx
      rw [three] at mx
      simp only [mem_insert,mem_singleton] at mx
      rcases mx with rfl|rfl|rfl
      · exact p.smallFan h th mi mj mk ij ik jk
      · exact p.smallFan h th mj mi mk ij.symm jk ik
      exact p.smallFan h th mk mi mj ik.symm jk.symm ij
    have t : (∑ x ∈ P, Six.d G (S \ D) x) ≤ ∑ _ ∈ P, 2 := sum_le_sum l
    rw [sum_const,smul_eq_mul,ps] at t
    conv_lhs => arg 1; rw [p.shape]
    rw [sum_insert (by simp [p.ab.ne,p.out] : a ∉ insert b P),sum_insert p.flip.out,za,zb]
    omega
  have t := split_edges G p.r.sub
  have := dd.2.1
  exact ⟨by omega,by omega,by omega,fun _ => Or.inl (by omega)⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.impossible (h : Bad G) (many : 46 ≤ edges G univ) : False := by
  obtain ⟨S,dd,th,mn⟩ := h.core many
  by_cases tf : TriFree G S
  · exact h.tf tf dd th
  unfold TriFree at tf
  push Not at tf
  obtain ⟨u,mu,v,mv,w,mw,uv,uw,vw⟩ := tf
  by_cases one : Single G S
  · exact h.noSingle th one mu mv mw uv uw vw.1
  unfold Single at one
  push Not at one
  obtain ⟨a,ma,b,mb,ab,i,mi,j,mj,ai,bi,aj,bj,ij⟩ := one
  let P := N G S a ∩ N G S b
  let D := insert a (insert b P)
  have pi : i ∈ P := mem_inter.mpr ⟨mem_filter.mpr ⟨mi,ai⟩,mem_filter.mpr ⟨mi,bi⟩⟩
  have pj : j ∈ P := mem_inter.mpr ⟨mem_filter.mpr ⟨mj,aj⟩,mem_filter.mpr ⟨mj,bj⟩⟩
  have p : Book G S D P a b := h.book th ma mb ab (one_lt_card.mpr ⟨i,pi,j,pj,ij⟩)
  by_cases big : 2 < #P
  · obtain ⟨k,mk,n⟩ := exists_mem_notMem_of_card_lt_card
      (show #({i,j} : Finset V) < #P by simp [ij];exact big)
    simp only [mem_insert,mem_singleton,not_or] at n
    obtain ⟨lt,d⟩ := p.reduce h th dd pi pj mk ij (Ne.symm n.1) (Ne.symm n.2)
    exact mn _ sdiff_subset lt d
  have cnt := p.r.count h p.ma p.flip.ma (p.inc pi) ab ai bi
    (show fan G S D j ⊆ S \ D from filter_subset ..)
    (p.r.apart h p.ma (p.inc pj) aj.ne) (p.r.apart h p.flip.ma (p.inc pj) bj.ne)
    (p.r.apart h (p.inc pi) (p.inc pj) ij)
  have ds := p.card
  have low : 1 < #P := one_lt_card.mpr ⟨i,pi,j,pj,ij⟩
  have q {x} (m : x ∈ D) := p.r.large4 th m ((degreeLess G m).trans (by omega))
  have := q p.ma
  have := q p.flip.ma
  have := q (p.inc pi)
  have := p.two th pj
  omega

end Erdos556.Pentagon
end
namespace Erdos556.FiveDisjoint

abbrev I := Fin 9
abbrev Edge := I → I → Bool

def legalPair (x y : I) : Prop :=
  (x.val + 1) % 9 ≠ y.val ∧ (y.val + 1) % 9 ≠ x.val

def valid (a b c d f : I) : Prop :=
  [a,b,c,d,f].Nodup ∧ legalPair a b ∧ legalPair b c ∧
    legalPair c d ∧ legalPair d f ∧ legalPair f a

instance (x y : I) : Decidable (legalPair x y) := by
  unfold legalPair
  infer_instance

instance (a b c d f : I) : Decidable (valid a b c d f) := by
  unfold valid
  infer_instance

private def Win (e : Edge) : Prop :=
  ∃ a b c d f, valid a b c d f ∧ e a b = e b c ∧
    e a b = e c d ∧ e a b = e d f ∧ e a b = e f a


def Chord : Prop :=
  ∀ e : Fin 9 → Fin 9 → Bool, (∀ i j, e i j = e j i) →
    ∃ a b c d f : Fin 9,
      let ok := fun x y : Fin 9 => (x.val+1)%9 ≠ y.val ∧ (y.val+1)%9 ≠ x.val
      ([a,b,c,d,f].Nodup ∧ ok a b ∧ ok b c ∧ ok c d ∧ ok d f ∧ ok f a) ∧
      e a b = e b c ∧ e a b = e c d ∧ e a b = e d f ∧ e a b = e f a

theorem boolCycle [Fact Chord] (e : Edge) (s : ∀ i j, e i j = e j i) : Win e :=
  (Fact.out : Chord) e s
end Erdos556.FiveDisjoint

section
variable [chordFact : Fact Erdos556.FiveDisjoint.Chord]
include chordFact

-- FiveSide
section
namespace Erdos556.Five
def bit (r x : Color) : Bool := decide (x.val = (r.val + 1) % 3)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bit_inj : ∀ (r x y : Color), x ≠ r → y ≠ r → bit r x = bit r y → x = y := by
  decide

abbrev I := FiveDisjoint.I
abbrev Edge := FiveDisjoint.Edge
abbrev valid := FiveDisjoint.valid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem boolCycle (e : Edge) (s : ∀ x y, e x y = e y x) :
    ∃ a b c d f, valid a b c d f ∧ e a b = e b c ∧ e a b = e c d ∧
      e a b = e d f ∧ e a b = e f a :=
  FiveDisjoint.boolCycle e s

end Erdos556.Five
end

-- FiveFinish
section
namespace Erdos556.FiveFinish

open FiveDisjoint
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem lift {m : Nat} (c : Coloring m) (r : Color) (f : I → Vertex m)
    (inj : ∀ x y, f x = f y → x = y)
    (avoid : ∀ x y, x ≠ y → legalPair x y → c.color (f x) (f y) ≠ r)
    (a b u v w : I) (ok : valid a b u v w)
    (bu : Five.bit r (c.color (f a) (f b)) = Five.bit r (c.color (f b) (f u)))
    (uv : Five.bit r (c.color (f a) (f b)) = Five.bit r (c.color (f u) (f v)))
    (vw : Five.bit r (c.color (f a) (f b)) = Five.bit r (c.color (f v) (f w)))
    (wa : Five.bit r (c.color (f a) (f b)) = Five.bit r (c.color (f w) (f a))) :
    HasMonoCycle c 5 := by
  obtain ⟨nd,p,q,s,t,z⟩ := ok
  have sep := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp nd)
  let g : Fin 5 → I := [a,b,u,v,w].get
  have gi : ∀ i j, g i = g j → i = j := by
    intro i j h
    rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
    · exact False.elim (sep _ _ i.isLt j.isLt lt h)
    · exact Fin.ext eq
    · exact False.elim (sep _ _ j.isLt i.isLt gt h.symm)
  have na := avoid a b (sep 0 1 (by simp) (by simp) (by decide)) p
  have nb := avoid b u (sep 1 2 (by simp) (by simp) (by decide)) q
  have nu := avoid u v (sep 2 3 (by simp) (by simp) (by decide)) s
  have nv := avoid v w (sep 3 4 (by simp) (by simp) (by decide)) t
  have nw := avoid w a (Ne.symm (sep 0 4 (by simp) (by simp) (by decide))) z
  refine ⟨fun i => f (g i), c.color (f a) (f b), fun i j h => gi i j (inj _ _ h), ?_⟩
  intro i
  have cases5 : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases cases5 i with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (Five.bit_inj r _ _ na nb bu).symm
  · exact (Five.bit_inj r _ _ na nu uv).symm
  · exact (Five.bit_inj r _ _ na nv vw).symm
  · exact (Five.bit_inj r _ _ na nw wa).symm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ring {m : Nat} (c : Coloring m) (r : Color) (f : I → Vertex m)
    (inj : ∀ x y, f x = f y → x = y)
    (avoid : ∀ x y, x ≠ y → legalPair x y → c.color (f x) (f y) ≠ r) :
    HasMonoCycle c 5 := by
  let e : Edge := fun i j => Five.bit r (c.color (f i) (f j))
  have sym : ∀ i j, e i j = e j i :=
    fun i j => congrArg (Five.bit r) (c.symm (f i) (f j))
  obtain ⟨a,b,u,v,w,ok,bu,uv,vw,wa⟩ := boolCycle e sym
  exact lift c r f inj avoid a b u v w ok bu uv vw wa

end Erdos556.FiveFinish
end

namespace Erdos556.Pentagon
open Finset SimpleGraph Levels
private theorem allEdges {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] : Levels.edges G univ = #G.edgeFinset := by
  have eq : (∑ x, Six.d G univ x) = ∑ x, G.degree x := by
    apply sum_congr rfl
    intro x _
    rw [← card_neighborFinset_eq_degree]
    unfold Six.d Six.N
    congr 1
    ext y
    simp
  rw [Levels.hand, sum_degrees_eq_twice_card_edges] at eq
  omega

theorem ramsey5 : RamseyCycle 5 17 := by
  intro c
  by_contra avoid
  obtain ⟨r,hr⟩ := exists_colour_above (B:=45) c (by decide)
  let G := c.colourGraph r
  have h : Bad G := by
    constructor
    · intro a b d e g ab bd de eg ga nd
      let f : Fin 5 → Vertex 17 := [a,b,d,e,g].get
      apply avoid
      refine ⟨f,r,fun _ _ e => nd.get_inj_iff.mp e,?_⟩
      simp only [Fin.forall_fin_succ]
      exact ⟨ab.2,bd.2,de.2,eg.2,ga.2,fun i => Fin.elim0 i⟩
    intro A n strip
    obtain ⟨l,nd,len,_,no⟩ := strip
    by_contra! big
    let pos : Fin 9 → Fin l.length := fun i => ⟨i.val,by omega⟩
    let f : Fin 9 → Vertex 17 := fun i => l.get (pos i)
    have fi : ∀ i j, f i = f j → i = j :=
      by
        intro i j e
        have u : pos i = pos j := nd.get_inj_iff.mp e
        exact Fin.ext (show (pos i).val = (pos j).val from congrArg Fin.val u)
    apply avoid
    apply FiveFinish.ring c r f fi
    intro i j ne ok eq
    have e : G.Adj (f i) (f j) := ⟨fun q => ne (fi i j q),eq⟩
    unfold FiveDisjoint.legalPair at ok
    have diff : i.val ≠ j.val := fun q => ne (Fin.ext q)
    rcases show i.val+1 < j.val ∨ j.val+1 < i.val by omega with lt | gt
    · exact no i.val j.val (pos i).isLt (pos j).isLt lt e
    exact no j.val i.val (pos j).isLt (pos i).isLt gt e.symm
  apply h.impossible
  rw [allEdges]
  exact hr
end Erdos556.Pentagon
end

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R3.H2 := by
  intro chord c sy
  letI : Fact Erdos556.FiveDisjoint.Chord := ⟨chord⟩
  obtain ⟨f,k,hf,e⟩ := Erdos556.Pentagon.ramsey5 ⟨c,sy⟩
  exact ⟨f,k,fun {_ _} h => hf _ _ h,e⟩
