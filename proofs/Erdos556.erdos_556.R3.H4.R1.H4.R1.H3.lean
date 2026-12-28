import OMAReductions.R_Erdos556_erdos_556_R3_H4_R1_H4_R1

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
theorem Coloring.symmetric {m : Nat} (c : Coloring m) (x y : Vertex m) :
    c.color x y = c.color y x :=
  c.symm x y
variable {n : Nat}
theorem next_val_of_lt {i : Fin n} (h : i.val + 1 < n) :
    (next i).val = i.val + 1 :=
  Nat.mod_eq_of_lt h
theorem next_val_of_last {i : Fin n} (h : i.val + 1 = n) :
    (next i).val = 0 := by
  change (i.val + 1) % n = 0
  rw [h, Nat.mod_self]
theorem next_ne_self (hn : 2 ≤ n) (i : Fin n) : next i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  by_cases hi : i.val + 1 < n
  · rw [next_val_of_lt hi] at he
    omega
  · have hl : i.val + 1 = n := by omega
    rw [next_val_of_last hl] at he
    omega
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
theorem next_eq_add_one (hn : 2 ≤ n) [NeZero n] (i : Fin n) : next i = i + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n from hn)]
  rfl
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

-- PPDCExist
section
namespace Erdos556.PPDC.Dual
open Finset
variable {V : Type}
structure Price (V : Type) where
  b : V → ℤ
  e : V → V → ℤ
  symm : ∀ u v, e u v = e v u
variable (P : Price V)
def term (f : V → ℤ) (o : Option V) : ℤ := o.elim 0 f
def links (e : V → V → ℤ) : List V → ℤ
  | [] => 0
  | x :: l => term (e x) l.head? + links e l
def value (p : List V) : ℤ :=
  term P.b p.head? + links P.e p + term P.b p.getLast?
def wing (v : V) (p : List V) : ℤ :=
  term (P.e v) p.head? + links P.e p + P.b (p.getLast?.getD v)
lemma links_snoc (l : List V) (v : V) :
    links P.e (l ++ [v]) = links P.e l + term (P.e v) l.getLast? := by
  induction l with
  | nil => simp [links, term]
  | cons a l ih =>
    cases l with
    | nil => simp [links, term, P.symm a v]
    | cons b l =>
      rw [List.cons_append, links, ih, links.eq_2 P.e a (b :: l)]
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]; omega
lemma links_reverse (l : List V) : links P.e l.reverse = links P.e l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, links_snoc, ih, List.getLast?_reverse, links, add_comm]
lemma links_split (a b : List V) (v : V) :
    links P.e (a ++ v :: b) = links P.e a + term (P.e v) a.getLast? + links P.e (v :: b) := by
  induction a with
  | nil => simp [links, term]
  | cons x a ih =>
    cases a with
    | nil => simp [links, term, P.symm x v]
    | cons y a =>
      rw [List.cons_append, links, ih, links.eq_2 P.e x (y :: a)]
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]; omega
lemma split_value (a b : List V) (v : V) :
    value P (a.reverse ++ v :: b) = wing P v a + wing P v b := by
  unfold value wing
  rw [links_split, links_reverse, List.getLast?_reverse, links.eq_2 P.e v b]
  have h : term P.b (a.reverse ++ v :: b).head? = P.b (a.getLast?.getD v) := by
    rw [List.head?_append, List.head?_reverse]; cases a.getLast? <;> rfl
  have k : term P.b (a.reverse ++ v :: b).getLast? = P.b (b.getLast?.getD v) := by
    simp [List.getLast?_append, List.getLast?_cons, term]
  rw [h,k]; omega
lemma value_reverse (l : List V) : value P l.reverse = value P l := by
  unfold value
  rw [links_reverse, List.head?_reverse, List.getLast?_reverse]; omega
variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
def gain (v x : V) : ℤ := if G.Adj v x then max 0 (P.b v + P.e v x - P.b x) else 0
def shift (v : V) : Price V where
  b x := 2 * P.b x + gain P G v x
  e x y := 2 * P.e x y - (if x = v then gain P G v y else 0) -
    (if y = v then gain P G v x else 0)
  symm x y := by rw [P.symm x y]; omega
lemma links_shift (v : V) {p : List V} (h : v ∉ p) :
    links (shift P G v).e p = 2 * links P.e p := by
  induction p with
  | nil => simp [links]
  | cons a p ih =>
    simp only [List.mem_cons, not_or] at h
    rw [links, links, ih h.2]
    cases p with
    | nil => simp [term]
    | cons b p =>
      have ha : a ≠ v := Ne.symm h.1
      have hb : b ≠ v := fun t => h.2 (by simp [t])
      simp only [List.head?_cons, term, Option.elim_some, shift, if_neg ha, if_neg hb]
      omega
lemma wing_shift (v : V) (a : List V) (h : v ∉ a) (c : (v :: a).IsChain G.Adj) :
    ∃ z : List V, z.Perm a ∧ (v :: z).IsChain G.Adj ∧
      wing (shift P G v) v a ≤ 2 * wing P v z := by
  cases a with
  | nil =>
    refine ⟨[], .refl _, c, ?_⟩
    simp [wing, shift, gain, links, term]
  | cons x l =>
    let y := (l.getLast?).getD x
    have hx : x ≠ v := fun e => h (by simp [e])
    have eq : wing (shift P G v) v (x :: l) =
        2 * wing P v (x :: l) + gain P G v y - gain P G v x := by
      unfold wing
      rw [links_shift P G v h]
      simp only [List.head?_cons, List.getLast?_cons, Option.getD_some, term, Option.elim_some,
        shift, if_neg hx]
      dsimp [y]; omega
    by_cases d : gain P G v y ≤ gain P G v x
    · exact ⟨x :: l, .refl _, c, by omega⟩
    have hp : G.Adj v y := by
      by_contra hh
      simp only [gain, if_neg hh, if_pos c.rel] at d
      omega
    have e : wing P v (x :: l).reverse =
        wing P v (x :: l) + (P.b v + P.e v y - P.b y) - (P.b v + P.e v x - P.b x) := by
      unfold wing
      rw [links_reverse, List.getLast?_reverse, List.head?_reverse]
      simp only [List.getLast?_cons, List.head?_cons, Option.getD_some, term, Option.elim_some]
      dsimp [y]; omega
    refine ⟨(x :: l).reverse, List.reverse_perm _, ?_, ?_⟩
    · apply List.IsChain.cons
      · rw [List.isChain_reverse]
        exact List.IsChain.imp (fun {_ _} h' => h'.symm) (List.isChain_cons_cons.mp c).2
      · simpa [List.head?_reverse, List.getLast?_cons, y] using hp
    · simp only [gain, if_pos hp, if_pos c.rel] at d eq
      omega
def capped (L : ℤ) := ∀ p : List V, p.Nodup → p.IsChain G.Adj → value P p ≤ L
omit [DecidableRel G.Adj] [DecidableEq V] in
lemma split_chain (a b : List V) (v : V) :
    (a.reverse ++ v :: b).IsChain G.Adj ↔
      (v :: a).IsChain G.Adj ∧ (v :: b).IsChain G.Adj := by
  rw [List.isChain_append, List.isChain_reverse, List.getLast?_reverse, List.head?_cons]
  constructor
  · rintro ⟨ha,hb,e⟩
    refine ⟨List.IsChain.cons (ha.imp (fun {_ _} k => k.symm)) ?_,hb⟩
    exact fun y hy => (e y hy v rfl).symm
  · rintro ⟨ha,hb⟩
    refine ⟨List.IsChain.imp (fun {_ _} k => k.symm)
      (show a.IsChain G.Adj from ha.tail), hb, ?_⟩
    intro x hx y hy
    change some v = some y at hy
    obtain rfl := Option.some.inj hy
    cases a with
    | nil => contradiction
    | cons z l =>
      change some z = some x at hx
      obtain rfl := Option.some.inj hx
      exact ha.rel.symm
omit [DecidableEq V] in
lemma first_gain (v : V) {L : ℤ} (hb : capped P G L) (l : List V)
    (nd : l.Nodup) (hc : l.IsChain G.Adj) (hf : v ∉ l) :
    value P l + term (gain P G v) l.head? ≤ L := by
  have old := hb l nd hc
  cases l with
  | nil => simpa [term] using old
  | cons x xs =>
    by_cases adj : G.Adj v x
    · have he := hb (v :: x :: xs) (List.nodup_cons.mpr ⟨hf,nd⟩)
        (List.isChain_cons_cons.mpr ⟨adj,hc⟩)
      unfold value at he old ⊢
      rw [links] at he
      simp only [List.head?_cons, List.getLast?_cons_cons, term, Option.elim_some, gain,
        if_pos adj] at he old ⊢
      omega
    · simpa [gain, term, adj] using old
lemma cap_shift (v : V) {L : ℤ} (hb : capped P G L) :
    capped (shift P G v) G (2 * L) := by
  intro p nd hc
  by_cases hv : v ∈ p
  · obtain ⟨a,b,rfl⟩ := List.append_of_mem hv
    rw [← List.reverse_reverse a] at nd hc ⊢
    have ha := (List.nodup_append.mp nd).2.2
    have h1 : v ∉ a.reverse := fun h => ha v (by simpa using h) v (by simp) rfl
    have h2 : v ∉ b := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    obtain ⟨c,d⟩ := (split_chain G a.reverse b v).mp hc
    obtain ⟨x,hx,cx,ex⟩ := wing_shift P G v a.reverse h1 c
    obtain ⟨y,hy,cy,ey⟩ := wing_shift P G v b h2 d
    have perm : (x.reverse ++ v :: y).Perm (a.reverse.reverse ++ v :: b) :=
      ((List.reverse_perm x).trans (hx.trans (List.reverse_perm a.reverse).symm)).append (hy.cons v)
    have h := hb _ (perm.nodup_iff.mpr nd) ((split_chain G x y v).mpr ⟨cx,cy⟩)
    rw [split_value] at h ⊢
    omega
  · have first := first_gain P G v hb p nd hc hv
    have last := first_gain P G v hb p.reverse (List.nodup_reverse.mpr nd)
      (List.isChain_reverse.mpr (hc.imp (fun {_ _} k => k.symm)))
      (by simpa using hv)
    rw [value_reverse, List.head?_reverse] at last
    have mult (o : Option V) : term (shift P G v).b o =
        2 * term P.b o + term (gain P G v) o := by
      cases o <;> simp [term,shift]
    unfold value at first last ⊢
    rw [mult,mult,links_shift P G v hv]
    omega
lemma edge_drop {v w : V} (h : G.Adj v w) :
    (shift (shift P G v) G w).e v w ≤ 0 := by
  have e := P.symm v w
  have hv := h.ne
  have hw := hv.symm
  simp only [shift, gain, if_pos h, if_pos h.symm, if_neg hv, if_neg hw,
    G.loopless.irrefl, ↓reduceIte]
  omega
variable [Fintype V]
def score : ℤ := (∑ x, 2 * P.b x) + ∑ x, ∑ y, if G.Adj x y then P.e x y else 0
lemma score_shift (v : V) : score (shift P G v) G = 2 * score P G := by
  have id (x y : V) : (if G.Adj x y then (shift P G v).e x y else 0) =
      2 * (if G.Adj x y then P.e x y else 0) -
        (if x = v then gain P G v y else 0) -
        (if y = v then gain P G v x else 0) := by
    by_cases h : G.Adj x y
    · simp [shift,h]
    by_cases a : x = v
    · subst x; simp [gain,h]
    by_cases b : y = v
    · subst y
      have hn : ¬G.Adj v x := fun t => h t.symm
      simp [gain,h,hn,a]
    simp [h,a,b]
  have su : (∑ x, ∑ y, if x = v then gain P G v y else 0) =
      ∑ x, gain P G v x := by rw [sum_comm]; simp
  have st : (∑ x, ∑ y, if y = v then gain P G v x else 0) =
      ∑ x, gain P G v x := by simp
  unfold score
  simp only [id, sum_sub_distrib, su, st, ← mul_sum]
  simp only [shift, sum_add_distrib, ← mul_sum]
  omega
omit [DecidableEq V] in
lemma score_delete {v w : V} (h : P.e v w ≤ 0)
    [DecidableRel (G.deleteEdges {s(v,w)}).Adj] :
    score P G ≤ score P (G.deleteEdges {s(v,w)}) := by
  unfold score
  apply add_le_add_right
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases a : G.Adj x y
  · rw [if_pos a]
    split
    · exact le_rfl
    · rename_i no
      have bad : s(x,y) = s(v,w) := by
        by_contra ne
        exact no (SimpleGraph.deleteEdges_adj.mpr ⟨a,ne⟩)
      rcases Sym2.eq_iff.mp bad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · rw [P.symm]; exact h
  · simp [a]
lemma dual_bound (L : ℤ) (hb : capped P G L) :
    score P G ≤ L * Fintype.card V := by
  classical
  induction hk : G.edgeFinset.card using Nat.strongRecOn generalizing G P L with
  | ind k ih =>
    by_cases he : ∃ v w, G.Adj v w
    · obtain ⟨v,w,h⟩ := he
      let H := G.deleteEdges {s(v,w)}
      have hl : H < G := by
        refine lt_of_le_not_ge (SimpleGraph.deleteEdges_le _) (fun rev => ?_)
        exact (SimpleGraph.deleteEdges_adj.mp (rev h)).2 rfl
      have sh : H.edgeFinset.card < k := by
        rw [← hk]
        exact Finset.card_lt_card (SimpleGraph.edgeFinset_ssubset_edgeFinset.mpr hl)
      let Q := shift (shift P G v) G w
      have cap : capped Q H (2 * (2 * L)) := by
        intro p nd ch
        exact cap_shift _ G w (cap_shift P G v hb) p nd
          (ch.imp (fun {_ _} t => hl.le t))
      have step := ih H.edgeFinset.card sh Q H _ cap rfl
      have le := score_delete Q G (edge_drop P G h)
      change score Q G ≤ score Q H at le
      have eq : score Q G = 2 * (2 * score P G) := by
        unfold Q
        rw [score_shift, score_shift]
      rw [mul_assoc, mul_assoc] at step
      omega
    · have no (a b : V) : ¬ G.Adj a b := fun t => he ⟨_,_,t⟩
      have hv (a : V) : 2 * P.b a ≤ L := by
        have := hb [a] (by simp) (by simp)
        simpa [value, links, term, two_mul] using this
      simp only [score, if_neg (no _ _), Finset.sum_const_zero, add_zero]
      calc
        _ ≤ ∑ _ : V, L := Finset.sum_le_sum fun a _ => hv a
        _ = _ := by simp [mul_comm]
def pricing (w : V → ℕ) : Price V where
  b x := w x
  e x y := (w x : ℤ) + w y
  symm _ _ := add_comm _ _
omit [DecidableEq V] [Fintype V] in
lemma value_pricing (w : V → ℕ) (p : List V) :
    value (pricing w) p = 2 * ((p.map w).sum : ℤ) := by
  induction p with
  | nil => simp [value, links, term]
  | cons a p ih =>
    cases p with
    | nil => simp [value, links, term, pricing, two_mul]
    | cons b p =>
      unfold value at ih ⊢
      rw [links]
      simp only [List.head?_cons, List.getLast?_cons_cons, term, Option.elim_some, pricing,
        List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
      omega
omit [DecidableEq V] in
lemma score_pricing (w : V → ℕ) :
    score (pricing w) G = 2 * ((∑ x, w x * (G.degree x + 1)) : ℕ) := by
  have sym :
      (∑ x, ∑ y, if G.Adj x y then (w y : ℤ) else 0) =
      (∑ x, ∑ y, if G.Adj x y then (w x : ℤ) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      if_congr (G.adj_comm y x) rfl rfl
  have rows (x : V) : (∑ y, if G.Adj x y then (w x : ℤ) else 0) =
      (w x : ℤ) * (G.degree x : ℤ) := by
    rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter, Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]
  have spl (x y : V) :
      (if G.Adj x y then (pricing w).e x y else 0) =
      (if G.Adj x y then (w x : ℤ) else 0) + (if G.Adj x y then (w y : ℤ) else 0) := by
    split <;> simp [pricing]
  unfold score
  simp only [spl, Finset.sum_add_distrib, sym, rows]
  simp only [Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_add, mul_add, mul_one, ← Finset.mul_sum, pricing]
  omega
end Erdos556.PPDC.Dual
namespace Erdos556.PPDC
open Dual
theorem weighted_bound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (l : ℕ)
    (budget : ∀ p : List V, p.Nodup → p.IsChain G.Adj → (p.map w).sum ≤ l) :
    (∑ x, w x * (G.degree x + 1)) ≤ l * Fintype.card V := by
  classical
  have hb : capped (pricing w) G (2 * (l : ℤ)) := by
    intro p nd ch
    rw [value_pricing]
    have := budget p nd ch
    omega
  have bound := dual_bound (pricing w) G _ hb
  rw [score_pricing, mul_assoc, ← Nat.cast_mul] at bound
  omega
end Erdos556.PPDC
end

-- ColourCount
section
namespace Erdos556
variable {m B : Nat}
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
theorem sum_cross_weighted (L R : Finset V) (w : V → ℕ) :
    ∑ x ∈ L, ∑ y ∈ N G R x, w y = ∑ y ∈ R, d G L y * w y := by
  simp only [N, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  change _ = (L.filter (G.Adj y)).card * w y
  rw [← smul_eq_mul, ← sum_const, sum_filter]
  exact sum_congr rfl fun x _ => if_congr (G.adj_comm _ _) rfl rfl
theorem sum_cross (L R : Finset V) :
    ∑ x ∈ L, d G R x = ∑ y ∈ R, d G L y := by
  simpa [d] using sum_cross_weighted G L R (fun _ => 1)
theorem five_free {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {v : V}
    (hv : v ∈ U) (h : NoSix G U) : NoFive G (N G U v) := by
  intro a ha b hb c hc d hd e he nd ab bc cd de
  simp only [N, mem_filter] at ha hb hc hd he
  refine h v hv a ha.1 b hb.1 c hc.1 d hd.1 e he.1 ?_ ha.2 ab bc cd de he.2.symm
  exact List.nodup_cons.mpr ⟨by simp [ha.2.ne, hb.2.ne, hc.2.ne, hd.2.ne, he.2.ne], nd⟩
variable [DecidableEq V]
theorem d_union (L R : Finset V) (x : V) (h : Disjoint L R) :
    d G (L ∪ R) x = d G L x + d G R x := by
  unfold d N
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)
theorem d_cut (U T : Finset V) (x : V) (h : T ⊆ U) :
    d G U x = d G (U \ T) x + d G T x := by
  rw [← d_union _ _ _ _ disjoint_sdiff.symm, sdiff_union_of_subset h]
theorem degrees_cut (G : SimpleGraph V) [DecidableRel G.Adj] (U T : Finset V) (h : T ⊆ U) :
    ∑ x ∈ U, d G U x = ∑ x ∈ U \ T, d G (U \ T) x + ∑ x ∈ T, d G T x +
      2 * ∑ x ∈ T, d G (U \ T) x := by
  rw [← sum_sdiff h]
  simp only [d_cut G U T _ h, sum_add_distrib]
  rw [sum_cross G (U \ T) T]
  omega
end Erdos556.Six
end

-- LevelsArithmetic
section
namespace Erdos556.Levels
def pairs (m : ℕ) : ℕ := m * (m - 1) / 2
def allTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n + 1 => f (n + 1) && allTo f n
theorem extract {f : ℕ → Bool} {m i : ℕ} (h : allTo f m = true) (le : i ≤ m) :
    f i = true := by
  induction m with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact h
  | succ m ih =>
    rw [allTo, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact h.1
    · exact ih h.2 (by omega)
end Erdos556.Levels
end

-- LevelsGraph
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def edges (U : Finset V) := (∑ x ∈ U, d G U x) / 2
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
theorem split_edges {U Q : Finset V} (hq : Q ⊆ U) :
    edges G U = edges G (U \ Q) + edges G Q + ∑ x ∈ Q, d G (U \ Q) x := by
  have he := degrees_cut G U Q hq
  rw [hand, hand, hand] at he
  omega
theorem split_d {U Q : Finset V} (hq : Q ⊆ U) (x : V) :
    d G U x = d G Q x + d G (U \ Q) x := by
  have h : N G U x = N G Q x ∪ N G (U \ Q) x := by
    simp only [N,← filter_union,union_sdiff_of_subset hq]
  unfold d
  rw [h]; apply card_union_of_disjoint; exact disjoint_sdiff.mono (filter_subset ..) (filter_subset ..)
omit [DecidableEq V] in
theorem cross_bound (A B : Finset V) :
    (∑ x ∈ A, d G B x) ≤ #B * #A := by
  have h : (∑ x ∈ A, d G B x) ≤ ∑ _ ∈ A, #B :=
    sum_le_sum fun _ _ => card_le_card (filter_subset ..)
  simpa [Nat.mul_comm] using h
def level (U : Finset V) (a : V → Nat) (i : Nat) := U.filter fun x => i < a x
def retained (G : SimpleGraph V) (a : V → Nat) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ 2 ≤ a x + a y
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Nat.add_comm]; exact h.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩
instance (a : V → Nat) : DecidableRel (retained G a).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x y ∧ 2 ≤ a x + a y))
def charge (U : Finset V) (a : V → Nat) (i : Nat) :=
  ∑ x ∈ level U a i, d (retained G a) U x
omit [DecidableEq V] in
theorem meanSq (f : V → Nat) (S : Finset V) :
    (∑ x ∈ S, f x) * (∑ x ∈ S, f x) ≤ #S * (∑ x ∈ S, f x * f x) := by
  have am (x y : Nat) : x*y+x*y ≤ x*x+y*y := by
    have z := mul_self_nonneg ((x : Int) - y)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (y : Int) x] at z
    simp only [← Int.natCast_mul] at z
    omega
  have h : (∑ x ∈ S, ∑ y ∈ S, (f x * f y + f x * f y)) ≤
      ∑ x ∈ S, ∑ y ∈ S, (f x * f x + f y * f y) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => am _ _
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at h
  simp only [← mul_sum,← sum_mul] at h
  omega
end Erdos556.Levels
end

-- EvenFinite
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def Occurs (S : Finset V) (n : Nat) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧ ∀ i, G.Adj (f i) (f (next i))
end Erdos556.Levels
end

-- LevelsPair
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {S C : Finset V} {l : Nat}
omit [DecidableEq V] in
theorem occurs_nat {w : Nat → V} (hin : ∀ i, i < l → w i ∈ S)
    (hinj : ∀ i j, i < l → j < l → w i = w j → i = j)
    (step : ∀ i, i+1 < l → G.Adj (w i) (w (i+1))) (close : G.Adj (w (l-1)) (w 0)) :
    Occurs G S l := by
  refine ⟨fun i => w i,fun i j e => Fin.ext (hinj i j i.isLt j.isLt e),
    fun i => hin i i.isLt,?_⟩
  intro i
  change G.Adj (w i.val) (w (next i).val)
  have h := i.isLt
  by_cases e : i.val+1 < l
  · rw [next_val_of_lt e]; exact step i e
  · rw [next_val_of_last (by omega),show i.val = l-1 by omega]
    exact close
theorem splice {x y : V} {v : Nat → V} {i j : Nat}
    (sub : C ⊆ S) (xc : x ∈ S \ C) (yc : y ∈ S \ C) (xy : x ≠ y)
    (inside : ∀ t, t < l → v t ∈ C)
    (inj : ∀ r s, r < l → s < l → v r = v s → r = s)
    (step : ∀ t, t < l → G.Adj (v t) (v (t+1))) (per : v l = v 0)
    (ij : i < j) (jl : j < l)
    (xi : G.Adj x (v i)) (xj : G.Adj x (v j))
    (yi : G.Adj y (v (i+1))) (yj : G.Adj y (v (j+1))) :
    Occurs G S (l+2) := by
  obtain ⟨xs,xn⟩ := mem_sdiff.mp xc
  obtain ⟨ys,yn⟩ := mem_sdiff.mp yc
  let k := fun t : Nat => if t ≤ i then t else if t ≤ j+1 then i+j+2-t else t-2
  let w := fun t => if t = i+1 then x else if t = j+2 then y else v (k t)
  have lt (t : Nat) (ht : t < l+2) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : k t < l := by
    unfold k; split_ifs <;> omega
  have ev (t : Nat) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : w t = v (k t) := by
    simp [w,t1,t2]
  have ex (t : Nat) (ht : t < l+2) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : w t ∈ C := by
    rw [ev t t1 t2]
    exact inside _ (lt t ht t1 t2)
  have wx : w (i+1) = x := by simp [w]
  have wy : w (j+2) = y := by simp [w,show j+2 ≠ i+1 by omega]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro t ht
    by_cases e : t = i+1
    · rw [e,wx]; exact xs
    by_cases e' : t = j+2
    · rw [e',wy]; exact ys
    exact sub (ex t ht e e')
  · intro r s hr hs h
    have wx' (t : Nat) (ht : t < l+2) (e : w t = x) : t = i+1 := by
      by_contra n
      by_cases n' : t = j+2
      · rw [n',wy] at e; exact xy e.symm
      exact xn (e ▸ ex t ht n n')
    have wy' (t : Nat) (ht : t < l+2) (e : w t = y) : t = j+2 := by
      by_contra n
      by_cases n' : t = i+1
      · rw [n',wx] at e; exact xy e
      exact yn (e ▸ ex t ht n' n)
    by_cases a : r = i+1
    · rw [a,wx] at h; exact a.trans (wx' s hs h.symm).symm
    by_cases b : r = j+2
    · rw [b,wy] at h; exact b.trans (wy' s hs h.symm).symm
    have c : s ≠ i+1 := by intro e; rw [e,wx] at h; exact a (wx' r hr h)
    have d' : s ≠ j+2 := by intro e; rw [e,wy] at h; exact b (wy' r hr h)
    rw [ev _ a b,ev _ c d'] at h
    have hh := inj _ _ (lt r hr a b) (lt s hs c d') h
    unfold k at hh; split_ifs at hh <;> omega
  · intro t ht
    by_cases t0 : t = i
    · rw [t0,wx,ev _ (by omega) (by omega),show k i = i by simp [k]]
      exact xi.symm
    by_cases t1 : t = i+1
    · rw [t1,wx,ev _ (by omega) (by omega),show k (i+1+1) = j by unfold k; split_ifs <;> omega]
      exact xj
    by_cases t2 : t = j+1
    · rw [t2,wy,ev _ (by omega) (by omega),show k (j+1) = i+1 by unfold k; split_ifs <;> omega]
      exact yi.symm
    by_cases t3 : t = j+2
    · rw [t3,wy,ev _ (by omega) (by omega),show k (j+2+1) = j+1 by unfold k; split_ifs <;> omega]
      exact yj
    have h : k t < l := lt t (by omega) t1 t3
    have h' : k (t+1) < l := lt _ ht (by omega) (by omega)
    have adj : k t+1 = k (t+1) ∨ k (t+1)+1 = k t := by
      unfold k; split_ifs <;> omega
    rw [ev _ t1 t3,ev _ (by omega) (by omega)]
    rcases adj with e | e
    · rw [← e]; exact step _ h
    · rw [← e]; exact (step _ h').symm
  · rw [ev 0 (by omega) (by omega),show k 0 = 0 by simp [k]]
    by_cases eq : j+1 = l
    · rw [eq,per] at yj
      rw [show l+2-1 = j+2 by omega,wy]
      exact yj
    · rw [ev _ (by omega) (by omega),show k (l+2-1) = l-1 by unfold k; split_ifs <;> omega]
      have hh := step (l-1) (by omega)
      rw [show l-1+1=l by omega,per] at hh
      exact hh
omit [DecidableEq V] in
theorem occurs_iff_induce (hl : 2 ≤ l) :
    Occurs G C l ↔ cycleGraph l ⊑ G.induce (C : Set V) := by
  constructor
  · rintro ⟨f,inj,mem,adj⟩
    let v := fun i => (⟨f i,mem i⟩ : ↥(C : Set V))
    refine ⟨⟨⟨v,?_⟩,fun {_ _} e => inj (congrArg Subtype.val e)⟩⟩
    intro i j hij
    rcases (cycleGraph_adj_iff_next hl i j).mp hij with rfl|rfl
    · exact (adj j).symm
    · exact adj i
  · rintro ⟨f⟩
    refine ⟨fun i => (f i).val,fun _ _ e => f.injective (Subtype.ext e),
      fun i => (f i).property,fun i => ?_⟩
    exact f.toHom.map_adj ((cycleGraph_adj_iff_next hl i (next i)).mpr (Or.inr rfl))
variable [DecidableRel G.Adj]
theorem pair_cap (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (x : V) (hx : x ∈ S \ C) (y : V) (hy : y ∈ S \ C) (xy : x ≠ y) :
    d G C x + d G C y ≤ l+1 := by
  obtain ⟨f,fi,fm,adj⟩ := cycle
  have ni : Function.Injective (@next l) := by
    intro i j eq
    have e := congrArg Fin.val eq
    have i' := i.isLt
    have j' := j.isLt
    apply Fin.ext
    by_cases a : i.val+1 < l
    · rw [next_val_of_lt a] at e
      by_cases b : j.val+1 < l
      · rw [next_val_of_lt b] at e; omega
      · rw [next_val_of_last (by omega)] at e; omega
    · rw [next_val_of_last (by omega)] at e
      by_cases b : j.val+1 < l
      · rw [next_val_of_lt b] at e; omega
      · omega
  have cnt (g : Fin l → V) (ginj : Function.Injective g) (gm : ∀ i, g i ∈ C) (v : V) :
      d G C v = #(univ.filter fun i => G.Adj v (g i)) := by
    have subg : univ.image g ⊆ C := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact gm i
    have eq : C = univ.image g := (eq_of_subset_of_card_le subg (by
      rw [card_image_of_injective _ ginj,card_univ,Fintype.card_fin,hC])).symm
    unfold d N
    rw [eq,filter_image,card_image_of_injective _ ginj]
  let A := univ.filter fun i => G.Adj x (f i)
  let B := univ.filter fun i => G.Adj y (f (next i))
  have pos : 0 < l := by omega
  let v := fun t : Nat => f ⟨t%l,Nat.mod_lt _ pos⟩
  have no (i : Fin l) (hi : i ∈ A ∩ B) (j : Fin l) (hj : j ∈ A ∩ B) (ij : i < j) :
      False := by
    have e (u : Fin l) : v u.val = f u := by simp [v,Nat.mod_eq_of_lt u.isLt]
    have act (u : Fin l) (h : u ∈ A ∩ B) :
        G.Adj x (v u.val) ∧ G.Adj y (v (u.val+1)) := by
      obtain ⟨hu,hv⟩ := mem_inter.mp h
      rw [e]
      exact ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩
    refine avoid (splice G (i:=i.val) (j:=j.val) (v:=v) sub hx hy xy
      (fun _ _ => fm _) ?_ ?_ (by simp [v]) ij j.isLt
      (act i hi).1 (act j hj).1 (act i hi).2 (act j hj).2)
    · intro r s hr hs he
      have he' := congrArg Fin.val (fi he)
      change r%l = s%l at he'
      simpa only [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] using he'
    · intro t ht
      rw [show v t = f ⟨t,ht⟩ from e ⟨t,ht⟩]
      exact adj ⟨t,ht⟩
  have one : #(A ∩ B) ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (no i hi j hj h)
    · exact h
    · exact False.elim (no j hj i hi h)
  have h := card_union_add_card_inter A B
  have b := card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at b
  rw [cnt f fi fm x,cnt (f ∘ next) (fi.comp ni) (fun _ => fm _) y]
  change #A + #B ≤ l + 1
  omega
end Erdos556.Levels
end

-- EvenCore
section
namespace Erdos556.EvenCore
open Finset SimpleGraph Six Levels
variable {V : Type} {l : ℕ} {S C : Finset V} (G : SimpleGraph V)
lemma ofAdd [NeZero l] (i j : ℕ) : Fin.ofNat l (i+j) = Fin.ofNat l i + Fin.ofNat l j := by
  apply Fin.ext
  change (i+j)%l = (i%l + j%l)%l
  exact Nat.add_mod _ _ _
lemma ofSucc [NeZero l] (_hl : 2 ≤ l) (i : ℕ) : Fin.ofNat l (i+1) = Fin.ofNat l i + 1 :=
  ofAdd i 1
lemma detour [DecidableEq V] [NeZero l] (hl : 2 ≤ l) (sub : C ⊆ S)
    {f : Fin l → V} (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    {x : ℕ → V} {q : ℕ} (pos : 0 < q) (le : q ≤ l)
    (xm : ∀ i, i ≤ q → x i ∈ S \ C)
    (xi : ∀ i j, i ≤ q → j ≤ q → x i = x j → i = j)
    (xe : ∀ i, i < q → G.Adj (x i) (x (i+1)))
    {a : Fin l} (left : G.Adj (x 0) (f a)) (right : G.Adj (x q) (f (a + Fin.ofNat l q))) :
    Occurs G S (l+2) := by
  let w := fun i : ℕ => if i ≤ q then x i else f (a + Fin.ofNat l (i-1))
  have sep (i : ℕ) (hi : i ≤ q) (j : Fin l) : x i ≠ f j :=
    fun h => (mem_sdiff.mp (xm i hi)).2 (h.symm ▸ fm j)
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro i hi; unfold w; split
    · exact (mem_sdiff.mp (xm i (by omega))).1
    · exact sub (fm _)
  · intro i j hi hj eq
    unfold w at eq
    split at eq <;> split at eq
    · exact xi _ _ (by omega) (by omega) eq
    · exact False.elim (sep i (by omega) _ eq)
    · exact False.elim (sep j (by omega) _ eq.symm)
    · have e := congrArg Fin.val (add_left_cancel (fi eq))
      change (i-1)%l = (j-1)%l at e
      have md (s : ℕ) (hs : s ≤ l) : s % l = if s = l then 0 else s := by
        split
        · subst s; exact Nat.mod_self _
        · exact Nat.mod_eq_of_lt (by omega)
      rw [md _ (by omega), md _ (by omega)] at e
      split at e <;> split at e <;> omega
  · intro i hi
    by_cases a1 : i < q
    · simpa [w,show i ≤ q by omega,show i+1 ≤ q by omega] using xe i a1
    by_cases a2 : i = q
    · subst i; simpa [w] using right
    have e := fe (a + Fin.ofNat l (i-1))
    rw [next_eq_add_one hl, add_assoc, ← ofSucc hl, show i-1+1 = i by omega] at e
    simpa [w,show ¬i ≤ q by omega,show ¬i+1 ≤ q by omega] using e
  · simp [w,show ¬ l+1 ≤ q by omega, left.symm]
variable [DecidableEq V] [DecidableRel G.Adj]
omit [DecidableEq V] in
lemma row [NeZero l] (hC : #C = l) {f : Fin l → V}
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (x : V) (i : ℕ) :
    d G C x = ∑ a : Fin l, if G.Adj x (f (a + Fin.ofNat l i)) then 1 else 0 := by
  let g := fun a : Fin l => f (a + Fin.ofNat l i)
  have gi : Function.Injective g := fun _ _ e => add_right_cancel (fi e)
  classical
  have eq : univ.image g = C := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      exact fm _
    · rw [card_image_of_injective _ gi, card_univ, Fintype.card_fin, hC]
  unfold d N
  rw [Finset.card_filter, ← eq, sum_image gi.injOn]
lemma window [NeZero l] (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {x : ℕ → V} {r : ℕ} (le : r ≤ l+1)
    (xm : ∀ i, i < r → x i ∈ S \ C)
    (xi : ∀ i j, i < r → j < r → x i = x j → i = j)
    (xe : ∀ i, i+1 < r → G.Adj (x i) (x (i+1))) :
    (∑ i ∈ range r, d G C (x i)) ≤ l := by
  obtain ⟨f,fi,fm,fe⟩ := cycle
  have collision (a : Fin l) (i j : ℕ) (ij : i < j) (hj : j < r)
      (u : G.Adj (x i) (f (a+Fin.ofNat l i))) (v : G.Adj (x j) (f (a+Fin.ofNat l j))) : False := by
    apply avoid
    apply detour G hl sub fi fm fe (x:=fun t => x (i+t)) (q:=j-i)
      (by omega) (by omega) _ _ _ (a:=a+Fin.ofNat l i)
    · simpa using u
    · rw [add_assoc, ← ofAdd, show i+(j-i) = j by omega]
      exact v
    · intro t ht; exact xm _ (by omega)
    · intro s t hs ht h; exact Nat.add_left_cancel (xi _ _ (by omega) (by omega) h)
    · intro t ht; exact xe _ (by omega)
  calc
    _ = ∑ i ∈ range r, ∑ a : Fin l, if G.Adj (x i) (f (a+Fin.ofNat l i)) then 1 else 0 :=
      Finset.sum_congr rfl fun i _ => row G hC fi fm _ i
    _ ≤ ∑ _ : Fin l, 1 := by
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [← Finset.card_filter]
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨i1,i2⟩ := mem_filter.mp hi
      obtain ⟨j1,j2⟩ := mem_filter.mp hj
      rcases lt_trichotomy i j with e | e | e
      · exact False.elim (collision a i j e (mem_range.mp j1) i2 j2)
      · exact e
      · exact False.elim (collision a j i e (mem_range.mp i1) j2 i2)
    _ = _ := by simp
lemma zero_first (w : ℕ → ℕ) (cap : (∑ i ∈ range (l+1), w i) ≤ l)
    (pair : ∀ i, i < l → 2 ≤ w i + w (i+1)) : w 0 = 0 := by
  have e : (∑ _ ∈ range l, 2) ≤ ∑ i ∈ range l, (w i + w (i+1)) :=
    sum_le_sum fun i hi => pair i (mem_range.mp hi)
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib] at e
  have e1 := sum_range_succ w l
  have e2 := sum_range_succ' w l
  omega
lemma sum_list {A : Type} (p : List A) (w : A → ℕ) (y : ℕ → A)
    (hy : ∀ i, (h : i < p.length) → y i = p[i]) :
    (p.map w).sum = ∑ i ∈ range p.length, w (y i) := by
  induction p generalizing y with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, sum_range_succ']
    have head : y 0 = a := hy 0 (by simp)
    rw [head, ih (fun i => y (i+1)) (fun i hi => hy (i+1) (by simpa)), Nat.add_comm]
lemma retained_path (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (p : List ↥(S \ C)) (nd : p.Nodup)
    (ch : p.IsChain ((retained G (d G C)).induce (↑(S \ C) : Set V)).Adj) :
    (p.map fun i => d G C i.val).sum ≤ l := by
  let _ : NeZero l := ⟨by omega⟩
  by_cases hp : p = []
  · simp [hp]
  let y := fun i : ℕ => p[i]?.getD (p.head hp)
  have hy (i : ℕ) (h : i < p.length) : y i = p[i] := by
    simp [y, List.getElem?_eq_getElem h]
  let f := fun i => d G C (y i).val
  have step (i : ℕ) (h : i+1 < p.length) :
      G.Adj (y i).val (y (i+1)).val ∧ 2 ≤ f i + f (i+1) := by
    unfold f; rw [hy _ (by omega), hy _ h]
    exact ch.getElem i h
  have bound (s r : ℕ) (sr : s+r ≤ p.length) (len : r ≤ l+1) :
      (∑ i ∈ range r, f (s+i)) ≤ l := by
    refine window G hl hC sub cycle avoid (x:=fun i => (y (s+i)).val) len
      (fun i _ => (y (s+i)).property) ?_ (fun i hi => (step (s+i) (by omega)).1)
    intro i j hi hj eq
    have e : y (s+i) = y (s+j) := Subtype.ext eq
    rw [hy _ (by omega),hy _ (by omega)] at e
    exact Nat.add_left_cancel (nd.getElem_inj_iff.mp e)
  have len : p.length ≤ l+1 := by
    by_contra h
    have z (s : ℕ) (hs : s ≤ 1) : f (s+0) = 0 :=
      zero_first (fun i => f (s+i)) (bound s (l+1) (by omega) le_rfl)
        (fun i hi => (step (s+i) (by omega)).2)
    have a : f 0 = 0 := z 0 (by decide)
    have b : f 1 = 0 := z 1 (by decide)
    have c : 2 ≤ f 0 + f 1 := (step 0 (by omega)).2
    omega
  rw [sum_list p _ y hy]
  simpa [f] using bound 0 p.length (by omega) len
omit [DecidableEq V] in
lemma degree_in (T : Finset V) (x : ↥T) :
    (G.induce (T : Set V)).degree x = d G T x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]
  change (∑ y : ↥T, if G.Adj x.val y.val then 1 else 0) = _
  rw [Finset.sum_coe_sort T (fun y => if G.Adj x.val y then 1 else 0)]
  exact (Finset.card_filter (G.Adj x.val) T).symm
theorem charge (hl : 2 ≤ l) (_he : l % 2 = 0) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    (∑ x ∈ S \ C, d G C x * (d (retained G (d G C)) (S \ C) x + 1)) ≤ l * #(S \ C) := by
  let U := S \ C
  let H := retained G (d G C)
  have h := PPDC.weighted_bound (H.induce (U : Set V)) (fun x => d G C x.val) l
    (retained_path G hl hC sub cycle avoid)
  change (∑ x : ↥U, d G C x.val * ((H.induce (U : Set V)).degree x + 1)) ≤
    l * Fintype.card ↥U at h
  simp only [degree_in, Fintype.card_coe] at h
  rw [sum_coe_sort U (fun x => d G C x * (d H U x + 1))] at h
  exact h
end Erdos556.EvenCore
end

-- EvenDeletion
section
namespace Erdos556.EvenCore
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S C : Finset V} {T l : ℕ}
def tight (S : Finset V) (T : ℕ) : Prop :=
  S.Nonempty ∧ T * #S ≤ 6 * edges G S ∧
    ∀ U : Finset V, U ⊂ S → U.Nonempty → 6 * edges G U < T * #U
omit [DecidableEq V] in
lemma minimal (hs : S.Nonempty) (hd : T * #S ≤ 6 * edges G S) :
    ∃ U ⊆ S, tight G U T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ U ⊂ S, U.Nonempty ∧ T * #U ≤ 6 * edges G U
    · obtain ⟨U,hu,ne,den⟩ := h
      obtain ⟨Y,hy,ht⟩ := ih U hu ne den
      exact ⟨Y,hy.trans hu.1,ht⟩
    exact ⟨S,Subset.rfl,hs,hd,fun U hu ne =>
      Nat.lt_of_not_ge (fun le => h ⟨U,hu,ne,le⟩)⟩
lemma tight_min (ht : tight G S T) (hT : 0 < T) (x : V) (hx : x ∈ S) :
    T < 6 * d G S x := by
  have hd := ht.2.1
  have hv : S \ {x} = S.erase x := sdiff_singleton_eq_erase x S
  have e := split_edges G (singleton_subset_iff.mpr hx)
  have one : edges G {x} = 0 := by
    have := bound_edges G {x}
    simpa [pairs] using this
  have de : d G (S.erase x) x ≤ d G S x := card_le_card (filter_subset_filter _ (erase_subset ..))
  rw [hv,one, sum_singleton] at e
  rw [← card_erase_add_one hx, Nat.mul_add, Nat.mul_one] at hd
  by_cases ne : (S.erase x).Nonempty
  · have := ht.2.2 _ (erase_ssubset hx) ne
    omega
  · have nil := not_nonempty_iff_eq_empty.mp ne
    simp [nil,edges,d,N] at e hd
    omega
lemma peel {U X : Finset V} (sub : X ⊆ U) :
    edges G U ≤ edges G (U \ X) + ∑ x ∈ X, d G U x := by
  rw [split_edges G sub]
  have sp : (∑ x ∈ X, d G U x) = ∑ x ∈ X, (d G X x + d G (U \ X) x) :=
    sum_congr rfl (fun x _ => split_d G sub x)
  rw [sp,sum_add_distrib,hand]
  omega
lemma raw_delete (neC : C.Nonempty) (ht : tight G S T) (sub : C ⊆ S)
    {X : Finset V} (xs : X ⊆ S \ C) :
    T * (#C + #X) ≤
      6 * (edges G C + (∑ x ∈ S \ C, d G C x) + (∑ x ∈ X, d G (S \ C) x)) := by
  let U := S \ C
  let Y := U \ X
  have e : edges G S = edges G U + edges G C + ∑ x ∈ U, d G C x := by
    have eq : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,eq]
  have pe := peel G xs
  have hd := ht.2.1
  have card : #S = #Y + (#C + #X) := by
    have a : #U + #C = #S := card_sdiff_add_card_eq_card sub
    have b : #Y + #X = #U := card_sdiff_add_card_eq_card xs
    omega
  have := card_pos.mpr neC
  have ys : Y ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset.trans sdiff_subset,
    fun e' => by rw [e'] at card; omega⟩
  have dens : 6 * edges G Y ≤ T * #Y := by
    by_cases ne : Y.Nonempty
    · exact (ht.2.2 Y ys ne).le
    · simp [not_nonempty_iff_eq_empty.mp ne,edges]
  rw [card,Nat.mul_add] at hd
  unfold Y U at *; omega
def remove (T a b : ℕ) := 2 ≤ a ∧ 6*a ≤ T+6 ∧ 6*b < T
instance (T a b : ℕ) : Decidable (remove T a b) :=
  inferInstanceAs (Decidable (2 ≤ a ∧ 6*a ≤ T+6 ∧ 6*b < T))
lemma vertex (T l a b r : ℕ) (ha : a ≤ l) (hr : 2 ≤ a → b = r) :
    (T+6)*6*(a + if remove T a b then b else 0) ≤
      (if remove T a b then (T+6)*T else 0) +
      (if 1 ≤ a then (T+6)*6 else 0) + (if T+6 < 6*a then (T+6)*6*l else 0) +
      36*(a*(r+1)) := by
  by_cases h : remove T a b
  · have ⟨h1,h2,h3⟩ := h
    have k := Nat.mul_le_mul_left (T - 6*b) h2
    have m1 := Nat.sub_add_cancel h3.le
    have m2 := congrArg (fun s => s*(6*a)) m1
    have m3 := congrArg (fun s => s*(T+6)) m1
    rw [← hr h1,if_pos h,if_pos h]
    grind
  rw [if_neg h,if_neg h,Nat.add_zero]
  by_cases hi : T+6 < 6*a
  · rw [if_pos hi]
    simp only [Nat.add_zero]
    have := Nat.mul_le_mul_left ((T+6)*6) ha
    omega
  by_cases big : 2 ≤ a
  · have hb : T ≤ 6*b := Nat.le_of_not_gt (fun k => h ⟨big,by omega,k⟩)
    have m := Nat.mul_le_mul_left (6*a) (Nat.add_le_add_right hb 6)
    rw [← hr big]
    grind
  have aa : a = 0 ∨ a = 1 := by omega
  rcases aa with rfl | rfl <;> simp
lemma charge_delete (ht : tight G S T) (hl : 2 ≤ l) (he : l % 2 = 0)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (hT : 3*(l+1) ≤ T+6) :
    (T+6)*T*l ≤ (T+6)*6*(pairs l + l + #((S \ C).filter (fun x => 1 ≤ d G C x))) +
      36*(l * #(S \ C)) := by
  let U := S \ C
  let a := d G C
  let b := d G U
  let r := d (retained G a) U
  let X := U.filter (fun x => remove T (a x) (b x))
  let E := U.filter (fun x => T+6 < 6*a x)
  let P := U.filter (fun x => 1 ≤ a x)
  have single : #E ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    obtain ⟨hy,h2⟩ := mem_filter.mp hy
    by_contra xy
    have cap := pair_cap G hl hC sub cycle avoid x hx y hy xy
    unfold a at *; omega
  have cost := Nat.mul_le_mul_left ((T+6)*6*l) single
  have rh (x : V) (h : 2 ≤ a x) : b x = r x := by
    unfold r b d
    congr 1
    ext y
    simp only [N,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have ha (x : V) : a x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
  have sum := sum_le_sum (s:=U) fun x _ => vertex T l (a x) (b x) (r x) (ha x) (rh x)
  simp only [← mul_sum, sum_add_distrib, ← sum_filter, sum_const,smul_eq_mul] at sum
  change (T+6)*6*((∑ x ∈ U, a x) + (∑ x ∈ X, b x)) ≤
      (T+6)*(#X*T) + (T+6)*(#P*6) + (T+6)*6*(#E*l) + 36*(∑ x ∈ U, a x*(r x+1)) at sum
  have del := raw_delete G (card_pos.mp (by omega)) ht sub (X:=X) (filter_subset ..)
  rw [hC] at del
  have raw := Nat.mul_le_mul_left (T+6) del
  have ec := bound_edges G C
  rw [hC] at ec
  have bc := Nat.mul_le_mul_left ((T+6)*6) ec
  have ch : (∑ x ∈ U, a x * (r x+1)) ≤ l * #U := charge G hl he hC sub cycle avoid
  change (T+6)*T*l ≤ (T+6)*6*(pairs l + l + #P) + 36*(l * #U)
  change (T+6) * (T * (l + #X)) ≤
    (T+6)*(6*(edges G C + (∑ x ∈ U, a x) + (∑ x ∈ X, b x))) at raw
  grind
lemma positive_saving (ht : tight G S T) (hT : 0 < T) (hn : #S ≤ T+1)
    (hl : 2 ≤ l) (he : l % 2 = 0)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    6 * #((S \ C).filter (fun x => 1 ≤ d G C x)) + T + 6 ≤ 6 * (T + 1 + l) := by
  let U := S \ C
  let P := U.filter (fun x => 1 ≤ d G C x)
  have ps : P ⊆ U := filter_subset ..
  have card : #U + l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have cP : #(U \ P) + #P = #U := card_sdiff_add_card_eq_card ps
  change 6 * #P + T + 6 ≤ _
  by_cases ne : P.Nonempty
  · have pos := card_pos.mpr ne
    have eq : (C ∪ P) \ C = P := by
      ext x
      have sep : x ∈ P → x ∉ C := fun hx => (mem_sdiff.mp (ps hx)).2
      simp; grind
    have av : ¬ Occurs G (C ∪ P) (l+2) := by
      rintro ⟨f,fi,fm,fa⟩
      exact avoid ⟨f, fi, fun i => union_subset sub (ps.trans sdiff_subset) (fm i), fa⟩
    have ch := charge G hl he hC (subset_union_left (s₁:=C) (s₂:=P)) cycle av
    rw [eq] at ch
    by_contra bad
    have low : (∑ _x ∈ P, (l+1)) ≤ ∑ x ∈ P,
        d G C x * (d (retained G (d G C)) P x + 1) := by
      apply sum_le_sum
      intro x hx
      have a := (mem_filter.mp hx).2
      have b := tight_min G ht hT x (mem_sdiff.mp (ps hx)).1
      have sp : d G S x = d G C x + d G P x + d G (U \ P) x := by
        rw [split_d G sub, Nat.add_assoc, ← split_d G ps]
      have ll : d G C x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
      have mm : d G (U \ P) x ≤ #(U \ P) := card_le_card (filter_subset ..)
      have rr : d (retained G (d G C)) P x = d G P x := by
        change #(N (retained G (d G C)) P x) = #(N G P x); congr 1
        ext y
        simp only [N,mem_filter]
        change (y ∈ P ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y) ↔ _
        refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
        have yy : 1 ≤ d G C y := (mem_filter.mp h.1).2
        omega
      rw [rr]
      exact Nat.le_trans (show l+1 ≤ d G P x + 1 by omega) (Nat.le_mul_of_pos_left _ a)
    rw [sum_const,smul_eq_mul,Nat.mul_add, Nat.mul_one,Nat.mul_comm] at low
    omega
  · have z := not_nonempty_iff_eq_empty.mp ne
    rw [z,card_empty]; omega
end Erdos556.EvenCore
end

-- OddRepair
section
namespace Erdos556.Repair
variable {m : Nat} {c : Coloring m} {r : Color}
variable {C X A B : List (Vertex m)} {x : Vertex m}
variable {F : List (List (Vertex m))}
def ValidChunk (c : Coloring m) (r : Color) (C A : List (Vertex m)) : Prop :=
  ∃ h : A ≠ [], A.head h ∈ C ∧ A.getLast h ∈ C ∧
    A.IsChain (fun a b => c.color a b = r)
private theorem distinctReps (f : List (Vertex m) → Vertex m)
    (h : F.flatten.Nodup) (hf : ∀ A ∈ F, f A ∈ A) : (F.map f).Nodup := by
  induction F with
  | nil => simp
  | cons A F ih =>
    rw [List.flatten_cons,List.nodup_append] at h
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2.1 (fun B hb => hf B (by simp [hb]))⟩
    intro he
    obtain ⟨B,hB,e⟩ := List.mem_map.mp he
    exact h.2.2 _ (hf A (by simp)) _
      (List.mem_flatten.mpr ⟨B,hB,hf B (by simp [hB])⟩) e.symm
private theorem chooseChunk (f : List (Vertex m) → Vertex m)
    (hn : F.flatten.Nodup) (hf : ∀ A ∈ F, f A ∈ A ∧ f A ∈ C)
    {N : List (Vertex m)} (nd : N.Nodup) (ns : N ⊆ C)
    (size : C.length < F.length + N.length) :
    ∃ A G, F.Perm (A :: G) ∧ f A ∈ N := by
  by_contra! h
  have dis : ∀ a ∈ F.map f, ∀ b ∈ N, a ≠ b := by
    intro a ha b hb e
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
    exact h A _ (List.perm_cons_erase hA) (e.symm ▸ hb)
  have hd := List.nodup_append.mpr
    ⟨distinctReps f hn (fun A hA => (hf A hA).1), nd, dis⟩
  have ss : F.map f ⊆ C := by
    intro a ha
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
    exact (hf A hA).2
  have le := hd.length_le_of_subset (List.append_subset.mpr ⟨ss,ns⟩)
  simp only [List.length_append,List.length_map] at le
  omega
private theorem mergeChunk (ha : ValidChunk c r C A) (hb : ValidChunk c r C B)
    (left : c.color x (A.getLast?.getD x) = r)
    (right : c.color x (B.head?.getD x) = r) :
    ValidChunk c r C (A ++ x :: B) := by
  obtain ⟨na,fa,_,ca⟩ := ha
  obtain ⟨nb,_,lb,cb⟩ := hb
  have nx : x :: B ≠ [] := by simp
  refine ⟨by simp,by rw [List.head_append_of_ne_nil na]; exact fa,
    by rw [List.getLast_append_of_ne_nil _ nx,List.getLast_cons nb]; exact lb,?_⟩
  refine List.isChain_append.mpr ⟨ca,List.isChain_cons.mpr ⟨?_,cb⟩,?_⟩
  · simpa [List.head?_eq_some_head nb] using right
  · simp only [List.getLast?_eq_some_getLast na,Option.getD_some] at left
    simpa [List.getLast?_eq_some_getLast na] using (c.symmetric _ x).trans left
theorem insertOutsiders
    (nd : (X ++ C).Nodup)
    (near : ∀ x ∈ X, ∃ N : List (Vertex m), N.Nodup ∧ N ⊆ C ∧
      X.length + 1 ≤ N.length ∧ ∀ a ∈ N, c.color x a = r) :
    ∃ F : List (List (Vertex m)), F.flatten.Perm (X ++ C) ∧
      F.length + X.length = C.length ∧ ∀ A ∈ F, ValidChunk c r C A := by
  induction X with
  | nil =>
    refine ⟨C.map (fun a => [a]),?_,by simp,?_⟩
    · have e : (C.map fun a => [a]).flatten = C := by
        clear nd near
        induction C with
        | nil => rfl
        | cons a C ih => simp [ih]
      rw [e,List.nil_append]
    · intro A hA
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hA
      exact ⟨by simp, by simpa, by simpa, by simp⟩
  | cons x X ih =>
    rw [List.cons_append,List.nodup_cons] at nd
    obtain ⟨F,perm,len,valid⟩ := ih nd.2 (by
      intro z hz
      obtain ⟨N,d,s,n,col⟩ := near z (List.mem_cons_of_mem _ hz)
      exact ⟨N,d,s,by simp only [List.length_cons] at n; omega,col⟩)
    obtain ⟨N,ndN,sub,nlen,col⟩ := near x (by simp)
    rw [List.length_cons] at nlen
    have ndF := perm.symm.nodup nd.2
    obtain ⟨A,G,p,qa⟩ := chooseChunk (fun L => L.getLast?.getD x) ndF (by
      intro L hL
      obtain ⟨ne,_,last,_⟩ := valid L hL
      simpa [List.getLast?_eq_some_getLast ne] using And.intro (List.getLast_mem ne) last)
      ndN sub (by omega)
    have ndG : G.flatten.Nodup :=
      (List.nodup_append.mp (List.flatten_cons ▸ (p.flatten.nodup ndF))).2.1
    have validG : ∀ A ∈ G, ValidChunk c r C A :=
      fun D hd => valid D (p.mem_iff.mpr (List.mem_cons_of_mem _ hd))
    have lg := p.length_eq
    rw [List.length_cons] at lg
    obtain ⟨B,H,q,qb⟩ := chooseChunk (fun L => L.head?.getD x) ndG (by
      intro L hL
      obtain ⟨ne,first,_,_⟩ := validG L hL
      simpa [List.head?_eq_some_head ne] using And.intro (List.head_mem ne) first)
      ndN sub (by omega)
    have lh := q.length_eq
    rw [List.length_cons] at lh
    refine ⟨(A ++ x :: B) :: H,?_,by simp only [List.length_cons]; omega,?_⟩
    · have via := (p.trans (q.cons A)).flatten.symm.trans perm
      simp only [List.flatten_cons] at via ⊢
      rw [List.append_assoc,List.cons_append,List.cons_append]
      exact List.perm_middle.trans (via.cons x)
    · intro D hD
      rcases List.mem_cons.mp hD with e | h
      · subst D
        exact mergeChunk (valid A (p.mem_iff.mpr (by simp)))
          (validG B (q.mem_iff.mpr (by simp))) (col _ qa) (col _ qb)
      · exact validG D (q.mem_iff.mpr (List.mem_cons_of_mem _ h))
theorem joinChunks
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (nd : F.flatten.Nodup) (nf : F ≠ [])
    (valid : ∀ A ∈ F, ValidChunk c r C A) :
    ValidChunk c r C F.flatten := by
  induction F with
  | nil => contradiction
  | cons A F ih =>
    have ha := valid A (by simp)
    rw [List.flatten_cons] at nd ⊢
    by_cases e : F = []
    · simpa [e] using ha
    obtain ⟨na,fa,la,ca⟩ := ha
    obtain ⟨_,ndF,dis⟩ := List.nodup_append.mp nd
    obtain ⟨nb,fb,lb,cb⟩ := ih ndF e (fun B hb => valid B (List.mem_cons_of_mem _ hb))
    refine ⟨by simp [na],by rw [List.head_append_of_ne_nil na]; exact fa,
      by rw [List.getLast_append_of_ne_nil _ nb]; exact lb,?_⟩
    refine List.isChain_append.mpr ⟨ca,cb,?_⟩
    simpa [List.getLast?_eq_some_getLast na,List.head?_eq_some_head nb] using
      clique _ la _ fb (dis _ (List.getLast_mem na) _ (List.head_mem nb))
theorem closeChunk
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (nd : A.Nodup) (len : 2 ≤ A.length) (valid : ValidChunk c r C A) :
    HasMonoCycle c A.length := by
  obtain ⟨ne,first,last,chain⟩ := valid
  refine ⟨fun i => A[i.val],r,fun i j e => Fin.ext ((List.getElem_inj nd).mp e),?_⟩
  intro i
  change c.color A[i.val] A[(next i).val] = r
  by_cases h : i.val + 1 < A.length
  · simp only [next_val_of_lt h]
    exact List.isChain_iff_getElem.mp chain _ h
  · have hi : i.val = A.length - 1 := by omega
    have he : (next i).val = 0 := next_val_of_last (by omega)
    have memlast : A[i.val] ∈ C := by
      rw [List.getLast_eq_getElem] at last
      simpa only [hi] using last
    have memfirst : A[(next i).val] ∈ C := by
      rw [List.head_eq_getElem] at first
      simpa only [he] using first
    exact clique _ memlast _ memfirst (fun eq =>
      (next_ne_self len i) (Fin.ext ((List.getElem_inj nd).mp eq.symm)))
theorem repairedInsertion {k d : Nat} (hk : 1 ≤ k)
    (size : C.length + d = 2*k) (count : X.length = d+1)
    (nd : (X ++ C).Nodup)
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (near : ∀ x ∈ X, ∃ N : List (Vertex m), N.Nodup ∧ N ⊆ C ∧
      d + 2 ≤ N.length ∧ ∀ a ∈ N, c.color x a = r) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨F,p,_,v⟩ := insertOutsiders nd (c := c) (r := r) (by
    rw [count]; exact near)
  have eq : F.flatten.length = 2*k+1 := by
    rw [p.length_eq,List.length_append]
    omega
  have ne : F ≠ [] := by
    intro e
    simp [e] at eq
  have good := joinChunks clique (p.symm.nodup nd) ne v
  rw [← eq]
  exact closeChunk clique (p.symm.nodup nd) (by omega) good
end Erdos556.Repair
end

-- Alternating
section
namespace Erdos556.Repair
variable {m k : Nat} {c : Coloring m} {blue : Color}
variable {a b : Nat → Vertex m} {x u : Vertex m}
theorem alternatingClosure (hk : 2 ≤ k)
    (ha : ∀ i j, i < k-1 → j < k-1 → a i = a j → i = j)
    (hb : ∀ i j, i < k → j < k → b i = b j → i = j)
    (hab : ∀ i j, i < k-1 → j < k → a i ≠ b j ∧ c.color (a i) (b j) = blue)
    (haout : ∀ i, i < k-1 → a i ≠ x ∧ a i ≠ u)
    (hbout : ∀ j, j < k → b j ≠ x ∧ b j ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    (first : c.color u (b 0) = blue) (last : c.color (b (k-1)) x = blue) :
    HasMonoCycle c (2*k+1) := by
  let f : Nat → Vertex m := fun i =>
    if i = 2*k then u else if i = 2*k-1 then x else
    if i%2 = 0 then b (i/2) else a (i/2)
  have inj : ∀ i j, i ≤ 2*k → j ≤ 2*k → f i = f j → i = j := by
    intro i j hi hj he
    have oi : i/2 < k-1 → a (i/2) ≠ x ∧ a (i/2) ≠ u := haout _
    have oj : j/2 < k-1 → a (j/2) ≠ x ∧ a (j/2) ≠ u := haout _
    have pi := hbout (i/2)
    have pj := hbout (j/2)
    have ca := ha (i/2) (j/2)
    have cb := hb (i/2) (j/2)
    have dij := hab (i/2) (j/2)
    have dji := hab (j/2) (i/2)
    unfold f at he
    split at he <;> split at he <;> try grind
  refine ⟨fun i => f i.val, blue, fun i j h => Fin.ext (inj i j (by omega) (by omega) h), ?_⟩
  intro i
  change c.color (f i.val) (f (next i).val) = blue
  by_cases hi : i.val = 2*k
  · rw [next_val_of_last (by omega),hi]
    simpa [f,show 0 ≠ 2*k by omega,show 0 ≠ 2*k-1 by omega] using first
  rw [next_val_of_lt (by omega)]
  by_cases hx : i.val = 2*k-1
  · simpa [f,hx,show 2*k-1 ≠ 2*k by omega,show 2*k-1+1 = 2*k by omega] using cross
  by_cases hz : i.val = 2*k-2
  · simp only [f,if_neg hi,if_neg hx,if_neg (show i.val+1 ≠ 2*k by omega),
      if_pos (show i.val+1 = 2*k-1 by omega), if_pos (show i.val%2 = 0 by omega),
      show i.val/2 = k-1 by omega]
    exact last
  simp only [f, if_neg hi, if_neg hx, if_neg (show i.val+1 ≠ 2*k by omega),
    if_neg (show i.val+1 ≠ 2*k-1 by omega)]
  by_cases he : i.val%2 = 0
  · rw [if_pos he, if_neg (show (i.val+1)%2 ≠ 0 by omega),c.symmetric]
    exact (hab _ _ (by omega) (by omega)).2
  · rw [if_neg he, if_pos (show (i.val+1)%2 = 0 by omega)]
    exact (hab _ _ (by omega) (by omega)).2
def entry (L : List (Vertex m)) (fallback : Vertex m) (i : Nat) :=
  L[i]?.getD fallback
theorem entry_mem {L : List (Vertex m)} {i : Nat} (h : i < L.length) :
    entry L x i ∈ L := by
  simp only [entry,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h
theorem entry_inj {L : List (Vertex m)} (hd : L.Nodup)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length)
    (he : entry L x i = entry L x j) : i = j := by
  apply (List.getElem?_inj hi hd).mp
  simp only [entry,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.getD_some] at he ⊢
  exact congrArg some he
theorem equalityObstruction (hk : 2 ≤ k)
    {A B : List (Vertex m)} (na : A.Nodup) (nb : B.Nodup)
    (sa : k-1 ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue)
    (ao : ∀ i ∈ A, i ≠ x ∧ i ≠ u)
    (bo : ∀ i ∈ B, i ≠ x ∧ i ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    {v w : Vertex m} (hv : v ∈ B) (hw : w ∈ B) (hne : v ≠ w)
    (first : c.color u v = blue) (last : c.color w x = blue) :
    HasMonoCycle c (2*k+1) := by
  have hw' : w ∈ B.erase v := (List.mem_erase_of_ne hne.symm).mpr hw
  let L := v :: (B.erase v).erase w
  have len : k-1 ≤ L.length := by
    simp only [L, List.length_cons,List.length_erase_of_mem hw',List.length_erase_of_mem hv]
    omega
  have nd : L.Nodup :=
    List.nodup_cons.mpr ⟨fun h => nb.not_mem_erase (List.mem_of_mem_erase h),
      (nb.erase v).erase w⟩
  have nw : w ∉ L := by
    simp only [L,List.mem_cons]
    exact fun h => h.elim hne.symm (nb.erase v).not_mem_erase
  let a := entry A x
  let b := fun i => if i = k-1 then w else entry L x i
  have am (i : Nat) (hi : i < k-1) : a i ∈ A := entry_mem (by omega)
  have bm (i : Nat) (hi : i < k) : b i ∈ B := by
    unfold b
    split
    · exact hw
    · have he : entry L x i ∈ L := entry_mem (by omega)
      rcases List.mem_cons.mp he with h|h
      · exact h ▸ hv
      · exact List.mem_of_mem_erase (List.mem_of_mem_erase h)
  have binj (i j : Nat) (hi : i < k) (hj : j < k) (e : b i = b j) : i = j := by
    unfold b at e
    split at e <;> split at e
    · omega
    · exact False.elim (nw (e.symm ▸ (entry_mem (x := x) (L := L) (i := j) (by omega))))
    · exact False.elim (nw (e ▸ (entry_mem (x := x) (L := L) (i := i) (by omega))))
    · exact entry_inj nd (by omega) (by omega) e
  refine alternatingClosure (a := a) (b := b) hk ?_ binj
    (fun i j hi hj => join _ (am i hi) _ (bm j hj))
    (fun i hi => ao _ (am i hi)) (fun i hi => bo _ (bm i hi)) hxu cross ?_ ?_
  · intro i j hi hj e
    exact entry_inj na (by omega) (by omega) e
  · simpa [b, show 0 ≠ k-1 by omega, entry,L] using first
  · simpa [b] using last
theorem repairedJoin (hk : 2 ≤ k)
    {A B : List (Vertex m)} (na : A.Nodup) (nb : B.Nodup)
    (sa : k-1 ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue)
    (ao : ∀ i ∈ A, i ≠ x ∧ i ≠ u)
    (bo : ∀ i ∈ B, i ≠ x ∧ i ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    (hu : ∃ v ∈ B, c.color u v = blue)
    (hx : ∃ w ∈ B, ∃ z ∈ B, w ≠ z ∧ c.color x w = blue ∧ c.color x z = blue) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨v,hv,h1⟩ := hu
  obtain ⟨w,hw,z,hz,hwz,h2,h3⟩ := hx
  by_cases he : v = w
  · subst v
    exact equalityObstruction hk na nb sa sb join ao bo hxu cross hw hz hwz h1
      ((c.symmetric z x).trans h3)
  · exact equalityObstruction hk na nb sa sb join ao bo hxu cross hv hw he h1
      ((c.symmetric w x).trans h2)
end Erdos556.Repair
end

-- RepairArithmetic
section
namespace Erdos556.Repair
theorem contactContradiction {k b m t g h σ : Nat}
    (_hk : 4 ≤ k) (total : m + t + b = 8 * k + 1)
    (hm : m ≤ 4 * k) (ht : t ≤ 4 * k)
    (small : b < (3 * k - σ) / 2) (cap : g + h ≤ k + σ)
    (left : 3 * k + 2 ≤ m → 2 * k ≤ g + 2 * (4 * k - m) + 1)
    (right : 3 * k + 2 ≤ t → 2 * k ≤ h + 2 * (4 * k - t) + 1) : False := by
  have budget : 2 * b + σ + 2 ≤ 3 * k := by omega
  by_cases lm : 3 * k + 2 ≤ m
  · have l := left lm
    by_cases rt : 3 * k + 2 ≤ t
    · have r := right rt
      omega
    · omega
  · have r := right (by omega)
    omega
end Erdos556.Repair
end

-- OddFamilies
section
namespace Erdos556.Repair
variable {m k : Nat} {c : Coloring m} {g r b : Color}
variable {A B S X : List (Vertex m)} {x u : Vertex m}
def contacts (c : Coloring m) (x : Vertex m) (r : Color) (A : List (Vertex m)) : Nat :=
  A.countP (fun a => decide (c.color x a = r))
def Clique (c : Coloring m) (r : Color) (A : List (Vertex m)) : Prop :=
  ∀ a ∈ A, ∀ z ∈ A, a ≠ z → c.color a z = r
theorem cliqueCycle (cl : Clique c r A) (nd : A.Nodup)
    {n : Nat} (hn : 2 ≤ n) (sn : n ≤ A.length) : HasMonoCycle c n := by
  refine ⟨fun i => A[i.val]'(by omega),r,
    fun _ _ e => Fin.ext ((List.getElem_inj nd).mp e),?_⟩
  intro i
  exact cl _ (List.getElem_mem _) _ (List.getElem_mem _)
    (fun e => next_ne_self hn i (Fin.ext ((List.getElem_inj nd).mp e.symm)))
private theorem twoContacts (nd : A.Nodup) (h : 2 ≤ contacts c x b A) :
    ∃ w ∈ A, ∃ z ∈ A, w ≠ z ∧ c.color x w = b ∧ c.color x z = b := by
  unfold contacts at h
  rw [List.countP_eq_length_filter] at h
  let p := fun a => decide (c.color x a = b)
  have aux : ∀ L : List (Vertex m), L.Nodup → 2 ≤ L.length →
      ∃ w ∈ L, ∃ z ∈ L, w ≠ z := by
    intro L d n
    refine ⟨L[0],List.getElem_mem _,L[1],List.getElem_mem _,?_⟩
    exact fun e => Nat.zero_ne_one ((List.getElem_inj d).mp e)
  obtain ⟨w,hw,z,hz,ne⟩ := aux _ (nd.filter p) h
  rw [List.mem_filter] at hw hz
  exact ⟨w,hw.1,z,hz.1,ne,of_decide_eq_true hw.2,of_decide_eq_true hz.2⟩
theorem bothBlue (hk : 2 ≤ k)
    (na : A.Nodup) (nb : B.Nodup) (sa : k ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = b)
    (xa : x ∉ A) (xb : x ∉ B)
    (ha : ∃ a ∈ A, c.color x a = b)
    (hb : ∃ y ∈ B, c.color x y = b) : HasMonoCycle c (2*k+1) := by
  obtain ⟨a,ma,ea⟩ := ha
  obtain ⟨y,my,ey⟩ := hb
  obtain ⟨z,mz,nz⟩ : ∃ z ∈ B, z ≠ y := by
    by_contra! bad
    have sub : B ⊆ [y] := by intro z hz; simp [bad z hz]
    have h := nb.length_le_of_subset sub
    simp at h
    omega
  refine equalityObstruction (x := x) (u := a) hk (na.erase a) nb ?_ sb
    (fun i hi j hj => join i (List.mem_of_mem_erase hi) j hj) ?_ ?_
    (fun e => xa (e.symm ▸ ma)) ea mz my nz (join a ma z mz).2
    ((c.symmetric y x).trans ey)
  · rw [List.length_erase_of_mem ma]; omega
  · intro i hi
    exact ⟨fun e => xa (e ▸ List.mem_of_mem_erase hi),
      fun e => na.not_mem_erase (e ▸ hi)⟩
  · intro j hj
    exact ⟨fun e => xb (e ▸ hj),(join a ma j hj).1.symm⟩
structure Restored (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m)) where
  red : Color
  blue : Color
  palette : ∀ e : Color, e = red ∨ e = blue ∨ e = g
  u : Vertex m
  A : List (Vertex m)
  B : List (Vertex m)
  order : S.Perm (u :: (A ++ B))
  nd : S.Nodup
  bigA : k ≤ A.length
  bigB : k ≤ B.length
  smallA : (u :: A).length ≤ 2*k
  smallB : B.length ≤ 2*k
  clA : Clique c red (u :: A)
  clB : Clique c red B
  join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue
  side : ∀ j ∈ B, c.color u j = red ∨ c.color u j = blue
private theorem contactsBound (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g) :
    A.length ≤ contacts c x r A + contacts c x b A + contacts c x g A := by
  unfold contacts
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.length_cons,List.countP_cons,decide_eq_true_eq]
    rcases palette (c.color x a) with h|h|h <;> rw [if_pos h] <;> omega
private theorem contactZero (h : ¬ ∃ y ∈ A, c.color x y = b) :
    contacts c x b A = 0 := by
  apply List.countP_eq_zero.mpr
  exact fun y hy e => h ⟨y,hy,of_decide_eq_true e⟩
def Eligible (c : Coloring m) (r : Color) (k : Nat)
    (C : List (Vertex m)) (x : Vertex m) : Prop :=
  2*k - C.length + 2 ≤ contacts c x r C
def Restored.assignable (T : Restored c g k S) (x : Vertex m) : Prop :=
  Eligible c T.red k (T.u :: T.A) x ∨ Eligible c T.red k T.B x
theorem Restored.localFloor (T : Restored c g k S) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (out : x ∉ S)
    (miss : ¬ T.assignable x) :
    2*k ≤ contacts c x g S + 2*(4*k-S.length) + 1 := by
  have nd := T.order.nodup T.nd
  rw [List.nodup_cons,List.nodup_append] at nd
  have na := nd.2.1
  have nb := nd.2.2.1
  have ho : x ∉ T.u :: (T.A ++ T.B) := fun h => out (T.order.mem_iff.mpr h)
  simp only [List.mem_cons,List.mem_append,not_or] at ho
  have leA := T.smallA
  rw [List.length_cons] at leA
  have leB := T.smallB
  have len := T.order.length_eq
  rw [List.length_cons,List.length_append] at len
  have cA := contactsBound (A := T.A) (c := c) (x := x) T.palette
  have cB := contactsBound (A := T.B) (c := c) (x := x) T.palette
  have hredA : contacts c x T.red T.A + (if c.color x T.u = T.red then 1 else 0)
      ≤ 2*k - (T.A.length+1) + 1 := by
    have h : ¬ Eligible c T.red k (T.u :: T.A) x := fun e => miss (.inl e)
    simp only [Eligible,List.length_cons,contacts,List.countP_cons,decide_eq_true_eq] at h
    unfold contacts
    omega
  have hredB : contacts c x T.red T.B ≤ 2*k - T.B.length + 1 := by
    have h : ¬ Eligible c T.red k T.B x := fun e => miss (.inr e)
    unfold Eligible at h
    omega
  have gr : contacts c x g S = contacts c x g T.A + contacts c x g T.B +
      (if c.color x T.u = g then 1 else 0) := by
    unfold contacts
    rw [T.order.countP_eq,List.countP_cons,List.countP_append]
    simp only [decide_eq_true_eq]
  by_cases hb : ∃ y ∈ T.B, c.color x y = T.blue
  · have ha : ¬ ∃ a ∈ T.A, c.color x a = T.blue :=
      fun h => avoid (bothBlue hk na nb T.bigA T.bigB T.join ho.2.1 ho.2.2 h hb)
    have zero := contactZero ha
    by_contra bad
    have full : T.B.length = 2*k := by omega
    have xu : c.color x T.u = T.blue := by
      rcases T.palette (c.color x T.u) with e|e|e
      · rw [if_pos e] at hredA; omega
      · exact e
      · rw [if_pos e] at gr; omega
    have ub : ∃ y ∈ T.B, c.color T.u y = T.blue := by
      by_contra! h
      have red : ∀ y ∈ T.B, c.color T.u y = T.red :=
        fun y hy => (T.side y hy).resolve_right (h y hy)
      have cl : Clique c T.red (T.u :: T.B) := by
        intro a ha z hz ne
        rcases List.mem_cons.mp ha with rfl|ha <;>
          rcases List.mem_cons.mp hz with rfl|hz
        · exact absurd rfl ne
        · exact red z hz
        · rw [c.symmetric]; exact red a ha
        · exact T.clB a ha z hz ne
      have d : (T.u :: T.B).Nodup :=
        List.nodup_cons.mpr ⟨fun h => nd.1 (List.mem_append_right _ h),nb⟩
      exact avoid (cliqueCycle cl d (by omega) (by simp [full]))
    have xb := twoContacts (c := c) (b := T.blue) (x := x) nb (by omega)
    have outs : ∀ z ∈ T.A ++ T.B, z ≠ x ∧ z ≠ T.u := by
      intro z hz
      exact ⟨fun e => out (T.order.mem_iff.mpr (List.mem_cons_of_mem _ (e ▸ hz))),
        fun e => nd.1 (e ▸ hz)⟩
    exact avoid (repairedJoin hk na nb (by have := T.bigA; omega) T.bigB T.join
      (fun i hi => outs i (List.mem_append_left _ hi))
      (fun j hj => outs j (List.mem_append_right _ hj)) ho.1 xu ub xb)
  · have zero := contactZero hb
    omega
theorem eligibleCapacity (hk : 1 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (size : A.length ≤ 2*k) (cl : Clique c r A)
    (nd : (X ++ A).Nodup) :
    X.countP (fun x => decide (2*k - A.length + 2 ≤ contacts c x r A)) ≤
      2*k - A.length := by
  let d := 2*k - A.length
  let p := fun x => decide (d + 2 ≤ contacts c x r A)
  change X.countP p ≤ d
  rw [List.countP_eq_length_filter]
  by_contra! h
  let Y := (X.filter p).take (d+1)
  have sub : ∀ y ∈ Y, y ∈ X ∧ p y = true :=
    fun _ hy => List.mem_filter.mp (List.mem_of_mem_take hy)
  obtain ⟨nx,na,dis⟩ := List.nodup_append.mp nd
  have dy : (Y ++ A).Nodup :=
    List.nodup_append.mpr ⟨(nx.filter p).sublist (List.take_sublist _ _),na,
      fun a ha => dis a (sub a ha).1⟩
  refine avoid (repairedInsertion (d := d) hk (by unfold d; omega)
    (by simp only [Y,List.length_take]; omega) dy cl ?_)
  intro x hx
  let q := fun y => decide (c.color x y = r)
  refine ⟨A.filter q,na.filter q,fun _ h => (List.mem_filter.mp h).1,?_,
    fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2⟩
  have hr : d+2 ≤ contacts c x r A := of_decide_eq_true (sub x hx).2
  rwa [contacts,List.countP_eq_length_filter] at hr
private theorem countCover (p q s : Vertex m → Bool)
    (h : ∀ x ∈ X, p x = true → q x = true ∨ s x = true) :
    X.countP p ≤ X.countP q + X.countP s := by
  induction X with
  | nil => simp
  | cons x X ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    simp only [List.countP_cons]
    split
    · rcases hx (by assumption) with e|e <;> rw [if_pos e] <;> omega
    · omega
def demand (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m))
    (x : Vertex m) : Bool :=
  decide (3*k + 2 ≤ S.length ∧ contacts c x g S + 2*(4*k-S.length) + 1 < 2*k)
theorem sideCapacity (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : (X ++ S).Nodup)
    (structureOn : 3*k+2 ≤ S.length → Nonempty (Restored c g k S)) :
    X.countP (demand c g k S) ≤ 4*k - S.length := by
  by_cases h : 3*k+2 ≤ S.length
  · obtain ⟨T⟩ := structureOn h
    obtain ⟨nx,_,dis⟩ := List.nodup_append.mp nd
    have out : ∀ x ∈ X, x ∉ S := fun x hx hs => dis x hx x hs rfl
    have nd' : (X ++ (T.u :: T.A) ++ T.B).Nodup := by
      rw [List.append_assoc,List.cons_append]
      exact ((List.Perm.refl X).append T.order).nodup nd
    obtain ⟨da,db,disb⟩ := List.nodup_append.mp nd'
    have dxb := List.nodup_append.mpr
      ⟨nx,db,fun x hx => disb x (List.mem_append_left _ hx)⟩
    have ca := eligibleCapacity (by omega : 1 ≤ k) avoid T.smallA T.clA da
    have cb := eligibleCapacity (by omega : 1 ≤ k) avoid T.smallB T.clB dxb
    have cover := countCover (X := X) (demand c g k S)
      (fun x => decide (2*k-(T.u :: T.A).length+2 ≤ contacts c x T.red (T.u :: T.A)))
      (fun x => decide (2*k-T.B.length+2 ≤ contacts c x T.red T.B)) (by
        intro x hx e
        have lt := (of_decide_eq_true e).2
        have yes : T.assignable x := by
          by_contra no
          exact Nat.not_lt_of_ge (T.localFloor hk avoid (out x hx) no) lt
        simpa only [decide_eq_true_eq, Restored.assignable, Eligible] using yes)
    have len := T.order.length_eq
    rw [List.length_cons,List.length_append] at len
    have sa := T.smallA
    have sb := T.smallB
    have la : (T.u :: T.A).length = T.A.length + 1 := rfl
    omega
  · have z : X.countP (demand c g k S) = 0 := by
      apply List.countP_eq_zero.mpr
      exact fun x _ e => h (of_decide_eq_true e).1
    omega
theorem assignmentFloor {σ : Nat} (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (order : A.length + B.length + X.length = 8*k+1)
    (sa : A.length ≤ 4*k) (sb : B.length ≤ 4*k)
    (na : (X ++ A).Nodup) (nb : (X ++ B).Nodup)
    (left : 3*k+2 ≤ A.length → Nonempty (Restored c g k A))
    (right : 3*k+2 ≤ B.length → Nonempty (Restored c g k B))
    (cap : ∀ x ∈ X, contacts c x g A + contacts c x g B ≤ k+σ) :
    (3*k-σ)/2 ≤ X.length := by
  by_contra! bad
  have cover := countCover (X := X) (fun _ => true) (demand c g k A) (demand c g k B)
    (by
      intro x hx _
      by_contra! no
      simp only [demand, ne_eq, decide_eq_true_eq,not_and,not_lt] at no
      exact contactContradiction hk order sa sb bad (cap x hx) no.1 no.2)
  rw [List.countP_true] at cover
  have ca := sideCapacity (by omega : 2 ≤ k) avoid na left
  have cb := sideCapacity (by omega : 2 ≤ k) avoid nb right
  omega
def SideSplit (c : Coloring m) (g : Color) (S : List (Vertex m)) : Prop :=
  ∃ (r b : Color) (u : Vertex m) (A B : List (Vertex m)),
    r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ S.Perm (u :: (A ++ B)) ∧
    Clique c r A ∧ Clique c r B ∧ ∀ i ∈ A, ∀ j ∈ B, c.color i j = b
def Free (c : Coloring m) (g : Color) (S : List (Vertex m)) : Prop :=
  ∀ a ∈ S, ∀ z ∈ S, a ≠ z → c.color a z ≠ g
def SideLaw (c : Coloring m) (g : Color) (k : Nat) : Prop :=
  ∀ S : List (Vertex m), S.Nodup → Free c g S →
    3*k+2 ≤ S.length → S.length ≤ 4*k+1 → SideSplit c g S
private theorem cliqueBound (hk : 1 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : A.Nodup) (cl : Clique c r A) : A.length ≤ 2*k := by
  by_contra! h
  exact avoid (cliqueCycle cl nd (by omega) h)
private theorem putBack (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : S.Nodup) (free : Free c g S)
    (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (p : S.Perm (u :: (A ++ B)))
    (ca : Clique c r A) (cb : Clique c r B)
    (join : ∀ i ∈ A, ∀ j ∈ B, c.color i j = b)
    (ba : k ≤ A.length) (bb : k ≤ B.length)
    (miss : ¬ ∃ a ∈ A, c.color u a = b) :
    Nonempty (Restored c g k S) := by
  have d := p.nodup nd
  rw [List.nodup_cons,List.nodup_append] at d
  have ru : ∀ z ∈ A ++ B, c.color u z = r ∨ c.color u z = b := by
    intro z hz
    rcases palette (c.color u z) with h|h|h
    · exact .inl h
    · exact .inr h
    · exact False.elim (free u (p.mem_iff.mpr (by simp)) z
        (p.mem_iff.mpr (List.mem_cons_of_mem _ hz)) (fun e => d.1 (e.symm ▸ hz)) h)
  have red : ∀ z ∈ A, c.color u z = r := by
    intro z hz
    exact (ru z (List.mem_append_left _ hz)).resolve_right (fun e => miss ⟨z,hz,e⟩)
  have cc : Clique c r (u :: A) := by
    intro a ha z hz ne
    rcases List.mem_cons.mp ha with rfl|ha1 <;> rcases List.mem_cons.mp hz with rfl|hz1
    · exact absurd rfl ne
    · exact red z hz1
    · rw [c.symmetric]; exact red a ha1
    · exact ca a ha1 z hz1 ne
  have dn := List.nodup_cons.mpr
    ⟨show u ∉ A from fun h => d.1 (List.mem_append_left _ h),d.2.1⟩
  exact ⟨⟨r,b,palette,u,A,B,p,nd,ba,bb,
    cliqueBound (by omega) avoid dn cc,cliqueBound (by omega) avoid d.2.2.1 cb,
    cc,cb,(fun i hi j hj => ⟨d.2.2.2 i hi j hj,join i hi j hj⟩),
    fun j hj => ru j (List.mem_append_right _ hj)⟩⟩
theorem restoreSide (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : S.Nodup) (free : Free c g S) (size : 3*k+2 ≤ S.length)
    (split : SideSplit c g S) :
    Nonempty (Restored c g k S) := by
  obtain ⟨r,b,u,A,B,rg,bg,rb,p,ca,cb,join⟩ := split
  have palette : ∀ e : Color, e = r ∨ e = b ∨ e = g := by
    have all : ∀ x y z : Color, x ≠ z → y ≠ z → x ≠ y →
        ∀ e : Color, e = x ∨ e = y ∨ e = z := by decide
    exact all r b g rg bg rb
  have d := p.nodup nd
  rw [List.nodup_cons,List.nodup_append] at d
  have a := cliqueBound (by omega) avoid d.2.1 ca
  have t := cliqueBound (by omega) avoid d.2.2.1 cb
  have len := p.length_eq
  rw [List.length_cons,List.length_append] at len
  by_cases h : ∃ z ∈ A, c.color u z = b
  · have miss : ¬ ∃ z ∈ B, c.color u z = b := by
      intro h'
      exact avoid (bothBlue hk d.2.1 d.2.2.1 (by omega) (by omega)
        (fun i hi j hj => ⟨d.2.2.2 i hi j hj,join i hi j hj⟩)
        (fun hh => d.1 (List.mem_append_left _ hh))
        (fun hh => d.1 (List.mem_append_right _ hh)) h h')
    exact putBack hk avoid nd free palette (p.trans (List.perm_append_comm.cons u)) cb ca
      (fun i hi j hj => (c.symmetric i j).trans (join j hj i hi)) (by omega) (by omega) miss
  · exact putBack hk avoid nd free palette p ca cb join (by omega) (by omega) h
theorem sideBound (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (law : SideLaw c g k) (nd : S.Nodup) (free : Free c g S) :
    S.length ≤ 4*k ∧ (3*k+2 ≤ S.length → Nonempty (Restored c g k S)) := by
  have size : S.length ≤ 4*k := by
    by_contra! bad
    let V := S.take (4*k+1)
    have len : V.length = 4*k+1 := by simp only [V,List.length_take]; omega
    have d : V.Nodup := nd.sublist (List.take_sublist _ _)
    have f : Free c g V :=
      fun a ha z hz => free a (List.mem_of_mem_take ha) z (List.mem_of_mem_take hz)
    obtain ⟨T⟩ := restoreSide hk avoid d f (by omega) (law V d f (by omega) (by omega))
    have ha := T.smallA
    have hb := T.smallB
    have le := T.order.length_eq
    rw [List.length_cons] at ha
    rw [List.length_cons,List.length_append] at le
    omega
  exact ⟨size,fun h => restoreSide hk avoid nd free h (law S nd free h (by omega))⟩
theorem correctedAssignment {σ : Nat} (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (law : SideLaw c g k)
    (order : A.length + B.length + X.length = 8*k+1)
    (na : (X ++ A).Nodup) (nb : (X ++ B).Nodup)
    (fa : Free c g A) (fb : Free c g B)
    (cap : ∀ x ∈ X, contacts c x g A + contacts c x g B ≤ k+σ) :
    (3*k-σ)/2 ≤ X.length := by
  obtain ⟨sa,a⟩ := sideBound (by omega) avoid law (List.nodup_append.mp na).2.1 fa
  obtain ⟨sb,b⟩ := sideBound (by omega) avoid law (List.nodup_append.mp nb).2.1 fb
  exact assignmentFloor hk avoid order sa sb na nb a b cap
end Erdos556.Repair
end

-- CycleGap
section
namespace Erdos556
theorem two_step_gap (P : ℕ → Prop) {n a : ℕ} (lt : a < n)
    (par : a % 2 = n % 2) (ha : P a) (hn : ¬P n) :
    ∃ l, a ≤ l ∧ l + 2 ≤ n ∧ l % 2 = a % 2 ∧ P l ∧ ¬P (l + 2) := by
  by_contra no
  have walk (k : ℕ) (limit : a + 2 * k ≤ n) : P (a + 2 * k) := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      by_contra stop
      exact no ⟨a + 2 * k, by omega, by omega, by omega, ih (by omega), stop⟩
  have last : a + 2 * ((n - a) / 2) = n := by omega
  have h := walk ((n - a) / 2) (by omega)
  rw [last] at h
  exact hn h
end Erdos556
end

-- OddGeneral
section
namespace Erdos556.OddGeneral
open Finset SimpleGraph Six Levels EvenCore
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S C : Finset V} {l k : ℕ}
def strict (k : ℕ) (S : Finset V) : Prop :=
  ∀ R ⊂ S, edges G R + k * #S < edges G S + k * #R
omit [DecidableEq V] in
theorem optimize (S : Finset V) (k : ℕ) :
    ∃ T ⊆ S, strict G k T ∧ edges G S + k * #T ≤ edges G T + k * #S := by
  let f := fun B : Finset V => (edges G B : ℤ) - ↑(k * #B)
  obtain ⟨U,hu,hm⟩ := exists_max_image S.powerset f ⟨S,mem_powerset.mpr Subset.rfl⟩
  obtain ⟨T,ht,htm⟩ := exists_min_image (S.powerset.filter fun B => f B = f U)
    card ⟨U,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨ts,e⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp ts
  refine ⟨T,sub,?_,?_⟩
  · intro R r
    have rs := mem_powerset.mpr (r.1.trans sub)
    have lt : f R < f T := by
      rw [e]
      exact lt_of_le_of_ne (hm R rs) (fun eq =>
        (card_lt_card r).not_ge (htm R (mem_filter.mpr ⟨rs,eq⟩)))
    unfold f at lt
    omega
  · have h := hm S (mem_powerset.mpr Subset.rfl)
    unfold f at h e
    omega
theorem strict_degree (h : strict G k S) (x : V) (hx : x ∈ S) : k < d G S x := by
  have hv : S \ {x} = S.erase x := sdiff_singleton_eq_erase x S
  have e := split_edges G (singleton_subset_iff.mpr hx)
  have one : edges G {x} = 0 := by
    have := bound_edges G {x}
    simpa [pairs] using this
  have de : d G (S.erase x) x ≤ d G S x := card_le_card (filter_subset_filter _ (erase_subset ..))
  rw [hv,one,sum_singleton] at e
  have p := h _ (erase_ssubset hx)
  rw [← card_erase_add_one hx, Nat.mul_add, Nat.mul_one] at p
  omega
theorem chargeAll (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    (∑ x ∈ S \ C, d G C x * (d (retained G (d G C)) (S \ C) x + 1)) ≤ l * #(S \ C) := by
  let U := S \ C
  let H := retained G (d G C)
  have h := PPDC.weighted_bound (H.induce (U : Set V)) (fun x => d G C x.val) l
    (retained_path G hl hC sub cycle avoid)
  change (∑ x : ↥U, d G C x.val * ((H.induce (U : Set V)).degree x + 1)) ≤
    l * Fintype.card ↥U at h
  simp only [degree_in, Fintype.card_coe] at h
  rw [sum_coe_sort U (fun x => d G C x * (d H U x + 1))] at h
  exact h
theorem peel_cycle (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (hk : l ≤ 2*k+1) (small : #S ≤ 8*k+1) :
    ∃ R ⊆ S, #R + l ≤ #S ∧
      edges G S + k * (#R + l) ≤ edges G R + k * #S + edges G C + 9*l + #(S \ C) := by
  let U := S \ C
  let a := d G C
  let b := d G U
  let r := d (retained G a) U
  let T := 6*k
  let X := U.filter (fun x => EvenCore.remove T (a x) (b x))
  let E := U.filter (fun x => T+6 < 6*a x)
  let P := U.filter (fun x => 1 ≤ a x)
  have single : #E ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    obtain ⟨hy,h2⟩ := mem_filter.mp hy
    by_contra xy
    have cap := pair_cap G hl hC sub cycle avoid x hx y hy xy
    unfold a T at *; omega
  have cost := Nat.mul_le_mul_left ((T+6)*6*l) single
  have rh (x : V) (h : 2 ≤ a x) : b x = r x := by
    unfold r b d
    congr 1
    ext y
    simp only [N,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have ha (x : V) : a x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
  have sum := sum_le_sum (s:=U) fun x _ => vertex T l (a x) (b x) (r x) (ha x) (rh x)
  simp only [← mul_sum, sum_add_distrib, ← sum_filter, sum_const,smul_eq_mul] at sum
  change (T+6)*6*((∑ x ∈ U, a x) + (∑ x ∈ X, b x)) ≤
      (T+6)*(#X*T) + (T+6)*(#P*6) + (T+6)*6*(#E*l) + 36*(∑ x ∈ U, a x*(r x+1)) at sum
  have ch : (∑ x ∈ U, a x * (r x + 1)) ≤ l * #U := chargeAll G hl hC sub cycle avoid
  have su : #U + l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have lim := Nat.mul_le_mul_left l (show #U ≤ 8*(k+1) by omega)
  have paid : (∑ x ∈ U, a x) + (∑ x ∈ X, b x) ≤ k * #X + #P + 9*l := by
    apply Nat.le_of_mul_le_mul_left (c:=(T+6)*6) _ (by omega)
    unfold T at *
    grind
  have xs : X ⊆ U := filter_subset ..
  have e : edges G S = edges G U + edges G C + ∑ x ∈ U, a x := by
    have eq : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,eq]
  have pe : edges G U ≤ edges G (U \ X) + ∑ x ∈ X, b x := peel G xs
  have pp : #P ≤ #U := card_le_card (filter_subset ..)
  have card : #(U \ X) + #X = #U := card_sdiff_add_card_eq_card xs
  refine ⟨U \ X,sdiff_subset.trans sdiff_subset,by omega,?_⟩
  have sp : k * #S = k * (#(U \ X) + l) + k * #X := by
    rw [← Nat.mul_add, show #(U \ X) + l + #X = #S by omega]
  change _ ≤ _ + #U
  omega
def blockStrict (k t : ℕ) (S : Finset V) : Prop :=
  ∀ R ⊆ S, #R + t < #S →
    edges G R + k * #S < edges G S + k * #R + k*t
omit [DecidableEq V] in
theorem strict_block (h : strict G k S) : blockStrict G k 0 S := by
  intro R sub small
  simpa using h R (Finset.ssubset_iff_subset_ne.mpr ⟨sub,by intro eq; subst R; omega⟩)
def contacts (C U : Finset V) := ∑ x ∈ U, d G C x
def shortfall (k : ℕ) (U : Finset V) := ∑ x ∈ U, (k - d G U x)
theorem demands {t : ℕ} (h : blockStrict G k t S) (sub : C ⊆ S)
    (hc : t < #C) :
    let U := S \ C
    k * #C + shortfall G k U < edges G C + contacts G C U + k*t ∧
    k * #S < edges G C + contacts G C U + edges G U + k*t := by
  let U := S \ C
  let X := U.filter fun x => d G U x < k
  have xs : X ⊆ U := filter_subset ..
  let R := U \ X
  have rs : R ⊆ S := sdiff_subset.trans sdiff_subset
  have a : #U + #C = #S := card_sdiff_add_card_eq_card sub
  have b : #R + #X = #U := card_sdiff_add_card_eq_card xs
  have eq : edges G S = edges G U + edges G C + contacts G C U := by
    have sw : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,sw]
    rfl
  have rem : shortfall G k U + ∑ x ∈ X, d G U x = k * #X := by
    have diff : shortfall G k U = ∑ x ∈ X, (k - d G U x) := by
      unfold shortfall X
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split <;> omega
    rw [diff,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ X, k := sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2.le
      _ = k * #X := by rw [sum_const,smul_eq_mul,mul_comm]
  have pe : edges G U ≤ edges G R + ∑ x ∈ X, d G U x := peel G xs
  have p := h R rs (by omega)
  have e := h ∅ (empty_subset _) (by simp; omega)
  rw [card_empty,Nat.mul_zero] at e
  have sep : k * #S = k * #R + k * #X + k * #C := by
    rw [← Nat.mul_add,← Nat.mul_add,b,a]
  change k * #C + shortfall G k U < edges G C + contacts G C U + k*t ∧
    k * #S < edges G C + contacts G C U + edges G U + k*t
  omega
private theorem pointwise (a d r k z : ℕ)
    (heavy : 2 ≤ a → d = r) (light : a = 1 → d ≤ r+z) :
    (k+1)*a ≤ a*(r+1) + (k+1)*(k-d) +
      (if a = 1 then min k z else 0) + k*(a-(k+1)) := by
  by_cases low : d ≤ k
  · by_cases sm : a ≤ k+1
    · have pay := Nat.mul_le_mul_right (k-d) sm
      have eq := congrArg (fun t => t*a) (Nat.sub_add_cancel low)
      rw [Nat.sub_eq_zero_of_le sm, Nat.mul_zero, Nat.add_zero]
      by_cases big : 2 ≤ a
      · rw [← heavy big]; grind
      · have tiny : a = 0 ∨ a = 1 := by omega
        rcases tiny with rfl|rfl
        · simp
        simp
        have := light rfl
        omega
    have eq := congrArg (fun t => (k+1)*t) (Nat.sub_add_cancel low)
    have eq' := congrArg (fun t => k*t) (Nat.sub_add_cancel (show k+1 ≤ a by omega))
    have le := Nat.mul_le_mul_left d (show k+1 ≤ a by omega)
    rw [Nat.mul_add] at eq eq'
    rw [← heavy (by omega), Nat.add_mul, Nat.one_mul, Nat.mul_add a d, Nat.mul_one,
      Nat.mul_comm a d]
    rw [Nat.mul_comm d] at le
    rw [Nat.mul_comm (k+1) k] at eq
    omega
  by_cases big : 2 ≤ a
  · have le := Nat.mul_le_mul_right a (show k+1 ≤ d+1 by omega)
    rw [← heavy big]
    grind
  have tiny : a = 0 ∨ a = 1 := by omega
  rcases tiny with rfl|rfl
  · simp
  simp
  have := light rfl
  omega
def counts (C U : Finset V) (i : ℕ) := #(U.filter fun x => d G C x = i)
theorem retainedSupport (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) (k : ℕ) :
    let U := S \ C
    (k+1) * contacts G C U ≤ l * #U + (k+1) * shortfall G k U +
      counts G C U 1 * min k (counts G C U 0) + k * ∑ x ∈ U, (d G C x - (k+1)) := by
  let U := S \ C
  let H := retained G (d G C)
  let Z := U.filter fun x => d G C x = 0
  have localBound (x : V) := pointwise (d G C x) (d G U x) (d H U x) k #Z
    (by
      intro h
      change #(U.filter (G.Adj x)) = #(U.filter (H.Adj x))
      congr 1
      ext y
      rw [mem_filter,mem_filter]
      change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
      exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩)
    (by
      intro h
      apply le_trans _ (card_union_le (N H U x) Z)
      apply card_le_card
      intro y hy
      obtain ⟨m,e⟩ := mem_filter.mp hy
      by_cases zero : d G C y = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨m,zero⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨m,e,by omega⟩))
  have p := sum_le_sum (s:=U) fun x _ => localBound x
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at p
  have ch : (∑ x ∈ U, d G C x * (d H U x + 1)) ≤ l * #U :=
    chargeAll G hl hC sub cycle avoid
  dsimp only [contacts,shortfall,counts]
  unfold Z U at *
  omega
theorem exceptionCost (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) (hk : l ≤ 2*k+1)
    {b : ℕ} (cap : ∀ x ∈ S \ C, d G C x ≤ b) :
    (∑ x ∈ S \ C, (d G C x - (k+1))) ≤ b - (k+1) := by
  by_cases high : ∃ x ∈ S \ C, k+1 < d G C x
  · obtain ⟨x,hx,h⟩ := high
    rw [sum_eq_single_of_mem x hx]
    · exact Nat.sub_le_sub_right (cap x hx) _
    · intro y hy yx
      have := pair_cap G hl hC sub cycle avoid y hy x hx yx
      omega
  push Not at high
  rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (high x hx))]
  omega
def peelCost : ℕ → ℕ
  | 0 => 0
  | i+1 => peelCost i + (i+2)/2
theorem adaptive (C : Finset V) :
    ∃ D ⊆ C, (∀ x ∈ D, #D+2 ≤ 2 * d G D x) ∧
      edges G C + peelCost #D ≤ pairs #D + peelCost #C := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases all : ∀ x ∈ C, #C+2 ≤ 2 * d G C x
    · exact ⟨C, Subset.rfl, all, Nat.add_le_add_right (bound_edges G C) _⟩
    push Not at all
    obtain ⟨x,hx,low⟩ := all
    obtain ⟨D,s,p,b⟩ := ih (C.erase x) (erase_ssubset hx)
    refine ⟨D,s.trans (erase_subset ..),p,?_⟩
    have e := split_edges G (singleton_subset_iff.mpr hx)
    have one : edges G {x} = 0 := by
      have := bound_edges G {x}
      simpa [pairs] using this
    have de : d G (C.erase x) x ≤ d G C x :=
      card_le_card (filter_subset_filter _ (erase_subset ..))
    rw [sdiff_singleton_eq_erase,one,sum_singleton] at e
    have card := card_erase_add_one hx
    rw [← card,peelCost]
    omega
theorem panDemands {t : ℕ} (h : blockStrict G k t S) (sub : C ⊆ S)
    (hc : t < #C) :
    let U := S \ C
    ∃ D ⊆ C, (∀ x ∈ D, #D+2 ≤ 2 * d G D x) ∧
      k * #C + 1 + peelCost #D + shortfall G k U ≤
        pairs #D + peelCost #C + contacts G C U + k*t ∧
      k * #S + 1 + peelCost #D ≤
        pairs #D + peelCost #C + contacts G C U + edges G U + k*t := by
  obtain ⟨D,s,de,cost⟩ := adaptive G C
  obtain ⟨j,a⟩ := demands G h sub hc
  exact ⟨D,s,de,by omega,by omega⟩
section Pair
variable [NeZero l] {f : Fin l → V} {x y z u : V}
def hit (f : Fin l → V) (x y : V) (s : ℕ) :=
  univ.filter fun i : Fin l => G.Adj x (f (i + Fin.ofNat l s)) ∧
    G.Adj y (f (i + Fin.ofNat l (s+1)))
theorem hit_le (hl : 2 ≤ l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (avoid : ¬ Occurs G S (l+2))
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y) (s : ℕ) :
    #(hit G f x y s) ≤ 1 := by
  let v := fun t : ℕ => f (Fin.ofNat l t)
  have e (i : Fin l) : v i.val = f i := by simp [v]
  have no (i j : Fin l) (ij : i < j)
      (a : G.Adj x (f i)) (b : G.Adj x (f j))
      (c : G.Adj y (f (i+1))) (d : G.Adj y (f (j+1))) : False := by
    refine avoid (splice G (i:=i.val) (j:=j.val) (v:=v) sub hx hy xy
      (fun _ _ => fm _) ?_ ?_ (by simp [v]) ij j.isLt
      (by rw [e]; exact a) (by rw [e]; exact b) ?_ ?_)
    · intro r s hr hs he
      have he' := congrArg Fin.val (fi he)
      change r%l = s%l at he'
      simpa only [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] using he'
    · intro t ht
      unfold v
      rw [ofSucc hl,← next_eq_add_one hl]
      exact fe _
    · unfold v; rw [ofSucc hl]; simpa using c
    · unfold v; rw [ofSucc hl]; simpa using d
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨a,b⟩ := (mem_filter.mp hi).2
  obtain ⟨c,d⟩ := (mem_filter.mp hj).2
  rw [ofSucc hl, ← add_assoc] at b d
  rcases lt_trichotomy (i + Fin.ofNat l s) (j + Fin.ofNat l s) with h|h|h
  · exact False.elim (no _ _ h a c b d)
  · exact add_right_cancel h
  · exact False.elim (no _ _ h c a d b)
theorem three_cost (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (avoid : ¬ Occurs G S (l+2))
    (hy : y ∈ S \ C) (hz : z ∈ S \ C) (yz : y ≠ z)
    (hu : u ∈ S \ C) (a : G.Adj y u) (b : G.Adj z u) (x : V) :
    d G C y + d G C x + d G C z ≤ l + #(hit G f y x 0) + #(hit G f x z 1) := by
  let w := fun i : ℕ => if i = 0 then y else if i = 1 then u else z
  have dis (i : Fin l) (p : G.Adj y (f (i + Fin.ofNat l 0)))
      (q : G.Adj z (f (i + Fin.ofNat l 2))) : False := by
    have ay := a.ne
    have bz := b.ne
    apply avoid
    refine detour G hl sub fi fm fe (q:=2) (x:=w) (by decide) hl ?_ ?_ ?_
      (a:=i) (by simpa [w] using p) q
    · intro j hj; unfold w; split_ifs <;> assumption
    · intro j t hj ht eq
      unfold w at eq
      split_ifs at eq <;> grind
    · intro j hj
      rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
      · exact a
      · exact b.symm
  rw [row G hC fi fm y 0, row G hC fi fm x 1, row G hC fi fm z 2]
  unfold hit
  rw [card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  have card : l = ∑ _ : Fin l, 1 := by simp
  conv_rhs => lhs; lhs; rw [card]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have n := dis i
  dsimp
  split_ifs <;> first | omega | grind
omit [DecidableRel G.Adj] in
private theorem insert_two (hl : 2 ≤ l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y)
    {i j : Fin l} (ij : i < j)
    (a : G.Adj x (f i)) (b : G.Adj x (f (i+1)))
    (c : G.Adj y (f j)) (d : G.Adj y (f (j+1))) : Occurs G S (l+2) := by
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  have lt := i.isLt
  have lt' := j.isLt
  change i.val < j.val at ij
  let k := fun t : ℕ => if t ≤ i.val then t else if t ≤ j.val+1 then t-1 else t-2
  let v := fun r : ℕ => f (Fin.ofNat l r)
  let w := fun t => if t = i.val+1 then x else if t = j.val+2 then y else v (k t)
  have ev (t : ℕ) (t1 : t ≠ i.val+1) (t2 : t ≠ j.val+2) : w t = v (k t) := by
    simp [w,t1,t2]
  have wx : w (i.val+1) = x := by simp [w]
  have wy : w (j.val+2) = y := by simp [w,show j.val+2 ≠ i.val+1 by omega]
  have mem (t : ℕ) : v (k t) ∈ C := fm _
  have vi : v i.val = f i := by simp [v]
  have vj : v j.val = f j := by simp [v]
  have ni : v (i.val+1) = f (i+1) := by unfold v; rw [ofSucc hl]; simp
  have nj : v (j.val+1) = f (j+1) := by unfold v; rw [ofSucc hl]; simp
  have step (t : ℕ) : G.Adj (v t) (v (t+1)) := by
    unfold v
    rw [ofSucc hl,← next_eq_add_one hl]
    exact fe _
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro t _
    unfold w
    split_ifs
    · exact xs
    · exact ys
    · exact sub (mem _)
  · intro r s hr hs h
    have ex (t : ℕ) (e : w t = x) : t = i.val+1 := by
      by_contra n
      by_cases t2 : t = j.val+2
      · rw [t2,wy] at e; exact xy e.symm
      rw [ev t n t2] at e; exact xn (e ▸ mem t)
    have ey (t : ℕ) (e : w t = y) : t = j.val+2 := by
      by_contra n
      by_cases t1 : t = i.val+1
      · rw [t1,wx] at e; exact xy e
      rw [ev t t1 n] at e; exact yn (e ▸ mem t)
    by_cases a1 : r = i.val+1
    · rw [a1,wx] at h; exact a1.trans (ex s h.symm).symm
    by_cases a2 : r = j.val+2
    · rw [a2,wy] at h; exact a2.trans (ey s h.symm).symm
    have b1 : s ≠ i.val+1 := by intro e; rw [e,wx] at h; exact a1 (ex r h)
    have b2 : s ≠ j.val+2 := by intro e; rw [e,wy] at h; exact a2 (ey r h)
    rw [ev _ a1 a2,ev _ b1 b2] at h
    have eq := congrArg Fin.val (fi h)
    change k r % l = k s % l at eq
    have small (t : ℕ) (ht : t < l+2) : k t < l := by unfold k; split_ifs <;> omega
    rw [Nat.mod_eq_of_lt (small _ hr),Nat.mod_eq_of_lt (small _ hs)] at eq
    unfold k at eq; split_ifs at eq <;> omega
  · intro t ht
    by_cases t0 : t = i.val
    · rw [t0,wx,ev _ (by omega) (by omega),show k i.val = i.val by simp [k],vi]
      exact a.symm
    by_cases t1 : t = i.val+1
    · rw [t1,wx,ev _ (by omega) (by omega),
        show k (i.val+1+1) = i.val+1 by unfold k; split_ifs <;> omega,ni]
      exact b
    by_cases t2 : t = j.val+1
    · rw [t2,wy,ev _ (by omega) (by omega),
        show k (j.val+1) = j.val by unfold k; split_ifs <;> omega,vj]
      exact c.symm
    by_cases t3 : t = j.val+2
    · rw [t3,wy,ev _ (by omega) (by omega),
        show k (j.val+2+1) = j.val+1 by unfold k; split_ifs <;> omega,nj]
      exact d
    have q : k (t+1) = k t + 1 := by unfold k; split_ifs <;> omega
    rw [ev _ t1 t3,ev _ (by omega) (by omega),q]
    exact step _
  · have fst : w 0 = v 0 := by simp [w,k]
    rw [fst]
    have per : v l = v 0 := by simp [v]
    by_cases last : j.val+1 = l
    · rw [show l+2-1 = j.val+2 by omega,wy,← per,← last,nj]
      exact d
    · rw [ev _ (by omega) (by omega),
        show k (l+2-1) = l-1 by unfold k; split_ifs <;> omega, ← per]
      simpa only [show l-1+1 = l by omega] using step (l-1)
end Pair
theorem tripleCap (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {x y z u : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hz : z ∈ S \ C)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hu : u ∈ S \ C) (a : G.Adj y u) (b : G.Adj z u) :
    d G C y + d G C x + d G C z ≤ l+2 := by
  let _ : NeZero l := ⟨by omega⟩
  obtain ⟨f,fi,fm,fe⟩ := cycle
  have cost := three_cost G hl hC sub fi fm fe avoid hy hz yz hu a b x
  have c := hit_le G hl sub fi fm fe avoid hy hx xy.symm 0
  have e := hit_le G hl sub fi fm fe avoid hx hz xz 1
  omega
theorem privateAbove (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {y z u : V} (hy : y ∈ S \ C) (hz : z ∈ S \ C) (yz : y ≠ z)
    (hu : u ∈ S \ C) (a : G.Adj y u) (b : G.Adj z u)
    (high : (l+2)/3 < d G C y) (high' : (l+2)/3 < d G C z) : False := by
  let _ : NeZero l := ⟨by omega⟩
  obtain ⟨f,fi,fm,fe⟩ := cycle
  have cost := three_cost G hl hC sub fi fm fe avoid hy hz yz hu a b y
  have cost' := three_cost G hl hC sub fi fm fe avoid hz hy yz.symm hu b a z
  have c := hit_le G hl sub fi fm fe avoid hy hz yz 1
  have e := hit_le G hl sub fi fm fe avoid hz hy yz.symm 1
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(hit G f y y 0) by omega)
  have other : ∃ j ∈ hit G f z z 0, j ≠ i := by
    by_contra! h
    have le : #(hit G f z z 0) ≤ 1 :=
      card_le_one.mpr fun s hs t ht => (h s hs).trans (h t ht).symm
    omega
  obtain ⟨j,hj,ji⟩ := other
  have m : G.Adj y (f i) ∧ G.Adj y (f (i+1)) := by
    have t := (mem_filter.mp hi).2
    rw [ofSucc hl] at t
    simpa using t
  have n : G.Adj z (f j) ∧ G.Adj z (f (j+1)) := by
    have t := (mem_filter.mp hj).2
    rw [ofSucc hl] at t
    simpa using t
  apply avoid
  rcases lt_or_gt_of_ne ji with p|p
  · exact insert_two G hl sub fi fm fe hz hy yz.symm p n.1 n.2 m.1 m.2
  · exact insert_two G hl sub fi fm fe hy hz yz p m.1 m.2 n.1 n.2
omit [DecidableEq V] in
theorem privateSum {U Q : Finset V}
    (priv : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∀ u ∈ U, G.Adj x u → G.Adj y u → False) :
    (∑ x ∈ Q, d G U x) ≤ #U := by
  have eq : (∑ x ∈ Q, d G U x) = ∑ x ∈ U, d G Q x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G Q U (fun _ => 1)
  rw [eq]
  calc
    _ ≤ ∑ _ ∈ U, 1 := by
      apply sum_le_sum
      intro u hu
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hi,a⟩ := mem_filter.mp hx
      obtain ⟨hj,b⟩ := mem_filter.mp hy
      exact by_contra fun ne => priv x hi y hj ne u hu a.symm b.symm
    _ = _ := by simp
theorem highDegreeSum (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {Q : Finset V} (qs : Q ⊆ S \ C)
    (high : ∀ x ∈ Q, (l+2)/3 < d G C x) :
    (∑ x ∈ Q, d G (S \ C) x) ≤ #(S \ C) := by
  apply privateSum G
  intro x hx y hy ne u hu a b
  exact privateAbove G hl hC sub cycle avoid (qs hx) (qs hy) ne hu a b (high x hx) (high y hy)
theorem positiveAdjacent (hl : 2 ≤ l) (odd : l % 2 = 1)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l)
    (avoid : ¬ Occurs G S (l+2))
    {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : G.Adj x y)
    (px : 0 < d G C x) (py : 0 < d G C y) :
    d G C x + d G C y < l := by
  let _ : NeZero l := ⟨by omega⟩
  obtain ⟨f,fi,fm,fe⟩ := cycle
  by_contra! ge
  have basic {s t : V} (hs : s ∈ S \ C) (ht : t ∈ S \ C) (a : G.Adj s t)
      (le : l ≤ d G C s + d G C t) (i : Fin l) :
      G.Adj s (f i) ↔ ¬ G.Adj t (f (i+1)) := by
    let w := fun r : ℕ => if r = 0 then s else t
    have dis (j : Fin l) (b : G.Adj s (f j)) (c : G.Adj t (f (j+1))) : False := by
      apply avoid
      refine detour G hl sub fi fm fe (q:=1) (x:=w) (by decide) (by omega)
        ?_ ?_ ?_ (a:=j) b c
      · intro r hr; unfold w; split <;> assumption
      · intro r p hr hp eq; have := a.ne; unfold w at eq; split_ifs at eq <;> grind
      · intro r hr; rw [show r = 0 by omega]; exact a
    refine ⟨dis i,fun n => ?_⟩
    by_contra no
    let v := fun j : Fin l => (if G.Adj s (f j) then 1 else 0 : ℕ) +
      (if G.Adj t (f (j+1)) then 1 else 0)
    have e : (∑ j, v j) < ∑ _ : Fin l, 1 := by
      refine sum_lt_sum ?_ ⟨i,mem_univ _,?_⟩
      · intro j _
        have := dis j
        unfold v; split_ifs <;> first | omega | contradiction | grind
      · simp [v,no,n]
    unfold v at e
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at e
    rw [row G hC fi fm s 0,row G hC fi fm t 1] at le
    rw [ofSucc hl] at le
    simp only [Fin.ofNat_zero,add_zero,zero_add] at le
    exact le.not_gt e
  have step (i : Fin l) : G.Adj x (f i) ↔ G.Adj x (f (i+1+1)) := by
    rw [basic hx hy xy ge i,basic hy hx xy.symm (by omega) (i+1), not_not]
  have walk (i : Fin l) (n : ℕ) :
      G.Adj x (f i) ↔ G.Adj x (f (i + Fin.ofNat l (2*n))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by omega,ofSucc hl,ofSucc hl,← add_assoc,← add_assoc]
      exact ih.trans (step _)
  have unit (i : Fin l) : G.Adj x (f i) ↔ G.Adj x (f (i+1)) := by
    have h := walk i (l/2+1)
    rw [show 2*(l/2+1) = l+1 by omega,ofSucc hl] at h
    simpa using h
  have same (i : Fin l) : G.Adj x (f 0) ↔ G.Adj x (f i) := by
    have gen (n : ℕ) : G.Adj x (f 0) ↔ G.Adj x (f (Fin.ofNat l n)) := by
      induction n with
      | zero => simp
      | succ n ih => rw [ofSucc hl]; exact ih.trans (unit _)
    simpa using gen i.val
  rw [row G hC fi fm x 0] at px
  rw [row G hC fi fm y 1] at py
  by_cases hx0 : G.Adj x (f 0)
  · have none (i : Fin l) : ¬ G.Adj y (f (i+1)) := (basic hx hy xy ge i).mp ((same i).mp hx0)
    rw [ofSucc hl] at py
    simp [none] at py
  · have none (i : Fin l) : ¬ G.Adj x (f i) := fun a => hx0 ((same i).mpr a)
    simp [none] at px
theorem halfCount (hl : 2 ≤ l) (odd : l % 2 = 1) (hk : l+1 ≤ 2*k)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l)
    (avoid : ¬ Occurs G S (l+2)) {Q : Finset V} (qs : Q ⊆ S \ C)
    (high : ∀ x ∈ Q, (l+2)/3 < d G C x)
    (ord : ∀ x ∈ Q, d G C x ≤ k) (deg : ∀ x ∈ Q, k < d G S x) :
    2 * #Q ≤ #(S \ C) := by
  let U := S \ C
  let R := U \ Q
  let w := d G R
  have one (u : V) (hu : u ∈ U) : d G Q u ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hi,a⟩ := mem_filter.mp hx
    obtain ⟨hj,b⟩ := mem_filter.mp hy
    exact by_contra fun ne => privateAbove G hl hC sub cycle avoid (qs hi) (qs hj) ne hu
      a.symm b.symm (high _ hi) (high _ hj)
  have lower (x : V) (hx : x ∈ Q) : k < d G C x + d G Q x + w x := by
    have h := deg x hx
    rw [split_d G sub x,split_d G qs x,← Nat.add_assoc] at h
    exact h
  have upper : (∑ x ∈ Q, w x) ≤ #R := by
    refine privateSum G ?_
    intro x hx y hy ne u hu a b
    exact privateAbove G hl hC sub cycle avoid (qs hx) (qs hy) ne
      (mem_sdiff.mp hu).1 a b (high _ hx) (high _ hy)
  have localPay (x : V) (hx : x ∈ Q) :
      2 + d G Q x * w x ≤ 2 * w x + ∑ y ∈ N G Q x, w y := by
    have dx := one x (qs hx)
    have op := ord x hx
    have dn := lower x hx
    by_cases e : d G Q x = 0
    · rw [e,zero_mul]; omega
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(N G Q x) from Nat.pos_of_ne_zero e)
    obtain ⟨qy,a⟩ := mem_filter.mp hy
    have dy := one y (qs qy)
    have yn := lower y qy
    have sum := positiveAdjacent G hl odd hC sub cycle avoid (qs hx) (qs qy) a
      (by have := high x hx; omega) (by have := high y qy; omega)
    have paid := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hy
    rw [show d G Q x = 1 by omega,one_mul]
    omega
  have total := sum_le_sum localPay
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_cross_weighted G Q Q w,
    sum_const,smul_eq_mul] at total
  have size : #R + #Q = #U := card_sdiff_add_card_eq_card qs
  change 2 * #Q ≤ #U
  omega
end Erdos556.OddGeneral
end

-- OddFinite
section
namespace Erdos556.OddFinite
open Finset SimpleGraph Six Levels EvenCore OddGeneral
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S C : Finset V} {l s k t : ℕ}
section Ring
variable [NeZero l] {f : Fin l → V}
private def posns (f : Fin l → V) (x : V) (a : Fin l) :=
  (range l).filter fun i => G.Adj x (f (a + Fin.ofNat l i))
private theorem pos_count (hC : #C = l)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (x : V) (a : Fin l) : #(posns G f x a) = d G C x := by
  let v := fun i => f (a + Fin.ofNat l i)
  have inj : Set.InjOn v (range l) := by
    intro i hi j hj e
    have h := congrArg Fin.val (add_left_cancel (fi e))
    change i%l = j%l at h
    simpa only [Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hj)] using h
  have eq : C = (range l).image v := by
    symm
    apply eq_of_subset_of_card_le
    · intro y hy; obtain ⟨i,_,rfl⟩ := mem_image.mp hy; exact fm _
    · rw [card_image_of_injOn inj,card_range,hC]
  unfold d N
  rw [eq,filter_image,card_image_of_injOn (inj.mono (filter_subset _ _))]
  rfl
omit [DecidableRel G.Adj] [DecidableEq V] in
private theorem flow (hl : 2 ≤ l)
    (fe : ∀ i, G.Adj (f i) (f (next i))) (a : Fin l) (j : ℕ) :
    G.Adj (f (a + Fin.ofNat l j)) (f (a + Fin.ofNat l (j+1))) := by
  rw [ofSucc hl,← add_assoc,← next_eq_add_one hl]
  exact fe _
omit [DecidableRel G.Adj] [DecidableEq V] in
private theorem chord (hl : 2 ≤ l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i))) {a : Fin l} {j : ℕ} (hj : j < l)
    (e : G.Adj (f a) (f (a + Fin.ofNat l j))) : Occurs G S (j+1) := by
  refine occurs_nat G (w:=fun i => f (a + Fin.ofNat l i))
    (fun _ _ => sub (fm _)) ?_ (fun i _ => flow G hl fe a i) ?_
  · intro i q hi hq eq
    have h := congrArg Fin.val (add_left_cancel (fi eq))
    change i%l = q%l at h
    simpa only [Nat.mod_eq_of_lt (show i < l by omega), Nat.mod_eq_of_lt (show q < l by omega)] using h
  · simpa using e.symm
omit [DecidableRel G.Adj] in
private theorem through (hl : 2 ≤ l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i))) {a : Fin l} {j : ℕ} (hj : j < l)
    {x : V} (hx : x ∈ S \ C) (e : G.Adj x (f a))
    (z : G.Adj x (f (a + Fin.ofNat l j))) : Occurs G S (j+2) := by
  let w := fun i : ℕ => if i = j+1 then x else f (a + Fin.ofNat l i)
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro i hi
    unfold w; split
    · exact (mem_sdiff.mp hx).1
    · exact sub (fm _)
  · intro i q hi hq eq
    have sep (t : Fin l) : x ≠ f t := fun h => (mem_sdiff.mp hx).2 (h.symm ▸ fm _)
    unfold w at eq
    split_ifs at eq
    · omega
    · exact False.elim (sep _ eq)
    · exact False.elim (sep _ eq.symm)
    · have h := congrArg Fin.val (add_left_cancel (fi eq))
      change i%l = q%l at h
      simpa only [Nat.mod_eq_of_lt (show i < l by omega), Nat.mod_eq_of_lt (show q < l by omega)] using h
  · intro i hi
    by_cases h : i = j
    · subst i; simpa [w] using z.symm
    · simpa [w,h,show i ≠ j+1 by omega] using flow G hl fe a i
  · simp [w,e]
omit [DecidableRel G.Adj] [DecidableEq V] in
private theorem wrap (a : Fin l) {i : ℕ} (h : i ≤ l) :
    a + Fin.ofNat l i + Fin.ofNat l (l-i) = a := by
  rw [add_assoc,← ofAdd,Nat.add_sub_of_le h]
  simp
theorem chordBound (hs : 5 ≤ s) (so : s%2 = 1) (hl : s ≤ l) (lo : l%2 = 1)
    (hC : #C = l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ j, s ≤ j → j < l → j%2 = 1 → ¬ Occurs G S j)
    (a : Fin l) : d G C (f a) ≤ s-1 := by
  let L := (range ((s-1)/2)).image fun j => if j = 0 then l-1 else 2*j
  let R := L.image fun j => l-j
  have lc : #L ≤ (s-1)/2 := card_image_le.trans (by rw [card_range])
  have rc : #R ≤ #L := card_image_le
  have cap (b : Fin l) (j : ℕ) (hj : j < l) (even : j%2 = 0)
      (e : G.Adj (f b) (f (b + Fin.ofNat l j))) : j ∈ L := by
    by_cases edge : j = l-1
    · exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp [edge]⟩
    have small : j+1 < s := by
      by_contra! bad
      exact minimal (j+1) bad (by omega) (by omega) (chord G (by omega) sub fi fm fe hj e)
    have pos : j ≠ 0 := by intro eq; subst j; simp at e
    exact mem_image.mpr ⟨j/2,mem_range.mpr (by omega),by split <;> omega⟩
  rw [← pos_count G hC fi fm _ a]
  have le : posns G f (f a) a ⊆ L ∪ R := by
    intro j hj
    obtain ⟨h,e⟩ := mem_filter.mp hj
    have small := mem_range.mp h
    have pos : j ≠ 0 := by intro eq; subst j; simp at e
    by_cases ev : j%2 = 0
    · exact mem_union_left _ (cap a j small ev e)
    · apply mem_union_right
      refine mem_image.mpr ⟨l-j,cap (a + Fin.ofNat l j) _ (by omega) (by omega) ?_,by omega⟩
      rw [wrap a small.le]
      exact e.symm
  exact (card_le_card le).trans ((card_union_le L R).trans (by omega))
theorem spacing (hs : 5 ≤ s) (hl : s ≤ l) (lo : l%2 = 1)
    (sub : C ⊆ S) (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ j, s ≤ j → j < l → j%2 = 1 → ¬ Occurs G S j)
    {x : V} (hx : x ∈ S \ C) {a : Fin l} {i j : ℕ}
    (hi : i ∈ posns G f x a) (hj : j ∈ posns G f x a) (lt : i < j) :
    ((j-i)%2 = 0 → j-i < 4 ∨ l+2-s < j-i) ∧
    ((l-(j-i))%2 = 0 → l-(j-i) < 4 ∨ l+2-s < l-(j-i)) := by
  obtain ⟨pi,ei⟩ := mem_filter.mp hi
  obtain ⟨pj,ej⟩ := mem_filter.mp hj
  have lim := mem_range.mp pj
  have sum : a + Fin.ofNat l i + Fin.ofNat l (j-i) = a + Fin.ofNat l j := by
    rw [add_assoc,← ofAdd, Nat.add_sub_of_le lt.le]
  constructor
  · intro ev
    by_contra! bad
    apply minimal (l-(j-i)+2) (by omega) (by omega) (by omega)
    apply through G (by omega) sub fi fm fe (by omega) hx ej
    rw [← sum,wrap _ (by omega)]
    exact ei
  · intro ev
    by_contra! bad
    apply minimal (j-i+2) (by omega) (by omega) (by omega)
    apply through G (by omega) sub fi fm fe (by omega) hx ei
    rw [sum]
    exact ej
theorem outsideFour (hs : 9 ≤ s) (so : s%2 = 1) (hl : 3*s ≤ l+10) (lo : l%2 = 1)
    (hC : #C = l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ j, s ≤ j → j < l → j%2 = 1 → ¬ Occurs G S j)
    {x : V} (hx : x ∈ S \ C) : d G C x ≤ 4 := by
  by_cases h : ∃ i, G.Adj x (f i)
  case neg =>
    rw [← pos_count G hC fi fm x 0]
    have e : posns G f x 0 = ∅ := eq_empty_of_forall_notMem
      fun _ hm => h ⟨_,(mem_filter.mp hm).2⟩
    simp [e]
  obtain ⟨i,e⟩ := h
  let a := i - Fin.ofNat l (s-4)
  let P := posns G f x a
  have center : s-4 ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa [a] using e⟩
  have gap {p q : ℕ} := spacing G (by omega) (by omega) lo sub fi fm fe minimal hx (a:=a) (i:=p) (j:=q)
  have window (j : ℕ) (hj : j ∈ P) : j ≤ 2*(s-4) := by
    have jl := mem_range.mp (mem_filter.mp hj).1
    by_contra! bad
    have ci : s-4 < j := by omega
    obtain ⟨p,q⟩ := gap center hj ci
    have a1 : s-3 ≤ j-(s-4) := by omega
    have a2 : s-3 ≤ l-(j-(s-4)) := by omega
    by_cases ev : (j-(s-4))%2 = 0
    · have := p ev; omega
    have := q (by omega)
    omega
  have parity (r : ℕ) : #(P.filter fun j => j%2 = r) ≤ 2 := by
    let Q := P.filter fun j => j%2 = r
    by_cases q : Q.Nonempty
    · obtain ⟨v,hv,low⟩ := exists_min_image Q id q
      obtain ⟨vp,vr⟩ := mem_filter.mp hv
      have subq : Q ⊆ {v,v+2} := by
        intro j hj
        have vj : v ≤ j := low j hj
        obtain ⟨jp,jr⟩ := mem_filter.mp hj
        by_cases eq : v = j
        · simp [eq]
        have bound := window j jp
        have := gap vp jp (by omega)
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card subq).trans (by simp)
    · change #Q ≤ 2; simp [not_nonempty_iff_eq_empty.mp q]
  rw [← pos_count G hC fi fm x a]
  have split : P ⊆ (P.filter fun j => j%2 = 0) ∪ (P.filter fun j => j%2 = 1) := by
    intro j hj
    simp [hj]; omega
  exact (card_le_card split).trans ((card_union_le _ _).trans (by
    have := parity 0
    have := parity 1
    omega))
end Ring
theorem seedBudget (hs : 9 ≤ s) (so : s%2 = 1) (hl : 3*s ≤ l+10)
    (lo : l%2 = 1) (ht : t < l) (block : blockStrict G k t S)
    (cycle : Occurs G S l)
    (minimal : ∀ j, s ≤ j → j < l → j%2 = 1 → ¬ Occurs G S j) :
    2*(k*l) < l*(s-1) + 8*(#S-l) + 2*(k*t) := by
  let _ : NeZero l := ⟨by omega⟩
  obtain ⟨f,fi,fm,fe⟩ := cycle
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have inn (i : Fin l) : f i ∈ C := mem_image_of_mem _ (mem_univ _)
  have e : 2 * edges G C ≤ l * (s-1) := by
    rw [← hand]
    calc
      _ ≤ ∑ _ ∈ C, (s-1) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact chordBound G (by omega) so (by omega) lo hC sub fi inn fe minimal i
      _ = _ := by rw [sum_const,hC,smul_eq_mul]
  have a : OddGeneral.contacts G C (S \ C) ≤ (#S-l)*4 := by
    unfold OddGeneral.contacts
    calc
      _ ≤ ∑ _ ∈ S \ C, 4 := sum_le_sum fun _ hx =>
        outsideFour G hs so hl lo hC sub fi inn fe minimal hx
      _ = _ := by rw [sum_const,card_sdiff_of_subset sub,hC,smul_eq_mul]
  have h := (demands G block sub (by omega)).1
  rw [hC] at h
  omega
theorem seed17 (hk : 20 ≤ k) (sz : #S ≤ 8*k+1) (ht : t ≤ 1)
    (block : blockStrict G k t S)
    (long : ∃ j, 17 ≤ j ∧ j%2 = 1 ∧ Occurs G S j)
    (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ l, 17 ≤ l ∧ l+2 ≤ 2*k+1 ∧ l%2 = 1 ∧ Occurs G S l ∧ ¬ Occurs G S (l+2) := by
  classical
  let P := fun j => 17 ≤ j ∧ j%2 = 1 ∧ Occurs G S j
  let l := Nat.find (show ∃ j, P j from long)
  have p : P l := Nat.find_spec long
  obtain ⟨large,odd,cycle⟩ := p
  have lt : l < 2*k+1 := by
    by_contra! ge
    have ne : l ≠ 2*k+1 := by intro e; rw [e] at cycle; contradiction
    have len : 2*k+3 ≤ l := by omega
    have minimal (j : ℕ) (hj : 17 ≤ j) (small : j < l) (o : j%2 = 1) (cy : Occurs G S j) :
        False := (Nat.find_min long small) ⟨hj,o,cy⟩
    have bad := seedBudget G (s:=17) (by decide) (by decide) (by omega) odd
      (by omega) block cycle minimal
    have ex := Nat.mul_le_mul_left k ht
    have prod := Nat.mul_le_mul_right (l-43) hk
    have back := congrArg (fun x => k*x) (Nat.sub_add_cancel (by omega : 43 ≤ l))
    rw [Nat.mul_add] at back
    omega
  obtain ⟨j,a,b,c,d,e⟩ := two_step_gap (Occurs G S) lt (by omega) cycle avoid
  exact ⟨j,by omega,b,by omega,d,e⟩
private theorem singleton {z a m : ℕ} (hm : 2*k ≤ m) (ha : z+a ≤ m) :
    a * min k z + k*k ≤ k*m := by
  have ha' : a + min k z ≤ m := by omega
  have h := Nat.mul_le_mul_left (min k z) ha'
  have h' := Nat.mul_le_mul_right (m-(k+min k z)) (show min k z ≤ k by omega)
  have h1 := congrArg (fun t => min k z * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  have h2 := congrArg (fun t => k * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  simp only [Nat.mul_add] at h h1 h2
  rw [Nat.mul_comm a]
  rw [Nat.mul_comm k (min k z)] at h2
  omega
private theorem norm {m t : ℕ} (hm : m + l + k*t ≤ 8*k+1)
    (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hk : 53 ≤ k) :
    l*m + k*m + k*(l-(k+1)) + (k+1)*(k*t) + (k+1)*19 ≤
      k*k + (k+1)*(18*k) ∧
    l*m + k*m + k*(l-(k+1)) + (k+1)*(k*t) ≤
      k*k + (k+1)*(7*k+8*l) := by
  have H := Nat.mul_le_mul_left (l+k) hm
  have I := Nat.mul_le_mul_right (k*t) (show k+1 ≤ l+k by omega)
  have K := Nat.mul_le_mul_left k (show l-(k+1) ≤ k-2 by omega)
  have B := congrArg (fun t => k*t) (Nat.sub_add_cancel (show 2 ≤ k by omega))
  have P : 7*k*l + l + k + 2 ≤ l*l + 10*k*k := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hu
    have x := Nat.mul_le_mul_left a (show l ≤ 5*k+2 by omega)
    have y := congrArg (fun t => t*l) ha
    have z := congrArg (fun t => t*k) ha
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul,Nat.mul_comm l k] at y z x ⊢
    rw [Nat.mul_comm a l] at y
    rw [Nat.mul_comm a k] at z
    rw [Nat.mul_comm a l,Nat.mul_left_comm a 5 k,Nat.mul_comm a k] at x
    omega
  have Q := Nat.mul_le_mul_left k (show l-(k+1) ≤ l by omega)
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one,Nat.one_mul,
    Nat.mul_left_comm l 8,Nat.mul_left_comm k 8,Nat.mul_left_comm k 18,
    Nat.mul_left_comm k 7,Nat.mul_comm l k] at H I P B ⊢
  omega
theorem deficit53 (hk : 53 ≤ k) (ht : t ≤ 1)
    (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    k*l+19 < edges G C + 18*k ∧ k*l < edges G C + 7*k + 8*l ∧
    (#(S \ C) ≤ 2*k → k*l < edges G C + 8*k) := by
  let U := S \ C
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have m := (demands G h sub (by omega)).1
  rw [hC] at m
  have demand := Nat.mul_lt_mul_of_pos_left m (show 0 < k+1 by omega)
  have a := retainedSupport G (by omega) hC sub cycle avoid k
  have c := exceptionCost G (by omega) hC sub cycle avoid (by omega : l ≤ 2*k+1)
    (b:=l) (fun x _ => (card_le_card (filter_subset ..)).trans hC.le)
  have exc := Nat.mul_le_mul_left k c
  have counts_le : counts G C U 0 + counts G C U 1 ≤ #U := by
    unfold counts
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
    · rw [Finset.disjoint_left]
      intro x p q
      have v := (mem_filter.mp p).2
      have w := (mem_filter.mp q).2
      omega
  let M := max #U (2*k)
  have w := Nat.mul_le_mul_left k ht
  have um : #U ≤ M := le_max_left _ _
  have j := singleton (k:=k) (show 2*k ≤ M from le_max_right _ _) (counts_le.trans um)
  have ml := Nat.mul_le_mul_left l um
  have bound : M+l+k*t ≤ 8*k+1 := by unfold M; omega
  obtain ⟨e,f⟩ := norm (m:=M) (t:=t) bound hl hu hk
  refine ⟨?_,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=k+1)
    simp only [Nat.mul_add] at demand ⊢
    unfold U at *
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a:=k+1)
    rw [Nat.mul_add (k+1) (edges G C + 7*k),Nat.mul_add (k+1) (edges G C)]
    rw [Nat.mul_add (k+1) (7*k)] at f
    rw [Nat.mul_add (k+1) (k*l),Nat.mul_add (k+1) (_ + _) (k*t),
      Nat.mul_add (k+1) (edges G C)] at demand
    unfold U at *
    omega
  · intro su
    have len : M = 2*k := max_eq_right su
    rw [len] at ml j
    have ll := Nat.mul_le_mul_right (2*k) hu
    have ex := Nat.mul_le_mul_left k (show l-(k+1) ≤ k by omega)
    have paid := Nat.mul_le_mul_left (k+1) w
    apply Nat.lt_of_mul_lt_mul_left (a:=k+1)
    rw [Nat.mul_add (k+1) (edges G C)]
    rw [Nat.mul_add (k+1) (k*l),Nat.mul_add (k+1) (_ + _) (k*t),
      Nat.mul_add (k+1) (edges G C)] at demand
    rw [Nat.mul_one] at paid
    rw [Nat.add_mul k 1 k,Nat.one_mul] at paid
    rw [Nat.add_mul k 1 (8*k),Nat.one_mul,Nat.mul_left_comm k 8]
    simp only [Nat.add_mul, Nat.mul_assoc,Nat.one_mul,Nat.mul_left_comm k 2,
      Nat.mul_left_comm l 2] at ll ml j
    unfold U at *
    omega
private theorem shortNumeric {e : ℕ} (hk : 53 ≤ k) (hl : 17 ≤ l)
    (half : 2*e + l ≤ l*l) (a : k*l+19 < e + 18*k)
    (b : k*l < e + 7*k + 8*l) : 2*k ≤ l+20 := by
  by_contra! bad
  by_cases h : l ≤ k
  · have x := Nat.mul_le_mul_left (l-17) h
    have p := congrArg (fun z => z*l) (Nat.sub_add_cancel hl)
    have q := congrArg (fun z => z*k) (Nat.sub_add_cancel hl)
    have w := Nat.mul_le_mul_right (l-17) hk
    rw [Nat.add_mul] at p q
    rw [Nat.mul_comm l k] at q
    rw [Nat.mul_comm k] at w
    omega
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show l+21 ≤ 2*k by omega)
    have gap := Nat.mul_le_mul_right r (show 22 ≤ l by omega)
    have eq := congrArg (fun z => z*l) hr
    rw [Nat.mul_comm l r] at gap
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2] at eq
    omega
private theorem edgePair (C : Finset V) : 2*edges G C + #C ≤ #C * #C := by
  have bd := bound_edges G C
  unfold pairs at bd
  rw [Nat.mul_sub,Nat.mul_one] at bd
  by_cases p : 0 < #C
  · have := Nat.mul_le_mul_left #C p
    rw [Nat.mul_one] at this
    omega
  · simp [show #C = 0 by omega] at bd ⊢
    exact bd
theorem dense53 (hk : 53 ≤ k) (ht : t ≤ 1)
    (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    ∃ D ⊆ C, 2*k ≤ #D+20 ∧ (∀ x ∈ D, k < d G D x) := by
  obtain ⟨a,b,g⟩ := deficit53 G hk ht cap h hl hu hC sub cycle avoid
  have p := edgePair G C
  rw [hC] at p
  have len := shortNumeric hk hl p a b
  suffices ∀ W : Finset V, 2*k ≤ #W+20 → k * #W + 19 < edges G W + 18*k →
      ∃ D ⊆ W, 2*k ≤ #D+20 ∧ (∀ x ∈ D, k < d G D x) from
    this C (by omega) (by rw [hC]; exact a)
  intro W
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro w e
    by_cases good : ∀ x ∈ W, k < d G W x
    · exact ⟨W,Subset.rfl,w,good⟩
    push Not at good
    obtain ⟨x,hx,low⟩ := good
    have pe := EvenCore.peel G (singleton_subset_iff.mpr hx)
    rw [sdiff_singleton_eq_erase,sum_singleton] at pe
    have card := card_erase_add_one hx
    rw [← card, Nat.mul_add, Nat.mul_one] at e
    have len' : 2*k ≤ #(W.erase x)+20 := by
      by_contra! bad
      have eq : #(W.erase x)+21 = 2*k := by omega
      have q := congrArg (fun z => z * #(W.erase x)) eq
      rw [Nat.add_mul,Nat.mul_assoc 2] at q
      have d := edgePair G (W.erase x)
      omega
    obtain ⟨D,s,r,t⟩ := ih _ (erase_ssubset hx) len' (by omega)
    exact ⟨D,s.trans (erase_subset ..),r,t⟩
theorem denseSmall53 (small : #(S \ C) ≤ 2*k) (hk : 53 ≤ k) (ht : t ≤ 1)
    (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    ∃ D ⊆ C, 2*k ≤ #D+7 ∧ (∀ x ∈ D, k < d G D x) := by
  obtain ⟨a,b,g⟩ := deficit53 G hk ht cap h hl hu hC sub cycle avoid
  have p := edgePair G C
  rw [hC] at p
  have len : 2*k ≤ l+7 := by
    by_contra! bad
    have sp := g small
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show l+8 ≤ 2*k by omega)
    have gap := Nat.mul_le_mul_right r (show 9 ≤ l by omega)
    have eq := congrArg (fun z => z*l) hr
    rw [Nat.mul_comm l r] at gap
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2] at eq
    omega
  suffices ∀ W : Finset V, 2*k ≤ #W+7 → k * #W + 0 < edges G W + 8*k →
      ∃ D ⊆ W, 2*k ≤ #D+7 ∧ (∀ x ∈ D, k < d G D x) from
    this C (by omega) (by rw [hC]; exact g small)
  intro W
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro w e
    by_cases good : ∀ x ∈ W, k < d G W x
    · exact ⟨W,Subset.rfl,w,good⟩
    push Not at good
    obtain ⟨x,hx,low⟩ := good
    have pe := EvenCore.peel G (singleton_subset_iff.mpr hx)
    rw [sdiff_singleton_eq_erase,sum_singleton] at pe
    have card := card_erase_add_one hx
    rw [← card, Nat.mul_add, Nat.mul_one] at e
    have len' : 2*k ≤ #(W.erase x)+7 := by
      by_contra! bad
      have eq : #(W.erase x)+8 = 2*k := by omega
      have q := congrArg (fun z => z * #(W.erase x)) eq
      rw [Nat.add_mul,Nat.mul_assoc 2] at q
      have d := edgePair G (W.erase x)
      omega
    obtain ⟨D,s,r,t⟩ := ih _ (erase_ssubset hx) len' (by omega)
    exact ⟨D,s.trans (erase_subset ..),r,t⟩
private theorem lowPay {a b r : ℕ} (hk : 53 ≤ k) (hu : l+1 ≤ 2*k)
    (small : a ≤ (l+2)/3) (ret : 2 ≤ a → b = r) :
    (k+5)*a ≤ (k+5)*(1 + if a+b ≤ k then k else 0) + 3*(a*(r+1)) := by
  by_cases weak : a+b ≤ k
  · rw [if_pos weak]
    have := Nat.mul_le_mul_left (k+5) (show a ≤ 1+k by omega)
    omega
  rw [if_neg weak,add_zero,mul_one]
  by_cases light : a ≤ 1
  · have := Nat.mul_le_mul_left (k+5) light
    omega
  have le := Nat.mul_le_mul_right a (show k+5 ≤ 3*(r+1) by have := ret (by omega); omega)
  rw [Nat.mul_assoc, Nat.mul_comm (r+1)] at le
  omega
theorem lows53 (hk : 53 ≤ k) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    {L : Finset V} (ls : L ⊆ S \ C) (low : ∀ x ∈ L, d G C x ≤ (l+2)/3) :
    2 * OddGeneral.contacts G C L ≤ 2*(#L + k) + (min k 54-42)*#(S \ C) := by
  let U := S \ C
  let R := retained G (d G C)
  have law (x : V) (hx : x ∈ L) :
      (k+5)*d G C x ≤ (k+5)*(1 + if d G S x ≤ k then k else 0) +
        3*(d G C x*(d R U x + 1)) := by
    rw [split_d G sub x]
    apply lowPay hk hu (low x hx)
    intro h
    change #(U.filter (G.Adj x)) = #(U.filter (R.Adj x))
    congr 1
    ext y
    rw [mem_filter,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have a := sum_le_sum law
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const, smul_eq_mul,mul_one] at a
  have wt : #(L.filter fun x => d G S x ≤ k) ≤ 1 :=
    (card_le_card (filter_subset_filter _ (ls.trans sdiff_subset))).trans weak
  have wx := Nat.mul_le_mul_right k wt
  have raw : (∑ x ∈ L, d G C x * (d R U x + 1)) ≤ l * #U :=
    (sum_le_sum_of_subset_of_nonneg ls (fun _ _ _ => Nat.zero_le _)).trans
      (chargeAll G (by omega) hC sub cycle avoid)
  have factor : 6*l ≤ (k+5)*(min k 54-42) := by
    by_cases e : k ≤ 54
    · rw [min_eq_left e]
      have h := Nat.mul_le_mul_left (k-42) (show 58 ≤ k+5 by omega)
      rw [Nat.mul_comm (k-42) (k+5)] at h
      omega
    · rw [min_eq_right (by omega),show 54-42 = (12 : ℕ) by decide]
      omega
  have fac := Nat.mul_le_mul_right #U factor
  rw [Nat.mul_assoc,Nat.mul_assoc] at fac
  have cash := Nat.mul_le_mul_left (k+5)
    (Nat.add_le_add_left (show #(L.filter fun x => d G S x ≤ k) * k ≤ k by omega) #L)
  apply Nat.le_of_mul_le_mul_left (c:=k+5) _ (by omega)
  rw [Nat.mul_add, Nat.mul_left_comm (k+5) 2, Nat.mul_left_comm (k+5) 2]
  unfold OddGeneral.contacts
  change 2 * ((k+5) * ∑ x ∈ L, d G C x) ≤
    2 * ((k+5)*(#L+k)) + (k+5)*((min k 54-42)*#U)
  omega
theorem highs53 (hl : 17 ≤ l) (odd : l%2 = 1)
    (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    {H : Finset V} (hs : H ⊆ S \ C) (high : ∀ x ∈ H, (l+2)/3 < d G C x) :
    2 * #H ≤ #(S \ C) + 4 ∧ OddGeneral.contacts G C H ≤ k * #H + k ∧
    edges G (S \ C) ≤ edges G ((S \ C) \ H) + #(S \ C) := by
  let X := H.filter fun x => k < d G C x
  let Y := S.filter fun x => d G S x ≤ k
  let Q := H \ (X ∪ Y)
  have small : #X ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨p,a⟩ := mem_filter.mp hx
    obtain ⟨q,b⟩ := mem_filter.mp hy
    by_contra ne
    have := pair_cap G (by omega) hC sub cycle avoid x (hs p) y (hs q) ne
    omega
  have qs : Q ⊆ S \ C := sdiff_subset.trans hs
  have bound (x : V) (hx : x ∈ Q) : d G C x ≤ k ∧ k < d G S x := by
    obtain ⟨p,a⟩ := mem_sdiff.mp hx
    have s := (mem_sdiff.mp (hs p)).1
    simp [X,Y,p,s] at a
    exact a
  have half := halfCount G (by omega) odd hu hC sub cycle avoid qs
    (fun x hx => high x (mem_sdiff.mp hx).1) (fun x hx => (bound x hx).1)
    (fun x hx => (bound x hx).2)
  have cover : H ⊆ Q ∪ (X ∪ Y) := by
    intro x hx; by_cases m : x ∈ X ∪ Y
    · exact mem_union_right _ m
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,m⟩)
  have z := (card_le_card cover).trans (card_union_le _ _)
  have u := card_union_le X Y
  change #Y ≤ 1 at weak
  have total : OddGeneral.contacts G C H ≤ k * #H + k := by
    have pay (x : V) (_ : x ∈ H) : d G C x ≤ k + if k < d G C x then k else 0 := by
      have le : d G C x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
      split <;> omega
    have val := sum_le_sum pay
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      Nat.mul_comm #H k] at val
    have m := Nat.mul_le_mul_right k small
    change OddGeneral.contacts G C H ≤ k * #H + #X*k at val
    omega
  exact ⟨by omega,total,(EvenCore.peel G hs).trans
    (Nat.add_le_add_left (highDegreeSum G (by omega) hC sub cycle avoid hs high) _)⟩
theorem sumPair {U : Finset V} (um : 2 ≤ #U)
    (cap : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → d G C x + d G C y ≤ 2*k) :
    OddGeneral.contacts G C U ≤ k * #U := by
  by_cases h : ∃ x ∈ U, k < d G C x
  · obtain ⟨x,hx,big⟩ := h
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(U.erase x) by rw [card_erase_of_mem hx]; omega)
    obtain ⟨yx,yu⟩ := mem_erase.mp hy
    have both := cap x hx y yu yx.symm
    have p : (∑ z ∈ (U.erase x).erase y, d G C z) ≤ k * #((U.erase x).erase y) := by
      calc
        _ ≤ ∑ _ ∈ (U.erase x).erase y, k := by
          apply sum_le_sum
          intro z hz
          obtain ⟨ne,zu⟩ := mem_erase.mp (mem_of_mem_erase hz)
          have := cap x hx z zu ne.symm
          omega
        _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
    unfold OddGeneral.contacts
    rw [← add_sum_erase _ _ hx,← add_sum_erase _ _ hy,
      ← card_erase_add_one hx,← card_erase_add_one hy,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega
  push Not at h
  exact (sum_le_sum h).trans (by rw [sum_const,smul_eq_mul,Nat.mul_comm])
private theorem cycleDeficit (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l) :
    edges G C + 2*k ≤ k*l+1 := by
  have h := edgePair G C
  rw [hC] at h
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hu
  have gap := Nat.mul_le_mul_right r (show 2 ≤ l by omega)
  have eq := congrArg (fun z => z*l) hr
  rw [Nat.mul_comm l r] at gap
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2] at eq
  omega
theorem minExterior53 (hk : 53 ≤ k) (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (h : blockStrict G k t S)
    (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) : 10 ≤ #(S \ C) := by
  by_contra! bad
  let U := S \ C
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have all := (demands G h sub (by omega)).2
  have le : OddGeneral.contacts G C U ≤ k * #U := by
    refine sumPair G (by omega) ?_
    intro x hx y hy ne
    exact (pair_cap G (by omega) hC sub cycle avoid x hx y hy ne).trans hu
  have ec := cycleDeficit G hl hu hC
  have eu := edgePair G U
  have sq := Nat.mul_le_mul (show #U ≤ 9 by exact Nat.le_of_lt_succ bad) (show #U ≤ 9 by exact Nat.le_of_lt_succ bad)
  have wt := Nat.mul_le_mul_left k ht
  rw [← card, Nat.mul_add] at all
  unfold U at *
  omega
private theorem margin {m a h q : ℕ} (hk : 53 ≤ k) (split : a+h = m)
    (ma : 10 ≤ m) (half : 2*h ≤ m+4)
    (choice : q = 11 ∨ (q = 37 ∧ 2*k ≤ m)) :
    (min k 54-42)*m + 2*(a+k) + 2*(k*h+k) + 2*(q*a+m) ≤ 2*(k*m) + 2*k - 2 := by
  have eq := congrArg (fun x => k*x) split
  rw [Nat.mul_add] at eq
  by_cases lo : k = 53
  · subst k
    rw [show min 53 54-42 = (11 : ℕ) by decide]
    rcases choice with rfl|⟨rfl,_⟩ <;> omega
  have big := Nat.mul_le_mul_left (a-1) (show 54 ≤ k by omega)
  rw [Nat.mul_comm (a-1) k,Nat.mul_sub,Nat.mul_one] at big
  rw [min_eq_right (by omega),show 54-42 = (12 : ℕ) by decide]
  have ma' := Nat.mul_le_mul_left k (show 1 ≤ a by omega)
  rw [Nat.mul_one] at ma'
  rcases choice with rfl|⟨rfl,_⟩ <;> omega
theorem exterior53 (hk : 53 ≤ k) (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (h : blockStrict G k t S)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (hl : 17 ≤ l) (odd : l%2 = 1) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {q : ℕ} (choice : q = 11 ∨ (q = 37 ∧ 2*k ≤ #(S \ C))) :
    ∃ L ⊆ S \ C, q * #L < edges G L := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have parts : #L + #H = #U := card_sdiff_add_card_eq_card hs
  have m : 10 ≤ #U := minExterior53 G hk ht size h hl hu hC sub cycle avoid
  obtain ⟨a,b,c⟩ := highs53 G hl odd hu hC sub cycle avoid weak hs
    (fun x hx => (mem_filter.mp hx).2)
  have d := lows53 G hk hl hu hC sub cycle avoid weak ls (by
    intro x hx
    obtain ⟨p,o⟩ := mem_sdiff.mp hx
    exact Nat.le_of_not_gt (fun e => o (mem_filter.mpr ⟨p,e⟩)))
  have num := margin hk parts m a choice
  have e : OddGeneral.contacts G C L + OddGeneral.contacts G C H =
      OddGeneral.contacts G C U := sum_sdiff hs
  have ec := cycleDeficit G hl hu hC
  have all := (demands G h sub (by omega)).2
  have wt := Nat.mul_le_mul_left k ht
  rw [← card,Nat.mul_add] at all
  refine ⟨L,ls,?_⟩
  by_contra! low
  change edges G U ≤ edges G L + #U at c
  unfold U at *
  omega
private theorem maximalPath {L : Finset V} {q : ℕ}
    (degree : ∀ y ∈ L, q < d G L y)
    (x : V) (xs : List V) (inside : ∀ y ∈ x::xs, y ∈ L)
    (nd : (x::xs).Nodup) (chain : (x::xs).IsChain G.Adj) :
    ∃ n, q+2 ≤ n ∧ Occurs G L n := by
  obtain ⟨y,hy,out⟩ := exists_mem_notMem_of_card_lt_card
    (s:=(xs.take q).toFinset) (t:=N G L x) (by
      rw [List.toFinset_card_of_nodup (show (xs.take q).Nodup from (List.nodup_cons.mp nd).2.take),List.length_take]
      exact lt_of_le_of_lt (min_le_left _ _) (degree x (inside _ (by simp))))
  obtain ⟨yl,adj⟩ := mem_filter.mp hy
  by_cases p : y ∈ xs
  · obtain ⟨i,hi,yi⟩ := List.getElem_of_mem p
    have le : q ≤ i := by
      by_contra! small
      have ex : i < (xs.take q).length := by rw [List.length_take]; omega
      apply out
      rw [List.mem_toFinset,← yi,← List.getElem_take (h:=ex)]
      exact List.getElem_mem _
    let w := fun i : ℕ => (x::xs)[i]?.getD x
    have get (j : ℕ) (hj : j < (x::xs).length) : w j = (x::xs)[j] := by
      simp [w,List.getElem?_eq_getElem hj]
    have len : (x::xs).length = xs.length+1 := rfl
    refine ⟨i+2,by omega,occurs_nat G (w:=w) ?_ ?_ ?_ ?_⟩
    · intro j hj
      rw [get _ (by omega)]
      exact inside _ (List.getElem_mem _)
    · intro j t hj ht eq
      rw [get _ (by omega),get _ (by omega)] at eq
      exact nd.getElem_inj_iff.mp eq
    · intro j hj
      rw [get _ (by omega),get _ (by omega)]
      exact chain.getElem j (by omega)
    · rw [show i+2-1 = i+1 by omega,get _ (by omega),get _ (by omega)]
      simpa [yi] using adj.symm
  have dist : y ∉ x::xs := by simp [p,adj.ne.symm]
  have sub : (y::x::xs).toFinset ⊆ L := by
    intro v hv
    rcases List.mem_cons.mp (List.mem_toFinset.mp hv) with rfl|m
    · exact yl
    exact inside v m
  have nd' := List.nodup_cons.mpr ⟨dist,nd⟩
  exact maximalPath degree y (x::xs) (fun v hv => sub (List.mem_toFinset.mpr hv))
    nd' (List.isChain_cons_cons.mpr ⟨adj.symm,chain⟩)
termination_by #L - (x::xs).length
decreasing_by
  have m := card_le_card sub
  rw [List.toFinset_card_of_nodup nd',List.length_cons] at m
  rw [List.length_cons]; omega
theorem cycleFromDensity {L : Finset V} {q : ℕ} (h : q * #L < edges G L) :
    ∃ n, q+2 ≤ n ∧ Occurs G L n := by
  obtain ⟨T,s,t,e⟩ := optimize G L q
  have ne : T.Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no] at e
    simp [edges] at e
    unfold edges at h
    omega
  obtain ⟨x,hx⟩ := ne
  obtain ⟨n,lo,f,fi,fm,fe⟩ := maximalPath G (strict_degree G t)
    x [] (by simpa) (by simp) (by simp)
  exact ⟨n,lo,f,fi,fun i => s (fm i),fe⟩
theorem denseAndCycle53 (hk : 53 ≤ k) (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (long : ∃ j, 17 ≤ j ∧ j%2 = 1 ∧ Occurs G S j)
    (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ D ⊆ S, ∃ r, #D+r = 2*k+1 ∧ 2 ≤ r ∧ r ≤ 21 ∧
      (∀ x ∈ D, k < d G D x) ∧ ∃ n, 13 ≤ n ∧ 2*r ≤ n+3 ∧ Occurs G (S \ D) n := by
  obtain ⟨l,hl,hi,odd,c,missing⟩ := seed17 G (by omega) (by omega) ht h long avoid
  obtain ⟨f,fi,fm,fe⟩ := c
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  have hu : l+1 ≤ 2*k := by omega
  have split : ∃ q : ℕ, (q = 11 ∨ q = 37 ∧ 2*k ≤ #(S \ C)) ∧
      ∃ D ⊆ C, 2*k ≤ #D+20 ∧ 2*(2*k+1) ≤ 2*#D+q+5 ∧ (∀ x ∈ D, k < d G D x) := by
    by_cases small : #(S \ C) ≤ 2*k
    · obtain ⟨D,s,m,a⟩ := denseSmall53 G small hk ht cap h hl hu hC sub cycle missing
      exact ⟨11,.inl rfl,D,s,by omega,by omega,a⟩
    obtain ⟨D,s,m,a⟩ := dense53 G hk ht cap h hl hu hC sub cycle missing
    exact ⟨37,.inr ⟨rfl,by omega⟩,D,s,m,by omega,a⟩
  obtain ⟨q,choice,D,s,m,b,a⟩ := split
  obtain ⟨L,ls,d⟩ := exterior53 G hk ht size h weak hl odd hu hC sub cycle missing choice
  obtain ⟨n,lo,g,gi,gm,ge⟩ := cycleFromDensity G d
  have small := card_le_card s
  refine ⟨D,s.trans sub,2*k+1-#D,by omega,by omega,by omega,a,n,by omega,by omega,g,gi,?_,ge⟩
  intro i
  obtain ⟨is,ic⟩ := mem_sdiff.mp (ls (gm i))
  exact mem_sdiff.mpr ⟨is,fun e => ic (s e)⟩
end Erdos556.OddFinite
end

-- LevelsClosure
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {C S : Finset V} {n : Nat}
def Loose (C S : Finset V) (n : Nat) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
    ∀ i, G.Adj (f i) (f (next i)) ∨ (f i ∈ C ∧ f (next i) ∈ C)
def allowed (T : Finset (V × V)) (x y : V) :=
  G.Adj x y ∨ (x,y) ∈ T ∨ (y,x) ∈ T
omit [DecidableEq V] in
theorem allows_symm {T : Finset (V × V)} {x y : V} (h : allowed G T x y) :
    allowed G T y x := h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
private def flipAt (i : Fin n) (k : Fin n) : Fin n :=
  ⟨if k.val ≤ i.val then k.val else i.val + n - k.val, by split <;> omega⟩
private theorem flipInj (i : Fin n) : Function.Injective (flipAt i) := by
  intro k j e
  have h := congrArg Fin.val e
  simp only [flipAt] at h
  apply Fin.ext
  split_ifs at h <;> omega
private theorem next_inj : Function.Injective (@next n) := by
  intro i j eq
  have e := congrArg Fin.val eq
  apply Fin.ext
  by_cases a : i.val+1 < n
  · rw [next_val_of_lt a] at e
    by_cases b : j.val+1 < n
    · rw [next_val_of_lt b] at e; omega
    · rw [next_val_of_last (by omega)] at e; omega
  · rw [next_val_of_last (by omega)] at e
    by_cases b : j.val+1 < n
    · rw [next_val_of_lt b] at e; omega
    · omega
omit [DecidableEq V] in
private theorem flipCycle (T : Finset (V × V)) (v : Fin n → V)
    (a b i : Fin n) (ha : a.val = 0) (hb : b.val+1 = n)
    (hi : i.val+1 < n)
    (p : ∀ j, j.val+1 < n → allowed G T (v j) (v (next j)))
    (ib : G.Adj (v i) (v b)) (ai : G.Adj (v a) (v (next i))) :
    ∀ j, allowed G T (v (flipAt i j)) (v (flipAt i (next j))) := by
  intro j
  by_cases hj : j.val+1 < n
  · have nj := next_val_of_lt hj
    rcases lt_trichotomy j.val i.val with h|h|h
    · rw [show flipAt i j = j by apply Fin.ext; simp only [flipAt]; split <;> omega,
          show flipAt i (next j) = next j by apply Fin.ext; simp only [flipAt]; split <;> omega]
      exact p _ hj
    · have e := Fin.ext h
      rw [show flipAt i j = i by apply Fin.ext; simp only [flipAt]; split <;> omega,
          show flipAt i (next j) = b by apply Fin.ext; simp only [flipAt]; split <;> omega]
      exact Or.inl ib
    · have h' : (flipAt i (next j)).val + 1 < n := by
        simp only [flipAt]; split <;> omega
      have eq : flipAt i j = next (flipAt i (next j)) := by
        apply Fin.ext
        rw [next_val_of_lt h']
        simp only [flipAt]; split_ifs <;> omega
      rw [eq]
      exact allows_symm G (p _ h')
  · have nj := next_val_of_last (show j.val+1=n by omega)
    rw [show flipAt i j = next i by
          apply Fin.ext; rw [next_val_of_lt hi]; simp only [flipAt]; split <;> omega,
        show flipAt i (next j) = a by apply Fin.ext; simp only [flipAt]; split <;> omega]
    exact Or.inl ai.symm
variable [DecidableRel G.Adj]
private theorem count_indices (x : V) (f : Fin n → V) (inj : Function.Injective f)
    (mem : ∀ i, f i ∈ S) (size : #S = n) :
    #(univ.filter fun i => G.Adj x (f i)) = d G S x := by
  have sub : univ.image f ⊆ S := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem i
  have eq : S = univ.image f := (eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,size])).symm
  unfold d N
  rw [eq,filter_image,card_image_of_injective _ inj]
def Ore (C S : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ G.Adj x y →
    #S ≤ d G C x + d G C y ∨
      (∃ z ∈ S, z ∉ C ∧ (∀ w ∈ C, ¬ G.Adj z w) ∧ #S ≤ d G C x + d G C y + 2)
private theorem count_core (x : V) (f : Fin n → V) (inj : Function.Injective f)
    (mem : ∀ i, f i ∈ S) (size : #S = n) (sub : C ⊆ S) :
    #(univ.filter fun i => f i ∈ C ∧ G.Adj x (f i)) = d G C x := by
  have subf : univ.image f ⊆ S := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem i
  have eq : S = univ.image f := (eq_of_subset_of_card_le subf (by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,size])).symm
  have eq' : N G C x = S.filter (fun u => u ∈ C ∧ G.Adj x u) := by
    ext u
    simp only [N,mem_filter]
    exact ⟨fun h => ⟨sub h.1,h⟩,fun h => h.2⟩
  unfold d
  rw [eq',eq,filter_image,card_image_of_injective _ inj]
private theorem pivot (v : Fin n → V) (vi : Function.Injective v)
    (vm : ∀ i, v i ∈ S) (size : #S = n) (sub : C ⊆ S)
    (ore : Ore G C S) (hn : 2 ≤ n) (a b : Fin n)
    (ha : a.val = 0) (hb : b.val+1 = n)
    (va : v a ∈ C) (vb : v b ∈ C) (no : ¬ G.Adj (v b) (v a))
    (step : ∀ j, G.Adj (v j) (v (next j)) ∨ (v j ∈ C ∧ v (next j) ∈ C)) :
    ∃ i : Fin n, i.val+1 < n ∧ G.Adj (v i) (v b) ∧ G.Adj (v a) (v (next i)) := by
  let A := univ.filter fun i => v i ∈ C ∧ G.Adj (v b) (v i)
  let B := univ.filter fun i => v (next i) ∈ C ∧ G.Adj (v a) (v (next i))
  have cntA : #A = d G C (v b) := count_core G _ v vi vm size sub
  have cntB : #B = d G C (v a) :=
    count_core G _ (v ∘ next) (vi.comp next_inj) (fun _ => vm _) size sub
  have endpt : next b = a := Fin.ext ((next_val_of_last hb).trans ha.symm)
  have bn : b ∉ A ∪ B := by simp [A,B,endpt]
  by_cases some : (A ∩ B).Nonempty
  · obtain ⟨i,hi⟩ := some
    obtain ⟨ai,bi⟩ := mem_inter.mp hi
    have ib : i ≠ b := fun h => bn (h ▸ mem_union_left B ai)
    exact ⟨i,by omega,(mem_filter.mp ai).2.2.symm,(mem_filter.mp bi).2.2⟩
  have eq := card_union_add_card_inter A B
  rw [not_nonempty_iff_eq_empty.mp some,card_empty,cntA,cntB] at eq
  have bsize := card_le_univ (insert b (A ∪ B))
  rw [card_insert_of_notMem bn,Fintype.card_fin] at bsize
  have ne : v b ≠ v a := fun h => (show b ≠ a by omega) (vi h)
  rcases ore _ vb _ va ne no with bound|⟨z,zs,zc,isol,bound⟩
  · omega
  have f : univ.image v = S := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ vi,card_univ,
      Fintype.card_fin,size])
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact vm _
  rw [← f] at zs
  obtain ⟨k,_,rfl⟩ := mem_image.mp zs
  have nk : v (next k) ∉ C := by
    intro h
    rcases step k with t|t
    · exact isol _ h t
    · exact zc t.1
  have bij := (Fintype.bijective_iff_injective_and_card (@next n)).mpr ⟨next_inj,rfl⟩
  obtain ⟨j,hj⟩ := bij.2 k
  have nj : v j ∉ C := by
    intro h
    have q := step j
    rw [hj] at q
    rcases q with t|t
    · exact isol _ h t.symm
    · exact zc t.2
  have kn : k ∉ insert b (A ∪ B) := by
    have kb : k ≠ b := by intro h; rw [h] at zc; contradiction
    simp [kb,A,B,zc,nk]
  have jn : j ∉ insert k (insert b (A ∪ B)) := by
    have jb : j ≠ b := by intro h; rw [h] at nj; contradiction
    have jk : j ≠ k := by intro h; subst k; exact next_ne_self hn j h.symm
    simp [jb,jk,A,B,nj,hj,zc]
  have csize := card_le_univ (insert j (insert k (insert b (A ∪ B))))
  rw [card_insert_of_notMem jn,card_insert_of_notMem kn,card_insert_of_notMem bn,
    Fintype.card_fin] at csize
  omega
theorem close_loose (size : #S = n) (sub : C ⊆ S) (ore : Ore G C S) (hn : 3 ≤ n)
    (seed : Loose G C S n) : Occurs G S n := by
  have : NeZero n := ⟨by omega⟩
  suffices ∀ T ⊆ C ×ˢ C, ∀ f : Fin n → V, Function.Injective f →
      (∀ i, f i ∈ S) → (∀ i, allowed G T (f i) (f (next i))) → Occurs G S n by
    obtain ⟨f,inj,mem,adj⟩ := seed
    exact this _ (Subset.refl _) f inj mem fun i =>
      (adj i).imp_right fun e => Or.inl (mem_product.mpr e)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ct f fi fm adj
    by_cases trueCycle : ∀ i, G.Adj (f i) (f (next i))
    · exact ⟨f,fi,fm,trueCycle⟩
    obtain ⟨k,hk⟩ := not_forall.mp trueCycle
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨n-1,by omega⟩
    have ha : a.val = 0 := rfl
    have hb : b.val+1 = n := by simp [b]; omega
    let v := fun i : Fin n => f (next k + i)
    have vi : Function.Injective v := fun _ _ e => add_left_cancel (fi e)
    have vm : ∀ i, v i ∈ S := fun i => fm _
    have vx : v b = f k := by
      have q : next k + b = k := by
        rw [next_eq_add_one (by omega),add_assoc]
        have e : (1:Fin n)+b = 0 := by
          apply Fin.ext
          rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega)]
          rw [show 1+b.val=n by omega,Nat.mod_self,Fin.val_zero]
        rw [e,add_zero]
      exact congrArg f q
    have vy : v a = f (next k) := by
      have e : a = 0 := Fin.ext ha
      simp [v,e]
    have vn : ¬ G.Adj (v b) (v a) := by rwa [vx,vy]
    have va : ∀ i, allowed G T (v i) (v (next i)) := by
      intro i
      have h := adj (next k + i)
      rw [next_eq_add_one (by omega) (next k + i),add_assoc,
        ← next_eq_add_one (by omega)] at h
      exact h
    have step (i : Fin n) : G.Adj (v i) (v (next i)) ∨
        (v i ∈ C ∧ v (next i) ∈ C) := by
      rcases va i with h|h|h
      · exact .inl h
      · exact .inr (mem_product.mp (ct h))
      · exact .inr (mem_product.mp (ct h)).symm
    have last : next b = a := Fin.ext ((next_val_of_last hb).trans ha.symm)
    have h := step b
    rw [last] at h
    obtain ⟨vb,vc⟩ := h.resolve_left vn
    obtain ⟨i,hi,ib,ai⟩ := pivot G v vi vm size sub ore (by omega) a b ha hb vc vb vn step
    let R := T.filter fun e => ¬ (e = (v b,v a) ∨ e = (v a,v b))
    have rs : R ⊆ T := filter_subset ..
    have proper : R ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨rs,?_⟩
      intro e
      have h := va b
      rw [last] at h
      rcases h.resolve_left vn with h|h
      · rw [← e] at h
        exact (mem_filter.mp h).2 (Or.inl rfl)
      · rw [← e] at h
        exact (mem_filter.mp h).2 (Or.inr rfl)
    have path (j : Fin n) (hj : j.val+1 < n) : allowed G R (v j) (v (next j)) := by
      have jb : v j ≠ v b := fun e => (show j ≠ b by omega) (vi e)
      have jn : v (next j) = v b → v j ≠ v a := by
        intro e e2
        have e1 := congrArg Fin.val (vi e)
        have e3 := congrArg Fin.val (vi e2)
        rw [next_val_of_lt hj] at e1; omega
      rcases va j with h|h|h
      · exact .inl h
      · refine .inr (.inl (mem_filter.mpr ⟨h,?_⟩))
        simp only [Prod.mk.injEq]
        grind
      · refine .inr (.inr (mem_filter.mpr ⟨h,?_⟩))
        simp only [Prod.mk.injEq]
        grind
    exact ih _ proper (rs.trans ct) (v ∘ flipAt i) (vi.comp (flipInj i))
      (fun _ => vm _) (flipCycle G R v a b i ha hb hi path ib ai)
theorem pairs_succ (m : Nat) : pairs (m+1) = pairs m + m := by
  unfold pairs
  rw [← Nat.choose_two_right,← Nat.choose_two_right,Nat.choose_succ_succ,Nat.choose_one_right]
  change m + m.choose 2 = m.choose 2 + m; omega
theorem edge_remove {x : V} (hx : x ∈ C) :
    edges G C ≤ edges G (C.erase x) + d G C x := by
  have h := split_edges G (singleton_subset_iff.mpr hx)
  have e := bound_edges G {x}
  have z : edges G {x} = 0 := Nat.eq_zero_of_le_zero (by simpa [pairs] using e)
  rw [z,sum_singleton,sdiff_singleton_eq_erase] at h
  have hi : d G (C.erase x) x ≤ d G C x :=
    card_le_card (filter_subset_filter _ (erase_subset ..))
  omega
theorem core_sum {l : Nat} (hl : 6 ≤ l) (hC : #C = l)
    (dense : pairs l - (l-4) < edges G C)
    (x : V) (hx : x ∈ C) (y : V) (hy : y ∈ C) (xy : x ≠ y) :
    l+2 ≤ d G C x + d G C y := by
  have h1 := edge_remove G hx
  have hy' : y ∈ C.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
  have h2 := edge_remove G hy'
  have hi : d G (C.erase x) y ≤ d G C y :=
    card_le_card (filter_subset_filter _ (erase_subset ..))
  have b := bound_edges G ((C.erase x).erase y)
  rw [card_erase_of_mem hy',card_erase_of_mem hx,hC] at b
  have pe : pairs l = pairs (l-1-1) + (l-1-1) + (l-1) := by
    rw [← pairs_succ,show l-1-1+1=l-1 by omega,← pairs_succ,show l-1+1=l by omega]
  omega
theorem close_two {l : Nat} (hl : 6 ≤ l) (hC : #C = l)
    (dense : pairs l - (l-4) < edges G C)
    (sub : C ⊆ S) {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y)
    (seed : Loose G C (insert x (insert y C)) (l+2)) : Occurs G S (l+2) := by
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  have size : #(insert x (insert y C)) = l+2 := by
    rw [card_insert_of_notMem (by simp [xy,xn]),card_insert_of_notMem yn,hC]
  have ore : Ore G C (insert x (insert y C)) := by
    intro r hr s hs ne _
    rw [size]; exact Or.inl (core_sum G hl hC dense r hr s hs ne)
  obtain ⟨f,fi,fm,fa⟩ := close_loose G size
    (Subset.trans (subset_insert ..) (subset_insert ..)) ore (by omega) seed
  exact ⟨f,fi,fun i => (insert_subset xs (insert_subset ys sub)) (fm i),fa⟩
def joins (C : Finset V) (x y : V) := G.Adj x y ∨ (x ∈ C ∧ y ∈ C)
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem order_list (L : List V) (nd : L.Nodup) (pos : L ≠ [])
    (mem : ∀ x ∈ L, x ∈ S) (path : L.IsChain (joins G C))
    (first : L.head pos ∈ C) (last : L.getLast pos ∈ C) :
    Loose G C S L.length := by
  refine ⟨L.get,List.nodup_iff_injective_get.mp nd,
    fun i => mem _ (List.get_mem L i),?_⟩
  intro i
  change joins G C (L.get i) (L.get (next i))
  by_cases e : i.val+1 < L.length
  · have h : next i = ⟨i.val+1,e⟩ := Fin.ext (next_val_of_lt e)
    rw [h]
    exact path.getElem _ e
  · have ni := next_val_of_last (show i.val+1 = L.length by omega)
    have ein : L.get i = L.getLast pos := by
      rw [List.getLast_eq_getElem, List.get_eq_getElem]
      congr 1;omega
    have enz : L.get (next i) = L.head pos := by
      rw [List.head_eq_getElem,List.get_eq_getElem]
      congr 1
    rw [ein,enz]
    exact Or.inr ⟨last,first⟩
omit [DecidableRel G.Adj] in
theorem loose_of_prefix (L : List V) (nd : L.Nodup) (pos : L ≠ [])
    (path : L.IsChain (joins G C)) (first : L.head pos ∈ C) (last : L.getLast pos ∈ C)
    (support : C ∪ L.toFinset = S) (sz : #S = n) : Loose G C S n := by
  let T := (C \ L.toFinset).toList
  have tm : ∀ x ∈ T, x ∈ C := fun x hx => (mem_sdiff.mp (mem_toList.mp hx)).1
  have all : (L ++ T).toFinset = S := by
    rw [List.toFinset_append,show T.toFinset=C \ L.toFinset from toList_toFinset _,← support]
    ext x
    simp
    grind
  have no : (L ++ T).Nodup := List.nodup_append.mpr ⟨nd,nodup_toList _,by
    intro x hx y hy eq
    subst y
    exact (mem_sdiff.mp (mem_toList.mp hy)).2 (List.mem_toFinset.mpr hx)⟩
  have non : L ++ T ≠ [] := by simp [pos]
  have len : (L ++ T).length = n := by rwa [← List.toFinset_card_of_nodup no,all]
  rw [← len]
  refine order_list G _ no non (fun x hx => all ▸ List.mem_toFinset.mpr hx) ?_ ?_ ?_
  · refine path.append ?_ ?_
    · exact List.isChain_iff_getElem.mpr fun i _ =>
        Or.inr ⟨tm _ (List.getElem_mem _),tm _ (List.getElem_mem _)⟩
    · intro x hx y hy
      have ex : x = L.getLast pos := by symm;simpa [List.getLast?_eq_getLast_of_ne_nil pos] using hx
      exact Or.inr ⟨ex.symm ▸ last,tm _ (List.mem_of_mem_head? hy)⟩
  · rw [List.head_append_of_ne_nil pos];exact first
  · by_cases he : T = []
    · simpa [he] using last
    · rw [List.getLast_append_of_ne_nil _ he]; exact tm _ (List.getLast_mem he)
end Erdos556.Levels
end

-- OddPaths
section
namespace Erdos556.OddPaths
open SimpleGraph Finset Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {D : Finset V} {x y : V} {q : Nat}
theorem circular (hn : 2 ≤ #D) (hd : ∀ u ∈ D, #D ≤ 2 * d G D u) :
    Occurs G D #D := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < #D by omega)
  have loose : Loose G D D #D := by
    refine loose_of_prefix G [u] (by simp) (by simp) (by simp) hu hu ?_ rfl
    ext z; simp; grind
  by_cases long : 3 ≤ #D
  · refine close_loose G rfl (Subset.refl _) ?_ long loose
    intro a ha b hb _ _
    have h := hd a ha
    have h' := hd b hb
    exact Or.inl (by omega)
  obtain ⟨f,fi,fm,_⟩ := loose
  refine ⟨f,fi,fm,?_⟩
  intro i
  have h := hd (f i) (fm i)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(N G D (f i)) by change 0 < d G D (f i); omega)
  obtain ⟨vm,av⟩ := mem_filter.mp hv
  have ne : f i ≠ f (next i) := fun e => next_ne_self hn i (fi e).symm
  have eq : D = {f i,f (next i)} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (fm i) (singleton_subset_iff.mpr (fm _))) ?_
    rw [card_pair ne]
    omega
  rw [eq] at vm
  have := (mem_insert.mp vm).resolve_left av.ne.symm
  rw [← mem_singleton.mp this]
  exact av
omit [DecidableEq V] in
theorem hit [NeZero q] (hc : #D = q)
    {f : Fin q → V} (fi : Function.Injective f) (fm : ∀ i, f i ∈ D)
    (high : q < d G D x + d G D y) (r : Nat) :
    ∃ i, G.Adj x (f i) ∧ G.Adj y (f (i + Fin.ofNat q r)) := by
  by_contra no
  have h : (∑ i : Fin q, ((if G.Adj x (f (i + Fin.ofNat q 0)) then 1 else 0) +
      (if G.Adj y (f (i + Fin.ofNat q r)) then 1 else 0))) ≤ ∑ _ : Fin q, 1 := by
    refine sum_le_sum fun i _ => ?_
    have nn : ¬(G.Adj x (f i) ∧ G.Adj y (f (i + Fin.ofNat q r))) := fun e => no ⟨i,e⟩
    simp only [Fin.ofNat_zero,add_zero]
    split_ifs <;> first | decide | exact False.elim (nn (by constructor <;> assumption))
  rw [sum_add_distrib,← EvenCore.row G hc fi fm x 0,← EvenCore.row G hc fi fm y r] at h
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  omega
theorem drop_degree (x : V) (z : V) :
    d G D x ≤ d G (D.erase z) x + 1 := by
  have sub : N G D x ⊆ insert z (N G (D.erase z) x) := by
    intro w hw
    obtain ⟨wd,xw⟩ := mem_filter.mp hw
    by_cases e : w = z
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨e,wd⟩,xw⟩))
  exact (card_le_card sub).trans (card_insert_le ..)
theorem own_drop (x : V) : d G (D.erase x) x = d G D x := by
  unfold d
  congr 1
  ext w
  simp only [N,mem_filter,mem_erase]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
theorem williamson (δ : ∀ u ∈ D, #D + 2 ≤ 2 * d G D u) (hx : x ∈ D) (hy : y ∈ D)
    (ne : x ≠ y) (lo : 3 ≤ q) (hi : q ≤ #D) :
    ∃ f : Fin q → V, Function.Injective f ∧ (∀ i, f i ∈ D) ∧
      f ⟨0,by omega⟩ = x ∧ f ⟨q-1,by omega⟩ = y ∧
      ∀ i j : Fin q, i.val + 1 = j.val → G.Adj (f i) (f j) := by
  let C := (D.erase x).erase y
  have cx : x ∉ C := by simp [C]
  have cy : y ∉ C := by simp [C]
  have cd : C ⊆ D := (erase_subset ..).trans (erase_subset ..)
  have sy : y ∈ D.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
  have cs : #C + 2 = #D := by
    unfold C;rw [card_erase_of_mem sy,card_erase_of_mem hx];omega
  have low : 2 ≤ #C := by
    have h := δ x hx
    have u : d G D x ≤ #(D.erase x) := by rw [← own_drop G x]; exact card_le_card (filter_subset ..)
    rw [card_erase_of_mem hx] at u
    omega
  have hd : ∀ u ∈ C, #C ≤ 2 * d G C u := by
    intro u hu
    have a := δ u (cd hu)
    have b := drop_degree G (D:=D) u x
    have e := drop_degree G (D:=D.erase x) u y
    unfold C at cs ⊢; omega
  have many : #C < d G C x + d G C y := by
    have a := δ x hx
    have b := δ y hy
    have e := drop_degree G (D:=D.erase x) x y
    rw [own_drop G x] at e
    have f := drop_degree G (D:=D) y x
    unfold C at cs ⊢; rw [own_drop G y]
    omega
  have : NeZero #C := ⟨by omega⟩
  obtain ⟨v,vi,vm,va⟩ := circular G low hd
  obtain ⟨i,ix,iy⟩ := hit G rfl vi vm many (q-3)
  let r := fun j : Nat => v (i + Fin.ofNat #C j)
  let w := fun j : Nat => if j = 0 then x else if j = q-1 then y else r (j-1)
  have outx (j) : r j ≠ x := fun h => cx (h ▸ (show r j ∈ C from vm _))
  have outy (j) : r j ≠ y := fun h => cy (h ▸ (show r j ∈ C from vm _))
  refine ⟨fun j => w j.val,?_,?_,by simp [w],by simp [w,show q-1≠0 by omega],?_⟩
  · intro j k e
    change w j.val = w k.val at e
    apply Fin.ext
    unfold w at e
    split_ifs at e
    · omega
    · exact False.elim (ne e)
    · exact False.elim (outx _ e.symm)
    · exact False.elim (ne e.symm)
    · omega
    · exact False.elim (outy _ e.symm)
    · exact False.elim (outx _ e)
    · exact False.elim (outy _ e)
    have h := congrArg Fin.val (add_left_cancel (vi e))
    change (j.val-1)%#C = (k.val-1)%#C at h
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
    omega
  · intro j
    change w j.val ∈ D
    unfold w
    split_ifs <;> first | exact hx | exact hy | exact cd (vm _)
  · intro j k e
    change G.Adj (w j.val) (w k.val)
    by_cases h : j.val = 0
    · have k1 : k.val = 1 := by omega
      simpa [w,r,h,k1,show 1 ≠ q-1 by omega] using ix
    by_cases h' : k.val = q-1
    · have hj : j.val-1 = q-3 := by omega
      simpa [w,r,h,show j.val ≠ q-1 by omega,show k.val ≠ 0 by omega,h',hj,
        show q-1 ≠ 0 by omega] using iy.symm
    have a := va (i + Fin.ofNat #C (j.val-1))
    rw [next_eq_add_one low,add_assoc,← EvenCore.ofSucc low,show j.val-1+1=k.val-1 by omega] at a
    simpa [w,r,h,h',show j.val ≠ q-1 by omega,show k.val ≠ 0 by omega] using a
end Erdos556.OddPaths
end

-- OddBlock
section
namespace Erdos556.OddBlock
open Finset SimpleGraph Six Levels OddGeneral
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S H A B X : Finset V} {k : Nat} {z w : V}
def OddIn (S : Finset V) := ∃ l : Nat, 3 ≤ l ∧ l % 2 = 1 ∧ Occurs G S l
def Piece (H S : Finset V) (z : V) :=
  S ⊆ H ∧ z ∈ S ∧ ∀ x ∈ S, x ≠ z → ∀ y ∈ H, G.Adj x y → y ∈ S
def NoCut (S : Finset V) :=
  ∀ z ∈ S, ∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B →
    A ∪ B = S.erase z → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b
omit [DecidableRel G.Adj] in
theorem odd_size (occ : OddIn G S) : 3 ≤ #S := by
  obtain ⟨l,hl,_,v,vi,vm,_⟩ := occ
  have sub : univ.image v ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact vm _
  have b := card_le_card sub
  rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin] at b
  omega
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem triangle {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : OddIn G S := by
  let L := [a,b,c]
  let f := fun i : Fin 3 => L.get ⟨i.val,i.isLt⟩
  have nd : L.Nodup := by simp [L,ab.ne,bc.ne,ca.ne.symm]
  refine ⟨3,by decide,by decide,f,fun _ _ e => Fin.ext
    (congrArg Fin.val (List.nodup_iff_injective_get.mp nd e)),?_,?_⟩
  · intro i;fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · intro i;fin_cases i
    · exact ab
    · exact bc
    · exact ca
theorem mantel (no : ¬OddIn G S) : 4 * edges G S ≤ #S * #S := by
  have localSum (x : V) (hx : x ∈ S) :
      (∑ y ∈ N G S x, (d G S x + d G S y)) ≤ ∑ _ ∈ N G S x, #S := by
    apply sum_le_sum
    intro y hy
    obtain ⟨hy,xy⟩ := mem_filter.mp hy
    have sep : Disjoint (N G S x) (N G S y) := by
      refine disjoint_left.mpr ?_
      intro z hz hz'
      obtain ⟨hz,xz⟩ := mem_filter.mp hz
      exact no (triangle G hx hy hz xy (mem_filter.mp hz').2 xz.symm)
    unfold d
    rw [← card_union_of_disjoint sep]
    exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  have c := sum_le_sum localSum
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at c
  rw [sum_cross_weighted] at c
  change (∑ x ∈ S, d G S x * d G S x) + (∑ x ∈ S, d G S x * d G S x) ≤
      ∑ x ∈ S, d G S x * #S at c
  rw [← sum_mul,hand] at c
  have cs := meanSq (d G S) S
  rw [hand] at cs
  by_cases h : edges G S = 0
  · simp [h]
  have p := Nat.mul_le_mul_left #S c
  rw [Nat.mul_add] at p
  have m := le_trans (Nat.add_le_add cs cs) p
  apply Nat.le_of_mul_le_mul_left (c:=2 * edges G S) (by
    rw [← Nat.mul_add] at m
    rw [show 4*edges G S=2*edges G S+2*edges G S by omega]
    rw [show #S * (2*edges G S * #S) = 2*edges G S * (#S*#S) by
      rw [Nat.mul_left_comm]] at m
    exact m) (by omega)
theorem piece_strict (st : strict G k H) (pc : Piece G H S z)
    {R : Finset V} (rs : R ⊂ S) (zr : z ∈ R) :
    edges G R + k * #S < edges G S + k * #R := by
  let X := S \ R
  have xs : X ⊆ S := sdiff_subset
  have xh : X ⊆ H := xs.trans pc.1
  have xn : 0 < #X := by
    unfold X
    rw [card_sdiff_of_subset rs.1]
    exact Nat.sub_pos_of_lt (card_lt_card rs)
  have sh := card_sdiff_add_card_eq_card xh
  have cut : H \ X ⊂ H :=
    Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun h => by rw [h] at sh; omega⟩
  have sc := st _ cut
  have ss : S \ X = R := by
    unfold X;rw [sdiff_sdiff_self_left,inter_eq_right.mpr rs.1]
  have eq : (∑ x ∈ X, d G (H \ X) x) = ∑ x ∈ X, d G R x := by
    apply sum_congr rfl
    intro x hx
    have xz : x ≠ z := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ zr)
    unfold d
    congr 1
    ext y
    simp only [N,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨⟨yh,yn⟩,adj⟩
      exact ⟨ss ▸ (mem_sdiff.mpr ⟨pc.2.2 x (xs hx) xz y yh adj,yn⟩ : y ∈ S \ X),adj⟩
    · rintro ⟨yr,adj⟩
      exact ⟨⟨pc.1 (rs.1 yr),fun h => (mem_sdiff.mp h).2 yr⟩,adj⟩
  rw [split_edges G xh,eq] at sc
  rw [split_edges G xs,ss]
  have eq' := card_sdiff_add_card_eq_card xs
  rw [ss] at eq'
  have k1 := congrArg (fun n => k*n) sh
  have k2 := congrArg (fun n => k*n) eq'
  simp only [Nat.mul_add] at k1 k2
  omega
theorem transfer (st : strict G k H) (pc : Piece G H S z) : blockStrict G k 1 S := by
  intro R rs r
  have sz := card_insert_le z R
  have ins : insert z R ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨insert_subset pc.2.1 rs,fun e => by rw [e] at sz; omega⟩
  have a := piece_strict G st pc ins (mem_insert_self ..)
  have b := Nat.mul_le_mul_left k sz
  rw [Nat.mul_add,Nat.mul_one] at b
  have e := split_edges G (subset_insert z R)
  rw [Nat.mul_one]
  omega
theorem at_most_one (st : strict G k H) (pc : Piece G H S z) :
    #(S.filter fun x => d G S x ≤ k) ≤ 1 := by
  have only (x) (hx : x ∈ S.filter fun x => d G S x ≤ k) : x = z := by
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    by_contra ne
    have sub : N G H x ⊆ N G S x := by
      intro y hy
      obtain ⟨yh,xy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨pc.2.2 _ hx ne _ yh xy,xy⟩
    exact (strict_degree G st x (pc.1 hx)).not_ge ((card_le_card sub).trans e)
  exact card_le_one.mpr fun x hx y hy => (only x hx).trans (only y hy).symm
theorem size_floor (h : blockStrict G k 1 S) (s : 2 ≤ #S) :
    2*k + 1 ≤ #S := by
  have e := h ∅ (empty_subset _) (by simp;omega)
  simp only [card_empty,Nat.mul_zero,Nat.mul_one] at e
  have c := bound_edges G S
  unfold pairs at c
  have step : 2*k*(#S-1) < #S*(#S-1) := by
    have a := Nat.mul_le_mul_left k s
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_assoc]
    omega
  exact Nat.lt_of_mul_lt_mul_right step
theorem size_avoid (h : blockStrict G k 1 S) (s : 2 ≤ #S) (hk : 4 ≤ k)
    (avoid : ¬Occurs G S (2*k+1)) : 2*k+2 ≤ #S := by
  have f := size_floor G h s
  by_contra ne
  have eq : #S = 2*k+1 := by omega
  have e := h ∅ (empty_subset _) (by simp;omega)
  simp only [card_empty,Nat.mul_zero,Nat.mul_one,eq] at e
  have dense : pairs (2*k+1) - (2*k+1-4) < edges G S := by
    unfold pairs
    rw [Nat.add_sub_cancel,Nat.mul_comm,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have h := Nat.mul_le_mul_left k (show 3 ≤ 2*k+1 by omega)
    omega
  apply avoid
  refine close_loose G eq (Subset.refl _) ?_ (by omega) ?_
  · intro a ha b hb nn _
    have := core_sum G (by omega) eq dense a ha b hb nn
    exact Or.inl (by omega)
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #S by omega)
    refine loose_of_prefix G [v] (by simp) (by simp) (by simp) hv hv ?_ eq
    ext x; simp; grind
theorem large_or_odd (st : strict G k H) (pc : Piece G H S z) (s : 2 ≤ #S)
    (no : ¬OddIn G S) : 4*k ≤ #S := by
  have e := transfer G st pc ∅ (empty_subset _) (by simp;omega)
  simp only [card_empty,Nat.mul_zero,Nat.mul_one] at e
  have c := mantel G no
  by_contra hn
  have e' : k*(#S-1) < edges G S := by
    rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left k s
    omega
  have d' := Nat.mul_le_mul_right (#S-1) (show #S+1 ≤ 4*k by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one,Nat.mul_assoc] at d'
  omega
omit [DecidableRel G.Adj] in
theorem split_odd (occ : OddIn G S) (sep : A ∪ B = S.erase z)
    (no : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    OddIn G (insert z A) ∨ OddIn G (insert z B) := by
  obtain ⟨l,hl,ho,v,vi,vm,ve⟩ := occ
  have : NeZero l := ⟨by omega⟩
  obtain ⟨i,hi⟩ : ∃ i : Fin l, ∀ j, v j = z → i = j := by
    by_cases ex : ∃ j, v j = z
    · obtain ⟨j,hj⟩ := ex
      exact ⟨j,fun t ht => vi (hj.trans ht.symm)⟩
    exact ⟨0,fun j h => False.elim (ex ⟨j,h⟩)⟩
  let f := fun j : Fin l => v (next i+j)
  have fi : Function.Injective f := fun _ _ h => add_left_cancel (vi h)
  have fe : ∀ j, G.Adj (f j) (f (next j)) := by
    intro j
    have a := ve (next i+j)
    rw [next_eq_add_one (by omega) (next i+j),add_assoc,← next_eq_add_one (by omega)] at a
    exact a
  have belong (j : Fin l) : f j ∈ A ∨ f j ∈ B ∨ f j = z := by
    by_cases h : f j = z
    · exact Or.inr (Or.inr h)
    have u : f j ∈ A ∪ B := sep.symm ▸ (mem_erase.mpr ⟨h,vm _⟩ : f j ∈ S.erase z)
    exact (mem_union.mp u).imp_right Or.inl
  have nz (j : Fin l) (hj : j.val+1 < l) : f j ≠ z := by
    intro e
    have t := hi (next i+j) e
    rw [next_eq_add_one (by omega),add_assoc] at t
    have eq : 1+j = (0:Fin l) := add_left_cancel (a:=i) (t.symm.trans (add_zero _).symm)
    rw [add_comm,← next_eq_add_one (by omega)] at eq
    have n := congrArg Fin.val eq
    rw [next_val_of_lt hj,Fin.val_zero] at n
    omega
  have same (j : Fin l) : f j = z ∨ (f j ∈ A ↔ f 0 ∈ A) ∧ (f j ∈ B ↔ f 0 ∈ B) := by
    obtain ⟨j,hj⟩ := j
    induction j with
    | zero => exact .inr ⟨Iff.rfl,Iff.rfl⟩
    | succ j ih =>
      let u : Fin l := ⟨j,by omega⟩
      let w : Fin l := ⟨j+1,hj⟩
      by_cases e : f w = z
      · exact .inl e
      have hu : f u ≠ z := nz _ hj
      have prev := (ih (by omega)).resolve_left hu
      have a : G.Adj (f u) (f w) := by
        rw [show w = next u by apply Fin.ext; exact (next_val_of_lt (i:=u) hj).symm]
        exact fe u
      have s := belong u
      have t := belong w
      have h1 : f u ∈ A → f w ∈ B → False := fun h k => no _ h _ k a
      have h2 : f w ∈ A → f u ∈ B → False := fun h k => no _ h _ k a.symm
      change (f u ∈ A ↔ f 0 ∈ A) ∧ (f u ∈ B ↔ f 0 ∈ B) at prev
      right
      change (f w ∈ A ↔ f 0 ∈ A) ∧ (f w ∈ B ↔ f 0 ∈ B)
      tauto
  rcases belong 0 with ha | hb | hz
  · left; refine ⟨l,hl,ho,f,fi,fun j => mem_insert.mpr ?_,fe⟩
    exact (same j).imp_right fun h => h.1.mpr ha
  · right; refine ⟨l,hl,ho,f,fi,fun j => mem_insert.mpr ?_,fe⟩
    exact (same j).imp_right fun h => h.2.mpr hb
  · exact False.elim (nz 0 (by simp;omega) hz)
def LeastPiece (H S : Finset V) : Prop :=
  ∀ T z, Piece G H T z → OddIn G T → #S ≤ #T
theorem small_piece (global : #H ≤ 8*k+1) (st : strict G k H)
    (pc : Piece G H S w) (least : LeastPiece G H S) (proper : S ≠ H) :
    #S ≤ 4*k+2 := by
  let T := insert w (H \ S)
  have p : Piece G H T w := by
    refine ⟨insert_subset (pc.1 pc.2.1) sdiff_subset,mem_insert_self ..,?_⟩
    intro x hx xw y hy xy
    have xs := (mem_sdiff.mp ((mem_insert.mp hx).resolve_left xw)).2
    by_cases yw : y = w
    · exact mem_insert.mpr (Or.inl yw)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨hy,fun h =>
      xs (pc.2.2 y h yw x (mem_sdiff.mp ((mem_insert.mp hx).resolve_left xw)).1 xy.symm)⟩)
  have sz : #T = #H - #S + 1 := by
    unfold T
    rw [card_insert_of_notMem (by simp [pc.2.1]),card_sdiff_of_subset pc.1]
  have shr := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨pc.1,proper⟩)
  by_cases h : OddIn G T
  · have := least T _ p h
    omega
  · have := large_or_odd G st p (by omega) h
    omega
omit [DecidableRel G.Adj] in
theorem subpiece (pc : Piece G H S w) (zs : z ∈ S)
    (cover : A ∪ B = S.erase z) (no : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (ext : w ∉ A ∨ S = H) : Piece G H (insert z A) z := by
  have sub : A ⊆ S.erase z := by rw [←cover];exact subset_union_left
  refine ⟨insert_subset (pc.1 zs) ((sub.trans (erase_subset ..)).trans pc.1),
    mem_insert_self ..,?_⟩
  intro x hx xz y hy xy
  have xa := (mem_insert.mp hx).resolve_left xz
  have ys : y ∈ S := by
    rcases ext with h|h
    · exact pc.2.2 x (mem_erase.mp (sub xa)).2 (by intro e;subst x;contradiction) y hy xy
    · rwa [h]
  by_cases yz : y = z
  · exact mem_insert.mpr (.inl yz)
  have yu : y ∈ A ∪ B := cover.symm ▸ (mem_erase.mpr ⟨yz,ys⟩ : y ∈ S.erase z)
  exact mem_insert_of_mem ((mem_union.mp yu).resolve_right (fun yb => no x xa y yb xy))
theorem cut_contra (global : #H ≤ 8*k+1) (hk : 4 ≤ k) (st : strict G k H)
    (pc : Piece G H S w) (least : LeastPiece G H S)
    (zs : z ∈ S) (bn : B.Nonempty) (dis : Disjoint A B) (cover : A ∪ B = S.erase z)
    (no : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (oa : OddIn G (insert z A)) : False := by
  have za : z ∉ A := by intro e; have h := mem_union_left B e;rw [cover] at h;simp at h
  have zb : z ∉ B := by intro e; have h := mem_union_right A e;rw [cover] at h;simp at h
  have sa := card_insert_of_notMem za
  have sb := card_insert_of_notMem zb
  have ha := odd_size G oa
  have bh := card_pos.mpr bn
  have sz := congrArg Finset.card cover
  rw [card_union_of_disjoint dis,card_erase_of_mem zs] at sz
  have sn := card_pos.mpr ⟨_,zs⟩
  have bad : ¬(w ∉ A ∨ S = H) := by
    intro e
    have := least _ _ (subpiece G pc zs cover no e) oa
    omega
  have wa : w ∈ A := by by_contra h;exact bad (.inl h)
  have wb : w ∉ B := disjoint_left.mp dis wa
  have hs := small_piece G global st pc least (fun h => bad (.inr h))
  have pb := subpiece G pc zs ((union_comm B A).trans cover)
    (fun b hb a ha h => no a ha b hb h.symm) (Or.inl wb)
  have big := large_or_odd G st pb (by omega) (fun h => by
    have := least _ _ pb h
    omega)
  obtain ⟨x,hx,xw⟩ := exists_mem_ne (s:=A) (by omega) w
  have xs : x ∈ S := by
    have a := mem_union_left B hx
    rw [cover] at a
    exact (mem_erase.mp a).2
  have sub : N G H x ⊆ insert z A := by
    intro y hy
    obtain ⟨yh,xy⟩ := mem_filter.mp hy
    have ys := pc.2.2 x xs xw y yh xy
    by_cases yz : y = z
    · exact mem_insert.mpr (.inl yz)
    have yu : y ∈ A ∪ B := cover.symm ▸ (mem_erase.mpr ⟨yz,ys⟩ : y ∈ S.erase z)
    exact mem_insert_of_mem ((mem_union.mp yu).resolve_right (fun yb => no x hx y yb xy))
  have a := card_le_card sub
  have b := strict_degree G st x (pc.1 xs)
  unfold d at b
  omega
theorem no_cut (global : #H ≤ 8*k+1) (hk : 4 ≤ k) (st : strict G k H)
    (pc : Piece G H S w) (least : LeastPiece G H S) (occ : OddIn G S) : NoCut G S := by
  intro z zs A B an bn dis cover
  by_contra no
  have n : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb ab => no ⟨a,ha,b,hb,ab⟩
  rcases split_odd G occ cover n with h|h
  · exact cut_contra G global hk st pc least zs bn dis cover n h
  · exact cut_contra G global hk st pc least zs an dis.symm ((union_comm B A).trans cover)
      (fun b hb a ha e => n a ha b hb e.symm) h
theorem extract (global : #H ≤ 8*k+1) (hk : 4 ≤ k) (st : strict G k H)
    (odd : OddIn G H) (avoid : ¬Occurs G H (2*k+1)) :
    ∃ S : Finset V, ∃ t : Nat, S ⊆ H ∧ 2*k+2 ≤ #S ∧ #S ≤ 8*k+1 ∧
      (t = 1 → #S ≤ 4*k+2) ∧ t ≤ 1 ∧ blockStrict G k t S ∧
      #(S.filter fun x => d G S x ≤ k) ≤ 1 ∧ OddIn G S ∧ NoCut G S := by
  classical
  let P : Finset V → Prop := fun S => OddIn G S ∧ ∃ z, Piece G H S z
  have n := odd_size G odd
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #H by omega)
  have whole : P H := ⟨odd,v,Subset.refl _,hv,fun _ _ _ _ h _ => h⟩
  obtain ⟨S,hS,hm⟩ := exists_min_image (H.powerset.filter P) card
    ⟨H,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),whole⟩⟩
  obtain ⟨occ,w,pc⟩ := (mem_filter.mp hS).2
  have least : LeastPiece G H S := fun T z pt ot =>
    hm T (mem_filter.mpr ⟨mem_powerset.mpr pt.1,ot,z,pt⟩)
  have free : ¬Occurs G S (2*k+1) := by
    rintro ⟨f,fi,fm,fa⟩
    exact avoid ⟨f,fi,fun i => pc.1 (fm i),fa⟩
  have bl := transfer G st pc
  have lo := size_avoid G bl (by have := odd_size G occ;omega) hk free
  have low := at_most_one G st pc
  have nc := no_cut G global hk st pc least occ
  by_cases eq : S = H
  · subst S
    exact ⟨H,0,Subset.refl _,lo,global,by simp,by decide,strict_block G st,low,occ,nc⟩
  · exact ⟨S,1,pc.1,lo,(card_le_card pc.1).trans global,fun _ =>
      small_piece G global st pc least eq,le_rfl,bl,low,occ,nc⟩
end Erdos556.OddBlock
end

-- OddLinkage
section
namespace Erdos556.OddLinkage
open Finset SimpleGraph OddBlock
variable {V : Type} (G : SimpleGraph V)
structure Exit (S Y : Finset V) (x : V) (a : List V) : Prop where
  head : a.head? = some x
  nd : a.Nodup
  chain : a.IsChain G.Adj
  inside : ∀ u ∈ a, u ∈ S
  stop : ∀ u ∈ a.getLast?, u ∈ Y
  interior : ∀ u ∈ a, u ∈ Y → a.getLast? = some u
def Linked (S Y : Finset V) (x y : V) :=
  ∃ a b : List V, Exit G S Y x a ∧ Exit G S Y y b ∧ a.Disjoint b
def Good (S Y : Finset V) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Linked G S Y x y
variable {S T U Y : Finset V} {x y u v : V} {a b L : List V}
theorem root (hx : x ∈ Y) : Exit G Y Y x [x] := by
  constructor <;> simp [hx]
theorem symm {G : SimpleGraph V} (e : Linked G S Y x y) : Linked G S Y y x := by
  obtain ⟨a,b,ha,hb,ds⟩ := e
  exact ⟨b,a,hb,ha,ds.symm⟩
variable [DecidableEq V]
structure Arm (T U : Finset V) (x u : V) (a : List V) : Prop where
  head : (a ++ [u]).head? = some x
  nd : a.Nodup
  chain : (a ++ [u]).IsChain G.Adj
  outside : ∀ r ∈ a, r ∈ U \ T
theorem trivialArm (u : V) : Arm G T U u u [] := by constructor <;> simp
theorem arm_away (p : Arm G T U x u a) (e : Exit G T Y y b) : a.Disjoint b :=
  List.disjoint_left.mpr fun _ hr hb => (mem_sdiff.mp (p.outside _ hr)).2 (e.inside _ hb)
theorem join (tu : T ⊆ U) (yt : Y ⊆ T) (p : Arm G T U x u a)
    (e : Exit G T Y u b) : Exit G U Y x (a ++ b) := by
  have ne : b ≠ [] := by intro h;have := e.head;simp [h] at this
  have last : (a ++ b).getLast? = b.getLast? := by
    rw [List.getLast?_append,List.getLast?_eq_getLast_of_ne_nil ne];rfl
  refine ⟨?_,List.nodup_append.mpr ⟨p.nd,e.nd,
    List.disjoint_iff_ne.mp (arm_away G p e)⟩,?_,?_,?_,?_⟩
  · rw [List.head?_append,e.head]
    simpa only [List.head?_append,List.head?_cons] using p.head
  · obtain ⟨pc,_,edge⟩ := List.isChain_append.mp p.chain
    apply pc.append e.chain
    rw [e.head]
    exact edge
  · intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact (mem_sdiff.mp (p.outside _ h)).1
    · exact tu (e.inside _ h)
  · rw [last];exact e.stop
  · intro w hw hwy
    rw [last]
    exact e.interior w ((List.mem_append.mp hw).resolve_left
      (fun h => (mem_sdiff.mp (p.outside _ h)).2 (yt hwy))) hwy
theorem pairArms (good : Good G T Y) (tu : T ⊆ U) (yt : Y ⊆ T)
    (hu : u ∈ T) (hv : v ∈ T) (ne : u ≠ v)
    (p : Arm G T U x u a) (q : Arm G T U y v b) (ds : a.Disjoint b) :
    Linked G U Y x y := by
  obtain ⟨r,s,hr,hs,sep⟩ := good u hu v hv ne
  exact ⟨_,_,join G tu yt p hr,join G tu yt q hs,List.disjoint_append_left.mpr
    ⟨List.disjoint_append_right.mpr ⟨ds,arm_away G p hs⟩,
      List.disjoint_append_right.mpr ⟨(arm_away G q hr).symm,sep⟩⟩⟩
structure Ear (T U : Finset V) (u v : V) (L : List V) : Prop where
  nd : L.Nodup
  chain : (u :: (L ++ [v])).IsChain G.Adj
  outside : ∀ r ∈ L, r ∈ U \ T
theorem left (h : Ear G T U u v (a ++ x :: b)) : Arm G T U x u (x :: a.reverse) := by
  have e : ((a ++ [x]) ++ b).Nodup := by simpa using h.nd
  have c : ((u :: (a ++ [x])) ++ (b ++ [v])).IsChain G.Adj := by
    simpa using h.chain
  have rev := c.left_of_append
  have r : (u :: (a ++ [x])).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (rev.imp (fun _ _ e => e.symm))
  refine ⟨rfl,?_,?_,?_⟩
  · simpa using (List.nodup_reverse.mpr e.of_append_left)
  · simpa using r
  · intro w hw
    apply h.outside
    simp at hw ⊢;tauto
theorem right (h : Ear G T U u v (a ++ x :: b)) : Arm G T U x v (x :: b) := by
  have c : ((u :: a) ++ ((x :: b) ++ [v])).IsChain G.Adj := by simpa using h.chain
  exact ⟨rfl,h.nd.of_append_right,c.right_of_append,
    fun w hw => h.outside _ (List.mem_append_right a hw)⟩
theorem ordered (good : Good G T Y) (tu : T ⊆ U) (yt : Y ⊆ T)
    (hu : u ∈ T) (hv : v ∈ T) (ne : u ≠ v) {m : List V}
    (h : Ear G T U u v (a ++ x :: (m ++ y :: b))) :
    Linked G U Y x y := by
  have e : Ear G T U u v ((a ++ x :: m) ++ y :: b) := by simpa using h
  have ds : (a ++ [x]).Disjoint (m ++ y :: b) := by
    apply List.disjoint_iff_ne.mpr
    exact (List.nodup_append.mp
      (show ((a ++ [x]) ++ (m ++ y :: b)).Nodup by simpa using h.nd)).2.2
  refine pairArms G good tu yt hu hv ne (left G h) (right G e) ?_
  have d := List.disjoint_reverse_left.mpr ((List.disjoint_append_right.mp ds).2)
  simpa using d
theorem extend (good : Good G T Y) (tu : T ⊆ U) (yt : Y ⊆ T)
    (hu : u ∈ T) (hv : v ∈ T) (ne : u ≠ v)
    (h : Ear G T U u v L) (cover : ∀ r ∈ U, r ∈ T ∨ r ∈ L) :
    Good G U Y := by
  have one (x y : V) (hx : x ∈ L) (hy : y ∈ T) : Linked G U Y x y := by
    obtain ⟨a,b,e⟩ := List.mem_iff_append.mp hx
    have q := e ▸ h
    by_cases eq : u = y
    · exact pairArms G good tu yt hv hy (by grind) (right G q) (trivialArm G y) (by simp)
    exact pairArms G good tu yt hu hy eq (left G q) (trivialArm G y) (by simp)
  intro x hx y hy xy
  rcases cover x hx with xt|xl <;> rcases cover y hy with yt'|yl
  · exact pairArms G good tu yt xt yt' xy (trivialArm G x) (trivialArm G y) (by simp)
  · exact symm (one _ _ yl xt)
  · exact one _ _ xl yt'
  · obtain ⟨a,b,e⟩ := List.mem_iff_append.mp xl
    rw [e] at yl h
    rcases List.mem_append.mp yl with ya|yb
    · obtain ⟨p,m,rfl⟩ := List.mem_iff_append.mp ya
      exact symm (ordered G good tu yt hu hv ne (a:=p) (m:=m) (b:=b) (by simpa using h))
    · obtain ⟨m,r,rfl⟩ := List.mem_iff_append.mp ((List.mem_cons.mp yb).resolve_left xy.symm)
      exact ordered G good tu yt hu hv ne h
def Reach (T S : Finset V) (u x : V) :=
  ∃ a : List V, Arm G T S x u a ∧ a ≠ []
theorem cross (nc : NoCut G S) (ts : T ⊆ S) (big : 2 ≤ #T) (proper : T ≠ S) :
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ∃ L : List V, L ≠ [] ∧ Ear G T S u v L := by
  classical
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < #T by omega)
  have small := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ts,proper⟩)
  have e : T.erase w ∪ (S \ T) = S.erase w := by
    ext x
    simp only [mem_union,mem_erase,mem_sdiff]
    grind
  have dn : (S \ T).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset ts]; omega)
  have sep : Disjoint (T.erase w) (S \ T) := disjoint_sdiff.mono_left (erase_subset ..)
  obtain ⟨u,ut,x,xs,ux⟩ := nc w (ts hw) _ _ (card_pos.mp (by rw [card_erase_of_mem hw];omega)) dn sep e
  have um := (mem_erase.mp ut).2
  let R := (S \ T).filter (Reach G T S u)
  have xr : x ∈ R := mem_filter.mpr ⟨xs,[x],⟨rfl,by simp,by simp [ux.symm],
    by simpa using xs⟩,by simp⟩
  have rs : R ⊆ S.erase u := by
    intro a ha
    have p := mem_sdiff.mp (mem_filter.mp ha).1
    exact mem_erase.mpr ⟨fun e => p.2 (e.symm ▸ um),p.1⟩
  obtain ⟨z,zt,zu⟩ := exists_mem_ne big u
  have zf : z ∈ S.erase u \ R := mem_sdiff.mpr ⟨mem_erase.mpr ⟨zu,ts zt⟩,
    fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 zt⟩
  obtain ⟨a,ar,b,br,ab⟩ := nc u (ts um) _ _ ⟨x,xr⟩ ⟨z,zf⟩ disjoint_sdiff
    (union_sdiff_of_subset rs)
  obtain ⟨L,p,nl⟩ := (mem_filter.mp ar).2
  obtain ⟨be,bn⟩ := mem_sdiff.mp br
  obtain ⟨bu,bs⟩ := mem_erase.mp be
  obtain ⟨r,t,rfl⟩ := List.exists_cons_of_ne_nil nl
  have ra : r = a := Option.some.inj p.head
  subst r
  have bt : b ∈ T := by
    by_contra hn
    have b0 : b ∈ S \ T := mem_sdiff.mpr ⟨bs,hn⟩
    have out (w) (hw : w ∈ a :: t) : w ∈ R := by
      obtain ⟨s,d,e⟩ := List.mem_iff_append.mp hw
      refine mem_filter.mpr ⟨p.outside _ hw,w :: d,⟨rfl,?_,?_,?_⟩,by simp⟩
      · exact (show (s ++ w :: d).Nodup from e ▸ p.nd).of_append_right
      · have q := p.chain
        rw [e,List.append_assoc] at q
        exact q.right_of_append
      · intro v hv;apply p.outside;rw [e];exact List.mem_append_right s hv
    exact bn (mem_filter.mpr ⟨b0,b :: a :: t,
      ⟨rfl,List.nodup_cons.mpr ⟨fun h => bn (out _ h),p.nd⟩,
        List.IsChain.cons_cons ab.symm p.chain,by
          intro z hz; rcases List.mem_cons.mp hz with rfl|h
          · exact b0
          · exact p.outside _ h⟩,by simp⟩)
  refine ⟨u,um,b,bt,bu.symm,(a :: t).reverse,by simp,
    ⟨List.nodup_reverse.mpr p.nd,?_,fun w hw => p.outside _ (List.mem_reverse.mp hw)⟩⟩
  have h : (b :: ((a :: t) ++ [u])).IsChain G.Adj :=
    List.IsChain.cons_cons ab.symm p.chain
  have r : (b :: ((a :: t) ++ [u])).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)
  simpa using r
theorem two (nc : NoCut G S) (sub : Y ⊆ S) (size : 2 ≤ #Y) (x y : V)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) : Linked G S Y x y := by
  classical
  let P := fun T => Y ⊆ T ∧ Good G T Y
  have py : P Y := ⟨Subset.refl _,fun u hu v hv uv =>
    ⟨[u],[v],root G hu,root G hv,by simp [uv.symm]⟩⟩
  obtain ⟨T,hT,best⟩ := exists_max_image (S.powerset.filter P) card
    ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr sub,py⟩⟩
  obtain ⟨ts,yt,good⟩ := mem_filter.mp hT
  have t := mem_powerset.mp ts
  by_cases e : T = S
  · subst T
    exact good _ hx _ hy ne
  obtain ⟨u,ut,v,vt,uv,L,np,h⟩ := cross G nc t (size.trans (card_le_card yt)) e
  let U := T ∪ L.toFinset
  have us : U ⊆ S := union_subset t (fun _ h' =>
    (mem_sdiff.mp (h.outside _ (List.mem_toFinset.mp h'))).1)
  have tu : T ⊆ U := subset_union_left
  have ear : Ear G T U u v L := ⟨h.nd,h.chain,fun w hw =>
    mem_sdiff.mpr ⟨mem_union_right _ (List.mem_toFinset.mpr hw),
      (mem_sdiff.mp (h.outside _ hw)).2⟩⟩
  have gu := extend G good tu yt ut vt uv ear (fun _ hm =>
    (mem_union.mp hm).imp_right List.mem_toFinset.mp)
  have eq := eq_of_subset_of_card_le tu (best U (mem_filter.mpr
    ⟨mem_powerset.mpr us,yt.trans tu,gu⟩))
  obtain ⟨a,b,he⟩ := List.exists_cons_of_ne_nil np
  have al : a ∈ L := by rw [he];simp
  have au : a ∈ U := mem_union_right _ (List.mem_toFinset.mpr al)
  exact False.elim ((mem_sdiff.mp (h.outside _ al)).2 (eq.symm ▸ au))
end Erdos556.OddLinkage
end

-- OddEar
section
namespace Erdos556.OddEar
open Finset SimpleGraph Six Levels OddGeneral OddFinite
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D : Finset V} {v : ℕ → V} {p k r : ℕ}
structure Ear (G : SimpleGraph V) (S D : Finset V) (p : ℕ) (v : ℕ → V) : Prop where
  start : v 0 ∈ D
  stop : v (p+1) ∈ D
  internal : ∀ i, 1 ≤ i → i ≤ p → v i ∈ S \ D
  inj : ∀ i j, i ≤ p+1 → j ≤ p+1 → v i = v j → i = j
  edge : ∀ i, i ≤ p → G.Adj (v i) (v (i+1))
structure Least (G : SimpleGraph V) (S D : Finset V) (r p : ℕ) (v : ℕ → V) : Prop
    extends Ear G S D p v where
  eligible : r ≤ p
  least : ∀ n, r ≤ n → n < p → ∀ w, ¬ Ear G S D n w
omit [DecidableRel G.Adj] in
theorem minimize (h : ∃ n, r ≤ n ∧ ∃ w, Ear G S D n w) :
    ∃ p v, Least G S D r p v := by
  classical
  obtain ⟨le,w,hw⟩ := Nat.find_spec h
  exact ⟨Nat.find h,w,hw,le,fun n hn lt u hu => Nat.find_min h lt ⟨hn,u,hu⟩⟩
namespace Least
omit [DecidableRel G.Adj] in
theorem noCore (e : Least G S D r p v) (hp : 105 ≤ p) (hr : r ≤ 21)
    {i : ℕ} (lo : 21 ≤ i) (hi : i ≤ 52) {x : V} (hx : x ∈ D) (a : G.Adj (v i) x) :
    False := by
  by_cases eq : x = v 0
  · subst x
    let w := fun t : ℕ => if t = 0 then v 0 else v (i+t-1)
    apply e.least (p+1-i) (by omega) (by omega) w
    refine ⟨e.start,?_,?_,?_,?_⟩
    · rw [show w (p+1-i+1) = v (p+1) by unfold w; split; omega; congr 1; omega]
      exact e.stop
    · intro j a b
      unfold w
      rw [if_neg (by omega)]
      exact e.internal _ (by omega) (by omega)
    · intro j t hj ht h
      unfold w at h
      split_ifs at h
      · omega
      · have := e.inj _ _ (by omega) (by omega) h; omega
      · have := e.inj _ _ (by omega) (by omega) h; omega
      · have := e.inj _ _ (by omega) (by omega) h; omega
    · intro j hj
      by_cases h : j = 0
      · simpa [w,h] using a.symm
      unfold w
      rw [if_neg h,if_neg (by omega),show i+(j+1)-1 = i+j-1+1 by omega]
      exact e.edge _ (by omega)
  let w := fun t : ℕ => if t = i+1 then x else v t
  apply e.least i (by omega) (by omega) w
  refine ⟨by simpa [w] using e.start, by simpa [w] using hx,?_,?_,?_⟩
  · intro t a b
    simpa [w,show t ≠ i+1 by omega] using e.internal t a (by omega)
  · have no (t : ℕ) (ht : t ≤ i) : x ≠ v t := by
      by_cases h : t = 0
      · simpa [h] using eq
      exact fun q => (mem_sdiff.mp (e.internal _ (by omega) (by omega))).2 (q ▸ hx)
    intro a b ha hb h
    unfold w at h
    split_ifs at h
    · omega
    · exact False.elim (no b (by omega) h)
    · exact False.elim (no a (by omega) h.symm)
    exact e.inj _ _ (by omega) (by omega) h
  · intro t ht
    by_cases h : t = i
    · simpa [w,h] using a
    simpa [w,h,show t ≠ i+1 by omega] using e.edge t (by omega)
omit [DecidableRel G.Adj] in
theorem bypass (e : Least G S D r p v)
    {i j b : ℕ} (lo : 1 ≤ i) (hi : j ≤ p) (skip : i+b+2 ≤ j) (bit : b ≤ 1)
    (left : r ≤ p-j+i+b+1) (x : V)
    (direct : b = 0 → G.Adj (v i) (v j))
    (via : b = 1 → x ∈ S \ D ∧ (∀ t, t ≤ p+1 → x ≠ v t) ∧
      G.Adj (v i) x ∧ G.Adj x (v j)) : False := by
  let q := p-j+i+b+1
  let idx := fun t : ℕ => if t ≤ i then t else t+(j-(i+b+1))
  let w := fun t => if b = 1 ∧ t = i+1 then x else v (idx t)
  have endpos : idx (q+1) = p+1 := by unfold q idx; split <;> omega
  have up (t : ℕ) (ht : t ≤ q+1) : idx t ≤ p+1 := by
    unfold q at ht; unfold idx; split <;> omega
  apply e.least q left (by unfold q;omega) w
  refine ⟨by simpa [w,idx] using e.start, ?_, ?_, ?_, ?_⟩
  · unfold w
    rw [if_neg (by unfold q;omega),endpos]
    exact e.stop
  · intro t ht le
    unfold w
    split
    · exact (via (by omega)).1
    · apply e.internal
      · unfold idx; split <;> omega
      · unfold idx; unfold q at le; split <;> omega
  · intro a c ha hc eq
    unfold w at eq
    split_ifs at eq
    · omega
    · exact False.elim ((via (by omega)).2.1 (idx c) (up c hc) eq)
    · exact False.elim ((via (by omega)).2.1 (idx a) (up a ha) eq.symm)
    · have z := e.inj _ _ (up _ ha) (up _ hc) eq
      unfold idx at z
      split_ifs at z <;> omega
  · intro t ht
    have end1 : idx (i+b+1) = j := by unfold idx; split <;> omega
    by_cases a : t = i
    · subst t
      unfold w
      rw [if_neg (by omega), show idx i = i by simp [idx]]
      rcases show b = 0 ∨ b = 1 by omega with e0|e1
      · rw [if_neg (by omega),show i+1 = i+b+1 by omega,end1]
        exact direct e0
      rw [if_pos (by omega)]
      exact (via e1).2.2.1
    by_cases c : b = 1 ∧ t = i+1
    · unfold w
      rw [if_pos c,if_neg (by omega),show t+1 = i+b+1 by omega,end1]
      exact (via c.1).2.2.2
    have adj : idx (t+1) = idx t + 1 := by unfold idx; split_ifs <;> omega
    unfold w
    rw [if_neg c,if_neg (by omega),adj]
    exact e.edge _ (by have := up (t+1) (by omega); omega)
omit [DecidableRel G.Adj] in
theorem width (e : Least G S D r p v) (hp : 105 ≤ p) (hr : r ≤ 21)
    {i j : ℕ} (lo : 21 ≤ i) (hi : j ≤ 52) (gap : i+3 ≤ j)
    {x : V} (hx : x ∈ S) (a : G.Adj x (v i)) (b : G.Adj x (v j)) :
    False := by
  have out : x ∉ D := fun xd => e.noCore hp hr lo (by omega) xd a.symm
  have fresh (t : ℕ) (ht : t ≤ p+1) : x ≠ v t := by
    rintro rfl
    have n : t ≠ 0 := by intro e0; rw [e0] at out; exact out e.start
    have m : t ≠ p+1 := by intro e1; rw [e1] at out; exact out e.stop
    by_cases near : i+2 ≤ t
    · exact e.bypass (i:=i) (j:=t) (b:=0) (by omega) (by omega) near
        (by decide) (by omega) (v 0) (fun _ => a.symm) (by simp)
    · exact e.bypass (i:=t) (j:=j) (b:=0) (by omega) (by omega) (by omega)
        (by decide) (by omega) (v 0) (fun _ => b) (by simp)
  exact e.bypass (i:=i) (j:=j) (b:=1) (by omega) (by omega) (by omega)
    (by decide) (by omega) x (by simp) (fun _ => ⟨mem_sdiff.mpr ⟨hx,out⟩,fresh,a.symm,b⟩)
theorem short (e : Least G S D r p v) (hk : 53 ≤ k) (hr : r ≤ 21)
    (size : #S ≤ 8*k+1) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1) :
    p ≤ 2*k-2 := by
  by_contra! bad
  have hp : 105 ≤ p := by omega
  let I := Finset.Icc 21 52
  let T := I.image v
  have tiv : Set.InjOn v I := by
    intro i hi j hj eq
    obtain ⟨_,a⟩ := mem_Icc.mp hi
    obtain ⟨_,b⟩ := mem_Icc.mp hj
    exact e.inj _ _ (by omega) (by omega) eq
  have c : #T = 32 := by
    unfold T
    rw [card_image_of_injOn tiv]
    decide
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_Icc.mp h
    exact (mem_sdiff.mp (e.internal i (by omega) (by omega))).1
  have upper (x : V) (hx : x ∈ S) : d G T x ≤ 3 := by
    let J := I.filter fun i => G.Adj x (v i)
    have eq : d G T x = #J := by
      unfold d N T
      rw [filter_image, card_image_of_injOn (tiv.mono (filter_subset ..))]
    rw [eq]
    by_cases ne : J.Nonempty
    · obtain ⟨i,hi,m⟩ := exists_min_image J id ne
      obtain ⟨ui,a⟩ := mem_filter.mp hi
      have wi := (mem_Icc.mp ui).1
      have span : J ⊆ {i,i+1,i+2} := by
        intro j hj
        have le : i ≤ j := m j hj
        obtain ⟨uj,b⟩ := mem_filter.mp hj
        have wj := (mem_Icc.mp uj).2
        have n : ¬ i+3 ≤ j := fun g => e.width hp hr wi wj g hx a b
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card span).trans (by simp)
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have upper' := sum_le_sum upper
  rw [sum_const,smul_eq_mul] at upper'
  have eq : (∑ x ∈ T, d G S x) = ∑ x ∈ S, d G T x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G T S (fun _ => 1)
  let R := T.filter fun x => k < d G S x
  have sizeR : 31 ≤ #R := by
    have le := (card_le_card (filter_subset_filter (fun x => d G S x ≤ k) sub)).trans weak
    have split := card_filter_add_card_filter_not (s:=T) (fun x => d G S x ≤ k)
    simp only [not_le] at split
    unfold R
    omega
  have lower : #R*(k+1) ≤ ∑ x ∈ T, d G S x := by
    calc
      _ = ∑ _ ∈ R, (k+1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ R, d G S x := sum_le_sum (fun x hx => show k+1 ≤ d G S x from (mem_filter.mp hx).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
  have := Nat.mul_le_mul_right (k+1) sizeR
  omega
end Least
theorem close (e : Ear G S D p v) (sd : D ⊆ S) (hp : 1 ≤ p)
    (hδ : ∀ x ∈ D, #D+2 ≤ 2*d G D x)
    {q : ℕ} (lo : 3 ≤ q) (hi : q ≤ #D) : Occurs G S (q+p) := by
  have ne : v (p+1) ≠ v 0 := by
    intro eq
    have := e.inj _ _ le_rfl (by omega) eq
    omega
  obtain ⟨f,fi,fm,f0,fL,fe⟩ := OddPaths.williamson G hδ e.stop e.start ne lo hi
  let g := fun i : ℕ => if h : i < q then f ⟨i,h⟩ else v 0
  let w := fun i : ℕ => if i < q then g i else v (i-q+1)
  have inz (i : ℕ) (h : i < q) : w i = f ⟨i,h⟩ := by simp [w,g,h]
  have out (i : ℕ) (h : q ≤ i) : w i = v (i-q+1) := by simp [w,not_lt.mpr h]
  have outside (i : ℕ) (h : q ≤ i) (len : i < q+p) : w i ∈ S \ D := by
    rw [out i h]
    exact e.internal _ (by omega) (by omega)
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro i h
    by_cases a : i < q
    · rw [inz i a]; exact sd (fm _)
    exact (mem_sdiff.mp (outside i (by omega) h)).1
  · intro i j li lj eq
    by_cases a : i < q
    · by_cases b : j < q
      · rw [inz _ a,inz _ b] at eq
        exact congrArg Fin.val (fi eq)
      rw [inz _ a] at eq
      exact False.elim ((mem_sdiff.mp (outside j (by omega) lj)).2 (eq ▸ fm _))
    by_cases b : j < q
    · rw [inz _ b] at eq
      exact False.elim ((mem_sdiff.mp (outside i (by omega) li)).2 (eq.symm ▸ fm _))
    rw [out _ (by omega),out _ (by omega)] at eq
    have := e.inj _ _ (by omega) (by omega) eq
    omega
  · intro i hi'
    by_cases a : i+1 < q
    · rw [inz _ (by omega),inz _ a]
      exact fe _ _ rfl
    by_cases b : i < q
    · rw [show i = q-1 by omega,inz _ (by omega),fL,out _ (by omega),
        show q-1+1-q+1 = 1 by omega]
      exact e.edge 0 (by omega)
    rw [out _ (by omega),out _ (by omega),
      show i+1-q+1 = i-q+1+1 by omega]
    exact e.edge _ (by omega)
  · rw [out _ (by omega),inz _ (by omega),f0,show q+p-1-q+1 = p by omega]
    exact e.edge _ le_rfl
theorem closeLeast (hk : 53 ≤ k) (size : #S ≤ 8*k+1)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (sd : D ⊆ S) (count : #D+r = 2*k+1) (lo : 2 ≤ r) (hi : r ≤ 21)
    (δ : ∀ x ∈ D, k < d G D x)
    (existsEar : ∃ n, r ≤ n ∧ ∃ w, Ear G S D n w) :
    Occurs G S (2*k+1) := by
  obtain ⟨p,v,e⟩ := minimize existsEar
  have ep := e.eligible
  have short := e.short hk hi size weak
  have len : 2*k+1-p+p = 2*k+1 := by omega
  have hδ (x : V) (hx : x ∈ D) : #D+2 ≤ 2*d G D x := by
    have := δ x hx
    omega
  rw [← len]
  exact close e.toEar sd (by omega) hδ (by omega) (by omega)
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem trim {x : V} {Q : Finset V} {L : List V}
    (e : OddLinkage.Exit G S D x L) (hx : x ∈ Q) :
    ∃ y ∈ Q, ∃ a : List V, OddLinkage.Exit G S D y (y::a) ∧
      (∀ z ∈ a, z ∉ Q) ∧ (y::a) ⊆ L := by
  classical
  have h : ∃ y ∈ L, y ∈ Q := ⟨x,List.mem_of_mem_head? e.head,hx⟩
  clear hx
  induction L generalizing x with
  | nil => simp at h
  | cons u L ih =>
    by_cases rest : ∃ y ∈ L, y ∈ Q
    · have ne : L ≠ [] := by intro a; simp [a] at rest
      have last : (u::L).getLast? = L.getLast? := by cases L <;> simp_all
      let z := L.head ne
      have tail : OddLinkage.Exit G S D z L := by
        refine ⟨List.head?_eq_some_head ne,(List.nodup_cons.mp e.nd).2,e.chain.tail,
          fun v hv => e.inside _ (List.mem_cons_of_mem _ hv),?_,?_⟩
        · rw [← last]; exact e.stop
        · intro v hv vd
          rw [← last]
          exact e.interior v (List.mem_cons_of_mem _ hv) vd
      obtain ⟨y,yq,a,m,n,sub⟩ := ih tail rest
      exact ⟨y,yq,a,m,n,fun _ hv => List.mem_cons_of_mem _ (sub hv)⟩
    have eq := e.head
    simp only [List.head?_cons,Option.some.injEq] at eq
    subst x
    push Not at rest
    obtain ⟨y,hy,hq⟩ := h
    have q : u ∈ Q := by
      rcases List.mem_cons.mp hy with rfl|m
      · exact hq
      exact False.elim (rest y m hq)
    exact ⟨u,q,L,e,rest,fun _ hv => hv⟩
omit [DecidableRel G.Adj] in
private theorem longerArc {n : ℕ} (hn : 2 ≤ n) (len : 2*r ≤ n+3)
    {f : Fin n → V} (fi : Function.Injective f)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (i j : Fin n) (ne : i ≠ j) :
    ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧
      (∀ x ∈ L, x ∈ univ.image f) ∧ r ≤ L.length ∧
      L.head? = some (f i) ∧ L.getLast? = some (f j) := by
  let _ : NeZero n := ⟨by omega⟩
  have gen (a b : Fin n) (d : ℕ) (lt : d < n) (eq : a + Fin.ofNat n d = b) :
      ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧
        (∀ x ∈ L, x ∈ univ.image f) ∧ L.length = d+1 ∧
        L.head? = some (f a) ∧ L.getLast? = some (f b) := by
    let g := fun s : Fin (d+1) => f (a + Fin.ofNat n s.val)
    let L := List.ofFn g
    have gl : L.length = d+1 := List.length_ofFn
    have get (t : ℕ) (ht : t < L.length) : L[t] = f (a + Fin.ofNat n t) :=
      List.getElem_ofFn ht
    refine ⟨L,List.nodup_ofFn.mpr ?_,List.isChain_iff_getElem.mpr ?_,?_,gl,?_,?_⟩
    · intro s t e
      have v := congrArg Fin.val (add_left_cancel (fi e))
      change s.val%n = t.val%n at v
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at v
      exact Fin.ext v
    · intro s h
      rw [get,get,EvenCore.ofSucc hn,← add_assoc,← next_eq_add_one hn]
      exact fe _
    · intro x hx
      obtain ⟨t,ht,eqt⟩ := List.getElem_of_mem hx
      rw [← eqt,get]
      exact mem_image_of_mem _ (mem_univ _)
    · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),get]
      simp
    · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),get,gl,
        show d+1-1=d by omega,eq]
  let d := (j-i).val
  have lt : d < n := (j-i).isLt
  have eq : i + Fin.ofNat n d = j := by simp [d]
  by_cases h : r ≤ d+1
  · obtain ⟨L,a,b,c,m,u,v⟩ := gen i j d lt eq
    exact ⟨L,a,b,c,by omega,u,v⟩
  have pos : d ≠ 0 := by intro t; rw [t] at eq; simp [ne] at eq
  have rev : j + Fin.ofNat n (n-d) = i := by
    rw [← eq,add_assoc,← EvenCore.ofAdd,Nat.add_sub_of_le lt.le]
    simp
  obtain ⟨L,a,b,c,m,u,v⟩ := gen j i (n-d) (by omega) rev
  exact ⟨L.reverse,List.nodup_reverse.mpr a,
    List.isChain_reverse.mpr (b.imp (fun _ _ e => e.symm)),
    fun x hx => c _ (List.mem_reverse.mp hx),by rw [List.length_reverse];omega,
    by rw [List.head?_reverse,v],by rw [List.getLast?_reverse,u]⟩
omit [DecidableRel G.Adj] in
private theorem ofList {L : List V} (nd : L.Nodup) (ch : L.IsChain G.Adj)
    (inside : ∀ x ∈ L, x ∈ S) (start : ∀ x ∈ L.head?, x ∈ D)
    (stop : ∀ x ∈ L.getLast?, x ∈ D)
    (only : ∀ x ∈ L, x ∈ D → L.head? = some x ∨ L.getLast? = some x)
    (len : r+2 ≤ L.length) : ∃ p, r ≤ p ∧ ∃ v, Ear G S D p v := by
  have ne : L ≠ [] := by intro e; rw [e] at len; simp at len
  let v := fun i : ℕ => L[i]?.getD (L.head ne)
  let p := L.length-2
  have size : L.length = p+2 := by unfold p; omega
  have get (i : ℕ) (hi : i < L.length) : v i = L[i] := by simp [v,List.getElem?_eq_getElem hi]
  have fst : L.head? = some (v 0) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),get]
  have lst : L.getLast? = some (v (p+1)) := by
    rw [List.getLast?_eq_getElem?,show L.length-1=p+1 by omega,
      List.getElem?_eq_getElem (by omega),get]
  have inj (i j : ℕ) (hi : i ≤ p+1) (hj : j ≤ p+1) (eq : v i = v j) : i = j := by
    rw [get _ (by omega),get _ (by omega)] at eq
    exact nd.getElem_inj_iff.mp eq
  refine ⟨p,by omega,v,start _ fst,stop _ lst,?_,inj,?_⟩
  · intro i lo hi
    have mem : v i ∈ L := by rw [get _ (by omega)]; exact List.getElem_mem _
    apply mem_sdiff.mpr
    refine ⟨inside _ mem,fun d => ?_⟩
    rcases only _ mem d with a|b
    · have := inj _ _ (by omega) (by omega) (Option.some.inj (fst.symm.trans a))
      omega
    have := inj _ _ (by omega) (by omega) (Option.some.inj (lst.symm.trans b))
    omega
  · intro i hi
    rw [get _ (by omega),get _ (by omega)]
    exact ch.getElem _ (by omega)
omit [DecidableRel G.Adj] in
private theorem combine {Q : Finset V} (qs : Q ⊆ S \ D)
    {x y : V} {a b L : List V} (xq : x ∈ Q) (yq : y ∈ Q)
    (u : OddLinkage.Exit G S D x (x::a)) (v : OddLinkage.Exit G S D y (y::b))
    (na : ∀ z ∈ a, z ∉ Q) (nb : ∀ z ∈ b, z ∉ Q)
    (sep : a.Disjoint b)
    (nd : L.Nodup) (chain : L.IsChain G.Adj)
    (inside : ∀ z ∈ L, z ∈ Q) (len : r ≤ L.length)
    (hL : L.head? = some x) (tL : L.getLast? = some y) :
    ∃ p, r ≤ p ∧ ∃ w, Ear G S D p w := by
  have nea : a ≠ [] := by
    intro h
    subst a
    exact (mem_sdiff.mp (qs xq)).2 (u.stop x (by simp))
  have neb : b ≠ [] := by
    intro h
    subst b
    exact (mem_sdiff.mp (qs yq)).2 (v.stop y (by simp))
  have ua : (x::a).getLast? = a.getLast? := by cases a <;> simp_all
  have vb : (y::b).getLast? = b.getLast? := by cases b <;> simp_all
  let P := a.reverse ++ L ++ b
  have start : P.head? = (x::a).getLast? := by
    unfold P
    rw [List.append_assoc,List.head?_append_of_ne_nil a.reverse (by simpa using nea),List.head?_reverse,ua]
  have stop : P.getLast? = (y::b).getLast? := by
    unfold P
    rw [List.getLast?_append_of_ne_nil _ neb,vb]
  have first : (a.reverse ++ L).Nodup := by
    refine List.nodup_append.mpr
      ⟨List.nodup_reverse.mpr (List.nodup_cons.mp u.nd).2,nd,?_⟩
    intro s hs t ht eq
    exact na s (List.mem_reverse.mp hs) (eq.symm ▸ inside t ht)
  have path : (a.reverse ++ L).IsChain G.Adj := by
    apply (List.isChain_reverse.mpr
      ((List.isChain_cons.mp u.chain).2.imp (fun _ _ e => e.symm))).append chain
    rw [List.getLast?_reverse,hL]
    intro s hs t ht
    have eq : x = t := Option.some.inj ht
    rw [← eq]
    exact ((List.isChain_cons.mp u.chain).1 _ hs).symm
  apply ofList (L:=P) _ _ _ (by rw [start];exact u.stop) (by rw [stop];exact v.stop)
  · intro z hz dz
    rw [start,stop]
    simp only [P,List.mem_append,List.mem_reverse] at hz
    rcases hz with (a1|l)|b1
    · exact .inl (u.interior _ (List.mem_cons_of_mem _ a1) dz)
    · exact False.elim ((mem_sdiff.mp (qs (inside _ l))).2 dz)
    exact .inr (v.interior _ (List.mem_cons_of_mem _ b1) dz)
  · have ap := List.length_pos_iff.mpr nea
    have bp := List.length_pos_iff.mpr neb
    simp only [P,List.length_append,List.length_reverse];omega
  · refine List.nodup_append.mpr ⟨first,(List.nodup_cons.mp v.nd).2,?_⟩
    intro s hs t ht eq
    subst t
    rcases List.mem_append.mp hs with a1|l
    · exact List.disjoint_left.mp sep (List.mem_reverse.mp a1) ht
    exact nb s ht (inside _ l)
  · apply path.append (List.isChain_cons.mp v.chain).2
    have ne : L ≠ [] := by intro e; simp [e] at hL
    rw [List.getLast?_append_of_ne_nil _ ne,tL]
    intro s hs t ht
    have eq : y = s := Option.some.inj hs
    rw [← eq]
    exact (List.isChain_cons.mp v.chain).1 t ht
  · intro z hz
    simp only [P,List.mem_append,List.mem_reverse] at hz
    rcases hz with (a1|l)|b1
    · exact u.inside _ (List.mem_cons_of_mem _ a1)
    · exact (mem_sdiff.mp (qs (inside _ l))).1
    exact v.inside _ (List.mem_cons_of_mem _ b1)
omit [DecidableRel G.Adj] in
theorem linkedEar (nc : OddBlock.NoCut G S) (sd : D ⊆ S) (size : 2 ≤ #D)
    {n : ℕ} (hn : 2 ≤ n) (len : 2*r ≤ n+3) (cycle : Occurs G (S \ D) n) :
    ∃ p, r ≤ p ∧ ∃ w, Ear G S D p w := by
  obtain ⟨f,fi,fm,fe⟩ := cycle
  let Q := univ.image f
  have qs : Q ⊆ S \ D := by
    intro x h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact fm _
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : f i ≠ f j := fi.ne (by simp [i,j])
  obtain ⟨a,b,u,v,dis⟩ := OddLinkage.two G nc sd size (f i) (f j)
    (mem_sdiff.mp (fm i)).1 (mem_sdiff.mp (fm j)).1 ne
  obtain ⟨x,hx,L,ex,lq,la⟩ := trim u (show f i ∈ Q from mem_image_of_mem _ (mem_univ _))
  obtain ⟨y,hy,R,ey,rq,rb⟩ := trim v (show f j ∈ Q from mem_image_of_mem _ (mem_univ _))
  have sep : L.Disjoint R := List.disjoint_left.mpr fun z zl zr =>
    List.disjoint_left.mp dis (la (List.mem_cons_of_mem _ zl)) (rb (List.mem_cons_of_mem _ zr))
  have xy := List.disjoint_iff_ne.mp dis x (la (by simp)) y (rb (by simp))
  obtain ⟨s,_,rfl⟩ := mem_image.mp hx
  obtain ⟨t,_,rfl⟩ := mem_image.mp hy
  obtain ⟨P,a1,a2,a3,a4,a5,a6⟩ := longerArc hn len fi fe s t (fun e => xy (congrArg f e))
  exact combine qs (mem_image_of_mem _ (mem_univ s)) (mem_image_of_mem _ (mem_univ t))
    ex ey lq rq sep a1 a2 a3 a4 a5 a6
theorem force53 (hk : 53 ≤ k) {t : ℕ} (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (nc : OddBlock.NoCut G S)
    (long : ∃ j, 17 ≤ j ∧ j%2 = 1 ∧ Occurs G S j) :
    Occurs G S (2*k+1) := by
  by_contra no
  obtain ⟨D,sd,r,count,lo,hi,δ,n,hn,len,cy⟩ :=
    denseAndCycle53 G hk ht size cap h weak long no
  have ear := linkedEar nc sd (by omega) (by omega) len cy
  exact no (closeLeast hk (by omega) weak sd count lo hi δ ear)
end Erdos556.OddEar
end

-- OddLong
section
namespace Erdos556.OddLong
open Finset SimpleGraph Six Levels OddBlock OddLinkage
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S Y T : Finset V} {k n : Nat}
def LongOdd (S : Finset V) := ∃ l : Nat, 17 ≤ l ∧ l % 2 = 1 ∧ Occurs G S l
theorem terminal (size : 2 ≤ #S) (low : #(S.filter fun x => d G S x ≤ 20) ≤ 1) :
    ∃ n : Nat, ∃ p : Nat → V, 0 < n ∧
      (∀ i, i < n → p i ∈ S) ∧
      (∀ i j, i < n → j < n → p i = p j → i = j) ∧
      (∀ i, i+1 < n → G.Adj (p i) (p (i+1))) ∧
      21 ≤ #((range n).filter fun i => G.Adj (p 0) (p i)) := by
  classical
  let ok := fun L : List V => L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ S
  have bound (L : List V) (h : ok L) : L.length ≤ #S := by
    rw [← List.toFinset_card_of_nodup h.1]
    exact card_le_card fun x hx => h.2.2 _ (List.mem_toFinset.mp hx)
  obtain ⟨x,xs,xh⟩ := exists_mem_notMem_of_card_lt_card (show
    #(S.filter fun x => d G S x ≤ 20) < #S by omega)
  have dx : 20 < d G S x := lt_of_not_ge fun e => xh (mem_filter.mpr ⟨xs,e⟩)
  obtain ⟨y,h⟩ := card_pos.mp (show 0 < #(N G S x) by change 0 < d G S x;omega)
  obtain ⟨ys,xy⟩ := mem_filter.mp h
  have small : ok [x,y] := ⟨by simp [xy.ne],by simp [xy],by simp [xs,ys]⟩
  let P := fun j : Nat => ∃ L, ok L ∧ L.length = j
  obtain ⟨m,hm,hmx⟩ := exists_max_image ((range (#S+1)).filter P) id
    ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),[x,y],small,rfl⟩⟩
  have best (L : List V) (h : ok L) : L.length ≤ m :=
    hmx _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound L h)),L,h,rfl⟩)
  have m2 : 2 ≤ m := best _ small
  obtain ⟨L,ol,len⟩ := (mem_filter.mp hm).2
  have nz : L ≠ [] := by intro e;rw [e] at len;simp at len;omega
  obtain ⟨a,r,good,eq,deg⟩ : ∃ a r, ok (a::r) ∧ (a::r).length=m ∧ 21 ≤ d G S a := by
    by_cases hd : 21 ≤ d G S (L.head nz)
    · exact ⟨_,L.tail,by rwa [List.cons_head_tail],by rwa [List.cons_head_tail],hd⟩
    have endhigh : 21 ≤ d G S (L.getLast nz) := by
      by_contra he
      have e := card_le_one.mp low _ (mem_filter.mpr ⟨ol.2.2 _ (List.head_mem nz),
        (by omega : d G S (L.head nz) ≤ 20)⟩) _ (mem_filter.mpr
          ⟨ol.2.2 _ (List.getLast_mem nz),by omega⟩)
      rw [List.head_eq_getElem,List.getLast_eq_getElem] at e
      have := ol.1.getElem_inj_iff.mp e
      omega
    have or : ok L.reverse :=
      ⟨List.nodup_reverse.mpr ol.1,List.isChain_reverse.mpr (ol.2.1.imp fun _ _ e => e.symm),
        fun _ h => ol.2.2 _ (List.mem_reverse.mp h)⟩
    obtain ⟨t,et⟩ := List.head?_eq_some_iff.mp (show L.reverse.head? = some (L.getLast nz) by
      rw [List.head?_reverse,List.getLast?_eq_getLast_of_ne_nil nz])
    exact ⟨_,t,et ▸ or,by rw [← et,List.length_reverse,len],endhigh⟩
  let p := fun i : Nat => (a::r)[i]?.getD a
  have atI (i : Nat) (hi : i < m) : p i = (a::r)[i]'(by omega) := by
    simp [p,List.getElem?_eq_getElem (show i < (a::r).length by omega)]
  have z : p 0 = a := rfl
  refine ⟨m,p,by omega,?_,?_,?_,?_⟩
  · intro i hi; rw [atI i hi]; exact good.2.2 _ (List.getElem_mem _)
  · intro i j hi hj e; rw [atI i hi,atI j hj] at e; exact good.1.getElem_inj_iff.mp e
  · intro i hi; rw [atI i (by omega),atI _ hi]; exact good.2.1.getElem _ (by omega)
  · have sub : N G S a ⊆ ((range m).filter fun i => G.Adj (p 0) (p i)).image p := by
      intro b hb
      obtain ⟨bs,ab⟩ := mem_filter.mp hb
      have bm : b ∈ a :: r := by
        by_contra no
        have hh := best (b::a::r) ⟨List.nodup_cons.mpr ⟨no,good.1⟩,
          List.IsChain.cons_cons ab.symm good.2.1,by
            intro t ht
            rcases List.mem_cons.mp ht with rfl|ht
            · exact bs
            · exact good.2.2 _ ht⟩
        rw [List.length_cons,eq] at hh;omega
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp bm
      have im : i < m := by omega
      have ep : p i = b := (atI i im).trans e
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr im,by rwa [ep,z]⟩,ep⟩
    exact deg.trans ((card_le_card sub).trans card_image_le)
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem chord {p : Nat → V} {i j : Nat}
    (mem : ∀ t, t < n → p t ∈ S)
    (inj : ∀ r s, r < n → s < n → p r = p s → r = s)
    (step : ∀ t, t+1 < n → G.Adj (p t) (p (t+1)))
    (hi : 1 ≤ i) (ij : i < j) (hj : j < n) (a : G.Adj (p 0) (p i))
    (b : G.Adj (p 0) (p j)) : Occurs G S (j-i+2) := by
  let w := fun r : Nat => if r = 0 then p 0 else p (i+r-1)
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro t ht;unfold w;split <;> exact mem _ (by omega)
  · intro r s hr hs h
    unfold w at h;split_ifs at h <;> have := inj _ _ (by omega) (by omega) h <;> omega
  · intro t ht
    by_cases h : t = 0
    · subst t;simpa [w] using a
    rw [show w t = p (i+t-1) by simp [w,h],
      show w (t+1) = p (i+t-1+1) by simp [w,show i+t-1+1=i+t by omega]]
    exact step _ (by omega)
  · simpa [w,Nat.add_sub_of_le ij.le] using b.symm
theorem big_even (size : 2 ≤ #S) (low : #(S.filter fun x => d G S x ≤ 20) ≤ 1)
    (miss : ¬ LongOdd G S) : ∃ l, 32 ≤ l ∧ l%2 = 0 ∧ Occurs G S l := by
  obtain ⟨n,p,_,mem,inj,step,many⟩ := terminal G size low
  let I := (range n).filter fun i => G.Adj (p 0) (p i)
  have d1 : 1 < n := by
    have e : #I ≤ n := (card_filter_le ..).trans (card_range n).le
    change 21 ≤ #I at many; omega
  have one := step 0 d1
  have cap (i) (h : i ∈ I) (even : i%2=0) : i ≤ 14 := by
    obtain ⟨r,a⟩ := mem_filter.mp h
    by_contra hh
    exact miss ⟨_,by omega,by omega,chord G mem inj step le_rfl (by omega : 1 < i)
      (mem_range.mp r) one a⟩
  obtain ⟨t,ht,ts⟩ := exists_mem_notMem_of_card_lt_card
    (show #(range 19) < #I by rw [card_range];exact lt_of_lt_of_le (by decide : 19 < 21) many)
  have t19 : 19 ≤ t := by rw [mem_range] at ts;omega
  have to' : t%2 = 1 := by have := cap t ht;omega
  let J := (range 31).filter fun i => i%2=1 ∨ 6 ≤ i ∧ i ≤ 14
  have cardJ : #J = 20 := by decide +kernel
  obtain ⟨j,hj,jn⟩ := exists_mem_notMem_of_card_lt_card
    (show #J < #I from cardJ.trans_lt many)
  have oj : j%2=1 := by
    by_contra h
    have b := cap j hj (by omega)
    have sm : j < 6 := by
      by_contra ge
      exact jn (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr ⟨by omega,b⟩⟩)
    obtain ⟨_,adj⟩ := mem_filter.mp hj
    have pos : 1 ≤ j := by
      by_contra hh
      rw [show j = 0 by omega] at adj
      exact adj.ne rfl
    have cyc := chord G mem inj step pos (by omega : j < t) (mem_range.mp (mem_filter.mp ht).1)
      adj (mem_filter.mp ht).2
    exact miss ⟨_,by omega,by omega,cyc⟩
  have large : 31 ≤ j := by
    by_contra h
    exact jn (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl oj⟩)
  have cyc := chord G mem inj step (by decide : 1 ≤ 1) (by omega : 1 < j)
    (mem_range.mp (mem_filter.mp hj).1) one (mem_filter.mp hj).2
  exact ⟨_,by omega,by omega,cyc⟩
section Arcs
omit [DecidableEq V] [DecidableRel G.Adj]
variable [NeZero n] {v : Fin n → V} {P : List V} {x y : V} {i j : Fin n}
theorem forward {h : Nat}
    (wide : 32 ≤ n) (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i)))
    (big : 16 ≤ h) (small : h < n) (arrive : i + Fin.ofNat n h = j)
    (head : P.head? = some (v j)) (last : P.getLast? = some (v i))
    (nd : P.Nodup) (chain : P.IsChain G.Adj) (inside : ∀ z ∈ P, z ∈ S)
    (only : ∀ t, v t ∈ P → t = i ∨ t = j) :
    Occurs G S (P.length+h-1) := by
  have nz : P ≠ [] := by intro e; simp [e] at head
  have pos : 0 < P.length := List.length_pos_of_ne_nil nz
  let w := fun r : Nat => if e : r < P.length then P[r] else v (i + Fin.ofNat n (r+1-P.length))
  have atP (r) (hr : r < P.length) : w r = P[r] := dif_pos hr
  have wh : w 0 = v j := by
    obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp head
    rfl
  have arc (r) (hr : P.length ≤ r+1) : w r = v (i + Fin.ofNat n (r+1-P.length)) := by
    by_cases e : r < P.length
    · rw [atP _ e,show r+1-P.length=0 by omega,Fin.ofNat_zero,add_zero]
      rw [List.getLast?_eq_getLast_of_ne_nil nz,List.getLast_eq_getElem] at last
      simpa [show r = P.length-1 by omega] using Option.some.inj last
    exact dif_neg e
  have distinct {a b} (ha : a < n) (hb : b < n)
      (e : i + Fin.ofNat n a = i + Fin.ofNat n b) : a = b := by
    have f := congrArg Fin.val (add_left_cancel e)
    simpa [Fin.val_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using f
  have away (r s : Nat) (hr : r < P.length) (hs : P.length ≤ s)
      (end' : s < P.length+h-1) (eq : w r = w s) : False := by
    rw [atP _ hr,arc _ (by omega)] at eq
    rcases only (i + Fin.ofNat n (s+1-P.length)) (eq ▸ List.getElem_mem hr) with e|e
    · have f := distinct (a:=s+1-P.length) (b:=0) (by omega) (by omega) (by simpa using e)
      omega
    · have f := distinct (by omega) small (e.trans arrive.symm);omega
  have step (r) (hr : P.length ≤ r+1) :
      G.Adj (w r) (v (i+Fin.ofNat n (r+2-P.length))) := by
    have f := vadj (i + Fin.ofNat n (r+1-P.length))
    rw [next_eq_add_one (by omega),add_assoc,← EvenCore.ofSucc (by omega),
      show r+1-P.length+1=r+2-P.length by omega] at f
    rwa [arc _ hr]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro r _
    by_cases hr : r < P.length
    · rw [atP _ hr];exact inside _ (List.getElem_mem _)
    rw [arc _ (by omega)];exact vs _
  · intro r s hr hs e
    by_cases a : r < P.length
    · by_cases b : s < P.length
      · rw [atP _ a,atP _ b] at e
        exact nd.getElem_inj_iff.mp e
      exact False.elim (away r s a (by omega) hs e)
    by_cases b : s < P.length
    · exact False.elim (away s r b (by omega) hr e.symm)
    rw [arc r (by omega),arc s (by omega)] at e
    have := distinct (by omega) (by omega) (vi e)
    omega
  · intro r _
    by_cases e : r+1 < P.length
    · rw [atP _ (by omega),atP _ e]
      exact chain.getElem _ e
    rw [arc (r+1) (by omega)]
    exact step r (by omega)
  · have f := step (P.length+h-1-1) (by omega)
    rw [show P.length+h-1-1+2-P.length=h by omega,arrive] at f
    rwa [wh]
theorem move {h : Nat} (le : h < n) (e : i.val+h=j.val ∨ i.val+h=j.val+n) :
    i + Fin.ofNat n h = j := by
  apply Fin.ext
  rw [Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt le]
  rcases e with e|e <;> simp [e,Nat.mod_eq_of_lt j.isLt]
theorem parity (wide : 32 ≤ n) (even : n%2=0)
    (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i))) (miss : ¬ LongOdd G S)
    (head : P.head? = some (v j)) (last : P.getLast? = some (v i))
    (nd : P.Nodup) (chain : P.IsChain G.Adj) (inside : ∀ z ∈ P, z ∈ S)
    (only : ∀ t, v t ∈ P → t = i ∨ t = j) (ne : i ≠ j) :
    (j.val+P.length)%2 = (i.val+1)%2 := by
  have pos : 2 ≤ P.length := by
    obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp head
    cases a with
    | nil => exact False.elim (ne (vi (Option.some.inj last).symm))
    | cons => simp
  have ineq : i.val ≠ j.val := fun e => ne (Fin.ext e)
  let h := if i.val < j.val then j.val-i.val else j.val+n-i.val
  have ar : 0 < h ∧ h < n ∧ (i.val+h=j.val ∨ i.val+h=j.val+n) := by unfold h;split <;> omega
  by_contra wrong
  by_cases he : 16 ≤ h
  · exact miss ⟨_,by omega,by omega,forward G wide vi vs vadj he ar.2.1
      (move ar.2.1 ar.2.2) head last nd chain inside only⟩
  have rev := forward G wide vi vs vadj (by omega : 16 ≤ n-h) (by omega)
    (move (i:=j) (j:=i) (by omega : n-h < n) (by omega))
    (by rw [List.head?_reverse,last] : P.reverse.head? = some (v i))
    (by rw [List.getLast?_reverse,head]) (List.nodup_reverse.mpr nd)
    (List.isChain_reverse.mpr (chain.imp fun _ _ e => e.symm))
    (fun _ hm => inside _ (List.mem_reverse.mp hm))
    (fun t ht => (only t (List.mem_reverse.mp ht)).symm)
  rw [List.length_reverse] at rev
  exact miss ⟨_,by omega,by omega,rev⟩
end Arcs
section Colouring
omit [DecidableRel G.Adj]
variable {f g : V → Nat} {x y : V} {L : List V}
def cutGraph (f : V → Nat) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ f x % 2 ≠ f y % 2
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨fun _ e => e.2 rfl⟩
omit [DecidableEq V] in
theorem chainMod (a : L.head? = some x) (b : L.getLast? = some y)
    (p : L.IsChain (cutGraph G f).Adj) : (f x + L.length)%2 = (f y + 1)%2 := by
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp a
  induction l generalizing x with
  | nil =>
    have h : x=y := Option.some.inj b
    rw [h];rfl
  | cons z l ih =>
    obtain ⟨⟨_,ne⟩,rest⟩ := List.isChain_cons_cons.mp p
    have h := ih (x:=z) rfl (by rwa [List.getLast?_cons_cons] at b) rest
    rw [List.length_cons];omega
omit [DecidableEq V] in
theorem exitCopy (e : Exit (cutGraph G f) T Y x L) (eq : ∀ z ∈ T, g z = f z) :
    Exit (cutGraph G g) T Y x L := by
  refine ⟨e.head,e.nd,?_,e.inside,e.stop,e.interior⟩
  rw [List.isChain_iff_getElem]
  intro i hi
  obtain ⟨a,h⟩ := e.chain.getElem i hi
  refine ⟨a,?_⟩
  rwa [eq _ (e.inside _ (List.getElem_mem _)),eq _ (e.inside _ (List.getElem_mem _))]
omit [DecidableEq V] in
theorem goodCopy (good : Good (cutGraph G f) T Y) (eq : ∀ z ∈ T, g z = f z) :
    Good (cutGraph G g) T Y := by
  intro u hu v hv hne
  obtain ⟨a,b,ea,eb,d⟩ := good u hu v hv hne
  exact ⟨a,b,exitCopy G ea eq,exitCopy G eb eq,d⟩
theorem paint (nd : L.Nodup) (outx : x ∉ L) (outy : y ∉ L)
    (ch : (x::(L++[y])).IsChain G.Adj)
    (eq : (f x+L.length+1)%2=f y%2) :
    ∃ g, (∀ z ∉ L, g z = f z) ∧ (x::(L++[y])).IsChain (cutGraph G g).Adj := by
  induction L generalizing x f with
  | nil =>
    refine ⟨f,fun _ _ => rfl,List.IsChain.cons_cons ⟨(List.isChain_cons_cons.mp ch).1,?_⟩
      (by simp)⟩
    simp only [List.length_nil] at eq;omega
  | cons a b ih =>
    obtain ⟨an,bn⟩ := List.nodup_cons.mp nd
    simp only [List.mem_cons,not_or] at outx outy
    obtain ⟨xa,tail⟩ := List.isChain_cons_cons.mp ch
    let c := fun z => if z=a then f x+1 else f z
    have ca : c a = f x+1 := by simp [c]
    have cy : c y = f y := by simp [c,outy.1]
    have alt : (c a+b.length+1)%2=c y%2 := by
      rw [ca,cy]; rw [List.length_cons] at eq;omega
    obtain ⟨g,gc,ch'⟩ := ih bn an outy.2 tail alt
    refine ⟨g,?_,List.IsChain.cons_cons ⟨xa,?_⟩ ch'⟩
    · intro z hz
      simp only [List.mem_cons,not_or] at hz
      rw [gc _ hz.2];simp [c,hz.1]
    · rw [gc _ outx.2,gc _ an,ca,show c x=f x by simp [c,outx.1]]
      omega
theorem earMod [NeZero n] {v : Fin n → V}
    (wide : 32 ≤ n) (even : n%2=0)
    (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i))) (miss : ¬ LongOdd G S)
    (ts : T ⊆ S) (yt : univ.image v ⊆ T)
    (good : Good (cutGraph G f) T (univ.image v)) (col : ∀ i, f (v i)%2=i.val%2)
    (xt : x ∈ T) (yt' : y ∈ T) (ne : x ≠ y) (ear : Ear G T S x y L) :
    (f x+L.length+1)%2=f y%2 := by
  obtain ⟨a,b,ea,eb,ds⟩ := good x xt y yt' ne
  have ha : a ≠ [] := by intro e;have := ea.head;simp [e] at this
  have hb : b ≠ [] := by intro e;have := eb.head;simp [e] at this
  obtain ⟨j,_,ja⟩ := mem_image.mp (ea.stop _ (List.getLast?_eq_getLast_of_ne_nil ha))
  obtain ⟨i,_,ib⟩ := mem_image.mp (eb.stop _ (List.getLast?_eq_getLast_of_ne_nil hb))
  have al : a.getLast? = some (v j) := by rw [ja,List.getLast?_eq_getLast_of_ne_nil ha]
  have bl : b.getLast? = some (v i) := by rw [ib,List.getLast?_eq_getLast_of_ne_nil hb]
  have ij : i ≠ j := by
    intro e
    exact List.disjoint_left.mp ds (List.mem_of_mem_getLast? al)
      (List.mem_of_mem_getLast? (e ▸ bl))
  have chain : (a.reverse ++ (L ++ b)).IsChain G.Adj := by
    have ac : a.reverse.IsChain G.Adj :=
      List.isChain_reverse.mpr (ea.chain.imp fun _ _ e => e.1.symm)
    have bc : b.IsChain G.Adj := eb.chain.imp fun _ _ e => e.1
    have c : ([x] ++ (L ++ [y])).IsChain G.Adj := ear.chain
    obtain ⟨_,d,e⟩ := List.isChain_append.mp c
    obtain ⟨r,_,s⟩ := List.isChain_append.mp d
    apply ac.append (r.append bc (by rw [eb.head];exact s))
    rw [List.getLast?_reverse,ea.head,List.head?_append,eb.head]
    simpa only [List.getLast?_singleton,List.head?_append,List.head?_cons] using e
  have away : a.reverse.Disjoint L := List.disjoint_left.mpr fun z hz hl =>
    (mem_sdiff.mp (ear.outside z hl)).2 (ea.inside _ (List.mem_reverse.mp hz))
  have away' : L.Disjoint b := List.disjoint_left.mpr fun z hl hz =>
    (mem_sdiff.mp (ear.outside z hl)).2 (eb.inside _ hz)
  have dis : a.reverse.Disjoint b := List.disjoint_left.mpr fun _ hm =>
    List.disjoint_left.mp ds (List.mem_reverse.mp hm)
  have nd := (List.nodup_reverse.mpr ea.nd).append (ear.nd.append eb.nd away')
    (List.disjoint_append_right.mpr ⟨away,dis⟩)
  have inside : ∀ z ∈ a.reverse ++ (L ++ b), z ∈ S := by
    intro z hz
    simp only [List.mem_append,List.mem_reverse] at hz
    rcases hz with h|h|h
    · exact ts (ea.inside _ h)
    · exact (mem_sdiff.mp (ear.outside _ h)).1
    · exact ts (eb.inside _ h)
  have only : ∀ t, v t ∈ a.reverse ++ (L ++ b) → t=i ∨ t=j := by
    intro t ht
    have m : v t ∈ univ.image v := mem_image_of_mem _ (mem_univ t)
    simp only [List.mem_append,List.mem_reverse] at ht
    rcases ht with h|h|h
    · exact Or.inr (vi (Option.some.inj ((ea.interior _ h m).symm.trans al)))
    · exact False.elim ((mem_sdiff.mp (ear.outside _ h)).2 (yt m))
    · exact Or.inl (vi (Option.some.inj ((eb.interior _ h m).symm.trans bl)))
  have par := parity G wide even vi vs vadj miss
    (by rw [List.head?_append,List.head?_reverse,al];rfl :
      (a.reverse ++ (L ++ b)).head?=some (v j))
    (by rw [List.getLast?_append,List.getLast?_append,bl];rfl)
    nd chain inside only ij
  rw [List.length_append,List.length_append,List.length_reverse] at par
  have ca := chainMod G ea.head al ea.chain
  have cb := chainMod G eb.head bl eb.chain
  have ci := col i
  have cj := col j
  omega
omit [DecidableEq V] in
theorem notCut (odd : OddIn G S)
    (proper : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x%2 ≠ f y%2) : False := by
  obtain ⟨l,hl,par,v,_,vs,adj⟩ := odd
  let a : Fin l := ⟨0,by omega⟩
  have alt (i : Fin l) := proper _ (vs i) _ (vs (next i)) (adj i)
  have val (i : Nat) (hi : i < l) : f (v ⟨i,hi⟩)%2=(f (v a)+i)%2 := by
    induction i with
    | zero => rfl
    | succ r ih =>
      have q : r < l := by omega
      have t := alt ⟨r,q⟩
      rw [show next (⟨r,q⟩ : Fin l)=⟨r+1,hi⟩ from Fin.ext (next_val_of_lt hi)] at t
      have := ih q
      omega
  have last := val (l-1) (by omega)
  have h := alt ⟨l-1,by omega⟩
  rw [show next (⟨l-1,by omega⟩ : Fin l)=a from Fin.ext (next_val_of_last
    (by change l-1+1=l;omega))] at h
  omega
theorem force [NeZero n] (wide : 32 ≤ n) (even : n%2=0)
    (ring : Occurs G S n) (odd : OddIn G S) (nc : NoCut G S) : LongOdd G S := by
  classical
  by_contra miss
  obtain ⟨v,vi,vs,vadj⟩ := ring
  let Y := univ.image v
  have size : 2 ≤ #Y := by
    unfold Y;rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin];omega
  have sub : Y ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact vs _
  let P := fun T => Y ⊆ T ∧ ∃ f : V → Nat,
    Good (cutGraph G f) T Y ∧ ∀ i, f (v i)%2=i.val%2
  let c := fun x => if e : ∃ i, v i=x then e.choose.val else 0
  have py : P Y := by
    refine ⟨Subset.refl _,c,fun u hu w hw uw =>
      ⟨[u],[w],root _ hu,root _ hw,by simp [uw.symm]⟩,?_⟩
    intro i
    have e : ∃ j, v j=v i := ⟨i,rfl⟩
    simp only [c,dif_pos e,vi e.choose_spec]
  obtain ⟨T,hT,best⟩ := exists_max_image (S.powerset.filter P) card
    ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr sub,py⟩⟩
  obtain ⟨ts,yt,f,good,col⟩ := mem_filter.mp hT
  have t := mem_powerset.mp ts
  by_cases e : T = S
  · subst T
    apply notCut G (f:=f) odd
    intro x hx y hy xy
    have ear : Ear G S S x y [] := ⟨by simp,by simp [xy],by simp⟩
    have par := earMod G wide even vi vs vadj miss (Subset.refl _) yt good col hx hy xy.ne ear
    simp only [List.length_nil] at par;omega
  obtain ⟨u,ut,w,wt,uw,L,np,h⟩ := cross G nc t (size.trans (card_le_card yt)) e
  have par := earMod G wide even vi vs vadj miss t yt good col ut wt uw h
  have out (r) (hr : r ∈ T) : r ∉ L :=
    fun m => (mem_sdiff.mp (h.outside _ m)).2 hr
  obtain ⟨g,eq,chain⟩ := paint G h.nd (out _ ut) (out _ wt) h.chain par
  have same : ∀ r ∈ T, g r = f r := fun _ hr => eq _ (out _ hr)
  let U := T ∪ L.toFinset
  have us : U ⊆ S := union_subset t (fun _ h' =>
    (mem_sdiff.mp (h.outside _ (List.mem_toFinset.mp h'))).1)
  have tu : T ⊆ U := subset_union_left
  have ear : Ear (cutGraph G g) T U u w L := ⟨h.nd,chain,fun z hz =>
    mem_sdiff.mpr ⟨mem_union_right _ (List.mem_toFinset.mpr hz),
      (mem_sdiff.mp (h.outside _ hz)).2⟩⟩
  have gu := extend _ (goodCopy G good same) tu yt ut wt uw ear (fun _ hm =>
    (mem_union.mp hm).imp_right List.mem_toFinset.mp)
  have gc : ∀ i, g (v i)%2=i.val%2 := fun i => by
    rw [same _ (yt (mem_image_of_mem _ (mem_univ i))),col]
  have equal := eq_of_subset_of_card_le tu (best U (mem_filter.mpr
    ⟨mem_powerset.mpr us,yt.trans tu,g,gu,gc⟩))
  obtain ⟨a,b,he⟩ := List.exists_cons_of_ne_nil np
  have al : a ∈ L := by rw [he];simp
  have au : a ∈ U := mem_union_right _ (List.mem_toFinset.mpr al)
  exact out a (equal.symm ▸ au) al
end Colouring
theorem long (hk : 20 ≤ k) (low : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (odd : OddIn G S) (nc : NoCut G S) :
    ∃ l : Nat, 17 ≤ l ∧ l % 2 = 1 ∧ Occurs G S l := by
  have size := odd_size G odd
  have b : #(S.filter fun x => d G S x ≤ 20) ≤ 1 :=
    le_trans (card_le_card fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      (mem_filter.mp hx).2.trans hk⟩) low
  by_contra miss
  obtain ⟨n,hn,even,ring⟩ := big_even G (by omega) b miss
  have : NeZero n := ⟨by omega⟩
  exact miss (force G hn even ring odd nc)
end Erdos556.OddLong
end

-- OddBip
section
namespace Erdos556.OddBip
open Finset SimpleGraph Levels OddBlock OddLong
variable {V : Type} (G : SimpleGraph V) {S : Finset V} {x y z : V} {f : V → Nat}
def Flip (S : Finset V) (x : V) (f : V → Nat) (z : V) :=
  ∃ (L : List V) (w : V), L.head? = some z ∧ L.getLast? = some w ∧
    L.Nodup ∧ L.IsChain G.Adj ∧ (∀ u ∈ L, u ∈ S) ∧ G.Adj x w ∧ f w%2 = 1
theorem spread (hz : Flip G S x f z) (ys : y ∈ S) (zy : G.Adj z y) : Flip G S x f y := by
  obtain ⟨L,w,hd,tl,nd,ch,mem,xw,fw⟩ := hz
  by_cases ym : y ∈ L
  · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp ym
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at tl
    exact ⟨y :: b,w,rfl,tl,nd.of_append_right,ch.right_of_append,
      fun u hu => mem _ (List.mem_append_right a hu),xw,fw⟩
  refine ⟨y::L,w,rfl,?_,List.nodup_cons.mpr ⟨ym,nd⟩,?_,?_,xw,fw⟩
  · obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp hd
    rwa [List.getLast?_cons_cons]
  · obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp hd
    exact List.IsChain.cons_cons zy.symm ch
  · intro u hu
    rcases List.mem_cons.mp hu with rfl|h
    · exact ys
    · exact mem _ h
theorem close {P : List V} (nd : P.Nodup) (chain : P.IsChain G.Adj)
    (mem : ∀ u ∈ P, u ∈ S) (head : P.head? = some x) (last : P.getLast? = some y)
    (xy : G.Adj x y) : Occurs G S P.length := by
  have nz : P ≠ [] := by intro e;simp [e] at head
  let w := fun i : Nat => P[i]?.getD x
  have atP (i : Nat) (hi : i < P.length) : w i = P[i] := by
    simp [w,List.getElem?_eq_getElem hi]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro i hi;rw [atP _ hi];exact mem _ (List.getElem_mem _)
  · intro i j hi hj e;rw [atP _ hi,atP _ hj] at e;exact nd.getElem_inj_iff.mp e
  · intro i hi;rw [atP _ (by omega),atP _ hi];exact chain.getElem i hi
  · have pos : 0 < P.length := List.length_pos_of_ne_nil nz
    rw [List.head?_eq_some_head nz,List.head_eq_getElem] at head
    rw [List.getLast?_eq_getLast_of_ne_nil nz,List.getLast_eq_getElem] at last
    rw [atP _ (by omega),atP _ pos,Option.some.inj head,Option.some.inj last]
    exact xy.symm
theorem agree [DecidableEq V] (h : ¬OddIn G (insert x S)) (nx : x ∉ S)
    (proper : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u%2 ≠ f v%2)
    (ys : y ∈ S) (xy : G.Adj x y) : Flip G S x f y ↔ f y%2=1 := by
  constructor
  · rintro ⟨L,w,hd,tl,nd,ch,mem,xw,fw⟩
    have p : L.IsChain (cutGraph G f).Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have e := ch.getElem i hi
      exact ⟨e,proper _ (mem _ (List.getElem_mem _)) _ (mem _ (List.getElem_mem _)) e⟩
    have alt := chainMod G hd tl p
    by_contra bad
    have nz : L ≠ [] := by intro e;simp [e] at hd
    have pos := List.length_pos_of_ne_nil nz
    have nd' := List.nodup_cons.mpr (show x ∉ L ∧ L.Nodup from ⟨fun hx => nx (mem _ hx),nd⟩)
    have ch' : (x :: L).IsChain G.Adj := by
      obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hd
      exact List.IsChain.cons_cons xy ch
    have tl' : (x :: L).getLast? = some w := by
      obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hd
      rwa [List.getLast?_cons_cons]
    have mem' : ∀ u ∈ x :: L, u ∈ insert x S := by
      intro u hu
      exact mem_insert.mpr ((List.mem_cons.mp hu).imp_right (mem _))
    have cyc := close G nd' ch' mem' rfl tl' xw
    rw [List.length_cons] at cyc
    exact h ⟨_,by omega,by omega,cyc⟩
  · intro fy
    exact ⟨[y],y,rfl,rfl,by simp,by simp,by simp [ys],xy,fy⟩
theorem colour (h : ¬OddIn G S) :
    ∃ f : V → Nat, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u%2 ≠ f v%2 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert x S nx ih =>
    have sub : ¬OddIn G S := by
      rintro ⟨l,hl,par,v,vi,vs,va⟩
      exact h ⟨l,hl,par,v,vi,fun i => mem_insert_of_mem (vs i),va⟩
    obtain ⟨f,p⟩ := ih sub
    let g := fun y => if y=x then 1 else if Flip G S x f y then f y+1 else f y
    have old (y) (hy : y ∈ S) :
        g y = if Flip G S x f y then f y+1 else f y := by
      simp [g,show y ≠ x from fun e => nx (e ▸ hy)]
    have new (y) (hy : y ∈ S) (xy : G.Adj x y) : g x%2 ≠ g y%2 := by
      rw [show g x=1 by simp [g],old _ hy,agree G h nx p hy xy]
      split <;> omega
    refine ⟨g,?_⟩
    intro u hu v hv e
    rcases mem_insert.mp hu with rfl|us
    · exact new v ((mem_insert.mp hv).resolve_left e.ne.symm) e
    rcases mem_insert.mp hv with rfl|vs
    · exact (new u us e.symm).symm
    have iff : Flip G S x f u ↔ Flip G S x f v :=
      ⟨fun m => spread G m vs e,fun m => spread G m us e.symm⟩
    have ne := p u us v vs e
    rw [old u us,old v vs,iff]
    split <;> omega
theorem bipOfNoOdd (h : ¬OddIn G S) :
    ∃ side : V → Bool, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → side x ≠ side y := by
  obtain ⟨f,hf⟩ := colour G h
  refine ⟨fun z => decide (f z%2=1),?_⟩
  intro x hx y hy xy e
  have ne := hf x hx y hy xy
  simp only [decide_eq_decide] at e
  omega
end Erdos556.OddBip
end

namespace Erdos556.Repair

theorem sideLawExact [hh : Fact OMA.R_Erdos556_erdos_556_R3_H4_R1.H1] {m k : ℕ} {c : Coloring m} {g : Color}
    (hk : 4 ≤ k) (avoid : ¬HasMonoCycle c (2*k+1)) : SideLaw c g k := by
  apply hh.out m k hk c.color c.symm _ g
  rintro ⟨f,r,fi,e⟩
  exact avoid ⟨f,r,fun _ _ h => fi h,e⟩

end Erdos556.Repair
section
variable [Fact OMA.R_Erdos556_erdos_556_R3_H4_R1.H1]

-- OddAggregate
section
namespace Erdos556.OddAggregate
open Finset SimpleGraph Six Levels OddGeneral
abbrev Word := Option Bool × Option Bool × Option Bool
abbrev Point := Bool × Bool × Bool
abbrev Slot := Color × Bool × Bool
def bit (x : Word) (i : Color) := if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2
def star (x : Word) (i : Color) : Prop := bit x i = none
instance (x : Word) (i : Color) : Decidable (star x i) :=
  inferInstanceAs (Decidable (bit x i = none))
def nstar (x : Word) :=
  (if star x 0 then 1 else 0) + (if star x 1 then 1 else 0) + (if star x 2 then 1 else 0 : ℕ)
def wt (x : Word) := match nstar x with
  | 0 => 8
  | 1 => 4
  | 2 => 2
  | _ => 1
def fits (w : Option Bool) (b : Bool) : Bool := w.isNone || w == some b
def val (x : Word) (p : Point) : ℕ :=
  if fits x.1 p.1 && fits x.2.1 p.2.1 && fits x.2.2 p.2.2 then wt x else 0
def meet (a b : Option Bool) : Bool := a.isNone || b.isNone || a == b
def overlaps (x y : Word) : Bool :=
  meet x.1 y.1 && meet x.2.1 y.2.1 && meet x.2.2 y.2.2
def cost (x y : Word) := if overlaps x y then min (wt x) (wt y) else 0
def loss (x y : Word) : ℕ :=
  if overlaps x y then
    if nstar x = 1 ∧ nstar y = 1 ∧ x ≠ y then 2
    else if nstar x = 2 ∧ (nstar y = 1 ∨ nstar y = 2) ∧
      ((!x.1.isNone && y.1.isNone) || (!x.2.1.isNone && y.2.1.isNone) ||
        (!x.2.2.isNone && y.2.2.isNone)) then 1
    else 0
  else 0
def label (e : Slot) : Word :=
  if e.1 = 0 then (none,some e.2.1,some e.2.2)
  else if e.1 = 1 then (some e.2.1,none,some e.2.2)
  else (some e.2.1,some e.2.2,none)
def eight (f : Point → ℕ) :=
  f (true,true,true)+f (true,true,false)+f (true,false,true)+f (true,false,false)+
  f (false,true,true)+f (false,true,false)+f (false,false,true)+f (false,false,false)
theorem eightSum (f : Point → ℕ) : ∑ p, f p = eight f := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,eight]
  omega
theorem mass : ∀ x : Word, eight (val x) = 8 ∧
    eight (fun p => val x p * val x p) = 8 * wt x ∧ wt x ≤ 8 ∧ nstar x ≤ 3 := by
  decide +kernel
set_option maxHeartbeats 1200000 in
theorem pay : ∀ x y : Word,
    eight (fun p => val x p * val y p) + 8*loss x y ≤ 8 * cost x y := by
  decide +kernel
theorem strictNoOdd {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : Finset V} {k : ℕ} (hk : 53 ≤ k) (size : #H ≤ 8*k+1)
    (st : strict G k H) (avoid : ¬ Occurs G H (2*k+1)) : ¬ OddBlock.OddIn G H := by
  intro odd
  obtain ⟨S,t,sub,large,up,attached,ht,h,w,o,nc⟩ :=
    OddBlock.extract G size (by omega) st odd avoid
  have cap : #S + k*t ≤ 8*k+1 := by
    rcases show t = 0 ∨ t = 1 by omega with e|e
    · simpa [e]
    · have := attached e
      rw [e,mul_one]; omega
  have seed := OddLong.long G (by omega) w o nc
  obtain ⟨f,fi,fm,fe⟩ := OddEar.force53 hk ht large cap h w nc seed
  exact avoid ⟨f,fi,fun i => sub (fm i),fe⟩
theorem allowed : ∀ x y : Word, ∀ j : Color, overlaps x y = true →
    star x j ∨ star y j ∨ bit x j = bit y j := by decide +kernel
theorem transverse : ∀ x : Word, nstar x = 2 →
    ∃ i : Color, ∀ y : Word, star y i → nstar y ≠ 3 → 1 ≤ loss x y := by decide +kernel
theorem smallLoss : ∀ x : Word, loss x x = 0 := by decide +kernel
theorem slots : ∀ e : Slot, nstar (label e) = 1 ∧
    (∀ i, star (label e) i ↔ i = e.1) ∧
    (∀ f : Slot, label e = label f → e = f) := by decide +kernel
theorem oneSlot : ∀ x : Word, nstar x = 1 → ∃ e : Slot, label e = x := by decide +kernel
variable {m k : ℕ} {c : Coloring m}
structure Pack (c : Coloring m) (k : ℕ) where
  B : Color → Finset (Vertex m)
  w : Vertex m → Word
  outside : ∀ i x, star (w x) i ↔ x ∉ B i
  separate : ∀ i x, x ∈ B i → ∀ y, y ∈ B i → (c.colourGraph i).Adj x y →
    bit (w x) i ≠ bit (w y) i
  floor : ∀ i, (3*k)/2 ≤ #((univ : Finset (Vertex m)) \ B i)
  cap : ∀ i, ∀ X ⊆ univ \ B i,
    edges (c.colourGraph i) X + ∑ x ∈ X, d (c.colourGraph i) (B i) x ≤ k * #X
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype V]
def pair (A B : Finset V) (x y : V) : ℕ :=
  if x ∈ A ∧ y ∈ B ∧ G.Adj x y then 1 else 0
theorem pairSum (A B : Finset V) :
    ∑ x, ∑ y, pair G A B x y = ∑ x ∈ A, d G B x := by
  calc
    _ = ∑ x, if x ∈ A then d G B x else 0 := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ A
      · rw [if_pos hx]
        unfold d N
        rw [card_filter,← univ_inter B,← sum_ite_mem]
        simp [pair,hx,ite_and]
      simp [pair,hx]
    _ = _ := by rw [sum_ite_mem,univ_inter]
theorem pairSwap (A B : Finset V) :
    ∑ x, ∑ y, pair G A B x y = ∑ x, ∑ y, pair G B A x y := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [pair,G.adj_comm (u:=y) (v:=x)]
  grind
end
namespace Pack
variable (T : Pack c k)
def levelSet (j : Color) (i : ℕ) :=
  (univ \ T.B j).filter fun x => i < wt (T.w x)
def paid (j : Color) (i : ℕ) (x y : Vertex m) :=
  let A := T.levelSet j i
  let G := c.colourGraph j
  pair G A A x y + pair G A (T.B j) x y + pair G (T.B j) A x y
theorem layer (j : Color) (i : ℕ) :
    ∑ x, ∑ y, T.paid j i x y ≤ 2*k*#(T.levelSet j i) := by
  let A := T.levelSet j i
  have h := T.cap j A (filter_subset ..)
  unfold paid
  simp only [sum_add_distrib]
  rw [pairSwap _ (T.B j) (T.levelSet j i),pairSum,pairSum,hand,Nat.mul_assoc]
  unfold A at h; omega
theorem payAt (x y : Vertex m) (ne : x ≠ y) (i : ℕ)
    (cheap : i < cost (T.w x) (T.w y)) :
    1 ≤ T.paid (c.color x y) i x y := by
  let j := c.color x y
  have ov : overlaps (T.w x) (T.w y) = true := by
    by_contra n
    simp [cost,n] at cheap
  rw [cost,if_pos ov] at cheap
  have u := lt_min_iff.mp cheap
  have e : (c.colourGraph j).Adj x y := ⟨ne,rfl⟩
  have one : x ∉ T.B j ∨ y ∉ T.B j := by
    rcases allowed _ _ j ov with a|b|d
    · exact .inl ((T.outside j x).mp a)
    · exact .inr ((T.outside j y).mp b)
    by_contra! h
    exact T.separate j x h.1 y h.2 e d
  change 1 ≤ T.paid j i x y
  by_cases a : x ∈ T.B j <;> by_cases b : y ∈ T.B j
  · exact False.elim (one.elim (fun n => n a) (fun n => n b))
  all_goals simp [paid,pair,levelSet,a,b,u.1,u.2,e]
def due (x y : Vertex m) : ℕ := if x = y then 0 else cost (T.w x) (T.w y)
theorem dueLe (x y : Vertex m) :
    T.due x y ≤ ∑ j : Color, ∑ i ∈ range 8, T.paid j i x y := by
  by_cases e : x = y
  · simp [due,e]
  rw [due,if_neg e]
  let b := cost (T.w x) (T.w y)
  have le : b ≤ 8 := by
    have := (mass (T.w x)).2.2.1
    unfold b cost; split <;> omega
  calc
    b = ∑ _ ∈ range b, 1 := by simp
    _ ≤ ∑ i ∈ range b, T.paid (c.color x y) i x y :=
      sum_le_sum fun i hi => T.payAt x y e i (mem_range.mp hi)
    _ ≤ ∑ i ∈ range 8, T.paid (c.color x y) i x y :=
      sum_le_sum_of_subset_of_nonneg (range_mono le) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := single_le_sum (f:=fun j => ∑ i ∈ range 8, T.paid j i x y)
      (fun _ _ => Nat.zero_le _) (mem_univ _)
theorem totalLayers (j : Color) :
    (∑ i ∈ range 8, #(T.levelSet j i)) =
      ∑ x, if star (T.w x) j then wt (T.w x) else 0 := by
  have re (i : ℕ) : T.levelSet j i =
      univ.filter fun x => star (T.w x) j ∧ i < wt (T.w x) := by
    ext x
    simp [levelSet,T.outside]
  simp only [re,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases a : star (T.w x) j
  · simp only [a,true_and,if_true]
    rw [← card_filter]
    have e : (range 8).filter (fun i => i < wt (T.w x)) = range (wt (T.w x)) := by
      ext i; simp; have := (mass (T.w x)).2.2.1; omega
    rw [e,card_range]
  simp [a]
theorem starCost : ∀ x : Word, (∑ j : Color, if star x j then wt x else 0) =
    nstar x * wt x := by
  intro x
  have u : (univ : Finset Color) = {0,1,2} := by decide
  rw [u]
  simp [nstar,Nat.add_mul,ite_mul,Nat.add_assoc]
theorem totalDue :
    ∑ x, ∑ y, T.due x y ≤ 2*k*∑ x, nstar (T.w x) * wt (T.w x) := by
  have swap (j : Color) :
      (∑ x, ∑ y, ∑ i ∈ range 8, T.paid j i x y) ≤
      2*k*∑ x, if star (T.w x) j then wt (T.w x) else 0 := by
    rw [← T.totalLayers, mul_sum]
    simp_rw [show ∀ x, (∑ y, ∑ i ∈ range 8, T.paid j i x y) =
      ∑ i ∈ range 8, ∑ y, T.paid j i x y from fun x => sum_comm]
    rw [sum_comm]
    exact sum_le_sum (fun i _ => T.layer j i)
  have all := sum_le_sum (s:=univ) fun j _ => swap j
  rw [← mul_sum, sum_comm (s:=univ) (t:=univ) (f:=fun j x => if star (T.w x) j then wt (T.w x) else 0)] at all
  simp only [starCost] at all
  apply le_trans _ all
  have cost := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => T.dueLe x y
  apply le_trans cost
  rw [sum_comm (f:=fun j x => ∑ y, ∑ i ∈ range 8, T.paid j i x y)]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)
def totalLoss := ∑ x, ∑ y, loss (T.w x) (T.w y)
def load (p : Point) := ∑ x, val (T.w x) p
theorem capacity :
    m*m + T.totalLoss ≤ (∑ x, wt (T.w x)) + 2*k*∑ x, nstar (T.w x) * wt (T.w x) := by
  have massSum : (∑ p, T.load p) = m*8 := by
    unfold load
    rw [sum_comm]
    have h := sum_const_nat (s:=univ) (f:=fun x => ∑ p, val (T.w x) p)
      (m:=8) (fun x _ => by rw [eightSum];exact (mass _).1)
    simpa using h
  have low : 8*(m*m) ≤ ∑ p, T.load p * T.load p := by
    have h (p : Point) : m*T.load p + m*T.load p ≤ T.load p*T.load p + m*m := by
      rcases le_total m (T.load p) with h|h
      · obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le h
        rw [eq]; grind
      obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le h
      have g : ∀ b : ℕ, (b+r)*b + (b+r)*b ≤ b*b + (b+r)*(b+r) := by intro b; grind
      exact (show ∀ a b : ℕ, a = b+r → a*b+a*b ≤ b*b+a*a from
        fun a b e => by rw [e]; exact g b) m _ eq
    have all := sum_le_sum (s:=univ) fun p _ => h p
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,massSum,sum_const,smul_eq_mul,
      show #(univ : Finset Point) = 8 by decide,Nat.mul_left_comm m m 8] at all
    rw [Nat.mul_comm m 8, Nat.mul_left_comm m 8] at all
    omega
  have per (x y : Vertex m) :
      (∑ p, val (T.w x) p * val (T.w y) p) + 8*loss (T.w x) (T.w y) ≤
        8*(T.due x y + if y = x then wt (T.w x) else 0) := by
    rw [eightSum]
    by_cases h : x = y
    · subst y; simp [due,smallLoss,(mass _).2.1]
    simpa [due,h,Ne.symm h] using pay (T.w x) (T.w y)
  have all := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => per x y
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,if_true] at all
  have eq : (∑ x, ∑ y, ∑ p, val (T.w x) p * val (T.w y) p) = ∑ p, T.load p*T.load p := by
    unfold load
    simp_rw [show ∀ x, (∑ y, ∑ p, val (T.w x) p * val (T.w y) p) =
      ∑ p, ∑ y, val (T.w x) p * val (T.w y) p from fun x => sum_comm]
    rw [sum_comm]
    simp only [sum_mul_sum]
  rw [eq] at all
  have := T.totalDue
  unfold totalLoss
  omega
def group (i : ℕ) := univ.filter fun x => nstar (T.w x) = i
theorem price (hk : 1 ≤ k) (x : Word) :
    wt x + 2*k*(nstar x * wt x) + (if nstar x = 0 then 8*k-4 else 0) +
    (if nstar x = 2 then 2 else 0) + (if nstar x = 3 then 2*k+3 else 0) = 8*k+4 := by
  have := (mass x).2.2.2
  rcases show nstar x = 0 ∨ nstar x = 1 ∨ nstar x = 2 ∨ nstar x = 3 by omega with h|h|h|h <;>
    simp [wt,h] <;> omega
theorem allowance (hk : 1 ≤ k) (eq : m = 8*k+1) :
    T.totalLoss + #(T.group 0)*(8*k-4) + #(T.group 2)*2 + #(T.group 3)*(2*k+3) ≤ 3*m := by
  have p := sum_congr (s₁:=(univ : Finset (Vertex m))) rfl fun x _ => price hk (T.w x)
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at p
  have tot : m*m + m*3 = 8*(m*k)+m*4 := by
    rw [← Nat.mul_add, show m+3 = 8*k+4 by omega,Nat.mul_add, Nat.mul_left_comm m 8]
  rw [Nat.mul_add #(T.group 3), Nat.mul_left_comm #(T.group 3) 2]
  have a := T.capacity
  unfold group
  omega
theorem faceCharge : #(T.group 2)*((3*k)/2-#(T.group 3)) ≤ T.totalLoss := by
  have row (x : Vertex m) (h : x ∈ T.group 2) :
      (3*k)/2-#(T.group 3) ≤ ∑ y, loss (T.w x) (T.w y) := by
    obtain ⟨i,forced⟩ := transverse _ (mem_filter.mp h).2
    let A := (univ \ T.B i) \ T.group 3
    have cover : univ \ T.B i ⊆ A ∪ T.group 3 := by
      intro y hy; by_cases d : y ∈ T.group 3
      · exact mem_union_right _ d
      exact mem_union_left _ (mem_sdiff.mpr ⟨hy,d⟩)
    have count := (T.floor i).trans ((card_le_card cover).trans (card_union_le ..))
    calc
      _ ≤ ∑ _ ∈ A, 1 := by rw [sum_const,smul_eq_mul,mul_one];omega
      _ ≤ ∑ y ∈ A, loss (T.w x) (T.w y) := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨a,b⟩ := mem_sdiff.mp hy
        exact forced _ ((T.outside i y).mpr (mem_sdiff.mp a).2)
          (fun e => b (mem_filter.mpr ⟨mem_univ _,e⟩))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have tot := sum_le_sum row
  rw [sum_const,smul_eq_mul] at tot
  exact tot.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))
theorem bounds (hk : 53 ≤ k) (eq : m = 8*k+1) :
    T.totalLoss ≤ 24*k+3 ∧ #(T.group 0) ≤ 3 ∧ #(T.group 2) ≤ 18 ∧ #(T.group 3) ≤ 11 := by
  have val := T.allowance (by omega) eq
  have a : #(T.group 0) ≤ 3 := by
    by_contra! bad
    have := Nat.mul_le_mul_right (8*k-4) (show 4 ≤ #(T.group 0) by omega)
    omega
  have b : #(T.group 3) ≤ 11 := by
    by_contra! bad
    have := Nat.mul_le_mul_right (2*k+3) (show 12 ≤ #(T.group 3) by omega)
    omega
  refine ⟨by omega,a,?_,b⟩
  by_contra! bad
  have p := T.faceCharge
  have := Nat.mul_le_mul_right ((3*k)/2-#(T.group 3)) (show 19 ≤ #(T.group 2) by omega)
  omega
end Pack
private theorem sideFloor (hk : 4 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1))
    (j : Color) (B : Finset (Vertex m)) (s : Vertex m → Bool)
    (col : ∀ x ∈ B, ∀ y ∈ B, (c.colourGraph j).Adj x y → s x ≠ s y)
    (cap : ∀ x ∉ B, d (c.colourGraph j) B x ≤ k) :
    (3*k)/2 ≤ #(univ \ B) := by
  let X := univ \ B
  let L := B.filter fun x => s x = false
  let R := B \ L
  have ls : L ⊆ B := filter_subset ..
  have rs : R ⊆ B := sdiff_subset
  have free (A : Finset (Vertex m)) (ab : A ⊆ B)
      (v : Bool) (mono : ∀ x ∈ A, s x = v) : Repair.Free c j A.toList := by
    intro x hx y hy ne e
    have a := mem_toList.mp hx
    have b := mem_toList.mp hy
    exact col x (ab a) y (ab b) ⟨ne,e⟩ ((mono _ a).trans (mono _ b).symm)
  have nd (A : Finset (Vertex m)) (ab : A ⊆ B) : (X.toList ++ A.toList).Nodup := by
    refine List.nodup_append.mpr ⟨X.nodup_toList,A.nodup_toList,?_⟩
    intro x hx y hy h
    subst y
    exact (mem_sdiff.mp (mem_toList.mp hx)).2 (ab (mem_toList.mp hy))
  have degree (A : Finset (Vertex m)) (ab : A ⊆ B) (x : Vertex m) (out : x ∉ B) :
      Repair.contacts c x j A.toList = d (c.colourGraph j) A x := by
    unfold Repair.contacts d N
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (A.nodup_toList.filter _),List.toFinset_filter,toList_toFinset]
    congr 1
    ext y
    rw [mem_filter,mem_filter,decide_eq_true_eq]
    exact ⟨fun p => ⟨p.1,fun e => out (e.symm ▸ ab p.1),p.2⟩,fun p => ⟨p.1,p.2.2⟩⟩
  have fl := free L ls false (fun x hx => (mem_filter.mp hx).2)
  have fr := free R rs true (by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    simpa [L,a] using b)
  have order : L.toList.length + R.toList.length + X.toList.length = 8*k+1 := by
    have b : #R+#L = #B := card_sdiff_add_card_eq_card ls
    have xs : #X+#B = m := (card_sdiff_add_card_eq_card (subset_univ B)).trans (by simp)
    simp only [length_toList]; omega
  have floor := Repair.correctedAssignment (σ:=0) hk avoid (Repair.sideLawExact hk avoid)
    order (nd L ls) (nd R rs) fl fr (by
      intro x hx
      have out := (mem_sdiff.mp (mem_toList.mp hx)).2
      rw [degree L ls x out,degree R rs x out,← split_d _ ls x]
      exact cap x out)
  simpa only [length_toList,Nat.sub_zero] using floor
private theorem best {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∃ B, strict G k B ∧ ∀ X ⊆ univ \ B, edges G X + ∑ x ∈ X, d G B x ≤ k * #X := by
  let f := fun B : Finset V => (edges G B : ℤ) - ↑(k * #B)
  obtain ⟨S,_,max⟩ := exists_max_image univ f univ_nonempty
  obtain ⟨B,_,st,h⟩ := optimize G S k
  refine ⟨B,st,?_⟩
  intro X xs
  have d : Disjoint X B := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (xs hx)).2)
  have m := max (X ∪ B) (mem_univ _)
  have e := split_edges G (show X ⊆ X ∪ B from subset_union_left)
  have rem : (X ∪ B) \ X = B := by
    ext v
    have n : v ∈ B → v ∉ X := fun b x => disjoint_left.mp d x b
    simp; tauto
  rw [rem] at e
  unfold f at m
  rw [card_union_of_disjoint d,Nat.mul_add] at m
  omega
theorem pack (hk : 53 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1)) :
    Nonempty (Pack c k) := by
  choose B st cap using fun j => best (c.colourGraph j) k
  have no (j : Color) : ¬ OddBlock.OddIn (c.colourGraph j) (B j) := by
    have lim : #(B j) ≤ m := (card_le_univ _).trans (by simp)
    apply strictNoOdd _ hk (by omega) (st j)
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,j,fun _ _ e => fi e,fun i => (fe i).2⟩
  choose side col using fun j => OddBip.bipOfNoOdd _ (no j)
  let b := fun x j => if x ∈ B j then some (side j x) else none
  let w := fun x => (b x 0,b x 1,b x 2)
  have entry (x : Vertex m) (j : Color) : bit (w x) j = b x j := by
    fin_cases j <;> rfl
  refine ⟨⟨B,w,?_,?_,?_,cap⟩⟩
  · intro i x; simp [star,entry,b]
  · intro i x hx y hy e
    simpa [entry,b,hx,hy] using col i x hx y hy e
  · intro i
    apply sideFloor (by omega) eq avoid i (B i) (side i) (col i)
    intro x hx
    have a := cap i {x} (singleton_subset_iff.mpr (by simp [hx]))
    rw [sum_singleton,card_singleton,mul_one] at a
    omega
end Erdos556.OddAggregate
end

-- OddRounding
section
namespace Erdos556.OddAggregate
open Finset
def blocks (e f : Slot) : Bool := e != f && overlaps (label e) (label f)
theorem twoLoss : ∀ e f : Slot, blocks e f → loss (label e) (label f) = 2 ∧
    loss (label f) (label e) = 2 := by decide +kernel
def barred (a b c e : Slot) := blocks e a || blocks e b || blocks e c
set_option maxHeartbeats 2000000 in
theorem slotTest : ∀ a b c : Slot,
    overlaps (label a) (label b) = false →
    overlaps (label a) (label c) = false →
    overlaps (label b) (label c) = false →
    (∃ i : Color, ∀ e : Slot, e.1 = i → barred a b c e = true) ∨
    (∀ e : Slot, e = a ∨ e = b ∨ e = c ∨ barred a b c e = true) := by
  decide +kernel
namespace Pack
variable {m k : ℕ} {c : Coloring m} (T : Pack c k)
def fiber (e : Slot) := univ.filter fun x => T.w x = label e
def heavy := univ.filter fun e => k < 3 * #(T.fiber e)
def row (x : Vertex m) := ∑ y, loss (T.w x) (T.w y)
def expensive := univ.filter fun x => 2*k < 3*T.row x
theorem memFiber {e : Slot} {x : Vertex m} : x ∈ T.fiber e ↔ T.w x = label e := by
  simp [fiber]
theorem distinctFibers {a b : Slot} (ne : a ≠ b) :
    Disjoint (T.fiber a) (T.fiber b) := by
  rw [disjoint_left]
  intro x u v
  exact ne ((slots a).2.2 b ((T.memFiber.mp u).symm.trans (T.memFiber.mp v)))
theorem fiberCap (hk : 53 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1)) (a : Slot) :
    #(T.fiber a) ≤ 2*k := by
  by_contra! big
  have cl : Repair.Clique c a.1 (T.fiber a).toList := by
    intro x hx y hy ne
    let j := c.color x y
    have wx := T.memFiber.mp (mem_toList.mp hx)
    have wy := T.memFiber.mp (mem_toList.mp hy)
    by_contra bad
    have s : ¬ star (label a) j := fun h => bad (((slots a).2.1 j).mp h)
    have xb : x ∈ T.B j := by
      by_contra n; exact s (wx ▸ (T.outside j x).mpr n)
    have yb : y ∈ T.B j := by
      by_contra n; exact s (wy ▸ (T.outside j y).mpr n)
    exact T.separate j x xb y yb ⟨ne,rfl⟩ (by rw [wx,wy])
  exact avoid (Repair.cliqueCycle cl (nodup_toList _) (by omega) (by rw [length_toList]; omega))
def other := T.group 0 ∪ T.group 2 ∪ T.group 3
theorem fewOther (hk : 53 ≤ k) (eq : m = 8*k+1) : #T.other ≤ 32 := by
  obtain ⟨_,r,q,z⟩ := T.bounds hk eq
  unfold other
  exact (card_union_le ..).trans
    ((Nat.add_le_add_right (card_union_le ..) _).trans (by omega))
theorem fromSlot (x : Vertex m) (h : x ∉ T.other) : ∃ e : Slot, x ∈ T.fiber e := by
  have n := (mass (T.w x)).2.2.2
  simp [other,group] at h
  obtain ⟨e,p⟩ := oneSlot _ (by omega : nstar (T.w x) = 1)
  exact ⟨e,T.memFiber.mpr p.symm⟩
theorem substantial (hk : 53 ≤ k) (eq : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1)) : 2 < #T.heavy := by
  have cover : univ ⊆ T.other ∪ univ.biUnion T.fiber := by
    intro x _
    by_cases p : x ∈ T.other
    · exact mem_union_left _ p
    obtain ⟨e,he⟩ := T.fromSlot x p
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_univ _,he⟩)
  have le := ((card_le_card cover).trans (card_union_le ..)).trans
    (Nat.add_le_add (T.fewOther hk eq) card_biUnion_le)
  rw [card_univ,Fintype.card_fin] at le
  have pay (e : Slot) (_ : e ∈ univ) :
      3 * #(T.fiber e) ≤ k + if e ∈ T.heavy then 5*k else 0 := by
    have := T.fiberCap hk avoid e
    by_cases h : e ∈ T.heavy
    · rw [if_pos h];omega
    rw [if_neg h]
    simp [heavy] at h
    omega
  have all := sum_le_sum pay
  rw [← mul_sum,sum_add_distrib,sum_const,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,smul_eq_mul,show #(univ : Finset Slot) = 12 by decide] at all
  by_contra! small
  have := Nat.mul_le_mul_right (5*k) small
  omega
theorem rowCost {x : Vertex m} {a b : Slot} (hx : x ∈ T.fiber a)
    (d : loss (label a) (label b) = 2) :
    #(T.fiber b)*2 ≤ T.row x := by
  have e : (∑ y ∈ T.fiber b, loss (T.w x) (T.w y)) = #(T.fiber b)*2 := by
    apply sum_const_nat
    intro y hy
    rw [T.memFiber.mp hx,T.memFiber.mp hy,d]
  rw [← e]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
private theorem product (hk : 53 ≤ k) {u v : ℕ} (h : k < 3*u) (g : k < 3*v)
    (p : u*(v*2)+v*(u*2) ≤ 24*k+3) : False := by
  have d := Nat.mul_le_mul (show k+1 ≤ 3*u by omega) (show k+1 ≤ 3*v by omega)
  have f : 52*k+6 ≤ k*k := by
    have := Nat.mul_le_mul_right k hk
    omega
  rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc 3,
    Nat.mul_left_comm u 3] at d
  rw [← Nat.mul_assoc,← Nat.mul_assoc v,Nat.mul_comm v u] at p
  omega
theorem matching (hk : 53 ≤ k) (eq : m = 8*k+1)
    {a b : Slot} (ha : a ∈ T.heavy) (hb : b ∈ T.heavy) (ne : a ≠ b) :
    overlaps (label a) (label b) = false := by
  by_contra! h
  have meet : blocks a b = true := by simp [blocks,h,ne]
  obtain ⟨u,v⟩ := twoLoss a b meet
  have x := sum_le_sum (s:=T.fiber a) fun _ hx => T.rowCost hx u
  have y := sum_le_sum (s:=T.fiber b) fun _ hy => T.rowCost hy v
  rw [sum_const,smul_eq_mul] at x y
  have z := Nat.add_le_add x y
  rw [← sum_union (T.distinctFibers ne)] at z
  have total : (∑ s ∈ T.fiber a ∪ T.fiber b, T.row s) ≤ T.totalLoss :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  exact product hk (mem_filter.mp ha).2 (mem_filter.mp hb).2
    (z.trans (total.trans (T.bounds hk eq).1))
theorem fewExpensive (hk : 53 ≤ k) (eq : m = 8*k+1) : #T.expensive ≤ 36 := by
  have steps := sum_le_sum (s:=T.expensive) (f:=fun _ => 2*k+1) (g:=fun x => 3*T.row x)
    fun x hx => show 2*k+1 ≤ 3*T.row x from (mem_filter.mp hx).2
  rw [sum_const,smul_eq_mul,← mul_sum] at steps
  have bound : (∑ x ∈ T.expensive, T.row x) ≤ T.totalLoss :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  by_contra! bad
  have h := Nat.mul_le_mul_right (2*k+1) (show 37 ≤ #T.expensive by omega)
  have := (T.bounds hk eq).1
  omega
theorem expensiveIf {a b : Slot} {x : Vertex m} (hx : x ∈ T.fiber a)
    (hb : b ∈ T.heavy) (h : blocks a b = true) : x ∈ T.expensive := by
  have d := T.rowCost hx (twoLoss _ _ h).1
  have v : k < 3 * #(T.fiber b) := (mem_filter.mp hb).2
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩
include T in
theorem impossible (hk : 53 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1)) :
    False := by
  obtain ⟨a,b,d,ha,hb,hd,ab,ad,bd⟩ := two_lt_card_iff.mp (T.substantial hk eq avoid)
  let F := T.other ∪ T.expensive
  have small : #F ≤ 68 := (card_union_le ..).trans
    (Nat.add_le_add (T.fewOther hk eq) (T.fewExpensive hk eq))
  have safe (x : Vertex m) (out : x ∉ F) :
      ∃ e : Slot, x ∈ T.fiber e ∧ barred a b d e = false := by
    have ax : x ∉ T.other := fun h => out (mem_union_left _ h)
    have bx : x ∉ T.expensive := fun h => out (mem_union_right _ h)
    obtain ⟨e,hx⟩ := T.fromSlot x ax
    have n (f : Slot) (h : f ∈ T.heavy) : blocks e f = false := by
      by_contra! pos; exact bx (T.expensiveIf hx h (by simpa using pos))
    exact ⟨e,hx,by simp [barred,n a ha,n b hb,n d hd]⟩
  rcases slotTest a b d (T.matching hk eq ha hb ab)
    (T.matching hk eq ha hd ad) (T.matching hk eq hb hd bd) with ⟨i,no⟩|only
  · have sub : univ \ T.B i ⊆ F := by
      intro x hx
      by_contra out
      obtain ⟨e,mx,safe'⟩ := safe x out
      have z := (T.outside i x).mpr (mem_sdiff.mp hx).2
      rw [T.memFiber.mp mx] at z
      exact Bool.false_ne_true (safe'.symm.trans (no _ (((slots e).2.1 _).mp z).symm))
    have := (T.floor i).trans ((card_le_card sub).trans small)
    omega
  · have sub : univ ⊆ F ∪ (T.fiber a ∪ T.fiber b ∪ T.fiber d) := by
      intro x _
      by_cases f : x ∈ F
      · exact mem_union_left _ f
      obtain ⟨e,hx,n⟩ := safe x f
      apply mem_union_right
      rcases only e with rfl|rfl|rfl|t
      · exact mem_union_left _ (mem_union_left _ hx)
      · exact mem_union_left _ (mem_union_right _ hx)
      · exact mem_union_right _ hx
      · exact False.elim (Bool.false_ne_true (n.symm.trans t))
    have z := T.fiberCap hk avoid
    have t := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add small
      ((card_union_le ..).trans (Nat.add_le_add
        ((card_union_le ..).trans (Nat.add_le_add (z a) (z b))) (z d)))))
    rw [card_univ,Fintype.card_fin] at t
    omega
end Pack
theorem ramsey_odd53 (n : ℕ) (hn : 107 ≤ n) (odd : n%2 = 1) :
    RamseyCycle n (4*n-3) := by
  intro c
  let k := n/2
  have hk : 53 ≤ k := by unfold k;omega
  have eq : 4*n-3 = 8*k+1 := by unfold k;omega
  by_contra no
  have avoid : ¬ HasMonoCycle c (2*k+1) := by
    rw [show 2*k+1 = n by unfold k;omega]
    exact no
  obtain ⟨T⟩ := pack hk eq avoid
  exact T.impossible hk eq avoid
end Erdos556.OddAggregate
end

-- OddTolerance
section
namespace Erdos556.OddAggregate
open Finset SimpleGraph Six Levels OddGeneral
variable {m k : ℕ} {c : Coloring m}
theorem floorWithLoss {σ : ℕ} (hk : 4 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1))
    (j : Color) (B : Finset (Vertex m)) (s : Vertex m → Bool)
    (col : ∀ x ∈ B, ∀ y ∈ B, (c.colourGraph j).Adj x y → s x ≠ s y)
    (cap : ∀ x ∉ B, d (c.colourGraph j) B x ≤ k+σ) :
    (3*k-σ)/2 ≤ #(univ \ B) := by
  let X := univ \ B
  let L := B.filter fun x => s x = false
  let R := B \ L
  have ls : L ⊆ B := filter_subset ..
  have rs : R ⊆ B := sdiff_subset
  have free (A : Finset (Vertex m)) (ab : A ⊆ B)
      (v : Bool) (mono : ∀ x ∈ A, s x = v) : Repair.Free c j A.toList := by
    intro x hx y hy ne e
    have a := mem_toList.mp hx
    have b := mem_toList.mp hy
    exact col x (ab a) y (ab b) ⟨ne,e⟩ ((mono _ a).trans (mono _ b).symm)
  have nd (A : Finset (Vertex m)) (ab : A ⊆ B) : (X.toList ++ A.toList).Nodup := by
    refine List.nodup_append.mpr ⟨X.nodup_toList,A.nodup_toList,?_⟩
    intro x hx y hy h
    subst y
    exact (mem_sdiff.mp (mem_toList.mp hx)).2 (ab (mem_toList.mp hy))
  have degree (A : Finset (Vertex m)) (ab : A ⊆ B) (x : Vertex m) (out : x ∉ B) :
      Repair.contacts c x j A.toList = d (c.colourGraph j) A x := by
    unfold Repair.contacts d N
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (A.nodup_toList.filter _),List.toFinset_filter,toList_toFinset]
    congr 1
    ext y
    rw [mem_filter,mem_filter,decide_eq_true_eq]
    exact ⟨fun p => ⟨p.1,fun e => out (e.symm ▸ ab p.1),p.2⟩,fun p => ⟨p.1,p.2.2⟩⟩
  have fl := free L ls false (fun x hx => (mem_filter.mp hx).2)
  have fr := free R rs true (by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    simpa [L,a] using b)
  have order : L.toList.length + R.toList.length + X.toList.length = 8*k+1 := by
    have b : #R+#L = #B := card_sdiff_add_card_eq_card ls
    have xs : #X+#B = m := (card_sdiff_add_card_eq_card (subset_univ B)).trans (by simp)
    simp only [length_toList]; omega
  have floor := Repair.correctedAssignment (σ:=σ) hk avoid (Repair.sideLawExact hk avoid)
    order (nd L ls) (nd R rs) fl fr (by
      intro x hx
      have out := (mem_sdiff.mp (mem_toList.mp hx)).2
      rw [degree L ls x out,degree R rs x out,← split_d _ ls x]
      exact cap x out)
  simpa only [length_toList] using floor
private theorem ordinaryOptimum {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∃ B, strict G k B ∧ ∀ X ⊆ univ \ B, edges G X + ∑ x ∈ X, d G B x ≤ k * #X := by
  let f := fun B : Finset V => (edges G B : ℤ) - ↑(k * #B)
  obtain ⟨S,_,max⟩ := exists_max_image univ f univ_nonempty
  obtain ⟨B,_,st,h⟩ := optimize G S k
  refine ⟨B,st,?_⟩
  intro X xs
  have d : Disjoint X B := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (xs hx)).2)
  have m := max (X ∪ B) (mem_univ _)
  have e := split_edges G (show X ⊆ X ∪ B from subset_union_left)
  have rem : (X ∪ B) \ X = B := by
    ext v
    have n : v ∈ B → v ∉ X := fun b x => disjoint_left.mp d x b
    simp; tauto
  rw [rem] at e
  unfold f at m
  rw [card_union_of_disjoint d,Nat.mul_add] at m
  omega
theorem packOfNoOdd (c : Coloring m) {k : ℕ} (hk : 16 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1))
    (no : ∀ g : Color, ∀ H : Finset (Vertex m), strict (c.colourGraph g) k H →
      ¬ OddBlock.OddIn (c.colourGraph g) H) :
    Nonempty (Pack c k) := by
  choose B st cap using fun j => ordinaryOptimum (c.colourGraph j) k
  choose side col using fun j => OddBip.bipOfNoOdd _ (no j (B j) (st j))
  let b := fun x j => if x ∈ B j then some (side j x) else none
  let w := fun x => (b x 0,b x 1,b x 2)
  have entry (x : Vertex m) (j : Color) : bit (w x) j = b x j := by
    fin_cases j <;> rfl
  refine ⟨⟨B,w,?_,?_,?_,cap⟩⟩
  · intro i x; simp [star,entry,b]
  · intro i x hx y hy e
    simpa [entry,b,hx,hy] using col i x hx y hy e
  · intro i
    apply floorWithLoss (σ:=0) (by omega) eq avoid i (B i) (side i) (col i)
    intro x hx
    have a := cap i {x} (singleton_subset_iff.mpr (by simp [hx]))
    rw [sum_singleton,card_singleton,mul_one] at a
    omega
namespace Pack
variable (T : Pack c k)
theorem fiberLimit (hk : 16 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1)) (a : Slot) :
    #(T.fiber a) ≤ 2*k := by
  by_contra! big
  have cl : Repair.Clique c a.1 (T.fiber a).toList := by
    intro x hx y hy ne
    let j := c.color x y
    have wx := T.memFiber.mp (mem_toList.mp hx)
    have wy := T.memFiber.mp (mem_toList.mp hy)
    by_contra bad
    have s : ¬ star (label a) j := fun h => bad (((slots a).2.1 j).mp h)
    have xb : x ∈ T.B j := by
      by_contra n; exact s (wx ▸ (T.outside j x).mpr n)
    have yb : y ∈ T.B j := by
      by_contra n; exact s (wy ▸ (T.outside j y).mpr n)
    exact T.separate j x xb y yb ⟨ne,rfl⟩ (by rw [wx,wy])
  exact avoid (Repair.cliqueCycle cl (nodup_toList _) (by omega) (by rw [length_toList]; omega))
private theorem vacantOne : ∀ a : Slot,
    #(univ.filter fun e => e ≠ a ∧ blocks e a = false) ≤ 7 := by
  decide +kernel
set_option maxHeartbeats 1600000 in
private theorem vacantTwo : ∀ a b : Slot, overlaps (label a) (label b) = false →
    #(univ.filter fun e => e ≠ a ∧ e ≠ b ∧ blocks e a = false ∧ blocks e b = false) ≤ 4 := by
  decide +kernel
private def threshold (k : ℕ) := if k = 16 then 10 else max 11 (k/2+2)
private theorem thresholdCost (hk : 16 ≤ k) : 24*k+3 < 4*(threshold k * threshold k) := by
  unfold threshold
  split
  · omega
  by_cases large : 21 ≤ k
  · have a : k+3 ≤ 2*max 11 (k/2+2) := by omega
    have p := Nat.mul_le_mul a a
    have b := Nat.mul_le_mul_right k large
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm _ 2] at p
    omega
  have p := Nat.mul_le_mul (le_max_left 11 (k/2+2)) (le_max_left 11 (k/2+2))
  omega
private def large := univ.filter fun e => threshold k ≤ #(T.fiber e)
private def costly := univ.filter fun x => nstar (T.w x) = 1 ∧ 2*threshold k ≤ T.row x
private def excess := T.other ∪ T.costly
private theorem excessCharge :
    #(T.group 2)*((3*k)/2-#(T.group 3)) + #T.costly * (2*threshold k) ≤ T.totalLoss := by
  have row (x : Vertex m) (h : x ∈ T.group 2) :
      (3*k)/2-#(T.group 3) ≤ ∑ y, loss (T.w x) (T.w y) := by
    obtain ⟨i,forced⟩ := transverse _ (mem_filter.mp h).2
    let A := (univ \ T.B i) \ T.group 3
    have cover : univ \ T.B i ⊆ A ∪ T.group 3 := by
      intro y hy; by_cases d : y ∈ T.group 3
      · exact mem_union_right _ d
      exact mem_union_left _ (mem_sdiff.mpr ⟨hy,d⟩)
    have count := (T.floor i).trans ((card_le_card cover).trans (card_union_le ..))
    calc
      _ ≤ ∑ _ ∈ A, 1 := by rw [sum_const,smul_eq_mul,mul_one];omega
      _ ≤ ∑ y ∈ A, loss (T.w x) (T.w y) := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨a,b⟩ := mem_sdiff.mp hy
        exact forced _ ((T.outside i y).mpr (mem_sdiff.mp a).2)
          (fun e => b (mem_filter.mpr ⟨mem_univ _,e⟩))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have tot := sum_le_sum row
  rw [sum_const,smul_eq_mul] at tot
  have extra := sum_le_sum (s:=T.costly) (f:=fun _ => 2*threshold k) (g:=T.row)
    fun _ hx => (mem_filter.mp hx).2.2
  rw [sum_const,smul_eq_mul] at extra
  have dis : Disjoint (T.group 2) T.costly := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2.1
    omega
  apply le_trans (Nat.add_le_add tot extra)
  change (∑ x ∈ T.group 2, T.row x) + (∑ x ∈ T.costly, T.row x) ≤ T.totalLoss
  rw [← sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
private theorem budget {r q z b : ℕ} (hk : 16 ≤ k)
    (pay : q*((3*k)/2-z)+b*(2*threshold k)+r*(8*k-4)+q*2+z*(2*k+3) ≤ 24*k+3) :
    r+q+z ≤ 16 ∧ r+q+z+b ≤ 23 := by
  have limit : z ≤ 11 := by
    by_contra! bad
    have := Nat.mul_le_mul_right (2*k+3) (show 12 ≤ z by omega)
    omega
  have point := Nat.mul_le_mul_left r (show (3*k)/2-z+2 ≤ 8*k-4 by omega)
  have qcost : (q+r)*((3*k)/2-z+2) + b*(2*threshold k)+z*(2*k+3) ≤ 24*k+3 := by
    rw [Nat.add_mul,Nat.mul_add q];omega
  have other : r+q+z ≤ 16 := by
    by_contra! bad
    have p := Nat.mul_le_mul_right ((3*k)/2-z+2) (show 17-z ≤ q+r by omega)
    rcases show z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 by omega with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [Nat.reduceSub] at p; omega)
  refine ⟨other,?_⟩
  have x := Nat.mul_le_mul_left (q+r) (show k+1 ≤ (3*k)/2-z+2+z by omega)
  have y := Nat.mul_le_mul_right z (show q+r ≤ 16 by omega)
  have t := Nat.mul_le_mul_left b (show k+1 ≤ 2*threshold k by unfold threshold;split <;> omega)
  have u := Nat.mul_le_mul_left z (show k+1+16 ≤ 2*k+3 by omega)
  by_contra! bad
  have a := Nat.mul_le_mul_right (k+1) (show 24 ≤ q+r+z+b by omega)
  rw [Nat.mul_add (q+r) _ z] at x
  rw [Nat.mul_add z, Nat.mul_comm z 16] at u
  rw [Nat.add_mul,Nat.add_mul (q+r)] at a
  omega
private theorem bounds16 (hk : 16 ≤ k) (eq : m = 8*k+1) :
    #T.other ≤ 16 ∧ #T.excess ≤ 23 ∧ T.totalLoss ≤ 24*k+3 := by
  have val := T.allowance (by omega) eq
  have charge := T.excessCharge
  obtain ⟨a,b⟩ := budget (r:=#(T.group 0)) (q:=#(T.group 2)) (z:=#(T.group 3))
    (b:=#T.costly) hk (by omega)
  have p : #T.other ≤ #(T.group 0)+#(T.group 2)+#(T.group 3) :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  exact ⟨p.trans a,(card_union_le ..).trans ((Nat.add_le_add_right p _).trans b),by omega⟩
private theorem largeDisjoint (hk : 16 ≤ k) (eq : m = 8*k+1)
    {a b : Slot} (ha : a ∈ T.large) (hb : b ∈ T.large) (ne : a ≠ b) :
    overlaps (label a) (label b) = false := by
  by_contra! h
  have meet : blocks a b = true := by simp [blocks,h,ne]
  obtain ⟨u,v⟩ := twoLoss a b meet
  have x := sum_le_sum (s:=T.fiber a) fun _ hx => T.rowCost hx u
  have y := sum_le_sum (s:=T.fiber b) fun _ hy => T.rowCost hy v
  rw [sum_const,smul_eq_mul] at x y
  have z := Nat.add_le_add x y
  rw [← sum_union (T.distinctFibers ne)] at z
  have total : (∑ s ∈ T.fiber a ∪ T.fiber b, T.row s) ≤ T.totalLoss :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have val := z.trans (total.trans (T.bounds16 hk eq).2.2)
  have product := Nat.mul_le_mul (mem_filter.mp ha).2 (mem_filter.mp hb).2
  rw [← Nat.mul_assoc,← Nat.mul_assoc #(T.fiber b),Nat.mul_comm #(T.fiber b) #(T.fiber a)] at val
  have := thresholdCost hk
  omega
private theorem freeSlot {x : Vertex m} (out : x ∉ T.excess) :
    ∃ e : Slot, x ∈ T.fiber e ∧ ∀ a ∈ T.large, blocks e a = false := by
  obtain ⟨e,hx⟩ := T.fromSlot x (fun h => out (mem_union_left _ h))
  refine ⟨e,hx,?_⟩
  intro a ha
  by_contra! h
  have row := T.rowCost hx (twoLoss e a (by simpa using h)).1
  have lim : threshold k ≤ #(T.fiber a) := (mem_filter.mp ha).2
  apply out
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by rw [T.memFiber.mp hx]; exact (slots e).1,
    by omega⟩)
private theorem lightUnion (L : Finset Slot) (out : ∀ a ∈ L, a ∉ T.large) :
    #(L.biUnion T.fiber) ≤ #L * (threshold k - 1) := by
  apply card_biUnion_le.trans
  apply le_trans _ (le_of_eq (show (∑ _ ∈ L, (threshold k-1)) = #L*(threshold k-1) by
    rw [sum_const,smul_eq_mul]))
  refine sum_le_sum fun a ha => ?_
  have low := out a ha
  simp [large] at low
  omega
private theorem enough (hk : 16 ≤ k) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1)) : 2 < #T.large := by
  obtain ⟨small,few,_⟩ := T.bounds16 hk eq
  have one : T.large.Nonempty := by
    by_contra bad
    have light := T.lightUnion univ (fun a _ h => bad ⟨a,h⟩)
    have cover : univ ⊆ T.other ∪ univ.biUnion T.fiber := by
      intro x _
      by_cases p : x ∈ T.other
      · exact mem_union_left _ p
      obtain ⟨e,he⟩ := T.fromSlot x p
      exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_univ _,he⟩)
    have pay := ((card_le_card cover).trans (card_union_le ..)).trans (Nat.add_le_add small light)
    rw [card_univ,Fintype.card_fin,show #(univ : Finset Slot) = 12 by decide] at pay
    unfold threshold at pay
    split at pay <;> omega
  obtain ⟨a,ha⟩ := one
  have second : ∃ b ∈ T.large, b ≠ a := by
    by_contra! only
    let L := univ.filter fun e => e ≠ a ∧ blocks e a = false
    have light := (T.lightUnion L (fun e he h => (mem_filter.mp he).2.1 (only e h))).trans
      (Nat.mul_le_mul_right _ (vacantOne a))
    have cover : univ ⊆ T.excess ∪ (T.fiber a ∪ L.biUnion T.fiber) := by
      intro x _
      by_cases p : x ∈ T.excess
      · exact mem_union_left _ p
      obtain ⟨e,he,out⟩ := T.freeSlot p
      apply mem_union_right
      by_cases d : e = a
      · exact mem_union_left _ (d ▸ he)
      exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,d,out a ha⟩,he⟩)
    have pay := ((card_le_card cover).trans (card_union_le ..)).trans
      (Nat.add_le_add few ((card_union_le ..).trans (Nat.add_le_add (T.fiberLimit hk avoid a) light)))
    rw [card_univ,Fintype.card_fin] at pay
    unfold threshold at pay
    split at pay <;> omega
  obtain ⟨b,hb,ne⟩ := second
  have dis := T.largeDisjoint hk eq ha hb ne.symm
  by_contra! bad
  have only (e : Slot) (he : e ∈ T.large) (x : e ≠ a) (y : e ≠ b) : False :=
    (two_lt_card_iff.mpr ⟨a,b,e,ha,hb,he,ne.symm,x.symm,y.symm⟩).not_ge bad
  let L := univ.filter fun e => e ≠ a ∧ e ≠ b ∧ blocks e a = false ∧ blocks e b = false
  have light := (T.lightUnion L (fun e he h =>
    only e h (mem_filter.mp he).2.1 (mem_filter.mp he).2.2.1)).trans
      (Nat.mul_le_mul_right _ (vacantTwo a b dis))
  have cover : univ ⊆ T.excess ∪ ((T.fiber a ∪ T.fiber b) ∪ L.biUnion T.fiber) := by
    intro x _
    by_cases p : x ∈ T.excess
    · exact mem_union_left _ p
    obtain ⟨e,he,out⟩ := T.freeSlot p
    apply mem_union_right
    by_cases d : e = a
    · exact mem_union_left _ (mem_union_left _ (d ▸ he))
    by_cases u : e = b
    · exact mem_union_left _ (mem_union_right _ (u ▸ he))
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_filter.mpr
      ⟨mem_univ _,d,u,out a ha,out b hb⟩,he⟩)
  have f := T.fiberLimit hk avoid
  have pay := ((card_le_card cover).trans (card_union_le ..)).trans
    (Nat.add_le_add few ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add (f a) (f b))) light)))
  rw [card_univ,Fintype.card_fin] at pay
  unfold threshold at pay
  split at pay <;> omega
include T in
theorem impossible16 (hk : 16 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1)) :
    False := by
  obtain ⟨a,b,d,ha,hb,hd,ab,ad,bd⟩ := two_lt_card_iff.mp (T.enough hk eq avoid)
  let F := T.excess
  have small : #F ≤ 23 := (T.bounds16 hk eq).2.1
  have safe (x : Vertex m) (out : x ∉ F) :
      ∃ e : Slot, x ∈ T.fiber e ∧ barred a b d e = false := by
    obtain ⟨e,hx,n⟩ := T.freeSlot out
    exact ⟨e,hx,by simp [barred,n a ha,n b hb,n d hd]⟩
  rcases slotTest a b d (T.largeDisjoint hk eq ha hb ab)
    (T.largeDisjoint hk eq ha hd ad) (T.largeDisjoint hk eq hb hd bd) with ⟨i,no⟩|only
  · have sub : univ \ T.B i ⊆ F := by
      intro x hx
      by_contra out
      obtain ⟨e,mx,safe'⟩ := safe x out
      have z := (T.outside i x).mpr (mem_sdiff.mp hx).2
      rw [T.memFiber.mp mx] at z
      exact Bool.false_ne_true (safe'.symm.trans (no _ (((slots e).2.1 _).mp z).symm))
    have := (T.floor i).trans ((card_le_card sub).trans small)
    omega
  · have sub : univ ⊆ F ∪ (T.fiber a ∪ T.fiber b ∪ T.fiber d) := by
      intro x _
      by_cases f : x ∈ F
      · exact mem_union_left _ f
      obtain ⟨e,hx,n⟩ := safe x f
      apply mem_union_right
      rcases only e with rfl|rfl|rfl|t
      · exact mem_union_left _ (mem_union_left _ hx)
      · exact mem_union_left _ (mem_union_right _ hx)
      · exact mem_union_right _ hx
      · exact False.elim (Bool.false_ne_true (n.symm.trans t))
    have z := T.fiberLimit hk avoid
    have t := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add small
      ((card_union_le ..).trans (Nat.add_le_add
        ((card_union_le ..).trans (Nat.add_le_add (z a) (z b))) (z d)))))
    rw [card_univ,Fintype.card_fin] at t
    omega
end Pack
end Erdos556.OddAggregate
end

-- OddLower
section
namespace Erdos556.OddLower
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}
def Safe (G : SimpleGraph V) (Q : Finset V) (x y : V) :=
  ∀ A ⊆ Q, x ∉ A → y ∉ A → A.Nonempty → ∀ z : V,
    ∃ a ∈ A, ∃ b ∈ Q, b ∉ A ∧ b ≠ z ∧ G.Adj a b
structure Route (G : SimpleGraph V) (Q : Finset V) (x y : V) (L : List V) : Prop where
  head : L.head? = some x
  stop : L.getLast? = some y
  inside : ∀ a ∈ L, a ∈ Q
  nd : L.Nodup
  chain : L.IsChain G.Adj
omit [DecidableRel G.Adj] in
theorem bypassSet (safe : Safe G Q x y) (qy : y ∈ Q) (ne : x ≠ y)
    {A : Finset V} (ay : y ∉ A) {z : V}
    (zq : z ∈ Q) (zx : z ≠ x)
    (closed : ∀ a ∈ A, ∀ b ∈ Q, G.Adj a b → b = x ∨ b = z ∨ b ∈ A) :
    ∃ L : List V, Route G (Q.erase x \ A) z y L := by
  classical
  let T := Q.erase x \ A
  let R := T.filter fun a => ∃ L : List V, Route G T a y L
  have rt : R ⊆ T := filter_subset ..
  have yt : y ∈ T := mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne.symm,qy⟩,ay⟩
  have yr : y ∈ R := mem_filter.mpr ⟨yt,[y],by constructor <;> simp [yt]⟩
  suffices z ∈ R from (mem_filter.mp this).2
  by_contra zr
  let B := Q.erase x \ R
  have bs : B ⊆ Q := sdiff_subset.trans (erase_subset ..)
  have zb : z ∈ B := mem_sdiff.mpr ⟨mem_erase.mpr ⟨zx,zq⟩,zr⟩
  have xb : x ∉ B := by simp [B]
  have yb : y ∉ B := by simp [B,yr]
  obtain ⟨a,ab,b,bq,nb,nx,e⟩ := safe B bs xb yb ⟨z,zb⟩ x
  have br : b ∈ R := by simpa [B,bq,nx] using nb
  have at' : a ∈ T := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp ab).1,fun ha => ?_⟩
    rcases closed a ha b bq e with bx|bz|ba
    · exact nx bx
    · exact zr (bz ▸ br)
    · exact (mem_sdiff.mp (rt br)).2 ba
  obtain ⟨L,h⟩ := (mem_filter.mp br).2
  have ar : a ∉ R := (mem_sdiff.mp ab).2
  have fresh : a ∉ L := by
    intro ha
    obtain ⟨l,r,eq⟩ := List.append_of_mem ha
    subst L
    apply ar
    apply mem_filter.mpr
    refine ⟨at',a::r,rfl,?_,fun u hu => h.inside _ (List.mem_append_right _ hu),
      (List.nodup_append.mp h.nd).2.1,?_⟩
    · simpa using h.stop
    · exact h.chain.suffix (List.suffix_append ..)
  apply ar
  apply mem_filter.mpr
  refine ⟨at',a::L,rfl,?_,?_,List.nodup_cons.mpr ⟨fresh,h.nd⟩,
    List.isChain_cons.mpr ⟨?_,h.chain⟩⟩
  · have nh : L ≠ [] := by intro q; have := h.head; simp [q] at this
    cases L with
    | nil => contradiction
    | cons b L => exact h.stop
  · intro w hw
    rcases List.mem_cons.mp hw with rfl|u
    · exact at'
    exact h.inside w u
  · rw [h.head]
    simpa using e
omit [DecidableRel G.Adj] in
theorem routeJoin {z : V} {A : Finset V} (sub : A ⊆ Q) (xq : x ∈ Q)
    (zq : z ∈ Q) {L R : List V}
    (l : Route G (insert x (insert z A)) x z L)
    (h : Route G (Q.erase x \ A) z y R) :
    ∃ T : List V, Route G Q x y T ∧ L.length ≤ T.length := by
  rcases List.eq_nil_or_concat L with l0 | ⟨B,b,lb⟩
  · have := l.head; simp [l0] at this
  rw [List.concat_eq_append] at lb
  subst L
  have bz : b = z := by simpa using l.stop
  subst b
  cases R with
  | nil => have := h.head; contradiction
  | cons b R =>
    have bz : b = z := by simpa using h.head
    subst b
    refine ⟨B ++ [z] ++ R,⟨?_,?_,?_,?_,?_⟩,by simp⟩
    · rw [List.head?_append_of_ne_nil _ (by simp)]
      exact l.head
    · rw [List.append_assoc,List.getLast?_append_of_ne_nil _ (by simp)]
      exact h.stop
    · intro w hw
      rcases List.mem_append.mp hw with hl|hr
      · have := l.inside _ hl
        simp only [mem_insert] at this
        rcases this with rfl|rfl|ma
        · exact xq
        · exact zq
        exact sub ma
      exact mem_of_mem_erase (mem_sdiff.mp (h.inside _ (List.mem_cons_of_mem _ hr))).1
    · refine List.nodup_append.mpr ⟨l.nd,(List.nodup_cons.mp h.nd).2,?_⟩
      intro a ha b hb e
      subst b
      obtain ⟨u,v⟩ := mem_sdiff.mp (h.inside _ (List.mem_cons_of_mem _ hb))
      have aa := l.inside _ ha
      simp only [mem_insert] at aa
      rcases aa with rfl|rfl|ma
      · exact (mem_erase.mp u).1 rfl
      · exact (List.nodup_cons.mp h.nd).1 hb
      exact v ma
    · exact l.chain.append_overlap (l₂:=[z]) h.chain (by simp)
theorem prescribed (safe : Safe G Q x y) (xq : x ∈ Q) (yq : y ∈ Q) (ne : x ≠ y)
    (internal : ∃ a ∈ Q, a ≠ x ∧ a ≠ y)
    (δ : ∀ a ∈ Q, a ≠ x → a ≠ y → r ≤ d G Q a) :
    ∃ L : List V, Route G Q x y L ∧ r+1 ≤ L.length := by
  induction Q using Finset.strongInductionOn generalizing x y r with
  | _ Q ih =>
    let I := (Q.erase x).erase y
    have sub : I ⊆ Q := (erase_subset ..).trans (erase_subset ..)
    have xi : x ∉ I := by simp [I]
    have yi : y ∉ I := by simp [I]
    obtain ⟨a,aq,ax,ay⟩ := internal
    have ni : I.Nonempty := ⟨a,by simp [I,aq,ax,ay]⟩
    obtain ⟨u,ui,b,bq,bi,by',ub⟩ := safe I sub xi yi ni y
    have eq : b = x := by by_contra nb; exact bi (by simp [I,bq,nb,by'])
    subst b
    obtain ⟨uy,ut⟩ := mem_erase.mp ui
    obtain ⟨ux,uq⟩ := mem_erase.mp ut
    have yt := mem_erase.mpr ⟨ne.symm,yq⟩
    by_cases rest : ∃ a ∈ Q.erase x, a ≠ u ∧ a ≠ y
    · by_cases ok : Safe G (Q.erase x) u y
      · have deg (a : V) (ha : a ∈ Q.erase x) (_ : a ≠ u) (ay : a ≠ y) :
            r-1 ≤ d G (Q.erase x) a := by
          have p := δ a (mem_of_mem_erase ha) (mem_erase.mp ha).1 ay
          rw [split_d G (erase_subset x Q)] at p
          have small := card_le_card (filter_subset (G.Adj a) (Q \ Q.erase x))
          conv_rhs at small => simp [sdiff_erase xq]
          change d G (Q \ Q.erase x) a ≤ 1 at small
          omega
        obtain ⟨L,l,m⟩ := ih _ (erase_ssubset xq) ok ut yt uy rest deg
        have fresh : x ∉ L := fun h => (mem_erase.mp (l.inside _ h)).1 rfl
        refine ⟨x::L,⟨rfl,?_,?_,List.nodup_cons.mpr ⟨fresh,l.nd⟩,
          List.isChain_cons.mpr ⟨by rw [l.head];simpa using ub.symm,l.chain⟩⟩,by simp;omega⟩
        · cases L with
          | nil => have := l.head; contradiction
          | cons _ _ => exact l.stop
        · intro v hv
          rcases List.mem_cons.mp hv with rfl|h
          · exact xq
          exact mem_of_mem_erase (l.inside _ h)
      unfold Safe at ok
      push Not at ok
      obtain ⟨A,as',au,ay,hA,w,block⟩ := ok
      have aq : A ⊆ Q := as'.trans (erase_subset ..)
      have ax : x ∉ A := fun h => (mem_erase.mp (as' h)).1 rfl
      obtain ⟨b,hb,z,zq,za,zx,bz⟩ := safe A aq ax ay hA x
      have zw : z = w := by
        by_contra nw
        exact block b hb z (mem_erase.mpr ⟨zx,zq⟩) za nw bz
      subst w
      have closed (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ Q) (e : G.Adj a b) :
          b = x ∨ b = z ∨ b ∈ A := by
        by_contra! h
        exact block a ha b (mem_erase.mpr ⟨h.1,hb⟩) h.2.2 h.2.1 e
      let T := insert x (insert z A)
      have ts : T ⊆ Q := insert_subset xq (insert_subset zq aq)
      have proper : T ⊂ Q := by
        refine ⟨ts,fun h => ?_⟩
        have a := h uq
        have b := h yq
        simp only [T,mem_insert,ux,ne.symm,au,ay,false_or,or_false] at a b
        exact uy (a.trans b.symm)
      have saf : Safe G T x z := by
        intro B bt bx bz non w
        have ba : B ⊆ A := by
          intro a ha
          have p := bt ha
          simp only [T,mem_insert] at p
          exact (p.resolve_left (by rintro rfl;contradiction)).resolve_left (by rintro rfl;contradiction)
        obtain ⟨u,hu,v,hv,vb,vw,e⟩ := safe B (ba.trans aq) bx (fun by' => ay (ba by')) non w
        exact ⟨u,hu,v,by simpa only [T,mem_insert] using closed u (ba hu) v hv e,vb,vw,e⟩
      have deg (a : V) (ha : a ∈ T) (na : a ≠ x) (nz : a ≠ z) : r ≤ d G T a := by
        have aa : a ∈ A := by simpa [T,na,nz] using ha
        apply (δ a (ts ha) na (by rintro rfl;contradiction)).trans
        apply card_le_card
        intro b hb
        obtain ⟨bq,e⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨by simpa only [T,mem_insert] using closed a aa b bq e,e⟩
      have ib : b ≠ x ∧ b ≠ z := ⟨by rintro rfl;contradiction,by rintro rfl;contradiction⟩
      obtain ⟨L,l,m⟩ := ih T proper saf (by simp [T]) (by simp [T]) zx.symm
        ⟨b,by simp [T,hb],ib⟩ deg
      obtain ⟨R,f⟩ := bypassSet safe yq ne ay zq zx closed
      obtain ⟨P,p,q⟩ := routeJoin aq xq zq l f
      exact ⟨P,p,m.trans q⟩
    have cover (v : V) (vq : v ∈ Q) (vx : v ≠ x) (vy : v ≠ y) : v = u := by
      by_contra hu
      exact rest ⟨v,mem_erase.mpr ⟨vx,vq⟩,hu,vy⟩
    obtain ⟨v,hv,w,wq,wi,wx,e⟩ := safe I sub xi yi ni x
    have vu := cover v (sub hv) (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1
    have wy : w = y := by by_contra nw; exact wi (by simp [I,wq,nw,wx])
    subst v w
    have h : r ≤ 2 := by
      have sm : N G Q u ⊆ {x,y} := by
        intro b hb
        obtain ⟨bq,e⟩ := mem_filter.mp hb
        simp only [mem_insert,mem_singleton]
        by_contra! m
        exact e.ne (cover _ bq m.1 m.2).symm
      exact (δ u uq ux uy).trans ((card_le_card sm).trans (by simp [ne]))
    exact ⟨[x,u,y],⟨rfl,rfl,by simp [xq,uq,yq],by simp [ne,ux.symm,uy],
      by simp [ub.symm,e]⟩,by simp;omega⟩
theorem extractDense {q : ℕ} (pos : 0 < q) (dense : q*(#S-1) < edges G S) :
    ∃ Q ⊆ S, 3 ≤ #Q ∧ (∀ x ∈ Q, q < d G Q x) ∧
      ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Safe G Q x y := by
  let F := S.powerset.filter fun Q => q*(#Q-1) < edges G Q
  have fn : F.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,dense⟩⟩
  obtain ⟨Q,h,m⟩ := exists_min_image F card fn
  obtain ⟨sub,good⟩ := mem_filter.mp h
  have qs := mem_powerset.mp sub
  have small (A : Finset V) (a : A ⊂ Q) : edges G A ≤ q*(#A-1) := by
    by_contra! e
    have l := m A (mem_filter.mpr ⟨mem_powerset.mpr (a.1.trans qs),e⟩)
    exact (card_lt_card a).not_ge l
  have size : 3 ≤ #Q := by
    have b := bound_edges G Q
    unfold pairs at b
    by_contra! bad
    rcases show #Q = 0 ∨ #Q = 1 ∨ #Q = 2 by omega with n|n|n <;> simp [n] at b good <;> omega
  refine ⟨Q,qs,size,?_,?_⟩
  · intro x hx
    have sm := small _ (erase_ssubset hx)
    have de := EvenCore.peel G (singleton_subset_iff.mpr hx)
    rw [sdiff_singleton_eq_erase,sum_singleton] at de
    have ec := card_erase_add_one hx
    rw [show #Q-1 = #(Q.erase x)-1+1 by omega,Nat.mul_add,mul_one] at good
    omega
  intro x hx y hy ne A aq ax ay na z
  by_contra! block
  have rest : 2 ≤ #(Q \ A) := by
    have su : ({x,y} : Finset V) ⊆ Q \ A := insert_subset (mem_sdiff.mpr ⟨hx,ax⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hy,ay⟩))
    simpa [ne] using card_le_card su
  have le := card_sdiff_add_card_eq_card aq
  have nz := card_pos.mpr na
  have sq : Q \ A ⊂ Q := ⟨sdiff_subset,fun t => by have := card_le_card t;omega⟩
  have sm := small _ sq
  have p : q * #A < edges G A + ∑ a ∈ A, d G (Q \ A) a := by
    rw [show #Q-1 = #(Q \ A)-1 + #A by omega,Nat.mul_add,split_edges G aq] at good
    omega
  have zb : z ∈ Q \ A := by
    by_contra h
    have zero (a : V) (ha : a ∈ A) : d G (Q \ A) a = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro b hb
      obtain ⟨bu,e⟩ := mem_filter.mp hb
      exact block a ha b (mem_sdiff.mp bu).1 (mem_sdiff.mp bu).2
        (by rintro rfl;contradiction) e
    rw [sum_eq_zero zero,add_zero] at p
    have s := small A ⟨aq,fun t => ax (t hx)⟩
    have l := Nat.mul_le_mul_left q (Nat.sub_le #A 1)
    omega
  obtain ⟨zq,za⟩ := mem_sdiff.mp zb
  have iz := card_insert_of_notMem za
  have sub' : insert z A ⊆ Q := insert_subset zq aq
  have s := small (insert z A) ⟨sub',fun t => by have := card_le_card t;omega⟩
  have ia : A ⊆ insert z A := subset_insert ..
  rw [split_edges G ia,iz,Nat.add_sub_cancel] at s
  have pay : ∑ a ∈ A, d G (Q \ A) a ≤ ∑ a ∈ A, d G (insert z A \ A) a := by
    apply sum_le_sum
    intro a ha
    apply card_le_card
    intro b hb
    obtain ⟨bu,e⟩ := mem_filter.mp hb
    have bz : b = z := by
      by_contra ne
      exact block a ha b (mem_sdiff.mp bu).1 (mem_sdiff.mp bu).2 ne e
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨by simp [bz],(mem_sdiff.mp bu).2⟩,e⟩
  omega
omit [DecidableRel G.Adj] in
private theorem ofList {L : List V} (nd : L.Nodup) (ch : L.IsChain G.Adj)
    (inside : ∀ x ∈ L, x ∈ S) (start : ∀ x ∈ L.head?, x ∈ D)
    (stop : ∀ x ∈ L.getLast?, x ∈ D)
    (only : ∀ x ∈ L, x ∈ D → L.head? = some x ∨ L.getLast? = some x)
    (len : r+2 ≤ L.length) : ∃ p, r ≤ p ∧ ∃ v, Ear G S D p v := by
  have ne : L ≠ [] := by intro e; rw [e] at len; simp at len
  let v := fun i : ℕ => L[i]?.getD (L.head ne)
  let p := L.length-2
  have size : L.length = p+2 := by unfold p; omega
  have get (i : ℕ) (hi : i < L.length) : v i = L[i] := by simp [v,List.getElem?_eq_getElem hi]
  have fst : L.head? = some (v 0) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),get]
  have lst : L.getLast? = some (v (p+1)) := by
    rw [List.getLast?_eq_getElem?,show L.length-1=p+1 by omega,
      List.getElem?_eq_getElem (by omega),get]
  have inj (i j : ℕ) (hi : i ≤ p+1) (hj : j ≤ p+1) (eq : v i = v j) : i = j := by
    rw [get _ (by omega),get _ (by omega)] at eq
    exact nd.getElem_inj_iff.mp eq
  refine ⟨p,by omega,v,start _ fst,stop _ lst,?_,inj,?_⟩
  · intro i lo hi
    have mem : v i ∈ L := by rw [get _ (by omega)]; exact List.getElem_mem _
    apply mem_sdiff.mpr
    refine ⟨inside _ mem,fun d => ?_⟩
    rcases only _ mem d with a|b
    · have := inj _ _ (by omega) (by omega) (Option.some.inj (fst.symm.trans a))
      omega
    have := inj _ _ (by omega) (by omega) (Option.some.inj (lst.symm.trans b))
    omega
  · intro i hi
    rw [get _ (by omega),get _ (by omega)]
    exact ch.getElem _ (by omega)
omit [DecidableRel G.Adj] in
private theorem combine {Q : Finset V} (qs : Q ⊆ S \ D)
    {x y : V} {a b L : List V} (xq : x ∈ Q) (yq : y ∈ Q)
    (u : OddLinkage.Exit G S D x (x::a)) (v : OddLinkage.Exit G S D y (y::b))
    (na : ∀ z ∈ a, z ∉ Q) (nb : ∀ z ∈ b, z ∉ Q)
    (sep : a.Disjoint b)
    (nd : L.Nodup) (chain : L.IsChain G.Adj)
    (inside : ∀ z ∈ L, z ∈ Q) (len : r ≤ L.length)
    (hL : L.head? = some x) (tL : L.getLast? = some y) :
    ∃ p, r ≤ p ∧ ∃ w, Ear G S D p w := by
  have nea : a ≠ [] := by
    intro h
    subst a
    exact (mem_sdiff.mp (qs xq)).2 (u.stop x (by simp))
  have neb : b ≠ [] := by
    intro h
    subst b
    exact (mem_sdiff.mp (qs yq)).2 (v.stop y (by simp))
  have ua : (x::a).getLast? = a.getLast? := by cases a <;> simp_all
  have vb : (y::b).getLast? = b.getLast? := by cases b <;> simp_all
  let P := a.reverse ++ L ++ b
  have start : P.head? = (x::a).getLast? := by
    unfold P
    rw [List.append_assoc,List.head?_append_of_ne_nil a.reverse (by simpa using nea),List.head?_reverse,ua]
  have stop : P.getLast? = (y::b).getLast? := by
    unfold P
    rw [List.getLast?_append_of_ne_nil _ neb,vb]
  have first : (a.reverse ++ L).Nodup := by
    refine List.nodup_append.mpr
      ⟨List.nodup_reverse.mpr (List.nodup_cons.mp u.nd).2,nd,?_⟩
    intro s hs t ht eq
    exact na s (List.mem_reverse.mp hs) (eq.symm ▸ inside t ht)
  have path : (a.reverse ++ L).IsChain G.Adj := by
    apply (List.isChain_reverse.mpr
      ((List.isChain_cons.mp u.chain).2.imp (fun _ _ e => e.symm))).append chain
    rw [List.getLast?_reverse,hL]
    intro s hs t ht
    have eq : x = t := Option.some.inj ht
    rw [← eq]
    exact ((List.isChain_cons.mp u.chain).1 _ hs).symm
  apply ofList (L:=P) _ _ _ (by rw [start];exact u.stop) (by rw [stop];exact v.stop)
  · intro z hz dz
    rw [start,stop]
    simp only [P,List.mem_append,List.mem_reverse] at hz
    rcases hz with (a1|l)|b1
    · exact .inl (u.interior _ (List.mem_cons_of_mem _ a1) dz)
    · exact False.elim ((mem_sdiff.mp (qs (inside _ l))).2 dz)
    exact .inr (v.interior _ (List.mem_cons_of_mem _ b1) dz)
  · have ap := List.length_pos_iff.mpr nea
    have bp := List.length_pos_iff.mpr neb
    simp only [P,List.length_append,List.length_reverse];omega
  · refine List.nodup_append.mpr ⟨first,(List.nodup_cons.mp v.nd).2,?_⟩
    intro s hs t ht eq
    subst t
    rcases List.mem_append.mp hs with a1|l
    · exact List.disjoint_left.mp sep (List.mem_reverse.mp a1) ht
    exact nb s ht (inside _ l)
  · apply path.append (List.isChain_cons.mp v.chain).2
    have ne : L ≠ [] := by intro e; simp [e] at hL
    rw [List.getLast?_append_of_ne_nil _ ne,tL]
    intro s hs t ht
    have eq : y = s := Option.some.inj hs
    rw [← eq]
    exact (List.isChain_cons.mp v.chain).1 t ht
  · intro z hz
    simp only [P,List.mem_append,List.mem_reverse] at hz
    rcases hz with (a1|l)|b1
    · exact u.inside _ (List.mem_cons_of_mem _ a1)
    · exact (mem_sdiff.mp (qs (inside _ l))).1
    exact v.inside _ (List.mem_cons_of_mem _ b1)
omit [DecidableRel G.Adj] in
private theorem outerLink (nc : OddBlock.NoCut G S) (sd : D ⊆ S) (size : 2 ≤ #D)
    (qs : Q ⊆ S \ D) (big : 3 ≤ #Q)
    (paths : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
      ∃ P : List V, Route G Q x y P ∧ r ≤ P.length) :
    ∃ p, r ≤ p ∧ ∃ w, Ear G S D p w := by
  obtain ⟨i,ih⟩ := card_pos.mp (show 0 < #Q by omega)
  obtain ⟨j,jh⟩ := card_pos.mp (show 0 < #(Q.erase i) by rw [card_erase_of_mem ih];omega)
  obtain ⟨ne,jq⟩ := mem_erase.mp jh
  obtain ⟨a,b,u,v,dis⟩ := OddLinkage.two G nc sd size i j
    (mem_sdiff.mp (qs ih)).1 (mem_sdiff.mp (qs jq)).1 ne.symm
  obtain ⟨x,hx,L,ex,lq,la⟩ := trim u ih
  obtain ⟨y,hy,R,ey,rq,rb⟩ := trim v jq
  have sep : L.Disjoint R := List.disjoint_left.mpr fun z zl zr =>
    List.disjoint_left.mp dis (la (List.mem_cons_of_mem _ zl)) (rb (List.mem_cons_of_mem _ zr))
  have xy := List.disjoint_iff_ne.mp dis x (la (by simp)) y (rb (by simp))
  obtain ⟨P,hp,len⟩ := paths x hx y hy xy
  exact combine qs hx hy ex ey lq rq sep hp.nd hp.chain hp.inside len hp.head hp.stop
theorem earOfDensity (nc : OddBlock.NoCut G S) (sd : D ⊆ S) (size : 2 ≤ #D)
    {L : Finset V} (sub : L ⊆ S \ D) {q : ℕ} (pos : 0 < q) (rq : r ≤ q+2)
    (dense : q*(#L-1) < edges G L) :
    ∃ p, r ≤ p ∧ ∃ w, Ear G S D p w := by
  obtain ⟨Q,ql,big,δ,safe⟩ := extractDense pos dense
  apply outerLink nc sd size (ql.trans sub) big
  intro x hx y hy ne
  have hm : 0 < #((Q.erase x).erase y) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),card_erase_of_mem hx]
    omega
  obtain ⟨a,ha⟩ := card_pos.mp hm
  obtain ⟨ay,t⟩ := mem_erase.mp ha
  obtain ⟨ax,aq⟩ := mem_erase.mp t
  obtain ⟨P,hp,n⟩ := prescribed (safe x hx y hy ne) hx hy ne ⟨a,aq,ax,ay⟩
    (r:=q+1) (fun a h _ _ => δ _ h)
  exact ⟨P,hp,by omega⟩
def capTest (k l : ℕ) : Prop :=
  let d := min l (2*k-21)
  let m := 8*k+1-l
  (k+1)*(pairs d + peelCost l) + l*m + k*m + k*(l-(k+1)) <
    (k+1)*(k*l+1+peelCost d) + k*k
instance (k l : ℕ) : Decidable (capTest k l) := by unfold capTest; infer_instance
set_option maxHeartbeats 3000000 in
theorem test : ∀ i : Fin 23, ∀ j : Fin 44,
    17+2*j.val < 2*(30+i.val) → capTest (30+i.val) (17+2*j.val) := by
  decide +kernel
theorem price_mono {d n : ℕ} (le : d ≤ n) (big : 4 ≤ n) :
    pairs d + peelCost n ≤ pairs n + peelCost d := by
  induction n, big using Nat.le_induction with
  | base =>
    rcases show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega with rfl|rfl|rfl|rfl|rfl <;> decide
  | succ n hn ih =>
    by_cases eq : d = n+1
    · rw [eq]
    have p := ih (by omega)
    have step : pairs (n+1) = pairs n + n := by
      unfold pairs
      rw [Nat.add_sub_cancel,Nat.mul_sub,mul_one,Nat.add_mul,one_mul]
      have := Nat.mul_le_mul_left n (show 1 ≤ n by omega)
      rw [mul_one] at this
      omega
    rw [peelCost,step]; omega
def deficit (k r : ℕ) := k*(2*k+1-r)+1 - pairs (2*k+1-r)
def target (r : ℕ) := max 1 (r-2)
def numTest (k r : ℕ) : Prop :=
  let q := target r
  let w := k-q-1
  13*q + k < deficit k r ∧
  13*14+6*k+4*w < 14*w+2*deficit k r ∧
  13*(6*k+21)+6*k+4*w < (6*k+21)*w + 2*deficit k r
instance (k r : ℕ) : Decidable (numTest k r) := by unfold numTest; infer_instance
set_option maxHeartbeats 1500000 in
theorem test2 : ∀ i : Fin 23, ∀ j : Fin 20, numTest (30+i.val) (2+j.val) := by
  decide +kernel
theorem margin {m a : ℕ} (hk : 30 ≤ k) (up : k ≤ 52) (lo : 2 ≤ r) (hi : r ≤ 21)
    (ma : 14 ≤ m) (mb : m ≤ 6*k+21) (half : m ≤ 2*a+4) :
    13*m+6*k+2*a+2*(target r*a) < 2*(k*a)+2*deficit k r := by
  let w := k-target r-1
  have wz : w+target r+1 = k := by unfold w target; omega
  have h := test2 ⟨k-30,by omega⟩ ⟨r-2,by omega⟩
  simp only [show 30+(k-30)=k by omega,show 2+(r-2)=r by omega,numTest] at h
  obtain ⟨_,p,g⟩ := h
  change 13*14+6*k+4*w < 14*w+2*deficit k r at p
  change 13*(6*k+21)+6*k+4*w < (6*k+21)*w + 2*deficit k r at g
  have mid : 13*m+6*k+4*w < m*w+2*deficit k r := by
    by_cases bh : 13 ≤ w
    · have y := Nat.mul_le_mul_left (m-14) bh
      rw [Nat.sub_mul,Nat.sub_mul] at y
      have u := Nat.mul_le_mul_right w ma
      omega
    · have y := Nat.mul_le_mul_left (6*k+21-m) (show w ≤ 13 by omega)
      rw [Nat.sub_mul,Nat.sub_mul] at y
      have u := Nat.mul_le_mul_right w mb
      omega
  have x := Nat.mul_le_mul_right w half
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm a w] at x
  have z := congrArg (fun u => u*a) wz
  simp only [Nat.add_mul,one_mul] at z
  omega
private theorem singleton {z a m : ℕ} (hm : 2*k ≤ m) (ha : z+a ≤ m) :
    a * min k z + k*k ≤ k*m := by
  have ha' : a + min k z ≤ m := by omega
  have h := Nat.mul_le_mul_left (min k z) ha'
  have h' := Nat.mul_le_mul_right (m-(k+min k z)) (show min k z ≤ k by omega)
  have h1 := congrArg (fun t => min k z * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  have h2 := congrArg (fun t => k * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  simp only [Nat.mul_add] at h h1 h2
  rw [Nat.mul_comm a]
  rw [Nat.mul_comm k (min k z)] at h2
  omega
theorem lowCost (hk : 30 ≤ k) (up : k ≤ 52) (ht : t ≤ 1)
    (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (hl : 17 ≤ l) (odd : l%2 = 1)
    (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    ∃ D ⊆ C, ∃ r, #D+r = 2*k+1 ∧ 2 ≤ r ∧ r ≤ 21 ∧
      (∀ x ∈ D, #D+2 ≤ 2 * d G D x) ∧
      k * #(S \ C) + deficit k r ≤ OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k := by
  let U := S \ C
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  obtain ⟨D,dc,δ,jj,aa⟩ := panDemands G h sub (by omega)
  have dl := (card_le_card dc).trans hC.le
  rw [hC] at jj aa
  have demand := Nat.mul_le_mul_left (k+1) jj
  have a := retainedSupport G (by omega) hC sub cycle avoid k
  have c := exceptionCost G (by omega) hC sub cycle avoid (by omega : l ≤ 2*k+1)
    (b:=l) (fun x _ => (card_le_card (filter_subset ..)).trans hC.le)
  have exc := Nat.mul_le_mul_left k c
  have counts_le : counts G C U 0 + counts G C U 1 ≤ #U := by
    unfold counts
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
    · rw [Finset.disjoint_left]
      intro x p q
      have v := (mem_filter.mp p).2
      have w := (mem_filter.mp q).2
      omega
  let m := 8*k+1-l
  have w := Nat.mul_le_mul_left k ht
  rw [mul_one] at w
  have um : #U + k*t ≤ m := by unfold m; omega
  have pay := Nat.mul_le_mul_left l um
  rw [Nat.mul_add] at pay
  have att := Nat.mul_le_mul_right (k*t) (show k+1 ≤ k+l by omega)
  rw [Nat.add_mul k l] at att
  have jm := singleton (k:=k) (show 2*k ≤ m-k*t by unfold m;omega)
    (counts_le.trans (by omega))
  rw [Nat.mul_sub] at jm
  have lower : 2*k ≤ #D+20 := by
    by_contra! bad
    let u := min l (2*k-21)
    have price := Nat.mul_le_mul_left (k+1)
      (price_mono (d:=#D) (n:=u) (by unfold u;omega) (by unfold u;omega))
    have t0 := test ⟨k-30,by omega⟩ ⟨(l-17)/2,by omega⟩
    simp only [show 30+(k-30)=k by omega,show 17+2*((l-17)/2)=l by omega] at t0
    have t1 := t0 (by omega)
    change (k+1)*(pairs u + peelCost l) + l*m + k*m + k*(l-(k+1)) <
      (k+1)*(k*l+1+peelCost u) + k*k at t1
    have owed := Nat.mul_le_mul_left k (show k*t ≤ m by omega)
    simp only [Nat.mul_add] at price demand t1
    unfold U at *
    omega
  let r := 2*k+1-#D
  have dr : #D+r = 2*k+1 := by unfold r;omega
  have fee : peelCost l ≤ peelCost #D + k * (l-#D) := by
    suffices ∀ i : ℕ, #D ≤ i → i ≤ l → peelCost i ≤ peelCost #D + k*(i-#D)
      from this l dl le_rfl
    intro i le
    induction i, le using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      intro small
      have := ih (by omega)
      rw [peelCost,show i+1-#D = i-#D+1 by omega,Nat.mul_add,mul_one]
      omega
  rw [← card,Nat.mul_add] at aa
  have kd := Nat.mul_le_mul_left k dl
  rw [Nat.mul_sub] at fee
  refine ⟨D,dc,r,dr,by omega,by omega,δ,?_⟩
  unfold deficit
  rw [show 2*k+1-r = #D by omega]
  have le := bound_edges G D
  have cost : pairs #D ≤ k * #D := by
    unfold pairs
    have b := Nat.mul_le_mul_left #D (show #D-1 ≤ 2*k by omega)
    rw [Nat.mul_left_comm,Nat.mul_comm #D k] at b
    omega
  unfold U at *
  omega
private theorem lowPay {a b r : ℕ} (hk : 30 ≤ k) (hu : l+1 ≤ 2*k)
    (small : a ≤ (l+2)/3) (ret : 2 ≤ a → b = r) :
    (k+5)*a ≤ (k+5)*(1 + if a+b ≤ k then k else 0) + 3*(a*(r+1)) := by
  by_cases weak : a+b ≤ k
  · rw [if_pos weak]
    have := Nat.mul_le_mul_left (k+5) (show a ≤ 1+k by omega)
    omega
  rw [if_neg weak,add_zero,mul_one]
  by_cases light : a ≤ 1
  · have := Nat.mul_le_mul_left (k+5) light
    omega
  have le := Nat.mul_le_mul_right a (show k+5 ≤ 3*(r+1) by have := ret (by omega); omega)
  rw [Nat.mul_assoc, Nat.mul_comm (r+1)] at le
  omega
theorem lows30 (hk : 30 ≤ k) (up : k ≤ 52) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    {L : Finset V} (ls : L ⊆ S \ C) (low : ∀ x ∈ L, d G C x ≤ (l+2)/3) :
    2 * OddGeneral.contacts G C L ≤ 2*(#L + k) + 11*#(S \ C) := by
  let U := S \ C
  let R := retained G (d G C)
  have law (x : V) (hx : x ∈ L) :
      (k+5)*d G C x ≤ (k+5)*(1 + if d G S x ≤ k then k else 0) +
        3*(d G C x*(d R U x + 1)) := by
    rw [split_d G sub x]
    apply lowPay hk hu (low x hx)
    intro h
    change #(U.filter (G.Adj x)) = #(U.filter (R.Adj x))
    congr 1
    ext y
    rw [mem_filter,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have a := sum_le_sum law
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const, smul_eq_mul,mul_one] at a
  have wt : #(L.filter fun x => d G S x ≤ k) ≤ 1 :=
    (card_le_card (filter_subset_filter _ (ls.trans sdiff_subset))).trans weak
  have wx := Nat.mul_le_mul_right k wt
  have raw : (∑ x ∈ L, d G C x * (d R U x + 1)) ≤ l * #U :=
    (sum_le_sum_of_subset_of_nonneg ls (fun _ _ _ => Nat.zero_le _)).trans
      (chargeAll G (by omega) hC sub cycle avoid)
  have factor : 6*l ≤ (k+5)*11 := by
    omega
  have fac := Nat.mul_le_mul_right #U factor
  rw [Nat.mul_assoc,Nat.mul_assoc] at fac
  have cash := Nat.mul_le_mul_left (k+5)
    (Nat.add_le_add_left (show #(L.filter fun x => d G S x ≤ k) * k ≤ k by omega) #L)
  apply Nat.le_of_mul_le_mul_left (c:=k+5) _ (by omega)
  rw [Nat.mul_add, Nat.mul_left_comm (k+5) 2, Nat.mul_left_comm (k+5) 2]
  unfold OddGeneral.contacts
  change 2 * ((k+5) * ∑ x ∈ L, d G C x) ≤
    2 * ((k+5)*(#L+k)) + (k+5)*(11*#U)
  omega
theorem exterior30 (hk : 30 ≤ k) (up : k ≤ 52) (lo : 2 ≤ r) (hi : r ≤ 21)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (hl : 17 ≤ l) (odd : l%2 = 1) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (dl : 2*k+1 ≤ l+r)
    (h : k * #(S \ C) + deficit k r ≤ OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k) :
    ∃ L ⊆ S \ C, target r * (#L-1) < edges G L := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have parts : #L + #H = #U := card_sdiff_add_card_eq_card hs
  by_cases small : #U ≤ 13
  · have test := test2 ⟨k-30,by omega⟩ ⟨r-2,by omega⟩
    simp only [show 30+(k-30)=k by omega,show 2+(r-2)=r by omega,numTest] at test
    have pay := test.1
    have le : OddGeneral.contacts G C U ≤ k * #U := by
      refine sumPair G (by omega) ?_
      intro x hx y hy ne
      exact (pair_cap G (by omega) hC sub cycle avoid x hx y hy ne).trans hu
    have q := Nat.mul_le_mul_left (target r) (show #U-1 ≤ 13 by omega)
    refine ⟨U,Subset.rfl,?_⟩
    unfold U at *
    omega
  obtain ⟨a,b,c⟩ := highs53 G hl odd hu hC sub cycle avoid weak hs
    (fun x hx => (mem_filter.mp hx).2)
  have d := lows30 hk up hl hu hC sub cycle avoid weak ls (by
    intro x hx
    obtain ⟨p,o⟩ := mem_sdiff.mp hx
    exact Nat.le_of_not_gt (fun e => o (mem_filter.mpr ⟨p,e⟩)))
  change 2 * #H ≤ #U+4 at a
  have num := margin (m:=#U) (a:=#L) hk up lo hi (by omega) (by omega) (by omega)
  have e : OddGeneral.contacts G C L + OddGeneral.contacts G C H =
      OddGeneral.contacts G C U := sum_sdiff hs
  have eq := congrArg (fun u => k*u) parts
  rw [Nat.mul_add] at eq
  refine ⟨L,ls,?_⟩
  have q := Nat.mul_le_mul_left (target r) (Nat.sub_le #L 1)
  change edges G U ≤ edges G L + #U at c
  unfold U at *
  omega
omit [DecidableRel G.Adj] in
theorem prefix30 (e : Least G S D r p v) (hp : 59 ≤ p) (hr : r ≤ 21)
    {i : ℕ} (lo : 21 ≤ i) (hi : i ≤ 40) {x : V} (hx : x ∈ D) (a : G.Adj (v i) x) :
    x = v 0 := by
  by_contra eq
  let w := fun t : ℕ => if t = i+1 then x else v t
  apply e.least i (by omega) (by omega) w
  refine ⟨by simpa [w] using e.start, by simpa [w] using hx,?_,?_,?_⟩
  · intro t a b
    simpa [w,show t ≠ i+1 by omega] using e.internal t a (by omega)
  · have no (t : ℕ) (ht : t ≤ i) : x ≠ v t := by
      by_cases h : t = 0
      · simpa [h] using eq
      exact fun q => (mem_sdiff.mp (e.internal _ (by omega) (by omega))).2 (q ▸ hx)
    intro a b ha hb h
    unfold w at h
    split_ifs at h
    · omega
    · exact False.elim (no b (by omega) h)
    · exact False.elim (no a (by omega) h.symm)
    exact e.inj _ _ (by omega) (by omega) h
  · intro t ht
    by_cases h : t = i
    · simpa [w,h] using a
    simpa [w,h,show t ≠ i+1 by omega] using e.edge t (by omega)
omit [DecidableRel G.Adj] in
theorem suffix30 (e : Least G S D r p v) (hp : 59 ≤ p) (hr : r ≤ 21)
    {i : ℕ} (lo : 20 ≤ i) (hi : i ≤ 39) {x : V} (hx : x ∈ D) (a : G.Adj (v i) x) :
    x = v (p+1) := by
  by_contra eq
  let w := fun t : ℕ => if t = 0 then x else v (i+t-1)
  apply e.least (p+1-i) (by omega) (by omega) w
  refine ⟨by simpa [w] using hx,?_,?_,?_,?_⟩
  · rw [show w (p+1-i+1) = v (p+1) by unfold w; split; omega; congr 1; omega]
    exact e.stop
  · intro j a b
    unfold w
    rw [if_neg (by omega)]
    exact e.internal _ (by omega) (by omega)
  · have no (t : ℕ) (ht : 1 ≤ t) (le : t ≤ p+1-i+1) : x ≠ v (i+t-1) := by
      by_cases h : i+t-1 = p+1
      · simpa [h] using eq
      exact fun q => (mem_sdiff.mp (e.internal _ (by omega) (by omega))).2 (q ▸ hx)
    intro j t hj ht h
    unfold w at h
    split_ifs at h
    · omega
    · exact False.elim (no t (by omega) ht h)
    · exact False.elim (no j (by omega) hj h.symm)
    · have := e.inj _ _ (by omega) (by omega) h; omega
  · intro j hj
    by_cases h : j = 0
    · simpa [w,h] using a.symm
    unfold w
    rw [if_neg h,if_neg (by omega),show i+(j+1)-1 = i+j-1+1 by omega]
    exact e.edge _ (by omega)
omit [DecidableRel G.Adj] in
theorem width30 (e : Least G S D r p v) (hp : 59 ≤ p) (hr : r ≤ 21)
    {i j : ℕ} (lo : 20 ≤ i) (hi : j ≤ 40) (gap : i+3 ≤ j)
    {x : V} (hx : x ∈ S) (a : G.Adj x (v i)) (b : G.Adj x (v j)) :
    x ∉ D → False := by
  intro out
  have fresh (t : ℕ) (ht : t ≤ p+1) : x ≠ v t := by
    rintro rfl
    have n : t ≠ 0 := by intro e0; rw [e0] at out; exact out e.start
    have m : t ≠ p+1 := by intro e1; rw [e1] at out; exact out e.stop
    by_cases near : i+2 ≤ t
    · exact e.bypass (i:=i) (j:=t) (b:=0) (by omega) (by omega) near
        (by decide) (by omega) (v 0) (fun _ => a.symm) (by simp)
    · exact e.bypass (i:=t) (j:=j) (b:=0) (by omega) (by omega) (by omega)
        (by decide) (by omega) (v 0) (fun _ => b) (by simp)
  exact e.bypass (i:=i) (j:=j) (b:=1) (by omega) (by omega) (by omega)
    (by decide) (by omega) x (by simp) (fun _ => ⟨mem_sdiff.mpr ⟨hx,out⟩,fresh,a.symm,b⟩)
theorem short30 (e : Least G S D r p v) (hk : 30 ≤ k) (hr : r ≤ 21)
    (sd : D ⊆ S) (count : #D+r = 2*k+1)
    (size : #S ≤ 8*k+1) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1) :
    p ≤ 2*k-2 := by
  by_contra! bad
  have hp : 59 ≤ p := by omega
  let I := Finset.Icc 20 40
  let T := I.image v
  have tiv : Set.InjOn v I := by
    intro i hi j hj eq
    obtain ⟨_,a⟩ := mem_Icc.mp hi
    obtain ⟨_,b⟩ := mem_Icc.mp hj
    exact e.inj _ _ (by omega) (by omega) eq
  have c : #T = 21 := by
    unfold T
    rw [card_image_of_injOn tiv]
    decide
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_Icc.mp h
    exact (mem_sdiff.mp (e.internal i (by omega) (by omega))).1
  let P := (S \ D) ∪ {v 0,v (p+1)}
  have cost : #P ≤ 6*k+23 := by
    have cc := card_sdiff_add_card_eq_card sd
    have a := card_union_le (S \ D) ({v 0,v (p+1)} : Finset V)
    have b : #({v 0,v (p+1)} : Finset V) ≤ 2 := by
      by_cases eq : v 0 = v (p+1) <;> simp [eq]
    unfold P;omega
  have upper (x : V) (hx : x ∈ S) : d G T x ≤ (if x ∈ P then 3 else 0) := by
    let J := I.filter fun i => G.Adj x (v i)
    have eq : d G T x = #J := by
      unfold d N T
      rw [filter_image, card_image_of_injOn (tiv.mono (filter_subset ..))]
    rw [eq]
    by_cases xd : x ∈ D
    · have ends (i : ℕ) (hi : i ∈ J) :
          x ∈ P ∧ (i = 20 ∨ i = 40) := by
        obtain ⟨m,h⟩ := mem_filter.mp hi
        obtain ⟨lo,up⟩ := mem_Icc.mp m
        by_cases a : i ≤ 39
        · have xv := suffix30 e hp hr lo a xd h.symm
          refine ⟨mem_union_right _ (by simp [xv]),Or.inl ?_⟩
          by_contra n
          have y := prefix30 e hp hr (by omega) up xd h.symm
          have := e.inj _ _ le_rfl (by omega) (xv.symm.trans y)
          omega
        have y := prefix30 e hp hr (by omega) up xd h.symm
        exact ⟨mem_union_right _ (by simp [y]),Or.inr (by omega)⟩
      by_cases ne : J.Nonempty
      · obtain ⟨i,hi⟩ := ne
        rw [if_pos (ends _ hi).1]
        have sub : J ⊆ {20,40} := by
          intro j hj
          simpa only [mem_insert,mem_singleton] using (ends _ hj).2
        exact (card_le_card sub).trans (by decide)
      simp [not_nonempty_iff_eq_empty.mp ne]
    rw [if_pos (show x ∈ P from mem_union_left _ (mem_sdiff.mpr ⟨hx,xd⟩))]
    by_cases ne : J.Nonempty
    · obtain ⟨i,hi,m⟩ := exists_min_image J id ne
      obtain ⟨ui,a⟩ := mem_filter.mp hi
      have wi := (mem_Icc.mp ui).1
      have span : J ⊆ {i,i+1,i+2} := by
        intro j hj
        have le : i ≤ j := m j hj
        obtain ⟨uj,b⟩ := mem_filter.mp hj
        have wj := (mem_Icc.mp uj).2
        have n : ¬ i+3 ≤ j := fun g => width30 e hp hr wi wj g hx a b xd
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card span).trans (by simp)
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have upper' := sum_le_sum upper
  rw [← sum_filter,sum_const,smul_eq_mul] at upper'
  have bound : #(S.filter fun x => x ∈ P) ≤ #P :=
    card_le_card (fun _ h => (mem_filter.mp h).2)
  have eq : (∑ x ∈ T, d G S x) = ∑ x ∈ S, d G T x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G T S (fun _ => 1)
  let R := T.filter fun x => k < d G S x
  have sizeR : 20 ≤ #R := by
    have le := (card_le_card (filter_subset_filter (fun x => d G S x ≤ k) sub)).trans weak
    have split := card_filter_add_card_filter_not (s:=T) (fun x => d G S x ≤ k)
    simp only [not_le] at split
    unfold R
    omega
  have lower : #R*(k+1) ≤ ∑ x ∈ T, d G S x := by
    calc
      _ = ∑ _ ∈ R, (k+1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ R, d G S x := sum_le_sum (fun x hx => show k+1 ≤ d G S x from (mem_filter.mp hx).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
  have := Nat.mul_le_mul_right (k+1) sizeR
  omega
theorem force30 (hk : 30 ≤ k) (up : k ≤ 52) {t : ℕ} (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (nc : OddBlock.NoCut G S)
    (long : ∃ j, 17 ≤ j ∧ j%2 = 1 ∧ Occurs G S j) :
    Occurs G S (2*k+1) := by
  by_contra avoid
  obtain ⟨l,hl,hi,odd,c,missing⟩ := seed17 G (by omega) (by omega) ht h long avoid
  obtain ⟨f,fi,fm,fe⟩ := c
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  have hu : l+1 ≤ 2*k := by omega
  obtain ⟨D,dc,r,count,lo,hi,δ,credit⟩ := lowCost hk up ht cap h hl odd hu hC sub cycle missing
  have sd := dc.trans sub
  have dr := (card_le_card dc).trans hC.le
  obtain ⟨L,ls,pay⟩ := exterior30 hk up lo hi size (by omega) weak hl odd hu hC sub cycle
    missing (by omega) credit
  have out : L ⊆ S \ D := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp (ls hx)
    exact mem_sdiff.mpr ⟨a,fun d => b (dc d)⟩
  obtain ⟨p,v,e⟩ := minimize (earOfDensity nc sd (by omega) out (r:=r)
    (by unfold target;omega) (by unfold target;omega) pay)
  have ep := e.eligible
  have short := short30 e hk hi sd count (by omega) weak
  have len : 2*k+1-p+p = 2*k+1 := by omega
  apply avoid
  rw [← len]
  exact close e.toEar sd (by omega) δ (by omega) (by omega)
theorem strictNoOdd30 {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : Finset V} {k : ℕ} (hk : 30 ≤ k) (upper : k ≤ 52) (size : #H ≤ 8*k+1)
    (st : strict G k H) (avoid : ¬ Occurs G H (2*k+1)) : ¬ OddBlock.OddIn G H := by
  intro odd
  obtain ⟨S,t,sub,large,up,attached,ht,h,w,o,nc⟩ :=
    OddBlock.extract G size (by omega) st odd avoid
  have cap : #S + k*t ≤ 8*k+1 := by
    rcases show t = 0 ∨ t = 1 by omega with e|e
    · simpa [e]
    · have := attached e
      rw [e,mul_one]; omega
  have seed := OddLong.long G (by omega) w o nc
  obtain ⟨f,fi,fm,fe⟩ := force30 hk upper ht large cap h w nc seed
  exact avoid ⟨f,fi,fun i => sub (fm i),fe⟩
theorem ramsey_odd30 (n : ℕ) (hn : 61 ≤ n) (odd : n%2 = 1) :
    RamseyCycle n (4*n-3) := by
  by_cases high : 107 ≤ n
  · exact OddAggregate.ramsey_odd53 n high odd
  intro c
  let k := n/2
  have hk : 30 ≤ k := by unfold k;omega
  have up : k ≤ 52 := by unfold k;omega
  have eq : 4*n-3 = 8*k+1 := by unfold k;omega
  by_contra no
  have avoid : ¬ HasMonoCycle c (2*k+1) := by
    rw [show 2*k+1 = n by unfold k;omega]
    exact no
  have noOdd (j : Color) (H : Finset (Vertex (4*n-3)))
      (st : strict (c.colourGraph j) k H) : ¬ OddBlock.OddIn (c.colourGraph j) H := by
    have lim : #H ≤ 4*n-3 := (card_le_univ _).trans (by simp)
    apply strictNoOdd30 _ hk up (by omega) st
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,j,fun _ _ e => fi e,fun i => (fe i).2⟩
  obtain ⟨T⟩ := OddAggregate.packOfNoOdd c (by omega) eq avoid noOdd
  exact T.impossible16 (by omega) eq avoid
end Erdos556.OddLower
end

-- OddMid
section
namespace Erdos556.OddMid
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar OddLower
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}
def denseTest (k l : ℕ) : Prop :=
  let d := min l (2*k-22)
  let m := 8*k+1-l
  (k+1)*(pairs d + peelCost l) + l*m + k*m + k*(l-(k+1)) <
    (k+1)*(k*l+1+peelCost d) + k*k + 13*k ∧
  pairs d + peelCost l + m + 4 + 6*(l-1) < k*l+1+peelCost d+k
instance (k l : ℕ) : Decidable (denseTest k l) := by unfold denseTest; infer_instance
set_option maxHeartbeats 1000000 in
theorem denseTable : ∀ i : Fin 7, ∀ j : Fin 21,
    17+2*j.val < 2*(23+i.val) → denseTest (23+i.val) (17+2*j.val) := by
  decide +kernel
private theorem singleton {z a m : ℕ} (hm : 2*k ≤ m) (ha : z+a ≤ m) :
    a * min k z + k*k ≤ k*m := by
  have ha' : a + min k z ≤ m := by omega
  have h := Nat.mul_le_mul_left (min k z) ha'
  have h' := Nat.mul_le_mul_right (m-(k+min k z)) (show min k z ≤ k by omega)
  have h1 := congrArg (fun t => min k z * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  have h2 := congrArg (fun t => k * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  simp only [Nat.mul_add] at h h1 h2
  rw [Nat.mul_comm a]
  rw [Nat.mul_comm k (min k z)] at h2
  omega
private theorem charge {m z s : ℕ} (hk : 23 ≤ k) (hm : 5*k ≤ m) (hs : z+s ≤ m)
    (case : z+s+13 ≤ m ∨ z+5 ≤ k) :
    s*min k z + k*k + 13*k ≤ k*m := by
  rcases case with many|few
  · have h := singleton (k:=k) (m:=m-13) (show 2*k ≤ m-13 by omega)
      (show z+s ≤ m-13 by omega)
    have l := Nat.mul_le_mul_left k (show 13 ≤ m by omega)
    rw [Nat.mul_sub] at h
    omega
  have h := singleton (k:=k-5) (m:=m) (by omega) hs
  rw [min_eq_right (by omega),Nat.sub_mul,Nat.mul_sub,Nat.sub_mul] at h
  rw [min_eq_right (by omega)]
  have l := Nat.mul_le_mul_right k (show 5 ≤ k by omega)
  have j := Nat.mul_le_mul_right m (show 5 ≤ k by omega)
  omega
theorem chooseCharge (hk : 23 ≤ k) (hl : 17 ≤ l) (odd : l%2=1)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {m : ℕ} (hm : 5*k ≤ m) (um : #(S \ C) ≤ m) :
    let U := S \ C
    counts G C U 1 * min k (counts G C U 0) + k*k + 13*k ≤ k*m ∨
      OddGeneral.contacts G C U + k ≤ m+4+6*(l-1) := by
  let U := S \ C
  let H := U.filter fun x => 2 ≤ d G C x
  let R := U \ H
  have hs : H ⊆ U := filter_subset ..
  have cr : #R+#H = #U := card_sdiff_add_card_eq_card hs
  have zr : counts G C U 0 + counts G C U 1 = #R := by
    have split : R = (U.filter fun x => d G C x = 0) ∪ (U.filter fun x => d G C x = 1) := by
      ext x
      by_cases a : x ∈ U <;> simp [R,H,a]; omega
    have sep : Disjoint (U.filter fun x => d G C x = 0) (U.filter fun x => d G C x = 1) :=
      disjoint_left.mpr fun x hx hy =>
        by have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega
    rw [split,card_union_of_disjoint sep];rfl
  change #U ≤ m at um
  by_cases c : counts G C U 0 + counts G C U 1 + 13 ≤ m ∨ counts G C U 0 +5 ≤ k
  · exact Or.inl (charge (s:=counts G C U 1) (z:=counts G C U 0) hk hm (by omega) c)
  push Not at c
  have low : OddGeneral.contacts G C R = counts G C U 1 := by
    have step (x : V) (hx : x ∈ R) : d G C x = if d G C x = 1 then 1 else 0 := by
      obtain ⟨p,n⟩ := mem_sdiff.mp hx
      have a : ¬2 ≤ d G C x := fun h => n (mem_filter.mpr ⟨p,h⟩)
      split <;> omega
    have eq : (R.filter fun x => d G C x = 1) = (U.filter fun x => d G C x = 1) := by
      ext x
      by_cases a : x ∈ U <;> simp [R,H,a]; omega
    unfold OddGeneral.contacts
    rw [sum_congr rfl step,← sum_filter,eq,sum_const,smul_eq_mul,mul_one];rfl
  have high : OddGeneral.contacts G C H ≤ #H +6*(l-1) := by
    by_cases big : 2 ≤ #H
    · have a : OddGeneral.contacts G C H ≤ ((l+1)/2) * #H := by
        apply sumPair G big
        intro x hx y hy ne
        have := pair_cap G (by omega) hC sub cycle avoid x (hs hx) y (hs hy) ne
        omega
      have b := Nat.mul_le_mul_left ((l+1)/2-1) (show #H ≤ 12 by omega)
      rw [Nat.sub_mul,one_mul] at b
      omega
    have d : OddGeneral.contacts G C H ≤ #H*l := by
      unfold OddGeneral.contacts
      exact (sum_le_sum (s:=H) (fun x _ =>
        show d G C x ≤ l from (card_le_card (filter_subset ..)).trans hC.le)).trans
        (by rw [sum_const,smul_eq_mul])
    have m := Nat.mul_le_mul_right l (show #H ≤ 1 by omega)
    rw [one_mul] at m
    omega
  have split : OddGeneral.contacts G C R + OddGeneral.contacts G C H =
      OddGeneral.contacts G C U := sum_sdiff hs
  right
  unfold U at *
  omega
def need (k l r : ℕ) := k*l+1 + peelCost (2*k+1-r) - (pairs (2*k+1-r)+peelCost l)
theorem dense23 (hk : 23 ≤ k) (up : k ≤ 29) (ht : t ≤ 1)
    (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (hl : 17 ≤ l) (odd : l%2 = 1)
    (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    ∃ D ⊆ C, ∃ r, #D+r = 2*k+1 ∧ 2 ≤ r ∧ r ≤ 22 ∧
      (∀ x ∈ D, #D+2 ≤ 2 * d G D x) ∧
      k * #(S \ C) + need k l r ≤ OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k*t := by
  let U := S \ C
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  obtain ⟨D,dc,δ,jj,aa⟩ := panDemands G h sub (by omega)
  have dl := (card_le_card dc).trans hC.le
  rw [hC] at jj aa
  have demand := Nat.mul_le_mul_left (k+1) jj
  have a := retainedSupport G (by omega) hC sub cycle avoid k
  have c := exceptionCost G (by omega) hC sub cycle avoid (by omega : l ≤ 2*k+1)
    (b:=l) (fun x _ => (card_le_card (filter_subset ..)).trans hC.le)
  have exc := Nat.mul_le_mul_left k c
  let m := 8*k+1-l
  have w := Nat.mul_le_mul_left k ht
  rw [mul_one] at w
  have um : #U + k*t ≤ m := by unfold m; omega
  have pay := Nat.mul_le_mul_left l um
  rw [Nat.mul_add] at pay
  have att := Nat.mul_le_mul_right (k*t) (show k+1 ≤ k+l by omega)
  rw [Nat.add_mul k l] at att
  have jm := chooseCharge hk hl odd hC sub cycle avoid (m:=m-k*t)
    (by unfold m;omega) (by unfold U at *;omega)
  have lower : 2*k ≤ #D+21 := by
    by_contra! bad
    let u := min l (2*k-22)
    have price := price_mono (d:=#D) (n:=u) (by unfold u;omega) (by unfold u;omega)
    have price' := Nat.mul_le_mul_left (k+1) price
    have t0 := denseTable ⟨k-23,by omega⟩ ⟨(l-17)/2,by omega⟩
    simp only [show 23+(k-23)=k by omega,show 17+2*((l-17)/2)=l by omega] at t0
    obtain ⟨t1,t2⟩ := t0 (by omega)
    change (k+1)*(pairs u + peelCost l) + l*m + k*m + k*(l-(k+1)) <
      (k+1)*(k*l+1+peelCost u) + k*k + 13*k at t1
    change pairs u + peelCost l + m + 4 + 6*(l-1) < k*l+1+peelCost u+k at t2
    have owed := Nat.mul_le_mul_left k (show k*t ≤ m by omega)
    simp only [Nat.mul_add] at price' demand t1
    unfold U at *
    rcases jm with l|r
    · rw [Nat.mul_sub] at l; omega
    omega
  let r := 2*k+1-#D
  have dr : #D+r = 2*k+1 := by unfold r;omega
  have fee : peelCost l ≤ peelCost #D + k * (l-#D) := by
    suffices ∀ i : ℕ, #D ≤ i → i ≤ l → peelCost i ≤ peelCost #D + k*(i-#D)
      from this l dl le_rfl
    intro i le
    induction i, le using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      intro small
      have := ih (by omega)
      rw [peelCost,show i+1-#D = i-#D+1 by omega,Nat.mul_add,mul_one]
      omega
  rw [← card,Nat.mul_add] at aa
  have kd := Nat.mul_le_mul_left k dl
  rw [Nat.mul_sub] at fee
  refine ⟨D,dc,r,dr,by omega,by omega,δ,?_⟩
  unfold need
  rw [show 2*k+1-r = #D by omega]
  have le := bound_edges G D
  have cost : pairs #D ≤ k * #D := by
    unfold pairs
    have b := Nat.mul_le_mul_left #D (show #D-1 ≤ 2*k by omega)
    rw [Nat.mul_left_comm,Nat.mul_comm #D k] at b
    omega
  unfold U at *
  omega
def w (k r : ℕ) := 10*(k-1-target r)
def alpha (k r : ℕ) := w k r + min (w k r) k
def testAt (k l r m t : ℕ) :=
  2*l*m + 20*(k+2*(k*t)) + 4*(w k r-min (w k r) k) <
    alpha k r*m + 20*need k l r
def table (k l r : ℕ) :=
  12*target r + k < need k l r ∧
  testAt k l r 13 1 ∧ testAt k l r (8*k+1-l) 0 ∧ testAt k l r (4*k+2-l) 1
instance (k l r : ℕ) : Decidable (table k l r) := by unfold table testAt; infer_instance
set_option maxHeartbeats 5000000 in
theorem verify : ∀ i : Fin 7, ∀ j : Fin 21, ∀ s : Fin 21,
    2*(23+i.val)+1 ≤ 17+2*j.val+(s.val+2) → 17+2*j.val < 2*(23+i.val) →
    table (23+i.val) (17+2*j.val) (s.val+2) := by
  decide +kernel
theorem cert (hk : 23 ≤ k) (up : k ≤ 29) (hl : 17 ≤ l) (odd : l%2=1)
    (hu : l+1 ≤ 2*k) (lo : 2 ≤ r) (hi : r ≤ 22) (ld : 2*k+1 ≤ l+r) :
    table k l r := by
  have h := verify ⟨k-23,by omega⟩ ⟨(l-17)/2,by omega⟩ ⟨r-2,by omega⟩
  simp only [show 23+(k-23)=k by omega,show 17+2*((l-17)/2)=l by omega,
    show r-2+2=r by omega] at h
  exact h ld (by omega)
theorem interpolate {m n : ℕ} (ma : 13 ≤ m) (mn : m ≤ n)
    (a : testAt k l r 13 t) (b : testAt k l r n t) : testAt k l r m t := by
  unfold testAt at *
  by_cases h : 2*l ≤ alpha k r
  · have p := Nat.mul_le_mul_right (m-13) h
    have g := Nat.mul_le_mul_left (2*l) ma
    have j := Nat.mul_le_mul_left (alpha k r) ma
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega
  · have p := Nat.mul_le_mul_right (n-m) (show alpha k r ≤ 2*l by omega)
    have g := Nat.mul_le_mul_left (2*l) mn
    have j := Nat.mul_le_mul_left (alpha k r) mn
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega
theorem margin {m a h : ℕ} (hk : 23 ≤ k) (hi : r ≤ 22)
    (ma : 13 ≤ m) (mb : m+l ≤ 8*k+1) (ht : t ≤ 1) (att : t = 1 → m+l ≤ 4*k+2)
    (half : 2*h ≤ m+4) (eq : a+h=m) (hcert : table k l r) :
    l*m + 10*(k+2*(k*t)) + 10*a + 10*(target r*a) <
      10*(k*a) + k*h + 10*need k l r := by
  obtain ⟨_,start,top,mid⟩ := hcert
  have val : testAt k l r m t := by
    rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
    · apply interpolate ma (by omega : m ≤ 8*k+1-l) _ top
      unfold testAt at start ⊢
      rw [mul_zero]; rw [mul_one] at start; omega
    · exact interpolate ma (by have := att rfl;omega) start mid
  let s := min (w k r) k
  have p := Nat.mul_le_mul_right (2*h) (show s ≤ k by unfold s;omega)
  have g := Nat.mul_le_mul_left (w k r - s) (show m ≤ 2*a+4 by omega)
  rw [Nat.mul_add,Nat.sub_mul,Nat.sub_mul] at g
  have j := Nat.mul_le_mul_right m (show s ≤ w k r by unfold s;omega)
  have q := Nat.mul_le_mul_right (2*a) (show s ≤ w k r by unfold s;omega)
  have z := congrArg (fun u => s*u) eq
  rw [Nat.mul_add] at z
  change 2*l*m+20*(k+2*(k*t))+4*(w k r-s) < (w k r+s)*m+20*need k l r at val
  rw [Nat.add_mul] at val
  rw [Nat.mul_left_comm,Nat.mul_left_comm k] at p
  rw [Nat.mul_left_comm,Nat.mul_left_comm s] at g
  rw [Nat.mul_left_comm,Nat.mul_left_comm (w k r)] at q
  have e : w k r + 10*target r+10 = 10*k := by unfold w target;omega
  have e' := congrArg (fun u => u*a) e
  simp only [Nat.add_mul,Nat.mul_assoc] at e'
  rw [Nat.mul_assoc 2] at val
  omega
omit [DecidableRel G.Adj] in
theorem firstContact (e : Least G S D r p v)
    {i : ℕ} (lo : r ≤ i) (hi : i < p) {x : V} (hx : x ∈ D) (a : G.Adj (v i) x) :
    x = v 0 := by
  by_contra eq
  let w := fun t : ℕ => if t = i+1 then x else v t
  apply e.least i (by omega) (by omega) w
  refine ⟨by simpa [w] using e.start, by simpa [w] using hx,?_,?_,?_⟩
  · intro t a b
    simpa [w,show t ≠ i+1 by omega] using e.internal t a (by omega)
  · have no (t : ℕ) (ht : t ≤ i) : x ≠ v t := by
      by_cases h : t = 0
      · simpa [h] using eq
      exact fun q => (mem_sdiff.mp (e.internal _ (by omega) (by omega))).2 (q ▸ hx)
    intro a b ha hb h
    unfold w at h
    split_ifs at h
    · omega
    · exact False.elim (no b (by omega) h)
    · exact False.elim (no a (by omega) h.symm)
    exact e.inj _ _ (by omega) (by omega) h
  · intro t ht
    by_cases h : t = i
    · simpa [w,h] using a
    simpa [w,h,show t ≠ i+1 by omega] using e.edge t (by omega)
omit [DecidableRel G.Adj] in
theorem lastContact (e : Least G S D r p v)
    {i : ℕ} (lo : 2 ≤ i) (hi : i+r ≤ p+1) {x : V} (hx : x ∈ D) (a : G.Adj (v i) x) :
    x = v (p+1) := by
  by_contra eq
  let w := fun t : ℕ => if t = 0 then x else v (i+t-1)
  apply e.least (p+1-i) (by omega) (by omega) w
  refine ⟨by simpa [w] using hx,?_,?_,?_,?_⟩
  · rw [show w (p+1-i+1) = v (p+1) by unfold w; split; omega; congr 1; omega]
    exact e.stop
  · intro j a b
    unfold w
    rw [if_neg (by omega)]
    exact e.internal _ (by omega) (by omega)
  · have no (t : ℕ) (ht : 1 ≤ t) (le : t ≤ p+1-i+1) : x ≠ v (i+t-1) := by
      by_cases h : i+t-1 = p+1
      · simpa [h] using eq
      exact fun q => (mem_sdiff.mp (e.internal _ (by omega) (by omega))).2 (q ▸ hx)
    intro j t hj ht h
    unfold w at h
    split_ifs at h
    · omega
    · exact False.elim (no t (by omega) ht h)
    · exact False.elim (no j (by omega) hj h.symm)
    · have := e.inj _ _ (by omega) (by omega) h; omega
  · intro j hj
    by_cases h : j = 0
    · simpa [w,h] using a.symm
    unfold w
    rw [if_neg h,if_neg (by omega),show i+(j+1)-1 = i+j-1+1 by omega]
    exact e.edge _ (by omega)
def cost (i : ℕ) := 3 + (i-24) + (22-i)
theorem interior (e : Least G S D r p v) (hp : 45 ≤ p) (hr : r ≤ 22)
    {i : ℕ} (lo : 11 ≤ i) (hi : i ≤ 35) :
    d G D (v i) + d G ((Icc 1 p).image v) (v i) ≤ cost i := by
  have core : d G D (v i) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xd,a⟩ := mem_filter.mp hx
    obtain ⟨yd,b⟩ := mem_filter.mp hy
    by_cases h : r ≤ i
    · exact (firstContact e h (by omega) xd a).trans (firstContact e h (by omega) yd b).symm
    exact (lastContact e (by omega) (by omega) xd a).trans
      (lastContact e (by omega) (by omega) yd b).symm
  let J := ({i-1,i+1} : Finset ℕ) ∪ (Icc 1 (i-24) ∪ Icc (p+i+1-22+1) p)
  have span : N G ((Icc 1 p).image v) (v i) ⊆ J.image v := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp a
    obtain ⟨jl,ju⟩ := mem_Icc.mp hj
    have ne : i ≠ j := fun h => b.ne (congrArg v h)
    have f : i+2 ≤ j → r ≤ p-j+i+1 → False := by
      intro ij le
      exact e.bypass (b:=0) (by omega) ju ij (by decide) (by omega) (v 0) (fun _ => b) (by simp)
    have g : j+2 ≤ i → r ≤ p-i+j+1 → False := by
      intro ji le
      exact e.bypass (b:=0) jl (by omega) ji (by decide) (by omega) (v 0) (fun _ => b.symm) (by simp)
    apply mem_image_of_mem
    simp only [J,mem_union,mem_insert,mem_singleton,mem_Icc]
    by_contra! bad
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact f (by omega) (by omega)
    exact g (by omega) (by omega)
  have le := (card_le_card span).trans (card_image_le (f:=v))
  have sz : #J ≤ 2+(i-24)+(22-i) := by
    have nb : #({i-1,i+1} : Finset ℕ) ≤ 2 := by
      simp [show i-1 ≠ i+1 by omega]
    have v := (card_union_le ({i-1,i+1} : Finset ℕ) (Icc 1 (i-24) ∪ Icc (p+i+1-22+1) p)).trans
      (Nat.add_le_add nb (card_union_le ..))
    rw [Nat.card_Icc,Nat.card_Icc] at v
    unfold J;omega
  unfold cost d at *
  omega
theorem costSum : ∑ i ∈ Icc 11 35, cost i = 207 := by decide +kernel
theorem short (e : Least G S D r p v) (hk : 23 ≤ k) (hr : r ≤ 22)
    (sd : D ⊆ S) (count : #D+r = 2*k+1)
    (size : #S ≤ 8*k+1) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1) :
    p ≤ 2*k-2 := by
  by_contra! bad
  have hp : 45 ≤ p := by omega
  let I := Finset.Icc 11 35
  let T := I.image v
  have tiv : Set.InjOn v I := by
    intro i hi j hj eq
    obtain ⟨_,a⟩ := mem_Icc.mp hi
    obtain ⟨_,b⟩ := mem_Icc.mp hj
    exact e.inj _ _ (by omega) (by omega) eq
  have c : #T = 25 := by
    unfold T
    rw [card_image_of_injOn tiv]
    decide
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_Icc.mp h
    exact (mem_sdiff.mp (e.internal i (by omega) (by omega))).1
  let Q := (Icc 1 p).image v
  let X := (S \ D) \ Q
  have qs : Q ⊆ S \ D := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact e.internal _ (mem_Icc.mp h).1 (mem_Icc.mp h).2
  have cq : #Q = p := by
    have inj : Set.InjOn v (Icc 1 p) := by
      intro i hi j hj eq
      exact e.inj _ _ ((mem_Icc.mp hi).2.trans (by omega))
        ((mem_Icc.mp hj).2.trans (by omega)) eq
    unfold Q;rw [card_image_of_injOn inj,Nat.card_Icc];omega
  have small : #X ≤ 4*k+23 := by
    have a := card_sdiff_add_card_eq_card sd
    have b := card_sdiff_add_card_eq_card qs
    unfold X;omega
  have near (x : V) (hx : x ∈ X) : d G T x ≤ 3 := by
    obtain ⟨xu,xq⟩ := mem_sdiff.mp hx
    have fresh (t : ℕ) (ht : t ≤ p+1) : x ≠ v t := by
      intro eq
      have out := (mem_sdiff.mp xu).2
      by_cases z : t = 0
      · subst t; exact out (eq.symm ▸ e.start)
      by_cases u : t = p+1
      · subst t; exact out (eq.symm ▸ e.stop)
      exact xq (mem_image.mpr ⟨t,mem_Icc.mpr ⟨by omega,by omega⟩,eq.symm⟩)
    let J := I.filter fun i => G.Adj x (v i)
    have eq : d G T x = #J := by
      unfold d N T
      rw [filter_image, card_image_of_injOn (tiv.mono (filter_subset ..))]
    rw [eq]
    by_cases ne : J.Nonempty
    · obtain ⟨i,hi,m⟩ := exists_min_image J id ne
      obtain ⟨ui,a⟩ := mem_filter.mp hi
      have wi := (mem_Icc.mp ui).1
      have span : J ⊆ {i,i+1,i+2} := by
        intro j hj
        have le : i ≤ j := m j hj
        obtain ⟨uj,b⟩ := mem_filter.mp hj
        have wj := (mem_Icc.mp uj).2
        have n : ¬ i+3 ≤ j := fun g => e.bypass (b:=1) (i:=i) (j:=j) (by omega) (by omega)
          g (by decide) (by omega) x (by simp) (fun _ => ⟨xu,fresh,a.symm,b⟩)
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card span).trans (by simp)
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have outer := sum_le_sum near
  rw [sum_const,smul_eq_mul] at outer
  have eq : (∑ x ∈ T, d G X x) = ∑ x ∈ X, d G T x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G T X (fun _ => 1)
  have upper : (∑ x ∈ T, d G S x) ≤ 207 + ∑ x ∈ T, d G X x := by
    unfold T
    rw [sum_image tiv,sum_image tiv,← costSum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have v1 := interior e hp hr (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    rw [split_d G sd,split_d G qs,← Nat.add_assoc]
    exact Nat.add_le_add_right v1 _
  let R := T.filter fun x => k < d G S x
  have sizeR : 24 ≤ #R := by
    have le := (card_le_card (filter_subset_filter (fun x => d G S x ≤ k) sub)).trans weak
    have split := card_filter_add_card_filter_not (s:=T) (fun x => d G S x ≤ k)
    simp only [not_le] at split
    unfold R
    omega
  have lower : #R*(k+1) ≤ ∑ x ∈ T, d G S x := by
    calc
      _ = ∑ _ ∈ R, (k+1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ R, d G S x := sum_le_sum (fun x hx => show k+1 ≤ d G S x from (mem_filter.mp hx).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
  have := Nat.mul_le_mul_right (k+1) sizeR
  omega
theorem weakBound (h : blockStrict G k t S) (ht : t ≤ 1)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1) :
    #(S.filter fun x => d G S x ≤ k) ≤ t := by
  rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
  · have st : strict G k S := by
      intro R rs
      simpa using h R rs.1 (by have := card_lt_card rs;omega)
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨m,d⟩ := mem_filter.mp hx
    exact (strict_degree G st _ m).not_ge d
  exact weak
theorem mixed (hk : 23 ≤ k) (low : 25 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ t) :
    let U := S \ C
    let H := U.filter fun x => (l+2)/3 < d G C x
    let L := U \ H
    10 * OddGeneral.contacts G C U + 10*edges G U + k*#H ≤
      10*edges G L + l*#U + 10*(k*#H + #L + k + k*t) := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  let R := retained G (d G C)
  let W := fun x => d G C x * (d R U x + 1)
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have eq (x : V) (a : 2 ≤ d G C x) : d G U x = d R U x := by
    change #(U.filter (G.Adj x)) = #(U.filter (R.Adj x))
    congr 1
    ext y
    rw [mem_filter,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have light (x : V) (hx : x ∈ L) :
      10*d G C x ≤ W x + 10 + 10*(if d G S x ≤ k then k else 0) := by
    obtain ⟨xu,out⟩ := mem_sdiff.mp hx
    have b : ¬(l+2)/3 < d G C x := fun h => out (mem_filter.mpr ⟨xu,h⟩)
    by_cases small : d G S x ≤ k
    · rw [if_pos small];omega
    rw [if_neg small]
    by_cases a : 2 ≤ d G C x
    · rw [split_d G sub] at small
      have big : 10 ≤ d R U x + 1 := by rw [← eq x a]; unfold U; omega
      have p := Nat.mul_le_mul_left (d G C x) big
      unfold W;omega
    omega
  have heavy (x : V) (hx : x ∈ H) :
      10*d G C x + 10*d G U x + k ≤ W x + 10*k + 10*(d G C x-k) := by
    have a := (mem_filter.mp hx).2
    have b : 10 ≤ d G C x := by omega
    unfold W
    rw [← eq x (by omega),Nat.mul_add,mul_one]
    have := Nat.mul_le_mul_right (d G U x) b
    omega
  have p := sum_le_sum light
  have q := sum_le_sum heavy
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at p q
  have small : #(L.filter fun x => d G S x ≤ k) ≤ t :=
    (card_le_card (filter_subset_filter _ (ls.trans sdiff_subset))).trans weak
  have st := Nat.mul_le_mul_right k small
  rw [Nat.mul_comm t k] at st
  have budget : (∑ x ∈ L, W x) + ∑ x ∈ H, W x ≤ l*#U :=
    (sum_sdiff hs (f:=W)).le.trans (chargeAll G (by omega) hC sub cycle avoid)
  have hc : (∑ x ∈ H, (d G C x-k)) ≤ k := by
    by_cases high : ∃ x ∈ H, k < d G C x
    · obtain ⟨x,hx,h⟩ := high
      rw [sum_eq_single_of_mem x hx]
      · have b : d G C x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
        omega
      intro y hy ne
      have := pair_cap G (by omega) hC sub cycle avoid x (hs hx) y (hs hy) ne.symm
      omega
    push Not at high
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (high _ hx))]
    omega
  have pe : edges G U ≤ edges G L + ∑ x ∈ H, d G U x := EvenCore.peel G hs
  have totals : (∑ x ∈ L, d G C x) + ∑ x ∈ H, d G C x = ∑ x ∈ U, d G C x := sum_sdiff hs
  change 10 * (∑ x ∈ U, d G C x) + 10*edges G U + k*#H ≤
    10*edges G L + l*#U + 10*(k*#H + #L + k + k*t)
  rw [Nat.mul_comm #H k] at q
  omega
theorem exterior23 (hk : 23 ≤ k) (up : k ≤ 29) (lo : 2 ≤ r) (hi : r ≤ 22)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1)
    (ht : t ≤ 1) (att : t=1 → #S ≤ 4*k+2) (st : blockStrict G k t S)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (hl : 17 ≤ l) (odd : l%2 = 1) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (dl : 2*k+1 ≤ l+r)
    (h : k * #(S \ C) + need k l r ≤ OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k*t) :
    ∃ L ⊆ S \ C, target r * (#L-1) < edges G L := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have parts : #L + #H = #U := card_sdiff_add_card_eq_card hs
  have tc := cert hk up hl odd hu lo hi dl
  have tk := Nat.mul_le_mul_left k ht
  rw [mul_one] at tk
  by_cases small : #U ≤ 12
  · have pay := tc.1
    have le : OddGeneral.contacts G C U ≤ k * #U := by
      refine sumPair G (by omega) ?_
      intro x hx y hy ne
      exact (pair_cap G (by omega) hC sub cycle avoid x hx y hy ne).trans hu
    have q := Nat.mul_le_mul_left (target r) (show #U-1 ≤ 12 by omega)
    refine ⟨U,Subset.rfl,?_⟩
    unfold U at *
    omega
  obtain ⟨a,_,_⟩ := highs53 G hl odd hu hC sub cycle avoid weak hs
    (fun x hx => (mem_filter.mp hx).2)
  have d := mixed hk (by omega : 25 ≤ l) hu hC sub cycle avoid (weakBound st ht weak)
  change 10 * OddGeneral.contacts G C U + 10*edges G U + k*#H ≤
    10*edges G L + l*#U + 10*(k*#H + #L + k + k*t) at d
  have num := margin hk hi (show 13 ≤ #U by omega) (by omega : #U+l ≤ 8*k+1)
    ht (by intro e;have := att e;omega) a parts tc
  have eq := congrArg (fun u => k*u) parts
  rw [Nat.mul_add] at eq
  refine ⟨L,ls,?_⟩
  have q := Nat.mul_le_mul_left (target r) (Nat.sub_le #L 1)
  unfold U at *
  omega
theorem force23 (hk : 23 ≤ k) (up : k ≤ 29) {t : ℕ} (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S + k*t ≤ 8*k+1)
    (attached : t=1 → #S ≤ 4*k+2)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (nc : OddBlock.NoCut G S)
    (long : ∃ j, 17 ≤ j ∧ j%2 = 1 ∧ Occurs G S j) :
    Occurs G S (2*k+1) := by
  by_contra avoid
  obtain ⟨l,hl,hi,odd,c,missing⟩ := seed17 G (by omega) (by omega) ht h long avoid
  obtain ⟨f,fi,fm,fe⟩ := c
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  have hu : l+1 ≤ 2*k := by omega
  obtain ⟨D,dc,r,count,lo,hi,δ,credit⟩ := dense23 hk up ht cap h hl odd hu hC sub cycle missing
  have sd := dc.trans sub
  have dr := (card_le_card dc).trans hC.le
  obtain ⟨L,ls,pay⟩ := exterior23 hk up lo hi size (by omega) ht attached h weak hl odd hu hC sub cycle
    missing (by omega) credit
  have out : L ⊆ S \ D := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp (ls hx)
    exact mem_sdiff.mpr ⟨a,fun d => b (dc d)⟩
  obtain ⟨p,v,e⟩ := minimize (earOfDensity nc sd (by omega) out (r:=r)
    (by unfold target;omega) (by unfold target;omega) pay)
  have ep := e.eligible
  have short := short e hk hi sd count (by omega) weak
  have len : 2*k+1-p+p = 2*k+1 := by omega
  apply avoid
  rw [← len]
  exact close e.toEar sd (by omega) δ (by omega) (by omega)
theorem strictNoOdd23 {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : Finset V} {k : ℕ} (hk : 23 ≤ k) (upper : k ≤ 29) (size : #H ≤ 8*k+1)
    (st : strict G k H) (avoid : ¬ Occurs G H (2*k+1)) : ¬ OddBlock.OddIn G H := by
  intro odd
  obtain ⟨S,t,sub,large,up,attached,ht,h,w,o,nc⟩ :=
    OddBlock.extract G size (by omega) st odd avoid
  have cap : #S + k*t ≤ 8*k+1 := by
    rcases show t = 0 ∨ t = 1 by omega with e|e
    · simpa [e]
    · have := attached e
      rw [e,mul_one]; omega
  have seed := OddLong.long G (by omega) w o nc
  obtain ⟨f,fi,fm,fe⟩ := force23 hk upper ht large cap attached h w nc seed
  exact avoid ⟨f,fi,fun i => sub (fm i),fe⟩
theorem ramsey_odd23 (n : ℕ) (hn : 47 ≤ n) (odd : n%2 = 1) :
    RamseyCycle n (4*n-3) := by
  by_cases high : 61 ≤ n
  · exact OddLower.ramsey_odd30 n high odd
  intro c
  let k := n/2
  have hk : 23 ≤ k := by unfold k;omega
  have up : k ≤ 29 := by unfold k;omega
  have eq : 4*n-3 = 8*k+1 := by unfold k;omega
  by_contra no
  have avoid : ¬ HasMonoCycle c (2*k+1) := by
    rw [show 2*k+1 = n by unfold k;omega]
    exact no
  have noOdd (j : Color) (H : Finset (Vertex (4*n-3)))
      (st : strict (c.colourGraph j) k H) : ¬ OddBlock.OddIn (c.colourGraph j) H := by
    have lim : #H ≤ 4*n-3 := (card_le_univ _).trans (by simp)
    apply strictNoOdd23 _ hk up (by omega) st
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,j,fun _ _ e => fi e,fun i => (fe i).2⟩
  obtain ⟨T⟩ := OddAggregate.packOfNoOdd c (by omega) eq avoid noOdd
  exact T.impossible16 (by omega) eq avoid
end Erdos556.OddMid
end

-- OddPan
section
namespace Erdos556.OddPan
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar OddLower OddMid
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}
omit [DecidableRel G.Adj] in
theorem crossed (e : Least G S D r p v) (hp : 31 ≤ p) (hr : r ≤ 16)
    {i : ℕ} (a : 6 ≤ i) (b : i ≤ 7) (left : G.Adj (v i) (v (p+i-12)))
    (right : G.Adj (v (i+2)) (v (p+(i+2)-12))) : False := by
  let f := fun t : ℕ => if t ≤ i then t
    else if t ≤ p+i-13 then p+2*i-11-t else t+2
  apply e.least (p-2) (by omega) (by omega) (v ∘ f)
  refine ⟨by simpa [f] using e.start,?_,?_,?_,?_⟩
  · have eq : f (p-2+1) = p+1 := by unfold f; split_ifs <;> omega
    simpa only [Function.comp_apply,eq] using e.stop
  · intro t lo hi
    exact e.internal _ (by unfold f;split_ifs <;> omega)
      (by unfold f;split_ifs <;> omega)
  · intro x y a1 a2 eq
    have b1 (u : ℕ) (hu : u ≤ p-2+1) : f u ≤ p+1 := by unfold f;split_ifs <;> omega
    have := e.inj _ _ (b1 x a1) (b1 y a2) eq
    unfold f at this
    split_ifs at this <;> omega
  intro t ht
  change G.Adj (v (f t)) (v (f (t+1)))
  by_cases l : t = i
  · rw [show f t = i by unfold f;split_ifs <;>omega,
        show f (t+1) = p+i-12 by unfold f;split_ifs <;>omega]
    exact left
  by_cases z : t = p+i-13
  · rw [show f t = i+2 by unfold f;split_ifs <;>omega,
        show f (t+1) = p+(i+2)-12 by unfold f;split_ifs <;>omega]
    exact right
  have h : f (t+1) = f t + 1 ∨ f t = f (t+1)+1 := by unfold f;split_ifs <;> omega
  rcases h with h|h
  · rw [h]; exact e.edge _ (by unfold f;split_ifs <;> omega)
  rw [h]; exact (e.edge _ (by unfold f at h ⊢;split_ifs at * <;> omega)).symm
def toll (b i : ℕ) := 2 + (if 14 ≤ i ∧ i ≤ 18 ∧ b = 14 then 0 else 1)
  + (i-19) + (b-1-i)
theorem position (e : Least G S D r p v) (hp : 31 ≤ p)
    {b : ℕ} (b14 : b = 14 ∨ b = 16) (hr : r ≤ b) (len : b+17 ≤ p)
    {i : ℕ} (lo : 6 ≤ i) (hi : i ≤ 25)
    {a c : ℕ} (ha : a = 6 ∨ a = 8) (hc : c = 7 ∨ c = 9)
    (ga : ¬ G.Adj (v a) (v (p+a-12))) (gc : ¬ G.Adj (v c) (v (p+c-12))) :
    d G D (v i) + d G ((Icc 1 p).image v) (v i)
      + (if i = a then 1 else 0) + (if i = c then 1 else 0) ≤ toll b i := by
  have core : d G D (v i) ≤ if 14 ≤ i ∧ i ≤ 18 ∧ b = 14 then 0 else 1 := by
    split
    · rename_i h
      apply Nat.le_zero.mpr
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨xd,adj⟩ := mem_filter.mp hx
      have l := firstContact e (by omega) (by omega) xd adj
      have g := lastContact e (by omega) (by omega) xd adj
      have := e.inj 0 (p+1) (by omega) le_rfl (l.symm.trans g)
      omega
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xd,a⟩ := mem_filter.mp hx
    obtain ⟨yd,b⟩ := mem_filter.mp hy
    by_cases h : r ≤ i
    · exact (firstContact e h (by omega) xd a).trans (firstContact e h (by omega) yd b).symm
    exact (lastContact e (by omega) (by omega) xd a).trans
      (lastContact e (by omega) (by omega) yd b).symm
  let J := ({i-1,i+1} : Finset ℕ) ∪ (Icc 1 (i-19) ∪ Icc (p+i+2-b) p)
  have span : N G ((Icc 1 p).image v) (v i) ⊆ J.image v := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp a
    obtain ⟨jl,ju⟩ := mem_Icc.mp hj
    have ne : i ≠ j := fun h => b.ne (congrArg v h)
    have f : i+2 ≤ j → r ≤ p-j+i+1 → False := by
      intro ij le
      exact e.bypass (b:=0) (by omega) ju ij (by decide) (by omega) (v 0) (fun _ => b) (by simp)
    have g : j+2 ≤ i → r ≤ p-i+j+1 → False := by
      intro ji le
      exact e.bypass (b:=0) jl (by omega) ji (by decide) (by omega) (v 0) (fun _ => b.symm) (by simp)
    apply mem_image_of_mem
    simp only [J,mem_union,mem_insert,mem_singleton,mem_Icc]
    by_contra! bad
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact f (by omega) (by omega)
    exact g (by omega) (by omega)
  have sz : #J ≤ 2+(i-19)+(b-1-i) := by
    have nb : #({i-1,i+1} : Finset ℕ) ≤ 2 := by
      simp [show i-1 ≠ i+1 by omega]
    have z := (card_union_le ({i-1,i+1} : Finset ℕ) (Icc 1 (i-19) ∪ Icc (p+i+2-b) p)).trans
      (Nat.add_le_add nb (card_union_le ..))
    rw [Nat.card_Icc,Nat.card_Icc] at z
    unfold J;omega
  have le := (card_le_card span).trans (card_image_le (f:=v))
  have gain (u : i = a ∨ i = c) : #(N G ((Icc 1 p).image v) (v i)) < #J := by
    have key : p+i-12 ∈ J := by
      simp only [J,mem_union,mem_insert,mem_singleton,mem_Icc]
      omega
    have notadj : ¬ G.Adj (v i) (v (p+i-12)) := by rcases u with rfl|rfl;exact ga;exact gc
    have strict : N G ((Icc 1 p).image v) (v i) ⊂ J.image v :=
      ⟨span,fun t => notadj (mem_filter.mp (t (mem_image_of_mem _ key))).2⟩
    exact (card_lt_card strict).trans_le card_image_le
  unfold toll d at *
  split_ifs at core ⊢ <;> omega
theorem total14 : ∑ i ∈ Icc 6 25, toll 14 i = 104 := by decide +kernel
theorem total16 : ∑ i ∈ Icc 6 25, toll 16 i = 126 := by decide +kernel
theorem short14 (e : Least G S D r p v) (hk : 16 ≤ k) (hr : r ≤ 14 ∨ 20 ≤ k ∧ r ≤ 16)
    (sd : D ⊆ S) (count : #D+r = 2*k+1)
    (size : #S ≤ 8*k+1) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (full : 4*k+2 < #S → #(S.filter fun x => d G S x ≤ k) = 0) :
    p ≤ 2*k-2 := by
  by_contra! bad
  have hp : 31 ≤ p := by omega
  let I := Finset.Icc 6 25
  let T := I.image v
  have tiv : Set.InjOn v I := by
    intro i hi j hj eq
    obtain ⟨_,a⟩ := mem_Icc.mp hi
    obtain ⟨_,b⟩ := mem_Icc.mp hj
    exact e.inj _ _ (by omega) (by omega) eq
  have c : #T = 20 := by
    unfold T
    rw [card_image_of_injOn tiv]
    decide
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_Icc.mp h
    exact (mem_sdiff.mp (e.internal i (by omega) (by omega))).1
  let Q := (Icc 1 p).image v
  let X := (S \ D) \ Q
  have qs : Q ⊆ S \ D := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact e.internal _ (mem_Icc.mp h).1 (mem_Icc.mp h).2
  have cq : #Q = p := by
    have inj : Set.InjOn v (Icc 1 p) := by
      intro i hi j hj eq
      exact e.inj _ _ ((mem_Icc.mp hi).2.trans (by omega))
        ((mem_Icc.mp hj).2.trans (by omega)) eq
    unfold Q;rw [card_image_of_injOn inj,Nat.card_Icc];omega
  have cx : #X+p+#D = #S := by
    have a := card_sdiff_add_card_eq_card sd
    have b := card_sdiff_add_card_eq_card qs
    unfold X;omega
  have near (x : V) (hx : x ∈ X) : d G T x ≤ 3 := by
    obtain ⟨xu,xq⟩ := mem_sdiff.mp hx
    have fresh (t : ℕ) (ht : t ≤ p+1) : x ≠ v t := by
      intro eq
      have out := (mem_sdiff.mp xu).2
      by_cases z : t = 0
      · subst t; exact out (eq.symm ▸ e.start)
      by_cases u : t = p+1
      · subst t; exact out (eq.symm ▸ e.stop)
      exact xq (mem_image.mpr ⟨t,mem_Icc.mpr ⟨by omega,by omega⟩,eq.symm⟩)
    let J := I.filter fun i => G.Adj x (v i)
    have eq : d G T x = #J := by
      unfold d N T
      rw [filter_image, card_image_of_injOn (tiv.mono (filter_subset ..))]
    rw [eq]
    by_cases ne : J.Nonempty
    · obtain ⟨i,hi,m⟩ := exists_min_image J id ne
      obtain ⟨ui,a⟩ := mem_filter.mp hi
      have wi := (mem_Icc.mp ui).1
      have span : J ⊆ {i,i+1,i+2} := by
        intro j hj
        have le : i ≤ j := m j hj
        obtain ⟨uj,b⟩ := mem_filter.mp hj
        have wj := (mem_Icc.mp uj).2
        have n : ¬ i+3 ≤ j := fun g => e.bypass (b:=1) (i:=i) (j:=j) (by omega) (by omega)
          g (by decide) (by omega) x (by simp) (fun _ => ⟨xu,fresh,a.symm,b⟩)
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card span).trans (by simp)
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have outer := sum_le_sum near
  rw [sum_const,smul_eq_mul] at outer
  have eq : (∑ x ∈ T, d G X x) = ∑ x ∈ X, d G T x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G T X (fun _ => 1)
  have miss (i : ℕ) (lo : 6 ≤ i) (up : i ≤ 7) :
      ∃ u, (u = i ∨ u = i+2) ∧ ¬ G.Adj (v u) (v (p+u-12)) := by
    by_cases a : G.Adj (v i) (v (p+i-12))
    · exact ⟨i+2,Or.inr rfl,crossed e hp (by omega) lo up a⟩
    exact ⟨i,Or.inl rfl,a⟩
  obtain ⟨a,ha,ga⟩ := miss 6 (by decide) (by decide)
  obtain ⟨z,hz,gz⟩ := miss 7 (by decide) (by decide)
  let b := if r ≤ 14 then 14 else 16
  have hb : b = 14 ∨ b = 16 := by unfold b;split <;>omega
  have top : (∑ x ∈ T, d G S x) + 2 ≤ (∑ i ∈ I, toll b i) + ∑ x ∈ T, d G X x := by
    have point (i : ℕ) (hi : i ∈ I) :
        d G S (v i) + (if i=a then 1 else 0) + (if i=z then 1 else 0) ≤
          toll b i + d G X (v i) := by
      have v1 := position e hp hb (by unfold b;split <;>omega) (by unfold b;split <;>omega)
        (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 ha hz ga gz
      change d G D (v i) + d G Q (v i) + _ + _ ≤ toll b i at v1
      rw [split_d G sd,split_d G qs]
      unfold X;omega
    have s := sum_le_sum point
    simp only [sum_add_distrib,sum_ite_eq',show a ∈ I by rw [mem_Icc];omega,
      show z ∈ I by rw [mem_Icc];omega,if_true] at s
    unfold T
    rw [sum_image tiv,sum_image tiv]
    omega
  let R := T.filter fun x => k < d G S x
  have sizeR : 19 ≤ #R := by
    have le := (card_le_card (filter_subset_filter (fun x => d G S x ≤ k) sub)).trans weak
    have split := card_filter_add_card_filter_not (s:=T) (fun x => d G S x ≤ k)
    simp only [not_le] at split
    unfold R
    omega
  have lower : #R*(k+1) ≤ ∑ x ∈ T, d G S x := by
    calc
      _ = ∑ _ ∈ R, (k+1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ R, d G S x := sum_le_sum (fun x hx => show k+1 ≤ d G S x from (mem_filter.mp hx).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
  have low := Nat.mul_le_mul_right (k+1) sizeR
  have fee : (∑ i ∈ I, toll b i) = 104 ∧ r ≤ 14 ∨
      (∑ i ∈ I, toll b i) = 126 ∧ 20 ≤ k ∧ r ≤ 16 := by
    unfold b
    split
    · exact Or.inl ⟨total14,by omega⟩
    exact Or.inr ⟨total16,by omega⟩
  by_cases big : 4*k+2 < #S
  · have rn : 20 ≤ #R := by
      have le := (card_le_card (filter_subset_filter (fun x => d G S x ≤ k) sub)).trans (full big).le
      have split := card_filter_add_card_filter_not (s:=T) (fun x => d G S x ≤ k)
      simp only [not_le] at split
      unfold R;omega
    have := Nat.mul_le_mul_right (k+1) rn
    omega
  omega
end Erdos556.OddPan
end

-- OddSmall
section
namespace Erdos556.OddSmall
open Finset SimpleGraph Six Levels EvenCore OddGeneral OddLong OddBlock
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C H : Finset V} {k n l t : ℕ}
private theorem terminal15 (size : 2 ≤ #S) (low : #(S.filter fun x => d G S x ≤ 15) ≤ 1) :
    ∃ n : Nat, ∃ p : Nat → V, 0 < n ∧
      (∀ i, i < n → p i ∈ S) ∧
      (∀ i j, i < n → j < n → p i = p j → i = j) ∧
      (∀ i, i+1 < n → G.Adj (p i) (p (i+1))) ∧
      16 ≤ #((range n).filter fun i => G.Adj (p 0) (p i)) := by
  classical
  let ok := fun L : List V => L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ S
  have bound (L : List V) (h : ok L) : L.length ≤ #S := by
    rw [← List.toFinset_card_of_nodup h.1]
    exact card_le_card fun x hx => h.2.2 _ (List.mem_toFinset.mp hx)
  obtain ⟨x,xs,xh⟩ := exists_mem_notMem_of_card_lt_card (show
    #(S.filter fun x => d G S x ≤ 15) < #S by omega)
  have dx : 15 < d G S x := lt_of_not_ge fun e => xh (mem_filter.mpr ⟨xs,e⟩)
  obtain ⟨y,h⟩ := card_pos.mp (show 0 < #(N G S x) by change 0 < d G S x;omega)
  obtain ⟨ys,xy⟩ := mem_filter.mp h
  have small : ok [x,y] := ⟨by simp [xy.ne],by simp [xy],by simp [xs,ys]⟩
  let P := fun j : Nat => ∃ L, ok L ∧ L.length = j
  obtain ⟨m,hm,hmx⟩ := exists_max_image ((range (#S+1)).filter P) id
    ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),[x,y],small,rfl⟩⟩
  have best (L : List V) (h : ok L) : L.length ≤ m :=
    hmx _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound L h)),L,h,rfl⟩)
  have m2 : 2 ≤ m := best _ small
  obtain ⟨L,ol,len⟩ := (mem_filter.mp hm).2
  have nz : L ≠ [] := by intro e;rw [e] at len;simp at len;omega
  obtain ⟨a,r,good,eq,deg⟩ : ∃ a r, ok (a::r) ∧ (a::r).length=m ∧ 16 ≤ d G S a := by
    by_cases hd : 16 ≤ d G S (L.head nz)
    · exact ⟨_,L.tail,by rwa [List.cons_head_tail],by rwa [List.cons_head_tail],hd⟩
    have endhigh : 16 ≤ d G S (L.getLast nz) := by
      by_contra he
      have e := card_le_one.mp low _ (mem_filter.mpr ⟨ol.2.2 _ (List.head_mem nz),
        (by omega : d G S (L.head nz) ≤ 15)⟩) _ (mem_filter.mpr
          ⟨ol.2.2 _ (List.getLast_mem nz),by omega⟩)
      rw [List.head_eq_getElem,List.getLast_eq_getElem] at e
      have := ol.1.getElem_inj_iff.mp e
      omega
    have or : ok L.reverse :=
      ⟨List.nodup_reverse.mpr ol.1,List.isChain_reverse.mpr (ol.2.1.imp fun _ _ e => e.symm),
        fun _ h => ol.2.2 _ (List.mem_reverse.mp h)⟩
    obtain ⟨t,et⟩ := List.head?_eq_some_iff.mp (show L.reverse.head? = some (L.getLast nz) by
      rw [List.head?_reverse,List.getLast?_eq_getLast_of_ne_nil nz])
    exact ⟨_,t,et ▸ or,by rw [← et,List.length_reverse,len],endhigh⟩
  let p := fun i : Nat => (a::r)[i]?.getD a
  have atI (i : Nat) (hi : i < m) : p i = (a::r)[i]'(by omega) := by
    simp [p,List.getElem?_eq_getElem (show i < (a::r).length by omega)]
  have z : p 0 = a := rfl
  refine ⟨m,p,by omega,?_,?_,?_,?_⟩
  · intro i hi; rw [atI i hi]; exact good.2.2 _ (List.getElem_mem _)
  · intro i j hi hj e; rw [atI i hi,atI j hj] at e; exact good.1.getElem_inj_iff.mp e
  · intro i hi; rw [atI i (by omega),atI _ hi]; exact good.2.1.getElem _ (by omega)
  · have sub : N G S a ⊆ ((range m).filter fun i => G.Adj (p 0) (p i)).image p := by
      intro b hb
      obtain ⟨bs,ab⟩ := mem_filter.mp hb
      have bm : b ∈ a :: r := by
        by_contra no
        have hh := best (b::a::r) ⟨List.nodup_cons.mpr ⟨no,good.1⟩,
          List.IsChain.cons_cons ab.symm good.2.1,by
            intro t ht
            rcases List.mem_cons.mp ht with rfl|ht
            · exact bs
            · exact good.2.2 _ ht⟩
        rw [List.length_cons,eq] at hh;omega
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp bm
      have im : i < m := by omega
      have ep : p i = b := (atI i im).trans e
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr im,by rwa [ep,z]⟩,ep⟩
    exact deg.trans ((card_le_card sub).trans card_image_le)
theorem long15 (hk : 15 ≤ k) (low : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (odd : OddIn G S) (nc : NoCut G S) : LongOdd G S := by
  have size := odd_size G odd
  have b : #(S.filter fun x => d G S x ≤ 15) ≤ 1 :=
    le_trans (card_le_card fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      (mem_filter.mp hx).2.trans hk⟩) low
  by_contra miss
  obtain ⟨n,p,_,mem,inj,step,many⟩ := terminal15 G (by omega) b
  let I := (range n).filter fun i => G.Adj (p 0) (p i)
  have d1 : 1 < n := by
    have e : #I ≤ n := (card_filter_le ..).trans (card_range n).le
    change 16 ≤ #I at many
    omega
  have pos (i) (hi : i ∈ I) : 0 < i := by
    by_contra! h
    have adj := (mem_filter.mp hi).2
    exact adj.ne (congrArg p (by omega : 0=i))
  have bound (i) (hi : i ∈ I) : (i%2=0 → i ≤ 14) ∧ (i%2=1 → i ≤ 29) := by
    by_cases h : i ≤ 1
    · omega
    obtain ⟨r,a⟩ := mem_filter.mp hi
    have cyc := chord G mem inj step le_rfl (by omega : 1 < i) (mem_range.mp r) (step 0 d1) a
    constructor
    · intro e
      by_contra hh
      exact miss ⟨_,by omega,by omega,cyc⟩
    intro e
    by_contra hh
    have : NeZero (i-1+2) := ⟨by omega⟩
    exact miss (force G (by omega) (by omega) cyc odd nc)
  let f := fun i : ℕ => if i%2 = 0 then i+15 else i
  have sep (i j : ℕ) (hi : i ∈ I) (hj : j ∈ I) (diff : i+15=j) : False := by
    have cyc := chord G mem inj step (pos i hi) (by omega : i < j)
      (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hi).2 (mem_filter.mp hj).2
    exact miss ⟨_,by omega,by omega,cyc⟩
  have distinct : Set.InjOn f I := by
    intro i hi j hj eq
    unfold f at eq
    split_ifs at eq
    · omega
    · exact False.elim (sep i j hi hj eq)
    · exact False.elim (sep j i hj hi eq.symm)
    · exact eq
  let J := (range 30).filter fun i => i%2 = 1
  have small : #J = 15 := by decide +kernel
  have sub : I.image f ⊆ J := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := bound i hi
    simp only [J,mem_filter,mem_range,f]
    split <;> omega
  have val := card_le_card sub
  rw [small,card_image_of_injOn distinct] at val
  exact (show 16 ≤ #I from many).not_gt (by omega)
private theorem pick {P : Finset ℕ} {a : ℕ} (le : a+1 ≤ #P) :
    ∃ i ∈ P, ∃ Q ⊆ P, a ≤ #Q ∧ ∀ j ∈ Q, i < j := by
  have ne := card_pos.mp (show 0 < #P by omega)
  let i := P.min' ne
  have hi : i ∈ P := min'_mem P ne
  refine ⟨i,hi,P.erase i,erase_subset ..,by rw [card_erase_of_mem hi];omega,?_⟩
  intro j hj
  obtain ⟨x,y⟩ := mem_erase.mp hj
  exact lt_of_le_of_ne (min'_le P j y) (Ne.symm x)
private theorem six {P : Finset ℕ} (hl : 35 ≤ l) (odd : l%2=1) (sub : P ⊆ range l)
    (gap : ∀ i ∈ P, ∀ j ∈ P, i < j →
      (2 ≤ j-i → l-15 < 2*(j-i)) ∧ (2 ≤ l-(j-i) → l-15 < 2*(l-(j-i)))) :
    #P ≤ 5 := by
  by_contra! big
  obtain ⟨a,ha,A,ap,na,ua⟩ := pick (a:=5) big
  obtain ⟨b,hb,B,ba,nb,ub⟩ := pick (a:=4) na
  obtain ⟨c,hc,C,cb,nc,uc⟩ := pick (a:=3) nb
  obtain ⟨d,hd,D,dc,nd,ud⟩ := pick (a:=2) nc
  obtain ⟨e,he,E,ed,ne,ue⟩ := pick (a:=1) nd
  obtain ⟨f,hf⟩ := card_pos.mp ne
  have ab := ua _ hb
  have bc := ub _ hc
  have cd := uc _ hd
  have de := ud _ he
  have ef := ue _ hf
  have bp := ap hb
  have cp := ap (ba hc)
  have dp := ap (ba (cb hd))
  have ep := ap (ba (cb (dc he)))
  have fp := ap (ba (cb (dc (ed hf))))
  have fl := mem_range.mp (sub fp)
  have step (i j h : ℕ) (hi : i ∈ P) (hj : j ∈ P) (hh : h ∈ P)
      (a : i < j) (b : j < h) : l-11 ≤ 2*(h-i) := by
    have t := (gap _ hi _ hj a).1
    have u := (gap _ hj _ hh b).1
    have v := (gap _ hi _ hh (by omega)).1 (by omega)
    omega
  have left := step a b c ha bp cp ab bc
  have mid := step c d e cp dp ep cd de
  have right : l-11 ≤ 2*(l-(e-a)) := by
    have t := (gap _ ep _ fp ef).1
    have u := (gap _ ha _ fp (by omega)).2
    have v := (gap _ ha _ ep (by omega)).2 (by omega)
    omega
  omega
section Chord
variable [NeZero l] {f : Fin l → V}
omit [NeZero l] [DecidableEq V] [DecidableRel G.Adj] in
private theorem splice {p : ℕ → V} {d j : ℕ}
    (mem : ∀ i, p i ∈ S) (inj : ∀ i h, i < l → h < l → p i = p h → i = h)
    (edge : ∀ i, G.Adj (p i) (p (i+1))) (wrap : p l = p 0)
    (hl : 35 ≤ l) (odd : l%2=1)
    (hd : 2 ≤ d) (du : d ≤ 14) (hj : 2 ≤ j) (ju : 2*j ≤ l-15)
    (x : G.Adj (p 0) (p d)) (y : G.Adj (p j) (p (j+d)))
    (minimal : ∀ q, 17 ≤ q → q < l → q%2=1 → ¬Occurs G S q) : False := by
  let a := min j d
  let b := max j d
  let m := l-2*a+2
  let r := b-a+1
  have geom : 2 ≤ a ∧ 1 ≤ r ∧ r+1 < m ∧ m < l ∧ 17 ≤ m ∧ m%2=1 ∧
      j+d = r+1+2*a-2 ∧ ((j ≤ d ∧ a=j ∧ b=d) ∨ (d < j ∧ a=d ∧ b=j)) := by
    unfold m r a b;omega
  let u := fun i : ℕ => if i = 0 then 0 else if i ≤ r then
    (if j ≤ d then d+1-i else i+d-1) else i+2*a-2
  have bounds (i : ℕ) (hi : i < m) :
      (i = 0 ∧ u i = 0) ∨
      (1 ≤ i ∧ i ≤ r ∧ a ≤ u i ∧ u i ≤ b ∧
        ((j ≤ d ∧ u i = d+1-i) ∨ (d < j ∧ u i = i+d-1))) ∨
      (r < i ∧ j+d ≤ u i ∧ u i = i+2*a-2 ∧ u i < l) := by
    unfold r m at *
    unfold u r
    split_ifs <;> omega
  apply minimal m (by omega) (by omega) (by omega)
  refine occurs_nat G (w:=fun i => p (u i)) (fun _ _ => mem _) ?_ ?_ ?_
  · intro i h hi hh eq
    have one := bounds i hi
    have two := bounds h hh
    have := inj _ _ (by omega) (by omega) eq
    omega
  · intro i hi
    have cur := bounds i (by omega)
    have suc := bounds (i+1) hi
    by_cases z : i = 0
    · rw [show u i=0 by omega, show u (i+1)=d by omega]
      exact x
    by_cases e : i = r
    · rw [show u i=j by unfold r at e;omega,show u (i+1)=j+d by omega]
      exact y
    rcases show u (i+1)=u i+1 ∨ u i=u (i+1)+1 by omega with h|h
    · rw [h];exact edge _
    rw [h];exact (edge _).symm
  · have endpos := bounds (m-1) (by omega)
    have t : u (m-1) = l-1 := by unfold m at endpos ⊢;omega
    rw [t,show u 0=0 by simp [u]]
    simpa [show l-1+1=l by omega,wrap] using edge (l-1)
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem shift {a : Fin l} (hl : 35 ≤ l) (fi : Function.Injective f)
    (fe : ∀ i, G.Adj (f i) (f (next i))) :
    let p := fun i => f (a + Fin.ofNat l i)
    (∀ i h, i < l → h < l → p i = p h → i = h) ∧
    (∀ i, G.Adj (p i) (p (i+1))) ∧ p l = p 0 := by
  refine ⟨?_,?_,by simp⟩
  · intro i h hi hh eq
    have u := congrArg Fin.val (add_left_cancel (fi eq))
    change i%l=h%l at u
    simpa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hh] using u
  · intro i
    dsimp only
    rw [ofSucc (by omega : 2 ≤ l),← add_assoc,← next_eq_add_one (by omega : 2 ≤ l)]
    exact fe _
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem wrap (a : Fin l) {i : ℕ} (h : i ≤ l) :
    a + Fin.ofNat l i + Fin.ofNat l (l-i) = a := by
  rw [add_assoc,← ofAdd,Nat.add_sub_of_le h]
  simp
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem sparse (hl : 35 ≤ l) (lo : l%2 = 1) (r : ℕ)
    (P : Fin l → Prop) [DecidablePred P]
    (conflict : ∀ a, P a → ∀ j, 2 ≤ j → 2*j ≤ l-15 → P (a + Fin.ofNat l (r*j)) → False) :
    #((range l).filter fun i => P (Fin.ofNat l (r*i))) ≤ 5 := by
  apply six hl lo (filter_subset ..)
  intro i hi j hj lt
  obtain ⟨ri,pi⟩ := mem_filter.mp hi
  obtain ⟨rj,pj⟩ := mem_filter.mp hj
  have jl := mem_range.mp rj
  have add : Fin.ofNat l (r*i) + Fin.ofNat l (r*(j-i)) = Fin.ofNat l (r*j) := by
    rw [←ofAdd,← Nat.mul_add,Nat.add_sub_of_le lt.le]
  constructor
  · intro h
    by_contra! bad
    exact conflict _ pi _ h bad (add.symm ▸ pj)
  · intro h
    by_contra! bad
    apply conflict _ pj _ h bad
    rw [←add,add_assoc,←ofAdd,← Nat.mul_add,Nat.add_sub_of_le (by omega : j-i ≤ l)]
    have zero : Fin.ofNat l (r*l) = 0 := by
      apply Fin.ext
      simp
    rwa [zero,add_zero]
omit [DecidableEq V] in
private theorem starts (hl : 35 ≤ l) (lo : l%2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ S)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, 17 ≤ q → q < l → q%2=1 → ¬Occurs G S q)
    {d : ℕ} (hd : 2 ≤ d) (du : d ≤ 14) :
    #((range l).filter fun i =>
      G.Adj (f (Fin.ofNat l i)) (f (Fin.ofNat l i + Fin.ofNat l d))) ≤ 5 := by
  let P := fun a : Fin l => G.Adj (f a) (f (a+Fin.ofNat l d))
  suffices #((range l).filter fun i => P (Fin.ofNat l (1*i))) ≤ 5 by simpa [P] using this
  apply sparse hl lo 1 P
  intro a ha j hj ju h
  obtain ⟨inj,edge,w⟩ := shift G (a:=a) hl fi fe
  apply splice G (fun i => fm (a + Fin.ofNat l i)) inj edge w hl lo hd du hj ju _ _ minimal
  · simpa [P] using ha
  · simpa only [P,one_mul,ofAdd,add_assoc] using h
omit [DecidableRel G.Adj] in
private theorem externalConflict (hl : 35 ≤ l) (lo : l%2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C) (sub : C ⊆ S)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, 17 ≤ q → q < l → q%2=1 → ¬Occurs G S q)
    {x : V} (hx : x ∈ S \ C)
    (a : Fin l) (xa : G.Adj x (f a)) (j : ℕ) (hj : 2 ≤ j) (ju : 2*j ≤ l-15)
    (xb : G.Adj x (f (a + Fin.ofNat l (2*j)))) : False := by
  let b := a + Fin.ofNat l (2*j)
  let p := fun i => f (b + Fin.ofNat l i)
  let m := l-2*j
  let v := fun i => if i = m+1 then x else p i
  obtain ⟨inj,edge,_⟩ := shift G (a:=b) hl fi fe
  have ne (i : ℕ) : x ≠ p i := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ fm _)
  have ge : 15 ≤ m ∧ m+2 < l ∧ (m+2)%2=1 := by unfold m;omega
  apply minimal (m+2) (by omega) (by omega) (by omega)
  refine occurs_nat G (w:=v) ?_ ?_ ?_ ?_
  · intro i hi
    unfold v
    split
    · exact (mem_sdiff.mp hx).1
    · exact sub (fm _)
  · intro i j hi hj eq
    unfold v at eq
    split_ifs at eq
    · omega
    · exact False.elim (ne _ eq)
    · exact False.elim (ne _ eq.symm)
    · exact inj i j (by omega) (by omega) eq
  · intro i hi
    by_cases last : i = m
    · subst i
      simpa [v,p,b,m,wrap a (by omega : 2*j ≤ l)] using
        (show G.Adj (p m) x by unfold p b m;rw [wrap a (by omega)]; exact xa.symm)
    simpa [v,p,last,show i ≠ m+1 by omega] using edge i
  · simpa [v,p,b] using xb
private theorem exterior (hl : 35 ≤ l) (lo : l%2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C) (sub : C ⊆ S) (hC : #C=l)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, 17 ≤ q → q < l → q%2=1 → ¬Occurs G S q)
    {x : V} (hx : x ∈ S \ C) : d G C x ≤ 5 := by
  let g := fun i => f (Fin.ofNat l (2*i))
  have distinct : Set.InjOn g (range l) := by
    intro i hi j hj eq
    have u : 2*i ≡ 2*j [MOD l] := congrArg Fin.val (fi eq)
    have cp : l.Coprime 2 := Nat.coprime_two_right.mpr ⟨l/2,by omega⟩
    exact (Nat.ModEq.cancel_left_of_coprime cp u).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have eq : C = (range l).image g := by
    symm
    apply eq_of_subset_of_card_le
    · intro y hy;obtain ⟨i,_,rfl⟩ := mem_image.mp hy;exact fm _
    rw [card_image_of_injOn distinct,card_range,hC]
  unfold d N
  rw [eq,filter_image,card_image_of_injOn (distinct.mono (filter_subset _ _))]
  exact sparse hl lo 2 (fun a => G.Adj x (f a))
    (externalConflict G hl lo fi fm sub fe minimal hx)
private theorem internal (hl : 35 ≤ l) (lo : l%2=1)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ S)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ q, 17 ≤ q → q < l → q%2=1 → ¬Occurs G S q) :
    edges G (univ.image f) ≤ l+35 := by
  let C := univ.image f
  let A := fun d => (range l).filter fun i =>
    G.Adj (f (Fin.ofNat l i)) (f (Fin.ofNat l i + Fin.ofNat l d))
  let F := fun d => (A d).image fun i =>
    (f (Fin.ofNat l i),f (Fin.ofNat l i + Fin.ofNat l d))
  let D := (range 7).biUnion fun i => F (2*(i+1))
  let E := F (l-1) ∪ D
  have sz : #E ≤ l+35 := by
    have lim : #D ≤ 35 := by
      refine card_biUnion_le.trans ?_
      have bd : (∑ i ∈ range 7, #(F (2*(i+1)))) ≤ ∑ _ ∈ range 7, (5 : ℕ) :=
        sum_le_sum fun i hi => card_image_le.trans
          (starts G hl lo fi fm fe minimal (by omega) (by have := mem_range.mp hi;omega))
      simpa using bd
    have b : #(F (l-1)) ≤ l := card_image_le.trans ((card_filter_le ..).trans (card_range _).le)
    exact (card_union_le ..).trans (Nat.add_le_add b lim)
  have directed (a : Fin l) (d : ℕ) (du : d < l) (even : d%2=0)
      (edge : G.Adj (f a) (f (a + Fin.ofNat l d))) :
      (f a, f (a + Fin.ofNat l d)) ∈ E := by
    have val : Fin.ofNat l a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    have self : (f a, f (a + Fin.ofNat l d)) ∈ F d := mem_image.mpr
      ⟨a.val,mem_filter.mpr ⟨mem_range.mpr a.isLt,by rwa [val]⟩,by rw [val]⟩
    by_cases h : d = l-1
    · subst d;exact mem_union_left _ self
    have pos : d ≠ 0 := by intro e;subst d;simp at edge
    have small : d ≤ 14 := by
      by_contra! bad
      obtain ⟨inj,flow,_⟩ := shift G (a:=a) hl fi fe
      apply minimal (d+1) (by omega) (by omega) (by omega)
      refine occurs_nat G (w:=fun i => f (a+Fin.ofNat l i)) (fun _ _ => fm _)
        (fun i j hi hj => inj i j (by omega) (by omega)) (fun i _ => flow i) ?_
      simpa using edge.symm
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨d/2-1,mem_range.mpr (by omega),by rwa [show 2*(d/2-1+1)=d by omega]⟩)
  let P := (C ×ˢ C).filter fun q => G.Adj q.1 q.2
  have cover : P ⊆ E ∪ E.image Prod.swap := by
    rintro ⟨x,y⟩ h
    obtain ⟨xy,e⟩ := mem_filter.mp h
    obtain ⟨xx,yy⟩ := mem_product.mp xy
    obtain ⟨a,_,rfl⟩ := mem_image.mp xx
    obtain ⟨b,_,rfl⟩ := mem_image.mp yy
    change G.Adj (f a) (f b) at e
    let d := (b-a).val
    have du : d < l := (b-a).isLt
    have v : a + Fin.ofNat l d = b := by
      rw [show Fin.ofNat l d = b-a from Fin.ext (Nat.mod_eq_of_lt du)]
      exact add_sub_cancel _ _
    have pos : d ≠ 0 := by
      intro h
      rw [h] at v
      simp at v
      exact e.ne (congrArg f v)
    by_cases even : d%2=0
    · exact mem_union_left _ (by simpa only [v] using directed a d du even (by rwa [v]))
    have w : b + Fin.ofNat l (l-d) = a := by rw [←v];exact wrap a du.le
    exact mem_union_right _ (mem_image.mpr
      ⟨(f b,f a),by simpa only [w] using directed b (l-d) (by omega) (by omega) (by rw [w];exact e.symm),rfl⟩)
  have eq : #P = 2*edges G C := by
    unfold P
    rw [card_filter,sum_product,←hand]
    simp only [d,N,card_filter]
  have card := ((card_le_card cover).trans (card_union_le ..)).trans
    (Nat.add_le_add sz (card_image_le.trans sz))
  change edges G C ≤ l+35
  omega
end Chord
theorem seed16 (hk : 16 ≤ k) (sz : #S ≤ 8*k+1) (ht : t ≤ 1)
    (block : blockStrict G k t S)
    (low : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (odd : OddIn G S) (nc : NoCut G S)
    (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ l, 17 ≤ l ∧ l+2 ≤ 2*k+1 ∧ l%2 = 1 ∧ Occurs G S l ∧ ¬ Occurs G S (l+2) := by
  classical
  have long := long15 G (by omega) low odd nc
  let P := fun j => 17 ≤ j ∧ j%2 = 1 ∧ Occurs G S j
  let l := Nat.find (show ∃ j, P j from long)
  have p : P l := Nat.find_spec long
  obtain ⟨large,lo,cycle⟩ := p
  have lt : l < 2*k+1 := by
    by_contra! ge
    have ne : l ≠ 2*k+1 := by intro e; rw [e] at cycle; contradiction
    have hl : 35 ≤ l := by omega
    have minimal (j : ℕ) (hj : 17 ≤ j) (small : j < l) (o : j%2 = 1) (cy : Occurs G S j) :
        False := (Nat.find_min long small) ⟨hj,o,cy⟩
    let _ : NeZero l := ⟨by omega⟩
    obtain ⟨f,fi,fm,fe⟩ := cycle
    let C := univ.image f
    have sub : C ⊆ S := by
      intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact fm _
    have hC : #C = l := by simp [C,card_image_of_injective _ fi]
    have inn (i : Fin l) : f i ∈ C := mem_image_of_mem _ (mem_univ _)
    have e : edges G C ≤ l+35 := internal G hl lo fi fm fe minimal
    have a : OddGeneral.contacts G C (S \ C) ≤ (#S-l)*5 := by
      unfold OddGeneral.contacts
      calc
        _ ≤ ∑ _ ∈ S \ C, 5 := sum_le_sum fun _ hx =>
          exterior G hl lo fi inn sub hC fe minimal hx
        _ = _ := by rw [sum_const,card_sdiff_of_subset sub,hC,smul_eq_mul]
    have h := (demands G block sub (by omega)).1
    rw [hC] at h
    have ex := Nat.mul_le_mul_left k ht
    have prod := Nat.mul_le_mul_right (l-35) hk
    have back := congrArg (fun x => k*x) (Nat.sub_add_cancel hl)
    rw [Nat.mul_add] at back
    have diff := card_le_card sub
    omega
  obtain ⟨j,a,b,c,d,e⟩ := two_step_gap (Occurs G S) lt (by omega) cycle avoid
  exact ⟨j,by omega,b,by omega,d,e⟩
end Erdos556.OddSmall
end

-- OddSmallRound
section
namespace Erdos556.OddSmallRound
open Finset SimpleGraph Six Levels OddGeneral OddAggregate
variable {m k : ℕ} {c : Coloring m}
private def value (k x : ℕ) := x*x+4*k*x
private theorem profile (hk : 16 ≤ k) (up : k ≤ 22) :
    value k (4*k+1-3*k/2) + value k (3*k/2) + value k 9 + 12*(15*k-142) <
      4*k*(8*k+1) := by
  rcases show k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem square {x y A B : ℕ} (ord : y ≤ x) (high : x ≤ A) (ba : B ≤ A) :
    x*x + y*y + (A+B)*(y+B) ≤ A*A + B*B + (x+y)*(y+B) := by
  have c := Nat.mul_le_mul_left (A-x) (show y+B ≤ x+A by omega)
  have e : (A-x)*x+x*x = A*x := by
    rw [← Nat.add_mul, Nat.sub_add_cancel high]
  have f : (A-x)*A+x*A = A*A := by
    rw [← Nat.add_mul, Nat.sub_add_cancel high]
  have g : (A-x)*(y+B)+x*(y+B) = A*(y+B) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel high]
  rw [Nat.mul_add (A-x) x, Nat.mul_comm A x] at *
  rw [Nat.add_mul A, Nat.add_mul x, Nat.mul_add B, Nat.mul_add y, Nat.mul_comm B y]
  omega
private theorem convex (hk : 16 ≤ k) {x y z : ℕ} (a : x ≤ 4*k+1-3*k/2)
    (b : y ≤ x) (c : z ≤ y) (sz : z=0 ∨ x+y+z ≤ 4*k+10) :
    value k x + value k y + value k z ≤
      value k (4*k+1-3*k/2) + value k (3*k/2) + value k 9 + 8*k*(x+y-(4*k+1)) := by
  let A := 4*k+1-3*k/2
  let B := 3*k/2
  have ba : B ≤ A := by unfold A B;omega
  have total : A+B=4*k+1 := by unfold A B;omega
  have s := square b a ba
  change x*x + y*y + (A+B)*(y+B) ≤ A*A + B*B + (x+y)*(y+B) at s
  have yh : y+B ≤ 4*k+1 := by unfold B;omega
  have zl : z+9 ≤ y+B := by unfold B;omega
  have parts : x+y+z ≤ 4*k+10 ∨ z=0 := sz.symm
  have head : (x+y+z)*(4*k) = x*(4*k)+y*(4*k)+z*(4*k) := by grind
  have tail : (A+B+9)*(4*k) = A*(4*k)+B*(4*k)+9*(4*k) := by grind
  change value k x + value k y + value k z ≤
    value k A + value k B + value k 9 + 8*k*(x+y-(4*k+1))
  simp only [value,Nat.mul_comm (4*k),Nat.mul_comm (8*k)]
  by_cases lt : x+y ≤ A+B
  · have sum : x+y+z ≤ A+B+9 := by omega
    have h := Nat.mul_le_mul_right (4*k) sum
    have smooth := Nat.mul_le_mul_left (A+B-(x+y)) zl
    have w := Nat.mul_le_mul_right (z+9) sum
    have norm (u : ℕ) : (A+B-(x+y))*u + (x+y)*u = (A+B)*u := by
      rw [← Nat.add_mul,Nat.sub_add_cancel lt]
    have v := norm (z+9)
    have q := norm (y+B)
    rw [Nat.add_mul (x+y), Nat.add_mul (A+B), Nat.mul_add z, Nat.mul_add 9] at w
    omega
  let e := x+y-(4*k+1)
  have diff : x+y = A+B+e := by unfold e;omega
  have un : (x+y)*(y+B) = (A+B)*(y+B)+e*(y+B) := by rw [diff,Nat.add_mul]
  have pay := Nat.mul_le_mul_left e yh
  rw [Nat.mul_add _ _ 1, Nat.mul_one] at pay
  have ev : e*(8*k)=e*(4*k)+e*(4*k) := by grind
  have low := Nat.mul_le_mul_left e (show 1 ≤ 4*k by omega)
  rw [Nat.mul_one] at low
  change x*x+x*(4*k)+(y*y+y*(4*k))+(z*z+z*(4*k)) ≤
    A*A+A*(4*k)+(B*B+B*(4*k))+(9*9+9*(4*k))+e*(8*k)
  rcases parts with sum|empty
  · have h := Nat.mul_le_mul_right (4*k) (show x+y+z ≤ A+B+9 by omega)
    have q := Nat.mul_le_mul (show z ≤ 9 by omega) (show z ≤ 9 by omega)
    omega
  · have q : e ≤ 4*k := by unfold e;omega
    have h := congrArg (fun u => u*(4*k)) diff
    simp only [Nat.add_mul] at h
    rw [empty,Nat.zero_mul,Nat.zero_mul]
    omega
private def total (f : Vertex m → Vertex m → ℕ) := ∑ x, ∑ y, f x y
private def box (A B : Finset (Vertex m)) (x y : Vertex m) := if x ∈ A ∧ y ∈ B then 1 else 0
private def piece (A : Finset (Vertex m)) (s : Vertex m → Bool) (b : Bool) := A.filter (s · = b)
private def cross (A : Finset (Vertex m)) (s : Vertex m → Bool) (x y : Vertex m) :=
  if x ∈ A ∧ y ∈ A ∧ s x ≠ s y then 1 else 0
private def both (U : Finset (Vertex m)) (s t : Vertex m → Bool) (x y : Vertex m) :=
  if x ∈ U ∧ y ∈ U ∧ s x ≠ s y ∧ t x ≠ t y then 1 else 0
private theorem sumBox (A B : Finset (Vertex m)) : total (box A B) = #A * #B := by
  unfold total box
  have row (x : Vertex m) :
      (∑ y : Vertex m, if x ∈ A ∧ y ∈ B then 1 else 0 : ℕ) = if x ∈ A then #B else 0 := by
    by_cases hx : x ∈ A <;> simp [hx]
  simp_rw [row]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
private theorem split (A : Finset (Vertex m)) (s : Vertex m → Bool) :
    #(piece A s true) + #(piece A s false) = #A := by
  simpa [piece] using card_filter_add_card_filter_not (s:=A) (fun x => s x = true)
private theorem totalAdd (f g : Vertex m → Vertex m → ℕ) :
    total (fun x y => f x y + g x y) = total f + total g := by
  simp only [total,sum_add_distrib]
private theorem sumCross (A : Finset (Vertex m)) (s : Vertex m → Bool) :
    2 * total (cross A s) ≤ #A * #A := by
  let a := piece A s true
  let b := piece A s false
  have eq : cross A s = fun x y => box a b x y + box b a x y := by
    funext x y
    cases p : s x <;> cases q : s y <;> simp [cross,box,a,b,piece,p,q]
  have ab : #a + #b = #A := split A s
  rw [eq,totalAdd,sumBox,sumBox,←ab]
  have prod : #a * #b + #b * #a ≤ #a * #a + #b * #b := by
    rcases le_total #a #b with h|h
    · have p := Nat.mul_le_mul_right (#b-#a) h
      rw [Nat.mul_sub,Nat.mul_sub] at p
      have y := Nat.mul_le_mul_left #a h
      have z := Nat.mul_le_mul_left #b h
      omega
    have p := Nat.mul_le_mul_right (#a-#b) h
    rw [Nat.mul_sub,Nat.mul_sub] at p
    have y := Nat.mul_le_mul_left #a h
    have z := Nat.mul_le_mul_left #b h
    omega
  simp only [Nat.add_mul,Nat.mul_add]
  omega
private theorem opposite {x y : ℕ} (hx : x ≤ 2*k) (hy : y ≤ 2*k) :
    2*k*(x+y) ≤ x*y + 2*k*(2*k) := by
  have p := Nat.mul_le_mul_right (2*k-y) hx
  rw [Nat.mul_sub,Nat.mul_sub] at p
  have q := Nat.mul_le_mul_left x hy
  have z := Nat.mul_le_mul_left (2*k) hy
  rw [Nat.mul_comm x (2*k)] at p q
  rw [Nat.mul_add];omega
private theorem sumBoth (U : Finset (Vertex m)) (s t : Vertex m → Bool)
    (cap : ∀ a b, #(piece (piece U s a) t b) ≤ 2*k) :
    4*k*(#U-4*k) ≤ total (both U s t) := by
  let F := fun a b => piece (piece U s a) t b
  have eq : both U s t = fun x y => (box (F true true) (F false false) x y +
      box (F false false) (F true true) x y) + (box (F true false) (F false true) x y +
      box (F false true) (F true false) x y) := by
    funext x y
    cases a : s x <;> cases b : s y <;> cases p : t x <;> cases q : t y <;>
      simp [both,box,F,piece,a,b,p,q]
  rw [eq,totalAdd,totalAdd,totalAdd,sumBox,sumBox,sumBox,sumBox]
  have ord : #(F true true)+#(F false false)+(#(F true false)+#(F false true)) = #U := by
    unfold F
    have a := split (piece U s true) t
    have b := split (piece U s false) t
    have h := split U s
    omega
  have p := opposite (cap true true) (cap false false)
  have q := opposite (cap true false) (cap false true)
  have u := Nat.add_le_add p q
  change 2*k*(#(F true true)+#(F false false))+2*k*(#(F true false)+#(F false true)) ≤
    #(F true true) * #(F false false)+2*k*(2*k)+(#(F true false) * #(F false true)+2*k*(2*k)) at u
  rw [← Nat.mul_add,ord] at u
  rw [Nat.mul_sub,Nat.mul_comm #(F false false),Nat.mul_comm #(F false true)]
  have a : 4*k * #U = 2*(2*k * #U) := by grind
  have b : 4*k*(4*k) = 4*(2*k*(2*k)) := by grind
  omega
private theorem arrange (f : Color → ℕ) : ∃ i j g, i ≠ j ∧ i ≠ g ∧ j ≠ g ∧
    f j ≤ f i ∧ f g ≤ f j := by
  by_cases h : f 0 ≤ f 1
  · by_cases a : f 1 ≤ f 2
    · exact ⟨2,1,0,by decide,by decide,by decide,a,h⟩
    by_cases b : f 0 ≤ f 2
    · exact ⟨1,2,0,by decide,by decide,by decide,by omega,b⟩
    exact ⟨1,0,2,by decide,by decide,by decide,h,by omega⟩
  by_cases a : f 0 ≤ f 2
  · exact ⟨2,0,1,by decide,by decide,by decide,a,by omega⟩
  by_cases b : f 1 ≤ f 2
  · exact ⟨0,2,1,by decide,by decide,by decide,by omega,b⟩
  exact ⟨0,1,2,by decide,by decide,by decide,by omega,by omega⟩
private theorem allThree : ∀ i j g : Color, i ≠ j → i ≠ g → j ≠ g →
    ∀ u : Color, u=i ∨ u=j ∨ u=g := by decide +kernel
private theorem edgeTotal (c : Coloring m) {i j g : Color}
    (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g) (eq : m = 8*k+1) :
    edges (c.colourGraph i) univ + edges (c.colourGraph j) univ +
      edges (c.colourGraph g) univ = 4*k*m := by
  let F := fun h => pair (c.colourGraph h) univ univ
  have each (x y : Vertex m) :
      F i x y + F j x y + F g x y = if x=y then 0 else 1 := by
    have d := allThree i j g ij ig jg (c.color x y)
    simp only [F,pair,mem_univ,true_and]
    change (if x ≠ y ∧ c.color x y = i then 1 else 0) +
      (if x ≠ y ∧ c.color x y = j then 1 else 0) +
      (if x ≠ y ∧ c.color x y = g then 1 else 0) = _
    split_ifs <;> grind
  have row (x : Vertex m) : (∑ y, if x=y then (0:ℕ) else 1) = 8*k := by
    have a := sum_congr (s₁:=univ) rfl fun y _ =>
      (show (if x=y then (0:ℕ) else 1) + (if x=y then 1 else 0) = 1 by split <;> decide)
    rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ _),sum_const,smul_eq_mul,
      card_univ,Fintype.card_fin,mul_one] at a
    omega
  have all := sum_congr (s₁:=univ) rfl fun x _ => sum_congr (s₁:=univ) rfl fun y _ => each x y
  simp only [F,sum_add_distrib,pairSum,hand,row,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin] at all
  have id : m*(8*k)=2*(4*k*m) := by grind
  omega
private theorem duplicate (c : Coloring m) {i j : Color} (ij : i ≠ j)
    {A B : Finset (Vertex m)} {s t : Vertex m → Bool}
    (sa : ∀ x ∈ A, ∀ y ∈ A, (c.colourGraph i).Adj x y → s x ≠ s y)
    (tb : ∀ x ∈ B, ∀ y ∈ B, (c.colourGraph j).Adj x y → t x ≠ t y) :
    2*edges (c.colourGraph i) A + 2*edges (c.colourGraph j) B +
      total (both (A ∩ B) s t) ≤ total (cross A s) + total (cross B t) := by
  let F := pair (c.colourGraph i) A A
  let G := pair (c.colourGraph j) B B
  have step (x y : Vertex m) :
      F x y + G x y + both (A ∩ B) s t x y ≤ cross A s x y + cross B t x y := by
    have u : F x y = 0 ∨ F x y = 1 ∧ cross A s x y = 1 ∧ c.color x y = i := by
      unfold F pair
      split
      · next h => exact Or.inr ⟨rfl,if_pos ⟨h.1,h.2.1,sa x h.1 y h.2.1 h.2.2⟩,h.2.2.2⟩
      exact Or.inl rfl
    have v : G x y = 0 ∨ G x y = 1 ∧ cross B t x y = 1 ∧ c.color x y = j := by
      unfold G pair
      split
      · next h => exact Or.inr ⟨rfl,if_pos ⟨h.1,h.2.1,tb x h.1 y h.2.1 h.2.2⟩,h.2.2.2⟩
      exact Or.inl rfl
    have f : F x y + G x y ≤ 1 := by
      rcases u with h|⟨a,b,d⟩ <;> rcases v with h'|⟨a',b',d'⟩ <;>
        first | omega | exact False.elim (ij (d.symm.trans d'))
    unfold both
    split
    · next h =>
      obtain ⟨a,b⟩ := mem_inter.mp h.1
      obtain ⟨a',b'⟩ := mem_inter.mp h.2.1
      rw [show cross A s x y=1 from if_pos ⟨a,a',h.2.2.1⟩,
        show cross B t x y=1 from if_pos ⟨b,b',h.2.2.2⟩]
      omega
    omega
  have z := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => step x y
  simp only [F,G,sum_add_distrib,pairSum,hand] at z
  exact z
private theorem individual (c : Coloring m) {g : Color} {A : Finset (Vertex m)}
    {s : Vertex m → Bool}
    (sa : ∀ x ∈ A, ∀ y ∈ A, (c.colourGraph g).Adj x y → s x ≠ s y) :
    2*edges (c.colourGraph g) A ≤ total (cross A s) := by
  have step (x y : Vertex m) : pair (c.colourGraph g) A A x y ≤ cross A s x y := by
    unfold pair
    split
    · next h => exact le_of_eq (if_pos ⟨h.1,h.2.1,sa x h.1 y h.2.1 h.2.2⟩).symm
    exact Nat.zero_le _
  have z := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => step x y
  rw [pairSum,hand] at z
  exact z
private theorem limits (hk : 16 ≤ k) (avoid : ¬HasMonoCycle c (2*k+1))
    {i j g : Color} (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g)
    {A B C : Finset (Vertex m)} {s t u : Vertex m → Bool}
    (sa : ∀ x ∈ A, ∀ y ∈ A, (c.colourGraph i).Adj x y → s x ≠ s y)
    (tb : ∀ x ∈ B, ∀ y ∈ B, (c.colourGraph j).Adj x y → t x ≠ t y)
    (uc : ∀ x ∈ C, ∀ y ∈ C, (c.colourGraph g).Adj x y → u x ≠ u y) :
    #A + #B + #C ≤ 2*m+8 ∧
    4*k*(#(A ∩ B)-4*k) ≤ total (both (A ∩ B) s t) := by
  let U := A ∩ B
  have forced (x) (hx : x ∈ U) (y) (hy : y ∈ U) (ne : x ≠ y)
      (a : s x = s y) (b : t x = t y) : c.color x y = g := by
    obtain ⟨xa,xb⟩ := mem_inter.mp hx
    obtain ⟨ya,yb⟩ := mem_inter.mp hy
    rcases allThree i j g ij ig jg (c.color x y) with h|h|h
    · exact False.elim (sa x xa y ya ⟨ne,h⟩ a)
    · exact False.elim (tb x xb y yb ⟨ne,h⟩ b)
    exact h
  constructor
  · let v := fun x => (s x,t x,u x)
    have dist : Set.InjOn v ↑(U ∩ C : Finset (Vertex m)) := by
      intro x hx y hy e
      have a : s x=s y ∧ t x=t y ∧ u x=u y := by simpa [v] using e
      obtain ⟨xv,xc⟩ := mem_inter.mp hx
      obtain ⟨yv,yc⟩ := mem_inter.mp hy
      by_contra ne
      exact uc x xc y yc ⟨ne,forced x xv y yv ne a.1 a.2.1⟩ a.2.2
    have sm : #(U ∩ C) ≤ 8 := by
      rw [← card_image_of_injOn dist]
      exact (card_le_univ _).trans (by decide)
    have a : #(A ∪ B) ≤ m := (card_le_univ _).trans (by simp)
    have b : #(U ∪ C) ≤ m := (card_le_univ _).trans (by simp)
    have p : #(A ∪ B) + #U = #A + #B := card_union_add_card_inter A B
    have q := card_union_add_card_inter U C
    omega
  · apply sumBoth
    intro a b
    let L := piece (piece U s a) t b
    have cl : Repair.Clique c g L.toList := by
      intro x hx y hy ne
      obtain ⟨o,p⟩ := mem_filter.mp (mem_toList.mp hx)
      obtain ⟨v,w⟩ := mem_filter.mp (mem_toList.mp hy)
      obtain ⟨xu,f⟩ := mem_filter.mp o
      obtain ⟨yu,h⟩ := mem_filter.mp v
      exact forced x xu y yu ne (f.trans h.symm) (p.trans w.symm)
    change #L ≤ 2*k
    by_contra! big
    exact avoid (Repair.cliqueCycle cl (nodup_toList _) (by omega) (by rw [length_toList];omega))
private theorem balance {A : Finset (Vertex m)} (h : A = ∅ ∨ 4*k < #A) :
    #A * #A + 4*(k * #(univ \ A)) = value k (#A-4*k) + 4*k*m := by
  have v : #(univ \ A) + #A = m := (card_sdiff_add_card_eq_card (subset_univ A)).trans (by simp)
  have z := congrArg (fun q => 4*k*q) v
  rw [Nat.mul_add] at z
  rw [←Nat.mul_assoc]
  unfold value
  rcases h with h|h
  · subst A
    simp at z ⊢
  have p : #A = (#A-4*k)+4*k := by omega
  have f : #A * #A = (#A-4*k)*(#A-4*k) + 4*k*(#A-4*k) + 4*k * #A := by
    let r := #A-4*k
    suffices ∀ a : ℕ, a = r+4*k → a*a = r*r+4*k*r+4*k*a from this _ p
    intro a e;rw [e];grind
  omega
theorem finish (hk : 16 ≤ k) (up : k ≤ 22) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (cores : ∀ g : Color, ∃ B : Finset (Vertex m), ∃ s : Vertex m → Bool,
      (∀ x ∈ B, ∀ y ∈ B, (c.colourGraph g).Adj x y → s x ≠ s y) ∧
      (3*k)/2 ≤ #(univ \ B) ∧ (B = ∅ ∨ 4*k < #B) ∧
      edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
        k * #(univ \ B) + (15*k-142)) : False := by
  choose B s side floor order pay using cores
  obtain ⟨i,j,g,ij,ig,jg,h₁,h₂⟩ := arrange fun a => #(B a)
  have budget := edgeTotal c ij ig jg eq
  have ab := duplicate c ij (side i) (side j)
  have cc := individual c (side g)
  obtain ⟨sum,dup⟩ := limits hk avoid ij ig jg (side i) (side j) (side g)
  let x := #(B i)-4*k
  let y := #(B j)-4*k
  let z := #(B g)-4*k
  have hb : #(univ \ B i) + #(B i) = m :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans (by simp)
  have high : x ≤ 4*k+1-3*k/2 := by unfold x; have := floor i;omega
  have b : y ≤ x := Nat.sub_le_sub_right h₁ _
  have a : z ≤ y := Nat.sub_le_sub_right h₂ _
  have sz : z=0 ∨ x+y+z ≤ 4*k+10 := by unfold x y z;omega
  have arithmetic := convex hk high b a sz
  have law := profile hk up
  rw [←eq] at law
  have le : #(B i ∪ B j) ≤ m := (card_le_univ _).trans (by simp)
  have u := card_union_add_card_inter (B i) (B j)
  have v : x+y-(4*k+1) ≤ #(B i ∩ B j)-4*k := by unfold x y;omega
  have w := (Nat.mul_le_mul_left (4*k) v).trans dup
  have factor : 8*k*(x+y-(4*k+1)) = 2*(4*k*(x+y-(4*k+1))) := by grind
  have xa := sumCross (B i) (s i)
  have xb := sumCross (B j) (s j)
  have xc := sumCross (B g) (s g)
  have p := pay i
  have q := pay j
  have r := pay g
  have a₁ := balance (order i)
  have a₂ := balance (order j)
  have a₃ := balance (order g)
  unfold x y z at arithmetic
  unfold x y at factor w
  omega
section Optimum
open OddBlock
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V}
private theorem incident (x : V) (out : x ∉ B) :
    edges G (insert x B) = edges G B + d G B x := by
  have a := split_edges G (U:=insert x B) (singleton_subset_iff.mpr (mem_insert_self x B))
  have rem : (insert x B) \ {x} = B := by rw [sdiff_singleton_eq_erase,erase_insert out]
  have zero : edges G {x} = 0 := by
    have := bound_edges G {x}
    simpa [pairs] using this
  simpa [rem,zero] using a
theorem strictInsert (h : strict G k B) (x : V) (out : x ∉ B) (big : k < d G B x) :
    strict G k (insert x B) := by
  intro R rs
  rw [incident G x out,card_insert_of_notMem out,Nat.mul_add,Nat.mul_one]
  have sub : R.erase x ⊆ B := by
    intro y hy
    obtain ⟨ne,m⟩ := mem_erase.mp hy
    exact (mem_insert.mp (rs.1 m)).resolve_left ne
  by_cases m : x ∈ R
  · have proper : R.erase x ⊂ B := by
      refine ⟨sub,?_⟩
      intro s
      apply rs.2
      rw [Subset.antisymm s sub,insert_erase m]
    have gain := h _ proper
    have de : d G (R.erase x) x ≤ d G B x :=
      card_le_card (filter_subset_filter _ sub)
    have e := incident G (B:=R.erase x) x (notMem_erase _ _)
    rw [insert_erase m] at e
    have q := congrArg (fun t => k*t) (card_erase_add_one m)
    rw [Nat.mul_add, Nat.mul_one] at q
    omega
  rw [erase_eq_of_notMem m] at sub
  by_cases other : B ⊆ R
  · rw [Subset.antisymm sub other];omega
  have p := h _ ⟨sub,other⟩
  omega
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem avoidSub (h : ¬OddIn G B) (sub : A ⊆ B) : ¬OddIn G A := by
  rintro ⟨n,hn,odd,f,fi,fm,fe⟩
  exact h ⟨n,hn,odd,f,fi,fun i => sub (fm i),fe⟩
theorem bestBip [Fintype V] (k : ℕ) :
    ∃ B, ¬OddIn G B ∧ strict G k B ∧ (B = ∅ ∨ 4*k < #B) ∧
      ∀ R : Finset V, ¬OddIn G R → edges G R + k * #B ≤ edges G B + k * #R := by
  classical
  let F := univ.filter fun T : Finset V => ¬OddIn G T
  let f := fun T => (edges G T : ℤ) - ↑(k * #T)
  have nil : (∅ : Finset V) ∈ F :=
    mem_filter.mpr ⟨mem_univ _,fun h => by have := odd_size G h; simp at this⟩
  obtain ⟨A,ha,max⟩ := exists_max_image F f ⟨_,nil⟩
  obtain ⟨B,bs,st,ge⟩ := optimize G A k
  have free := avoidSub G (mem_filter.mp ha).2 bs
  have best (R : Finset V) (h : ¬OddIn G R) :
      edges G R + k * #B ≤ edges G B + k * #R := by
    have q := max R (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold f at q;omega
  refine ⟨B,free,st,?_,best⟩
  by_cases z : B = ∅
  · exact Or.inl z
  right
  have p := st ∅ (empty_ssubset.mpr (nonempty_iff_ne_empty.mpr z))
  rw [card_empty,Nat.mul_zero] at p
  have t := mantel G free
  by_contra! small
  have u := Nat.mul_le_mul_right (#B) small
  rw [Nat.mul_assoc] at u
  omega
end Optimum
theorem ofGain (hk : 16 ≤ k) (up : k ≤ 22) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (gain : ∀ g : Color, ∀ H : Finset (Vertex m), strict (c.colourGraph g) k H →
      ∃ B : Finset (Vertex m), ¬ OddBlock.OddIn (c.colourGraph g) B ∧
        edges (c.colourGraph g) H + k * #B ≤ edges (c.colourGraph g) B + k * #H + (15*k-142))
    (single : ∀ g : Color, ∀ H : Finset (Vertex m), strict (c.colourGraph g) k H →
      ∀ x ∈ H, ¬ OddBlock.OddIn (c.colourGraph g) (H.erase x) →
      ¬ OddBlock.OddIn (c.colourGraph g) H) : False := by
  apply finish hk up eq avoid
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,best⟩ := bestBip G k
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd _ free
  refine ⟨B,s,col,?_,order,?_⟩
  · apply floorWithLoss (σ:=0) (by omega) eq avoid g B s col
    intro x out
    rw [Nat.add_zero]
    by_contra! big
    have good := single g _ (strictInsert G st x out big) x (mem_insert_self x B)
      (by rwa [erase_insert out])
    have h := best _ good
    rw [incident G x out,card_insert_of_notMem out,Nat.mul_add,Nat.mul_one] at h
    unfold G at *
    omega
  · obtain ⟨H,_,hs,opt⟩ := optimize G univ k
    obtain ⟨A,af,lo⟩ := gain g H hs
    have a := best A af
    have t := congrArg (fun u => k*u) (card_sdiff_add_card_eq_card (subset_univ B))
    rw [Nat.mul_add] at t
    unfold G at *
    omega
end Erdos556.OddSmallRound
end

-- OddPanFinish
section
namespace Erdos556.OddPanFinish
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar OddLower
open OddMid (need weakBound)
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}
def w (k r : ℕ) := 9*(k-1-target r)
def alpha (k r : ℕ) := w k r + min (w k r) k
def testAt (k l r m t : ℕ) :=
  2*l*m + 18*(k+2*(k*t)) + 4*(w k r-min (w k r) k) <
    alpha k r*m + 18*need k l r
def table (k l r : ℕ) :=
  12*target r + k < need k l r ∧
  testAt k l r 13 1 ∧ testAt k l r (8*k+1-l) 0 ∧ testAt k l r (4*k+2-l) 1
instance (k l r : ℕ) : Decidable (table k l r) := by unfold table testAt; infer_instance
set_option maxHeartbeats 5000000 in
theorem verify : ∀ i : Fin 3, ∀ j : Fin 14, ∀ s : Fin 15,
    2*(20+i.val)+1 ≤ 17+2*j.val+(s.val+2) → 17+2*j.val < 2*(20+i.val) →
    table (20+i.val) (17+2*j.val) (s.val+2) := by
  decide +kernel
theorem cert (hk : 20 ≤ k) (up : k ≤ 22) (hl : 17 ≤ l) (odd : l%2=1)
    (hu : l+1 ≤ 2*k) (lo : 2 ≤ r) (hi : r ≤ 16) (ld : 2*k+1 ≤ l+r) :
    table k l r := by
  have h := verify ⟨k-20,by omega⟩ ⟨(l-17)/2,by omega⟩ ⟨r-2,by omega⟩
  simp only [show 20+(k-20)=k by omega,show 17+2*((l-17)/2)=l by omega,
    show r-2+2=r by omega] at h
  exact h ld (by omega)
theorem interpolate {m n : ℕ} (ma : 13 ≤ m) (mn : m ≤ n)
    (a : testAt k l r 13 t) (b : testAt k l r n t) : testAt k l r m t := by
  unfold testAt at *
  by_cases h : 2*l ≤ alpha k r
  · have p := Nat.mul_le_mul_right (m-13) h
    have g := Nat.mul_le_mul_left (2*l) ma
    have j := Nat.mul_le_mul_left (alpha k r) ma
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega
  · have p := Nat.mul_le_mul_right (n-m) (show alpha k r ≤ 2*l by omega)
    have g := Nat.mul_le_mul_left (2*l) mn
    have j := Nat.mul_le_mul_left (alpha k r) mn
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega
theorem margin {m a h : ℕ} (hk : 20 ≤ k) (hi : r ≤ 16)
    (ma : 13 ≤ m) (mb : m+l ≤ 8*k+1) (ht : t ≤ 1) (att : t = 1 → m+l ≤ 4*k+2)
    (half : 2*h ≤ m+4) (eq : a+h=m) (hcert : table k l r) :
    l*m + 9*(k+2*(k*t)) + 9*a + 9*(target r*a) <
      9*(k*a) + k*h + 9*need k l r := by
  obtain ⟨_,start,top,mid⟩ := hcert
  have val : testAt k l r m t := by
    rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
    · apply interpolate ma (by omega : m ≤ 8*k+1-l) _ top
      unfold testAt at start ⊢
      rw [mul_zero]; rw [mul_one] at start; omega
    · exact interpolate ma (by have := att rfl;omega) start mid
  let s := min (w k r) k
  have p := Nat.mul_le_mul_right (2*h) (show s ≤ k by unfold s;omega)
  have g := Nat.mul_le_mul_left (w k r - s) (show m ≤ 2*a+4 by omega)
  rw [Nat.mul_add,Nat.sub_mul,Nat.sub_mul] at g
  have j := Nat.mul_le_mul_right m (show s ≤ w k r by unfold s;omega)
  have q := Nat.mul_le_mul_right (2*a) (show s ≤ w k r by unfold s;omega)
  have z := congrArg (fun u => s*u) eq
  rw [Nat.mul_add] at z
  change 2*l*m+18*(k+2*(k*t))+4*(w k r-s) < (w k r+s)*m+18*need k l r at val
  rw [Nat.add_mul] at val
  rw [Nat.mul_left_comm,Nat.mul_left_comm k] at p
  rw [Nat.mul_left_comm,Nat.mul_left_comm s] at g
  rw [Nat.mul_left_comm,Nat.mul_left_comm (w k r)] at q
  have e : w k r + 9*target r+9 = 9*k := by unfold w target;omega
  have e' := congrArg (fun u => u*a) e
  simp only [Nat.add_mul,Nat.mul_assoc] at e'
  rw [Nat.mul_assoc 2] at val
  omega
theorem mixed (hk : 20 ≤ k) (low : 25 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ t) :
    let U := S \ C
    let H := U.filter fun x => (l+2)/3 < d G C x
    let L := U \ H
    9 * OddGeneral.contacts G C U + 9*edges G U + k*#H ≤
      9*edges G L + l*#U + 9*(k*#H + #L + k + k*t) := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  let R := retained G (d G C)
  let W := fun x => d G C x * (d R U x + 1)
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have eq (x : V) (a : 2 ≤ d G C x) : d G U x = d R U x := by
    change #(U.filter (G.Adj x)) = #(U.filter (R.Adj x))
    congr 1
    ext y
    rw [mem_filter,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have light (x : V) (hx : x ∈ L) :
      9*d G C x ≤ W x + 9 + 9*(if d G S x ≤ k then k else 0) := by
    obtain ⟨xu,out⟩ := mem_sdiff.mp hx
    have b : ¬(l+2)/3 < d G C x := fun h => out (mem_filter.mpr ⟨xu,h⟩)
    by_cases small : d G S x ≤ k
    · rw [if_pos small];omega
    rw [if_neg small]
    by_cases a : 2 ≤ d G C x
    · rw [split_d G sub] at small
      have big : 9 ≤ d R U x + 1 := by rw [← eq x a]; unfold U; omega
      have p := Nat.mul_le_mul_left (d G C x) big
      unfold W;omega
    omega
  have heavy (x : V) (hx : x ∈ H) :
      9*d G C x + 9*d G U x + k ≤ W x + 9*k + 9*(d G C x-k) := by
    have a := (mem_filter.mp hx).2
    have b : 9 ≤ d G C x := by omega
    unfold W
    rw [← eq x (by omega),Nat.mul_add,mul_one]
    have := Nat.mul_le_mul_right (d G U x) b
    omega
  have p := sum_le_sum light
  have q := sum_le_sum heavy
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at p q
  have small : #(L.filter fun x => d G S x ≤ k) ≤ t :=
    (card_le_card (filter_subset_filter _ (ls.trans sdiff_subset))).trans weak
  have st := Nat.mul_le_mul_right k small
  rw [Nat.mul_comm t k] at st
  have budget : (∑ x ∈ L, W x) + ∑ x ∈ H, W x ≤ l*#U :=
    (sum_sdiff hs (f:=W)).le.trans (chargeAll G (by omega) hC sub cycle avoid)
  have hc : (∑ x ∈ H, (d G C x-k)) ≤ k := by
    by_cases high : ∃ x ∈ H, k < d G C x
    · obtain ⟨x,hx,h⟩ := high
      rw [sum_eq_single_of_mem x hx]
      · have b : d G C x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
        omega
      intro y hy ne
      have := pair_cap G (by omega) hC sub cycle avoid x (hs hx) y (hs hy) ne.symm
      omega
    push Not at high
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (high _ hx))]
    omega
  have pe : edges G U ≤ edges G L + ∑ x ∈ H, d G U x := EvenCore.peel G hs
  have totals : (∑ x ∈ L, d G C x) + ∑ x ∈ H, d G C x = ∑ x ∈ U, d G C x := sum_sdiff hs
  change 9 * (∑ x ∈ U, d G C x) + 9*edges G U + k*#H ≤
    9*edges G L + l*#U + 9*(k*#H + #L + k + k*t)
  rw [Nat.mul_comm #H k] at q
  omega
theorem exterior20 (hk : 20 ≤ k) (up : k ≤ 22) (lo : 2 ≤ r) (hi : r ≤ 16)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1)
    (ht : t ≤ 1) (att : t=1 → #S ≤ 4*k+2) (st : blockStrict G k t S)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (hl : 17 ≤ l) (odd : l%2 = 1) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (dl : 2*k+1 ≤ l+r)
    (h : k * #(S \ C) + need k l r ≤ OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k*t) :
    ∃ L ⊆ S \ C, target r * (#L-1) < edges G L := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have parts : #L + #H = #U := card_sdiff_add_card_eq_card hs
  have tc := cert hk up hl odd hu lo hi dl
  have tk := Nat.mul_le_mul_left k ht
  rw [mul_one] at tk
  by_cases small : #U ≤ 12
  · have pay := tc.1
    have le : OddGeneral.contacts G C U ≤ k * #U := by
      refine sumPair G (by omega) ?_
      intro x hx y hy ne
      exact (pair_cap G (by omega) hC sub cycle avoid x hx y hy ne).trans hu
    have q := Nat.mul_le_mul_left (target r) (show #U-1 ≤ 12 by omega)
    refine ⟨U,Subset.rfl,?_⟩
    unfold U at *
    omega
  obtain ⟨a,_,_⟩ := highs53 G hl odd hu hC sub cycle avoid weak hs
    (fun x hx => (mem_filter.mp hx).2)
  have d := mixed hk (by omega : 25 ≤ l) hu hC sub cycle avoid (weakBound st ht weak)
  change 9 * OddGeneral.contacts G C U + 9*edges G U + k*#H ≤
    9*edges G L + l*#U + 9*(k*#H + #L + k + k*t) at d
  have num := margin hk hi (show 13 ≤ #U by omega) (by omega : #U+l ≤ 8*k+1)
    ht (by intro e;have := att e;omega) a parts tc
  have eq := congrArg (fun u => k*u) parts
  rw [Nat.mul_add] at eq
  refine ⟨L,ls,?_⟩
  have q := Nat.mul_le_mul_left (target r) (Nat.sub_le #L 1)
  unfold U at *
  omega
theorem smallPan (hk : 20 ≤ k) (up : k ≤ 22) {t : ℕ} (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1)
    (attached : t=1 → #S ≤ 4*k+2)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (nc : OddBlock.NoCut G S)
    (o : OddBlock.OddIn G S) (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ l, ∃ C ⊆ S, 17 ≤ l ∧ l%2 = 1 ∧ l+1 ≤ 2*k ∧ #C = l ∧ Occurs G C l ∧
      ¬ Occurs G S (l+2) ∧ edges G C + peelCost (min l (2*k-16)) ≤
        pairs (min l (2*k-16)) + peelCost l := by
  have long := OddLong.long G hk weak o nc
  obtain ⟨l,hl,hi,odd,c,missing⟩ := seed17 G (by omega) (by omega) ht h long avoid
  obtain ⟨f,fi,fm,fe⟩ := c
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  have hu : l+1 ≤ 2*k := by omega
  refine ⟨l,C,sub,hl,odd,hu,hC,cycle,missing,?_⟩
  obtain ⟨D,dc,δ,dense⟩ := adaptive G C
  rw [hC] at dense
  have dl := (card_le_card dc).trans hC.le
  by_cases little : #D ≤ 2*k-16
  · have cost := price_mono (d:=#D) (n:=min l (2*k-16)) (by omega) (by omega)
    omega
  let r := 2*k+1-#D
  have count : #D+r = 2*k+1 := by unfold r;omega
  have lo : 2 ≤ r := by omega
  have rt : r ≤ 16 := by omega
  have card : #(S \ C)+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have aa := (demands G h sub (by omega)).2
  have credit : k * #(S \ C) + need k l r ≤
      OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k*t := by
    rw [← card,Nat.mul_add] at aa
    unfold need
    rw [show 2*k+1-r = #D by omega]
    have fee : peelCost l ≤ peelCost #D + k * (l-#D) := by
      suffices ∀ i : ℕ, #D ≤ i → i ≤ l → peelCost i ≤ peelCost #D + k*(i-#D)
        from this l dl le_rfl
      intro i le
      induction i, le using Nat.le_induction with
      | base => simp
      | succ i hi ih =>
        intro small
        have := ih (by omega)
        rw [peelCost,show i+1-#D = i-#D+1 by omega,Nat.mul_add,mul_one]
        omega
    have kd := Nat.mul_le_mul_left k dl
    rw [Nat.mul_sub] at fee
    have cost : pairs #D ≤ k * #D := by
      unfold pairs
      have b := Nat.mul_le_mul_left #D (show #D-1 ≤ 2*k by omega)
      rw [Nat.mul_left_comm,Nat.mul_comm #D k] at b
      omega
    omega
  have full : 4*k+2 < #S → #(S.filter fun x => d G S x ≤ k) = 0 := by
    intro big
    have h0 := weakBound h ht weak
    have := attached
    by_cases z : t=1
    · have := attached z;omega
    omega
  have sd := dc.trans sub
  have dr := (card_le_card dc).trans hC.le
  obtain ⟨L,ls,pay⟩ := exterior20 hk up lo rt size (by omega) ht attached h weak hl odd hu hC sub cycle
    missing (by omega) credit
  have out : L ⊆ S \ D := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp (ls hx)
    exact mem_sdiff.mpr ⟨a,fun d => b (dc d)⟩
  obtain ⟨p,v,e⟩ := minimize (earOfDensity nc sd (by omega) out (r:=r)
    (by unfold target;omega) (by unfold target;omega) pay)
  have ep := e.eligible
  have short := OddPan.short14 e (by omega) (Or.inr ⟨hk,rt⟩) sd count cap weak full
  have len : 2*k+1-p+p = 2*k+1 := by omega
  exfalso
  apply avoid
  rw [← len]
  exact close e.toEar sd (by omega) δ (by omega) (by omega)
def charge (k l m : ℕ) :=
  (l*m + k*m + k*(l-(k+1)) - k*k) / (k+1)
def price (k l m g : ℕ) :=
  let d := min l (2*k-16)
  pairs d + peelCost l + charge k l (m-l) ≤ peelCost d + k*l + g
def certLoss (k l : ℕ) :=
  let d := min l (2*k-16)
  price k l (8*k+1) 85 ∧ price k l (8*k+1-17) 35 ∧ price k l (8*k+1-34) 0 ∧
  pairs d + peelCost l + charge k l (4*k+2-l) + k ≤ peelCost d + k*l ∧
  (l-1)*(l-1)/4 + (l-1) + charge k l (8*k+1-l) ≤ k*l
instance (k l : ℕ) : Decidable (certLoss k l) := by unfold certLoss price;infer_instance
theorem lossTable : ∀ i : Fin 3, ∀ j : Fin 14, 17+2*j.val < 2*(20+i.val) →
    certLoss (20+i.val) (17+2*j.val) := by
  decide +kernel
theorem lossCheck (hk : 20 ≤ k) (up : k ≤ 22)
    (hl : 17 ≤ l) (odd : l%2=1) (hu : l+1 ≤ 2*k) : certLoss k l := by
  have h := lossTable ⟨k-20,by omega⟩ ⟨(l-17)/2,by omega⟩
  simp only [show 20+(k-20)=k by omega,show 17+2*((l-17)/2)=l by omega] at h
  exact h (by omega)
private theorem singleton {z a m : ℕ} (hm : 2*k ≤ m) (ha : z+a ≤ m) :
    a * min k z + k*k ≤ k*m := by
  have ha' : a + min k z ≤ m := by omega
  have h := Nat.mul_le_mul_left (min k z) ha'
  have h' := Nat.mul_le_mul_right (m-(k+min k z)) (show min k z ≤ k by omega)
  have h1 := congrArg (fun t => min k z * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  have h2 := congrArg (fun t => k * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  simp only [Nat.mul_add] at h h1 h2
  rw [Nat.mul_comm a]
  rw [Nat.mul_comm k (min k z)] at h2
  omega
theorem contactCharge (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {m : ℕ} (hm : 2*k ≤ m) (um : #(S \ C) ≤ m) :
    OddGeneral.contacts G C (S \ C) ≤ shortfall G k (S \ C) + charge k l m := by
  let U := S \ C
  have a := retainedSupport G (by omega) hC sub cycle avoid k
  have c := exceptionCost G (by omega) hC sub cycle avoid (by omega : l ≤ 2*k+1)
    (b:=l) (fun x _ => (card_le_card (filter_subset ..)).trans hC.le)
  have exc := Nat.mul_le_mul_left k c
  have counts_le : counts G C U 0 + counts G C U 1 ≤ #U := by
    unfold counts
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
    · rw [Finset.disjoint_left]
      intro x p q
      have v := (mem_filter.mp p).2
      have w := (mem_filter.mp q).2
      omega
  change #U ≤ m at um
  have pay := singleton (k:=k) hm (counts_le.trans um)
  have total := Nat.mul_le_mul_left l um
  by_cases lo : OddGeneral.contacts G C U ≤ shortfall G k U
  · exact lo.trans (Nat.le_add_right _ _)
  change OddGeneral.contacts G C U ≤ shortfall G k U + charge k l m
  have bound : OddGeneral.contacts G C U - shortfall G k U ≤ charge k l m := by
    apply (Nat.le_div_iff_mul_le (show 0 < k+1 by omega)).mpr
    rw [Nat.mul_comm,Nat.mul_sub]
    have p := Nat.mul_le_mul_left (k+1) (le_of_not_ge lo)
    unfold U at *
    omega
  omega
open OddBlock
variable {H : Finset V}
theorem unattached (G : SimpleGraph V) [DecidableRel G.Adj]
    (hk : 20 ≤ k) (ku : k ≤ 22) (global : #H ≤ 8*k+1) (st : strict G k H)
    (odd : OddIn G H) (avoid : ¬Occurs G H (2*k+1)) :
    ∃ l, ∃ C ⊆ H, 17 ≤ l ∧ l%2 = 1 ∧ l+1 ≤ 2*k ∧ #C = l ∧ Occurs G C l ∧
      ¬ Occurs G H (l+2) ∧ edges G C + peelCost (min l (2*k-16)) ≤
        pairs (min l (2*k-16)) + peelCost l := by
  classical
  let P : Finset V → Prop := fun S => OddIn G S ∧ ∃ z, Piece G H S z
  have n := odd_size G odd
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #H by omega)
  have whole : P H := ⟨odd,v,Subset.refl _,hv,fun _ _ _ _ h _ => h⟩
  obtain ⟨S,hS,hm⟩ := exists_min_image (H.powerset.filter P) card
    ⟨H,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),whole⟩⟩
  obtain ⟨occ,w,pc⟩ := (mem_filter.mp hS).2
  have least : LeastPiece G H S := fun T z pt ot =>
    hm T (mem_filter.mpr ⟨mem_powerset.mpr pt.1,ot,z,pt⟩)
  have free : ¬Occurs G S (2*k+1) := by
    rintro ⟨f,fi,fm,fa⟩
    exact avoid ⟨f,fi,fun i => pc.1 (fm i),fa⟩
  have bl := transfer G st pc
  have lo := size_avoid G bl (by have := odd_size G occ;omega) (by omega) free
  have low := at_most_one G st pc
  have nc := no_cut G global (by omega) st pc least occ
  by_cases eq : S = H
  · subst S
    exact smallPan hk ku (by decide : 0 ≤ 1) lo global (by simp) (strict_block G st)
      low nc occ free
  have cap := small_piece G global st pc least eq
  obtain ⟨l,C,sub,hl,o,hu,hC,cycle,missing,dense⟩ :=
    smallPan hk ku le_rfl lo (by omega) (fun _ => cap) bl low nc occ free
  have lim := (lossCheck hk ku hl o hu).2.2.2.1
  have um : #(S \ C) ≤ 4*k+2-l := by
    have a := card_sdiff_add_card_eq_card sub
    omega
  have pay := contactCharge hl hu hC sub cycle missing (by omega) um
  have d := (demands G bl sub (by omega)).1
  rw [hC,mul_one] at d
  omega
theorem single (hk : 20 ≤ k) (ku : k ≤ 22) (size : #H ≤ 8*k+1)
    (st : strict G k H) (avoid : ¬Occurs G H (2*k+1))
    (x : V) (_hx : x ∈ H) (miss : ¬OddIn G (H.erase x)) : ¬OddIn G H := by
  intro odd
  obtain ⟨l,C,sub,hl,o,hu,hC,cycle,missing,_⟩ := unattached G hk ku size st odd avoid
  have cx : x ∈ C := by
    by_contra no
    obtain ⟨f,fi,fm,fe⟩ := cycle
    exact miss ⟨l,by omega,o,f,fi,fun i =>
      mem_erase.mpr ⟨by intro h; exact no (h ▸ fm i),sub (fm i)⟩,fe⟩
  have sm : ¬OddIn G (C.erase x) := by
    rintro ⟨j,hj,jo,f,fi,fm,fe⟩
    exact miss ⟨j,hj,jo,f,fi,fun i => erase_subset_erase _ sub (fm i),fe⟩
  have cost := mantel G sm
  rw [card_erase_of_mem cx,hC] at cost
  have cut := split_edges G (singleton_subset_iff.mpr cx)
  have one : edges G {x} = 0 := by simpa [pairs] using bound_edges G {x}
  rw [one,sdiff_singleton_eq_erase,sum_singleton] at cut
  have le : d G (C.erase x) x ≤ l-1 := by
    apply (card_le_card (filter_subset ..)).trans
    rw [card_erase_of_mem cx,hC]
  have um : #(H \ C) ≤ 8*k+1-l := by
    have a := card_sdiff_add_card_eq_card sub
    omega
  have pay := contactCharge hl hu hC sub cycle missing (by omega) um
  have d := (demands G (strict_block G st) sub (by omega)).1
  rw [hC,mul_zero] at d
  have lim := (lossCheck hk ku hl o hu).2.2.2.2
  omega
def budget (k m : ℕ) :=
  if m+34 ≤ 8*k+1 then 0 else if m+17 ≤ 8*k+1 then 35 else 120
private theorem step (hk : 20 ≤ k) (ku : k ≤ 22) (size : #S ≤ 8*k+1)
    (st : strict G k S) (avoid : ¬Occurs G S (2*k+1)) (oddS : OddIn G S) :
    ∃ R ⊆ S, #R+17 ≤ #S ∧
      edges G S + k*#R + budget k #R ≤ edges G R + k*#S + budget k #S := by
  obtain ⟨l,C,sub,hl,o,hu,hC,cycle,missing,dense⟩ := unattached G hk ku size st oddS avoid
  let U := S \ C
  let X := U.filter fun x => d G U x < k
  have xs : X ⊆ U := filter_subset ..
  let R := U \ X
  have rs : R ⊆ S := sdiff_subset.trans sdiff_subset
  have a : #U + #C = #S := card_sdiff_add_card_eq_card sub
  have b : #R + #X = #U := card_sdiff_add_card_eq_card xs
  have eq : edges G S = edges G U + edges G C + OddGeneral.contacts G C U := by
    have sw : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,sw]
    rfl
  have rem : shortfall G k U + ∑ x ∈ X, d G U x = k * #X := by
    have diff : shortfall G k U = ∑ x ∈ X, (k - d G U x) := by
      unfold shortfall X
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split <;> omega
    rw [diff,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ X, k := sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2.le
      _ = k * #X := by rw [sum_const,smul_eq_mul,mul_comm]
  have pe : edges G U ≤ edges G R + ∑ x ∈ X, d G U x := EvenCore.peel G xs
  have sep : k * #S = k * #R + k * #X + k * #C := by
    rw [← Nat.mul_add,← Nat.mul_add,b,a]
  refine ⟨R,rs,by omega,?_⟩
  obtain ⟨big,mid,small,_⟩ := lossCheck hk ku hl o hu
  have pay {m g : ℕ} (cap : #S ≤ m) (min : 2*k ≤ m-l) (e : price k l m g) :
      edges G S + k*#R ≤ edges G R + k*#S + g := by
    have ch := contactCharge hl hu hC sub cycle missing min (show #U ≤ m-l by omega)
    unfold price at e
    rw [hC] at sep
    change OddGeneral.contacts G C U ≤ shortfall G k U + charge k l (m-l) at ch
    omega
  unfold budget
  by_cases s : #S+34 ≤ 8*k+1
  · have := pay (by omega : #S ≤ 8*k+1-34) (by omega) small
    split_ifs <;> omega
  by_cases t : #S+17 ≤ 8*k+1
  · have := pay (by omega : #S ≤ 8*k+1-17) (by omega) mid
    split_ifs <;> omega
  have := pay size (by omega) big
  split_ifs <;> omega
theorem gain (hk : 20 ≤ k) (ku : k ≤ 22) (size : #H ≤ 8*k+1)
    (st : strict G k H) (avoid : ¬Occurs G H (2*k+1)) :
    ∃ B : Finset V, ¬ OddIn G B ∧ edges G H + k*#B ≤ edges G B + k*#H + budget k #H := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases odd : OddIn G H
    · obtain ⟨R,rs,sm,credit⟩ := step hk ku size st avoid odd
      obtain ⟨T,tr,tg,best⟩ := optimize G R k
      have le := card_le_card tr
      have th := tr.trans rs
      have price : budget k #T ≤ budget k #R := by unfold budget; split_ifs <;> omega
      have no : ¬ Occurs G T (2*k+1) := by
        rintro ⟨f,fi,fm,fe⟩
        exact avoid ⟨f,fi,fun i => th (fm i),fe⟩
      obtain ⟨B,b0,bp⟩ := ih T ⟨th,fun h => by have := card_le_card h;omega⟩ (by omega) tg no
      exact ⟨B,b0,by omega⟩
    exact ⟨H,odd,by omega⟩
theorem ramsey_odd20 (n : ℕ) (hn : 41 ≤ n) (odd : n%2 = 1) :
    RamseyCycle n (4*n-3) := by
  by_cases high : 47 ≤ n
  · exact OddMid.ramsey_odd23 n high odd
  intro c
  let k := n/2
  have hk : 20 ≤ k := by unfold k;omega
  have up : k ≤ 22 := by unfold k;omega
  have eq : 4*n-3 = 8*k+1 := by unfold k;omega
  by_contra no
  have avoid : ¬ HasMonoCycle c (2*k+1) := by
    rw [show 2*k+1 = n by unfold k;omega]
    exact no
  have limit (H : Finset (Vertex (4*n-3))) : #H ≤ 8*k+1 :=
    (card_le_univ _).trans (by simp [eq])
  have none (g : Color) (H : Finset (Vertex (4*n-3))) :
      ¬ Occurs (c.colourGraph g) H (2*k+1) := by
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,g,fun _ _ e => fi e,fun i => (fe i).2⟩
  apply OddSmallRound.ofGain (by omega) up eq avoid
  · intro g H st
    obtain ⟨B,b0,be⟩ := gain hk up (limit H) st (none g H)
    have pay : budget k #H ≤ 15*k-142 := by unfold budget; split_ifs <;> omega
    exact ⟨B,b0,by omega⟩
  intro g H st
  exact single hk up (limit H) st (none g H)
end Erdos556.OddPanFinish
end

-- OddSmallEar
section
namespace Erdos556.OddSmallEar
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar OddLower
open OddMid (need weakBound)
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}
def w (k r : ℕ) := 7*(k-1-target r)
def alpha (k r : ℕ) := w k r + min (w k r) (k+5)
def testAt (k l r m t : ℕ) :=
  2*l*m + 20 + 14*(k+2*(k*t)) + 4*(w k r-min (w k r) (k+5)) <
    alpha k r*m + 14*need k l r
def table (k l r : ℕ) :=
  9*target r + k < need k l r ∧
  testAt k l r 10 1 ∧ testAt k l r (8*k+1-l) 0 ∧ testAt k l r (4*k+2-l) 1
instance (k l r : ℕ) : Decidable (table k l r) := by unfold table testAt; infer_instance
set_option maxHeartbeats 5000000 in
theorem verify : ∀ i : Fin 4, ∀ j : Fin 11, ∀ s : Fin 13,
    2*(16+i.val)+1 ≤ 17+2*j.val+(s.val+2) → 17+2*j.val < 2*(16+i.val) →
    table (16+i.val) (17+2*j.val) (s.val+2) := by
  decide +kernel
theorem cert (hk : 16 ≤ k) (up : k ≤ 19) (hl : 17 ≤ l) (odd : l%2=1)
    (hu : l+1 ≤ 2*k) (lo : 2 ≤ r) (hi : r ≤ 14) (ld : 2*k+1 ≤ l+r) :
    table k l r := by
  have h := verify ⟨k-16,by omega⟩ ⟨(l-17)/2,by omega⟩ ⟨r-2,by omega⟩
  simp only [show 16+(k-16)=k by omega,show 17+2*((l-17)/2)=l by omega,
    show r-2+2=r by omega] at h
  exact h ld (by omega)
theorem interpolate {m n : ℕ} (ma : 10 ≤ m) (mn : m ≤ n)
    (a : testAt k l r 10 t) (b : testAt k l r n t) : testAt k l r m t := by
  unfold testAt at *
  by_cases h : 2*l ≤ alpha k r
  · have p := Nat.mul_le_mul_right (m-10) h
    have g := Nat.mul_le_mul_left (2*l) ma
    have j := Nat.mul_le_mul_left (alpha k r) ma
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega
  · have p := Nat.mul_le_mul_right (n-m) (show alpha k r ≤ 2*l by omega)
    have g := Nat.mul_le_mul_left (2*l) mn
    have j := Nat.mul_le_mul_left (alpha k r) mn
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega
theorem margin {m a h : ℕ} (hk : 16 ≤ k) (hi : r ≤ 14)
    (ma : 10 ≤ m) (mb : m+l ≤ 8*k+1) (ht : t ≤ 1) (att : t = 1 → m+l ≤ 4*k+2)
    (half : 2*h ≤ m+4) (eq : a+h=m) (hcert : table k l r) :
    l*m + 10 + 7*(k+2*(k*t)) + 7*a + 7*(target r*a) <
      7*(k*a) + (k+5)*h + 7*need k l r := by
  obtain ⟨_,start,top,mid⟩ := hcert
  have val : testAt k l r m t := by
    rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
    · apply interpolate ma (by omega : m ≤ 8*k+1-l) _ top
      unfold testAt at start ⊢
      rw [mul_zero]; rw [mul_one] at start; omega
    · exact interpolate ma (by have := att rfl;omega) start mid
  let s := min (w k r) (k+5)
  have p := Nat.mul_le_mul_right (2*h) (show s ≤ k+5 by unfold s;omega)
  have g := Nat.mul_le_mul_left (w k r - s) (show m ≤ 2*a+4 by omega)
  rw [Nat.mul_add,Nat.sub_mul,Nat.sub_mul] at g
  have j := Nat.mul_le_mul_right m (show s ≤ w k r by unfold s;omega)
  have q := Nat.mul_le_mul_right (2*a) (show s ≤ w k r by unfold s;omega)
  have z := congrArg (fun u => s*u) eq
  rw [Nat.mul_add] at z
  change 2*l*m+20+14*(k+2*(k*t))+4*(w k r-s) < (w k r+s)*m+14*need k l r at val
  rw [Nat.add_mul] at val
  rw [Nat.mul_left_comm,Nat.mul_left_comm (k+5)] at p
  rw [Nat.mul_left_comm,Nat.mul_left_comm s] at g
  rw [Nat.mul_left_comm,Nat.mul_left_comm (w k r)] at q
  have e : w k r + 7*target r+7 = 7*k := by unfold w target;omega
  have e' := congrArg (fun u => u*a) e
  simp only [Nat.add_mul,Nat.mul_assoc] at e'
  rw [Nat.mul_assoc 2] at val
  omega
theorem mixed (hk : 16 ≤ k) (ht : t ≤ 1) (low : 19 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ t) :
    let U := S \ C
    let H := U.filter fun x => (l+2)/3 < d G C x
    let L := U \ H
    7 * OddGeneral.contacts G C U + 7*edges G U + (k+5)*#H ≤
      7*edges G L + l*#U + 7*(k*#H + #L + k + k*t) + 10 := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  let R := retained G (d G C)
  let W := fun x => d G C x * (d R U x + 1)
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have eq (x : V) (a : 2 ≤ d G C x) : d G U x = d R U x := by
    change #(U.filter (G.Adj x)) = #(U.filter (R.Adj x))
    congr 1
    ext y
    rw [mem_filter,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have light (x : V) (hx : x ∈ L) :
      7*d G C x ≤ W x + 7 + 7*(if d G S x ≤ k then k else 0) := by
    obtain ⟨xu,out⟩ := mem_sdiff.mp hx
    have b : ¬(l+2)/3 < d G C x := fun h => out (mem_filter.mpr ⟨xu,h⟩)
    by_cases small : d G S x ≤ k
    · rw [if_pos small];omega
    rw [if_neg small]
    by_cases a : 2 ≤ d G C x
    · rw [split_d G sub] at small
      have big : 7 ≤ d R U x + 1 := by rw [← eq x a]; unfold U; omega
      have p := Nat.mul_le_mul_left (d G C x) big
      unfold W;omega
    omega
  have heavy (x : V) (hx : x ∈ H) :
      7*d G C x + 7*d G U x + (k+5) ≤ W x + 7*k + 7*(d G C x-k) +
        (if k < d G C x then 5 else 0) + (if d G S x ≤ k then 5 else 0) := by
    have a := (mem_filter.mp hx).2
    have b : 7 ≤ d G C x := by omega
    unfold W
    rw [← eq x (by omega),Nat.mul_add,mul_one]
    have base := Nat.mul_le_mul_right (d G U x) b
    by_cases hi : k < d G C x
    · rw [if_pos hi];omega
    rw [if_neg hi]
    by_cases weak : d G S x ≤ k
    · rw [if_pos weak];omega
    rw [if_neg weak]
    rw [split_d G sub x] at weak
    have p : 1 ≤ d G U x := by unfold U;omega
    have w := Nat.mul_le_mul_left (d G C x-7) p
    rw [Nat.mul_one,Nat.sub_mul] at w
    omega
  have p := sum_le_sum light
  have q := sum_le_sum heavy
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at p q
  have small : #(L.filter fun x => d G S x ≤ k) ≤ t :=
    (card_le_card (filter_subset_filter _ (ls.trans sdiff_subset))).trans weak
  have st := Nat.mul_le_mul_right k small
  rw [Nat.mul_comm t k] at st
  have budget : (∑ x ∈ L, W x) + ∑ x ∈ H, W x ≤ l*#U :=
    (sum_sdiff hs (f:=W)).le.trans (chargeAll G (by omega) hC sub cycle avoid)
  have hc : (∑ x ∈ H, (d G C x-k)) ≤ k := by
    by_cases high : ∃ x ∈ H, k < d G C x
    · obtain ⟨x,hx,h⟩ := high
      rw [sum_eq_single_of_mem x hx]
      · have b : d G C x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
        omega
      intro y hy ne
      have := pair_cap G (by omega) hC sub cycle avoid x (hs hx) y (hs hy) ne.symm
      omega
    push Not at high
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (high _ hx))]
    omega
  have rare : #(H.filter fun x => k < d G C x) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,xa⟩ := mem_filter.mp hx
    obtain ⟨b,ya⟩ := mem_filter.mp hy
    by_contra ne
    have := pair_cap G (by omega) hC sub cycle avoid x (hs a) y (hs b) ne
    omega
  have rare' : #(H.filter fun x => d G S x ≤ k) ≤ 1 :=
    (card_le_card (filter_subset_filter _ (hs.trans sdiff_subset))).trans
      (weak.trans ht)
  have pe : edges G U ≤ edges G L + ∑ x ∈ H, d G U x := EvenCore.peel G hs
  have totals : (∑ x ∈ L, d G C x) + ∑ x ∈ H, d G C x = ∑ x ∈ U, d G C x := sum_sdiff hs
  change 7 * (∑ x ∈ U, d G C x) + 7*edges G U + (k+5)*#H ≤
    7*edges G L + l*#U + 7*(k*#H + #L + k + k*t) + 10
  rw [Nat.mul_comm #H k] at q
  rw [Nat.add_mul (k) 5]
  omega
theorem exterior16 (hk : 16 ≤ k) (up : k ≤ 19) (lo : 2 ≤ r) (hi : r ≤ 14)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1)
    (ht : t ≤ 1) (att : t=1 → #S ≤ 4*k+2) (st : blockStrict G k t S)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (hl : 17 ≤ l) (odd : l%2 = 1) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (dl : 2*k+1 ≤ l+r)
    (h : k * #(S \ C) + need k l r ≤ OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k*t) :
    ∃ L ⊆ S \ C, target r * (#L-1) < edges G L := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have parts : #L + #H = #U := card_sdiff_add_card_eq_card hs
  have tc := cert hk up hl odd hu lo hi dl
  have tk := Nat.mul_le_mul_left k ht
  rw [mul_one] at tk
  by_cases small : #U ≤ 9
  · have pay := tc.1
    have le : OddGeneral.contacts G C U ≤ k * #U := by
      refine sumPair G (by omega) ?_
      intro x hx y hy ne
      exact (pair_cap G (by omega) hC sub cycle avoid x hx y hy ne).trans hu
    have q := Nat.mul_le_mul_left (target r) (show #U-1 ≤ 9 by omega)
    refine ⟨U,Subset.rfl,?_⟩
    unfold U at *
    omega
  obtain ⟨a,_,_⟩ := highs53 G hl odd hu hC sub cycle avoid weak hs
    (fun x hx => (mem_filter.mp hx).2)
  have d := mixed hk ht (by omega : 19 ≤ l) hu hC sub cycle avoid (weakBound st ht weak)
  change 7 * OddGeneral.contacts G C U + 7*edges G U + (k+5)*#H ≤
    7*edges G L + l*#U + 7*(k*#H + #L + k + k*t) + 10 at d
  have num := margin hk hi (show 10 ≤ #U by omega) (by omega : #U+l ≤ 8*k+1)
    ht (by intro e;have := att e;omega) a parts tc
  have eq := congrArg (fun u => k*u) parts
  rw [Nat.mul_add] at eq
  refine ⟨L,ls,?_⟩
  have q := Nat.mul_le_mul_left (target r) (Nat.sub_le #L 1)
  unfold U at *
  omega
theorem cutoff (hk : 16 ≤ k) (up : k ≤ 19) (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1) (attached : t=1 → #S ≤ 4*k+2)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (nc : OddBlock.NoCut G S) (avoid : ¬Occurs G S (2*k+1))
    (hl : 17 ≤ l) (odd : l%2=1) (hu : l+1 ≤ 2*k) (hC : #C=l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (missing : ¬Occurs G S (l+2)) :
    edges G C + peelCost (min l (2*k-14)) ≤ pairs (min l (2*k-14)) + peelCost l := by
  obtain ⟨D,dc,δ,price⟩ := adaptive G C
  have dl := (card_le_card dc).trans hC.le
  rw [hC] at price
  by_cases small : #D ≤ 2*k-14
  · have a := price_mono (d:=#D) (n:=min l (2*k-14)) (by omega) (by omega)
    omega
  let r := 2*k+1-#D
  have count : #D+r=2*k+1 := by unfold r;omega
  have lo : 2 ≤ r := by omega
  have hi : r ≤ 14 := by omega
  have card : #(S \ C)+l=#S := by rw [← hC];exact card_sdiff_add_card_eq_card sub
  have debt := (demands G h sub (by omega)).2
  rw [← card,Nat.mul_add] at debt
  have credit : k * #(S \ C) + need k l r ≤ OddGeneral.contacts G C (S \ C) +
      edges G (S \ C) + k*t := by
    unfold need
    rw [show 2*k+1-r=#D by omega]
    have lower := debt
    have z := Nat.mul_le_mul_left k dl
    have b : pairs #D ≤ k * #D := by
      unfold pairs
      have y := Nat.mul_le_mul_left #D (show #D-1 ≤ 2*k by omega)
      rw [Nat.mul_left_comm,Nat.mul_comm #D k] at y
      omega
    have p : peelCost l ≤ peelCost #D + k * (l-#D) := by
      suffices ∀ i : ℕ, #D ≤ i → i ≤ l → peelCost i ≤ peelCost #D + k*(i-#D)
        from this l dl le_rfl
      intro i le
      induction i, le using Nat.le_induction with
      | base => simp
      | succ i hi ih =>
        intro small
        have := ih (by omega)
        rw [peelCost,show i+1-#D = i-#D+1 by omega,Nat.mul_add,mul_one]
        omega
    rw [Nat.mul_sub] at p
    omega
  have sd := dc.trans sub
  obtain ⟨L,ls,pay⟩ := exterior16 hk up lo hi size cap ht attached h weak hl odd hu hC sub cycle
    missing (by omega) credit
  have out : L ⊆ S \ D := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp (ls hx)
    exact mem_sdiff.mpr ⟨a,fun d => b (dc d)⟩
  obtain ⟨p,v,e⟩ := minimize (earOfDensity nc sd (by omega) out (r:=r)
    (by unfold target;omega) (by unfold target;omega) pay)
  have ep := e.eligible
  have short := OddPan.short14 e hk (Or.inl hi) sd count cap weak (by
    intro wide
    have bound := weakBound h ht weak
    by_cases t1 : t = 1
    · have := attached t1;omega
    omega)
  have len : 2*k+1-p+p = 2*k+1 := by omega
  exfalso
  apply avoid
  rw [← len]
  exact close e.toEar sd (by omega) δ (by omega) (by omega)
end Erdos556.OddSmallEar
end

-- OddGain
section
namespace Erdos556.OddGain
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar OddLower
open OddAggregate (floorWithLoss)
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}
def credit (k p : ℕ) := (6*k+61-5*p)/2
def charge (k l m : ℕ) :=
  max ((l*m + k*m + k*(l-(k+1)) - (k*k + 9*k)) / (k+1)) (m+4+4*(l-1)-k)
def price (k l m g : ℕ) :=
  let d := min l (2*k-14)
  pairs d + peelCost l + charge k l (m-l) ≤ peelCost d + k*l + g
def certLoss (k l : ℕ) :=
  let d := min l (2*k-14)
  price k l (8*k+1) (98-credit k l) ∧ price k l (8*k+1-34) 0 ∧
  pairs d + peelCost l + OddPanFinish.charge k l (4*k+2-l) + k ≤ peelCost d + k*l ∧
  (l-1)*(l-1)/4 + (l-1) + charge k l (8*k+1-l) ≤ k*l + 19 ∧
  (l-1)*(l-1)/4 + (l-1) + charge k l (8*k+1-12-l) ≤ k*l ∧
  ∀ i : Fin 17, price k l (8*k+1-(17+i.val)) (credit k (17+i.val))
instance (k l : ℕ) : Decidable (certLoss k l) := by unfold certLoss price;infer_instance
set_option maxHeartbeats 2000000 in
theorem lossTable : ∀ i : Fin 4, ∀ j : Fin 11, 17+2*j.val < 2*(16+i.val) →
    certLoss (16+i.val) (17+2*j.val) := by
  decide +kernel
theorem lossCheck (hk : 16 ≤ k) (up : k ≤ 19)
    (hl : 17 ≤ l) (odd : l%2=1) (hu : l+1 ≤ 2*k) : certLoss k l := by
  have h := lossTable ⟨k-16,by omega⟩ ⟨(l-17)/2,by omega⟩
  simp only [show 16+(k-16)=k by omega,show 17+2*((l-17)/2)=l by omega] at h
  exact h (by omega)
private theorem singleton {z a m : ℕ} (hm : 2*k ≤ m) (ha : z+a ≤ m) :
    a * min k z + k*k ≤ k*m := by
  have ha' : a + min k z ≤ m := by omega
  have h := Nat.mul_le_mul_left (min k z) ha'
  have h' := Nat.mul_le_mul_right (m-(k+min k z)) (show min k z ≤ k by omega)
  have h1 := congrArg (fun t => min k z * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  have h2 := congrArg (fun t => k * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  simp only [Nat.mul_add] at h h1 h2
  rw [Nat.mul_comm a]
  rw [Nat.mul_comm k (min k z)] at h2
  omega
private theorem bill {m z s : ℕ} (hk : 16 ≤ k) (hm : 4*k ≤ m) (hs : z+s ≤ m)
    (case : z+s+9 ≤ m ∨ z+5 ≤ k) :
    s*min k z + k*k + 9*k ≤ k*m := by
  rcases case with many|few
  · have h := singleton (k:=k) (m:=m-9) (show 2*k ≤ m-9 by omega)
      (show z+s ≤ m-9 by omega)
    have l := Nat.mul_le_mul_left k (show 9 ≤ m by omega)
    rw [Nat.mul_sub] at h
    omega
  have h := singleton (k:=k-5) (m:=m) (by omega) hs
  rw [min_eq_right (by omega),Nat.sub_mul,Nat.mul_sub,Nat.sub_mul] at h
  rw [min_eq_right (by omega)]
  have l := Nat.mul_le_mul_right k (show 5 ≤ k by omega)
  have j := Nat.mul_le_mul_right m (show 5 ≤ k by omega)
  omega
theorem chooseCharge (hk : 16 ≤ k) (hl : 17 ≤ l) (odd : l%2=1)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {m : ℕ} (hm : 4*k ≤ m) (um : #(S \ C) ≤ m) :
    let U := S \ C
    counts G C U 1 * min k (counts G C U 0) + k*k + 9*k ≤ k*m ∨
      OddGeneral.contacts G C U + k ≤ m+4+4*(l-1) := by
  let U := S \ C
  let H := U.filter fun x => 2 ≤ d G C x
  let R := U \ H
  have hs : H ⊆ U := filter_subset ..
  have cr : #R+#H = #U := card_sdiff_add_card_eq_card hs
  have zr : counts G C U 0 + counts G C U 1 = #R := by
    have split : R = (U.filter fun x => d G C x = 0) ∪ (U.filter fun x => d G C x = 1) := by
      ext x
      by_cases a : x ∈ U <;> simp [R,H,a]; omega
    have sep : Disjoint (U.filter fun x => d G C x = 0) (U.filter fun x => d G C x = 1) :=
      disjoint_left.mpr fun x hx hy =>
        by have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega
    rw [split,card_union_of_disjoint sep];rfl
  change #U ≤ m at um
  by_cases c : counts G C U 0 + counts G C U 1 + 9 ≤ m ∨ counts G C U 0 +5 ≤ k
  · exact Or.inl (bill (s:=counts G C U 1) (z:=counts G C U 0) hk hm (by omega) c)
  push Not at c
  have low : OddGeneral.contacts G C R = counts G C U 1 := by
    have step (x : V) (hx : x ∈ R) : d G C x = if d G C x = 1 then 1 else 0 := by
      obtain ⟨p,n⟩ := mem_sdiff.mp hx
      have a : ¬2 ≤ d G C x := fun h => n (mem_filter.mpr ⟨p,h⟩)
      split <;> omega
    have eq : (R.filter fun x => d G C x = 1) = (U.filter fun x => d G C x = 1) := by
      ext x
      by_cases a : x ∈ U <;> simp [R,H,a]; omega
    unfold OddGeneral.contacts
    rw [sum_congr rfl step,← sum_filter,eq,sum_const,smul_eq_mul,mul_one];rfl
  have high : OddGeneral.contacts G C H ≤ #H +4*(l-1) := by
    by_cases big : 2 ≤ #H
    · have a : OddGeneral.contacts G C H ≤ ((l+1)/2) * #H := by
        apply sumPair G big
        intro x hx y hy ne
        have := pair_cap G (by omega) hC sub cycle avoid x (hs hx) y (hs hy) ne
        omega
      have b := Nat.mul_le_mul_left ((l+1)/2-1) (show #H ≤ 8 by omega)
      rw [Nat.sub_mul,one_mul] at b
      omega
    have d : OddGeneral.contacts G C H ≤ #H*l := by
      unfold OddGeneral.contacts
      exact (sum_le_sum (s:=H) (fun x _ =>
        show d G C x ≤ l from (card_le_card (filter_subset ..)).trans hC.le)).trans
        (by rw [sum_const,smul_eq_mul])
    have m := Nat.mul_le_mul_right l (show #H ≤ 1 by omega)
    rw [one_mul] at m
    omega
  have split : OddGeneral.contacts G C R + OddGeneral.contacts G C H =
      OddGeneral.contacts G C U := sum_sdiff hs
  right
  unfold U at *
  omega
theorem contactCharge (hk : 16 ≤ k) (odd : l%2=1) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {m : ℕ} (hm : 4*k ≤ m) (um : #(S \ C) ≤ m) :
    OddGeneral.contacts G C (S \ C) ≤ shortfall G k (S \ C) + charge k l m := by
  let U := S \ C
  have a := retainedSupport G (by omega) hC sub cycle avoid k
  have c := exceptionCost G (by omega) hC sub cycle avoid (by omega : l ≤ 2*k+1)
    (b:=l) (fun x _ => (card_le_card (filter_subset ..)).trans hC.le)
  have exc := Nat.mul_le_mul_left k c
  rcases chooseCharge hk hl odd hC sub cycle avoid hm um with pay|alt
  case inr =>
    unfold charge
    omega
  change #U ≤ m at um
  have total := Nat.mul_le_mul_left l um
  by_cases lo : OddGeneral.contacts G C U ≤ shortfall G k U
  · exact lo.trans (Nat.le_add_right _ _)
  change OddGeneral.contacts G C U ≤ shortfall G k U + charge k l m
  have bound : OddGeneral.contacts G C U - shortfall G k U ≤ charge k l m := by
    apply le_trans _ (le_max_left _ _)
    apply (Nat.le_div_iff_mul_le (show 0 < k+1 by omega)).mpr
    rw [Nat.mul_comm,Nat.mul_sub]
    have p := Nat.mul_le_mul_left (k+1) (le_of_not_ge lo)
    unfold U at *
    omega
  omega
open OddBlock
variable {H : Finset V}
theorem smallPan (hk : 16 ≤ k) (ku : k ≤ 19) {t : ℕ} (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1) (att : t=1 → #S ≤ 4*k+2)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (nc : NoCut G S) (occ : OddIn G S) (free : ¬Occurs G S (2*k+1)) :
    ∃ l, ∃ C ⊆ S, 17 ≤ l ∧ l%2 = 1 ∧ l+1 ≤ 2*k ∧ #C = l ∧ Occurs G C l ∧
      ¬ Occurs G S (l+2) ∧ edges G C + peelCost (min l (2*k-14)) ≤
        pairs (min l (2*k-14)) + peelCost l := by
  obtain ⟨l,hl,le,o,cy,no⟩ := OddSmall.seed16 G hk cap ht h weak occ nc free
  obtain ⟨f,fi,fm,fe⟩ := cy
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact fm _
  have hC : #C=l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  exact ⟨l,C,sub,hl,o,by omega,hC,cycle,no,
    OddSmallEar.cutoff hk ku ht size cap att h weak nc free hl o (by omega) hC sub cycle no⟩
theorem unattached (G : SimpleGraph V) [DecidableRel G.Adj]
    (hk : 16 ≤ k) (ku : k ≤ 19) (global : #H ≤ 8*k+1) (st : strict G k H)
    (odd : OddIn G H) (avoid : ¬Occurs G H (2*k+1)) :
    ∃ l, ∃ C ⊆ H, 17 ≤ l ∧ l%2 = 1 ∧ l+1 ≤ 2*k ∧ #C = l ∧ Occurs G C l ∧
      ¬ Occurs G H (l+2) ∧ edges G C + peelCost (min l (2*k-14)) ≤
        pairs (min l (2*k-14)) + peelCost l := by
  classical
  let P : Finset V → Prop := fun S => OddIn G S ∧ ∃ z, Piece G H S z
  have n := odd_size G odd
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #H by omega)
  have whole : P H := ⟨odd,v,Subset.refl _,hv,fun _ _ _ _ h _ => h⟩
  obtain ⟨S,hS,hm⟩ := exists_min_image (H.powerset.filter P) card
    ⟨H,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),whole⟩⟩
  obtain ⟨occ,w,pc⟩ := (mem_filter.mp hS).2
  have least : LeastPiece G H S := fun T z pt ot =>
    hm T (mem_filter.mpr ⟨mem_powerset.mpr pt.1,ot,z,pt⟩)
  have free : ¬Occurs G S (2*k+1) := by
    rintro ⟨f,fi,fm,fa⟩
    exact avoid ⟨f,fi,fun i => pc.1 (fm i),fa⟩
  have bl := transfer G st pc
  have lo := size_avoid G bl (by have := odd_size G occ;omega) (by omega) free
  have low := at_most_one G st pc
  have nc := no_cut G global (by omega) st pc least occ
  by_cases eq : S = H
  · subst S
    exact smallPan hk ku (by decide : 0 ≤ 1) lo global (by simp) (strict_block G st)
      low nc occ free
  have cap := small_piece G global st pc least eq
  obtain ⟨l,C,sub,hl,o,hu,hC,cycle,missing,dense⟩ :=
    smallPan hk ku le_rfl lo (by omega) (fun _ => cap) bl low nc occ free
  have lim := (lossCheck hk ku hl o hu).2.2.1
  have um : #(S \ C) ≤ 4*k+2-l := by
    have a := card_sdiff_add_card_eq_card sub
    omega
  have pay := OddPanFinish.contactCharge hl hu hC sub cycle missing (by omega) um
  have d := (demands G bl sub (by omega)).1
  rw [hC,mul_one] at d
  omega
def budget (k m : ℕ) :=
  if m+34 ≤ 8*k+1 then 0 else if m+17 ≤ 8*k+1 then credit k (8*k+1-m) else 98
private theorem monotone {m n : ℕ} (hk : 16 ≤ k) (ku : k ≤ 19) (le : m ≤ n) :
    budget k m ≤ budget k n := by
  unfold budget credit
  split_ifs <;> omega
private theorem step (hk : 16 ≤ k) (ku : k ≤ 19) (size : #S ≤ 8*k+1)
    (st : strict G k S) (avoid : ¬Occurs G S (2*k+1)) (oddS : OddIn G S) :
    ∃ R ⊆ S, #R+17 ≤ #S ∧
      edges G S + k*#R + budget k #R ≤ edges G R + k*#S + budget k #S := by
  obtain ⟨l,C,sub,hl,o,hu,hC,cycle,missing,dense⟩ := unattached G hk ku size st oddS avoid
  let U := S \ C
  let X := U.filter fun x => d G U x < k
  have xs : X ⊆ U := filter_subset ..
  let R := U \ X
  have rs : R ⊆ S := sdiff_subset.trans sdiff_subset
  have a : #U + #C = #S := card_sdiff_add_card_eq_card sub
  have b : #R + #X = #U := card_sdiff_add_card_eq_card xs
  have eq : edges G S = edges G U + edges G C + OddGeneral.contacts G C U := by
    have sw : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,sw]
    rfl
  have rem : shortfall G k U + ∑ x ∈ X, d G U x = k * #X := by
    have diff : shortfall G k U = ∑ x ∈ X, (k - d G U x) := by
      unfold shortfall X
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split <;> omega
    rw [diff,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ X, k := sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2.le
      _ = k * #X := by rw [sum_const,smul_eq_mul,mul_comm]
  have pe : edges G U ≤ edges G R + ∑ x ∈ X, d G U x := EvenCore.peel G xs
  have sep : k * #S = k * #R + k * #X + k * #C := by
    rw [← Nat.mul_add,← Nat.mul_add,b,a]
  refine ⟨R,rs,by omega,?_⟩
  obtain ⟨big,small,_,_,_,mid⟩ := lossCheck hk ku hl o hu
  have pay {m g : ℕ} (cap : #S ≤ m) (min : 4*k ≤ m-l) (e : price k l m g) :
      edges G S + k*#R ≤ edges G R + k*#S + g := by
    have ch := contactCharge hk o hl hu hC sub cycle missing min (show #U ≤ m-l by omega)
    unfold price at e
    rw [hC] at sep
    change OddGeneral.contacts G C U ≤ shortfall G k U + charge k l (m-l) at ch
    omega
  by_cases deep : #S+34 ≤ 8*k+1
  · have := pay (by omega : #S ≤ 8*k+1-34) (by omega) small
    unfold budget
    split_ifs <;> omega
  by_cases thin : #S+17 ≤ 8*k+1
  · let j := 8*k+1-#S
    have lim : 17 ≤ j ∧ j < 34 := by unfold j;omega
    have v := mid ⟨j-17,by omega⟩
    simp only [show 17+(j-17)=j by omega] at v
    have := pay (by unfold j;omega : #S ≤ 8*k+1-j) (by omega) v
    unfold budget credit j at *
    split_ifs <;> omega
  have top := pay size (by omega) big
  have rel : #R+l ≤ #S := by omega
  unfold budget credit at *
  split_ifs <;> omega
theorem gain (hk : 16 ≤ k) (ku : k ≤ 19) (size : #H ≤ 8*k+1)
    (st : strict G k H) (avoid : ¬Occurs G H (2*k+1)) :
    ∃ B : Finset V, ¬ OddIn G B ∧ edges G H + k*#B ≤ edges G B + k*#H + budget k #H := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases odd : OddIn G H
    · obtain ⟨R,rs,sm,credit⟩ := step hk ku size st avoid odd
      obtain ⟨T,tr,tg,best⟩ := optimize G R k
      have le := card_le_card tr
      have th := tr.trans rs
      have price : budget k #T ≤ budget k #R := monotone hk ku le
      have no : ¬ Occurs G T (2*k+1) := by
        rintro ⟨f,fi,fm,fe⟩
        exact avoid ⟨f,fi,fun i => th (fm i),fe⟩
      obtain ⟨B,b0,bp⟩ := ih T ⟨th,fun h => by have := card_le_card h;omega⟩ (by omega) tg no
      exact ⟨B,b0,by omega⟩
    exact ⟨H,odd,by omega⟩
theorem singletonPrice {B : Finset V} (hk : 16 ≤ k) (ku : k ≤ 19)
    (free : ¬OddIn G B) (st : strict G k B)
    (best : ∀ R, ¬OddIn G R → edges G R + k * #B ≤ edges G B + k * #R)
    (x : V) (out : x ∉ B) (size : #(insert x B) ≤ 8*k+1)
    (avoid : ¬Occurs G (insert x B) (2*k+1)) :
    d G B x ≤ k + (if #(insert x B)+12 ≤ 8*k+1 then 0 else 19) := by
  by_cases big : k < d G B x
  case neg => omega
  let H := insert x B
  have hx : x ∈ H := mem_insert_self x B
  have hb : H.erase x = B := erase_insert out
  have card : #H = #B + 1 := card_insert_of_notMem out
  have edge : edges G H = edges G B + d G B x := by
    have p := split_edges G (singleton_subset_iff.mpr hx)
    have one : edges G {x} = 0 := by simpa [pairs] using bound_edges G {x}
    rwa [sdiff_singleton_eq_erase,hb,one,add_zero,sum_singleton] at p
  have odd : OddIn G H := by
    by_contra no
    have := best H no
    rw [card,Nat.mul_add,Nat.mul_one] at this
    omega
  have strictH := OddSmallRound.strictInsert G st x out big
  obtain ⟨l,C,sub,hl,o,hu,hC,cy,missing,_⟩ :=
    unattached G hk ku (H:=H) size strictH odd avoid
  have miss : ¬OddIn G (H.erase x) := by rwa [hb]
  have cx : x ∈ C := by
    by_contra no
    obtain ⟨f,fi,fm,fe⟩ := cy
    exact miss ⟨l,by omega,o,f,fi,fun i =>
      mem_erase.mpr ⟨by intro h; exact no (h ▸ fm i),sub (fm i)⟩,fe⟩
  have sm : ¬OddIn G (C.erase x) := by
    rintro ⟨j,hj,jo,f,fi,fm,fe⟩
    exact miss ⟨j,hj,jo,f,fi,fun i => erase_subset_erase _ sub (fm i),fe⟩
  have cost := mantel G sm
  rw [card_erase_of_mem cx,hC] at cost
  have cut := split_edges G (singleton_subset_iff.mpr cx)
  have one : edges G {x} = 0 := by simpa [pairs] using bound_edges G {x}
  rw [one,sdiff_singleton_eq_erase,sum_singleton] at cut
  have le : d G (C.erase x) x ≤ l-1 := by
    apply (card_le_card (filter_subset ..)).trans
    rw [card_erase_of_mem cx,hC]
  let U := H \ C
  let X := U.filter fun x => d G U x < k
  have xs : X ⊆ U := filter_subset ..
  let R := U \ X
  have rb : R ⊆ B := by
    intro y hy
    have m := mem_sdiff.mp (mem_sdiff.mp hy).1
    rw [← hb]
    exact mem_erase.mpr ⟨fun e => m.2 (e.symm ▸ cx),m.1⟩
  have rf : ¬OddIn G R := by
    rintro ⟨j,hj,jo,f,fi,fm,fe⟩
    exact free ⟨j,hj,jo,f,fi,fun i => rb (fm i),fe⟩
  have a : #U + #C = #H := card_sdiff_add_card_eq_card sub
  have b : #R + #X = #U := card_sdiff_add_card_eq_card xs
  have eq : edges G H = edges G U + edges G C + OddGeneral.contacts G C U := by
    have sw : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,sw]
    rfl
  have rem : shortfall G k U + ∑ x ∈ X, d G U x = k * #X := by
    have diff : shortfall G k U = ∑ x ∈ X, (k - d G U x) := by
      unfold shortfall X
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split <;> omega
    rw [diff,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ X, k := sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2.le
      _ = k * #X := by rw [sum_const,smul_eq_mul,mul_comm]
  have pe : edges G U ≤ edges G R + ∑ x ∈ X, d G U x := EvenCore.peel G xs
  have sep : k * #B + k = k * #R + k * #X + k*l := by
    rw [← Nat.mul_add,← Nat.mul_add,b,← hC,a,card,Nat.mul_add,
      Nat.mul_one]
  have v := best R rf
  obtain ⟨_,_,_,full,small,_⟩ := lossCheck hk ku hl o hu
  change #H ≤ 8*k+1 at size
  change d G B x ≤ k + (if #H+12 ≤ 8*k+1 then 0 else 19)
  split
  · have pay := contactCharge hk o hl hu hC sub cy missing (m:=8*k+1-12-l) (by omega)
      (show #U ≤ 8*k+1-12-l by omega)
    unfold U at *
    omega
  · have pay := contactCharge hk o hl hu hC sub cy missing (m:=8*k+1-l) (by omega)
      (show #U ≤ 8*k+1-l by omega)
    unfold U at *
    omega
theorem ramsey_odd16 (n : ℕ) (hn : 33 ≤ n) (odd : n%2 = 1) :
    RamseyCycle n (4*n-3) := by
  by_cases high : 41 ≤ n
  · exact OddPanFinish.ramsey_odd20 n high odd
  intro c
  let k := n/2
  have hk : 16 ≤ k := by unfold k;omega
  have up : k ≤ 19 := by unfold k;omega
  have eq : 4*n-3 = 8*k+1 := by unfold k;omega
  by_contra no
  have avoid : ¬ HasMonoCycle c (2*k+1) := by
    rw [show 2*k+1 = n by unfold k;omega]
    exact no
  have limit (H : Finset (Vertex (4*n-3))) : #H ≤ 8*k+1 :=
    (card_le_univ _).trans (by simp [eq])
  have none (g : Color) (H : Finset (Vertex (4*n-3))) :
      ¬ Occurs (c.colourGraph g) H (2*k+1) := by
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,g,fun _ _ e => fi e,fun i => (fe i).2⟩
  apply OddSmallRound.finish hk (by omega) eq avoid
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,best⟩ := OddSmallRound.bestBip G k
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd _ free
  refine ⟨B,s,col,?_,order,?_⟩
  · have first := floorWithLoss (σ:=19) (by omega) eq avoid g B s col (by
      intro x out
      have a := singletonPrice hk up free st best x out (limit _) (none g _)
      unfold G at a
      split at a <;> omega)
    have len : #(univ \ B) + #B = 8*k+1 :=
      (card_sdiff_add_card_eq_card (subset_univ _)).trans (by simp [eq])
    apply floorWithLoss (σ:=0) (by omega) eq avoid g B s col
    intro x out
    have a := singletonPrice hk up free st best x out (limit _) (none g _)
    rw [card_insert_of_notMem out, if_pos (by omega)] at a
    exact a
  · obtain ⟨H,_,hs,opt⟩ := optimize G univ k
    obtain ⟨A,af,lo⟩ := gain hk up (limit H) hs (none g H)
    have a := best A af
    have t := congrArg (fun u => k*u) (card_sdiff_add_card_eq_card (subset_univ B))
    rw [Nat.mul_add] at t
    have lim : budget k #H ≤ 15*k-142 := by unfold budget credit;split_ifs <;> omega
    unfold G at *
    omega
end Erdos556.OddGain
end
end

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R3_H4_R1_H4_R1.H3 := by
  intro law
  letI : Fact OMA.R_Erdos556_erdos_556_R3_H4_R1.H1 := ⟨law⟩
  intro n hn odd c sy
  obtain ⟨f,r,i,e⟩ := Erdos556.OddGain.ramsey_odd16 n hn odd ⟨c,sy⟩
  exact ⟨f,r,fun {_ _} h => i _ _ h,e⟩
