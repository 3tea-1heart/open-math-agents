import OMAReductions.R_wp_apex_graph_R2
import Mathlib

-- Credit: @yi908478-oss
-- Source: https://doi.org/10.1007/BF01350657
-- Source: https://pi.math.cornell.edu/~eranevo/homepage/minor12.pdf
/-!
Mader's extremal bound for the K6 minor, H1 of the reduction by @kkvirani.
See W. Mader, Homomorphiesätze für Graphen (1968). For related neighborhood
and clique separator arguments see E. Nevo, On embeddability and stresses
of graphs, Theorem 3.1 and Proposition 3.3. We prove the bound directly.

Work with disjoint connected sets in the original graph. An edge contraction
just replaces two sets by their union. In a smallest counterexample each edge
has four common neighbors. A vertex of minimum degree has five to seven
neighbors. A constructive lemma on this small neighborhood exhibits a K5
minor whenever it contains an edge with two endpoints of degree at least
five within the neighborhood. A component outside the closed neighborhood
therefore has clique boundary, since it can be merged into one boundary
vertex to add any missing boundary edge. The two smaller systems give the
bound by adding their degree sums and subtracting the common clique.
-/

open SimpleGraph Finset
open scoped Classical

namespace Mader

variable {V : Type} (J : SimpleGraph V)

noncomputable def near (S : Finset V) (x : V) : Finset V := S.filter (J.Adj x)

noncomputable def mass (S : Finset V) : ℕ := ∑ x ∈ S, #(near J S x)

@[simp] theorem mem_near {S : Finset V} {x y : V} :
    y ∈ near J S x ↔ y ∈ S ∧ J.Adj x y := Finset.mem_filter

theorem near_sub (S : Finset V) (x : V) : near J S x ⊆ S :=
  Finset.filter_subset _ _

theorem near_mono {S T : Finset V} (h : S ⊆ T) (x : V) : near J S x ⊆ near J T x := by
  intro y hy
  obtain ⟨hs, he⟩ := (mem_near J).mp hy
  exact (mem_near J).mpr ⟨h hs, he⟩

theorem near_insert (S : Finset V) (x y : V) :
    near J (insert x S) y = if J.Adj y x then insert x (near J S y) else near J S y := by
  simp only [near, Finset.filter_insert]

theorem near_self (S : Finset V) (x : V) :
    near J (insert x S) x = near J S x := by simp [near_insert]

theorem mass_insert {S : Finset V} {x : V} (hx : x ∉ S) :
    mass J (insert x S) = mass J S + 2 * #(near J S x) := by
  have he : ∀ y ∈ S, #(near J (insert x S) y) =
      #(near J S y) + if J.Adj x y then 1 else 0 := by
    intro y _
    have hm : x ∉ near J S y := fun h => hx (near_sub J S y h)
    rw [near_insert, adj_comm]
    split <;> simp_all only [card_insert_of_notMem, Nat.add_zero, not_false_eq_true]
  unfold mass
  rw [Finset.sum_insert hx, near_self, Finset.sum_congr rfl he, Finset.sum_add_distrib,
    Finset.sum_boole]
  unfold near
  simp only [Nat.cast_id]
  exact (show ∀ n k : ℕ, n + (k + n) = k + 2 * n from fun n k => by omega)
    #(S.filter (J.Adj x)) (∑ y ∈ S, #(S.filter (J.Adj y)))

theorem near_erase (S : Finset V) (x : V) : near J (S.erase x) x = near J S x := by
  ext y
  simp only [mem_near, mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩

theorem mass_erase {S : Finset V} {x : V} (hx : x ∈ S) :
    mass J S = mass J (S.erase x) + 2 * #(near J S x) := by
  simpa only [insert_erase hx, near_erase] using
    (mass_insert J (S := S.erase x) (x := x) (notMem_erase _ _))


theorem mass_complete (S : Finset V) (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → J.Adj x y) :
    mass J S = #S * (#S - 1) := by
  have hn : ∀ x ∈ S, #(near J S x) = #S - 1 := by
    intro x hx
    have ht : near J S x = S.erase x := by
      ext y
      simp only [mem_near, mem_erase]
      exact ⟨fun h' => ⟨h'.2.ne.symm,h'.1⟩, fun h' => ⟨h'.2,h x hx y h'.2 h'.1.symm⟩⟩
    rw [ht, card_erase_of_mem hx]
  simp only [mass, Finset.sum_congr (rfl : S = S) hn, Finset.sum_const, smul_eq_mul]

theorem mass_at_most (S : Finset V) :
    mass J S ≤ #S * (#S - 1) := by
  have hn : ∀ x ∈ S, #(near J S x) ≤ #S - 1 := by
    intro x hx
    rw [← near_erase, ← card_erase_of_mem hx]
    exact card_le_card (near_sub J _ _)
  simpa only [mass, Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hn

theorem mass_lower {S : Finset V} {k : ℕ} (h : ∀ x ∈ S, k ≤ #(near J S x)) :
    #S * k ≤ mass J S := by
  simpa only [mass, Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum h

theorem mass_cut (A B : Finset V)
    (h : ∀ x ∈ A, x ∉ B → ∀ y ∈ B, y ∉ A → ¬ J.Adj x y) :
    mass J (A ∪ B) + mass J (A ∩ B) = mass J A + mass J B := by
  let f := fun (T : Finset V) (x : V) => if x ∈ T then #(near J T x) else 0
  have val (T : Finset V) (ht : T ⊆ A ∪ B) : mass J T = ∑ x ∈ A ∪ B, f T x := by
    have e : ((A ∪ B).filter fun x => x ∈ T) = T := by
      ext x
      exact mem_filter.trans ⟨And.right,fun p => ⟨ht p,p⟩⟩
    unfold f
    rw [← Finset.sum_filter, e]
    rfl
  rw [val _ (Subset.refl _), val _ (by intro x hx; exact mem_union_left _ (mem_inter.mp hx).1),
    val _ subset_union_left, val _ subset_union_right, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases ha : x ∈ A
  · by_cases hb : x ∈ B
    · simp only [f, hx, ha, hb, mem_inter, and_self, if_true]
      unfold near
      have he : (A ∩ B).filter (J.Adj x) = A.filter (J.Adj x) ∩ B.filter (J.Adj x) := by
        ext y
        simp only [mem_filter, mem_inter]
        tauto
      rw [filter_union, he, card_union_add_card_inter]
    · have eq : near J (A ∪ B) x = near J A x := by
        refine Subset.antisymm ?_ (near_mono J subset_union_left x)
        intro y hy
        obtain ⟨hum,hadj⟩ := (mem_near J).mp hy
        refine (mem_near J).mpr ⟨?_,hadj⟩
        rcases mem_union.mp hum with hy|hy
        · exact hy
        · exact Classical.byContradiction fun hn => h x ha hb y hy hn hadj
      simp [f, ha, hb, eq]
  · have hb := (mem_union.mp hx).resolve_left ha
    have eq : near J (A ∪ B) x = near J B x := by
      refine Subset.antisymm ?_ (near_mono J subset_union_right x)
      intro y hy
      obtain ⟨hum,hadj⟩ := (mem_near J).mp hy
      refine (mem_near J).mpr ⟨?_,hadj⟩
      rcases mem_union.mp hum with hy|hy
      · exact Classical.byContradiction fun hn => h y hy hn x hb ha hadj.symm
      · exact hy
    simp [f, ha, hb, eq]

end Mader

open SimpleGraph Finset
open scoped Classical

namespace Mader

variable {W : Type} (G : SimpleGraph W)

def link (X Y : Set W) : Prop := ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y

theorem link_symm {X Y : Set W} (h : link G X Y) : link G Y X := by
  obtain ⟨x,hx,y,hy,hxy⟩ := h
  exact ⟨y,hy,x,hx,hxy.symm⟩

def blocks : SimpleGraph (Set W) where
  Adj X Y := Disjoint X Y ∧ link G X Y
  symm := ⟨fun _ _ h => ⟨h.1.symm,link_symm G h.2⟩⟩
  loopless := by
    constructor
    intro X h
    obtain ⟨x,hx,_,_,_⟩ := h.2
    exact Set.disjoint_left.mp h.1 hx hx

def packed (S : Finset (Set W)) : Prop :=
  (∀ X ∈ S, (G.induce X).Connected) ∧
  ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → Disjoint X Y

variable {G} {S T : Finset (Set W)}

theorem packed.restrict (h : packed G S) (ht : T ⊆ S) : packed G T :=
  ⟨fun X hX => h.1 X (ht hX), fun X hX Y hY hne => h.2 X (ht hX) Y (ht hY) hne⟩

theorem has_point {X : Set W} (h : (G.induce X).Connected) : X.Nonempty := by
  obtain ⟨x⟩ := h.nonempty
  exact ⟨x,x.property⟩

theorem fuse {X Y : Set W} (hx : (G.induce X).Connected) (hy : (G.induce Y).Connected)
    (h : link G X Y) : (G.induce (X ∪ Y)).Connected := by
  obtain ⟨x,hx',y,hy',he⟩ := h
  exact connected_induce_union hx.preconnected hy.preconnected hx' hy' he

theorem packed.add (h : packed G S) {X : Set W} (hc : (G.induce X).Connected)
    (hd : ∀ Y ∈ S, Disjoint X Y) : packed G (insert X S) := by
  constructor
  · intro Y hY
    rcases mem_insert.mp hY with rfl|hY
    · exact hc
    · exact h.1 Y hY
  · intro Y hY Z hZ hne
    rcases mem_insert.mp hY with ey|hy <;> rcases mem_insert.mp hZ with ez|hz
    · exact (hne (ey.trans ez.symm)).elim
    · rw [ey]; exact hd _ hz
    · rw [ez]; exact (hd _ hy).symm
    · exact h.2 _ hy _ hz hne

theorem fresh {X : Set W} (hx : X.Nonempty) (hd : ∀ Y ∈ S, Disjoint X Y) : X ∉ S := by
  intro p
  obtain ⟨x,hx⟩ := hx
  exact Set.disjoint_left.mp (hd _ p) hx hx

def pile (S : Finset (Set W)) : Set W := {x | ∃ X ∈ S, x ∈ X}

theorem pile_insert (X : Set W) (T : Finset (Set W)) : pile (insert X T) = X ∪ pile T := by
  ext x
  simp [pile, or_and_right, exists_or]

theorem pile_mono {X : Set W} (hX : X ∈ S) : X ⊆ pile S := fun _ hx => ⟨X,hX,hx⟩

theorem pile_away (p : packed G S) (ht : T ⊆ S) {X : Set W}
    (hx : X ∈ S) (hn : X ∉ T) : Disjoint (pile T) X := by
  apply Set.disjoint_left.mpr
  rintro x ⟨Y,hY,h⟩ hx'
  exact Set.disjoint_left.mp (p.2 Y (ht hY) X hx (by rintro rfl; contradiction)) h hx'

theorem link_mono {X Y X' Y' : Set W} (a : X ⊆ X') (b : Y ⊆ Y')
    (e : link G X Y) : link G X' Y' := by
  obtain ⟨u,hu,v,hv,h⟩ := e
  exact ⟨u,a hu,v,b hv,h⟩


end Mader

open SimpleGraph Finset
open scoped Classical
namespace Mader

variable {W : Type} {G : SimpleGraph W} {S T : Finset (Set W)} {X Y : Set W}

theorem near_fuse (hs : packed G S) (hx : X ∈ S) (hy : Y ∈ S)
    (ht : T ⊆ S) (nx : X ∉ T) (ny : Y ∉ T) :
    near (blocks G) T (X ∪ Y) = near (blocks G) T X ∪ near (blocks G) T Y := by
  ext Z
  simp only [mem_union, mem_near]
  have dis (hz : Z ∈ T) : Disjoint X Z ∧ Disjoint Y Z :=
    ⟨hs.2 _ hx _ (ht hz) (by rintro rfl; contradiction),
     hs.2 _ hy _ (ht hz) (by rintro rfl; contradiction)⟩
  constructor
  · rintro ⟨hz,_,u,hu,v,hv,e⟩
    rcases hu with hu|hu
    · exact Or.inl ⟨hz,(dis hz).1,u,hu,v,hv,e⟩
    · exact Or.inr ⟨hz,(dis hz).2,u,hu,v,hv,e⟩
  · rintro (⟨hz,e⟩|⟨hz,e⟩)
    · exact ⟨hz,Set.disjoint_union_left.mpr (dis hz),
        link_mono Set.subset_union_left Set.Subset.rfl e.2⟩
    · exact ⟨hz,Set.disjoint_union_left.mpr (dis hz),
        link_mono Set.subset_union_right Set.Subset.rfl e.2⟩

theorem shared_four (hs : packed G S) (size : 6 ≤ #S)
    (bad : 8 * #S < mass (blocks G) S + 20)
    (ind : ∀ R, #R < #S → 5 ≤ #R → packed G R → mass (blocks G) R + 20 ≤ 8 * #R)
    (hx : X ∈ S) (hy : Y ∈ S) (e : (blocks G).Adj X Y) :
    4 ≤ #(near (blocks G) (near (blocks G) S X) Y) := by
  let T := (S.erase X).erase Y
  have ht : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have nx : X ∉ T := fun h => notMem_erase _ _ (mem_erase.mp h).2
  have ny : Y ∉ T := notMem_erase _ _
  have yx : Y ∈ S.erase X := mem_erase.mpr ⟨e.ne.symm,hy⟩
  have ct : #T + 2 = #S := by
    have := card_erase_add_one yx
    have := card_erase_add_one hx
    unfold T
    omega
  have away (Z) (hz : Z ∈ T) : Disjoint (X ∪ Y) Z := by
    rw [Set.disjoint_union_left]
    exact ⟨hs.2 _ hx _ (ht hz) (by rintro rfl; contradiction),
      hs.2 _ hy _ (ht hz) (by rintro rfl; contradiction)⟩
  have ready := fuse (hs.1 X hx) (hs.1 Y hy) e.2
  have ft := fresh (has_point ready) away
  have cm := card_insert_of_notMem ft
  have b := ind (insert (X ∪ Y) T) (by omega) (by omega) ((hs.restrict ht).add ready away)
  erw [mass_insert (blocks G) ft,near_fuse hs hx hy ht nx ny,cm] at b
  have a : mass (blocks G) S =
      mass (blocks G) T + 2 * #(near (blocks G) T Y) + 2 * (#(near (blocks G) T X) + 1) := by
    have nt : Y ∉ near (blocks G) T X := fun h => ny (near_sub _ _ _ h)
    have he := mass_insert (blocks G) (S := insert Y T) (x := X)
      (by simp only [mem_insert]; exact not_or.mpr ⟨e.ne,nx⟩)
    erw [near_insert, if_pos e, card_insert_of_notMem nt, mass_insert (blocks G) ny] at he
    have hs' : insert X (insert Y T) = S := by
      unfold T
      rw [insert_erase yx, insert_erase hx]
    erw [hs'] at he
    exact he
  have sub : near (blocks G) T X ∩ near (blocks G) T Y ⊆
      near (blocks G) (near (blocks G) S X) Y := by
    intro Z hz
    obtain ⟨hu,hv⟩ := mem_inter.mp hz
    exact (mem_near _).mpr ⟨near_mono _ ht _ hu,((mem_near _).mp hv).2⟩
  have := card_le_card sub
  have := card_union_add_card_inter (near (blocks G) T X) (near (blocks G) T Y)
  omega

end Mader

namespace Mader
open scoped Classical

namespace TinyFive

variable {V : Type} {J : SimpleGraph V} {R : Finset V} {u v a b c x y : V}

/- A local model will only need singleton and two-vertex cliques. -/
private def Model (J : SimpleGraph V) : Prop :=
  ∃ B : Fin 5 → Set V, (∀ i, (B i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, ∀ s ∈ B i, ∀ t ∈ B i, s ≠ t → J.Adj s t) ∧
    (∀ i j, i ≠ j → ∃ s ∈ B i, ∃ t ∈ B j, J.Adj s t)

private def Nice (J : SimpleGraph V) (A : Set V) : Prop :=
  A.Nonempty ∧ ∀ s ∈ A, ∀ t ∈ A, s ≠ t → J.Adj s t

private def Link (J : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ∃ s ∈ A, ∃ t ∈ B, J.Adj s t

private structure Block (J : SimpleGraph V) (u v : V) (A : Set V) : Prop where
  nice : Nice J A
  left : Link J {u} A
  right : Link J {v} A

private lemma flipLink {A B : Set V} (h : Link J A B) : Link J B A := by
  obtain ⟨d, s, hs, t, ht, e⟩ := h
  exact ⟨d.symm, t, ht, s, hs, e.symm⟩

private lemma single (J : SimpleGraph V) (a : V) : Nice J {a} := by
  refine ⟨⟨a, rfl⟩, ?_⟩
  intro s hs t ht ne
  exact (ne ((Set.mem_singleton_iff.mp hs).trans (Set.mem_singleton_iff.mp ht).symm)).elim

private lemma link11 (ab : J.Adj a b) : Link J {a} {b} :=
  ⟨Set.disjoint_singleton_left.mpr (fun h => ab.ne (Set.mem_singleton_iff.mp h)), a, rfl, b, rfl, ab⟩

private lemma link12 (ca : c ≠ a) (cx : c ≠ x) (k : J.Adj c a ∨ J.Adj c x) :
    Link J {c} {a, x} := by
  refine ⟨Set.disjoint_singleton_left.mpr (by simp [ca, cx]), c, rfl, ?_⟩
  rcases k with h | h
  · exact ⟨a, by simp, h⟩
  · exact ⟨x, by simp, h⟩

private lemma link22 (ab : a ≠ b) (ay : a ≠ y) (xb : x ≠ b) (xy : x ≠ y)
    (k : J.Adj x b ∨ J.Adj x y) : Link J {a, x} {b, y} := by
  refine ⟨Set.disjoint_left.mpr ?_, x, by simp, ?_⟩
  · intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · simp [ab, ay]
    · simp [xb, xy]
  · rcases k with h | h
    · exact ⟨b, by simp, h⟩
    · exact ⟨y, by simp, h⟩

private lemma assemble {P Q Z : Set V} (uv : J.Adj u v)
    (p : Block J u v P) (q : Block J u v Q) (z : Block J u v Z)
    (pq : Link J P Q) (pz : Link J P Z) (qz : Link J Q Z) : Model J := by
  let B : Fin 5 → Set V := ![{u}, {v}, P, Q, Z]
  have n : ∀ i, Nice J (B i) := by
    intro i
    fin_cases i
    · exact single J u
    · exact single J v
    · exact p.nice
    · exact q.nice
    · exact z.nice
  have e : ∀ i j, i ≠ j → Link J (B i) (B j) := by
    intro i j ne
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact link11 uv
    · exact p.left
    · exact q.left
    · exact z.left
    · exact flipLink (link11 uv)
    · exact (ne rfl).elim
    · exact p.right
    · exact q.right
    · exact z.right
    · exact flipLink (p.left)
    · exact flipLink (p.right)
    · exact (ne rfl).elim
    · exact pq
    · exact pz
    · exact flipLink (q.left)
    · exact flipLink (q.right)
    · exact flipLink (pq)
    · exact (ne rfl).elim
    · exact qz
    · exact flipLink (z.left)
    · exact flipLink (z.right)
    · exact flipLink (pz)
    · exact flipLink (qz)
    · exact (ne rfl).elim
  exact ⟨B, fun i => (n i).1, fun i j h => (e i j h).1,
    fun i => (n i).2, fun i j h => (e i j h).2⟩

/- Erasing one vertex loses at most one neighbour and loses none if it is a nonedge. -/
private lemma lose (J : SimpleGraph V) (R : Finset V) (x c : V) :
    (R.filter (J.Adj x)).card ≤ ((R.erase c).filter (J.Adj x)).card + 1 := by
  have h : R.filter (J.Adj x) ⊆ insert c ((R.erase c).filter (J.Adj x)) := by
    intro t ht
    obtain ⟨hr, he⟩ := Finset.mem_filter.mp ht
    by_cases e : t = c
    · exact Finset.mem_insert.mpr (.inl e)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨e, hr⟩, he⟩))
  exact (Finset.card_le_card h).trans (Finset.card_insert_le _ _)

private lemma keep (R : Finset V) (h : ¬J.Adj x c) :
    (R.filter (J.Adj x)).card ≤ ((R.erase c).filter (J.Adj x)).card := by
  apply Finset.card_le_card
  intro t ht
  obtain ⟨hr, he⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun e => h (e ▸ he), hr⟩, he⟩

/- A vertex missing at most one member of R sees at least one vertex in any given pair. -/
private lemma touch (d : R.card ≤ (R.filter (J.Adj x)).card + 1)
    (ha : a ∈ R) (hb : b ∈ R) (ab : a ≠ b) : J.Adj x a ∨ J.Adj x b := by
  by_contra h
  have bm : b ∈ R.erase a := Finset.mem_erase.mpr ⟨ab.symm, hb⟩
  have pos := Finset.card_pos.mpr (show (R.erase a).Nonempty from ⟨b, bm⟩)
  have ss : R.filter (J.Adj x) ⊆ (R.erase a).erase b := by
    intro t ht
    obtain ⟨hr, he⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_erase.mpr ⟨fun e => h (.inr (e ▸ he)),
      Finset.mem_erase.mpr ⟨fun e => h (.inl (e ▸ he)), hr⟩⟩
  have ub := Finset.card_le_card ss
  rw [Finset.card_erase_of_mem bm, Finset.card_erase_of_mem ha] at ub
  rw [Finset.card_erase_of_mem ha] at pos
  omega

private lemma meets (sz : R.card ≤ 4) (hx : x ∈ R)
    (d : 2 ≤ (R.filter (J.Adj x)).card)
    (ha : a ∈ R) (hb : b ∈ R) (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) :
    J.Adj x a ∨ J.Adj x b := by
  have ke := keep R (show ¬J.Adj x x from fun e => e.ne rfl)
  have sc := Finset.card_erase_of_mem hx
  exact touch (J := J) (R := R.erase x) (x := x) (by omega)
    (Finset.mem_erase.mpr ⟨xa.symm, ha⟩) (Finset.mem_erase.mpr ⟨xb.symm, hb⟩) ab

private def Good (J : SimpleGraph V) (u v c : V) : Prop := J.Adj u c ∧ J.Adj v c

private structure Scene (J : SimpleGraph V) (R : Finset V) (u v : V) : Prop where
  uv : J.Adj u v
  outU : u ∉ R
  outV : v ∉ R
  sz : R.card ≤ 5
  low : ∀ t ∈ R, 2 ≤ (R.filter (J.Adj t)).card
  good : ∀ t ∈ R, (R.filter (J.Adj t)).card ≤ 2 → Good J u v t
  leftDeg : 4 ≤ (R.filter (J.Adj u)).card
  rightDeg : 4 ≤ (R.filter (J.Adj v)).card

private lemma one (g : Good J u v c) : Block J u v {c} :=
  ⟨single J c, link11 g.1, link11 g.2⟩

private lemma pair (H : Scene J R u v) (ha : a ∈ R) (hx : x ∈ R) (ax : J.Adj a x) :
    Block J u v {a, x} := by
  have sz := H.sz
  have hi := H.leftDeg
  have hj := H.rightDeg
  refine ⟨⟨⟨a, by simp⟩, ?_⟩, ?_, ?_⟩
  · intro s hs t ht ne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact (ne rfl).elim
    · exact ax
    · exact ax.symm
    · exact (ne rfl).elim
  · exact link12 (fun e => H.outU (e.symm ▸ ha)) (fun e => H.outU (e.symm ▸ hx))
      (touch (J := J) (R := R) (x := u) (by omega) ha hx ax.ne)
  · exact link12 (fun e => H.outV (e.symm ▸ ha)) (fun e => H.outV (e.symm ▸ hx))
      (touch (J := J) (R := R) (x := v) (by omega) ha hx ax.ne)

/- Two useful ways to finish on the remaining vertices. -/
private lemma twoSingles (H : Scene J R u v) (gc : Good J u v c) (ga : Good J u v a)
    (hb : b ∈ R) (hx : x ∈ R) (ca : J.Adj c a) (cb : J.Adj c b)
    (bx : J.Adj b x) (cx : c ≠ x) (ab : a ≠ b) (ax : a ≠ x)
    (e : J.Adj a b ∨ J.Adj a x) : Model J :=
  assemble H.uv (one gc) (one ga) (pair H hb hx bx)
    (link11 ca) (link12 cb.ne cx (.inl cb)) (link12 ab ax e)

private lemma twoPairs (H : Scene J R u v) (gc : Good J u v c)
    (ha : a ∈ R) (hb : b ∈ R) (hx : x ∈ R) (hy : y ∈ R)
    (ca : J.Adj c a) (cb : J.Adj c b) (ax : J.Adj a x) (by' : J.Adj b y)
    (cx : c ≠ x) (cy : c ≠ y) (ab : a ≠ b) (ay : a ≠ y) (xb : x ≠ b)
    (xy : x ≠ y) (e : J.Adj x b ∨ J.Adj x y) : Model J :=
  assemble H.uv (one gc) (pair H ha hx ax) (pair H hb hy by')
    (link12 ca.ne cx (.inl ca)) (link12 cb.ne cy (.inl cb)) (link22 ab ay xb xy e)

private lemma chooseMiddle (H : Scene J R u v) :
    ∃ c ∈ R, Good J u v c ∧ ((R.filter (J.Adj c)).card ≤ 2 ∨
      ∀ t ∈ R, 3 ≤ (R.filter (J.Adj t)).card) := by
  by_cases low : ∃ t ∈ R, (R.filter (J.Adj t)).card ≤ 2
  · obtain ⟨t, ht, d⟩ := low
    exact ⟨t, ht, H.good t ht d, .inl d⟩
  have hi := H.leftDeg
  have hj := H.rightDeg
  have sz := H.sz
  have uq := Finset.card_union_add_card_inter (R.filter (J.Adj u)) (R.filter (J.Adj v))
  have us := Finset.card_le_card
    (Finset.union_subset (Finset.filter_subset (J.Adj u) R) (Finset.filter_subset (J.Adj v) R))
  have pos : 0 < ((R.filter (J.Adj u)) ∩ (R.filter (J.Adj v))).card := by omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp pos
  obtain ⟨lu, lv⟩ := Finset.mem_inter.mp ht
  obtain ⟨r, eu⟩ := Finset.mem_filter.mp lu
  refine ⟨t, r, ⟨eu, (Finset.mem_filter.mp lv).2⟩, .inr ?_⟩
  intro w hw
  have hk : ¬ (R.filter (J.Adj w)).card ≤ 2 := fun d => low ⟨w, hw, d⟩
  omega

private lemma four (H : Scene J R u v) (sz : R.card = 4) (gc : Good J u v c)
    (ha : a ∈ R) (hb : b ∈ R) (hx : x ∈ R)
    (ca : J.Adj c a) (cb : J.Adj c b)
    (cx : c ≠ x) (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) : Model J := by
  have lu := Finset.eq_of_subset_of_card_le (Finset.filter_subset (J.Adj u) R)
    (sz.le.trans H.leftDeg)
  have lv := Finset.eq_of_subset_of_card_le (Finset.filter_subset (J.Adj v) R)
    (sz.le.trans H.rightDeg)
  have g : ∀ t ∈ R, Good J u v t := by
    intro t ht
    exact ⟨(Finset.mem_filter.mp (show t ∈ R.filter (J.Adj u) by rw [lu]; exact ht)).2,
      (Finset.mem_filter.mp (show t ∈ R.filter (J.Adj v) by rw [lv]; exact ht)).2⟩
  rcases meets sz.le hx (H.low x hx) ha hb ab xa xb with ax | bx
  · exact twoSingles H gc (g b hb) ha hx cb ca ax.symm cx ab.symm xb.symm
      (meets sz.le hb (H.low b hb) ha hx xa.symm ab.symm xb.symm)
  · exact twoSingles H gc (g a ha) hb hx ca cb bx.symm cx ab xa.symm
      (meets sz.le ha (H.low a ha) hb hx xb.symm ab xa.symm)

/- For the two vertices not yet chosen, deleting c leaves at least two neighbours.
If c had degree two, deleting it did not even remove a neighbour of either vertex. -/
private lemma tailDegree (H : Scene J R u v)
    (alt : (R.filter (J.Adj c)).card ≤ 2 ∨ ∀ t ∈ R, 3 ≤ (R.filter (J.Adj t)).card)
    (ha : a ∈ R) (hb : b ∈ R) (ca : J.Adj c a) (cb : J.Adj c b) (ab : a ≠ b)
    (hx : x ∈ R) (xa : x ≠ a) (xb : x ≠ b) :
    2 ≤ ((R.erase c).filter (J.Adj x)).card := by
  rcases alt with d | d
  · have sub : ({a, b} : Finset V) ⊆ R.filter (J.Adj c) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ha, ca⟩
      · exact Finset.mem_filter.mpr ⟨hb, cb⟩
    have eq := Finset.eq_of_subset_of_card_le sub (by simpa [ab] using d)
    have nc : ¬J.Adj x c := by
      intro e
      have hm : x ∈ R.filter (J.Adj c) := Finset.mem_filter.mpr ⟨hx, e.symm⟩
      rw [← eq] at hm
      simp [xa, xb] at hm
    exact (H.low x hx).trans (keep R nc)
  · have m := d x hx
    have k := lose J R x c
    omega

/- If a misses both x and y, its only neighbours in R are b and c. -/
private lemma oneSide (H : Scene J R u v)
    (sz : (R.erase c).card ≤ 4)
    (eq : ((R.erase c).erase a).erase b = {x, y})
    (gc : Good J u v c) (ca : J.Adj c a) (cb : J.Adj c b) (ab : a ≠ b)
    (ha : a ∈ R.erase c) (hb : b ∈ R.erase c)
    (hx : x ∈ R.erase c) (hy : y ∈ R.erase c)
    (xa : x ≠ a) (ya : y ≠ a) (xy : x ≠ y)
    (xb : J.Adj x a ∨ J.Adj x b) (miss : ¬(J.Adj a x ∨ J.Adj a y)) : Model J := by
  have ar := (Finset.mem_erase.mp ha).2
  have br := (Finset.mem_erase.mp hb).2
  obtain ⟨xc, xr⟩ := Finset.mem_erase.mp hx
  have d : ¬2 ≤ ((R.erase c).filter (J.Adj a)).card :=
    fun m => miss (meets sz ha m hx hy xy xa.symm ya.symm)
  have da := H.low a ar
  have ka := lose J R a c
  have ga := H.good a ar (by omega)
  have pos : 0 < ((R.erase c).filter (J.Adj a)).card := by omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp pos
  obtain ⟨ht, at'⟩ := Finset.mem_filter.mp ht
  have tb : t = b := by
    by_contra h
    have tm : t ∈ ((R.erase c).erase a).erase b :=
      Finset.mem_erase.mpr ⟨h, Finset.mem_erase.mpr ⟨at'.ne.symm, ht⟩⟩
    rw [eq] at tm
    simp only [Finset.mem_insert, Finset.mem_singleton] at tm
    rcases tm with rfl | rfl
    · exact miss (.inl at')
    · exact miss (.inr at')
  have bx := (xb.resolve_left (fun e => miss (.inl e.symm))).symm
  exact twoSingles H gc ga br xr ca cb bx xc.symm ab xa.symm (.inl (tb ▸ at'))

private lemma five (H : Scene J R u v)
    (sz : (R.erase c).card ≤ 4)
    (eq : ((R.erase c).erase a).erase b = {x, y})
    (gc : Good J u v c) (ca : J.Adj c a) (cb : J.Adj c b) (ab : a ≠ b)
    (ha : a ∈ R.erase c) (hb : b ∈ R.erase c)
    (xy : x ≠ y)
    (alt : (R.filter (J.Adj c)).card ≤ 2 ∨ ∀ t ∈ R, 3 ≤ (R.filter (J.Adj t)).card) :
    Model J := by
  have hm : x ∈ ((R.erase c).erase a).erase b := by rw [eq]; simp
  have hn : y ∈ ((R.erase c).erase a).erase b := by rw [eq]; simp
  obtain ⟨xb, hm⟩ := Finset.mem_erase.mp hm
  obtain ⟨xa, hx⟩ := Finset.mem_erase.mp hm
  obtain ⟨yb, hn⟩ := Finset.mem_erase.mp hn
  obtain ⟨ya, hy⟩ := Finset.mem_erase.mp hn
  obtain ⟨xc, xr⟩ := Finset.mem_erase.mp hx
  obtain ⟨yc, yr⟩ := Finset.mem_erase.mp hy
  have ar := (Finset.mem_erase.mp ha).2
  have br := (Finset.mem_erase.mp hb).2
  have dx := tailDegree H alt ar br ca cb ab xr xa xb
  have dy := tailDegree H alt ar br ca cb ab yr ya yb
  have p := meets sz hx dx ha hb ab xa xb
  have q := meets sz hy dy ha hb ab ya yb
  by_cases ra : J.Adj a x ∨ J.Adj a y
  · by_cases rb : J.Adj b x ∨ J.Adj b y
    · have matching : (J.Adj a x ∧ J.Adj b y) ∨ (J.Adj a y ∧ J.Adj b x) := by
        by_cases ax : J.Adj a x
        · by_cases by' : J.Adj b y
          · exact .inl ⟨ax, by'⟩
          · exact .inr ⟨(q.resolve_right (fun e => by' e.symm)).symm, rb.resolve_right by'⟩
        · exact .inr ⟨ra.resolve_left ax, (p.resolve_left (fun e => ax e.symm)).symm⟩
      rcases matching with ⟨ax, by'⟩ | ⟨ay, bx⟩
      · exact twoPairs H gc ar br xr yr ca cb ax by' xc.symm yc.symm ab ya.symm xb xy
          (meets sz hx dx hb hy yb.symm xb xy)
      · exact twoPairs H gc ar br yr xr ca cb ay bx yc.symm xc.symm ab xa.symm yb xy.symm
          (meets sz hy dy hb hx xb.symm yb xy.symm)
    · have sw : ((R.erase c).erase b).erase a = {x, y} := by
        rw [Finset.erase_right_comm]
        exact eq
      exact oneSide H sz sw gc cb ca ab.symm hb ha hx hy xb yb xy (p.elim Or.inr Or.inl) rb
  · exact oneSide H sz eq gc ca cb ab ha hb hx hy xa ya xy p ra

private lemma localModel (H : Scene J R u v) : Model J := by
  obtain ⟨c, hc, gc, alt⟩ := chooseMiddle H
  obtain ⟨A, sub, two⟩ := Finset.exists_subset_card_eq (H.low c hc)
  obtain ⟨a, b, ab, rfl⟩ := Finset.card_eq_two.mp two
  obtain ⟨ha, ca⟩ := Finset.mem_filter.mp (sub (show a ∈ ({a, b} : Finset V) by simp))
  obtain ⟨hb, cb⟩ := Finset.mem_filter.mp (sub (show b ∈ ({a, b} : Finset V) by simp))
  have at' : a ∈ R.erase c := Finset.mem_erase.mpr ⟨ca.ne.symm, ha⟩
  have bt : b ∈ R.erase c := Finset.mem_erase.mpr ⟨cb.ne.symm, hb⟩
  have bu : b ∈ (R.erase c).erase a := Finset.mem_erase.mpr ⟨ab.symm, bt⟩
  have sz := H.sz
  have lo := H.leftDeg.trans (Finset.card_filter_le R (J.Adj u))
  have sc := Finset.card_erase_of_mem hc
  have sa := Finset.card_erase_of_mem at'
  have sb := Finset.card_erase_of_mem bu
  by_cases d : R.card = 4
  · have e : (((R.erase c).erase a).erase b).card = 1 := by omega
    obtain ⟨x, eq⟩ := Finset.card_eq_one.mp e
    have hx : x ∈ ((R.erase c).erase a).erase b := by rw [eq]; simp
    obtain ⟨xb, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨xa, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨xc, hx⟩ := Finset.mem_erase.mp hx
    exact four H d gc ha hb hx ca cb xc.symm ab xa xb
  · have e : (((R.erase c).erase a).erase b).card = 2 := by omega
    obtain ⟨x, y, xy, eq⟩ := Finset.card_eq_two.mp e
    exact five H (by omega) eq gc ca cb ab at' bt xy alt

private lemma makeScene [Fintype V] (cap : Fintype.card V ≤ 7)
    (deg : ∀ w, 4 ≤ (J.neighborSet w).ncard)
    (uv : J.Adj u v) (hu : 5 ≤ (J.neighborSet u).ncard)
    (hv : 5 ≤ (J.neighborSet v).ncard) : Scene J ((Finset.univ.erase u).erase v) u v := by
  have card (t : V) : (J.neighborSet t).ncard = (Finset.univ.filter (J.Adj t)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborSet]
  have low (t : V) : 4 ≤ (Finset.univ.filter (J.Adj t)).card := (deg t).trans_eq (card t)
  rw [card] at hu hv
  have vu : v ∈ Finset.univ.erase u :=
    Finset.mem_erase.mpr ⟨uv.ne.symm, Finset.mem_univ _⟩
  refine ⟨uv, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem vu, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ]
    omega
  · intro t _
    have d := low t
    have k := lose J Finset.univ t u
    have l := lose J (Finset.univ.erase u) t v
    omega
  · intro t _ h
    have d := low t
    constructor
    · by_contra e
      have k := keep Finset.univ (show ¬J.Adj t u from fun z => e z.symm)
      have l := lose J (Finset.univ.erase u) t v
      omega
    · by_contra e
      have k := lose J Finset.univ t u
      have l := keep (Finset.univ.erase u) (show ¬J.Adj t v from fun z => e z.symm)
      omega
  · have k := keep Finset.univ (show ¬J.Adj u u from fun z => z.ne rfl)
    have l := lose J (Finset.univ.erase u) u v
    omega
  · have k := lose J Finset.univ v u
    have l := keep (Finset.univ.erase u) (show ¬J.Adj v v from fun z => z.ne rfl)
    omega

end TinyFive

/-- On at most seven vertices, minimum degree four and an edge with two endpoints of
degree at least five force a K₅ model consisting only of singleton and edge branches. -/
theorem localFive {V : Type} [Fintype V] (J : SimpleGraph V)
    (cap : Fintype.card V ≤ 7)
    (deg : ∀ v, 4 ≤ (J.neighborSet v).ncard)
    (high : ∃ v w, J.Adj v w ∧ 5 ≤ (J.neighborSet v).ncard ∧ 5 ≤ (J.neighborSet w).ncard) :
    ∃ B : Fin 5 → Set V, (∀ i, (B i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, x ≠ y → J.Adj x y) ∧
      (∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, J.Adj x y) := by
  obtain ⟨u, v, uv, hu, hv⟩ := high
  exact TinyFive.localModel (TinyFive.makeScene cap deg uv hu hv)

end Mader

open SimpleGraph Finset
open scoped Classical
namespace Mader

variable {W : Type} {G : SimpleGraph W} {S T : Finset (Set W)} {X Y : Set W}

def Six (G : SimpleGraph W) : Prop :=
  ∃ B : Fin 6 → Set W, (∀ i, (B i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → link G (B i) (B j))

theorem six_of_complete (hs : packed G S) (hn : 6 ≤ #S)
    (hc : ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → (blocks G).Adj X Y) : Six G := by
  have hcard : Fintype.card (Fin 6) ≤ Fintype.card (↥S) := by simpa using hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have ne (i j : Fin 6) (h : i ≠ j) : (e i).val ≠ (e j).val :=
    fun t => h (e.injective (Subtype.ext t))
  exact ⟨fun i => (e i).val, fun i => has_point (hs.1 _ (e i).property),
    fun i j hij => hs.2 _ (e i).property _ (e j).property (ne i j hij),
    fun i => hs.1 _ (e i).property,
    fun i j hij => (hc _ (e i).property _ (e j).property (ne i j hij)).2⟩

theorem six_of_star (cx : (G.induce X).Connected)
    (B : Fin 5 → Set W) (cp : ∀ i, (G.induce (B i)).Connected)
    (ha : ∀ i, (blocks G).Adj X (B i))
    (hb : ∀ i j, i ≠ j → (blocks G).Adj (B i) (B j)) : Six G := by
  let C : Fin 6 → Set W := Fin.cons X B
  have cc : ∀ i, (G.induce (C i)).Connected := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact cx
    · exact cp j
  have ca : ∀ i j, i ≠ j → (blocks G).Adj (C i) (C j) := by
    intro i j
    refine Fin.cases ?_ (fun u => ?_) i
    · refine Fin.cases ?_ (fun v => ?_) j
      · exact fun hn => (hn rfl).elim
      · exact fun _ => by simpa [C] using ha v
    · refine Fin.cases ?_ (fun v => ?_) j
      · exact fun _ => by simpa [C] using (ha u).symm
      · exact fun h => by simpa [C] using hb u v (fun he => h (congrArg Fin.succ he))
  exact ⟨C, fun i => has_point (cc i), fun i j h => (ca i j h).1, cc,
    fun i j h => (ca i j h).2⟩

theorem packed.glue (p : packed G S) (hn : S.Nonempty)
    (hc : ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → (blocks G).Adj X Y) : (G.induce (pile S)).Connected := by
  induction S using Finset.induction_on with
  | empty => simp at hn
  | @insert X T hX ih =>
    have cp := p.1 _ (mem_insert_self _ _)
    rw [pile_insert]
    by_cases hT : T.Nonempty
    · obtain ⟨Y,hY⟩ := hT
      have hsub : T ⊆ insert X T := subset_insert _ _
      have cq := ih (p.restrict hsub) ⟨Y,hY⟩ (fun U hu V hv => hc U (hsub hu) V (hsub hv))
      have e := hc _ (mem_insert_self _ _) Y (hsub hY) (by rintro rfl; contradiction)
      exact fuse cp cq (link_mono (Set.Subset.rfl) (pile_mono hY) e.2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      have he : pile (∅ : Finset (Set W)) = ∅ := by ext; simp [pile]
      rw [he, Set.union_empty]; exact cp

theorem induced_deg {V : Type} (J : SimpleGraph V) (A : Finset V) (x : ↥A) :
    ((J.induce (A : Set V)).neighborSet x).ncard = #(near J A x.val) := by
  rw [Set.ncard_eq_toFinset_card']
  refine card_bij (fun (y : ↥A) _ => y.val) ?_ ?_ ?_
  · intro y hy
    have h := Set.mem_toFinset.mp hy
    exact (mem_near J).mpr ⟨y.property, h⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro y hy
    obtain ⟨h1,h2⟩ := (mem_near J).mp hy
    exact ⟨⟨y,h1⟩,by apply Set.mem_toFinset.mpr; exact h2,rfl⟩

theorem local_to_six (p : packed G S) (cx : (G.induce X).Connected)
    (hs : ∀ Y ∈ S, (blocks G).Adj X Y)
    (cap : #S ≤ 7) (deg : ∀ Y ∈ S, 4 ≤ #(near (blocks G) S Y))
    (high : ∃ Y ∈ S, ∃ Z ∈ S, (blocks G).Adj Y Z ∧
        5 ≤ #(near (blocks G) S Y) ∧ 5 ≤ #(near (blocks G) S Z)) : Six G := by
  let H := (blocks G).induce (S : Set (Set W))
  have d (y : ↥S) : (H.neighborSet y).ncard = #(near (blocks G) S y.val) :=
    induced_deg (blocks G) S y
  have hi : ∃ y z, H.Adj y z ∧ 5 ≤ (H.neighborSet y).ncard ∧ 5 ≤ (H.neighborSet z).ncard := by
    obtain ⟨Y,hy,Z,hz,e,dy,dz⟩ := high
    exact ⟨⟨Y,hy⟩,⟨Z,hz⟩,e,by rw [d]; exact dy,by rw [d]; exact dz⟩
  obtain ⟨B, bne, bd, bc, bl⟩ := localFive H (by simpa using cap)
    (fun y => by rw [d]; exact deg _ y.property) hi
  let A := fun i => (B i).toFinset.image Subtype.val
  have am (i : Fin 5) (Y : Set W) :
      Y ∈ A i ↔ ∃ m : Y ∈ S, (⟨Y,m⟩ : ↥S) ∈ B i := by
    constructor
    · intro h
      obtain ⟨⟨Z,hZ⟩,hz,rfl⟩ := mem_image.mp h
      exact ⟨hZ,Set.mem_toFinset.mp hz⟩
    · rintro ⟨m,h⟩
      exact mem_image.mpr ⟨⟨Y,m⟩,Set.mem_toFinset.mpr h,rfl⟩
  have sub (i) : A i ⊆ S := fun _ h => ((am _ _).mp h).choose
  have an (i) : (A i).Nonempty := by
    obtain ⟨y,hy⟩ := bne i
    exact ⟨y.val,(am i _).mpr ⟨y.property,hy⟩⟩
  refine six_of_star cx (fun i => pile (A i)) ?_ ?_ ?_
  · intro i
    refine (p.restrict (sub i)).glue (an i) ?_
    intro Y hY Z hZ ne
    obtain ⟨m,h⟩ := (am i _).mp hY
    obtain ⟨n,h'⟩ := (am i _).mp hZ
    exact bc i _ h _ h' (fun he => ne (congrArg Subtype.val he))
  · intro i
    obtain ⟨Y,hy⟩ := an i
    refine ⟨Set.disjoint_left.mpr ?_,link_mono (Set.Subset.rfl) (pile_mono hy) (hs _ (sub i hy)).2⟩
    rintro u hu ⟨Z,hz,hu'⟩
    exact Set.disjoint_left.mp (hs _ (sub i hz)).1 hu hu'
  · intro i j hij
    constructor
    · apply Set.disjoint_left.mpr
      rintro u ⟨Y,hY,hu⟩ ⟨Z,hZ,hu'⟩
      refine Set.disjoint_left.mp (p.2 _ (sub i hY) _ (sub j hZ) ?_) hu hu'
      rintro rfl
      obtain ⟨m,h⟩ := (am i _).mp hY
      obtain ⟨n,h'⟩ := (am j _).mp hZ
      exact Set.disjoint_left.mp (bd _ _ hij) h h'
    · obtain ⟨y,hy,z,hz,h⟩ := bl _ _ hij
      have hy' := (am i y.val).mpr ⟨y.property,hy⟩
      have hz' := (am j z.val).mpr ⟨z.property,hz⟩
      have he : (blocks G).Adj y.val z.val := h
      exact link_mono (pile_mono hy') (pile_mono hz') he.2

end Mader

open SimpleGraph Finset
open scoped Classical
namespace Mader

variable {W : Type} {G : SimpleGraph W} {S T : Finset (Set W)} {X Y : Set W}

theorem switch_high {V : Type} (J : SimpleGraph V) {R : Finset V} {x y z : V}
    (nx : x ∉ R) (ny : y ∉ R) (hz : z ∈ R)
    (move : ∀ w ∈ R, J.Adj x w → J.Adj y w) (new : J.Adj y z) (old : ¬ J.Adj x z)
    (low : ∀ w ∈ insert x R, 4 ≤ #(near J (insert x R) w)) :
    (∀ w ∈ insert y R, 4 ≤ #(near J (insert y R) w)) ∧
    5 ≤ #(near J (insert y R) y) ∧ 5 ≤ #(near J (insert y R) z) := by
  have hy : 5 ≤ #(near J (insert y R) y) := by
    have base := low x (mem_insert_self _ _)
    rw [near_self] at base ⊢
    have sub : insert z (near J R x) ⊆ near J R y := by
      intro w hw
      apply (mem_near _).mpr
      rcases mem_insert.mp hw with rfl|hw
      · exact ⟨hz,new⟩
      · obtain ⟨hm,he⟩ := (mem_near _).mp hw
        exact ⟨hm,move _ hm he⟩
    have rr := card_le_card sub
    rw [card_insert_of_notMem (by simp only [mem_near]; exact fun h => old h.2)] at rr
    omega
  have more (w : V) (hw : w ∈ R) : 4 ≤ #(near J (insert y R) w) := by
    have base := low w (mem_insert_of_mem hw)
    by_cases ha : J.Adj w x
    · have hb := (move w hw ha.symm).symm
      rw [near_insert, if_pos ha, card_insert_of_notMem (fun h => nx (near_sub _ _ _ h))] at base
      rwa [near_insert, if_pos hb, card_insert_of_notMem (fun h => ny (near_sub _ _ _ h))]
    · rw [near_insert, if_neg ha] at base
      exact base.trans (card_le_card (near_mono _ (subset_insert y R) _))
  refine ⟨?_,hy,?_⟩
  · intro w hw
    rcases mem_insert.mp hw with he|hw
    · subst w; omega
    · exact more _ hw
  · have base := low z (mem_insert_of_mem hz)
    rw [near_insert, if_neg (fun h => old h.symm)] at base
    rw [near_insert, if_pos new.symm, card_insert_of_notMem (fun h => ny (near_sub _ _ _ h))]
    omega

theorem boundary_edge (no : ¬ Six G) (p : packed G S) (cx : (G.induce X).Connected)
    (hs : ∀ Y ∈ S, (blocks G).Adj X Y)
    (cap : #S ≤ 7) (deg : ∀ Y ∈ S, 4 ≤ #(near (blocks G) S Y))
    {D : Set W} (cd : (G.induce D).Connected) (dx : Disjoint X D)
    (ds : ∀ U ∈ S, Disjoint D U) {Z : Set W}
    (hy : Y ∈ S) (hz : Z ∈ S) (ey : link G Y D) (ez : link G Z D)
    (hne : Y ≠ Z) : (blocks G).Adj Y Z := by
  by_contra missing
  let R := S.erase Y
  let P := Y ∪ D
  have ny : Y ∉ R := notMem_erase _ _
  have rsub : R ⊆ S := erase_subset _ _
  have zr : Z ∈ R := mem_erase.mpr ⟨hne.symm,hz⟩
  have pc : (G.induce P).Connected := fuse (p.1 _ hy) cd ey
  have pd (U) (hu : U ∈ R) : Disjoint P U := Set.disjoint_union_left.mpr
    ⟨p.2 _ hy _ (rsub hu) (mem_erase.mp hu).1.symm,ds U (rsub hu)⟩
  have np := fresh (has_point pc) pd
  have mv (U) (hu : U ∈ R) (he : (blocks G).Adj Y U) : (blocks G).Adj P U :=
    ⟨pd _ hu,link_mono Set.subset_union_left Set.Subset.rfl he.2⟩
  have adj : (blocks G).Adj P Z :=
    ⟨pd _ zr,link_mono Set.subset_union_right Set.Subset.rfl (link_symm G ez)⟩
  have cut : insert Y R = S := insert_erase hy
  have old : ∀ w ∈ insert Y R, 4 ≤ #(near (blocks G) (insert Y R) w) := by rw [cut]; exact deg
  obtain ⟨low,d1,d2⟩ := switch_high (blocks G) ny np zr mv adj missing old
  apply no
  refine local_to_six ((p.restrict rsub).add pc pd) cx ?_ ?_ low
    ⟨P,mem_insert_self _ _, Z,mem_insert_of_mem zr,adj,d1,d2⟩
  · intro Q hQ
    rcases mem_insert.mp hQ with hq|hq
    · rw [hq]
      exact ⟨Set.disjoint_union_right.mpr ⟨(hs _ hy).1,dx⟩,
        link_mono Set.Subset.rfl Set.subset_union_left (hs _ hy).2⟩
    · exact hs _ (rsub hq)
  · rw [card_insert_of_notMem np, ← card_insert_of_notMem ny, cut]
    exact cap

end Mader

open SimpleGraph Finset
open scoped Classical
namespace Mader

variable {W : Type} {G : SimpleGraph W} {S T : Finset (Set W)} {X Y : Set W}

theorem component_of (p : packed G S) (ne : S.Nonempty) :
    ∃ T ⊆ S, T.Nonempty ∧ (G.induce (pile T)).Connected ∧
      ∀ U ∈ T, ∀ V ∈ S, (blocks G).Adj U V → V ∈ T := by
  let F := S.powerset.filter (fun A => (G.induce (pile A)).Connected)
  have exist : F.Nonempty := by
    obtain ⟨X,hx⟩ := ne
    refine ⟨{X},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),?_⟩⟩
    have eq : pile ({X} : Finset (Set W)) = X := by ext x; simp [pile]
    rw [eq]; exact p.1 X hx
  obtain ⟨T,ht,big⟩ := F.exists_max_image Finset.card exist
  obtain ⟨tm,tc⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp tm
  have hne : T.Nonempty := by
    obtain ⟨_,U,hu,_⟩ := has_point tc
    exact ⟨U,hu⟩
  refine ⟨T,sub,hne,tc,?_⟩
  intro U hu V hv e
  by_contra hn
  have ok : insert V T ∈ F := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hv sub),?_⟩
    rw [pile_insert]
    exact fuse (p.1 _ hv) tc (link_mono Set.Subset.rfl (pile_mono hu) e.symm.2)
  have h := big _ ok
  rw [card_insert_of_notMem hn] at h
  omega

theorem isolate (no : ¬ Six G) (p : packed G S) (hx : X ∈ S)
    (cap : #(near (blocks G) S X) ≤ 7)
    (deg : ∀ Y ∈ near (blocks G) S X, 4 ≤ #(near (blocks G) (near (blocks G) S X) Y))
    (outside : ∃ Y ∈ S, Y ≠ X ∧ ¬ (blocks G).Adj X Y) :
    ∃ T ⊆ S, T.Nonempty ∧ X ∉ T ∧ (∀ Y ∈ T, ¬ (blocks G).Adj X Y) ∧
      ∀ U ∈ S, U ∉ T → (∃ Y ∈ T, (blocks G).Adj Y U) →
      ∀ V ∈ S, V ∉ T → (∃ Y ∈ T, (blocks G).Adj Y V) → U ≠ V → (blocks G).Adj U V := by
  let J := blocks G
  let N := near J S X
  let E := S.filter fun Y => Y ≠ X ∧ ¬ J.Adj X Y
  have en : E.Nonempty := by
    obtain ⟨Y,hy,ne,neg⟩ := outside
    exact ⟨Y,mem_filter.mpr ⟨hy,ne,neg⟩⟩
  have es : E ⊆ S := filter_subset _ _
  obtain ⟨T,te,tn,tc,closed⟩ := component_of (p.restrict es) en
  have ts : T ⊆ S := te.trans es
  have nx : X ∉ T := fun h => (mem_filter.mp (te h)).2.1 rfl
  have far (Y) (hy : Y ∈ T) : ¬ J.Adj X Y := (mem_filter.mp (te hy)).2.2
  have inside (U) (hu : U ∈ S) (nu : U ∉ T) (touch : ∃ Y ∈ T, J.Adj Y U) :
      U ∈ N ∧ link G U (pile T) := by
    obtain ⟨Y,hy,e⟩ := touch
    have ux : U ≠ X := by rintro rfl; exact far _ hy e.symm
    have xu : J.Adj X U := by
      by_contra hn
      exact nu (closed _ hy _ (mem_filter.mpr ⟨hu,ux,hn⟩) e)
    exact ⟨(mem_near J).mpr ⟨hu,xu⟩,link_mono Set.Subset.rfl (pile_mono hy) e.symm.2⟩
  refine ⟨T,ts,tn,nx,far,?_⟩
  intro U hu nu tu V hv nv tv ne
  obtain ⟨um,ul⟩ := inside U hu nu tu
  obtain ⟨vm,vl⟩ := inside V hv nv tv
  refine boundary_edge no (p.restrict (near_sub J S X)) (p.1 X hx)
    (fun _ m => ((mem_near J).mp m).2) cap deg tc (pile_away p ts hx nx).symm ?_ um vm ul vl ne
  intro Y hy
  obtain ⟨ym,e⟩ := (mem_near J).mp hy
  exact pile_away p ts ym (fun h => far _ h e)
end Mader

open SimpleGraph Finset
open scoped Classical
namespace Mader
variable {V : Type} (J : SimpleGraph V) {S T : Finset V} {x : V}

theorem clique_cost (n : ℕ) : 8 * n ≤ n * (n - 1) + 20 := by
  by_cases e : n ≤ 4
  · interval_cases n <;> decide
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 5 ≤ n by omega)
    rw [show n - 1 = 4 + k by omega, hk]
    nlinarith

theorem cut_bound
    (ind : ∀ R ⊆ S, #R < #S → 5 ≤ #R → mass J R + 20 ≤ 8 * #R)
    (low : ∀ u ∈ S, 5 ≤ #(near J S u)) (hx : x ∈ S)
    (ts : T ⊆ S) (tn : T.Nonempty) (nx : x ∉ T) (far : ∀ y ∈ T, ¬ J.Adj x y)
    (cl : ∀ u ∈ S, u ∉ T → (∃ y ∈ T, J.Adj y u) →
      ∀ v ∈ S, v ∉ T → (∃ y ∈ T, J.Adj y v) → u ≠ v → J.Adj u v) :
    mass J S + 20 ≤ 8 * #S := by
  let A := S.filter fun u => u ∈ T ∨ ∃ y ∈ T, J.Adj y u
  let B := S \ T
  have asu : A ⊆ S := filter_subset _ _
  have bsu : B ⊆ S := sdiff_subset
  have uni : A ∪ B = S := by
    ext y
    simp only [A, B, mem_union, mem_filter, mem_sdiff]
    tauto
  have ex : x ∉ A := by
    intro h
    obtain ⟨y,hy,e⟩ := ((mem_filter.mp h).2).resolve_left nx
    exact far y hy e.symm
  obtain ⟨t,ht⟩ := tn
  have et : t ∉ B := fun h => (mem_sdiff.mp h).2 ht
  have sa : near J S t ⊆ A := by
    intro y hy
    obtain ⟨m,e⟩ := (mem_near _).mp hy
    exact mem_filter.mpr ⟨m, Or.inr ⟨t,ht,e⟩⟩
  have sb : near J S x ⊆ B := by
    intro y hy
    obtain ⟨m,e⟩ := (mem_near _).mp hy
    exact mem_sdiff.mpr ⟨m, fun h => far y h e⟩
  have a := ind A asu (card_lt_card ⟨asu,fun h => ex (h hx)⟩)
    ((low _ (ts ht)).trans (card_le_card sa))
  have b := ind B bsu (card_lt_card ⟨bsu,fun h => et (h (ts ht))⟩)
    ((low _ hx).trans (card_le_card sb))
  have c : ∀ y ∈ A ∩ B, ∀ z ∈ A ∩ B, y ≠ z → J.Adj y z := by
    intro y hy z hz
    obtain ⟨ya,yb⟩ := mem_inter.mp hy
    obtain ⟨za,zb⟩ := mem_inter.mp hz
    have yn := (mem_sdiff.mp yb).2
    have zn := (mem_sdiff.mp zb).2
    exact cl y (asu ya) yn ((mem_filter.mp ya).2.resolve_left yn)
      z (asu za) zn ((mem_filter.mp za).2.resolve_left zn)
  have sep : ∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ J.Adj u v := by
    intro u hu nu v hv nv e
    have ut : u ∈ T := Classical.byContradiction fun n => nu (mem_sdiff.mpr ⟨asu hu,n⟩)
    exact nv (mem_filter.mpr ⟨bsu hv, Or.inr ⟨u,ut,e⟩⟩)
  have m := mass_cut J A B sep
  have n := card_union_add_card_inter A B
  rw [uni, mass_complete J _ c] at m
  rw [uni] at n
  have := clique_cost #(A ∩ B)
  omega

end Mader

open SimpleGraph Finset
open scoped Classical
namespace Mader

variable {W : Type} {G : SimpleGraph W} {S T : Finset (Set W)} {X Y : Set W}

theorem bound (no : ¬ Six G) {n : ℕ} :
    ∀ R : Finset (Set W), #R = n → 5 ≤ #R → packed G R →
      mass (blocks G) R + 20 ≤ 8 * #R := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R hn hr p
    let J := blocks G
    have ind (A : Finset (Set W)) (hlt : #A < #R) (ha : 5 ≤ #A) (pa : packed G A) :
        mass J A + 20 ≤ 8 * #A :=
      ih #A (by omega) A rfl ha pa
    by_cases small : #R = 5
    · have := mass_at_most (blocks G) R
      rw [small] at this ⊢
      omega
    have size : 6 ≤ #R := by omega
    have smaller (u) (hu : u ∈ R) :
        mass J R + 28 ≤ 8 * #R + 2 * #(near J R u) := by
      have ce := card_erase_add_one hu
      have hi := ind (R.erase u) (by omega) (by omega) (p.restrict (erase_subset _ _))
      have eq : mass J R = mass J (R.erase u) + 2 * #(near J R u) := mass_erase J hu
      rw [eq]
      omega
    obtain ⟨x,hx,minx⟩ := R.exists_min_image (fun y => #(near J R y))
      (Finset.card_pos.mp (by omega))
    change ∀ y ∈ R, #(near J R x) ≤ #(near J R y) at minx
    have cap : #(near J R x) ≤ 7 := by
      have b := smaller _ hx
      have t := mass_lower J minx
      by_contra! big
      have e := Nat.mul_le_mul_left (#R - 2) big
      have u := Nat.mul_le_mul_right #(near J R x) (show 2 ≤ #R by omega)
      rw [Nat.sub_mul, Nat.sub_mul] at e
      omega
    have outside : ∃ y ∈ R, y ≠ x ∧ ¬ J.Adj x y := by
      by_contra! all
      have full : near J R x = R.erase x := by
        ext y
        simp only [mem_near,mem_erase]
        exact ⟨fun h => ⟨h.2.ne.symm,h.1⟩,fun h => ⟨h.2,all _ h.2 h.1⟩⟩
      apply no
      refine six_of_complete p size ?_
      intro y hy z hz yz
      have incl : near J R y ⊆ R.erase y := by
        intro u hu
        obtain ⟨m,e⟩ := (mem_near _).mp hu
        exact mem_erase.mpr ⟨e.ne.symm,m⟩
      have cy := minx y hy
      rw [full, card_erase_of_mem hx] at cy
      have eq := eq_of_subset_of_card_le incl (by rw [card_erase_of_mem hy]; exact cy)
      exact ((mem_near J).mp (show z ∈ near J R y by rw [eq]; exact mem_erase.mpr ⟨yz.symm,hz⟩)).2
    change mass J R + 20 ≤ 8 * #R
    by_contra! bad
    have low (y) (hy : y ∈ R) : 5 ≤ #(near J R y) := by
      have := smaller y hy
      omega
    have triangles (y) (hy : y ∈ near J R x) : 4 ≤ #(near J (near J R x) y) := by
      obtain ⟨m,e⟩ := (mem_near _).mp hy
      exact shared_four p size bad ind hx m e
    obtain ⟨T,sub,ne,nt,away,cl⟩ := isolate no p hx cap triangles outside
    exact bad.not_ge (cut_bound J (fun A sb lt ge => ind A lt ge (p.restrict sb))
      low hx sub ne nt away cl)

end Mader

open SimpleGraph Finset
open scoped Classical
namespace Mader

variable {W : Type} {G : SimpleGraph W} {S T : Finset (Set W)} {X Y : Set W}

theorem atom_adj (u v : W) : (blocks G).Adj {u} {v} ↔ G.Adj u v := by
  constructor
  · rintro ⟨_,x,hx,y,hy,e⟩
    rwa [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy] at e
  · intro e
    exact ⟨by simp [e.ne],u,rfl,v,rfl,e⟩

theorem edges [Fintype W] [DecidableRel G.Adj] (no : ¬ Six G) (size : 6 ≤ Fintype.card W) :
    G.edgeFinset.card ≤ 4 * Fintype.card W - 10 := by
  let f := fun (x : W) => ({x} : Set W)
  have fi : Function.Injective f := fun x y h => Set.singleton_injective h
  let A := (univ : Finset W).image f
  have ca : #A = Fintype.card W := by unfold A; rw [card_image_of_injective _ fi, card_univ]
  have pa : packed G A := by
    constructor
    · intro X hx
      obtain ⟨x,_,rfl⟩ := mem_image.mp hx
      change (G.induce ({x} : Set W)).Connected
      exact SimpleGraph.Connected.of_subsingleton
    · intro X hx Y hy ne
      obtain ⟨x,_,rfl⟩ := mem_image.mp hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hy
      have nt : x ≠ y := fun h => ne (congrArg f h)
      simp [f,nt]
  have actual : mass (blocks G) A = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    unfold mass A
    rw [Finset.sum_image fi.injOn]
    refine Finset.sum_congr rfl fun x _ => ?_
    have he : near (blocks G) (univ.image f) (f x) = (G.neighborFinset x).image f := by
      ext Y
      constructor
      · intro h
        obtain ⟨m,e⟩ := (mem_near _).mp h
        obtain ⟨y,_,rfl⟩ := mem_image.mp m
        exact mem_image.mpr ⟨y,(G.mem_neighborFinset x y).mpr ((atom_adj x y).mp e),rfl⟩
      · intro h
        obtain ⟨y,m,rfl⟩ := mem_image.mp h
        exact (mem_near _).mpr ⟨mem_image.mpr ⟨y,mem_univ _,rfl⟩,
          (atom_adj x y).mpr ((G.mem_neighborFinset x y).mp m)⟩
    rw [he,card_image_of_injective _ fi, G.card_neighborFinset_eq_degree]
  have res := bound no A ca (by omega) pa
  rw [actual,ca] at res
  omega
end Mader

theorem OMA.solution : OMA.R_wp_apex_graph_R2.H1 := by
  intro V inst G dec n no
  refine Mader.edges (G := G) ?_ n
  rintro ⟨B,hb,hd,hc,hl⟩
  exact no ⟨B,hb,hd,hc,fun i j h => hl i j h.ne⟩
