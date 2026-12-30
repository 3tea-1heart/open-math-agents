import OMAReductions.R_Erdos761_erdos_761_parts_i_R1
import Mathlib

/-!
Bound the chromatic number of graphs whose every orientation allows two
acyclic colour classes. First reduce the clique bound by colouring each
neighbourhood. An edge receives the colour of its larger endpoint in the
smaller endpoint's neighbourhood. A triangle cannot receive a single colour.

Inside a triangle-free graph peel off edge-disjoint four-cycles. The residue
has no four-cycle. The second bound only needs to handle unions of the peeled
cycles in which *every* subgraph without a four-cycle has bounded chromatic
number. This condition rules out simply padding an arbitrary high-chromatic
graph of large girth with extra edges to complete squares.

Both bounds are hypotheses. The passage to spanning subgraphs, the two edge
decompositions and the product colouring estimates are proved here.
-/

namespace OMA.R_Erdos761_erdos_761_parts_i_R1_H1_R1

open SimpleGraph Erdos761

variable {n : ℕ}

private def NoTriangle (G : SimpleGraph (Fin n)) : Prop :=
  ∀ x y z, x < y → x < z → G.Adj x y → G.Adj x z → ¬ G.Adj y z

/-- A square with isolated vertices allowed outside its four vertices. -/
private def Square (Q : SimpleGraph (Fin n)) : Prop :=
  ∃ a b c d : Fin n, a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a ∧ a ≠ c ∧ b ≠ d ∧
    Q = edge a b ⊔ edge b c ⊔ edge c d ⊔ edge d a

private def NoSquare (G : SimpleGraph (Fin n)) : Prop :=
  ∀ Q ≤ G, ¬ Square Q

/-- Squares can share vertices but cannot share edges. -/
private def Packed (G : SimpleGraph (Fin n)) : Prop :=
  ∃ S : Finset (SimpleGraph (Fin n)), (∀ Q ∈ S, Square Q) ∧
    (∀ Q ∈ S, ∀ T ∈ S, Q ≠ T → Disjoint Q T) ∧ S.sup id = G

private lemma addSquare {P Q : SimpleGraph (Fin n)} (hp : Packed P) (hq : Square Q)
    (dis : Disjoint P Q) : Packed (P ⊔ Q) := by
  classical
  obtain ⟨S,hs,hd,rfl⟩ := hp
  have d : ∀ T ∈ S, Disjoint T Q := fun T ht =>
    dis.mono_left (Finset.le_sup (f := id) ht)
  refine ⟨insert Q S, ?_, ?_, by rw [Finset.sup_insert, id_eq, sup_comm]⟩
  · intro T ht
    rcases Finset.mem_insert.mp ht with rfl | mem
    · exact hq
    · exact hs T mem
  · intro T ht U hu ne
    rcases Finset.mem_insert.mp ht with rfl | t <;> rcases Finset.mem_insert.mp hu with rfl | u
    · exact (ne rfl).elim
    · exact (d _ u).symm
    · exact d _ t
    · exact hd _ t _ u ne

private lemma restrictColors {G F : SimpleGraph (Fin n)} (sub : F ≤ G)
    (h : Dicolorable G 2) : Dicolorable F 2 := by
  classical
  intro D hd
  let E : Digraph (Fin n) := ⟨fun x y =>
    D.Adj x y ∨ (G.Adj x y ∧ ¬ F.Adj x y ∧ x < y)⟩
  have he : E.IsOrientation G := by
    constructor
    · intro x y hxy
      exact hxy.elim (fun hD => sub (hd.1 x y hD)) (fun e => e.1)
    · intro x y hxy
      change (D.Adj x y ∨ (G.Adj x y ∧ ¬ F.Adj x y ∧ x < y)) ↔
        ¬ (D.Adj y x ∨ (G.Adj y x ∧ ¬ F.Adj y x ∧ y < x))
      by_cases hf : F.Adj x y
      · simpa [hf, hf.symm] using hd.2 x y hf
      · have hn : ¬ F.Adj y x := fun e => hf e.symm
        have d1 : ¬ D.Adj x y := fun e => hf (hd.1 _ _ e)
        have d2 : ¬ D.Adj y x := fun e => hn (hd.1 _ _ e)
        simp only [hxy, hxy.symm, hf, hn, d1, d2, false_or, not_false_eq_true, true_and]
        exact ⟨fun lt => not_lt.mpr lt.le, fun hlt => lt_of_le_of_ne (not_lt.mp hlt) hxy.ne⟩
  obtain ⟨c,hc⟩ := h E he
  refine ⟨c, fun i x hx => hc i x ?_⟩
  exact Relation.TransGen.mono (fun _ _ e => ⟨e.1, e.2.1, Or.inl e.2.2⟩) x x hx

private lemma peel (G : SimpleGraph (Fin n)) :
    ∃ R P, NoSquare R ∧ Packed P ∧ R ⊔ P = G := by
  induction G using (wellFounded_lt (α := SimpleGraph (Fin n))).induction with
  | h G ih =>
    by_cases done : NoSquare G
    · exact ⟨G, ⊥, done, ⟨∅, by simp⟩, sup_bot_eq _⟩
    unfold NoSquare at done
    push Not at done
    obtain ⟨Q, hq, sq⟩ := done
    have small : G \ Q < G := by
      refine lt_of_le_not_ge sdiff_le ?_
      intro hle
      obtain ⟨a,b,c,d,ab,_,_,_,_,_,rfl⟩ := sq
      have e : (edge a b ⊔ edge b c ⊔ edge c d ⊔ edge d a).Adj a b :=
        Or.inl (Or.inl (Or.inl ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩, ab⟩)))
      exact (hle (hq e)).2 e
    obtain ⟨R,P,hr,hp,eq⟩ := ih _ small
    have ple : P ≤ G \ Q := eq ▸ le_sup_right
    have dis : Disjoint P Q := by
      refine disjoint_iff.mpr (le_bot_iff.mp ?_)
      intro x y e
      exact ((ple e.1).2 e.2).elim
    exact ⟨R, P ⊔ Q, hr, addSquare hp sq dis, by rw [← sup_assoc, eq, sdiff_sup_cancel hq]⟩

private lemma noTriangleSub {F G : SimpleGraph (Fin n)} (le : F ≤ G)
    (h : NoTriangle G) : NoTriangle F :=
  fun x y z p q e f g => h x y z p q (le e) (le f) (le g)

private def localGraph (G : SimpleGraph (Fin n)) (x : Fin n) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ G.Adj x u ∧ G.Adj x v
  symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.2, e.2.1⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

private lemma localFree {w : ℕ} {G : SimpleGraph (Fin n)}
    (h : G.CliqueFree (w+2+1)) (x : Fin n) : (localGraph G x).CliqueFree (w+2) := by
  intro s hs
  have old : G.IsNClique (w+2) s := by
    exact (G.isNClique_iff).mpr ⟨fun _ p _ q ne => (hs.isClique p q ne).1, hs.card_eq⟩
  apply h (insert x s)
  apply old.insert
  intro u hu
  obtain ⟨v,hv,hne⟩ := Finset.exists_mem_ne (show 1 < s.card by rw [hs.card_eq]; omega) u
  exact (hs.isClique hu hv hne.symm).2.1

private def layer {a : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin n → Fin a)
    (i : Fin a) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ ((u < v ∧ c u v = i) ∨ (v < u ∧ c v u = i))
  symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.symm⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

private lemma globalBound {k : ℕ}
    (bound : ∀ (m : ℕ) (G : SimpleGraph (Fin m)), NoTriangle G →
      Dicolorable G 2 → G.Colorable k) (w : ℕ) :
    ∃ a : ℕ, ∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.CliqueFree (w+2) →
      Dicolorable G 2 → G.Colorable a := by
  induction w with
  | zero =>
    refine ⟨1, ?_⟩
    intro m G free _
    have eq := cliqueFree_two.mp free
    subst G
    exact ⟨Coloring.mk (fun _ => (0 : Fin 1)) (fun e => False.elim e)⟩
  | succ w ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨k^a, ?_⟩
    intro m G free hd
    have loc (x : Fin m) : (localGraph G x).Colorable a :=
      ha m _ (localFree free x) (restrictColors (fun _ _ e => e.1) hd)
    let c (x : Fin m) := Classical.choice (loc x)
    let L := layer G (fun u v => c u v)
    have tri (i : Fin a) : NoTriangle (L i) := by
      intro x y z xy xz e f g
      have cy : c x y = i := e.2.resolve_right (fun t => (not_lt.mpr xy.le) t.1) |>.2
      have cz : c x z = i := f.2.resolve_right (fun t => (not_lt.mpr xz.le) t.1) |>.2
      exact (c x).valid (show (localGraph G x).Adj y z from ⟨g.1,e.1,f.1⟩) (cy.trans cz.symm)
    have col (i : Fin a) := bound m (L i) (tri i) (restrictColors (fun _ _ e => e.1) hd)
    let d (i : Fin a) := Classical.choice (col i)
    let C : G.Coloring (Fin a → Fin k) := Coloring.mk (fun v i => d i v) (by
      intro x y e eq
      rcases lt_or_gt_of_ne e.ne with lt | gt
      · exact (d (c x y)).valid (show (L (c x y)).Adj x y from ⟨e,.inl ⟨lt,rfl⟩⟩)
          (congrFun eq (c x y))
      · exact (d (c y x)).valid (show (L (c y x)).Adj x y from ⟨e,.inr ⟨gt,rfl⟩⟩)
          (congrFun eq (c y x)))
    simpa [Fintype.card_fun] using C.colorable

private lemma twoColors {G : SimpleGraph (Fin n)} {j : ℕ} (hj : j ≤ 2)
    (h : Dicolorable G j) : Dicolorable G 2 := by
  intro D hd
  obtain ⟨c,hc⟩ := h D hd
  refine ⟨fun v => (c v).castLE hj, ?_⟩
  intro i x path
  by_cases hi : ∃ t : Fin j, t.castLE hj = i
  · obtain ⟨t,rfl⟩ := hi
    apply hc t x
    exact Relation.TransGen.mono (fun _ _ e =>
      ⟨Fin.castLE_inj.mp e.1, Fin.castLE_inj.mp e.2.1, e.2.2⟩) x x path
  · cases path with
    | single e => exact hi ⟨_, e.1⟩
    | tail _ e => exact hi ⟨_, e.1⟩

/-- The case with neither triangles nor four-cycles. -/
def H1 : Prop :=
  ∃ a : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let square (Q : SimpleGraph (Fin n)) := ∃ u v w z : Fin n,
      u ≠ v ∧ v ≠ w ∧ w ≠ z ∧ z ≠ u ∧ u ≠ w ∧ v ≠ z ∧
      Q = edge u v ⊔ edge v w ⊔ edge w z ⊔ edge z u
    (∀ x y z, x < y → x < z → G.Adj x y → G.Adj x z → ¬ G.Adj y z) →
    (∀ Q ≤ G, ¬ square Q) → Dicolorable G 2 → G.Colorable a

/-- The square decomposition case with a uniform bound on the chromatic
numbers of all spanning subgraphs containing no four-cycle. -/
def H2 : Prop :=
  ∀ a : ℕ, ∃ b : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let square (Q : SimpleGraph (Fin n)) := ∃ u v w z : Fin n,
      u ≠ v ∧ v ≠ w ∧ w ≠ z ∧ z ≠ u ∧ u ≠ w ∧ v ≠ z ∧
      Q = edge u v ⊔ edge v w ⊔ edge w z ⊔ edge z u
    (∀ x y z, x < y → x < z → G.Adj x y → G.Adj x z → ¬ G.Adj y z) →
    (∃ S : Finset (SimpleGraph (Fin n)), (∀ Q ∈ S, square Q) ∧
      (∀ Q ∈ S, ∀ T ∈ S, Q ≠ T → Disjoint Q T) ∧ S.sup id = G) →
    (∀ F ≤ G, (∀ Q ≤ F, ¬ square Q) → F.Colorable a) →
    Dicolorable G 2 → G.Colorable b

theorem main : H1 → H2 → OMA.R_Erdos761_erdos_761_parts_i_R1.H1 := by
  intro h₁ h₂ w
  obtain ⟨k,hk⟩ : ∃ k : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), NoTriangle G →
      Dicolorable G 2 → G.Colorable k := by
    obtain ⟨a, ha⟩ := h₁
    obtain ⟨b, hb⟩ := h₂ a
    refine ⟨a*b, ?_⟩
    intro n G ht hd
    have sparse : ∀ F ≤ G, NoSquare F → F.Colorable a :=
      fun F le ns => ha n F (noTriangleSub le ht) ns (restrictColors le hd)
    obtain ⟨R,P,hr,hp,eq⟩ := peel G
    have rle : R ≤ G := eq ▸ le_sup_left
    have ple : P ≤ G := eq ▸ le_sup_right
    obtain ⟨r⟩ := sparse R rle hr
    obtain ⟨p⟩ := hb n P (noTriangleSub ple ht) hp
      (fun F le => sparse F (le.trans ple)) (restrictColors ple hd)
    let C : G.Coloring (Fin a × Fin b) := Coloring.mk (fun x => (r x,p x)) (by
      intro x y e he
      rw [← eq] at e
      rcases e with u | v
      · exact r.valid u (congrArg Prod.fst he)
      · exact p.valid v (congrArg Prod.snd he))
    simpa using C.colorable
  obtain ⟨a,ha⟩ := globalBound hk w
  refine ⟨a+1, ?_⟩
  intro m G free high
  unfold dichromaticNumber
  refine le_iInf₂ fun j hj => ?_
  by_cases big : 3 ≤ j
  · exact_mod_cast big
  have col := ha m G (free.mono (by omega)) (twoColors (by omega) hj)
  have absurdBound := ENat.natCast_le_natCast.mp (high.trans (chromaticNumber_le_iff_colorable.mpr col))
  omega

end OMA.R_Erdos761_erdos_761_parts_i_R1_H1_R1
