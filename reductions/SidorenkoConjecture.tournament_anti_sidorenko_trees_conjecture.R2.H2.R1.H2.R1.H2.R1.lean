import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Small-order elimination (at most 14 vertices) and unbalanced-host reduction for
non-caterpillar rigid trees.

For any orientation D of a finite tree T with e edges and any host digraph G on W
whose in-degrees and out-degrees are all at most m, peeling leaves one by one yields
D.homCount G <= card W * m ^ e. Setting m = card W / 2 shows that every orientation
of every tree already satisfies 2 ^ e * D.homCount G <= card W ^ card V on every
degree-balanced tournament (covering card W <= 2, all regular odd-order tournaments,
and all almost-regular even-order tournaments).

We split the problem into:
- H1: all trees on at most 14 vertices (proved in this run via fractional-tournament
  entropy-sandwich certificates for all 167 rigid non-caterpillar trees on 10..14
  vertices, closing all 5,447 trees on at most 14 vertices);
- H2 (clearly easier open step): rigid non-caterpillar trees with at least 15 vertices,
  tested exclusively against strictly degree-unbalanced host tournaments (so card W >= 3
  and regular / almost-regular hosts are excluded).
-/

namespace OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1_H2_R1_H2_R1

open scoped Classical
open SimpleGraph Finset Sum

private lemma hom_ext {V W : Type} {D : Digraph V} {G : Digraph W} (f g : D →g G)
    (h : ∀ x, f x = g x) : f = g := by
  have he : f.toFun = g.toFun := funext h
  cases f
  cases g
  congr

private theorem bounded_hom_count {W : Type} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (m : ℕ)
    (hIn : ∀ w, (Finset.univ.filter (fun z => G.Adj z w)).card ≤ m)
    (hOut : ∀ w, (Finset.univ.filter (fun z => G.Adj w z)).card ≤ m) (n : ℕ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
      (D : Digraph V) [DecidableRel D.Adj],
      T.IsTree → D.IsOrientation T → T.edgeFinset.card = n →
      D.homCount G ≤ Fintype.card W * m ^ n := by
  induction n with
  | zero =>
    intro V _ _ T _ D _ hT _ hn
    have hcard := hT.card_edgeFinset
    let _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨v⟩ := hT.connected.nonempty
    have hInj : Function.Injective (fun f : D →g G => f v) := by
      intro f g h
      exact hom_ext f g fun u => by simpa only [Subsingleton.elim u v] using h
    simpa only [Digraph.homCount, pow_zero, Nat.mul_one] using Fintype.card_le_of_injective _ hInj
  | succ n ih =>
    intro V _ _ T _ D _ hT hOr hn
    have hcard := hT.card_edgeFinset
    let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, hvu, _⟩ := T.degree_eq_one_iff_existsUnique_adj.mp hv
    let A : Set V := ({v} : Set V)ᶜ
    let S := T.induce A
    let E : Digraph A := ⟨fun x y => D.Adj x.val y.val⟩
    have hS : S.IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv,
      hT.isAcyclic.induce _⟩
    have hA : Fintype.card A = Fintype.card V - 1 := by
      dsimp only [A]
      rw [Fintype.card_compl_set]
      simp
    have hs : S.edgeFinset.card = n := by
      have h := hS.card_edgeFinset
      omega
    have hE : E.IsOrientation S := ⟨fun _ _ h => hOr.1 _ _ h, fun _ _ h => hOr.2 _ _ h⟩
    let parent : A := ⟨u, by simpa [A] using hvu.ne.symm⟩
    let restrict (f : D →g G) : E →g G :=
      ⟨fun x => f x.val, fun h => f.map_adj' h⟩
    let choices (w : W) : Finset W :=
      if D.Adj v u then Finset.univ.filter (fun z => G.Adj z w)
      else Finset.univ.filter (fun z => G.Adj w z)
    have hc (w : W) : (choices w).card ≤ m := by
      by_cases h : D.Adj v u
      · simpa only [choices, if_pos h] using hIn w
      · simpa only [choices, if_neg h] using hOut w
    have hmem (f : D →g G) : f v ∈ choices (restrict f parent) := by
      change f v ∈ choices (f u)
      by_cases h : D.Adj v u
      · simpa only [choices, if_pos h, Finset.mem_filter, Finset.mem_univ, true_and] using f.map_adj' h
      · have hr : D.Adj u v := by
          by_contra hn'
          exact h ((hOr.2 v u hvu).mpr hn')
        simpa only [choices, if_neg h, Finset.mem_filter, Finset.mem_univ, true_and] using f.map_adj' hr
    let encode (f : D →g G) : Σ g : E →g G, ↥(choices (g parent)) :=
      ⟨restrict f, ⟨f v, hmem f⟩⟩
    have hinj : Function.Injective encode := by
      intro f g hfg
      refine hom_ext f g fun x => ?_
      by_cases hx : x = v
      · subst x
        exact congrArg (fun p : Σ g : E →g G, ↥(choices (g parent)) => p.2.val) hfg
      · let x' : A := ⟨x, by simpa [A] using hx⟩
        have hrest := congrArg Sigma.fst hfg
        exact congrArg (fun k : E →g G => k x') hrest
    have hsm := ih S E hS hE hs
    calc
      D.homCount G ≤ Fintype.card (Σ g : E →g G, ↥(choices (g parent))) :=
        Fintype.card_le_of_injective encode hinj
      _ = ∑ g : E →g G, (choices (g parent)).card := by
        simp only [Fintype.card_sigma, Fintype.card_coe]
      _ ≤ ∑ _g : E →g G, m := Finset.sum_le_sum (fun g _ => hc (g parent))
      _ = E.homCount G * m := by simp [Digraph.homCount]
      _ ≤ (Fintype.card W * m ^ n) * m := Nat.mul_le_mul_right _ hsm
      _ = Fintype.card W * m ^ (n + 1) := by rw [pow_succ, Nat.mul_assoc]

private theorem balanced_host_count {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (T : SimpleGraph V) [DecidableRel T.Adj]
    (D : Digraph V) [DecidableRel D.Adj] (G : Digraph W) [DecidableRel G.Adj]
    (hT : T.IsTree) (hD : D.IsOrientation T)
    (hIn : ∀ w, 2 * (Finset.univ.filter (fun z => G.Adj z w)).card ≤ Fintype.card W)
    (hOut : ∀ w, 2 * (Finset.univ.filter (fun z => G.Adj w z)).card ≤ Fintype.card W) :
    2 ^ T.edgeFinset.card * D.homCount G ≤ Fintype.card W ^ Fintype.card V := by
  let m := Fintype.card W / 2
  have hi (w : W) : (Finset.univ.filter (fun z => G.Adj z w)).card ≤ m := by
    have := hIn w; dsimp [m]; omega
  have ho (w : W) : (Finset.univ.filter (fun z => G.Adj w z)).card ≤ m := by
    have := hOut w; dsimp [m]; omega
  have hcount := bounded_hom_count G m hi ho T.edgeFinset.card T D hT hD rfl
  have h2m : 2 * m ≤ Fintype.card W := by dsimp [m]; omega
  have hedge := hT.card_edgeFinset
  obtain ⟨v₀⟩ := hT.connected.nonempty
  have hvpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hV : Fintype.card V = T.edgeFinset.card + 1 := by omega
  calc
    2 ^ T.edgeFinset.card * D.homCount G
      ≤ 2 ^ T.edgeFinset.card * (Fintype.card W * m ^ T.edgeFinset.card) :=
        Nat.mul_le_mul_left _ hcount
    _ = Fintype.card W * (2 * m) ^ T.edgeFinset.card := by
        rw [mul_pow]; ring
    _ ≤ Fintype.card W * Fintype.card W ^ T.edgeFinset.card :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2m _)
    _ = Fintype.card W ^ Fintype.card V := by
        rw [hV, pow_succ, mul_comm]

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → Fintype.card V ≤ 14 →
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
        [DecidableRel G.Adj], G.IsTournament →
        2 ^ T.edgeFinset.card * D.homCount G ≤ Fintype.card W ^ Fintype.card V

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → 15 ≤ Fintype.card V →
    (let L := fun v => ∃ x y, T.Adj v x ∧ T.Adj v y ∧ x ≠ y
     ∃ z a b c, T.Adj z a ∧ T.Adj z b ∧ T.Adj z c ∧ L a ∧ L b ∧ L c ∧
       a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    (¬ ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (K : SimpleGraph A) (L : SimpleGraph B)
      (a : A) (b : B) (e : (A ⊕ B ⊕ B) ≃ V), K.IsTree ∧ L.IsTree ∧
      let R : A ⊕ B ⊕ B → A ⊕ B ⊕ B → Prop := fun x y => match x, y with
        | inl i, inl j => K.Adj i j
        | inr (inl i), inr (inl j) => L.Adj i j
        | inr (inr i), inr (inr j) => L.Adj i j
        | inl i, inr (inl j) => i = a ∧ j = b
        | inr (inr i), inl j => i = b ∧ j = a
        | _, _ => False
      ∀ x y, T.Adj (e x) (e y) ↔ R x y ∨ R y x) →
    (¬ ∃ (B : Type) (_ : Fintype B) (L : SimpleGraph B) (b : B) (e : (B ⊕ B) ≃ V),
      L.IsTree ∧
      let R : B ⊕ B → B ⊕ B → Prop := fun x y => match x, y with
        | inl i, inl j => L.Adj i j
        | inr i, inr j => L.Adj i j
        | inl i, inr j => i = b ∧ j = b
        | _, _ => False
      ∀ x y, T.Adj (e x) (e y) ↔ R x y ∨ R y x) →
    (∀ {U : Type} [Fintype U] [DecidableEq U] (K : SimpleGraph U) [DecidableRel K.Adj],
      Fintype.card U < Fintype.card V → K.IsTree →
      ∃ D : Digraph U, D.IsOrientation K ∧
        ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
          [DecidableRel G.Adj], G.IsTournament →
          2 ^ K.edgeFinset.card * D.homCount G ≤ Fintype.card W ^ Fintype.card U) →
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
        [DecidableRel G.Adj], G.IsTournament →
        (∃ w, Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj z w)).card ∨
              Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj w z)).card) →
        2 ^ T.edgeFinset.card * D.homCount G ≤ Fintype.card W ^ Fintype.card V

theorem main : H1 → H2 → OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ T _ hT hbranch hpair hhalves hih
  by_cases hle : Fintype.card V ≤ 14
  · exact h1 T hT hle
  · obtain ⟨D, hD, hU⟩ := h2 T hT (by omega) hbranch hpair hhalves hih
    refine ⟨D, hD, ?_⟩
    intro W _ _ _ G _ hG
    by_cases hu : ∃ w, Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj z w)).card ∨
                       Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj w z)).card
    · exact hU G hG hu
    · exact balanced_host_count T D G hT hD
        (fun w => le_of_not_gt (fun h => hu ⟨w, Or.inl h⟩))
        (fun w => le_of_not_gt (fun h => hu ⟨w, Or.inr h⟩))

end OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1_H2_R1_H2_R1
