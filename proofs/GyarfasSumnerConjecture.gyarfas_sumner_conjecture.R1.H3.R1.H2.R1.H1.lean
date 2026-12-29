-- Source: https://github.com/lefttosolve/open-math-agents/pull/180241
import OMAReductions.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1_H2_R1

-- Step GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H3.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H3.R1.H2.R1.H1`

Proves the two parts of Gyárfás's BFS-layering reduction. Both rest on one fact: the closed radius-2
ball `B₂(v₀) = {v | G.dist v₀ v ≤ 2}` of a connected host is connected of internal radius at most `2`
(a shortest walk from `v₀` to a vertex of the ball stays inside the ball), so it is `d`-colorable.
1. For `d ≤ 1` the colors form a subsingleton. Color each vertex `v` by its color in `B₂(v)`; an edge
   `u v` cannot exist, since `B₂(u)` would give its two ends different colors.
2. For general `d ≤ c`, the ball is `c`-colorable, covering the layers `k = 0, 1, 2`. Color every vertex
   by the parity of its layer together with its color in that layer; adjacent vertices whose layers
   have equal parity lie in the same layer (`SimpleGraph.Adj.diff_dist_adj`).
-/

open SimpleGraph in
private lemma OMA.ball_colorable {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (hconn : G.Connected)
    (hball : ∀ {U : Type} [Fintype U] (B : SimpleGraph U), B.IsIndContained G →
      B.Connected → (∃ r : U, ∀ w : U, B.dist r w ≤ 2) → B.Colorable d)
    (v₀ : V) : (G.induce {v | G.dist v₀ v ≤ 2}).Colorable d := by
  classical
  have key (w : {v | G.dist v₀ v ≤ 2}) :
      ∃ p : (G.induce {v | G.dist v₀ v ≤ 2}).Walk ⟨v₀, by simp⟩ w, p.length ≤ 2 := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ w
    have hs : ∀ x ∈ p.support, x ∈ {v | G.dist v₀ v ≤ 2} := fun x hx =>
      (dist_le (p.takeUntil x hx)).trans <| (p.length_takeUntil_le_length hx).trans (hp.trans_le w.2)
    exact ⟨p.induce _ hs, ((Walk.length_map _ _).symm.trans <|
      congrArg Walk.length (p.map_induce hs)).trans_le (hp.trans_le w.2)⟩
  choose p hp using key
  exact hball _ ⟨Embedding.induce _⟩
    ((connected_iff_exists_forall_reachable _).2 ⟨_, fun w => (p w).reachable⟩)
    ⟨_, fun w => (dist_le (p w)).trans (hp w)⟩

open SimpleGraph in
theorem OMA.solution :
    OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1_H2_R1.H1 :=
  by
  classical
  refine ⟨fun d hd V _ G hconn hball => ?_, fun G d c hconn hdc hball v₀ hs => ?_⟩
  · have col v := (OMA.ball_colorable G d hconn hball v).some
    have := Fin.subsingleton_iff_le_one.2 hd
    exact ⟨Coloring.mk (fun v => col v ⟨v, by simp⟩) fun {u v} huv _ =>
      (col u).valid (v := ⟨u, by simp⟩) (w := ⟨v, by simp [dist_eq_one_iff_adj.2 huv]⟩) huv
        (Subsingleton.elim _ _)⟩
  · have hall k : (G.induce {v | G.dist v₀ v = k}).Colorable c :=
      if hk : 3 ≤ k then hs k hk else
      ((OMA.ball_colorable G d hconn hball v₀).mono hdc).of_hom
        (G.induceHomOfLE (s' := {v | G.dist v₀ v ≤ 2}) fun x (hx : _ = k) => show _ ≤ 2 by omega).toHom
    let col k := (hall k).some
    refine (Coloring.mk (fun v => (G.dist v₀ v % 2 = 0, col _ ⟨v, rfl⟩))
      fun {u v} huv h => ?_).colorable.mono (by simp)
    obtain ⟨hpar, hcol⟩ := Prod.mk.inj h
    have heq : G.dist v₀ v = G.dist v₀ u := by
      have := huv.diff_dist_adj (u := v₀); rw [eq_iff_iff] at hpar; omega
    have key k (hk : G.dist v₀ v = k) : col _ ⟨v, rfl⟩ = col k ⟨v, hk⟩ := by
      subst hk; rfl
    exact (col _).valid (v := ⟨u, rfl⟩) (w := ⟨v, heq⟩) huv (hcol.trans (key _ heq))
