import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Rahpaka

/-!
# Two consequences of the one-coordinate tests

A constant test excludes a closed neighbourhood. A distance projection excludes a
shortest path, using the idea of the Aigner–Fromme path guard (Lu and Peng, Lemma 1).
https://people.math.sc.edu/lu/papers/copnum.pdf#page=3
-/

open SimpleGraph MeynielConjecture

namespace MeynielTests

variable {V : Type} {G : SimpleGraph V} {u v : V}

/-- A finite walk extended by waiting at the last vertex. -/
private lemma advance (p : G.Walk u v) (i : ℕ) :
    Step G (p.getVert i) (p.getVert (i + 1)) := by
  by_cases h : i < p.length
  · exact Or.inr (p.adj_getVert_succ h)
  · exact Or.inl ((p.getVert_of_length_le (i := i) (by omega)).trans
      (p.getVert_of_length_le (i := i + 1) (by omega)).symm)

private lemma height (u x y : V) (h : Step G x y) : G.dist u x ≤ G.dist u y + 1 := by
  rcases h with rfl | h
  · exact Nat.le_succ _
  · have t := h.symm.reachable.dist_triangle_right u
    rwa [dist_eq_one_iff_adj.mpr h.symm] at t

/-- Projecting a neighbour of a path vertex lands within one step of that vertex. -/
private lemma track (hG : G.Connected) (p : G.Walk u v) (short : p.length = G.dist u v)
    (z r : V) (near : Step G z r) (hr : r ∈ p.support) :
    Step G (p.getVert (G.dist u z)) r := by
  have fixed : p.getVert (G.dist u r) = r := by
    obtain ⟨q, t, rfl⟩ := Walk.mem_support_iff_exists_append.mp hr
    rw [Walk.length_append] at short
    have tri := hG.dist_triangle (u := u) (v := r) (w := v)
    have hq := dist_le q
    have ht := dist_le t
    have eq : G.dist u r = q.length := by omega
    simp [eq, Walk.getVert_append]
  have a := height u z r near
  have b := height u r z (near.imp Eq.symm Adj.symm)
  have cases : G.dist u z = G.dist u r ∨ G.dist u z + 1 = G.dist u r ∨
      G.dist u z = G.dist u r + 1 := by omega
  rcases cases with h | h | h
  · exact Or.inl (by rw [h, fixed])
  · have step := advance p (G.dist u z)
    rwa [h, fixed] at step
  · rw [h]
    have step := advance p (G.dist u r)
    rw [fixed] at step
    exact step.imp Eq.symm Adj.symm

end MeynielTests

open MeynielTests

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/MeynielConjecture.meyniel_conjecture.R1.lean#L81
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/MeynielConjecture.meyniel_conjecture.R1.H2.R1.H2.R1.lean#L48
/-- The size condition on the complement bounds both degrees and distances. -/
theorem OMA.solution : OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro V inst G hG ⟨R, ⟨away, _⟩, tests⟩
  constructor
  · intro v
    obtain ⟨s, sub, _, _, size⟩ := tests (fun _ _ => v) (fun _ =>
      ⟨fun _ => v, fun _ => 0, fun _ => Or.inl rfl, fun _ _ _ => Nat.le_succ _, fun _ => rfl⟩)
    have outside : s ⊆ {r | r ≠ v ∧ ¬ G.Adj v r} := by
      intro r hr
      obtain ⟨z, _, hz⟩ := sub hr
      have h : ¬ Step G v r := away _ _ hz 0
      exact ⟨fun e => h (Or.inl e.symm), fun e => h (Or.inr e)⟩
    have count := OMA.R_MeynielConjecture_meyniel_conjecture_R1.ncard_outside G v s outside
    simp only [one_pow, one_mul] at size
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) size
  · intro u v
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    obtain ⟨s, sub, _, _, size⟩ := tests (fun _ z => p.getVert (G.dist u z)) (fun _ =>
      ⟨p.getVert, G.dist u, advance p, height u, fun _ => rfl⟩)
    have outside : s ⊆ {r | r ∉ p.support} := by
      intro r hr mem
      obtain ⟨z, near, hz⟩ := sub hr
      exact (away _ _ hz 0) (track hG p hp z r near mem)
    have le := Set.ncard_le_ncard outside
    have count := OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1.ncard_off_path G p
      (p.isPath_of_length_eq_dist hp)
    simp only [one_pow, one_mul] at size
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) size
