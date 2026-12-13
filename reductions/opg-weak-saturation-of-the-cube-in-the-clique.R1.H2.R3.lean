import OMAReductions.R_opg_weak_saturation_of_the_cube_in_the_clique_R1

/-!
# Unconditional Minimum-Degree Lower Bound (`δ(G) ≥ 2`) and `8 ≤ n ≤ 13` vs. `n ≥ 14` Frontier Split for Weak `Q₃`-Saturation (`R1.H2`)

Unconditionally proves that every weakly `Q₃`-saturated graph `G` on `n ≥ 8` vertices satisfies
minimum degree at least `2` (`∀ v : Fin n, ∃ u w : Fin n, u ≠ w ∧ G.Adj v u ∧ G.Adj v w`):
1. Every vertex of `Q₃` has degree `3`, so in any `IsCubeCompletingStep before after` adding edge
   `{a, b}`, both endpoints `a` and `b` already have two distinct neighbors in `before`.
2. By induction along the saturation sequence `stage 0 = G, ..., stage steps = ⊤`, any vertex `v`
   with at most one neighbor in `G` can never be an endpoint of a newly added edge, so its
   neighborhood stays unchanged up to `⊤`, contradicting `n ≥ 8`.

Splits `opg-weak-saturation-of-the-cube-in-the-clique.R1.H2` cleanly along the known computational
frontier into:
- `H1`: finite range `8 ≤ n ≤ 13` with minimum degree at least `2`;
- `H2`: open asymptotic frontier `14 ≤ n` with minimum degree at least `2`.
-/

namespace OMA.R_opg_weak_saturation_of_the_cube_in_the_clique_R1_H2_R3

open OMA.S_opg_weak_saturation_of_the_cube_in_the_clique

private lemma flip_adj (x : CubeVertex) (j : Fin 3) :
    cube.Adj x (fun k => if k = j then !(x k) else x k) := by
  have hne : x ≠ (fun k => if k = j then !(x k) else x k) := by
    intro h
    have hj := congrFun h j
    simp at hj
  refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl ?_⟩
  refine ⟨j, by simp, fun k hk => ?_⟩
  by_contra hkj
  simp [hkj] at hk

private lemma cube_two_other_neighbors (x y : CubeVertex) (hxy : cube.Adj x y) :
    ∃ z₁ z₂ : CubeVertex, z₁ ≠ z₂ ∧ z₁ ≠ y ∧ z₂ ≠ y ∧ cube.Adj x z₁ ∧ cube.Adj x z₂ := by
  have hrel : (∃! i : Fin 3, x i ≠ y i) := by
    rcases (SimpleGraph.fromRel_adj _ _ _).mp hxy with ⟨_, h1 | h2⟩
    · exact h1
    · obtain ⟨i, hi, huniq⟩ := h2
      exact ⟨i, hi.symm, fun j hj => huniq j hj.symm⟩
  obtain ⟨i₀, _, huniq⟩ := hrel
  have hother : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ i₁ ≠ i₀ ∧ i₂ ≠ i₀ := by
    fin_cases i₀
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  obtain ⟨i₁, i₂, h12, h10, h20⟩ := hother
  let z₁ : CubeVertex := fun k => if k = i₁ then !(x k) else x k
  let z₂ : CubeVertex := fun k => if k = i₂ then !(x k) else x k
  have hz12 : z₁ ≠ z₂ := by
    intro h
    have := congrFun h i₁
    simp [z₁, z₂, h12] at this
  have hxy1 : x i₁ = y i₁ := by
    by_contra hne
    exact h10 (huniq i₁ hne)
  have hxy2 : x i₂ = y i₂ := by
    by_contra hne
    exact h20 (huniq i₂ hne)
  have hz1y : z₁ ≠ y := by
    intro h
    have := congrFun h i₁
    simp [z₁, ← hxy1] at this
  have hz2y : z₂ ≠ y := by
    intro h
    have := congrFun h i₂
    simp [z₂, ← hxy2] at this
  exact ⟨z₁, z₂, hz12, hz1y, hz2y, flip_adj x i₁, flip_adj x i₂⟩

private lemma step_endpoints_have_two_neighbors {n : ℕ} {before after : SimpleGraph (Fin n)}
    (hstep : IsCubeCompletingStep before after) :
    ∀ v : Fin n, (∃ w, after.Adj v w ∧ ¬ before.Adj v w) →
      ∃ u₁ u₂ : Fin n, u₁ ≠ u₂ ∧ before.Adj v u₁ ∧ before.Adj v u₂ := by
  obtain ⟨a, b, hab, _, hiff, f, hfadj, x, y, hxy, hfx, hfy⟩ := hstep
  intro v ⟨w, haw, hnbw⟩
  have hvw : (v = a ∧ w = b) ∨ (v = b ∧ w = a) := by
    rcases (hiff v w).mp haw with h | h
    · exact absurd h hnbw
    · exact h
  rcases hvw with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · obtain ⟨z₁, z₂, h12, h1y, h2y, hxz1, hxz2⟩ := cube_two_other_neighbors x y hxy
    have ha1 : after.Adj (f x) (f z₁) := hfadj x z₁ hxz1
    have ha2 : after.Adj (f x) (f z₂) := hfadj x z₂ hxz2
    have hb1 : before.Adj (f x) (f z₁) := by
      rcases (hiff (f x) (f z₁)).mp ha1 with h | ⟨_, hEq⟩ | ⟨hEq, _⟩
      · exact h
      · exact absurd (f.injective (hEq.trans hfy.symm)) h1y
      · exact absurd (hfx.symm.trans hEq) hab
    have hb2 : before.Adj (f x) (f z₂) := by
      rcases (hiff (f x) (f z₂)).mp ha2 with h | ⟨_, hEq⟩ | ⟨hEq, _⟩
      · exact h
      · exact absurd (f.injective (hEq.trans hfy.symm)) h2y
      · exact absurd (hfx.symm.trans hEq) hab
    rw [← hfx]
    exact ⟨f z₁, f z₂, fun h => h12 (f.injective h), hb1, hb2⟩
  · obtain ⟨z₁, z₂, h12, h1x, h2x, hyz1, hyz2⟩ := cube_two_other_neighbors y x hxy.symm
    have ha1 : after.Adj (f y) (f z₁) := hfadj y z₁ hyz1
    have ha2 : after.Adj (f y) (f z₂) := hfadj y z₂ hyz2
    have hb1 : before.Adj (f y) (f z₁) := by
      rcases (hiff (f y) (f z₁)).mp ha1 with h | ⟨hEq, _⟩ | ⟨_, hEq⟩
      · exact h
      · exact absurd (hfy.symm.trans hEq) hab.symm
      · exact absurd (f.injective (hEq.trans hfx.symm)) h1x
    have hb2 : before.Adj (f y) (f z₂) := by
      rcases (hiff (f y) (f z₂)).mp ha2 with h | ⟨hEq, _⟩ | ⟨_, hEq⟩
      · exact h
      · exact absurd (hfy.symm.trans hEq) hab.symm
      · exact absurd (f.injective (hEq.trans hfx.symm)) h2x
    rw [← hfy]
    exact ⟨f z₁, f z₂, fun h => h12 (f.injective h), hb1, hb2⟩

private lemma min_deg_two_of_weaklyCubeSaturated {n : ℕ} (hn : 8 ≤ n)
    {G : SimpleGraph (Fin n)} (hG : IsWeaklyCubeSaturated G) :
    ∀ v : Fin n, ∃ u₁ u₂ : Fin n, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ := by
  obtain ⟨steps, stage, h0, hlast, hsteps⟩ := hG
  intro v
  by_contra hno
  have hinv : ∀ k (hk : k ≤ steps), ∀ w : Fin n, (stage ⟨k, by omega⟩).Adj v w ↔ G.Adj v w := by
    intro k
    induction k with
    | zero =>
      intro _ w
      have hst : stage ⟨0, by omega⟩ = G := h0
      rw [hst]
    | succ k ih =>
      intro hk w
      have hprev := ih (by omega)
      have hstep := hsteps ⟨k, by omega⟩
      have hnotnew : ∀ z : Fin n, (stage ⟨k + 1, by omega⟩).Adj v z → (stage ⟨k, by omega⟩).Adj v z := by
        intro z hz
        by_contra hnz
        obtain ⟨u₁, u₂, h12, hu1, hu2⟩ := step_endpoints_have_two_neighbors hstep v ⟨z, hz, hnz⟩
        exact hno ⟨u₁, u₂, h12, (hprev u₁).mp hu1, (hprev u₂).mp hu2⟩
      constructor
      · intro hw
        exact (hprev w).mp (hnotnew w hw)
      · intro hw
        have hkw : (stage ⟨k, by omega⟩).Adj v w := (hprev w).mpr hw
        obtain ⟨_, _, _, _, hiff, _⟩ := hstep
        exact (hiff v w).mpr (Or.inl hkw)
  have htop : ∀ w : Fin n, (⊤ : SimpleGraph (Fin n)).Adj v w ↔ G.Adj v w := by
    intro w
    have h := hinv steps le_rfl w
    have hfl : (⟨steps, by omega⟩ : Fin (steps + 1)) = Fin.last steps := rfl
    rwa [hfl, hlast] at h
  have hpick : ∃ u₁ u₂ : Fin n, u₁ ≠ u₂ ∧ v ≠ u₁ ∧ v ≠ u₂ := by
    by_cases h0v : v.val = 0
    · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩,
        fun h => by have := congrArg Fin.val h; simp at this,
        fun h => by have := congrArg Fin.val h; simp at this; omega,
        fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    · by_cases h1v : v.val = 1
      · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩,
          fun h => by have := congrArg Fin.val h; simp at this,
          fun h => by have := congrArg Fin.val h; simp at this; omega,
          fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
          fun h => by have := congrArg Fin.val h; simp at this,
          fun h => by have := congrArg Fin.val h; simp at this; omega,
          fun h => by have := congrArg Fin.val h; simp at this; omega⟩
  obtain ⟨u₁, u₂, h12, hv1, hv2⟩ := hpick
  exact hno ⟨u₁, u₂, h12, (htop u₁).mp hv1, (htop u₂).mp hv2⟩

/-- Finite frontier `8 ≤ n ≤ 13` with minimum degree at least `2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 13 → ∀ G : SimpleGraph (Fin n),
    IsWeaklyCubeSaturated G →
    (∀ v : Fin n, ∃ u₁ u₂ : Fin n, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂) →
    proposedValue n ≤ G.edgeSet.ncard

/-- Open asymptotic frontier `14 ≤ n` with minimum degree at least `2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 14 ≤ n → ∀ G : SimpleGraph (Fin n),
    IsWeaklyCubeSaturated G →
    (∀ v : Fin n, ∃ u₁ u₂ : Fin n, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂) →
    proposedValue n ≤ G.edgeSet.ncard

theorem main : H1 → H2 → OMA.R_opg_weak_saturation_of_the_cube_in_the_clique_R1.H2 := by
  intro h1 h2 n hn G hG
  have hdeg := min_deg_two_of_weaklyCubeSaturated hn hG
  by_cases h13 : n ≤ 13
  · exact h1 n hn h13 G hG hdeg
  · exact h2 n (by omega) G hG hdeg

end OMA.R_opg_weak_saturation_of_the_cube_in_the_clique_R1_H2_R3
