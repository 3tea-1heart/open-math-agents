import OMAStatements.S_arxiv_2502_04540

/-!
# Reduce arxiv-2502.04540 by lowering to Type and splitting finite, 2-generated, and higher-rank infinite groups

Lowers any finitely presented group `G` across universes via `Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup`,
transports weak and strong cop-number winning strategies across Cayley graph isomorphisms, and
splits the cop-number dichotomies into finite groups (`H1`), infinite groups with at most `2`
generators (`H2`), and infinite groups with at least `3` generators (`H3`).
-/

namespace OMA.R_arxiv_2502_04540_R3

open OMA.S_arxiv_2502_04540

private theorem dist_iso_le {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (ψ : G₁ ≃g G₂) (u v : A) : G₂.dist (ψ u) (ψ v) ≤ G₁.dist u v := by
  by_cases hr : G₁.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    rw [← hp]
    simpa [SimpleGraph.Walk.length_map] using G₂.dist_le (p.map ψ.toHom)
  · have hr2 : ¬ G₂.Reachable (ψ u) (ψ v) := fun ⟨q⟩ => hr ⟨by
      simpa [ψ.symm_apply_apply] using q.map ψ.symm.toHom⟩
    rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hr2)]
    exact Nat.zero_le _

private theorem dist_iso {V W : Type*} {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (φ : Γ ≃g Δ) (x y : V) : Δ.dist (φ x) (φ y) = Γ.dist x y :=
  le_antisymm (dist_iso_le φ x y) (by simpa [φ.symm_apply_apply] using dist_iso_le φ.symm (φ x) (φ y))

private theorem mapMove_pos {V W : Type*} {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (φ : Γ ≃g Δ) (start : V) (moves : ℕ → Move Γ) :
    ∀ t : ℕ, position (φ start) (fun n => ⟨φ (moves n).departure, φ (moves n).arrival,
      (moves n).walk.map φ.toHom⟩) t = φ (position start moves t) := by
  intro t
  cases t with
  | zero => rfl
  | succ n => rfl

private theorem legalMoves_iso {V W : Type*} {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (φ : Γ ≃g Δ) {speed : ℕ} {start : V} {moves : ℕ → Move Γ}
    (h : LegalMoves speed start moves) :
    LegalMoves speed (φ start) (fun n => ⟨φ (moves n).departure, φ (moves n).arrival,
      (moves n).walk.map φ.toHom⟩) := by
  intro t
  rcases h t with ⟨hdep, hlen⟩
  refine ⟨?_, ?_⟩
  · rw [mapMove_pos φ start moves t]; dsimp only; rw [hdep]
  · simpa using hlen

private theorem hasWinningStrategy_iso {V W : Type*} {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (φ : Γ ≃g Δ) {k : ℕ} {base : V} {copSpeed robberSpeed reach R : ℕ}
    (h : HasWinningStrategy Γ k base copSpeed robberSpeed reach R) :
    HasWinningStrategy Δ k (φ base) copSpeed robberSpeed reach R := by
  rcases h with ⟨s, hs⟩
  let mapF : Move Γ → Move Δ := fun m => ⟨φ m.departure, φ m.arrival, m.walk.map φ.toHom⟩
  let mapB : Move Δ → Move Γ := fun m => ⟨φ.symm m.departure, φ.symm m.arrival, m.walk.map φ.symm.toHom⟩
  refine ⟨{
    initial := fun i => φ (s.initial i)
    move := fun start hist i => mapF (s.move (φ.symm start) (hist.map mapB) i) }, ?_⟩
  intro start robber hrob
  have hrob' : LegalMoves robberSpeed (φ.symm start) (fun t => mapB (robber t)) :=
    legalMoves_iso φ.symm hrob
  have hres := hs (φ.symm start) (fun t => mapB (robber t)) hrob'
  have hlist : ∀ t, ((List.range t).map robber).map mapB = (List.range t).map (fun n => mapB (robber n)) := by
    intro t; simp [List.map_map, Function.comp_def]
  have hcops_eq : ∀ i, (fun t => mapF (s.move (φ.symm start) (((List.range t).map robber).map mapB) i)) =
      (fun t => mapF (s.move (φ.symm start) ((List.range t).map (fun n => mapB (robber n))) i)) := by
    intro i; funext t; rw [hlist t]
  refine ⟨?_, ?_⟩
  · intro i
    change LegalMoves copSpeed (φ (s.initial i))
      (fun t => mapF (s.move (φ.symm start) (((List.range t).map robber).map mapB) i))
    rw [hcops_eq i]
    exact legalMoves_iso φ (hres.1 i)
  · rcases hres.2 with hcap | hdef
    · left
      rcases hcap with ⟨t, i, h1 | h2⟩
      · refine ⟨t, i, Or.inl ?_⟩
        rcases h1 with ⟨x, hx, hdist⟩
        refine ⟨φ x, ?_, ?_⟩
        · change φ x ∈ (mapF (s.move (φ.symm start) (((List.range t).map robber).map mapB) i)).walk.support
          rw [hlist t]
          simpa [mapF, SimpleGraph.Walk.support_map] using List.mem_map_of_mem (f := φ) hx
        · have hpos : position (φ.symm start) (fun n => mapB (robber n)) t = φ.symm (position start robber t) :=
            mapMove_pos φ.symm start robber t
          rw [hpos] at hdist
          have hd : Δ.dist (φ x) (position start robber t) = Γ.dist x (φ.symm (position start robber t)) := by
            simpa [φ.apply_symm_apply] using dist_iso φ x (φ.symm (position start robber t))
          omega
      · refine ⟨t, i, Or.inr ?_⟩
        rcases h2 with ⟨x, hx, hdist⟩
        have hx' : x ∈ (robber t).walk.support.map φ.symm := by
          simpa [mapB, SimpleGraph.Walk.support_map] using hx
        rcases List.mem_map.mp hx' with ⟨y, hy, rfl⟩
        refine ⟨y, hy, ?_⟩
        change Δ.dist (mapF (s.move (φ.symm start) (((List.range t).map robber).map mapB) i)).arrival y ≤ reach
        rw [hlist t]
        have hd : Δ.dist (φ (s.move (φ.symm start) ((List.range t).map (fun n => mapB (robber n))) i).arrival) y =
            Γ.dist (s.move (φ.symm start) ((List.range t).map (fun n => mapB (robber n))) i).arrival (φ.symm y) := by
          simpa [φ.apply_symm_apply] using
            dist_iso φ (s.move (φ.symm start) ((List.range t).map (fun n => mapB (robber n))) i).arrival (φ.symm y)
        change Δ.dist (φ (s.move (φ.symm start) ((List.range t).map (fun n => mapB (robber n))) i).arrival) y ≤ reach
        rw [hd]
        exact hdist
    · right
      rcases hdef with ⟨T, hT⟩
      refine ⟨T, fun t ht y hy => ?_⟩
      have hy' : φ.symm y ∈ (mapB (robber t)).walk.support := by
        simpa [mapB, SimpleGraph.Walk.support_map] using List.mem_map_of_mem (f := φ.symm) hy
      have hgt := hT t ht (φ.symm y) hy'
      have hd : Δ.dist (φ base) y = Γ.dist base (φ.symm y) := by
        simpa [φ.apply_symm_apply] using dist_iso φ base (φ.symm y)
      omega

private theorem weakWin_iso {V W : Type*} {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (φ : Γ ≃g Δ) {k : ℕ} (h : WeakWin Γ k) : WeakWin Δ k := by
  refine ⟨h.1, fun base => ?_⟩
  rcases h.2 (φ.symm base) with ⟨cs, r, hcs, hr, hst⟩
  refine ⟨cs, r, hcs, hr, fun rs R hrs hR => ?_⟩
  simpa [φ.apply_symm_apply] using hasWinningStrategy_iso φ (hst rs R hrs hR)

private theorem strongWin_iso {V W : Type*} {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (φ : Γ ≃g Δ) {k : ℕ} (h : StrongWin Γ k) : StrongWin Δ k := by
  refine ⟨h.1, fun base => ?_⟩
  rcases h.2 (φ.symm base) with ⟨cs, hcs, hst⟩
  refine ⟨cs, hcs, fun rs hrs => ?_⟩
  rcases hst rs hrs with ⟨r, hr, hst'⟩
  refine ⟨r, hr, fun R hR => ?_⟩
  simpa [φ.apply_symm_apply] using hasWinningStrategy_iso φ (hst' R hR)

private theorem cayley_iso {G H : Type*} [Group G] [Group H] (e : G ≃* H) (S : Finset G) :
    Nonempty (cayleyGraph S ≃g cayleyGraph (S.map e.toEquiv.toEmbedding)) :=
  ⟨{ toEquiv := e.toEquiv
     map_rel_iff' := by
      intro x y
      simp only [cayleyGraph, Finset.mem_map_equiv, MulEquiv.toEquiv_eq_coe]
      simp [← map_inv, ← map_mul] }⟩

/-- Weak and strong cop-number dichotomies for finite groups in `Type`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Group.IsFinitelyPresented G] [Finite G] (S : Finset G),
    Subgroup.closure (S : Set G) = ⊤ →
    (WeakWin (cayleyGraph S) 1 ∨ ¬ ∃ k, WeakWin (cayleyGraph S) k) ∧
      (StrongWin (cayleyGraph S) 1 ∨ ¬ ∃ k, StrongWin (cayleyGraph S) k)

/-- Weak and strong cop-number dichotomies for infinite finitely presented groups with `|S| ≤ 2`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Group.IsFinitelyPresented G] [Infinite G] (S : Finset G),
    S.card ≤ 2 → Subgroup.closure (S : Set G) = ⊤ →
    (WeakWin (cayleyGraph S) 1 ∨ ¬ ∃ k, WeakWin (cayleyGraph S) k) ∧
      (StrongWin (cayleyGraph S) 1 ∨ ¬ ∃ k, StrongWin (cayleyGraph S) k)

/-- Weak and strong cop-number dichotomies for infinite finitely presented groups with `3 ≤ |S|`. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Group.IsFinitelyPresented G] [Infinite G] (S : Finset G),
    3 ≤ S.card → Subgroup.closure (S : Set G) = ⊤ →
    (WeakWin (cayleyGraph S) 1 ∨ ¬ ∃ k, WeakWin (cayleyGraph S) k) ∧
      (StrongWin (cayleyGraph S) 1 ∨ ¬ ∃ k, StrongWin (cayleyGraph S) k)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2502_04540.main := by
  intro h1 h2 h3 G _ _ S hS
  obtain ⟨n, s, _, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  have _ : Group.IsFinitelyPresented (PresentedGroup s) := Group.IsFinitelyPresented.equiv e
  set S' := S.map e.toEquiv.toEmbedding
  have hS' : Subgroup.closure (S' : Set (PresentedGroup s)) = ⊤ := by
    have : (S' : Set (PresentedGroup s)) = (e : G →* PresentedGroup s) '' (S : Set G) := by
      ext x; simp [S']
    rw [this, ← MonoidHom.map_closure, hS]
    exact Subgroup.map_top_of_surjective _ e.surjective
  obtain ⟨iso⟩ := cayley_iso e S
  have hres : (WeakWin (cayleyGraph S') 1 ∨ ¬ ∃ k, WeakWin (cayleyGraph S') k) ∧
      (StrongWin (cayleyGraph S') 1 ∨ ¬ ∃ k, StrongWin (cayleyGraph S') k) := by
    by_cases hfin : Finite (PresentedGroup s)
    · exact h1 (PresentedGroup s) S' hS'
    · have _ : Infinite (PresentedGroup s) := not_finite_iff_infinite.mp hfin
      by_cases h2c : S'.card ≤ 2
      · exact h2 (PresentedGroup s) S' h2c hS'
      · exact h3 (PresentedGroup s) S' (by omega) hS'
  refine ⟨?_, ?_⟩
  · rcases hres.1 with hw | hw
    · exact Or.inl (weakWin_iso iso.symm hw)
    · exact Or.inr fun ⟨k, hk⟩ => hw ⟨k, weakWin_iso iso hk⟩
  · rcases hres.2 with hw | hw
    · exact Or.inl (strongWin_iso iso.symm hw)
    · exact Or.inr fun ⟨k, hk⟩ => hw ⟨k, strongWin_iso iso hk⟩

end OMA.R_arxiv_2502_04540_R3
