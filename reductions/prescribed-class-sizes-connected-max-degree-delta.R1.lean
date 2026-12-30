import OMAStatements.S_prescribed_class_sizes_connected_max_degree_delta

-- Reduction prescribed-class-sizes-connected-max-degree-delta.R1 of Kim–Xiang: can every list of class sizes allowed by sK_Δ ⊔ K_m be prescribed for connected graphs of maximum degree Δ?
-- Credit: @yuka30240
-- H1 is Peng and Wu's equitable theorem for degree at least three.
-- H2 is the path and even-cycle base. H3 is the induction step at one degree,
-- allowing low-degree exclusions at a smallest class for recursive reassembly.

namespace OMA.R_prescribed_class_sizes_connected_max_degree_delta_R1

def H1 : Prop :=
  ∀ (r : ℕ), 3 ≤ r →
    ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ r →
      (∀ C : G.ConnectedComponent,
        IsEmpty (G.induce C.supp ≃g (⊤ : SimpleGraph (Fin (r + 1))))) →
      (Odd r → ∀ C : G.ConnectedComponent,
        IsEmpty (G.induce C.supp ≃g completeBipartiteGraph (Fin r) (Fin r))) →
      ∃ c : V → Fin r,
        (∀ u v : V, G.Adj u v → c u ≠ c v) ∧
        (∀ i j : Fin r,
          ((Finset.univ.filter (fun v : V => c v = i)).card : ℤ) -
          ((Finset.univ.filter (fun v : V => c v = j)).card : ℤ) ≤ 1)

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj], G.maxDegree ≤ 2 →
    (∀ C : G.ConnectedComponent, ∀ k : ℕ, 3 ≤ k → Odd k → IsEmpty (G.induce C.supp ≃g SimpleGraph.cycleGraph k)) →
    ∃ c : V → Fin 2, (∀ u v : V, G.Adj u v → c u ≠ c v) ∧
      ∀ i j : Fin 2, ((Finset.univ.filter (fun v => c v = i)).card : ℤ) -
        ((Finset.univ.filter (fun v => c v = j)).card : ℤ) ≤ 1

def H3 : Prop :=
  let Good := fun D : ℕ =>
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.maxDegree ≤ D →
    (∀ C : G.ConnectedComponent, IsEmpty (G.induce C.supp ≃g (⊤ : SimpleGraph (Fin (D+1))))) →
    (D = 2 → ∀ C : G.ConnectedComponent, ∀ k : ℕ, 3 ≤ k → Odd k → IsEmpty (G.induce C.supp ≃g SimpleGraph.cycleGraph k)) →
    ∀ s m r : ℕ, Fintype.card V = D*s+m → m < D →
    (Odd D → r = D → m = 0 → ∀ C : G.ConnectedComponent, IsEmpty (G.induce C.supp ≃g completeBipartiteGraph (Fin D) (Fin D))) →
    ∀ b : Fin r → ℕ, (∀ j, 0 < b j) → ∑ j, b j = Fintype.card V →
    (∀ j, b j ≤ s+1) → (Finset.univ.filter fun j => b j = s+1).card ≤ m →
    ∀ (T : Finset V) (R : Fin r), T.card ≤ 2*(D-1) → (∀ x ∈ T, G.degree x + 2 ≤ D) →
    (T.Nonempty → D < r ∧ b R + 2 ≤ s ∧ ∀ j, b R ≤ b j) →
    ∃ I : Fin r → Finset V, OMA.S_prescribed_class_sizes_connected_max_degree_delta.IsBColoring G b I ∧ Disjoint (I R) T
  ∀ D : ℕ, 2 ≤ D → (∀ q : ℕ, 2 ≤ q → q < D → Good q) →
    (∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj], G.maxDegree ≤ D →
      (∀ C : G.ConnectedComponent, IsEmpty (G.induce C.supp ≃g (⊤ : SimpleGraph (Fin (D+1))))) →
      (D = 2 → ∀ C : G.ConnectedComponent, ∀ k : ℕ, 3 ≤ k → Odd k → IsEmpty (G.induce C.supp ≃g SimpleGraph.cycleGraph k)) →
      (Odd D → ∀ C : G.ConnectedComponent, IsEmpty (G.induce C.supp ≃g completeBipartiteGraph (Fin D) (Fin D))) →
      ∃ c : V → Fin D, (∀ u v : V, G.Adj u v → c u ≠ c v) ∧
      ∀ i j : Fin D, ((Finset.univ.filter (fun v => c v = i)).card : ℤ) -
        ((Finset.univ.filter (fun v => c v = j)).card : ℤ) ≤ 1) → Good D

theorem main : H1 → H2 → H3 → type_of% @OMA.S_prescribed_class_sizes_connected_max_degree_delta.main := by
  intro hhigh htwo hstep
  let Good := fun D : ℕ =>
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.maxDegree ≤ D →
    (∀ C : G.ConnectedComponent, IsEmpty (G.induce C.supp ≃g (⊤ : SimpleGraph (Fin (D+1))))) →
    (D = 2 → ∀ C : G.ConnectedComponent, ∀ k : ℕ, 3 ≤ k → Odd k → IsEmpty (G.induce C.supp ≃g SimpleGraph.cycleGraph k)) →
    ∀ s m r : ℕ, Fintype.card V = D*s+m → m < D →
    (Odd D → r = D → m = 0 → ∀ C : G.ConnectedComponent, IsEmpty (G.induce C.supp ≃g completeBipartiteGraph (Fin D) (Fin D))) →
    ∀ b : Fin r → ℕ, (∀ j, 0 < b j) → ∑ j, b j = Fintype.card V →
    (∀ j, b j ≤ s+1) → (Finset.univ.filter fun j => b j = s+1).card ≤ m →
    ∀ (T : Finset V) (R : Fin r), T.card ≤ 2*(D-1) → (∀ x ∈ T, G.degree x + 2 ≤ D) →
    (T.Nonempty → D < r ∧ b R + 2 ≤ s ∧ ∀ j, b R ≤ b j) →
    ∃ I : Fin r → Finset V, OMA.S_prescribed_class_sizes_connected_max_degree_delta.IsBColoring G b I ∧ Disjoint (I R) T
  have hall (D : ℕ) (hD : 2 ≤ D) : Good D := by
    induction D using Nat.strong_induction_on with
    | h D ih =>
      apply hstep D hD (fun q hq hlt => ih q hlt hq)
      intro W _ _ F _ hdeg hcl hcy hbi
      by_cases he : D = 2
      · subst D
        exact htwo F hdeg (hcy rfl)
      · exact hhigh D (by omega) F hdeg hcl hbi
  intro V _ G _ D s m conn maxD _ notTop notCycle notBi card rem r b pos total small large
  have hD : 2 ≤ D := by
    by_contra! h
    apply notTop
    apply G.eq_top_iff_forall_ne_adj.mpr
    intro x y hxy
    have hwalk : ∀ {a b : V}, G.Walk a b → a = b ∨ G.Adj a b := by
      intro a b p
      induction p with
      | nil => exact Or.inl rfl
      | @cons i j k hij _ ih =>
        rcases ih with rfl | hjk
        · exact Or.inr hij
        · have hle := G.degree_le_maxDegree j
          apply Or.inl
          exact Finset.card_le_one.mp (show (G.neighborFinset j).card ≤ 1 by
            rw [G.card_neighborFinset_eq_degree]; omega)
            i ((G.mem_neighborFinset j _).mpr hij.symm) k ((G.mem_neighborFinset j _).mpr hjk)
    exact (hwalk (conn x y).some).resolve_left hxy
  have hr : 0 < r := by
    by_contra! h
    have : r = 0 := by omega
    subst r
    have : Nonempty V := conn.nonempty
    have hp : 0 < Fintype.card V := Fintype.card_pos
    simp at total
    omega
  -- Source: https://doi.org/10.5281/zenodo.25153755, SpecGate.isoSelfOfConnected
  -- Credit: Qian Peng and Peiwei Wu, adapted to this graph.
  let e (C : G.ConnectedComponent) : G.induce C.supp ≃g G :=
    { toFun := fun x => x.1
      invFun := fun v => ⟨v, by
        induction C using SimpleGraph.ConnectedComponent.ind with
        | h u =>
          change G.connectedComponentMk v = G.connectedComponentMk u
          exact SimpleGraph.ConnectedComponent.eq.mpr (conn v u)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hcl (C : G.ConnectedComponent) :
      IsEmpty (G.induce C.supp ≃g (⊤ : SimpleGraph (Fin (D+1)))) := by
    constructor
    intro iso
    apply notTop
    apply G.eq_top_iff_forall_ne_adj.mpr
    intro x y ne
    let f := (e C).symm.trans iso
    exact f.map_rel_iff.mp (show (⊤ : SimpleGraph (Fin (D+1))).Adj (f x) (f y) from
      f.injective.ne ne)
  obtain ⟨I, hI, _⟩ := hall D hD G maxD.le hcl
    (fun _ C k hk odd => ⟨fun iso => (notCycle k hk odd).false ((e C).symm.trans iso)⟩)
    s m r card rem (fun odd _ _ C => ⟨fun iso => (notBi odd).false ((e C).symm.trans iso)⟩)
    b pos total small large ∅ ⟨0,hr⟩ (by simp) (by simp) (by simp)
  exact ⟨I, hI⟩


end OMA.R_prescribed_class_sizes_connected_max_degree_delta_R1

