import OMAReductions.R_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1

/-! Bound independence by counting incidences and maximize the cycle length. -/
namespace OMA.R_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H1_R1
open OMA.S_opg_hamiltonian_cycles_in_line_graphs Finset

/-- Start with a cycle of length at least four. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsKConnected G 4 →
    ∃ (x : V) (C : G.Walk x x), C.IsCycle ∧ 4 ≤ C.length ∧ C.length ≤ Fintype.card V

/-- Either extend a nonspanning cycle or find four independent vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsKConnected G 4 →
    ∀ (x : V) (C : G.Walk x x), C.IsCycle → 4 ≤ C.length → C.length < Fintype.card V →
    (∃ (y : V) (D : G.Walk y y), D.IsCycle ∧ C.length < D.length ∧ D.length ≤ Fintype.card V) ∨
    ∃ S : Finset V, 4 ≤ S.card ∧ ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b

lemma count {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (claw : ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c)
    (low : ∀ v, 4 ≤ (G.neighborSet v).ncard)
    (S : Finset V) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) :
    S.card * 4 ≤ (Sᶜ).card * 2 := by
  classical
  have left (x) (hx : x ∈ S) : 4 ≤ ((Sᶜ).bipartiteAbove G.Adj x).card := by
    have eq : (↑((Sᶜ).bipartiteAbove G.Adj x) : Set V) = G.neighborSet x := by
      ext y
      simp only [mem_coe, mem_bipartiteAbove, mem_compl, SimpleGraph.mem_neighborSet]
      exact ⟨And.right, fun h => ⟨fun hy => ind x hx y hy h, h⟩⟩
    rw [← Set.ncard_coe_finset, eq]
    exact low x
  have right (y : V) : (S.bipartiteBelow G.Adj y).card ≤ 2 := by
    by_contra! h
    obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := two_lt_card.mp h
    rw [mem_bipartiteBelow] at ha hb hc
    obtain ⟨as', ay⟩ := ha
    obtain ⟨bs, by'⟩ := hb
    obtain ⟨cs, cy⟩ := hc
    rcases claw y a b c ay.symm by'.symm cy.symm ab ac bc with h | h | h
    · exact ind a as' b bs h
    · exact ind a as' c cs h
    · exact ind b bs c cs h
  calc
    _ = ∑ _x ∈ S, (4 : ℕ) := by simp
    _ ≤ ∑ x ∈ S, ((Sᶜ).bipartiteAbove G.Adj x).card := sum_le_sum left
    _ = ∑ y ∈ Sᶜ, (S.bipartiteBelow G.Adj y).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
    _ ≤ ∑ _y ∈ Sᶜ, (2 : ℕ) := sum_le_sum fun y _ => right y
    _ = _ := by simp

theorem main : H1 → H2 → OMA.R_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1.H1 := by
  classical
  intro seed extend V _ _ G small _ conn _ claw low _ _
  let L := (range (Fintype.card V + 1)).filter fun m =>
    4 ≤ m ∧ ∃ (x : V) (C : G.Walk x x), C.IsCycle ∧ C.length = m
  obtain ⟨v, B, hb, h4, hle⟩ := seed V G conn
  have ne : L.Nonempty := ⟨B.length, mem_filter.mpr
    ⟨mem_range.mpr (by omega), h4, v, B, hb, rfl⟩⟩
  obtain ⟨m, hm, maxL⟩ := exists_max_image L (fun j => j) ne
  obtain ⟨bound, start, x, C, hc, rfl⟩ := mem_filter.mp hm
  have upper := mem_range.mp bound
  by_cases full : C.length = Fintype.card V
  · exact fun _ => ⟨x, C, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
      ⟨hc, full⟩⟩
  rcases extend V G conn x C hc start (by omega) with ⟨y,D,hd,lt,le⟩ | ⟨S,hs,ind⟩
  · exact False.elim (lt.not_ge (maxL D.length (mem_filter.mpr
      ⟨mem_range.mpr (by omega), by omega, y,D,hd,rfl⟩)))
  · have edges := count G claw low S ind
    have total := card_add_card_compl S
    omega

end OMA.R_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H1_R1

