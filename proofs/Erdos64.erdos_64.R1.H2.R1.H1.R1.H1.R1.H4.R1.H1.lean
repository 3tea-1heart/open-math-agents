import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1_H4_R1

-- Step Erdos64.erdos_64.R1.H2.R1.H1.R1.H1.R1.H4.R1.H1: hypothesis H1 of reduction Erdos64.erdos_64.R1.H2.R1.H1.R1.H1.R1.H4.R1
-- Credit: @thatoneguy006
-- Two-step neighbors of adjacent vertices are disjoint by the five-walk condition.

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro V G _ _ hn hc hd _ _ h4 h5
  classical
  let N := G.neighborFinset
  let S (a : V) := (N a).biUnion fun b => (N b).erase a
  have size (a : V) : (N a).card = 3 := by simpa [N] using hd a
  have six (a : V) : (S a).card = 6 := by
    have apart : (↑(N a) : Set V).PairwiseDisjoint (fun b => (N b).erase a) := by
      intro b hb c hc' ne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨hxa, hbx⟩ := Finset.mem_erase.mp hx
      obtain ⟨_, hcx⟩ := Finset.mem_erase.mp hy
      have hab := (G.mem_neighborFinset a b).mp hb
      have hac := (G.mem_neighborFinset a c).mp hc'
      exact ne ((h4 b x c a ((G.mem_neighborFinset b x).mp hbx)
        ((G.mem_neighborFinset c x).mp hcx).symm hac.symm hab).resolve_right hxa)
    unfold S
    rw [Finset.card_biUnion apart]
    calc
      _ = ∑ _b ∈ N a, (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro b hb
        have ha : a ∈ N b := (G.mem_neighborFinset b a).mpr ((G.mem_neighborFinset a b).mp hb).symm
        rw [Finset.card_erase_of_mem ha, size]
      _ = 6 := by simp [size]
  obtain ⟨a⟩ := hc.nonempty
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (N a).card by rw [size]; decide)
  have disj : Disjoint (S a) (S b) := by
    apply Finset.disjoint_left.mpr
    intro z hz hw
    obtain ⟨x,hax,hxz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨y,hby,hyz⟩ := Finset.mem_biUnion.mp hw
    exact h5 a b y z x ((G.mem_neighborFinset a b).mp hb)
      ((G.mem_neighborFinset b y).mp hby)
      ((G.mem_neighborFinset y z).mp (Finset.mem_erase.mp hyz).2)
      ((G.mem_neighborFinset x z).mp (Finset.mem_erase.mp hxz).2).symm
      ((G.mem_neighborFinset a x).mp hax).symm
  have h := Finset.card_le_univ (S a ∪ S b)
  rw [Finset.card_union_of_disjoint disj, six, six] at h
  omega
