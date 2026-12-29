import OMAReductions.R_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H1_R1

-- Step opg-hamiltonian-cycles-in-line-graphs.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction opg-hamiltonian-cycles-in-line-graphs.R2.H1.R1.H1.R1
-- Credit: @doncan-orozco
-- A 4-connected graph has a cycle of length at least 4: close a path between two
-- non-adjacent neighbours of a vertex through it, or use a 4-cycle when they are adjacent.

open SimpleGraph OMA.S_opg_hamiltonian_cycles_in_line_graphs

theorem closeUp {V : Type} [DecidableEq V] {G : SimpleGraph V} {v a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hv : v ∉ p.support) (hva : G.Adj v a) (hbv : G.Adj b v)
    (hab : a ≠ b) :
    ∃ (C : G.Walk v v), C.IsCycle ∧ C.length = p.length + 2 := by
  refine ⟨Walk.cons hva (p.concat hbv), ?_, by simp [Walk.length_concat]⟩
  rw [Walk.cons_isCycle_iff]
  constructor
  · exact hp.concat hv hbv
  · intro h
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact hv (p.fst_mem_support_of_mem_edges h)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨-, h2⟩
      · subst h1; exact G.ne_of_adj hbv rfl
      · exact hab h2

theorem cycLen {V : Type} [Fintype V] {G : SimpleGraph V} {v : V} (C : G.Walk v v)
    (hC : C.IsCycle) : C.length ≤ Fintype.card V := by
  have h := hC.support_nodup.length_le_card
  rw [List.length_tail, Walk.length_support] at h
  omega

theorem nbrOut {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hk : IsKConnected G 4)
    (v : V) (S : Finset V) (hS : S.card < 4) (hvS : v ∉ S) (hw : ∃ w, w ∉ S ∧ w ≠ v) :
    ∃ a, G.Adj v a ∧ a ∉ S := by
  obtain ⟨w, hwS, hwv⟩ := hw
  have hc := hk.2 S hS
  obtain ⟨p⟩ := hc.preconnected (⟨v, by simpa using hvS⟩ : ((↑S : Set V)ᶜ : Set V))
    (⟨w, by simpa using hwS⟩ : ((↑S : Set V)ᶜ : Set V))
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne (fun h => hwv (congrArg Subtype.val h).symm)
  have hadj := Walk.adj_snd hnil
  refine ⟨p.snd.1, by simpa using hadj, ?_⟩
  intro h
  exact (p.snd.2 : (p.snd : V) ∈ ((↑S : Set V)ᶜ)) (Finset.mem_coe.mpr h)

theorem avoid {V : Type} {G : SimpleGraph V} {s : Set V} {x y : s} (w : (G.induce s).Walk x y) :
    ∀ z ∈ (w.map (Embedding.induce s).toHom).support, z ∈ s := by
  intro z hz
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨t, -, rfl⟩ := hz
  exact t.2

theorem pathVia {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hk : IsKConnected G 4)
    (v a b : V) (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b) (hnab : ¬ G.Adj a b) :
    ∃ (x : V) (C : G.Walk x x), C.IsCycle ∧ 4 ≤ C.length ∧ C.length ≤ Fintype.card V := by
  have hc := hk.2 {v} (by simp)
  have ha : a ∈ ((↑({v} : Finset V) : Set V)ᶜ : Set V) := by simpa using (G.ne_of_adj hva).symm
  have hb : b ∈ ((↑({v} : Finset V) : Set V)ᶜ : Set V) := by simpa using (G.ne_of_adj hvb).symm
  obtain ⟨p⟩ := hc.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  let f := (Embedding.induce ((↑({v} : Finset V) : Set V)ᶜ : Set V) : G.induce _ ↪g G)
  let q : G.Walk a b := (p.toPath.1).map f.toHom
  have hq : q.IsPath := (p.toPath.2).map (f := f.toHom) Subtype.val_injective
  have hvq : v ∉ q.support := by
    intro hx
    have := avoid (p.toPath.1) v hx
    simp at this
  have hlen : 2 ≤ q.length := by
    by_contra hcon
    rcases (show q.length = 0 ∨ q.length = 1 by omega) with h0 | h1
    · exact hab (Walk.eq_of_length_eq_zero h0)
    · exact hnab (Walk.adj_of_length_eq_one h1)
  obtain ⟨C, hC, hCl⟩ := closeUp q hq hvq hva hvb.symm hab
  exact ⟨v, C, hC, by omega, cycLen C hC⟩

theorem fourCycle : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsKConnected G 4 →
    ∃ (x : V) (C : G.Walk x x), C.IsCycle ∧ 4 ≤ C.length ∧ C.length ≤ Fintype.card V := by
  intro V _ _ G hk
  have hcard := hk.1
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  have room : ∀ S : Finset V, S.card ≤ 3 → ∃ w, w ∉ S ∧ w ≠ v := by
    intro S hS
    obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := insert v S) (t := Finset.univ) (by
        rw [Finset.card_univ]; have := Finset.card_insert_le v S; omega)
    exact ⟨w, fun h => hw (Finset.mem_insert_of_mem h), fun h => hw (h ▸ Finset.mem_insert_self _ _)⟩
  obtain ⟨a, hva, -⟩ := nbrOut hk v ∅ (by simp) (by simp) (room ∅ (by simp))
  obtain ⟨b, hvb, hb⟩ := nbrOut hk v {a} (by simp) (by simpa using G.ne_of_adj hva) (room _ (by simp))
  obtain ⟨c, hvc, hc⟩ := nbrOut hk v {a, b} (by have := Finset.card_le_two (a := a) (b := b); omega)
    (by simp [G.ne_of_adj hva, G.ne_of_adj hvb]) (room _ (by have := Finset.card_le_two (a := a) (b := b); omega))
  have hab : a ≠ b := by simpa [eq_comm] using hb
  have hac : a ≠ c := by intro h; simp [h] at hc
  have hbc : b ≠ c := by intro h; simp [h] at hc
  by_cases h1 : G.Adj a b
  · by_cases h2 : G.Adj b c
    · refine ⟨v, Walk.cons hva (Walk.cons h1 (Walk.cons h2 (Walk.cons hvc.symm Walk.nil))), ?_, by simp, ?_⟩
      · rw [Walk.cons_isCycle_iff]
        refine ⟨?_, ?_⟩
        · simp [Walk.cons_isPath_iff, hab, hac, hbc, G.ne_of_adj hva, (G.ne_of_adj hva).symm, G.ne_of_adj hvb,
            G.ne_of_adj hvc, (G.ne_of_adj hvb).symm, (G.ne_of_adj hvc).symm]
        · simp [Sym2.eq_iff, hab, hac, G.ne_of_adj hva, (G.ne_of_adj hva).symm, hbc,
            (G.ne_of_adj hvc).symm, G.ne_of_adj hvb]
      · exact cycLen _ (by
          rw [Walk.cons_isCycle_iff]
          refine ⟨?_, ?_⟩
          · simp [Walk.cons_isPath_iff, hab, hac, hbc, G.ne_of_adj hva, (G.ne_of_adj hva).symm, G.ne_of_adj hvb,
              G.ne_of_adj hvc, (G.ne_of_adj hvb).symm, (G.ne_of_adj hvc).symm]
          · simp [Sym2.eq_iff, hab, hac, G.ne_of_adj hva, (G.ne_of_adj hva).symm, hbc,
              (G.ne_of_adj hvc).symm, G.ne_of_adj hvb])
    · exact pathVia hk v b c hvb hvc hbc h2
  · exact pathVia hk v a b hva hvb hab h1

theorem OMA.solution : OMA.R_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H1_R1.H1 :=
  fourCycle
