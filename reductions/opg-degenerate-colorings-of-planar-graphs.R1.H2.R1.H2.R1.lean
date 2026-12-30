import OMAReductions.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R1

-- Reduction opg-degenerate-colorings-of-planar-graphs.R1.H2.R1.H2.R1
-- Credit: @qixingyiguan

namespace OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R1_H2_R1

open OMA.S_opg_degenerate_colorings_of_planar_graphs
open scoped Classical

/-- Core containing a vertex of internal degree four. Only connected subsets
with a repeated color and at most four colors need to be tested. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Maximal Planar G →
    ∀ U : Finset (Fin n), (∀ v ∈ U, 4 ≤ (U.filter (G.Adj v)).card) →
    (∃ v ∈ U, (U.filter (G.Adj v)).card = 4) →
    ∃ c : Fin n → Fin 5, ∀ T : Finset (Fin n), T ⊆ U → T.Nonempty →
      (T.image c).card ≤ 4 → (T.image c).card < T.card →
      (∀ S : Finset (Fin n), S ⊂ T → S.Nonempty →
        ∃ a ∈ S, ∃ b ∈ T, b ∉ S ∧ G.Adj a b) →
      ∃ v ∈ T, (T.filter (G.Adj v)).card < (T.image c).card

/-- Cores of internal minimum degree at least five, with the same tests. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Maximal Planar G →
    ∀ U : Finset (Fin n), U.Nonempty → (∀ v ∈ U, 5 ≤ (U.filter (G.Adj v)).card) →
    ∃ c : Fin n → Fin 5, ∀ T : Finset (Fin n), T ⊆ U → T.Nonempty →
      (T.image c).card ≤ 4 → (T.image c).card < T.card →
      (∀ S : Finset (Fin n), S ⊂ T → S.Nonempty →
        ∃ a ∈ S, ∃ b ∈ T, b ∉ S ∧ G.Adj a b) →
      ∃ v ∈ T, (T.filter (G.Adj v)).card < (T.image c).card

/-- A separated proper part has exactly the same local degrees as in the
whole set. Its palette can only shrink. -/
lemma extend_tests {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (c : Fin n → Fin 5)
    (test : ∀ T : Finset (Fin n), T ⊆ U → T.Nonempty →
      (T.image c).card ≤ 4 → (T.image c).card < T.card →
      (∀ S : Finset (Fin n), S ⊂ T → S.Nonempty →
        ∃ a ∈ S, ∃ b ∈ T, b ∉ S ∧ G.Adj a b) →
      ∃ v ∈ T, (T.filter (G.Adj v)).card < (T.image c).card)
    (T : Finset (Fin n)) (sub : T ⊆ U) (ne : T.Nonempty) (few : (T.image c).card ≤ 4) :
    ∃ v ∈ T, (T.filter (G.Adj v)).card < (T.image c).card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases rep : (T.image c).card < T.card
    · by_cases conn : ∀ S : Finset (Fin n), S ⊂ T → S.Nonempty →
          ∃ a ∈ S, ∃ b ∈ T, b ∉ S ∧ G.Adj a b
      · exact test T sub ne few rep conn
      push Not at conn
      obtain ⟨S, st, sn, sep⟩ := conn
      have le := Finset.card_le_card (Finset.image_mono (f := c) st.1)
      obtain ⟨v, hv, deg⟩ := ih S st (st.1.trans sub) sn (le.trans few)
      refine ⟨v, st.1 hv, lt_of_le_of_lt (Finset.card_le_card ?_) (deg.trans_le le)⟩
      intro b hb
      obtain ⟨bt, adj⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨by_contra fun bs => sep v hv b bt bs adj, adj⟩
    · obtain ⟨v, hv⟩ := ne
      have ss : T.filter (G.Adj v) ⊂ T := by
        refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
        exact (Finset.mem_filter.mp (h hv)).2.ne rfl
      exact ⟨v, hv, (Finset.card_lt_card ss).trans_le (le_of_not_gt rep)⟩

lemma degree_mono {n : ℕ} {G F : SimpleGraph (Fin n)} (gf : G ≤ F)
    (T : Finset (Fin n)) (v : Fin n) :
    (T.filter (G.Adj v)).card ≤ (T.filter (F.Adj v)).card := by
  apply Finset.card_le_card
  intro b hb
  obtain ⟨bt, adj⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_filter.mpr ⟨bt, gf adj⟩

theorem main : H1 → H2 → OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R1.H2 := by
  intro four five n G pg U un core
  obtain ⟨F, gf, mf⟩ := Finite.exists_le_maximal (p := Planar) pg
  have large (v) (hv : v ∈ U) := (core v hv).trans (degree_mono gf U v)
  obtain ⟨c, test⟩ :
    ∃ c : Fin n → Fin 5, ∀ T : Finset (Fin n), T ⊆ U → T.Nonempty →
      (T.image c).card ≤ 4 → (T.image c).card < T.card →
      (∀ S : Finset (Fin n), S ⊂ T → S.Nonempty →
        ∃ a ∈ S, ∃ b ∈ T, b ∉ S ∧ F.Adj a b) →
      ∃ v ∈ T, (T.filter (F.Adj v)).card < (T.image c).card := by
    by_cases eq : ∃ v ∈ U, (U.filter (F.Adj v)).card = 4
    · exact four n F mf U large eq
    · apply five n F mf U un
      intro v hv
      exact lt_of_le_of_ne (large v hv) (fun e => eq ⟨v, hv, e.symm⟩)
  have bound (T : Finset (Fin n)) (s : T ⊆ U) (h : T.Nonempty) (k : (T.image c).card ≤ 4) :
      ∃ v ∈ T, (T.filter (G.Adj v)).card < (T.image c).card := by
    obtain ⟨v, hv, d⟩ := extend_tests F U c test T s h k
    exact ⟨v, hv, lt_of_le_of_lt (degree_mono gf T v) d⟩
  refine ⟨c, ?_, ?_⟩
  · intro a ha b hb e same
    have one : (({a,b} : Finset (Fin n)).image c).card = 1 := by simp [same]
    obtain ⟨v, hv, d⟩ := bound {a,b} (by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ha
      · exact hb)
      (by simp) (by omega)
    rw [one] at d
    have pos : 0 < (({a,b} : Finset (Fin n)).filter (G.Adj v)).card := by
      apply Finset.card_pos.mpr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨b, Finset.mem_filter.mpr ⟨by simp, e⟩⟩
      · exact ⟨a, Finset.mem_filter.mpr ⟨by simp, e.symm⟩⟩
    omega
  · intro K _ hi T ht ne
    have sub : T.image c ⊆ K := by
      intro j hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
      exact (ht a ha).2
    have le := Finset.card_le_card sub
    obtain ⟨v, hv, d⟩ := bound T (fun a ha => (ht a ha).1) ne (le.trans hi)
    exact ⟨v, hv, by omega⟩

end OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R1_H2_R1
