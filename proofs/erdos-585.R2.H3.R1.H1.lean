import OMAReductions.R_erdos_585_R2_H3_R1

-- Step erdos-585.R2.H3.R1.H1: hypothesis H1 of reduction erdos-585.R2.H3.R1
-- Credit: @AIandLabor

open OMA.S_erdos_585

lemma wave361_support {V : Type*} {H : SimpleGraph V} (P : V → Prop)
    (hP : ∀ x y, H.Adj x y → P x ∧ P y) {u v : V} (p : H.Walk u v)
    (hu : P u) : ∀ x ∈ p.support, P x := by
  induction p with
  | nil => simpa using hu
  | cons h p ih =>
    intro x hx
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact ih (hP _ _ h).2 x hx

lemma wave361_cycle_support {V : Type*} {H : SimpleGraph V} (P : V → Prop)
    (hP : ∀ x y, H.Adj x y → P x ∧ P y) {u : V} (p : H.Walk u u)
    (hp : p.IsCycle) : ∀ x ∈ p.support, P x := by
  cases p with
  | nil => exact (hp.ne_nil rfl).elim
  | cons h p =>
    exact wave361_support P hP (.cons h p) (hP _ _ h).1

lemma wave361_cycle_back {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : W → V) (g : H →g G) (P : V → Prop)
    (hP : ∀ x y, H.Adj x y → P x ∧ P y)
    (hfg : ∀ x, P x → f (g x) = x)
    {u : V} (p : H.Walk u u) (hp : p.IsCycle) : (p.map g).IsCycle := by
  have hs := wave361_cycle_support P hP p hp
  have hsup : (p.support.map g).map f = p.support := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id p.support]
    exact List.map_congr_left (fun x hx => hfg x (hs x hx))
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · have he : p.edges.Nodup := hp.1.1.edges_nodup
    rw [SimpleGraph.Walk.edges_map]
    -- The projected edges are recovered by mapping forward.
    have hedge : ∀ e ∈ p.edges, Sym2.map f (Sym2.map g e) = e := by
      intro e he
      have key : ∀ {a b : V} (q : H.Walk a b), (∀ x ∈ q.support, P x) →
          ∀ e ∈ q.edges, Sym2.map f (Sym2.map g e) = e := by
        intro a b q
        induction q with
        | nil => simp
        | @cons a c b h q ih =>
          intro hq e he
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he
          · have ha : P a := (hP _ _ h).1
            have hc : P c := (hP _ _ h).2
            simp [hfg a ha, hfg c hc]
          · apply ih _ e he
            intro x hx
            apply hq x
            simp [hx]
      exact key p hs e he
    have hmap : (p.edges.map (Sym2.map g)).map (Sym2.map f) = p.edges := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id p.edges]
      exact List.map_congr_left hedge
    apply List.Nodup.of_map (Sym2.map f)
    rw [hmap]
    exact he
  · intro hnil
    apply hp.ne_nil
    have := congrArg SimpleGraph.Walk.length hnil
    simp only [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_nil] at this
    exact (SimpleGraph.Walk.length_eq_zero_iff.mp this).eq_nil
  · rw [SimpleGraph.Walk.support_map, ← List.map_tail]
    apply List.Nodup.of_map f
    rw [List.map_tail, List.map_tail, hsup]
    exact hp.support_nodup

theorem OMA.solution : OMA.R_erdos_585_R2_H3_R1.H1 := by
  unfold OMA.R_erdos_585_R2_H3_R1.H1
  intro m n hmn
  unfold maxEdges
  let f : Fin m ↪ Fin n := ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩
  have hb : BddAbove {k : ℕ | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = k ∧ ¬ HasTwinCycles G} := by
    refine ⟨(Set.univ : Set (Sym2 (Fin n))).ncard, ?_⟩
    rintro k ⟨G, rfl, _⟩
    exact Set.ncard_le_ncard (Set.subset_univ _)
  apply csSup_le'
  rintro k ⟨G, rfl, hG⟩
  apply le_csSup hb
  refine ⟨G.map f, ?_, ?_⟩
  · rw [SimpleGraph.edgeSet_map]
    exact Set.ncard_image_of_injective _ f.sym2Map.injective
  · intro ht
    obtain ⟨u, v, c₁, c₂, hc₁, hc₂, hsupp, hdis⟩ := ht
    have hP : ∀ x y, (G.map f).Adj x y → (∃ a, f a = x) ∧ (∃ b, f b = y) := by
      intro x y h
      obtain ⟨a, b, _, ha, hb⟩ := (SimpleGraph.map_adj f G x y).mp h
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hs₁ := wave361_cycle_support (fun x => ∃ a, f a = x) hP c₁ hc₁
    have hs₂ := wave361_cycle_support (fun x => ∃ a, f a = x) hP c₂ hc₂
    obtain ⟨a₀, _⟩ := hs₁ u c₁.start_mem_support
    let ret : Fin n → Fin m := fun x => if h : ∃ a, f a = x then Classical.choose h else a₀
    have hret : ∀ a, ret (f a) = a := by
      intro a
      have h : ∃ b, f b = f a := ⟨a, rfl⟩
      simp only [ret, dif_pos h]
      exact f.injective (Classical.choose_spec h)
    have hfr : ∀ x, (∃ a, f a = x) → f (ret x) = x := by
      rintro x ⟨a, rfl⟩
      rw [hret]
    let g : G.map f →g G :=
      { toFun := ret
        map_rel' := by
          intro x y h
          obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj f G x y).mp h
          simpa [hret] using hab }
    apply hG
    refine ⟨g u, g v, c₁.map g, c₂.map g,
      wave361_cycle_back f g _ hP hfr c₁ hc₁,
      wave361_cycle_back f g _ hP hfr c₂ hc₂, ?_, ?_⟩
    · ext x
      simp only [SimpleGraph.Walk.support_map, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y, ?_, rfl⟩
        have : y ∈ c₁.support.toFinset := List.mem_toFinset.mpr hy
        rw [hsupp] at this
        exact List.mem_toFinset.mp this
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y, ?_, rfl⟩
        have : y ∈ c₂.support.toFinset := List.mem_toFinset.mpr hy
        rw [← hsupp] at this
        exact List.mem_toFinset.mp this
    · have hedge : ∀ {w : Fin n} (q : (G.map f).Walk w w), q.IsCycle →
          ∀ e ∈ q.edges, Sym2.map f (Sym2.map g e) = e := by
        intro w q hq
        have hs := wave361_cycle_support (fun x => ∃ a, f a = x) hP q hq
        have key : ∀ {a b : Fin n} (q : (G.map f).Walk a b),
            (∀ x ∈ q.support, ∃ z, f z = x) →
            ∀ e ∈ q.edges, Sym2.map f (Sym2.map g e) = e := by
          intro a b q
          induction q with
          | nil => simp
          | @cons a c b h q ih =>
            intro hq e he
            simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
            rcases he with rfl | he
            · have ha := hfr a (hP _ _ h).1
              have hc := hfr c (hP _ _ h).2
              change Sym2.map f (Sym2.map ret s(a, c)) = s(a, c)
              simp [ha, hc]
            · apply ih _ e he
              intro x hx
              apply hq x
              simp [hx]
        exact key q hs
      intro e he₁ he₂
      simp only [SimpleGraph.Walk.edges_map, List.mem_map] at he₁ he₂
      obtain ⟨e₁, h₁, rfl⟩ := he₁
      obtain ⟨e₂, h₂, heq⟩ := he₂
      have hequal : e₂ = e₁ := by
        rw [← hedge c₂ hc₂ e₂ h₂, ← hedge c₁ hc₁ e₁ h₁, heq]
      subst e₂
      exact hdis h₁ h₂
