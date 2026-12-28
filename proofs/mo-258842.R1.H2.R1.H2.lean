import OMAReductions.R_mo_258842_R1_H2_R1

open Nat in
def univStep (P : ℕ → Prop) (V : ∀ i, P i → Set _) :=
  {p : (ℕ → Bool) × (ℕ → Bool) | (∃ i, p.1 (pair 0 i) ∧ p.2 i) ∨ ∃ n i, ∃ h : P i,
    p.1 (pair 1 (pair n i)) ∧ ((fun m => p.1 (pair (n + 3) m), p.2) ∈ V i h ↔ p.1 (pair 2 0))}

lemma univStep_measurable {P V} (h : ∀ i x, Measurable (· ∈ V i x)) :
    MeasurableSet (univStep P V) :=
  Measurable.setOf (by fun_prop)

lemma univStep_code {P V s} (B : ℕ → Bool) (b : Bool) (S c : ℕ → ℕ → Bool)
    (H : ∀ z, z ∈ s ↔ (∃ i, B i ∧ z i) ∨ ∃ n i, ∃ h : P i, S n i ∧ ((c n, z) ∈ V i h ↔ b)) :
    ∃ d, s = {z | (d, z) ∈ univStep P V} :=
  ⟨fun k => match k.unpair with
    | (0, i) => B i
    | (1, m) => S m.unpair.1 m.unpair.2
    | (2, _) => b
    | (n + 3, m) => c n m, Set.ext fun z => by simp [H, univStep]⟩

theorem OMA.solution : OMA.R_mo_258842_R1_H2_R1.H2 := by
  intro rel level _ hwf hgen
  let U := hwf.fix fun j => univStep (rel · j)
  have hU : ∀ j, MeasurableSet (U j) ∧ ∀ s ∈ level j, ∃ d, s = {z | (d, z) ∈ U j} :=
    hwf.fix fun j ih => by
      dsimp [U]
      rw [hwf.fix_eq]
      refine ⟨univStep_measurable fun i h => (ih i h).1.mem, fun s hs => ?_⟩
      rcases hgen j s hs with rfl | ⟨i, rfl⟩ | ⟨i, t, hij, hti, rfl⟩ | ⟨a, t, ht, rfl⟩
      · exact univStep_code ⊥ ⊥ ⊥ ⊥ (by simp)
      · exact univStep_code (· = i) ⊥ ⊥ ⊥ (by simp)
      · obtain ⟨c, rfl⟩ := (ih i hij).2 t hti
        exact univStep_code ⊥ ⊥ (fun _ k => k = i) (fun _ => c) (by simp [*, U])
      · choose c hc using fun n => (ih _ (ht n).1).2 _ (ht n).2
        exact univStep_code ⊥ ⊤ (fun n k => k = a n) c (by simp [*, U])
  refine ⟨univStep ⊤ fun i _ => U i, univStep_measurable fun i _ => (hU i).1.mem, fun j s hs => ?_⟩
  obtain ⟨c, rfl⟩ := (hU j).2 s hs
  exact univStep_code ⊥ ⊤ (fun _ k => k = j) (fun _ => c) (by simp)
