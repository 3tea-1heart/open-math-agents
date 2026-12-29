import OMAReductions.R_positional_nash_reachability_games_R2_H1_R1_H2_R1

-- Step positional-nash-reachability-games.R2.H1.R1.H2.R1.H1
-- Credit: @jaltez

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

private lemma fin2_ne_other (p q : Fin 2) (hpq : q ≠ p) (i : Fin 2) : i = p ∨ i = q := by
  rcases fin2_cases p with rfl | rfl <;>
    rcases fin2_cases q with rfl | rfl <;>
    rcases fin2_cases i with rfl | rfl <;>
    simp_all

private def attr {m : ℕ} (G : OMA.S_positional_nash_reachability_games.Game m 2) (p : Fin 2) : ℕ → Set (Fin m)
  | 0 => G.target p
  | d + 1 => attr G p d ∪
      {v | (G.owner v = p ∧ ∃ w, G.E v w ∧ w ∈ attr G p d) ∨
           (G.owner v ≠ p ∧ ∀ w, G.E v w → w ∈ attr G p d)}

private lemma attr_mono {m : ℕ} (G : OMA.S_positional_nash_reachability_games.Game m 2) (p : Fin 2) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    attr G p d₁ ⊆ attr G p d₂ := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

private def attrSet {m : ℕ} (G : OMA.S_positional_nash_reachability_games.Game m 2) (p : Fin 2) : Set (Fin m) :=
  ⋃ d : ℕ, attr G p d

private lemma attr_subset_attrSet {m : ℕ} (G : OMA.S_positional_nash_reachability_games.Game m 2) (p : Fin 2) (d : ℕ) :
    attr G p d ⊆ attrSet G p :=
  Set.subset_iUnion (attr G p) d

private lemma trap_not_target {m : ℕ} (G : OMA.S_positional_nash_reachability_games.Game m 2) (p : Fin 2) {v : Fin m}
    (hv : v ∉ attrSet G p) : v ∉ G.target p :=
  fun ht => hv (attr_subset_attrSet G p 0 ht)

private lemma trap_owner_closed {m : ℕ} (G : OMA.S_positional_nash_reachability_games.Game m 2) (p : Fin 2) {v w : Fin m}
    (hv : v ∉ attrSet G p) (hown : G.owner v = p) (he : G.E v w) : w ∉ attrSet G p := by
  intro hw
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hw
  exact hv (attr_subset_attrSet G p (d + 1) (Or.inr (Or.inl ⟨hown, w, he, hd⟩)))

private lemma trap_other_exists {m : ℕ} (G : OMA.S_positional_nash_reachability_games.Game m 2) (p : Fin 2) {v : Fin m}
    (hv : v ∉ attrSet G p) (hown : G.owner v ≠ p) : ∃ w, G.E v w ∧ w ∉ attrSet G p := by
  classical
  by_contra hall
  push Not at hall
  let D : ℕ := Finset.univ.sup fun w : Fin m =>
    if h : ∃ d, w ∈ attr G p d then Nat.find h else 0
  have hstep : ∀ w, G.E v w → w ∈ attr G p D := by
    intro w he
    have hw : ∃ d, w ∈ attr G p d := Set.mem_iUnion.mp (hall w he)
    have hle : Nat.find hw ≤ D := by
      have hmem := Finset.le_sup (f := fun w : Fin m =>
        if h : ∃ d, w ∈ attr G p d then Nat.find h else 0) (Finset.mem_univ w)
      simpa [hw] using hmem
    exact attr_mono G p hle (Nat.find_spec hw)
  exact hv (attr_subset_attrSet G p (D + 1) (Or.inr (Or.inr ⟨hown, hstep⟩)))

open Classical in
private lemma exists_attrStrat {m : ℕ} (G : OMA.S_positional_nash_reachability_games.Game m 2) (p : Fin 2) :
    ∃ α : Fin m → Fin m, (∀ v, G.E v (α v)) ∧
      ∀ (v : Fin m) (h : ∃ k, v ∈ attr G p k) (d : ℕ),
        Nat.find h = d + 1 → G.owner v = p → α v ∈ attr G p d := by
  have hpt : ∀ v : Fin m, ∃ w : Fin m, G.E v w ∧
      ∀ (h : ∃ k, v ∈ attr G p k) (d : ℕ),
        Nat.find h = d + 1 → G.owner v = p → w ∈ attr G p d := by
    intro v
    by_cases h : ∃ k, v ∈ attr G p k
    · cases hd : Nat.find h with
      | zero =>
        obtain ⟨w, hw⟩ := G.hasSucc v
        exact ⟨w, hw, fun _ d hd' _ => by rw [hd] at hd'; cases hd'⟩
      | succ d₀ =>
        by_cases hown : G.owner v = p
        · have hmem : v ∈ attr G p (d₀ + 1) := by
            have hs := Nat.find_spec h
            rwa [hd] at hs
          have hnot : v ∉ attr G p d₀ := Nat.find_min h (by omega)
          rcases hmem with hprev | (⟨_, w, he, hwd⟩ | ⟨hne, _⟩)
          · exact absurd hprev hnot
          · refine ⟨w, he, fun _ d hd' _ => ?_⟩
            rw [hd] at hd'
            cases hd'
            exact hwd
          · exact absurd hown hne
        · obtain ⟨w, hw⟩ := G.hasSucc v
          exact ⟨w, hw, fun _ _ _ hown' => absurd hown' hown⟩
    · obtain ⟨w, hw⟩ := G.hasSucc v
      exact ⟨w, hw, fun h' => absurd h' h⟩
  choose α hleg hstep using hpt
  exact ⟨α, hleg, hstep⟩

open Classical in
private lemma attr_wins {m : ℕ} (G : OMA.S_positional_nash_reachability_games.Game m 2) (p : Fin 2) (α σ : Fin m → Fin m)
    (hstep : ∀ (v : Fin m) (h : ∃ k, v ∈ attr G p k) (d : ℕ),
      Nat.find h = d + 1 → G.owner v = p → α v ∈ attr G p d)
    (hleg : ∀ v, G.E v (σ v))
    (hagree : ∀ v, G.owner v = p → σ v = α v) :
    ∀ d : ℕ, ∀ v ∈ attr G p d, ∃ t : ℕ, σ^[t] v ∈ G.target p := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro v hv
    have hex : ∃ k, v ∈ attr G p k := ⟨d, hv⟩
    have hle : Nat.find hex ≤ d := Nat.find_min' hex hv
    cases hd : Nat.find hex with
    | zero =>
      have hs := Nat.find_spec hex
      rw [hd] at hs
      exact ⟨0, hs⟩
    | succ d₀ =>
      have hd₀lt : d₀ < d := by omega
      have hnext : σ v ∈ attr G p d₀ := by
        by_cases hown : G.owner v = p
        · rw [hagree v hown]
          exact hstep v hex d₀ hd hown
        · have hmem : v ∈ attr G p (d₀ + 1) := by
            have hs := Nat.find_spec hex
            rwa [hd] at hs
          have hnot : v ∉ attr G p d₀ := Nat.find_min hex (by omega)
          rcases hmem with hprev | (⟨heq, _⟩ | ⟨_, hall⟩)
          · exact absurd hprev hnot
          · exact absurd heq hown
          · exact hall (σ v) (hleg v)
      obtain ⟨t, ht⟩ := ih d₀ hd₀lt (σ v) hnext
      exact ⟨t + 1, by simpa [Function.iterate_succ_apply] using ht⟩

private def reach {m : ℕ} (G : OMA.S_positional_nash_reachability_games.Game m 2) (q : Fin 2) (τ : Fin m → Fin m) : ℕ → Set (Fin m)
  | 0 => G.target q
  | d + 1 => reach G q τ d ∪
      {v | (G.owner v = q ∧ ∃ w, G.E v w ∧ w ∈ reach G q τ d) ∨
           (G.owner v ≠ q ∧ τ v ∈ reach G q τ d)}

private def reachSet {m : ℕ} (G : OMA.S_positional_nash_reachability_games.Game m 2) (q : Fin 2) (τ : Fin m → Fin m) : Set (Fin m) :=
  ⋃ d : ℕ, reach G q τ d

open Classical in
private lemma exists_bestResp {m : ℕ} (G : OMA.S_positional_nash_reachability_games.Game m 2) (q : Fin 2) (τ : Fin m → Fin m)
    (hτ : ∀ v, G.E v (τ v)) :
    ∃ σ : Fin m → Fin m, (∀ v, G.E v (σ v)) ∧
      (∀ v, G.owner v ≠ q → σ v = τ v) ∧
      ∀ (v : Fin m) (h : ∃ k, v ∈ reach G q τ k) (d : ℕ),
        Nat.find h = d + 1 → G.owner v = q → σ v ∈ reach G q τ d := by
  have hpt : ∀ v : Fin m, ∃ w : Fin m, G.E v w ∧
      (G.owner v ≠ q → w = τ v) ∧
      ∀ (h : ∃ k, v ∈ reach G q τ k) (d : ℕ),
        Nat.find h = d + 1 → G.owner v = q → w ∈ reach G q τ d := by
    intro v
    by_cases hown : G.owner v = q
    · by_cases h : ∃ k, v ∈ reach G q τ k
      · cases hd : Nat.find h with
        | zero =>
          obtain ⟨w, hw⟩ := G.hasSucc v
          exact ⟨w, hw, fun hne => absurd hown hne, fun _ d hd' _ => by rw [hd] at hd'; cases hd'⟩
        | succ d₀ =>
          have hmem : v ∈ reach G q τ (d₀ + 1) := by
            have hs := Nat.find_spec h
            rwa [hd] at hs
          have hnot : v ∉ reach G q τ d₀ := Nat.find_min h (by omega)
          rcases hmem with hprev | (⟨_, w, he, hwd⟩ | ⟨hne, _⟩)
          · exact absurd hprev hnot
          · refine ⟨w, he, fun hne => absurd hown hne, fun _ d hd' _ => ?_⟩
            rw [hd] at hd'
            cases hd'
            exact hwd
          · exact absurd hown hne
      · obtain ⟨w, hw⟩ := G.hasSucc v
        exact ⟨w, hw, fun hne => absurd hown hne, fun h' => absurd h' h⟩
    · exact ⟨τ v, hτ v, fun _ => rfl, fun _ _ _ hown' => absurd hown' hown⟩
  choose σ hleg hother hstep using hpt
  exact ⟨σ, hleg, hother, hstep⟩

open Classical in
private lemma bestResp_wins {m : ℕ} (G : OMA.S_positional_nash_reachability_games.Game m 2) (q : Fin 2) (τ σ : Fin m → Fin m)
    (hother : ∀ v, G.owner v ≠ q → σ v = τ v)
    (hstep : ∀ (v : Fin m) (h : ∃ k, v ∈ reach G q τ k) (d : ℕ),
      Nat.find h = d + 1 → G.owner v = q → σ v ∈ reach G q τ d) :
    ∀ d : ℕ, ∀ v ∈ reach G q τ d, ∃ t : ℕ, σ^[t] v ∈ G.target q := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro v hv
    have hex : ∃ k, v ∈ reach G q τ k := ⟨d, hv⟩
    have hle : Nat.find hex ≤ d := Nat.find_min' hex hv
    cases hd : Nat.find hex with
    | zero =>
      have hs := Nat.find_spec hex
      rw [hd] at hs
      exact ⟨0, hs⟩
    | succ d₀ =>
      have hd₀lt : d₀ < d := by omega
      have hnext : σ v ∈ reach G q τ d₀ := by
        by_cases hown : G.owner v = q
        · exact hstep v hex d₀ hd hown
        · rw [hother v hown]
          have hmem : v ∈ reach G q τ (d₀ + 1) := by
            have hs := Nat.find_spec hex
            rwa [hd] at hs
          have hnot : v ∉ reach G q τ d₀ := Nat.find_min hex (by omega)
          rcases hmem with hprev | (⟨heq, _⟩ | ⟨_, hτv⟩)
          · exact absurd hprev hnot
          · exact absurd heq hown
          · exact hτv
      obtain ⟨t, ht⟩ := ih d₀ hd₀lt (σ v) hnext
      exact ⟨t + 1, by simpa [Function.iterate_succ_apply] using ht⟩

private lemma solve_from_attr {m : ℕ} (G : OMA.S_positional_nash_reachability_games.Game m 2) (p q : Fin 2) (hpq : q ≠ p)
    (hs : G.start ∈ attrSet G p) :
    ∃ σ, (∀ v, G.E v (σ v)) ∧ ∀ i, OMA.S_positional_nash_reachability_games.Wins G i (OMA.S_positional_nash_reachability_games.play G σ) ∨
      ∃ C : Set (Fin m), G.start ∈ C ∧ ∀ v ∈ C, v ∉ G.target i ∧
        σ v ∈ C ∧ (G.owner v = i → ∀ w, G.E v w → w ∈ C) := by
  obtain ⟨α, hα_leg, hα_step⟩ := exists_attrStrat G p
  obtain ⟨σ, hσ_leg, hσ_other, hσ_step⟩ := exists_bestResp G q α hα_leg
  refine ⟨σ, hσ_leg, fun i => ?_⟩
  rcases fin2_ne_other p q hpq i with hi | hi
  · rw [hi]
    left
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hs
    exact attr_wins G p α σ hα_step hσ_leg
      (fun v hown => hσ_other v (by rw [hown]; exact hpq.symm)) d G.start hd
  · rw [hi]
    by_cases hq : G.start ∈ reachSet G q α
    · left
      obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hq
      exact bestResp_wins G q α σ hσ_other hσ_step d G.start hd
    · right
      refine ⟨(reachSet G q α)ᶜ, hq, fun v hv => ?_⟩
      have hnt : v ∉ G.target q := fun ht => hv (Set.subset_iUnion (reach G q α) 0 ht)
      have hown_cl : G.owner v = q → ∀ w, G.E v w → w ∉ reachSet G q α := by
        intro hown w he hw
        obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hw
        exact hv (Set.subset_iUnion (reach G q α) (d + 1) (Or.inr (Or.inl ⟨hown, w, he, hd⟩)))
      have hσv : σ v ∉ reachSet G q α := by
        by_cases hown : G.owner v = q
        · exact hown_cl hown _ (hσ_leg v)
        · rw [hσ_other v hown]
          intro hmem
          obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hmem
          exact hv (Set.subset_iUnion (reach G q α) (d + 1) (Or.inr (Or.inr ⟨hown, hd⟩)))
      exact ⟨hnt, hσv, hown_cl⟩

theorem OMA.solution : OMA.R_positional_nash_reachability_games_R2_H1_R1_H2_R1.H1 := by
  intro m k G _ _ _ _ _ _ _ hk _ _ _ _ _
  subst hk
  by_cases h0 : G.start ∈ attrSet G 0
  · exact solve_from_attr G 0 1 (by decide) h0
  · by_cases h1 : G.start ∈ attrSet G 1
    · exact solve_from_attr G 1 0 (by decide) h1
    · have hpt : ∀ v : Fin m, ∃ w : Fin m, G.E v w ∧
          (v ∉ attrSet G 0 → w ∉ attrSet G 0) ∧
          (v ∉ attrSet G 1 → w ∉ attrSet G 1) := by
        intro v
        rcases fin2_cases (G.owner v) with hown0 | hown1
        · by_cases hv1 : v ∉ attrSet G 1
          · obtain ⟨w, he, hw1⟩ := trap_other_exists G 1 hv1 (by rw [hown0]; decide)
            exact ⟨w, he, fun hv0 => trap_owner_closed G 0 hv0 hown0 he, fun _ => hw1⟩
          · obtain ⟨w, he⟩ := G.hasSucc v
            exact ⟨w, he, fun hv0 => trap_owner_closed G 0 hv0 hown0 he, fun h => absurd h hv1⟩
        · by_cases hv0 : v ∉ attrSet G 0
          · obtain ⟨w, he, hw0⟩ := trap_other_exists G 0 hv0 (by rw [hown1]; decide)
            exact ⟨w, he, fun _ => hw0, fun hv1 => trap_owner_closed G 1 hv1 hown1 he⟩
          · obtain ⟨w, he⟩ := G.hasSucc v
            exact ⟨w, he, fun h => absurd h hv0, fun hv1 => trap_owner_closed G 1 hv1 hown1 he⟩
      choose σ hleg hcl0 hcl1 using hpt
      refine ⟨σ, hleg, fun i => ?_⟩
      right
      rcases fin2_cases i with rfl | rfl
      · exact ⟨(attrSet G 0)ᶜ, h0, fun v hv =>
          ⟨trap_not_target G 0 hv, hcl0 v hv, fun hown w he => trap_owner_closed G 0 hv hown he⟩⟩
      · exact ⟨(attrSet G 1)ᶜ, h1, fun v hv =>
          ⟨trap_not_target G 1 hv, hcl1 v hv, fun hown w he => trap_owner_closed G 1 hv hown he⟩⟩

