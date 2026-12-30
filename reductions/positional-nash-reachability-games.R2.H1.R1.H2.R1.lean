import OMAReductions.R_positional_nash_reachability_games_R2_H1_R1

-- Credit: @ckpxgfnksd-max
-- Parent: @bigdegenenergy, #394277.
-- Alluwaym, Main and Schewe, arXiv:2607.07151, p. 15.

namespace OMA.R_positional_nash_reachability_games_R2_H1_R1_H2_R1
open OMA.S_positional_nash_reachability_games

/- Keep only distinct nonempty reachable targets. Every remaining
player owns a genuine choice on some play losing for that player.
If all these targets contain the same vertex, we can visit it. -/
/-- Two distinct disjoint targets. -/
def H1 : Prop :=
  ∀ (m k : ℕ) (G : Game m k) (U : Set (Fin m)),
    G.start ∈ U →
    (∀ v ∈ U, ∀ w, G.E v w → w ∈ U) →
    (∀ S : Set _, G.start ∈ S → (∀ v ∈ S, ∀ w, G.E v w → w ∈ S) → U ⊆ S) →
    (∀ S : Set _, S ⊆ U → (∀ v ∈ S, ∀ w, G.E v w → w ∈ S) →
      ∀ h ∈ S, ∃ A : Set _, A ⊆ S ∧ A.Nonempty ∧ h ∉ A ∧
        ∀ v ∈ A, ∃ w ∈ A, G.E v w) →
    ¬ (∃ A B : Set _, A ⊆ U ∧ B ⊆ U ∧ A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ (∀ v ∈ A, ∃ w ∈ A, G.E v w) ∧ (∀ v ∈ B, ∃ w ∈ B, G.E v w)) →
    (∀ v, ∃ a b, ∀ w, G.E v w → w = a ∨ w = b) →
    k = 2 →
    k ≤ m → Function.Injective G.target →
    (∀ i, (G.target i).Nonempty ∧ G.target i ⊆ U) →
    (∀ x ∈ U, ∃ i, x ∉ G.target i) →
    (∀ i, ∃ τ, (∀ v, G.E v (τ v)) ∧ ¬ Wins G i (play G τ) ∧ ∃ t,
      let v := play G τ t
      G.owner v = i ∧ ∃ a b, G.E v a ∧ G.E v b ∧ a ≠ b) →
    ∃ σ, (∀ v, G.E v (σ v)) ∧ ∀ i, Wins G i (play G σ) ∨
      ∃ C : Set _, G.start ∈ C ∧ ∀ v ∈ C, v ∉ G.target i ∧
        σ v ∈ C ∧ (G.owner v = i → ∀ w, G.E v w → w ∈ C)

/-- At least three targets without a common point. -/
def H2 : Prop :=
  ∀ (m k : ℕ) (G : Game m k) (U : Set (Fin m)),
    G.start ∈ U →
    (∀ v ∈ U, ∀ w, G.E v w → w ∈ U) →
    (∀ S : Set _, G.start ∈ S → (∀ v ∈ S, ∀ w, G.E v w → w ∈ S) → U ⊆ S) →
    (∀ S : Set _, S ⊆ U → (∀ v ∈ S, ∀ w, G.E v w → w ∈ S) →
      ∀ h ∈ S, ∃ A : Set _, A ⊆ S ∧ A.Nonempty ∧ h ∉ A ∧
        ∀ v ∈ A, ∃ w ∈ A, G.E v w) →
    ¬ (∃ A B : Set _, A ⊆ U ∧ B ⊆ U ∧ A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ (∀ v ∈ A, ∃ w ∈ A, G.E v w) ∧ (∀ v ∈ B, ∃ w ∈ B, G.E v w)) →
    (∀ v, ∃ a b, ∀ w, G.E v w → w = a ∨ w = b) →
    3 ≤ k →
    k ≤ m → Function.Injective G.target →
    (∀ i, (G.target i).Nonempty ∧ G.target i ⊆ U) →
    (∀ x ∈ U, ∃ i, x ∉ G.target i) →
    (∀ i, ∃ τ, (∀ v, G.E v (τ v)) ∧ ¬ Wins G i (play G τ) ∧ ∃ t,
      let v := play G τ t
      G.owner v = i ∧ ∃ a b, G.E v a ∧ G.E v b ∧ a ≠ b) →
    ∃ σ, (∀ v, G.E v (σ v)) ∧ ∀ i, Wins G i (play G σ) ∨
      ∃ C : Set _, G.start ∈ C ∧ ∀ v ∈ C, v ∉ G.target i ∧
        σ v ∈ C ∧ (G.owner v = i → ∀ w, G.E v w → w ∈ C)

variable {m k : ℕ}

lemma step (G : Game m k) (σ : Fin m → Fin m) (t : ℕ) :
    play G σ (t+1) = σ (play G σ t) :=
  Function.iterate_succ_apply' ..

/-- Vertices visited by legal positional profiles form a successor-closed
set. Change the outgoing move at the first visit to the predecessor. -/
lemma visit (G : Game m k) (U : Set (Fin m))
    (least : ∀ S : Set _, G.start ∈ S → (∀ v ∈ S, ∀ w, G.E v w → w ∈ S) → U ⊆ S)
    (x : Fin m) (hx : x ∈ U) :
    ∃ σ, (∀ v, G.E v (σ v)) ∧ ∃ t, play G σ t = x := by
  classical
  let S := {v | ∃ σ, (∀ u, G.E u (σ u)) ∧ ∃ t, play G σ t = v}
  have start : G.start ∈ S := by
    choose σ hσ using G.hasSucc
    exact ⟨σ, hσ, 0, rfl⟩
  refine least S start ?_ hx
  rintro v ⟨σ, hσ, seen⟩ w edge
  let τ := fun u => if u = v then w else σ u
  have same (t : ℕ) (ht : t ≤ Nat.find seen) : play G τ t = play G σ t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have ne : play G σ t ≠ v := Nat.find_min seen ht
      rw [step, step]
      rw [ih (by omega)]
      exact if_neg ne
  refine ⟨τ, ?_, Nat.find seen + 1, ?_⟩
  · intro u
    by_cases h : u = v
    · subst u
      simpa [τ] using edge
    · simpa [τ, h] using hσ u
  · rw [step]
    rw [same _ le_rfl, Nat.find_spec seen]
    exact if_pos rfl

theorem main : H1 → H2 → OMA.R_positional_nash_reachability_games_R2_H1_R1.H2 := by
  classical
  intro two many m k G U start closed least avoid cycles binary
  let goal := fun i => U ∩ G.target i
  let active (i : Fin k) := (goal i).Nonempty ∧
    ∃ τ, (∀ v, G.E v (τ v)) ∧ ¬ Wins G i (play G τ) ∧ ∃ t,
      let v := play G τ t
      G.owner v = i ∧ ∃ a b, G.E v a ∧ G.E v b ∧ a ≠ b
  let safe (σ : Fin m → Fin m) i := Wins G i (play G σ) ∨
    ∃ C : Set _, G.start ∈ C ∧ ∀ v ∈ C, v ∉ G.target i ∧
      σ v ∈ C ∧ (G.owner v = i → ∀ w, G.E v w → w ∈ C)
  -- A player without a reachable target is blocked by U. Otherwise,
  -- on any losing play of an inactive player, its range is a certificate.
  have passive (σ) (legal : ∀ v, G.E v (σ v)) (i) (off : ¬ active i) : safe σ i := by
    by_cases win : Wins G i (play G σ)
    · exact Or.inl win
    right
    by_cases hit : (goal i).Nonempty
    · refine ⟨Set.range (play G σ), ⟨0, rfl⟩, ?_⟩
      rintro _ ⟨t, rfl⟩
      refine ⟨fun h => win ⟨t, h⟩, ⟨t+1, step G σ t⟩, ?_⟩
      intro own w edge
      have forced : σ (play G σ t) = w := by
        by_contra ne
        exact off ⟨hit, σ, legal, win, t, own, _, _, legal _, edge, ne⟩
      exact ⟨t+1, (step G σ t).trans forced⟩
    · exact ⟨U, start, fun v hv =>
        ⟨fun h => hit ⟨v, hv, h⟩, closed _ hv _ (legal v), fun _ => closed v hv⟩⟩
  by_cases common : ∃ x ∈ U, ∀ i, active i → x ∈ goal i
  · obtain ⟨x, hx, all⟩ := common
    obtain ⟨σ, legal, t, ht⟩ := visit G U least x hx
    refine ⟨σ, legal, fun i => ?_⟩
    by_cases on : active i
    · exact Or.inl ⟨t, ht.symm ▸ (all i on).2⟩
    · exact passive σ legal i on
  push Not at common
  -- Merge players by reachable target, assigning discarded owners to
  -- an arbitrary retained player. This only adds safety obligations.
  let F := (Finset.univ.filter active).image goal
  have mem (i) (hi : active i) : goal i ∈ F :=
    Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  let e := F.equivFin
  obtain ⟨i₀, hi₀, _⟩ := common G.start start
  let assign (i) := if h : active i then e ⟨goal i, mem i h⟩ else e ⟨goal i₀, mem i₀ hi₀⟩
  let B : Game m F.card := ⟨G.E, G.hasSucc, fun v => assign (G.owner v),
    fun j => (e.symm j).val, G.start⟩
  have matchGoal (i) (hi : active i) : B.target (assign i) = goal i := by
    change (e.symm (assign i)).val = _
    simp [assign, hi]
  have rep (j : Fin F.card) : ∃ i, active i ∧ assign i = j := by
    obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp (e.symm j).property
    have on := (Finset.mem_filter.mp hi).2
    refine ⟨i, on, ?_⟩
    apply e.symm.injective
    exact Subtype.ext ((matchGoal i on).trans eq)
  have different : Function.Injective B.target := by
    intro a b eq
    exact e.symm.injective (Subtype.ext eq)
  have goals (j) : (B.target j).Nonempty ∧ B.target j ⊆ U := by
    obtain ⟨i, hi, rfl⟩ := rep j
    rw [matchGoal i hi]
    exact ⟨hi.1, fun _ h => h.1⟩
  have apart (x) (hx : x ∈ U) : ∃ j, x ∉ B.target j := by
    obtain ⟨i, hi, h⟩ := common x hx
    exact ⟨assign i, by rwa [matchGoal i hi]⟩
  have relevant (j) : ∃ τ, (∀ v, B.E v (τ v)) ∧ ¬ Wins B j (play B τ) ∧ ∃ t,
      let v := play B τ t
      B.owner v = j ∧ ∃ a b, B.E v a ∧ B.E v b ∧ a ≠ b := by
    obtain ⟨i, hi, rfl⟩ := rep j
    obtain ⟨τ, legal, lose, t, own, branch⟩ := hi.2
    refine ⟨τ, legal, ?_, t, congrArg assign own, branch⟩
    rintro ⟨s, hs⟩
    rw [matchGoal i hi] at hs
    exact lose ⟨s, hs.2⟩
  have enough : 2 ≤ F.card := by
    let j := assign i₀
    obtain ⟨x, hx⟩ := (goals j).1
    obtain ⟨a, ha⟩ := apart x ((goals j).2 hx)
    have ne : a ≠ j := fun eq => ha (eq.symm ▸ hx)
    omega
  have few : F.card ≤ m := by
    have onto : Function.Surjective B.owner := by
      intro j
      obtain ⟨τ, _, _, t, h, _⟩ := relevant j
      exact ⟨_, h⟩
    simpa using Fintype.card_le_of_surjective B.owner onto
  have reduced : ∃ σ, (∀ v, B.E v (σ v)) ∧ ∀ j, Wins B j (play B σ) ∨
      ∃ C : Set _, B.start ∈ C ∧ ∀ v ∈ C, v ∉ B.target j ∧
        σ v ∈ C ∧ (B.owner v = j → ∀ w, B.E v w → w ∈ C) := by
    by_cases eq : F.card = 2
    · exact two _ _ B U start closed least avoid cycles binary eq few different goals apart relevant
    · exact many _ _ B U start closed least avoid cycles binary (by omega)
        few different goals apart relevant
  obtain ⟨σ, legal, answer⟩ := reduced
  refine ⟨σ, legal, fun i => ?_⟩
  by_cases on : active i
  · rcases answer (assign i) with ⟨t, ht⟩ | ⟨C, hc, cert⟩
    · rw [matchGoal i on] at ht
      exact Or.inl ⟨t, ht.2⟩
    · refine Or.inr ⟨C ∩ U, ⟨hc, start⟩, ?_⟩
      rintro v ⟨hv, hu⟩
      obtain ⟨miss, move, block⟩ := cert v hv
      rw [matchGoal i on] at miss
      exact ⟨fun h => miss ⟨hu, h⟩, ⟨move, closed v hu _ (legal v)⟩,
        fun own w edge => ⟨block (congrArg assign own) w edge, closed v hu w edge⟩⟩
  · exact passive σ legal i on

end OMA.R_positional_nash_reachability_games_R2_H1_R1_H2_R1
