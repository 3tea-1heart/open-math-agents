import OMAReductions.R_positional_nash_reachability_games_R1

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

/-!
# Three active owners in a fixed-start reachability game

Question of Alluwaym, Main and Schewe, MFCS 2026. The statement is by
nlhoahiep and reduction R1 by damred. See the earlier discussion of
attractor pruning by Cameron-Lyons (note 3123761) and the investigation
of fixed starts by SirMacke (note 3138883). Proof developed with Codex.

If two active players can win on one orbit, modify off-orbit choices to
protect the only possible remaining active loser. Otherwise, the first
active target reached on a positional orbit determines all active wins.
Evaluate the game up to that first visit. Redirecting the first visit to
a vertex lets us close the reachable set under every unilateral move.
This last step supplies certificates even against deviations with memory.
-/

section
open OMA.S_positional_nash_reachability_games Function

/-- Solve the game stopped on `T`, where `W` says who wins at each stopping vertex.
No unilateral move leads from a losing to a winning vertex, and each win is realised. -/
private theorem solve {m k : ℕ} (G : Game m k) (T : Set (Fin m)) (W : Fin m → Fin k → Prop) :
    ∃ (σ : Fin m → Fin m) (U : _), (∀ v, G.E v (σ v)) ∧ Set.EqOn U W T ∧
      (∀ v ∉ T, ∀ z, G.E v z → ∀ i, (G.owner v ≠ i → z = σ v) → U z i → U v i) ∧
      ∀ v i, U v i → ∀ f, Set.EqOn f σ Tᶜ → ∃ n, W (f^[n] v) i := by
  classical
  induction T using WellFoundedGT.induction generalizing W with | ind T ih =>
  by_cases h : ∃ u ∉ T, ∃ w ∈ T, G.E u w ∧
      (W w (G.owner u) ∨ ∀ z, G.E u z → z ∈ T ∧ ¬W z (G.owner u))
  · obtain ⟨u, hu, w, hw, edge, rule⟩ := h
    obtain ⟨σ, U, legal, old, closed, reach⟩ :=
      ih _ (Set.ssubset_insert hu) (update W u (W w))
    have keep : Set.EqOn U W T := fun x hx => by
      rw [old (Set.mem_insert_of_mem _ hx), update_of_ne (ne_of_mem_of_not_mem hx hu)]
    refine ⟨update σ u w, U, (forall_update_iff σ G.E).2 ⟨edge, fun x _ => legal x⟩,
      keep, fun v hv z hz i follow win => ?_, fun v i win f hf => ?_⟩
    · by_cases e : v = u
      · subst v
        rw [old (Set.mem_insert ..), update_self]
        by_cases own : G.owner u = i
        · subst i
          exact rule.resolve_right fun r => (r z hz).2 (keep (r z hz).1 ▸ win)
        rwa [follow own, update_self, keep hw] at win
      rw [update_of_ne e] at follow
      exact closed v (not_or.2 ⟨e, hv⟩) z hz i follow win
    · obtain ⟨n, hn⟩ := reach v i win f fun x hx => by
        obtain ⟨e, hx⟩ := not_or.1 hx
        rw [hf hx, update_of_ne e]
      by_cases e : f^[n] v = u
      · rw [e, update_self] at hn
        exact ⟨n + 1, by rwa [iterate_succ_apply', e, hf hu, update_self]⟩
      exact ⟨n, by rwa [update_of_ne e] at hn⟩
  push Not at h
  have out : ∀ v, ∃ w, G.E v w ∧ (v ∉ T → w ∉ T) := fun v => by
    by_contra! c
    obtain ⟨w, hw⟩ := G.hasSucc v
    obtain ⟨z, hz, bad⟩ := (h v (c w hw).1 w (c w hw).2 hw).2
    exact (h v (c w hw).1 z (c z hz).2 hz).1 (bad (c z hz).2)
  choose σ legal away using out
  refine ⟨σ, fun v i => v ∈ T ∧ W v i, legal, fun v hv => by simp [hv],
    fun v hv z hz i follow win => ?_, fun v i win f _ => ⟨0, win.2⟩⟩
  exact (away v hv (follow (fun own => (h v hv z win.1 hz).1 (own ▸ win.2)) ▸ win.1)).elim

theorem OMA.solution : OMA.R_positional_nash_reachability_games_R1.H1 := by
  classical
  intro m k G A active card start escape back _ _
  obtain ⟨σ, legal, nash⟩ : ∃ σ : Fin m → Fin m, (∀ v, G.E v (σ v)) ∧ ∀ i ∈ A,
      ∀ τ : Fin m → Fin m, (∀ v, G.E v (τ v)) → (∀ v, G.owner v ≠ i → τ v = σ v) →
      Wins G i (play G τ) → Wins G i (play G σ) := by
    by_cases pair : ∃ τ : Fin m → Fin m, (∀ v, G.E v (τ v)) ∧
        ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ Wins G i (play G τ) ∧ Wins G j (play G τ)
    · obtain ⟨τ, leg, i, hi, j, hj, ne, wi, wj⟩ := pair
      obtain ⟨p, third⟩ : ∃ p, A \ {i, j} = {p} := Finset.card_eq_one.1 (by
        rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, hi, hj]),
          Finset.card_pair ne, card])
      have out : ∀ v, ∃ w, G.E v w ∧ (v ∉ G.target p → w ∉ G.target p) := fun v => by
        by_cases h : v ∈ G.target p
        · exact (G.hasSucc v).imp fun _ e => ⟨e, absurd h⟩
        exact (escape p v h).imp fun _ x => ⟨x.1, fun _ => x.2⟩
      choose f hf away using out
      let σ := (Set.range (play G τ)).piecewise τ f
      have same : play G σ = play G τ := funext fun t => by
        induction t with
        | zero => rfl
        | succ t ih =>
          simp only [play, iterate_succ_apply'] at ih ⊢
          rw [ih]
          exact Set.piecewise_eq_of_mem _ _ _ ⟨t, rfl⟩
      refine ⟨σ, fun v => by by_cases h : v ∈ Set.range (play G τ) <;> simp [σ, h, leg v, hf v],
        fun q hq ρ hρ follow ⟨n, hit⟩ => ?_⟩
      by_contra lose
      have : q ∈ A \ {i, j} := by
        rw [same] at lose
        simp [hq]
        exact ⟨fun e => lose (e ▸ wi), fun e => lose (e ▸ wj)⟩
      rw [third, Finset.mem_singleton] at this
      subst q
      refine Set.MapsTo.iterate (s := (G.target p)ᶜ) (fun v hv => ?_) n (fun h => lose ⟨0, h⟩) hit
      by_cases own : G.owner v = p
      · exact fun h => hv (own ▸ back _ _ (hρ _) (own ▸ h))
      rw [follow _ own]
      by_cases h : v ∈ Set.range (play G τ)
      · rw [← same] at h
        obtain ⟨t, rfl⟩ := h
        exact fun x => lose ⟨t + 1, by rwa [play, iterate_succ_apply']⟩
      simpa [σ, h] using away v hv
    obtain ⟨σ, U, legal, old, closed, reach⟩ :=
      solve G {v | ∃ i ∈ A, v ∈ G.target i} fun v i => v ∈ G.target i
    refine ⟨σ, legal, fun i hi τ hτ follow wins => ?_⟩
    have go : ∀ n v, τ^[n] v ∈ G.target i → (∀ t < n, ¬∃ j ∈ A, τ^[t] v ∈ G.target j) → U v i := by
      intro n
      induction n with
      | zero => exact fun v h _ => (congrFun (old ⟨i, hi, h⟩) i).mpr h
      | succ n ih =>
        exact fun v h first => closed v (first 0 n.succ_pos) _ (hτ v) i (follow v)
          (ih (τ v) h fun t ht => first (t + 1) (Nat.succ_lt_succ ht))
    refine reach _ i (go _ _ (Nat.find_spec wins) fun t ht ⟨j, hj, target⟩ => ?_) σ fun _ _ => rfl
    by_cases e : i = j
    · subst j
      exact Nat.find_min wins ht target
    exact pair ⟨τ, hτ, i, hi, j, hj, e, wins, t, target⟩
  refine ⟨σ, legal, fun i => or_iff_not_imp_left.2 fun lose => ?_⟩
  let C : Set (Fin m) := {x | ∃ τ : Fin m → Fin m, (∀ v, G.E v (τ v)) ∧
    (∀ v, G.owner v ≠ i → τ v = σ v) ∧ ∃ n, play G τ n = x}
  refine ⟨C, ⟨σ, legal, fun _ _ => rfl, 0, rfl⟩, ?_⟩
  rintro v ⟨τ, hτ, follow, n, hn⟩
  have step : ∀ w, G.E v w → (G.owner v ≠ i → w = σ v) → w ∈ C := by
    intro w edge allow
    refine ⟨update τ v w, (forall_update_iff τ G.E).2 ⟨edge, fun x _ => hτ x⟩,
      (forall_update_iff τ fun x y => G.owner x ≠ i → y = σ x).2 ⟨allow, fun x _ => follow x⟩, ?_⟩
    obtain ⟨t, ht⟩ : ∃ t, (update τ v w)^[t] G.start = v := by
      by_contra! off
      have same : ∀ t, (update τ v w)^[t] G.start = τ^[t] G.start := fun t => by
        induction t with
        | zero => rfl
        | succ t ih => rw [iterate_succ_apply', update_of_ne (off t), ih, iterate_succ_apply']
      exact off n ((same n).trans hn)
    exact ⟨t + 1, by rw [play, iterate_succ_apply', ht, update_self]⟩
  refine ⟨fun h => lose ?_, step _ (legal _) fun _ => rfl, fun own w e => step w e fun ne => (ne own).elim⟩
  by_cases hi : i ∈ A
  · exact nash i hi τ hτ follow ⟨n, hn ▸ h⟩
  have : τ = σ := by
    funext v
    by_contra ne
    exact hi ((active i).2 ⟨v, τ v, σ v, not_not.1 (mt (follow v) ne), hτ v, legal v, ne⟩)
  exact this ▸ ⟨n, hn ▸ h⟩

end
