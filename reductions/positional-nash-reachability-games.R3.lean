import OMAStatements.S_positional_nash_reachability_games

/-!
# Partner-graph trichotomy, path obstructions, and FVS >= 2 in minimal counterexamples

Reduction `positional-nash-reachability-games.R3`.
Credit: @luong-anh. Question by Alluwaym, Main and Schewe (arXiv:2607.07151).
Statement by @nlhoahiep. Edge minimization follows @damred's reduction R1.
The first-visit update proof adapts @mk1over137-source, proof of R1.H1.
The `hub_ene` lemma adapts `OMA.R_positional_nash_reachability_games_R2.hub` by
@PythonProgrammer77.
Sources:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/positional-nash-reachability-games.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/positional-nash-reachability-games.R1.H1.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/positional-nash-reachability-games.R2.lean
Exploration and structural lemmas developed with Codex, DeepSeek, and Gemini Helium.

We prove that every finite reachability game with feedback vertex number 1
(arbitrary `Pre` sinks, self-loops, and overlapping non-absorbing targets)
admits a positional everywhere Nash equilibrium (`fvs1_ene`), and hence every
game with feedback vertex number <= 2 containing `start` admits a positional NE
(`fvs2_start_ne`). Thus every counterexample satisfies `FVS(G \ {start}) >= 2`.

Minimizing edges first and maximizing target memberships reduces the open
question to four cases, each carrying the `tight` minimality hypotheses and
`FVS(G \ {start}) >= 2`:
- `H1`: `k = 4`, Star `K_{1,3}` (leaf entries and conflict vertices owned by
  center `c0`, exclusive-prefix forbidden paths, and trap subgames where `c0`
  is the sole spoiler and hits the excluded leaf target first).
- `H2`: `k = 4`, Diamond `K_4 - e` (two universal players, one non-partner pair,
  diamond corridor obstruction, and trap subgames).
- `H3`: `k = 4`, Complete `K_4` (all distinct pairs partners, branching target
  avoidance, branching reachability, trap subgames, and trap-patched prefix
  owners).
- `H4`: `5 <= k` (conflict-owner degree >= 2 in partner graph, branching target
  avoidance, branching reachability, and `FVS >= 2` on every closed reachable
  region and on `G \ {start}`).
-/

namespace OMA.R_positional_nash_reachability_games_R3
open OMA.S_positional_nash_reachability_games Function

/-- Detour-free local conflict: every unsupported orbit has an off-orbit vertex whose
every outgoing edge enters the target of a distinct losing player not owning that vertex. -/
private theorem conflict_simple {m k : ℕ} (G : Game m k)
    (p : {f : Fin m → Fin m // ∀ v, G.E v (f v)})
    (back : ∀ v w, G.E v w → w ∈ G.target (G.owner v) → v ∈ G.target (G.owner v))
    (unsupported : ¬ ∃ σ, IsPositionalNash G σ ∧ play G σ = play G p.val) :
    ∃ v, (¬ ∃ t, play G p.val t = v) ∧ ∀ w, G.E v w →
      ∃ i, ¬ Wins G i (play G p.val) ∧ v ∉ G.target i ∧ G.owner v ≠ i ∧ w ∈ G.target i := by
  classical
  by_contra h
  push Not at h
  have choice (v : Fin m) : ∃ w, G.E v w ∧ ((∃ t, play G p.val t = v) → w = p.val v) ∧
      ((¬ ∃ t, play G p.val t = v) → ∀ i, ¬ Wins G i (play G p.val) →
        v ∉ G.target i → G.owner v ≠ i → w ∉ G.target i) := by
    by_cases a : ∃ t, play G p.val t = v
    · exact ⟨p.val v, p.property v, fun _ => rfl, fun b => (b a).elim⟩
    obtain ⟨w, hw, safe⟩ := h v (fun t ht => a ⟨t, ht⟩)
    exact ⟨w, hw, fun b => (a b).elim, fun _ => safe⟩
  choose σ leg agree safe using choice
  have same : play G σ = play G p.val := by
    funext t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [play, iterate_succ_apply'] at ih ⊢
      rw [ih]
      exact agree _ ⟨t, rfl⟩
  apply unsupported
  refine ⟨σ, ⟨leg, ?_⟩, same⟩
  intro i loss ρ ⟨h0, step⟩ ⟨t, hit⟩
  rw [same] at loss
  have inv : ∀ s, ρ s ∉ G.target i := by
    intro s
    induction s with
    | zero => rw [h0]; intro hs; exact loss ⟨0, hs⟩
    | succ s ih =>
      by_cases ho : G.owner (ρ s) = i
      · intro ht; exact ih (ho ▸ back (ρ s) (ρ (s + 1)) (step s).1 (ho.symm ▸ ht))
      rw [(step s).2 ho]
      by_cases hv : ∃ r, play G p.val r = ρ s
      · rw [agree _ hv]
        obtain ⟨r, hr⟩ := hv
        intro ht
        exact loss ⟨r + 1, by rw [play, iterate_succ_apply', show p.val^[r] G.start = ρ s from hr]; exact ht⟩
      exact safe _ hv i loss ih ho
  exact inv t hit


/-- Positional ENE on any closed set `U` where a single vertex `h ∈ U` hits every viable subset
(adapted from `OMA.R_positional_nash_reachability_games_R2.hub` by @PythonProgrammer77). -/
private theorem hub_ene {m k : ℕ} (G : Game m k) (U : Set (Fin m))
    (closed : ∀ v ∈ U, ∀ w, G.E v w → w ∈ U)
    (h : Fin m) (hh : h ∈ U)
    (hits : ∀ A : Set (Fin m), A ⊆ U → A.Nonempty →
      (∀ v ∈ A, ∃ w ∈ A, G.E v w) → h ∈ A) :
    ∃ (f : Fin m → Fin m) (W : Fin m → Fin k → Prop),
      (∀ v ∈ U, G.E v (f v) ∧ f v ∈ U) ∧
      (∀ v ∈ U, ∀ i, W v i → ∃ n : ℕ, f^[n] v ∈ G.target i) ∧
      (∀ v ∈ U, ∀ i, ¬ W v i → v ∉ G.target i ∧
        ∀ w, G.E v w → (G.owner v ≠ i → w = f v) → ¬ W w i) := by
  classical
  let P (S : Finset (Fin m)) :=
    (∀ v ∈ S, v ∈ U) ∧
    (∀ v ∈ S, ∀ w, G.E v w → w ≠ h → w ∈ S) ∧
    ∃ (f : Fin m → Fin m) (W : Fin m → Fin k → Prop),
      (∀ v ∈ S, G.E v (f v) ∧ (f v ∈ S ∨ f v = h)) ∧
      (∀ v ∈ S, ∀ i, W v i → ∀ g : Fin m → Fin m,
        (∀ x ∈ S, g x = f x) → ∃ n : ℕ, g^[n] v ∈ G.target i) ∧
      (∀ v ∈ S, ∀ i, ¬ W v i → v ∉ G.target i ∧
        ∀ w, G.E v w → (G.owner v ≠ i → w = f v) → w ≠ h → ¬ W w i)
  let Ufin : Finset (Fin m) := Finset.univ.filter fun v => v ∈ U
  have memU (v) : v ∈ Ufin ↔ v ∈ U := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have empty : P ∅ := ⟨by simp, by simp, id, fun _ _ => False, by simp, by simp, by simp⟩
  have step_up : ∀ n (S : Finset (Fin m)), Ufin.card - S.card = n → P S → P Ufin := by
    intro n
    induction n with
    | zero =>
      intro S hc pS
      have hsub : S ⊆ Ufin := fun v hv => (memU v).mpr (pS.1 v hv)
      have heq : S = Ufin := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact heq ▸ pS
    | succ n ih =>
      intro S hc pS
      obtain ⟨sub, down, f, W, legal, win, lose⟩ := pS
      have hsub : S ⊆ Ufin := fun v hv => (memU v).mpr (sub v hv)
      have hnot_eq : S ≠ Ufin := fun e => by rw [e] at hc; omega
      obtain ⟨v, vu, vs, next⟩ : ∃ v ∈ U, v ∉ S ∧
          ∀ w, G.E v w → w ≠ h → w ∈ S := by
        by_contra! no
        let A : Set (Fin m) := {x | x ∈ U ∧ x ∉ S ∧ x ≠ h}
        have stepA : ∀ x ∈ U, x ∉ S → ∃ y ∈ A, G.E x y := by
          intro x xu xs
          obtain ⟨y, ey, yh, ys⟩ := no x xu xs
          exact ⟨y, ⟨closed x xu y ey, ys, yh⟩, ey⟩
        have hne : ∃ x ∈ Ufin, x ∉ S := by
          by_contra! all
          exact hnot_eq (Finset.Subset.antisymm hsub all)
        obtain ⟨x, hxU, hxS⟩ := hne
        obtain ⟨y, hyA, _⟩ := stepA x ((memU x).mp hxU) hxS
        have ha := hits A (fun _ z => z.1) ⟨y, hyA⟩ (fun a z => stepA a z.1 z.2.1)
        exact ha.2.2 rfl
      let winAt (x : Fin m) (i : Fin k) := x ≠ h ∧ W x i
      obtain ⟨w, ew, best⟩ : ∃ w, G.E v w ∧
          ∀ x, G.E v x → winAt x (G.owner v) → winAt w (G.owner v) := by
        by_cases can : ∃ x, G.E v x ∧ winAt x (G.owner v)
        · obtain ⟨x, e, hx⟩ := can
          exact ⟨x, e, fun _ _ _ => hx⟩
        obtain ⟨x, e⟩ := G.hasSucc v
        exact ⟨x, e, fun y ey hy => (can ⟨y, ey, hy⟩).elim⟩
      let g := update f v w
      let V := update W v (fun i => v ∈ G.target i ∨ winAt w i)
      have gf : ∀ x ∈ S, g x = f x :=
        fun x hx => update_of_ne (fun e => vs (by rwa [← e])) _ _
      have VW : ∀ x ∈ S, V x = W x :=
        fun x hx => update_of_ne (fun e => vs (by rwa [← e])) _ _
      have gv : g v = w := update_self ..
      let S' := insert v S
      have hcard : Ufin.card - S'.card = n := by
        rw [Finset.card_insert_of_notMem vs]
        have : S.card < Ufin.card := Finset.card_lt_card (lt_of_le_of_ne hsub hnot_eq)
        omega
      refine ih S' hcard ⟨?_, ?_, g, V, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | xs
        · exact vu
        exact sub x xs
      · intro x hx y ey yh
        apply Finset.mem_insert_of_mem
        rcases Finset.mem_insert.mp hx with rfl | xs
        · exact next y ey yh
        exact down x xs y ey yh
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | xs
        · rw [gv]
          exact ⟨ew, or_iff_not_imp_right.mpr fun wh => Finset.mem_insert_of_mem (next _ ew wh)⟩
        rw [gf x xs]
        exact ⟨(legal x xs).1, (legal x xs).2.imp_left Finset.mem_insert_of_mem⟩
      · intro x hx i vi p eq
        have old : ∀ y ∈ S, p y = f y := fun y ys =>
          (eq y (Finset.mem_insert_of_mem ys)).trans (gf y ys)
        rcases Finset.mem_insert.mp hx with rfl | xs
        · rw [show V x = _ from update_self ..] at vi
          rcases vi with hit | ⟨wh, wi⟩
          · exact ⟨0, hit⟩
          obtain ⟨t, ht⟩ := win w (next w ew wh) i wi p old
          refine ⟨t + 1, ?_⟩
          rwa [iterate_succ_apply, eq x (Finset.mem_insert_self _ _), gv]
        rw [VW x xs] at vi
        exact win x xs i vi p old
      · intro x hx i vi
        rcases Finset.mem_insert.mp hx with rfl | xs
        · rw [show V x = _ from update_self ..] at vi
          refine ⟨fun h1 => vi (.inl h1), ?_⟩
          intro y ey ctl yh hy
          rw [VW y (next y ey yh)] at hy
          apply vi; right
          by_cases same : G.owner x = i
          · subst i; exact best y ey ⟨yh, hy⟩
          · rw [← gv, ← ctl same]; exact ⟨yh, hy⟩
        rw [VW x xs] at vi
        obtain ⟨avoid, block⟩ := lose x xs i vi
        refine ⟨avoid, ?_⟩
        intro y ey ctl yh hy
        rw [gf x xs] at ctl
        rw [VW y (down x xs y ey yh)] at hy
        exact block y ey ctl yh hy
  obtain ⟨_, _, f, W, legal, win, lose⟩ := step_up Ufin.card ∅ (by simp) empty
  have inside : ∀ v ∈ U, f v ∈ U := fun v hv => by
    rcases (legal v ((memU v).mpr hv)).2 with hs | he
    · exact (memU _).mp hs
    · exact he.symm ▸ hh
  have visit : ∀ v ∈ U, ∃ n : ℕ, f^[n] v = h := by
    intro v vu
    let A := Set.range (fun n : ℕ => f^[n] v)
    have sub : A ⊆ U := by
      rintro _ ⟨n, rfl⟩
      induction n with
      | zero => exact vu
      | succ n ih => change f^[n + 1] v ∈ U; rw [iterate_succ_apply']; exact inside _ ih
    have stepA : ∀ x ∈ A, ∃ y ∈ A, G.E x y := by
      rintro x ⟨n, rfl⟩
      exact ⟨f (f^[n] v), ⟨n + 1, iterate_succ_apply' ..⟩, (legal _ ((memU _).mpr (sub ⟨n, rfl⟩))).1⟩
    exact hits A sub ⟨v, 0, rfl⟩ stepA
  refine ⟨f, fun v i => W v i ∨ W h i,
    fun v vu => ⟨(legal v ((memU v).mpr vu)).1, inside v vu⟩, ?_, ?_⟩
  · rintro v vu i (wv | wh)
    · exact win v ((memU v).mpr vu) i wv f (fun _ _ => rfl)
    obtain ⟨n, hn⟩ := visit v vu
    obtain ⟨t, ht⟩ := win h ((memU h).mpr hh) i wh f (fun _ _ => rfl)
    exact ⟨t + n, by rwa [iterate_add_apply, hn]⟩
  · intro v vu i no
    obtain ⟨nv, nh⟩ := not_or.mp no
    obtain ⟨a, d⟩ := lose v ((memU v).mpr vu) i nv
    refine ⟨a, fun w ew ctl => not_or.mpr ⟨?_, nh⟩⟩
    by_cases wh : w = h
    · rwa [wh]
    exact d w ew ctl wh

/-- General `fvs1_ene`: given an initial settled set `S0` with an ENE `f0, W0` staying in `S0`
and a vertex `h` hitting every viable subset disjoint from `S0`, extend `f0, W0` to a global
positional ENE of `G` (self-loops and overlapping non-absorbing targets allowed, arbitrary `m, k`). -/
private theorem fvs1_ene_from {m k : ℕ} (G : Game m k) (h : Fin m)
    (S0 : Finset (Fin m)) (f0 : Fin m → Fin m) (W0 : Fin m → Fin k → Prop)
    (leg0 : ∀ v, G.E v (f0 v))
    (stay0 : ∀ v ∈ S0, f0 v ∈ S0)
    (win0 : ∀ v ∈ S0, ∀ i, W0 v i → ∃ n : ℕ, f0^[n] v ∈ G.target i)
    (lose0 : ∀ v ∈ S0, ∀ i, ¬ W0 v i → v ∉ G.target i ∧
      ∀ w, G.E v w → (G.owner v ≠ i → w = f0 v) → w ∈ S0 ∧ ¬ W0 w i)
    (hits : ∀ A : Set (Fin m), A.Nonempty → (∀ v ∈ S0, v ∉ A) →
      (∀ v ∈ A, ∃ w ∈ A, G.E v w) → h ∈ A) :
    ∃ (σ : Fin m → Fin m) (W : Fin m → Fin k → Prop),
      (∀ v, G.E v (σ v)) ∧
      (∀ v i, W v i → ∃ n : ℕ, σ^[n] v ∈ G.target i) ∧
      (∀ v i, ¬ W v i → v ∉ G.target i ∧
        ∀ w, G.E v w → (G.owner v ≠ i → w = σ v) → ¬ W w i) := by
  classical
  let P (S : Finset (Fin m)) :=
    S0 ⊆ S ∧
    ∃ (f : Fin m → Fin m) (W : Fin m → Fin k → Prop),
      (∀ v, G.E v (f v)) ∧
      (∀ v ∈ S, f v ∈ S) ∧
      (∀ v ∈ S, ∀ i, W v i → ∃ n : ℕ, f^[n] v ∈ G.target i) ∧
      (∀ v ∈ S, ∀ i, ¬ W v i → v ∉ G.target i ∧
        ∀ w, G.E v w → (G.owner v ≠ i → w = f v) → w ∈ S ∧ ¬ W w i)
  have stay_agree : ∀ (S : Finset (Fin m)) (f g : Fin m → Fin m),
      (∀ x ∈ S, f x ∈ S) → (∀ x ∈ S, g x = f x) →
      ∀ x ∈ S, ∀ n, g^[n] x = f^[n] x := by
    intro S f g stay eq x hx n
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply, iterate_succ_apply, eq x hx]
      exact ih _ (stay x hx)
  let canPeel (S : Finset (Fin m)) (W : Fin m → Fin k → Prop) (v : Fin m) : Prop :=
    v ∉ S ∧ ((∃ w ∈ S, G.E v w ∧ W w (G.owner v)) ∨ (∀ x, G.E v x → x ∈ S))
  have saturate : ∀ n (S : Finset (Fin m)), m - S.card = n → P S →
      ∃ (S' : Finset (Fin m)) (f : Fin m → Fin m) (W : Fin m → Fin k → Prop),
        S0 ⊆ S' ∧
        (∀ v, G.E v (f v)) ∧
        (∀ v ∈ S', f v ∈ S') ∧
        (∀ v ∈ S', ∀ i, W v i → ∃ n : ℕ, f^[n] v ∈ G.target i) ∧
        (∀ v ∈ S', ∀ i, ¬ W v i → v ∉ G.target i ∧
          ∀ w, G.E v w → (G.owner v ≠ i → w = f v) → w ∈ S' ∧ ¬ W w i) ∧
        (∀ v, v ∉ S' → (∃ w, w ∉ S' ∧ G.E v w) ∧ ∀ w ∈ S', G.E v w → ¬ W w (G.owner v)) := by
    intro n
    induction n with
    | zero =>
      intro S hc ⟨hsub, f, W, leg, stay, win, lose⟩
      have hcard : S.card = (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        have := Finset.card_le_univ S
        rw [Fintype.card_fin] at this
        omega
      have hU : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
      exact ⟨S, f, W, hsub, leg, stay, win, lose, fun v hv => (hv (hU ▸ Finset.mem_univ v)).elim⟩
    | succ n ih =>
      intro S hc ⟨hsub, f, W, leg, stay, win, lose⟩
      by_cases hex : ∃ v, canPeel S W v
      · obtain ⟨v, vs, rule⟩ := hex
        obtain ⟨w, ws, vw, best⟩ : ∃ w ∈ S, G.E v w ∧
            (W w (G.owner v) ∨ ∀ x, G.E v x → x ∈ S ∧ ¬ W x (G.owner v)) := by
          by_cases good : ∃ x ∈ S, G.E v x ∧ W x (G.owner v)
          · obtain ⟨x, xs, ex, hx⟩ := good
            exact ⟨x, xs, ex, .inl hx⟩
          have all := rule.resolve_left good
          obtain ⟨w, ew⟩ := G.hasSucc v
          exact ⟨w, all w ew, ew, .inr fun x ex => ⟨all x ex, fun wx => good ⟨x, all x ex, ex, wx⟩⟩⟩
        let g := update f v w
        let V := update W v (fun i => v ∈ G.target i ∨ W w i)
        have gf : ∀ x ∈ S, g x = f x := fun x hx => update_of_ne (fun e => vs (by rwa [← e])) _ _
        have VW : ∀ x ∈ S, V x = W x := fun x hx => update_of_ne (fun e => vs (by rwa [← e])) _ _
        have gv : g v = w := update_self ..
        have hS' : m - (insert v S).card = n := by
          rw [Finset.card_insert_of_notMem vs]
          have hlt : S.card < m := by
            have := Finset.card_lt_card (show S ⊂ Finset.univ from
              ⟨Finset.subset_univ _, fun rev => vs (rev (Finset.mem_univ v))⟩)
            rwa [Finset.card_univ, Fintype.card_fin] at this
          omega
        refine ih (insert v S) hS' ⟨hsub.trans (Finset.subset_insert v S), g, V, ?_, ?_, ?_, ?_⟩
        · intro x
          by_cases xv : x = v
          · rwa [xv, gv]
          rw [show g x = f x from update_of_ne xv _ _]
          exact leg x
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | xs
          · exact Finset.mem_insert_of_mem (gv.symm ▸ ws)
          · rw [gf x xs]; exact Finset.mem_insert_of_mem (stay x xs)
        · intro x hx i vi
          rcases Finset.mem_insert.mp hx with rfl | xs
          · rw [show V x = _ from update_self ..] at vi
            rcases vi with hit | wi
            · exact ⟨0, hit⟩
            obtain ⟨t, ht⟩ := win w ws i wi
            refine ⟨t + 1, ?_⟩
            rw [iterate_succ_apply, gv, stay_agree S f g stay gf w ws t]
            exact ht
          · rw [VW x xs] at vi
            obtain ⟨t, ht⟩ := win x xs i vi
            exact ⟨t, by rwa [stay_agree S f g stay gf x xs t]⟩
        · intro x hx i vi
          rcases Finset.mem_insert.mp hx with rfl | xs
          · rw [show V x = _ from update_self ..] at vi
            refine ⟨fun h1 => vi (.inl h1), ?_⟩
            intro y ey ctl
            rcases best with hw_own | all_bad
            · have hne : G.owner x ≠ i := fun e => vi (.inr (e ▸ hw_own))
              have hyw : y = w := (ctl hne).trans gv
              rw [hyw, VW w ws]
              exact ⟨Finset.mem_insert_of_mem ws, fun h1 => vi (.inr h1)⟩
            · obtain ⟨ys, hny⟩ := all_bad y ey
              rw [VW y ys]
              refine ⟨Finset.mem_insert_of_mem ys, ?_⟩
              by_cases same : G.owner x = i
              · exact same ▸ hny
              · rw [ctl same, gv]; exact fun h1 => vi (.inr h1)
          · rw [VW x xs] at vi
            obtain ⟨avoid, block⟩ := lose x xs i vi
            refine ⟨avoid, ?_⟩
            intro y ey ctl
            rw [gf x xs] at ctl
            obtain ⟨ys, hny⟩ := block y ey ctl
            exact ⟨Finset.mem_insert_of_mem ys, by rwa [VW y ys]⟩
      · push Not at hex
        refine ⟨S, f, W, hsub, leg, stay, win, lose, ?_⟩
        intro v hv
        have hnot := hex v
        dsimp [canPeel] at hnot
        push Not at hnot
        obtain ⟨h1, h2⟩ := hnot hv
        obtain ⟨w, ew, hw⟩ := h2
        exact ⟨⟨w, hw, ew⟩, h1⟩
  have init : P S0 := ⟨Finset.Subset.refl _, f0, W0, leg0, stay0, win0, lose0⟩
  obtain ⟨S, fS, WS, hsub, legS, stayS, winS, loseS, rem⟩ := saturate (m - S0.card) S0 rfl init
  let U : Set (Fin m) := {v | v ∉ S}
  by_cases hh : h ∈ U
  · let R : Fin m → Fin m → Prop := fun v w => if v ∈ U then G.E v w ∧ w ∈ U else G.E v w
    have hasR : ∀ v, ∃ w, R v w := fun v => by
      dsimp [R]; split_ifs with hv
      · obtain ⟨w, hw, ew⟩ := (rem v hv).1
        exact ⟨w, ew, hw⟩
      · exact G.hasSucc v
    let GU : Game m k := {
      E := R
      hasSucc := hasR
      owner := G.owner
      target := G.target
      start := h
    }
    have closedU : ∀ v ∈ U, ∀ w, GU.E v w → w ∈ U := by
      intro v hv w ew; change R v w at ew; dsimp [R] at ew; rw [if_pos hv] at ew; exact ew.2
    have hitsU : ∀ A : Set (Fin m), A ⊆ U → A.Nonempty →
        (∀ v ∈ A, ∃ w ∈ A, GU.E v w) → h ∈ A := by
      intro A sub ne stepA
      refine hits A ne (fun v hv ha => sub ha (hsub hv)) fun v hv => ?_
      obtain ⟨w, hw, ew⟩ := stepA v hv
      change R v w at ew; dsimp [R] at ew; rw [if_pos (sub hv)] at ew
      exact ⟨w, hw, ew.1⟩
    obtain ⟨fU, WU, legU, winU, loseU⟩ := hub_ene GU U closedU h hh hitsU
    let σ : Fin m → Fin m := fun v => if v ∈ S then fS v else fU v
    let W : Fin m → Fin k → Prop := fun v i => if v ∈ S then WS v i else WU v i
    have legσ : ∀ v, G.E v (σ v) := fun v => by
      dsimp [σ]; split_ifs with hv
      · exact legS v
      · have e := (legU v hv).1; change R v (fU v) at e; dsimp [R] at e
        rw [if_pos (show v ∈ U from hv)] at e; exact e.1
    have iterS : ∀ v ∈ S, ∀ n, σ^[n] v = fS^[n] v := fun v hv n =>
      stay_agree S fS σ stayS (fun x hx => by dsimp [σ]; exact if_pos hx) v hv n
    have iterU : ∀ v ∈ U, ∀ n, σ^[n] v = fU^[n] v := by
      intro v hv n
      induction n generalizing v with
      | zero => rfl
      | succ n ih =>
        rw [iterate_succ_apply, iterate_succ_apply]
        have hsv : σ v = fU v := if_neg hv
        rw [hsv]
        exact ih _ (legU v hv).2
    refine ⟨σ, W, legσ, ?_, ?_⟩
    · intro v i hwi
      dsimp [W] at hwi
      split_ifs at hwi with hv
      · obtain ⟨n, hn⟩ := winS v hv i hwi
        exact ⟨n, by rwa [iterS v hv n]⟩
      · obtain ⟨n, hn⟩ := winU v hv i hwi
        exact ⟨n, by rwa [iterU v hv n]⟩
    · intro v i hni
      dsimp [W] at hni
      split_ifs at hni with hv
      · obtain ⟨avoid, block⟩ := loseS v hv i hni
        refine ⟨avoid, fun w ew ctl => ?_⟩
        have ctlS : G.owner v ≠ i → w = fS v := fun ho => by
          have := ctl ho; dsimp [σ] at this; rwa [if_pos hv] at this
        obtain ⟨ws, hnw⟩ := block w ew ctlS
        dsimp [W]; rwa [if_pos ws]
      · obtain ⟨avoid, block⟩ := loseU v hv i hni
        refine ⟨avoid, fun w ew ctl => ?_⟩
        by_cases ws : w ∈ S
        · have ho : G.owner v = i := by
            by_contra hne
            have eq := ctl hne
            dsimp [σ] at eq; rw [if_neg hv] at eq
            exact (legU v hv).2 (eq ▸ ws)
          have hnw : ¬ WS w i := ho ▸ (rem v hv).2 w ws ew
          dsimp [W]; rwa [if_pos ws]
        · have ewU : GU.E v w := by
            change R v w; dsimp [R]; rw [if_pos (show v ∈ U from hv)]; exact ⟨ew, ws⟩
          have ctlU : GU.owner v ≠ i → w = fU v := fun ho => by
            have := ctl ho; dsimp [σ] at this; rwa [if_neg hv] at this
          have hnw := block w ewU ctlU
          dsimp [W]; rwa [if_neg ws]
  · have hUempty : ∀ v, v ∈ S := by
      intro v
      by_contra hv
      have hmem : h ∈ U := hits U ⟨v, hv⟩ (fun x hx hmemU => hmemU (hsub hx)) fun x hx => by
        obtain ⟨w, hw, ew⟩ := (rem x hx).1
        exact ⟨w, hw, ew⟩
      exact hh hmem
    refine ⟨fS, WS, legS, fun v i hw => winS v (hUempty v) i hw,
      fun v i hn => ?_⟩
    obtain ⟨avoid, block⟩ := loseS v (hUempty v) i hn
    exact ⟨avoid, fun w ew ctl => (block w ew ctl).2⟩

/-- Every finite game `G` with a vertex `h` hitting all cycles (i.e. feedback vertex set `{h}`,
self-loops and non-absorbing overlapping targets allowed, arbitrary `m, k`) has a positional
everywhere Nash equilibrium (ENE). -/
private theorem fvs1_ene {m k : ℕ} (G : Game m k) (h : Fin m)
    (hits : ∀ A : Set (Fin m), A.Nonempty → (∀ v ∈ A, ∃ w ∈ A, G.E v w) → h ∈ A) :
    ∃ (σ : Fin m → Fin m) (W : Fin m → Fin k → Prop),
      (∀ v, G.E v (σ v)) ∧
      (∀ v i, W v i → ∃ n : ℕ, σ^[n] v ∈ G.target i) ∧
      (∀ v i, ¬ W v i → v ∉ G.target i ∧
        ∀ w, G.E v w → (G.owner v ≠ i → w = σ v) → ¬ W w i) := by
  classical
  choose f0 leg0 using G.hasSucc
  exact fvs1_ene_from G h ∅ f0 (fun _ _ => False) leg0 (by simp) (by simp) (by simp)
    (fun A ne _ step => hits A ne step)

/-- Corollary: ANY finite game `G` whose feedback vertex set has size `<= 2` and CONTAINS
`G.start` (i.e., there exists `h : Fin m` hitting all cycles avoiding `G.start`) ALWAYS has
a positional Nash equilibrium from `G.start`! -/
private theorem fvs2_start_ne {m k : ℕ} (G : Game m k) (h : Fin m)
    (hits : ∀ A : Set (Fin m), A.Nonempty → G.start ∉ A →
      (∀ v ∈ A, ∃ w ∈ A, G.E v w) → h ∈ A) :
    ∃ σ, IsPositionalNash G σ := by
  classical
  let sink : Fin (m + 1) := Fin.last m
  let lift : Fin m → Fin (m + 1) := Fin.castSucc
  let drop : Fin (m + 1) → Fin m := fun x =>
    if hx : x.val < m then ⟨x.val, hx⟩ else G.start
  have drop_lift : ∀ v : Fin m, drop (lift v) = v := fun v => by
    simp [drop, lift, v.isLt]
  have drop_sink : drop sink = G.start := by simp [drop, sink]
  have lift_ne_sink : ∀ v : Fin m, lift v ≠ sink := fun v => Fin.castSucc_ne_last v
  have eq_lift_drop : ∀ x : Fin (m + 1), x ≠ sink → lift (drop x) = x := by
    intro x hx
    have hlt : x.val < m := by
      have := x.isLt
      have hne : x.val ≠ m := fun e => hx (Fin.ext e)
      omega
    exact Fin.ext (by simp [lift, drop, hlt])
  let E' : Fin (m + 1) → Fin (m + 1) → Prop := fun a b =>
    if a = sink then b = sink
    else ∃ w, G.E (drop a) w ∧ b = (if w = G.start then sink else lift w)
  have hasE' : ∀ a, ∃ b, E' a b := fun a => by
    dsimp [E']; split_ifs with ha
    · exact ⟨sink, rfl⟩
    · obtain ⟨w, hw⟩ := G.hasSucc (drop a)
      exact ⟨if w = G.start then sink else lift w, w, hw, rfl⟩
  let G' : Game (m + 1) k := {
    E := E'
    hasSucc := hasE'
    owner := fun a => G.owner (drop a)
    target := fun i => {a | a ≠ sink ∧ drop a ∈ G.target i}
    start := lift G.start
  }
  choose f0 leg0 using G'.hasSucc
  have f0_sink : f0 sink = sink := by
    have := leg0 sink; change E' sink (f0 sink) at this; dsimp [E'] at this; rwa [if_pos rfl] at this
  have hits' : ∀ A : Set (Fin (m + 1)), A.Nonempty → (∀ v ∈ ({sink} : Finset (Fin (m + 1))), v ∉ A) →
      (∀ v ∈ A, ∃ w ∈ A, G'.E v w) → lift h ∈ A := by
    intro A ne noSink stepA
    have no_sink : sink ∉ A := noSink sink (Finset.mem_singleton_self sink)
    -- Also `lift G.start` has NO incoming edge in `G'`, so remove it to get a viable subset `B`.
    let B : Set (Fin m) := {v | v ≠ G.start ∧ lift v ∈ A}
    have stepB : ∀ v ∈ B, ∃ w ∈ B, G.E v w := by
      rintro v ⟨vne, hvA⟩
      obtain ⟨b, hbA, eb⟩ := stepA (lift v) hvA
      change E' (lift v) b at eb; dsimp [E'] at eb
      rw [if_neg (lift_ne_sink v), drop_lift] at eb
      obtain ⟨w, ew, hb⟩ := eb
      have wne : w ≠ G.start := fun e => by
        rw [e, if_pos rfl] at hb
        exact no_sink (hb ▸ hbA)
      rw [if_neg wne] at hb
      exact ⟨w, ⟨wne, hb ▸ hbA⟩, ew⟩
    -- B is nonempty: pick any x ∈ A; its successor in A cannot be sink or lift G.start!
    obtain ⟨x, hxA⟩ := ne
    obtain ⟨y, hyA, exy⟩ := stepA x hxA
    have xne : x ≠ sink := fun e => no_sink (e ▸ hxA)
    change E' x y at exy; dsimp [E'] at exy; rw [if_neg xne] at exy
    obtain ⟨w, _, hy⟩ := exy
    have wne : w ≠ G.start := fun e => by
      rw [e, if_pos rfl] at hy
      exact no_sink (hy ▸ hyA)
    rw [if_neg wne] at hy
    have hBne : B.Nonempty := ⟨w, wne, hy ▸ hyA⟩
    have hhB : h ∈ B := hits B hBne (fun hs => hs.1 rfl) stepB
    exact hhB.2
  obtain ⟨σ', W', leg', win', lose'⟩ :=
    fvs1_ene_from G' (lift h) {sink} f0 (fun _ _ => False) leg0
      (by intro v hv; simp at hv; simp [hv, f0_sink])
      (by simp)
      (by
        intro v hv i _
        simp only [Finset.mem_singleton] at hv
        subst hv
        refine ⟨fun h1 => h1.1 rfl, fun w ew _ => ?_⟩
        change E' sink w at ew; dsimp [E'] at ew; rw [if_pos rfl] at ew
        exact ⟨Finset.mem_singleton.mpr ew, id⟩)
      hits'
  -- Glue `sink` back to `lift G.start`: `σ v = drop (σ' (lift v))`.
  let σ : Fin m → Fin m := fun v => drop (σ' (lift v))
  have legσ : ∀ v, G.E v (σ v) := fun v => by
    have e := leg' (lift v)
    change E' (lift v) (σ' (lift v)) at e; dsimp [E'] at e
    rw [if_neg (lift_ne_sink v), drop_lift] at e
    obtain ⟨w, ew, hb⟩ := e
    dsimp [σ]
    by_cases hw : w = G.start
    · subst hw; rw [if_pos rfl] at hb; rwa [hb, drop_sink]
    · rw [if_neg hw] at hb; rwa [hb, drop_lift]
  refine ⟨σ, legσ, ?_⟩
  intro i loss ρ ⟨h0, step⟩ ⟨t, hit⟩
  have miss_start : G.start ∉ G.target i := fun hs => loss ⟨0, hs⟩
  -- Player `i` must lose from `lift G.start` in `G'`!
  have lose_start : ¬ W' (lift G.start) i := by
    intro hw
    obtain ⟨n, hn⟩ := win' (lift G.start) i hw
    -- Follow `σ'^n (lift G.start)` up to `n` (cannot hit `sink` at `n`; take first hit before `sink`!).
    have no_sink_before : ∀ r ≤ n, σ'^[r] (lift G.start) ≠ sink →
        play G σ r = drop (σ'^[r] (lift G.start)) := by
      intro r hr hns
      induction r with
      | zero => simp [play, drop_lift]
      | succ r ih =>
        have hns_r : σ'^[r] (lift G.start) ≠ sink := fun e => by
          apply hns
          have σ'_sink : σ' sink = sink := by
            have es := leg' sink; change E' sink (σ' sink) at es; dsimp [E'] at es
            rwa [if_pos rfl] at es
          rw [iterate_succ_apply', e, σ'_sink]
        rw [play, iterate_succ_apply', iterate_succ_apply']
        change σ (play G σ r) = drop (σ' (σ'^[r] (lift G.start)))
        rw [ih (Nat.le_of_succ_le hr) hns_r]
        dsimp [σ]
        rw [eq_lift_drop _ hns_r]
    exact loss ⟨n, (no_sink_before n le_rfl hn.1).symm ▸ hn.2⟩
  -- Since `ρ t ∈ T_i` and `G.start ∉ T_i`, `ρ t ≠ G.start`. Find last `s < t` with `ρ s = G.start`!
  have hS : ∃ r, r ≤ t ∧ ρ (t - r) = G.start := ⟨t, le_rfl, by simpa using h0⟩
  let r0 := Nat.find hS
  have hr0 := Nat.find_spec hS
  let s0 := t - r0
  have hs0_lt : s0 < t := by
    by_contra hge
    have he : s0 = t := by omega
    exact miss_start (by rw [← hr0.2, show t - r0 = s0 from rfl, he]; exact hit)
  have hs0_last : ∀ u, s0 < u → u ≤ t → ρ u ≠ G.start := by
    intro u hgt hle eq
    exact Nat.find_min hS (show t - u < r0 by omega)
      ⟨by omega, by rwa [show t - (t - u) = u by omega]⟩
  -- Induct on `r` with `s0 + r ≤ t`: `¬ W' (lift (ρ (s0 + r))) i`!
  have inv : ∀ r, s0 + r ≤ t → ¬ W' (lift (ρ (s0 + r))) i := by
    intro r hr
    induction r with
    | zero => rw [add_zero, hr0.2]; exact lose_start
    | succ r ih =>
      have ihr := ih (by omega)
      obtain ⟨_, block⟩ := lose' (lift (ρ (s0 + r))) i ihr
      have hne_start : ρ (s0 + r + 1) ≠ G.start := hs0_last (s0 + r + 1) (by omega) (by omega)
      have eG' : G'.E (lift (ρ (s0 + r))) (lift (ρ (s0 + r + 1))) := by
        change E' _ _; dsimp [E']; rw [if_neg (lift_ne_sink _), drop_lift]
        exact ⟨ρ (s0 + r + 1), (step (s0 + r)).1, (if_neg hne_start).symm⟩
      have ctl' : G'.owner (lift (ρ (s0 + r))) ≠ i →
          lift (ρ (s0 + r + 1)) = σ' (lift (ρ (s0 + r))) := by
        intro ho
        have hoG : G.owner (ρ (s0 + r)) ≠ i := by
          change G.owner (drop (lift _)) ≠ i at ho; rwa [drop_lift] at ho
        have eq_s := (step (s0 + r)).2 hoG
        have eσ' := leg' (lift (ρ (s0 + r)))
        change E' _ _ at eσ'; dsimp [E'] at eσ'; rw [if_neg (lift_ne_sink _), drop_lift] at eσ'
        obtain ⟨w, _, hb⟩ := eσ'
        have hw_eq : w = ρ (s0 + r + 1) := by
          rw [eq_s]; dsimp [σ]
          by_cases hw : w = G.start
          · subst hw; rw [if_pos rfl] at hb; rw [hb, drop_sink]
          · rw [if_neg hw] at hb; rw [hb, drop_lift]
        rw [hw_eq, if_neg hne_start] at hb
        exact hb.symm
      rw [show s0 + (r + 1) = s0 + r + 1 by omega]
      exact block (lift (ρ (s0 + r + 1))) eG' ctl'
  have hlast := inv (t - s0) (by omega)
  rw [show s0 + (t - s0) = t by omega] at hlast
  obtain ⟨avoid, _⟩ := lose' (lift (ρ t)) i hlast
  exact avoid ⟨lift_ne_sink _, by rwa [drop_lift]⟩

/-- In ANY game with no positional NE (any `k`), `G \ {G.start}` has NO feedback vertex set
of size `<= 1` (equivalently, `G` has no feedback vertex set of size `<= 2` containing `G.start`)! -/
private theorem no_fvs2_with_start {m k : ℕ} (G : Game m k) (bad : ¬ ∃ σ, IsPositionalNash G σ) (h : Fin m) :
    ∃ A : Set (Fin m), A.Nonempty ∧ G.start ∉ A ∧ h ∉ A ∧
      ∀ v ∈ A, ∃ w ∈ A, G.E v w := by
  by_contra none
  exact bad (fvs2_start_ne G h fun A ne ns step => by
    by_contra nh
    exact none ⟨A, ne, ns, nh, step⟩)

def H1 : Prop :=
  ∀ (m : ℕ) (G : Game m 4) (c0 : Fin 4),
    let P := {f : Fin m → Fin m // ∀ v, G.E v (f v)}
    let V := fun (p : P) v => ∃ t, play G p.val t = v
    let D := fun (p : P) i => ¬ Wins G i (play G p.val) ∧
      ∃ ρ, IsDeviation G p.val i ρ ∧ Wins G i ρ
    let S := fun (p : P) i => D p i ∧ ∀ j, D p j → j = i
    let N := fun i j => ∃ p : P, Wins G i (play G p.val) ∧ Wins G j (play G p.val)
    let F := fun (R : Fin m → Fin m → Prop) =>
      (∀ v, ∃ w, R v w) ∧ (∀ v w, R v w → G.E v w) ∧ ∃ v w, G.E v w ∧ ¬ R v w
    (¬ ∃ σ, IsPositionalNash G σ) →
    (∀ R, ∀ h : F R, ∀ T, ∃ σ, IsPositionalNash {G with E := R, hasSucc := h.1, target := T} σ) →
    (∀ i v, v ∉ G.target i → ∃ σ, IsPositionalNash
      {G with target := fun j => {x | x ∈ G.target j ∨ (j = i ∧ x = v)}} σ) →
    (∀ x, x ≠ c0 → N c0 x) →
    (∀ x y, x ≠ c0 → y ≠ c0 → x ≠ y → ¬ N x y) →
    (∀ i, G.start ∉ G.target i) →
    (∀ h : Fin m, ∃ B : Set (Fin m), B.Nonempty ∧ G.start ∉ B ∧ h ∉ B ∧
      ∀ v ∈ B, ∃ w ∈ B, G.E v w) →
    (∀ b, b ≠ c0 → ∀ v w, v ∉ G.target b → G.E v w → w ∈ G.target b →
      G.owner v = c0 ∧ (∃ z, G.E v z ∧ z ≠ w) ∧ ∀ i, v ∉ G.target i) →
    (∀ p : P, ∃ v i j, ¬ V p v ∧ G.owner v = c0 ∧ i ≠ c0 ∧ j ≠ c0 ∧ i ≠ j ∧
      ¬ Wins G i (play G p.val) ∧ ¬ Wins G j (play G p.val) ∧ (∀ a, v ∉ G.target a) ∧
      (∃ w, G.E v w ∧ w ∈ G.target i) ∧ (∃ w, G.E v w ∧ w ∈ G.target j)) →
    (∀ (p : P) b j, b ≠ c0 → j ≠ b → S p c0 → ∀ n, play G p.val n ∈ G.target b →
      ∀ (ρ : ℕ → Fin m) (d : ℕ), ρ 0 = play G p.val n → ρ d ∈ G.target j →
        (∀ t < d, G.E (ρ t) (ρ (t + 1)) ∧ ρ t ∉ {v | ∃ r < n, play G p.val r = v}) → False) →
    (∀ b, ∃ p : P, (∀ t, play G p.val t ∉ G.target b) ∧ ¬ D p b ∧
      ∀ i, D p i → i ≠ b ∧ N b i ∧
        ∀ ρ, IsDeviation G p.val i ρ → ∀ t, ρ t ∈ G.target i → ∃ s < t, ρ s ∈ G.target b) →
    False

def H2 : Prop :=
  ∀ (m : ℕ) (G : Game m 4) (u0 u1 a b : Fin 4),
    let P := {f : Fin m → Fin m // ∀ v, G.E v (f v)}
    let D := fun (p : P) i => ¬ Wins G i (play G p.val) ∧
      ∃ ρ, IsDeviation G p.val i ρ ∧ Wins G i ρ
    let S := fun (p : P) i => D p i ∧ ∀ j, D p j → j = i
    let N := fun i j => ∃ p : P, Wins G i (play G p.val) ∧ Wins G j (play G p.val)
    let F := fun (R : Fin m → Fin m → Prop) =>
      (∀ v, ∃ w, R v w) ∧ (∀ v w, R v w → G.E v w) ∧ ∃ v w, G.E v w ∧ ¬ R v w
    (¬ ∃ σ, IsPositionalNash G σ) →
    (∀ R, ∀ h : F R, ∀ T, ∃ σ, IsPositionalNash {G with E := R, hasSucc := h.1, target := T} σ) →
    (∀ i v, v ∉ G.target i → ∃ σ, IsPositionalNash
      {G with target := fun j => {x | x ∈ G.target j ∨ (j = i ∧ x = v)}} σ) →
    u0 ≠ u1 → u0 ≠ a → u0 ≠ b → u1 ≠ a → u1 ≠ b → a ≠ b →
    ¬ N a b → (∀ x, x ≠ u0 → N u0 x) → (∀ x, x ≠ u1 → N u1 x) →
    (∀ i, G.start ∉ G.target i) →
    (∀ h : Fin m, ∃ B : Set (Fin m), B.Nonempty ∧ G.start ∉ B ∧ h ∉ B ∧
      ∀ v ∈ B, ∃ w ∈ B, G.E v w) →
    (∀ x y c, ((x = u0 ∧ y = u1) ∨ (x = u1 ∧ y = u0)) → (c = a ∨ c = b) →
      ∀ (p : P), S p x → ∀ n, play G p.val n ∈ G.target c →
        (∀ t < n, play G p.val t ∉ G.target y) →
        ∀ (ρ : ℕ → Fin m) (d : ℕ), ρ 0 = play G p.val n → ρ d ∈ G.target x →
          (∀ t < d, G.E (ρ t) (ρ (t + 1)) ∧ ρ t ∉ {v | ∃ r < n, play G p.val r = v}) →
          ∃ (τ : ℕ → Fin m) (l : ℕ), τ 0 = play G p.val n ∧ τ l ∈ G.target y ∧
            ∀ t < l, G.E (τ t) (τ (t + 1)) ∧ τ t ∉ {v | ∃ r < n, play G p.val r = v}) →
    (∀ c, ∃ p : P, (∀ t, play G p.val t ∉ G.target c) ∧ ¬ D p c ∧
      ∀ i, D p i → i ≠ c ∧ N c i ∧
        ∀ ρ, IsDeviation G p.val i ρ → ∀ t, ρ t ∈ G.target i → ∃ s < t, ρ s ∈ G.target c) →
    False

def H3 : Prop :=
  ∀ (m : ℕ) (G : Game m 4),
    let P := {f : Fin m → Fin m // ∀ v, G.E v (f v)}
    let D := fun (p : P) i => ¬ Wins G i (play G p.val) ∧
      ∃ ρ, IsDeviation G p.val i ρ ∧ Wins G i ρ
    let N := fun i j => ∃ p : P, Wins G i (play G p.val) ∧ Wins G j (play G p.val)
    let F := fun (R : Fin m → Fin m → Prop) =>
      (∀ v, ∃ w, R v w) ∧ (∀ v w, R v w → G.E v w) ∧ ∃ v w, G.E v w ∧ ¬ R v w
    (¬ ∃ σ, IsPositionalNash G σ) →
    (∀ R, ∀ h : F R, ∀ T, ∃ σ, IsPositionalNash {G with E := R, hasSucc := h.1, target := T} σ) →
    (∀ i v, v ∉ G.target i → ∃ σ, IsPositionalNash
      {G with target := fun j => {x | x ∈ G.target j ∨ (j = i ∧ x = v)}} σ) →
    (∀ x y : Fin 4, x ≠ y → N x y) →
    (∀ i, G.start ∉ G.target i) →
    (∀ h : Fin m, ∃ B : Set (Fin m), B.Nonempty ∧ G.start ∉ B ∧ h ∉ B ∧
      ∀ v ∈ B, ∃ w ∈ B, G.E v w) →
    (∀ v w z, G.E v w → G.E v z → z ≠ w →
      ∃ (ρ : ℕ → Fin m) (d : ℕ), ρ 0 = w ∧ ρ d ∈ G.target (G.owner v) ∧
        ∀ t < d, G.E (ρ t) (ρ (t + 1)) ∧ ρ t ≠ v) →
    (∀ v w z, G.E v w → G.E v z → z ≠ w →
      ∃ (ρ : ℕ → Fin m) (d : ℕ), ρ 0 = w ∧ (∀ t < d, G.E (ρ t) (ρ (t + 1))) ∧
        ∃ x y, G.E (ρ d) x ∧ G.E (ρ d) y ∧ x ≠ y) →
    (∀ c, ∃ p : P, (∀ t, play G p.val t ∉ G.target c) ∧ ¬ D p c ∧
      ∀ i, D p i → i ≠ c ∧ N c i ∧
        ∀ ρ, IsDeviation G p.val i ρ → ∀ t, ρ t ∈ G.target i → ∃ s < t, ρ s ∈ G.target c) →
    (∀ (p : P) x y c d, x ≠ y → x ≠ c → x ≠ d → y ≠ c → y ≠ d → c ≠ d →
      ∀ nx ny, play G p.val nx ∈ G.target x → play G p.val ny ∈ G.target y →
        ¬ Wins G c (play G p.val) → ¬ Wins G d (play G p.val) →
        ∃ t < max nx ny, G.owner (play G p.val t) = c) →
    False

def H4 : Prop :=
  ∀ (m k : ℕ) (G : Game m k), 5 ≤ k →
    let P := {f : Fin m → Fin m // ∀ v, G.E v (f v)}
    let V := fun (p : P) v => ∃ t, play G p.val t = v
    let N := fun i j => ∃ p : P, Wins G i (play G p.val) ∧ Wins G j (play G p.val)
    let F := fun (R : Fin m → Fin m → Prop) =>
      (∀ v, ∃ w, R v w) ∧ (∀ v w, R v w → G.E v w) ∧ ∃ v w, G.E v w ∧ ¬ R v w
    (¬ ∃ σ, IsPositionalNash G σ) →
    (∀ R, ∀ h : F R, ∀ T, ∃ σ, IsPositionalNash {G with E := R, hasSucc := h.1, target := T} σ) →
    (∀ i v, v ∉ G.target i → ∃ σ, IsPositionalNash
      {G with target := fun j => {x | x ∈ G.target j ∨ (j = i ∧ x = v)}} σ) →
    (∀ p : P, ∃ v i j, ¬ V p v ∧ i ≠ j ∧
      ¬ Wins G i (play G p.val) ∧ ¬ Wins G j (play G p.val) ∧
      G.owner v ≠ i ∧ G.owner v ≠ j ∧ v ∉ G.target i ∧ v ∉ G.target j ∧
      (∃ w, G.E v w ∧ w ∈ G.target i) ∧ (∃ w, G.E v w ∧ w ∈ G.target j) ∧
      N (G.owner v) i ∧ N (G.owner v) j) →
    (∀ v w z, G.E v w → G.E v z → z ≠ w →
      ∃ (ρ : ℕ → Fin m) (d : ℕ), ρ 0 = w ∧ ρ d ∈ G.target (G.owner v) ∧
        ∀ t < d, G.E (ρ t) (ρ (t + 1)) ∧ ρ t ≠ v) →
    (∀ v w z, G.E v w → G.E v z → z ≠ w →
      ∃ (ρ : ℕ → Fin m) (d : ℕ), ρ 0 = w ∧ (∀ t < d, G.E (ρ t) (ρ (t + 1))) ∧
        ∃ x y, G.E (ρ d) x ∧ G.E (ρ d) y ∧ x ≠ y) →
    (∀ U : Set (Fin m), (∀ v ∈ U, ∀ w, G.E v w → w ∈ U) →
      (∃ (ρ : ℕ → Fin m) (d : ℕ), ρ 0 = G.start ∧ ρ d ∈ U ∧ ∀ t < d, G.E (ρ t) (ρ (t + 1))) →
      ∀ h ∈ U, ∃ B : Set (Fin m), B ⊆ U ∧ B.Nonempty ∧ h ∉ B ∧
        ∀ v ∈ B, ∃ w ∈ B, G.E v w) →
    (∀ h : Fin m, ∃ B : Set (Fin m), B.Nonempty ∧ G.start ∉ B ∧ h ∉ B ∧
      ∀ v ∈ B, ∃ w ∈ B, G.E v w) →
    False


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_positional_nash_reachability_games.main := by
  classical
  intro h1 h2 h3 h4
  let Profile {m k : ℕ} (G : Game m k) := {f : Fin m → Fin m // ∀ v, G.E v (f v)}
  let visits {m k : ℕ} (G : Game m k) (p : Profile G) (v : Fin m) : Prop := ∃ t, play G p.val t = v
  let accessible {m k : ℕ} (G : Game m k) (p : Profile G) (i : Fin k) (v : Fin m) : Prop :=
    ∃ q : Profile G, (∀ u, G.owner u ≠ i → q.val u = p.val u) ∧ visits G q v
  let spoils {m k : ℕ} (G : Game m k) (p : Profile G) (i : Fin k) : Prop :=
    ¬ Wins G i (play G p.val) ∧ ∃ ρ, IsDeviation G p.val i ρ ∧ Wins G i ρ
  let sole {m k : ℕ} (G : Game m k) (p : Profile G) (i : Fin k) : Prop :=
    spoils G p i ∧ ∀ j, spoils G p j → j = i
  let face {m k : ℕ} (G : Game m k) (R : Fin m → Fin m → Prop) : Prop :=
    (∀ v, ∃ w, R v w) ∧ (∀ v w, R v w → G.E v w) ∧ ∃ v w, G.E v w ∧ ¬ R v w
  let tight {m k : ℕ} (G : Game m k) : Prop :=
    (¬ ∃ σ, IsPositionalNash G σ) ∧
    (∀ R, ∀ h : face G R, ∀ T : Fin k → Set (Fin m),
      ∃ σ, IsPositionalNash {G with E := R, hasSucc := h.1, target := T} σ) ∧
    ∀ i v, v ∉ G.target i → ∃ σ, IsPositionalNash
      {G with target := fun j => {x | x ∈ G.target j ∨ (j = i ∧ x = v)}} σ
  let partners {m k : ℕ} (G : Game m k) (i j : Fin k) : Prop :=
    ∃ p : Profile G, Wins G i (play G p.val) ∧ Wins G j (play G p.val)
  have realize {m k : ℕ} (G : Game m k) (p : Profile G) (i : Fin k) (ρ : ℕ → Fin m)
      (h : IsDeviation G p.val i ρ) (n : ℕ) : accessible G p i (ρ n) := by
    classical
    induction n with
    | zero => exact ⟨p, fun _ _ => rfl, 0, h.1.symm⟩
    | succ n ih =>
      obtain ⟨⟨τ, leg⟩, follow, t, ht⟩ := ih
      obtain ⟨edge, allow⟩ := h.2 n
      let f := update τ (ρ n) (ρ (n+1))
      refine ⟨⟨f, (forall_update_iff τ G.E).2 ⟨edge, fun x _ => leg x⟩⟩,
        (forall_update_iff τ fun x y => G.owner x ≠ i → y = p.val x).2
          ⟨allow, fun x _ => follow x⟩, ?_⟩
      obtain ⟨s, hs⟩ : ∃ s, f^[s] G.start = ρ n := by
        by_contra! off
        have same : ∀ s, f^[s] G.start = τ^[s] G.start := by
          intro s
          induction s with
          | zero => rfl
          | succ s ih =>
            rw [iterate_succ_apply', show f (f^[s] G.start) = τ (f^[s] G.start) from
              update_of_ne (off s) _ _, ih, iterate_succ_apply']
        exact off t ((same t).trans ht)
      refine ⟨s+1, ?_⟩
      change f^[s+1] G.start = ρ (n+1)
      rw [iterate_succ_apply', hs]
      exact update_self _ _ _
  have minimize {m k : ℕ} (G : Game m k) (bad : ¬ ∃ σ, IsPositionalNash G σ) :
      ∃ F : Game m k, F.owner = G.owner ∧ F.start = G.start ∧
        (∀ v w, F.E v w → G.E v w) ∧ tight F := by
    classical
    let E := fun (F : Game m k) => Finset.univ.filter fun x : Fin m × Fin m => F.E x.1 x.2
    let M := fun (F : Game m k) => Finset.univ.filter fun x : Fin k × Fin m => x.2 ∉ F.target x.1
    have em (F : Game m k) (x) : x ∈ E F ↔ F.E x.1 x.2 :=
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
    have mm (F : Game m k) (x) : x ∈ M F ↔ x.2 ∉ F.target x.1 :=
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
    let P := fun (F : Game m k) => F.owner = G.owner ∧ F.start = G.start ∧
      (∀ v w, F.E v w → G.E v w) ∧ ¬ ∃ σ, IsPositionalNash F σ
    have hex : ∃ n, ∃ F, P F ∧ (E F).card = n := ⟨_, G, ⟨rfl, rfl, fun _ _ => id, bad⟩, rfl⟩
    have hmin : ∃ n, ∃ F, P F ∧ (E F).card = Nat.find hex ∧ (M F).card = n := by
      obtain ⟨F, good, size⟩ := Nat.find_spec hex
      exact ⟨_, F, good, size, rfl⟩
    obtain ⟨F, ⟨owner, start, sub, fail⟩, e, t⟩ := Nat.find_spec hmin
    refine ⟨F, owner, start, sub, fail, ?_, ?_⟩
    · intro R h T
      let B : Game m k := {F with E := R, hasSucc := h.1, target := T}
      have lt : E B ⊂ E F := by
        refine ⟨fun x hx => (em F x).2 (h.2.1 _ _ ((em B x).1 hx)), ?_⟩
        obtain ⟨v, w, a, b⟩ := h.2.2
        exact fun rev => b ((em B (v,w)).1 (rev ((em F (v,w)).2 a)))
      by_contra no
      exact Nat.find_min hex ((Finset.card_lt_card lt).trans_eq e)
        ⟨B, ⟨owner, start, fun v w hv => sub v w (h.2.1 v w hv), no⟩, rfl⟩
    · intro i v absent
      let B : Game m k := {F with target := fun j => {x | x ∈ F.target j ∨ (j = i ∧ x = v)}}
      have lt : M B ⊂ M F := by
        refine ⟨fun x hx => (mm F x).2 (fun h => (mm B x).1 hx (.inl h)), ?_⟩
        exact fun rev => (mm B (i,v)).1 (rev ((mm F (i,v)).2 absent)) (.inr ⟨rfl,rfl⟩)
      by_contra no
      exact Nat.find_min hmin ((Finset.card_lt_card lt).trans_eq t)
        ⟨B, ⟨owner, start, sub, no⟩, e, rfl⟩
  have has_spoiler {m k : ℕ} (G : Game m k) (h : tight G) (p : Profile G) : ∃ i, spoils G p i := by
    by_contra no
    exact h.1 ⟨p.val, p.property, fun i loss ρ dev hit => no ⟨i, loss, ρ, dev, hit⟩⟩
  have forced {m k : ℕ} (G : Game m k) (h : tight G) (i : Fin k) (v : Fin m) :
      v ∉ G.target i ↔ ∃ p : Profile G, sole G p i ∧ visits G p v := by
    constructor
    · intro absent
      obtain ⟨σ, leg, eq⟩ := h.2.2 i v absent
      let p : Profile G := ⟨σ, leg⟩
      have hit (j) (s : spoils G p j) : j = i ∧ visits G p v := by
        obtain ⟨loss, ρ, dev, t, win⟩ := s
        by_contra no
        apply eq j _ ρ dev ⟨t, Or.inl win⟩
        rintro ⟨n, hn⟩
        change play G σ n ∈ G.target j ∨ (j = i ∧ play G σ n = v) at hn
        exact hn.elim (fun a => loss ⟨n, a⟩) (fun a => no ⟨a.1, n, a.2⟩)
      obtain ⟨j, sj⟩ := has_spoiler G h p
      obtain ⟨rfl, hv⟩ := hit j sj
      exact ⟨p, ⟨sj, fun a sa => (hit a sa).1⟩, hv⟩
    · rintro ⟨p, only, n, rfl⟩ hit
      exact only.1.1 ⟨n, hit⟩
  have marked_face {m k : ℕ} (G : Game m k) (h : tight G) (R) (r : face G R) :
      ∃ p : Profile G, (∀ v, R v (p.val v)) ∧
        ∀ i, spoils G p i → ∃ v w, visits G p v ∧ G.owner v = i ∧ G.E v w ∧ ¬ R v w := by
    classical
    let T := fun i => {v | v ∈ G.target i ∨
      (G.owner v = i ∧ ∃ w, G.E v w ∧ ¬ R v w)}
    obtain ⟨σ, leg, eq⟩ := h.2.1 R r T
    let p : Profile G := ⟨σ, fun v => r.2.1 _ _ (leg v)⟩
    refine ⟨p, leg, ?_⟩
    rintro i ⟨lose, ρ, dev, t, hit⟩
    have wins : ∃ n, play G σ n ∈ T i := by
      by_contra loss
      obtain ⟨q, follows, n, hn⟩ := realize G p i ρ dev t
      let f := fun v => if R v (q.val v) then q.val v else σ v
      have legal (v) : R v (f v) := by
        unfold f
        split
        · assumption
        · exact leg v
      have follow (v) (ne : G.owner v ≠ i) : f v = σ v := by
        unfold f
        split
        · exact follows v ne
        · rfl
      have never : ¬ ∃ s, play G f s ∈ T i := by
        apply eq i loss (play G f)
        refine ⟨rfl, ?_⟩
        intro s
        change R (f^[s] G.start) (f^[s+1] G.start) ∧
          (G.owner (f^[s] G.start) ≠ i → f^[s+1] G.start = σ (f^[s] G.start))
        rw [iterate_succ_apply']
        exact ⟨legal _, follow _⟩
      have same (s : ℕ) : f^[s] G.start = q.val^[s] G.start := by
        induction s with
        | zero => rfl
        | succ s ih =>
          rw [iterate_succ_apply', iterate_succ_apply' q.val, ← ih]
          apply if_pos
          by_contra gone
          have own : G.owner (f^[s] G.start) = i := by
            by_contra ne
            apply gone
            rw [follows _ ne]
            exact leg _
          exact never ⟨s, Or.inr ⟨own, _, q.property _, gone⟩⟩
      apply never
      refine ⟨n, Or.inl ?_⟩
      change f^[n] G.start ∈ G.target i
      rw [same, show q.val^[n] G.start = ρ t from hn]
      exact hit
    obtain ⟨n, hn⟩ := wins
    rcases hn with old | ⟨own, w, edge, gone⟩
    · exact (lose ⟨n, old⟩).elim
    exact ⟨_, w, ⟨n, rfl⟩, own, edge, gone⟩
  have edge_witness {m k : ℕ} (G : Game m k) (h : tight G) (v w z) (hw : G.E v w) (hz : G.E v z) (ne : z ≠ w) :
      ∃ p : Profile G, sole G p (G.owner v) ∧ visits G p v ∧ p.val v = w := by
    let R := fun a b => G.E a b ∧ (a = v → b = w)
    have r : face G R := by
      refine ⟨?_, fun _ _ e => e.1, v, z, hz, fun e => ne (e.2 rfl)⟩
      intro a
      by_cases ha : a = v
      · subst a
        exact ⟨w, hw, fun _ => rfl⟩
      obtain ⟨b, hb⟩ := G.hasSucc a
      exact ⟨b, hb, fun e => (ha e).elim⟩
    obtain ⟨p, leg, mark⟩ := marked_face G h R r
    have key (i) (s : spoils G p i) : G.owner v = i ∧ visits G p v := by
      obtain ⟨a, b, visit, own, e, gone⟩ := mark i s
      have eq : a = v := by
        by_contra different
        exact gone ⟨e, fun he => (different he).elim⟩
      subst a
      exact ⟨own, visit⟩
    obtain ⟨i, s⟩ := has_spoiler G h p
    obtain ⟨rfl, visit⟩ := key i s
    exact ⟨p, ⟨s, fun j sj => (key j sj).1.symm⟩, visit, (leg v).2 rfl⟩
  have escape {m k : ℕ} (G : Game m k) (h : tight G) (i v) (hv : v ∉ G.target i) :
      ∃ w, G.E v w ∧ w ∉ G.target i := by
    obtain ⟨p, only, n, hn⟩ := (forced G h i v).mp hv
    subst v
    refine ⟨_, p.property _, fun hit => only.1.1 ⟨n+1, ?_⟩⟩
    rw [play, iterate_succ_apply']
    exact hit
  have back {m k : ℕ} (G : Game m k) (h : tight G) (v w) (e : G.E v w) (ht : w ∈ G.target (G.owner v)) :
      v ∈ G.target (G.owner v) := by
    by_contra miss
    obtain ⟨z, ez, hz⟩ := escape G h _ _ miss
    obtain ⟨p, only, ⟨n, hn⟩, act⟩ := edge_witness G h v w z e ez (fun eq => hz (eq.symm ▸ ht))
    apply only.1.1
    refine ⟨n+1, ?_⟩
    rw [play, iterate_succ_apply', show p.val^[n] G.start = v from hn, act]
    exact ht
  have exit_step {m k : ℕ} (G : Game m k) (h : tight G) (p : Profile G) (i) (s : spoils G p i) :
      ∃ v, accessible G p i v ∧ ¬ visits G p v ∧ G.owner v ≠ i ∧
        v ∉ G.target i ∧ p.val v ∈ G.target i := by
    classical
    obtain ⟨lose, ρ, dev, win⟩ := s
    have first := Nat.find_spec win
    cases e : Nat.find win with
    | zero =>
      rw [e, dev.1] at first
      exact (lose ⟨0, first⟩).elim
    | succ t =>
      rw [e] at first
      have miss : ρ t ∉ G.target i := Nat.find_min win (by rw [e]; exact Nat.lt_succ_self _)
      have ne : G.owner (ρ t) ≠ i := by
        intro own
        subst i
        exact miss (back G h _ _ (dev.2 t).1 first)
      rw [(dev.2 t).2 ne] at first
      refine ⟨ρ t, realize G p i ρ dev t, ?_, ne, miss, first⟩
      rintro ⟨n, hn⟩
      apply lose
      refine ⟨n+1, ?_⟩
      rw [play, iterate_succ_apply', show p.val^[n] G.start = ρ t from hn]
      exact first
  have new_spoiler {m k : ℕ} (G : Game m k) (p q : Profile G) (v) (same : play G q.val = play G p.val)
      (away : ∀ u, u ≠ v → q.val u = p.val u)
      (j) (old : ¬ spoils G p j) (new : spoils G q j) :
      G.owner v ≠ j ∧ accessible G p j v := by
    classical
    obtain ⟨loss, ρ, dev, hit⟩ := new
    rw [same] at loss
    have need : ∃ t, ρ t = v ∧ G.owner v ≠ j := by
      by_contra none
      apply old
      refine ⟨loss, ρ, ⟨dev.1, fun t => ⟨(dev.2 t).1, fun ne => ?_⟩⟩, hit⟩
      exact ((dev.2 t).2 ne).trans (away _ fun e => none ⟨t, e, e ▸ ne⟩)
    obtain ⟨t, ht, ne⟩ := need
    obtain ⟨r, follow, n, hn⟩ := realize G q j ρ dev t
    let f := update r.val v (p.val v)
    refine ⟨ne, ⟨f, (forall_update_iff r.val G.E).2 ⟨p.property _, fun u _ => r.property u⟩⟩,
      (forall_update_iff r.val fun x y => G.owner x ≠ j → y = p.val x).2
        ⟨fun _ => rfl, fun u hu hne => (follow u hne).trans (away u hu)⟩, ?_⟩
    by_contra off
    have same' (s : ℕ) : f^[s] G.start = r.val^[s] G.start := by
      induction s with
      | zero => rfl
      | succ s ih =>
        rw [iterate_succ_apply', show f (f^[s] G.start) = r.val (f^[s] G.start) from
          update_of_ne (fun e => off ⟨s, e⟩) _ _, ih, iterate_succ_apply']
    exact off ⟨n, (same' n).trans (hn.trans ht)⟩
  have shared_fork {m k : ℕ} (G : Game m k) (h : tight G) (a : Profile G) (i) (only : sole G a i) :
      ∃ (p : Profile G) (v : Fin m), play G p.val = play G a.val ∧ sole G p i ∧
        ¬ visits G p v ∧ G.owner v ≠ i ∧ accessible G p i v ∧
        v ∉ G.target i ∧ p.val v ∈ G.target i ∧
        ∀ w, G.E v w → w ∉ G.target i →
          ∃ j, j ≠ i ∧ G.owner v ≠ j ∧ ¬ Wins G j (play G p.val) ∧
            accessible G p j v ∧ ∃ ρ, IsDeviation G (update p.val v w) j ρ ∧ Wins G j ρ := by
    classical
    let hits := fun p : Profile G => Finset.univ.filter fun v => p.val v ∈ G.target i
    have mem (p : Profile G) (v) : v ∈ hits p ↔ p.val v ∈ G.target i :=
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
    have ex : ∃ n, ∃ p : Profile G, play G p.val = play G a.val ∧ sole G p i ∧
        (hits p).card = n := ⟨_, a, rfl, only, rfl⟩
    obtain ⟨p, path, good, card⟩ := Nat.find_spec ex
    obtain ⟨v, acc, off, other, miss, hit⟩ := exit_step G h p i good.1
    refine ⟨p, v, path, good, off, other, acc, miss, hit, ?_⟩
    intro w edge safe
    let q : Profile G := ⟨update p.val v w,
      (forall_update_iff p.val G.E).2 ⟨edge, fun u _ => p.property u⟩⟩
    have away (u) (hu : u ≠ v) : q.val u = p.val u := update_of_ne hu _ _
    have here : q.val v = w := update_self _ _ _
    have same : play G q.val = play G p.val := by
      funext t
      induction t with
      | zero => rfl
      | succ t ih =>
        simp only [play, iterate_succ_apply'] at ih ⊢
        rw [ih]
        exact away _ fun e => off ⟨t, e⟩
    have lt : hits q ⊂ hits p := by
      constructor
      · intro u hu
        have hq := (mem q u).mp hu
        by_cases he : u = v
        · rw [he, here] at hq
          exact (safe hq).elim
        rw [away u he] at hq
        exact (mem p u).mpr hq
      · intro rev
        have hq := (mem q v).mp (rev ((mem p v).mpr hit))
        rw [here] at hq
        exact safe hq
    have fresh : ∃ j, spoils G q j ∧ j ≠ i := by
      by_contra! all
      obtain ⟨j, sj⟩ := has_spoiler G h q
      have s : sole G q i := ⟨(all j sj) ▸ sj, all⟩
      exact Nat.find_min ex ((Finset.card_lt_card lt).trans_eq card)
        ⟨q, same.trans path, s, rfl⟩
    obtain ⟨j, sj, ne⟩ := fresh
    obtain ⟨diff, reach⟩ := new_spoiler G p q v same away j (fun s => ne (good.2 j s)) sj
    exact ⟨j, ne, diff, same ▸ sj.1, reach, sj.2⟩
  have winning_edge {m k : ℕ} (G : Game m k) (h : tight G) (v w z) (hw : G.E v w) (hz : G.E v z) (ne : z ≠ w) :
      ∃ p : Profile G, Wins G (G.owner v) (play G p.val) ∧ visits G p v ∧ p.val v = w := by
    classical
    let R := fun a b => G.E a b ∧ (a = v → b ≠ w)
    have r : face G R := by
      refine ⟨?_, fun _ _ e => e.1, v, w, hw, fun e => e.2 rfl rfl⟩
      intro a
      by_cases ha : a = v
      · subst a
        exact ⟨z, hz, fun _ => ne⟩
      obtain ⟨b, hb⟩ := G.hasSucc a
      exact ⟨b, hb, fun e => (ha e).elim⟩
    obtain ⟨σ, leg, stable⟩ := h.2.1 R r G.target
    let p : Profile G := ⟨σ, fun a => (leg a).1⟩
    obtain ⟨i, loss, ρ, dev, n, hit⟩ := has_spoiler G h p
    obtain ⟨q, follow, t, ht⟩ := realize G p i ρ dev n
    have win : Wins G i (play G q.val) := ⟨t, ht.symm ▸ hit⟩
    have uses : ∃ s, play G q.val s = v ∧ q.val v = w := by
      by_contra no
      apply stable i loss (play G q.val) _ win
      refine ⟨rfl, ?_⟩
      intro s
      change R (q.val^[s] G.start) (q.val^[s+1] G.start) ∧
        (G.owner (q.val^[s] G.start) ≠ i → q.val^[s+1] G.start = σ _)
      rw [iterate_succ_apply']
      exact ⟨⟨q.property _, fun e eq => no ⟨s, e, e ▸ eq⟩⟩, follow _⟩
    obtain ⟨s, hs, act⟩ := uses
    have own : G.owner v = i := by
      by_contra other
      exact (leg v).2 rfl ((follow v other).symm.trans act)
    exact ⟨q, own.symm ▸ win, ⟨s, hs⟩, act⟩
  have two_losses {m k : ℕ} (G : Game m k) (h : tight G) (p : Profile G) :
      ∃ i j, i ≠ j ∧ ¬ Wins G i (play G p.val) ∧ ¬ Wins G j (play G p.val) := by
    obtain ⟨v, _, all⟩ := conflict_simple G p (back G h) (fun ⟨σ, ne, _⟩ => h.1 ⟨σ, ne⟩)
    obtain ⟨i, li, hv, _⟩ := all _ (p.property v)
    obtain ⟨w, hw, miss⟩ := escape G h i v hv
    obtain ⟨j, lj, _, _, hit⟩ := all w hw
    exact ⟨i, j, fun e => miss (e.symm ▸ hit), li, lj⟩
  have edge_separation {m k : ℕ} (G : Game m k) (h : tight G) (few : k ≤ 4)
      (v w z) (hw : G.E v w) (hz : G.E v z) (ne : z ≠ w)
      (i j) (hi : v ∈ G.target i ∨ w ∈ G.target i)
      (hj : v ∈ G.target j ∨ w ∈ G.target j) : i = j := by
    classical
    obtain ⟨p, loss, ⟨n, hn⟩, act⟩ := edge_witness G h v w z hw hz ne
    obtain ⟨q, win, ⟨t, ht⟩, act'⟩ := winning_edge G h v w z hw hz ne
    have gets (f : Profile G) (s) (hs : play G f.val s = v) (e : f.val v = w)
        (a) (ha : v ∈ G.target a ∨ w ∈ G.target a) : Wins G a (play G f.val) := by
      rcases ha with hv | hw'
      · exact ⟨s, hs.symm ▸ hv⟩
      refine ⟨s+1, ?_⟩
      rw [play, iterate_succ_apply', show f.val^[s] G.start = v from hs, e]
      exact hw'
    have io : i ≠ G.owner v := fun e => loss.1.1 (e ▸ gets p n hn act i hi)
    have jo : j ≠ G.owner v := fun e => loss.1.1 (e ▸ gets p n hn act j hj)
    have wi := gets q t ht act' i hi
    have wj := gets q t ht act' j hj
    obtain ⟨a,b,ab,la,lb⟩ := two_losses G h q
    by_contra ij
    have ai : a ≠ i := fun e => la (e.symm ▸ wi)
    have aj : a ≠ j := fun e => la (e.symm ▸ wj)
    have ao : a ≠ G.owner v := fun e => la (e.symm ▸ win)
    have bi : b ≠ i := fun e => lb (e.symm ▸ wi)
    have bj : b ≠ j := fun e => lb (e.symm ▸ wj)
    have bo : b ≠ G.owner v := fun e => lb (e.symm ▸ win)
    have card : ({a,b,i,j,G.owner v} : Finset (Fin k)).card = 5 := by
      simp [Finset.card_insert_of_notMem, ab, ai, aj, ao, bi, bj, bo, ij, io, jo]
    have bound := Finset.card_le_univ ({a,b,i,j,G.owner v} : Finset (Fin k))
    rw [card, Fintype.card_fin] at bound
    exact (Nat.not_succ_le_self 4) (bound.trans few)
  have winner_pair {m k : ℕ} (G : Game m k) (h : tight G) :
      ∃ (p : Profile G) (i j : Fin k), i ≠ j ∧ Wins G i (play G p.val) ∧
        Wins G j (play G p.val) ∧ G.start ∉ G.target i ∧ G.start ∉ G.target j := by
    choose f leg using G.hasSucc
    let a : Profile G := ⟨f, leg⟩
    obtain ⟨i, si⟩ := has_spoiler G h a
    obtain ⟨v, _, _, ne, miss, hit⟩ := exit_step G h a i si
    obtain ⟨w, edge, safe⟩ := escape G h i v miss
    have diff : w ≠ a.val v := fun e => safe (e.symm ▸ hit)
    obtain ⟨p, wi, ⟨n, hn⟩, act⟩ := winning_edge G h v _ _ (a.property v) edge diff
    obtain ⟨b, lose, _⟩ := edge_witness G h v _ _ (a.property v) edge diff
    refine ⟨p, G.owner v, i, ne, wi, ⟨n+1, ?_⟩, fun x => lose.1.1 ⟨0, x⟩,
      fun x => si.1 ⟨0, x⟩⟩
    rw [play, iterate_succ_apply', show p.val^[n] G.start = v from hn, act]
    exact hit
  have four {m k : ℕ} (G : Game m k) (h : tight G) : 4 ≤ k ∧ (k ≤ 4 → ∀ i, G.start ∉ G.target i) := by
    classical
    obtain ⟨p, i, j, ij, wi, wj, mi, mj⟩ := winner_pair G h
    obtain ⟨a,b,ab,la,lb⟩ := two_losses G h p
    have ai : a ≠ i := fun e => la (e.symm ▸ wi)
    have aj : a ≠ j := fun e => la (e.symm ▸ wj)
    have bi : b ≠ i := fun e => lb (e.symm ▸ wi)
    have bj : b ≠ j := fun e => lb (e.symm ▸ wj)
    have card : ({a,b,i,j} : Finset (Fin k)).card = 4 := by
      simp [Finset.card_insert_of_notMem, ab, ai, aj, bi, bj, ij]
    have bound := Finset.card_le_univ ({a,b,i,j} : Finset (Fin k))
    rw [card, Fintype.card_fin] at bound
    refine ⟨bound, ?_⟩
    intro few x
    have all : ({a,b,i,j} : Finset (Fin k)) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [card, Finset.card_univ, Fintype.card_fin]; exact few)
    have hx : x ∈ ({a,b,i,j} : Finset (Fin k)) := all.symm ▸ Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact fun hit => la ⟨0, hit⟩
    · exact fun hit => lb ⟨0, hit⟩
    · exact mi
    · exact mj
  have disjoint_reachable {m k : ℕ} (G : Game m k) (h : tight G) (few : k ≤ 4) (p : Profile G) (n : ℕ)
      (i j) (hi : play G p.val n ∈ G.target i) (hj : play G p.val n ∈ G.target j) : i = j := by
    classical
    induction n with
    | zero => exact ((four G h).2 few i hi).elim
    | succ n ih =>
      let v := play G p.val n
      have step : play G p.val (n+1) = p.val v := iterate_succ_apply' _ _ _
      rw [step] at hi hj
      by_cases branch : ∃ z, G.E v z ∧ z ≠ p.val v
      · obtain ⟨z, e, ne⟩ := branch
        exact edge_separation G h few v _ _ (p.property v) e ne i j (.inr hi) (.inr hj)
      have pull (a) (hit : p.val v ∈ G.target a) : v ∈ G.target a := by
        by_contra no
        obtain ⟨w, e, miss⟩ := escape G h a v no
        exact branch ⟨w, e, fun eq => miss (eq.symm ▸ hit)⟩
      exact ih (pull i hi) (pull j hj)
  have universal_partner {m k : ℕ} (G : Game m k) (h : tight G) (few : k ≤ 4) (i j : Fin k)
      (ij : i ≠ j) (pair : partners G i j) :
      ∃ o, (o = i ∨ o = j) ∧ ∀ x, x ≠ o → partners G o x := by
    classical
    obtain ⟨p, wi, wj⟩ := pair
    obtain ⟨v, _, exits⟩ := conflict_simple G p (back G h) (fun ⟨σ, ne, _⟩ => h.1 ⟨σ, ne⟩)
    obtain ⟨a, la, va, oa, ha⟩ := exits _ (p.property v)
    obtain ⟨w, ew, wa⟩ := escape G h a v va
    obtain ⟨b, lb, _, ob, hb⟩ := exits w ew
    have ab : a ≠ b := fun e => wa (e.symm ▸ hb)
    have diff : w ≠ p.val v := fun e => wa (e.symm ▸ ha)
    have ai : a ≠ i := fun e => la (e.symm ▸ wi)
    have aj : a ≠ j := fun e => la (e.symm ▸ wj)
    have bi : b ≠ i := fun e => lb (e.symm ▸ wi)
    have bj : b ≠ j := fun e => lb (e.symm ▸ wj)
    have cases4 (x : Fin k) : x = a ∨ x = b ∨ x = i ∨ x = j := by
      have all : ({a,b,i,j} : Finset (Fin k)) = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_univ, Fintype.card_fin]
        simpa [Finset.card_insert_of_notMem, ab, ai, aj, bi, bj, ij] using few
      have hx : x ∈ ({a,b,i,j} : Finset (Fin k)) := all.symm ▸ Finset.mem_univ x
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
    have own := ((cases4 (G.owner v)).resolve_left oa).resolve_left ob
    refine ⟨G.owner v, own, ?_⟩
    have get (x u z) (edge : G.E v u) (alt : G.E v z) (d : z ≠ u)
        (hit : u ∈ G.target x) : partners G (G.owner v) x := by
      obtain ⟨q, win, ⟨n, hn⟩, act⟩ := winning_edge G h v u z edge alt d
      refine ⟨q, win, n+1, ?_⟩
      rw [play, iterate_succ_apply', show q.val^[n] G.start = v from hn, act]
      exact hit
    intro x _
    rcases cases4 x with rfl | rfl | rfl | rfl
    · exact get _ _ _ (p.property v) ew diff ha
    · exact get _ _ _ ew (p.property v) diff.symm hb
    · exact ⟨p, own.elim (fun e => e.symm ▸ wi) (fun e => e.symm ▸ wj), wi⟩
    · exact ⟨p, own.elim (fun e => e.symm ▸ wi) (fun e => e.symm ▸ wj), wj⟩
  have redirect {m k : ℕ} (G : Game m k) (p : Profile G) (v w) (hv : visits G p v) (edge : G.E v w) :
      ∃ q : Profile G, visits G q w ∧ q.val v = w ∧ ∀ x, x ≠ v → q.val x = p.val x := by
    classical
    let q : Profile G := ⟨update p.val v w,
      (forall_update_iff p.val G.E).2 ⟨edge, fun u _ => p.property u⟩⟩
    have away (u) (hu : u ≠ v) : q.val u = p.val u := update_of_ne hu _ _
    have here : q.val v = w := update_self _ _ _
    refine ⟨q, ?_, here, away⟩
    by_cases seen : visits G q v
    · obtain ⟨n, hn⟩ := seen
      refine ⟨n+1, ?_⟩
      rw [play, iterate_succ_apply', show q.val^[n] G.start = v from hn, here]
    have eq : play G q.val = play G p.val := by
      funext n
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [play, iterate_succ_apply'] at ih ⊢
        exact (away _ (fun e => seen ⟨n,e⟩)).trans (congrArg p.val ih)
    obtain ⟨n, hn⟩ := hv
    exact (seen ⟨n, by rw [eq, hn]⟩).elim
  have extension_obstruction {m k : ℕ} (G : Game m k) (bad : ¬ ∃ σ, IsPositionalNash G σ)
      (p : Profile G) (A : Set (Fin m)) (onPath : ∀ v ∈ A, visits G p v)
      (q : Profile G) (agrees : ∀ v ∈ A, q.val v = p.val v)
      (rescues : ∀ i, spoils G p i → Wins G i (play G q.val)) :
      ∃ j, ¬ Wins G j (play G q.val) ∧
        ∃ s : Profile G, (∀ v ∈ A, s.val v = p.val v) ∧ Wins G j (play G s.val) := by
    classical
    let C := fun v => ∃ s : Profile G, (∀ u ∈ A, s.val u = p.val u) ∧ visits G s v
    let r := fun v => if visits G q v then q.val v else p.val v
    have leg (v) : G.E v (r v) := by
      unfold r
      split
      · exact q.property v
      · exact p.property v
    have eq : play G r = play G q.val := by
      funext n
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [play, iterate_succ_apply'] at ih ⊢
        rw [ih]
        exact if_pos (show visits G q (q.val^[n] G.start) from ⟨n,rfl⟩)
    by_contra none
    apply bad
    refine ⟨r, leg, ?_⟩
    intro j loss ρ dev win
    rw [eq] at loss
    have avoid (v) (hv : C v) : v ∉ G.target j := by
      obtain ⟨s, fixed, t, hit⟩ := hv
      exact fun h => none ⟨j, loss, s, fixed, t, hit.symm ▸ h⟩
    have old (v) (hv : accessible G p j v) : v ∉ G.target j := by
      obtain ⟨s, follow, t, ht⟩ := hv
      intro hit
      apply loss
      apply rescues j
      refine ⟨?_, play G s.val, ⟨rfl, ?_⟩, t, ht.symm ▸ hit⟩
      · exact fun w => none ⟨j, loss, p, fun _ _ => rfl, w⟩
      intro u
      change G.E (s.val^[u] G.start) (s.val^[u+1] G.start) ∧
        (G.owner (s.val^[u] G.start) ≠ j → s.val^[u+1] G.start = p.val _)
      rw [iterate_succ_apply']
      exact ⟨s.property _, follow _⟩
    have inv (n : ℕ) : C (ρ n) ∨ accessible G p j (ρ n) := by
      induction n with
      | zero => exact Or.inl ⟨q, agrees, 0, dev.1.symm⟩
      | succ n ih =>
        obtain ⟨edge, force⟩ := dev.2 n
        by_cases good : C (ρ n) ∧ (ρ n ∈ A → ρ (n+1) = p.val (ρ n))
        · obtain ⟨⟨s, fixed, seen⟩, ok⟩ := good
          obtain ⟨u, hu, act, away⟩ := redirect G s _ _ seen edge
          refine Or.inl ⟨u, ?_, hu⟩
          intro x hx
          by_cases e : x = ρ n
          · subst x
            exact act.trans (ok hx)
          exact (away x e).trans (fixed x hx)
        have prev : accessible G p j (ρ n) := by
          rcases ih with inside | acc
          · have ha : ρ n ∈ A := by
              by_contra no
              exact good ⟨inside, fun h => (no h).elim⟩
            exact ⟨p, fun _ _ => rfl, onPath _ ha⟩
          exact acc
        have allowed (ne : G.owner (ρ n) ≠ j) : ρ (n+1) = p.val (ρ n) := by
          rw [force ne]
          unfold r
          split
          next hv =>
            exact (good ⟨⟨q, agrees, hv⟩, fun ha =>
              (force ne).trans ((if_pos hv).trans (agrees _ ha))⟩).elim
          next => rfl
        obtain ⟨s, follow, seen⟩ := prev
        obtain ⟨u, hu, act, away⟩ := redirect G s _ _ seen edge
        refine Or.inr ⟨u, ?_, hu⟩
        intro x ne
        by_cases e : x = ρ n
        · subst x
          exact act.trans (allowed ne)
        exact (away x e).trans (follow x ne)
    obtain ⟨n, hit⟩ := win
    exact ((inv n).elim (avoid _) (old _)) hit
  have exclusive_prefix {m k : ℕ} (G : Game m k) (bad : ¬ ∃ σ, IsPositionalNash G σ)
      (p : Profile G) (i b : Fin k) (only : sole G p i)
      (exclusive : ∀ j, partners G b j → j = b ∨ j = i)
      (n : ℕ) (hit : play G p.val n ∈ G.target b)
      (q : Profile G) (keep : ∀ t < n, q.val (play G p.val t) = p.val (play G p.val t)) :
      ¬ Wins G i (play G q.val) := by
    intro win
    let A : Set (Fin m) := {v | ∃ t < n, play G p.val t = v}
    have forcedWin (f : Profile G) (agree : ∀ v ∈ A, f.val v = p.val v) :
        Wins G b (play G f.val) := by
      have same (t) (bound : t ≤ n) : play G f.val t = play G p.val t := by
        induction t with
        | zero => rfl
        | succ t ih =>
          simp only [play, iterate_succ_apply'] at ih ⊢
          rw [ih (Nat.le_of_succ_le bound)]
          exact agree _ ⟨t, bound, rfl⟩
      exact ⟨n, (same n le_rfl).symm ▸ hit⟩
    have subset : ∀ v ∈ A, visits G p v := by
      rintro _ ⟨t, _, rfl⟩
      exact ⟨t, rfl⟩
    have fixed : ∀ v ∈ A, q.val v = p.val v := by
      rintro _ ⟨t, lt, rfl⟩
      exact keep t lt
    obtain ⟨j, loss, s, agree, wj⟩ :=
      extension_obstruction G bad p A subset q fixed (fun x sx => (only.2 x sx).symm ▸ win)
    rcases exclusive j ⟨s, forcedWin s agree, wj⟩ with rfl | rfl
    · exact loss (forcedWin q fixed)
    · exact loss win
  have conflict_two_partners {m k : ℕ} (G : Game m k) (h : tight G) (p : Profile G) :
      ∃ v i j, ¬ visits G p v ∧ i ≠ j ∧
        ¬ Wins G i (play G p.val) ∧ ¬ Wins G j (play G p.val) ∧
        G.owner v ≠ i ∧ G.owner v ≠ j ∧
        v ∉ G.target i ∧ v ∉ G.target j ∧
        (∃ w, G.E v w ∧ w ∈ G.target i) ∧ (∃ w, G.E v w ∧ w ∈ G.target j) ∧
        partners G (G.owner v) i ∧ partners G (G.owner v) j := by
    classical
    obtain ⟨v, off, all⟩ := conflict_simple G p (back G h) (fun ⟨σ, ne, _⟩ => h.1 ⟨σ, ne⟩)
    obtain ⟨i, li, vi, oi, hi⟩ := all (p.val v) (p.property v)
    obtain ⟨w, ew, wi⟩ := escape G h i v vi
    obtain ⟨j, lj, vj, oj, hj⟩ := all w ew
    have diff : w ≠ p.val v := fun e => wi (e.symm ▸ hi)
    have ij : i ≠ j := fun e => wi (e.symm ▸ hj)
    have get (x u z) (eu : G.E v u) (ez : G.E v z) (ne : z ≠ u) (hu : u ∈ G.target x) :
        partners G (G.owner v) x := by
      obtain ⟨q, win, ⟨n, hn⟩, act⟩ := winning_edge G h v u z eu ez ne
      refine ⟨q, win, n + 1, ?_⟩
      rw [play, iterate_succ_apply', show q.val^[n] G.start = v from hn, act]
      exact hu
    exact ⟨v, i, j, off, ij, li, lj, oi, oj, vi, vj,
      ⟨p.val v, p.property v, hi⟩, ⟨w, ew, hj⟩,
      get i (p.val v) w (p.property v) ew diff hi,
      get j w (p.val v) ew (p.property v) diff.symm hj⟩
  have branch_target_avoiding {m k : ℕ} (G : Game m k) (h : tight G) (v w z : Fin m)
      (hw : G.E v w) (hz : G.E v z) (ne : z ≠ w) :
      ∃ (ρ : ℕ → Fin m) (d : ℕ),
        ρ 0 = w ∧ ρ d ∈ G.target (G.owner v) ∧
        (∀ t < d, G.E (ρ t) (ρ (t + 1)) ∧ ρ t ≠ v) := by
    classical
    let R := fun a b => G.E a b ∧ (a = v → b ≠ w)
    have r : face G R := by
      refine ⟨?_, fun _ _ e => e.1, v, w, hw, fun e => e.2 rfl rfl⟩
      intro a
      by_cases ha : a = v
      · subst a; exact ⟨z, hz, fun _ => ne⟩
      obtain ⟨b, hb⟩ := G.hasSucc a
      exact ⟨b, hb, fun e => (ha e).elim⟩
    obtain ⟨σ, leg, stable⟩ := h.2.1 R r G.target
    let p : Profile G := ⟨σ, fun a => (leg a).1⟩
    obtain ⟨i, loss, ρ, dev, hit⟩ := has_spoiler G h p
    obtain ⟨q, follow, n, hn⟩ := realize G p i ρ dev (Nat.find hit)
    have win : Wins G i (play G q.val) := ⟨n, hn.symm ▸ Nat.find_spec hit⟩
    have uses : ∃ s, play G q.val s = v ∧ q.val v = w := by
      by_contra no
      apply stable i loss (play G q.val) _ win
      refine ⟨rfl, ?_⟩
      intro s
      change R (q.val^[s] G.start) (q.val^[s + 1] G.start) ∧
        (G.owner (q.val^[s] G.start) ≠ i → q.val^[s + 1] G.start = σ _)
      rw [iterate_succ_apply']
      exact ⟨⟨q.property _, fun e eq => no ⟨s, e, e ▸ eq⟩⟩, follow _⟩
    obtain ⟨_, _, act⟩ := uses
    have own : G.owner v = i := by
      by_contra other
      exact (leg v).2 rfl ((follow v other).symm.trans act)
    subst i
    have qhit : ∃ t, play G q.val t ∈ G.target (G.owner v) := win
    let tmin := Nat.find qhit
    have htmin : play G q.val tmin ∈ G.target (G.owner v) := Nat.find_spec qhit
    -- Must visit v strictly before tmin (else q avoids (v, w) up to tmin, contradicting stability of σ in R).
    have hvis : ∃ s < tmin, play G q.val s = v := by
      by_contra! none
      let f : ℕ → Fin m := fun t => if t ≤ tmin then play G q.val t else σ^[t - tmin] (play G q.val tmin)
      apply stable (G.owner v) loss f _ ⟨tmin, by simp [f, htmin]⟩
      refine ⟨by simp [f, play], ?_⟩
      intro t
      by_cases hlt : t < tmin
      · have h1 : f t = play G q.val t := if_pos (Nat.le_of_lt hlt)
        have h2 : f (t + 1) = play G q.val (t + 1) := if_pos hlt
        rw [h1, h2]
        have step : play G q.val (t + 1) = q.val (play G q.val t) := iterate_succ_apply' _ _ _
        rw [step]
        exact ⟨⟨q.property _, fun e => (none t hlt e).elim⟩, fun hne => follow _ hne⟩
      · have hge : tmin ≤ t := Nat.le_of_not_lt hlt
        have h1 : f t = σ^[t - tmin] (play G q.val tmin) := by
          by_cases he : t = tmin
          · subst he; simp [f]
          · exact if_neg (by omega)
        have h2 : f (t + 1) = σ^[t + 1 - tmin] (play G q.val tmin) := if_neg (by omega)
        rw [h1, h2, show t + 1 - tmin = (t - tmin) + 1 by omega, iterate_succ_apply']
        exact ⟨leg _, fun _ => rfl⟩
    -- Take the largest s < tmin with play q s = v.
    have hS : ∃ r, r < tmin ∧ play G q.val (tmin - 1 - r) = v := by
      obtain ⟨s, hs, eq⟩ := hvis
      exact ⟨tmin - 1 - s, by omega, by rwa [show tmin - 1 - (tmin - 1 - s) = s by omega]⟩
    let r0 := Nat.find hS
    have hr0 := Nat.find_spec hS
    let s0 := tmin - 1 - r0
    have hs0_lt : s0 < tmin := by omega
    have hs0_eq : play G q.val s0 = v := hr0.2
    have hs0_last : ∀ s, s0 < s → s < tmin → play G q.val s ≠ v := by
      intro s hgt hlt eq
      have := Nat.find_min hS (show tmin - 1 - s < r0 by omega)
      exact this ⟨by omega, by rwa [show tmin - 1 - (tmin - 1 - s) = s by omega]⟩
    refine ⟨fun t => play G q.val (s0 + 1 + t), tmin - (s0 + 1), ?_, ?_, ?_⟩
    · change play G q.val (s0 + 1) = w
      rw [play, iterate_succ_apply', show q.val^[s0] G.start = v from hs0_eq, act]
    · dsimp only
      rw [show s0 + 1 + (tmin - (s0 + 1)) = tmin by omega]
      exact htmin
    · intro t ht
      refine ⟨?_, hs0_last (s0 + 1 + t) (by omega) (by omega)⟩
      change G.E (q.val^[s0 + 1 + t] G.start) (q.val^[s0 + 1 + t + 1] G.start)
      rw [iterate_succ_apply']
      exact q.property _
  have star_entry_owner {m k : ℕ} (G : Game m k) (h : tight G) (few : k ≤ 4) (c0 b : Fin k)
      (star : ∀ x y, x ≠ c0 → y ≠ c0 → x ≠ y → ¬ partners G x y)
      (bc : b ≠ c0) (v w : Fin m) (hv : v ∉ G.target b) (hw : G.E v w) (ht : w ∈ G.target b) :
      G.owner v = c0 ∧ (∃ z, G.E v z ∧ z ≠ w) ∧ ∀ i, v ∉ G.target i := by
    classical
    obtain ⟨z, hz, mz⟩ := escape G h b v hv
    have ne : z ≠ w := fun e => mz (e.symm ▸ ht)
    have no_targ (i : Fin k) : v ∉ G.target i := by
      intro hi
      have eq := edge_separation G h few v w z hw hz ne i b (.inl hi) (.inr ht)
      exact hv (eq ▸ hi)
    have own : G.owner v = c0 := by
      by_contra hnc
      by_cases hob : G.owner v = b
      · exact hv (hob ▸ back G h v w hw (hob.symm ▸ ht))
      obtain ⟨q, win, ⟨n, hn⟩, act⟩ := winning_edge G h v w z hw hz ne
      refine star (G.owner v) b hnc bc hob ⟨q, win, n + 1, ?_⟩
      rw [play, iterate_succ_apply', show q.val^[n] G.start = v from hn, act]
      exact ht
    exact ⟨own, ⟨z, hz, ne⟩, no_targ⟩
  have star_conflict_owner {m k : ℕ} (G : Game m k) (h : tight G) (few : k ≤ 4) (c0 : Fin k)
      (star : ∀ x y, x ≠ c0 → y ≠ c0 → x ≠ y → ¬ partners G x y)
      (p : Profile G) :
      ∃ v i j, ¬ visits G p v ∧ G.owner v = c0 ∧ i ≠ c0 ∧ j ≠ c0 ∧ i ≠ j ∧
        ¬ Wins G i (play G p.val) ∧ ¬ Wins G j (play G p.val) ∧
        (∀ a, v ∉ G.target a) ∧
        (∃ w, G.E v w ∧ w ∈ G.target i) ∧ (∃ w, G.E v w ∧ w ∈ G.target j) := by
    obtain ⟨v, i, j, off, ij, li, lj, oi, oj, vi, vj, ⟨wi, ewi, hi⟩, ⟨wj, ewj, hj⟩, pi, pj⟩ :=
      conflict_two_partners G h p
    have own : G.owner v = c0 := by
      by_contra hnc
      have ic : i = c0 := by
        by_contra hic; exact star _ _ hnc hic oi pi
      have jc : j = c0 := by
        by_contra hjc; exact star _ _ hnc hjc oj pj
      exact ij (ic.trans jc.symm)
    have ic : i ≠ c0 := fun e => oi (own.trans e.symm)
    have jc : j ≠ c0 := fun e => oj (own.trans e.symm)
    have no_targ (a : Fin k) : v ∉ G.target a :=
      (star_entry_owner G h few c0 i star ic v wi vi ewi hi).2.2 a
    exact ⟨v, i, j, off, own, ic, jc, ij, li, lj, no_targ, ⟨wi, ewi, hi⟩, ⟨wj, ewj, hj⟩⟩
  have trap_patch_prefix_owner {m k : ℕ} (G : Game m k) (h : tight G) (few : k ≤ 4)
      (p : Profile G) (a b c d : Fin k)
      (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
      (na nb : ℕ) (ha : play G p.val na ∈ G.target a) (hb : play G p.val nb ∈ G.target b)
      (lc : ¬ Wins G c (play G p.val)) (ld : ¬ Wins G d (play G p.val)) :
      (∃ t < max na nb, G.owner (play G p.val t) = c) ∧
      (¬ partners G b c → ∃ t < nb, G.owner (play G p.val t) = c) := by
    classical
    have choice (v : Fin m) : ∃ w, G.E v w ∧
        (visits G p v → w = p.val v) ∧
        (¬ visits G p v → v ∉ G.target d → G.owner v ≠ d → w ∉ G.target d) := by
      by_cases hv : visits G p v
      · exact ⟨p.val v, p.property v, fun _ => rfl, fun hn => (hn hv).elim⟩
      by_cases hd : v ∉ G.target d
      · obtain ⟨w, ew, hw⟩ := escape G h d v hd
        exact ⟨w, ew, fun h' => (hv h').elim, fun _ _ _ => hw⟩
      obtain ⟨w, ew⟩ := G.hasSucc v
      exact ⟨w, ew, fun h' => (hv h').elim, fun _ h' => (hd h').elim⟩
    choose σ leg onOrb offOrb using choice
    let q : Profile G := ⟨σ, leg⟩
    have same : play G q.val = play G p.val := by
      funext t
      induction t with
      | zero => rfl
      | succ t ih =>
        simp only [play, iterate_succ_apply'] at ih ⊢
        rw [ih]
        exact onOrb _ ⟨t, rfl⟩
    -- d cannot spoil q: U_d is invariant under all d-deviations from q.
    have noD : ¬ spoils G q d := by
      rintro ⟨_, ρ, dev, t, hit⟩
      have inv : ∀ s, ρ s ∉ G.target d := by
        intro s
        induction s with
        | zero => rw [dev.1]; exact (four G h).2 few d
        | succ s ih =>
          by_cases ho : G.owner (ρ s) = d
          · intro ht; exact ih (ho ▸ back G h (ρ s) (ρ (s + 1)) (dev.2 s).1 (ho.symm ▸ ht))
          rw [(dev.2 s).2 ho]
          by_cases hv : visits G p (ρ s)
          · change σ (ρ s) ∉ G.target d
            rw [onOrb _ hv]
            obtain ⟨r, hr⟩ := hv
            intro ht
            exact ld ⟨r + 1, by rw [play, iterate_succ_apply', show p.val^[r] G.start = ρ s from hr]; exact ht⟩
          exact offOrb _ hv ih ho
      exact inv t hit
    -- Since a, b win on q and d cannot spoil q, c must spoil q!
    obtain ⟨i, si⟩ := has_spoiler G h q
    have ic : i = c := by
      have all4 (x : Fin k) : x = a ∨ x = b ∨ x = c ∨ x = d := by
        have s : ({a, b, c, d} : Finset (Fin k)) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
            rw [Finset.card_univ, Fintype.card_fin]
            have : ({a, b, c, d} : Finset (Fin k)).card = 4 := by
              simp [Finset.card_insert_of_notMem, ab, ac, ad, bc, bd, cd]
            omega)
        have hx : x ∈ ({a, b, c, d} : Finset (Fin k)) := s.symm ▸ Finset.mem_univ x
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
      rcases all4 i with rfl | rfl | rfl | rfl
      · exact (si.1 ⟨na, same.symm ▸ ha⟩).elim
      · exact (si.1 ⟨nb, same.symm ▸ hb⟩).elim
      · rfl
      · exact (noD si).elim
    subst i
    obtain ⟨_, ρ, dev, t, hit⟩ := si
    have dev_pref (N : ℕ) (no_own : ∀ s < N, G.owner (play G p.val s) ≠ c) :
        ∃ r : Profile G, (∀ s < N, play G r.val s = play G p.val s) ∧
          play G r.val N = play G p.val N ∧ Wins G c (play G r.val) := by
      obtain ⟨r, follow, u, hu⟩ := realize G q c ρ dev t
      have agree : ∀ s ≤ N, play G r.val s = play G p.val s := by
        intro s hs
        induction s with
        | zero => rfl
        | succ s ih =>
          have ih' := ih (Nat.le_of_succ_le hs)
          have step_r : play G r.val (s + 1) = r.val (play G r.val s) := iterate_succ_apply' _ _ _
          have step_p : play G p.val (s + 1) = p.val (play G p.val s) := iterate_succ_apply' _ _ _
          rw [step_r, ih', follow _ (no_own s hs)]
          change σ (play G p.val s) = play G p.val (s + 1)
          rw [onOrb _ ⟨s, rfl⟩, ← step_p]
      exact ⟨r, fun s hs => agree s (Nat.le_of_lt hs), agree N le_rfl, u, hu.symm ▸ hit⟩
    constructor
    · by_contra! none
      obtain ⟨r, agr, eqN, wc⟩ := dev_pref (max na nb) none
      have wa : Wins G a (play G r.val) := by
        rcases le_max_left na nb |>.eq_or_lt with e | lt
        · exact ⟨na, by rw [e, eqN, ← e]; exact ha⟩
        · exact ⟨na, by rw [agr na lt]; exact ha⟩
      have wb : Wins G b (play G r.val) := by
        rcases le_max_right na nb |>.eq_or_lt with e | lt
        · exact ⟨nb, by rw [e, eqN, ← e]; exact hb⟩
        · exact ⟨nb, by rw [agr nb lt]; exact hb⟩
      -- r wins for a, b, and c — contradicts two_losses!
      obtain ⟨x, y, xy, lx, ly⟩ := two_losses G h r
      have all4 (z : Fin k) : z = a ∨ z = b ∨ z = c ∨ z = d := by
        have s : ({a, b, c, d} : Finset (Fin k)) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
            rw [Finset.card_univ, Fintype.card_fin]
            have : ({a, b, c, d} : Finset (Fin k)).card = 4 := by
              simp [Finset.card_insert_of_notMem, ab, ac, ad, bc, bd, cd]
            omega)
        have hz : z ∈ ({a, b, c, d} : Finset (Fin k)) := s.symm ▸ Finset.mem_univ z
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
      have xd : x = d := by
        rcases all4 x with rfl | rfl | rfl | rfl
        · exact (lx wa).elim
        · exact (lx wb).elim
        · exact (lx wc).elim
        · rfl
      have yd : y = d := by
        rcases all4 y with rfl | rfl | rfl | rfl
        · exact (ly wa).elim
        · exact (ly wb).elim
        · exact (ly wc).elim
        · rfl
      exact xy (xd.trans yd.symm)
    · intro nonp
      by_contra! none
      obtain ⟨r, _, eqN, wc⟩ := dev_pref nb none
      exact nonp ⟨r, ⟨nb, eqN.symm ▸ hb⟩, wc⟩
  have four_with_empty_target {m : ℕ} (G : Game m 4) (b : Fin 4) (empty : G.target b = ∅) :
      ∃ σ, IsPositionalNash G σ := by
    classical
    -- Helper: any game with k = 3 has a positional NE.
    have three_ne (H : Game m 3) : ∃ σ, IsPositionalNash H σ := by
      by_contra bad
      obtain ⟨F, _, _, _, hF⟩ := minimize H bad
      have h4 : 4 ≤ 3 := (four F hF).1
      omega
    -- Pick a successor at every vertex for b, and a player c ≠ b.
    choose f leg using G.hasSucc
    let c : Fin 3 := 0
    let e : Fin 3 ↪ Fin 4 := b.succAboveEmb
    -- Inverse map Fin 4 → Fin 3 sending b to c and e j to j.
    let proj : Fin 4 → Fin 3 := fun x =>
      if hx : x = b then c else Classical.choose (Fin.exists_succAbove_eq hx)
    have proj_e (j : Fin 3) : proj (e j) = j := by
      have hne : e j ≠ b := Fin.succAbove_ne b j
      simp only [proj, hne, ↓reduceDIte]
      exact Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))
    let R : Fin m → Fin m → Prop := fun v w => if G.owner v = b then w = f v else G.E v w
    have hasR : ∀ v, ∃ w, R v w := fun v => by
      dsimp [R]; split
      · exact ⟨f v, rfl⟩
      · exact G.hasSucc v
    let H : Game m 3 := {
      E := R
      hasSucc := hasR
      owner := fun v => proj (G.owner v)
      target := fun j => G.target (e j)
      start := G.start
    }
    obtain ⟨σ, hlegH, hneH⟩ := three_ne H
    have hlegG : ∀ v, G.E v (σ v) := fun v => by
      have hv := hlegH v
      dsimp [H, R] at hv
      split at hv
      · exact hv ▸ leg v
      · exact hv
    refine ⟨σ, hlegG, ?_⟩
    intro i loss ρ dev win
    by_cases hib : i = b
    · subst hib
      obtain ⟨t, ht⟩ := win
      rw [empty] at ht
      exact ht
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hib
    apply hneH j loss ρ _ win
    refine ⟨dev.1, ?_⟩
    intro t
    obtain ⟨edge, force⟩ := dev.2 t
    refine ⟨?_, ?_⟩
    · dsimp [H, R]
      split_ifs with ho
      · have hne : G.owner (ρ t) ≠ e j := fun eq => (Fin.succAbove_ne b j) (eq.symm.trans ho)
        rw [force hne]
        have hσ := hlegH (ρ t)
        dsimp [H, R] at hσ
        rwa [if_pos ho] at hσ
      · exact edge
    · intro hne
      apply force
      intro eq
      exact hne (by change proj (G.owner (ρ t)) = j; rw [eq]; exact proj_e j)
  have trap_subgame_exists {m : ℕ} (G : Game m 4) (h : tight G) (b : Fin 4) :
      ∃ p : Profile G, (∀ t, play G p.val t ∉ G.target b) ∧ ¬ spoils G p b ∧
        (∀ i, spoils G p i → i ≠ b ∧ partners G b i ∧
          ∀ ρ, IsDeviation G p.val i ρ → ∀ t, ρ t ∈ G.target i →
            ∃ s < t, ρ s ∈ G.target b) := by
    classical
    let R : Fin m → Fin m → Prop := fun v w =>
      G.E v w ∧ (v ∉ G.target b → w ∉ G.target b)
    have hasR : ∀ v, ∃ w, R v w := fun v => by
      by_cases hv : v ∉ G.target b
      · obtain ⟨w, ew, hw⟩ := escape G h b v hv
        exact ⟨w, ew, fun _ => hw⟩
      · obtain ⟨w, ew⟩ := G.hasSucc v
        exact ⟨w, ew, fun h' => (hv h').elim⟩
    let H : Game m 4 := {
      E := R
      hasSucc := hasR
      owner := G.owner
      target := fun i => if i = b then ∅ else G.target i
      start := G.start
    }
    obtain ⟨σ, hlegH, hneH⟩ := four_with_empty_target H b (by simp [H])
    let p : Profile G := ⟨σ, fun v => (hlegH v).1⟩
    have stay : ∀ t, play G p.val t ∉ G.target b := by
      intro t
      induction t with
      | zero => exact (four G h).2 le_rfl b
      | succ t ih =>
        rw [play, iterate_succ_apply']
        exact (hlegH _).2 ih
    have noB : ¬ spoils G p b := by
      rintro ⟨_, ρ, dev, t, hit⟩
      have inv : ∀ s, ρ s ∉ G.target b := by
        intro s
        induction s with
        | zero => rw [dev.1]; exact (four G h).2 le_rfl b
        | succ s ih =>
          by_cases ho : G.owner (ρ s) = b
          · intro ht; exact ih (ho ▸ back G h (ρ s) (ρ (s + 1)) (dev.2 s).1 (ho.symm ▸ ht))
          rw [(dev.2 s).2 ho]
          exact (hlegH _).2 ih
      exact inv t hit
    refine ⟨p, stay, noB, ?_⟩
    intro i si
    have ib : i ≠ b := fun e => noB (e ▸ si)
    have hits_b (ρ : ℕ → Fin m) (dev : IsDeviation G p.val i ρ) (t : ℕ) (ht : ρ t ∈ G.target i) :
        ∃ s < t, ρ s ∈ G.target b := by
      by_contra! none
      -- If ρ avoids T_b up to t (and at t, since i ≠ b and ρ t is reachable!), extend with σ.
      have hit_not_b : ρ t ∉ G.target b := by
        obtain ⟨r, _, u, hu⟩ := realize G p i ρ dev t
        intro hb
        exact ib (disjoint_reachable G h le_rfl r u i b (hu.symm ▸ ht) (hu.symm ▸ hb))
      let f : ℕ → Fin m := fun s => if s ≤ t then ρ s else σ^[s - t] (ρ t)
      have hlossH : ¬ Wins H i (play H σ) := by
        intro ⟨u, hu⟩
        apply si.1
        refine ⟨u, ?_⟩
        change play G σ u ∈ G.target i
        simpa [H, ib, play] using hu
      apply hneH i hlossH f _ ⟨t, by simpa [H, ib, f] using ht⟩
      refine ⟨by simp [H, f, dev.1], ?_⟩
      intro s
      by_cases hlt : s < t
      · have h1 : f s = ρ s := if_pos (Nat.le_of_lt hlt)
        have h2 : f (s + 1) = ρ (s + 1) := if_pos hlt
        rw [h1, h2]
        refine ⟨⟨(dev.2 s).1, fun _ => ?_⟩, fun ho => (dev.2 s).2 ho⟩
        by_cases he : s + 1 = t
        · exact he ▸ hit_not_b
        · exact none (s + 1) (by omega)
      · have h1 : f s = σ^[s - t] (ρ t) := by
          by_cases he : s = t
          · subst he; simp [f]
          · exact if_neg (by omega)
        have h2 : f (s + 1) = σ^[s + 1 - t] (ρ t) := if_neg (by omega)
        rw [h1, h2, show s + 1 - t = (s - t) + 1 by omega, iterate_succ_apply']
        exact ⟨hlegH _, fun _ => rfl⟩
    obtain ⟨_, ρ, dev, t, ht⟩ := si
    obtain ⟨r, follow, u, hu⟩ := realize G p i ρ dev t
    have dev_r : IsDeviation G p.val i (play G r.val) := ⟨rfl, fun n => by
      change G.E (r.val^[n] G.start) (r.val^[n + 1] G.start) ∧
        (G.owner (r.val^[n] G.start) ≠ i → r.val^[n + 1] G.start = p.val _)
      rw [iterate_succ_apply']
      exact ⟨r.property _, follow _⟩⟩
    have hr_win : play G r.val u ∈ G.target i := hu.symm ▸ ht
    obtain ⟨s, _, hs⟩ := hits_b (play G r.val) dev_r u hr_win
    exact ⟨ib, ⟨r, ⟨s, hs⟩, ⟨u, hr_win⟩⟩, hits_b⟩
  have diamond_prefix {m k : ℕ} (G : Game m k) (bad : ¬ ∃ σ, IsPositionalNash G σ)
      (p : Profile G) (i b w : Fin k) (only : sole G p i)
      (nbrs : ∀ j, partners G b j → j = b ∨ j = i ∨ j = w)
      (n : ℕ) (hit : play G p.val n ∈ G.target b)
      (q : Profile G) (keep : ∀ t < n, q.val (play G p.val t) = p.val (play G p.val t))
      (win : Wins G i (play G q.val)) :
      ¬ Wins G w (play G q.val) ∧
        ∃ s : Profile G, (∀ t < n, s.val (play G p.val t) = p.val (play G p.val t)) ∧
          Wins G b (play G s.val) ∧ Wins G w (play G s.val) := by
    let A : Set (Fin m) := {v | ∃ t < n, play G p.val t = v}
    have forcedWin (f : Profile G) (agree : ∀ v ∈ A, f.val v = p.val v) :
        Wins G b (play G f.val) := by
      have same (t) (bound : t ≤ n) : play G f.val t = play G p.val t := by
        induction t with
        | zero => rfl
        | succ t ih =>
          simp only [play, iterate_succ_apply'] at ih ⊢
          rw [ih (Nat.le_of_succ_le bound)]
          exact agree _ ⟨t, bound, rfl⟩
      exact ⟨n, (same n le_rfl).symm ▸ hit⟩
    have subset : ∀ v ∈ A, visits G p v := by rintro _ ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
    have fixed : ∀ v ∈ A, q.val v = p.val v := by rintro _ ⟨t, lt, rfl⟩; exact keep t lt
    obtain ⟨j, loss, s, agree, wj⟩ :=
      extension_obstruction G bad p A subset q fixed (fun x sx => (only.2 x sx).symm ▸ win)
    have wb := forcedWin s agree
    rcases nbrs j ⟨s, wb, wj⟩ with rfl | rfl | rfl
    · exact (loss (forcedWin q fixed)).elim
    · exact (loss win).elim
    · exact ⟨loss, s, fun t lt => agree _ ⟨t, lt, rfl⟩, wb, wj⟩
  have k4_partner_trichotomy {m : ℕ} (G : Game m 4) (h : tight G) :
      (∃ c0 : Fin 4, (∀ x, x ≠ c0 → partners G c0 x) ∧
        ∀ x y, x ≠ c0 → y ≠ c0 → x ≠ y → ¬ partners G x y) ∨
      (∃ u0 u1 a b : Fin 4, u0 ≠ u1 ∧ u0 ≠ a ∧ u0 ≠ b ∧ u1 ≠ a ∧ u1 ≠ b ∧ a ≠ b ∧
        ¬ partners G a b ∧
        (∀ x, x ≠ u0 → partners G u0 x) ∧
        (∀ x, x ≠ u1 → partners G u1 x)) ∨
      (∀ x y : Fin 4, x ≠ y → partners G x y) := by
    classical
    have sym {x y : Fin 4} : partners G x y → partners G y x := fun ⟨p, hx, hy⟩ => ⟨p, hy, hx⟩
    -- Pick a pair of distinct partners from winner_pair.
    obtain ⟨p0, x0, y0, xy0, hx0, hy0, _, _⟩ := winner_pair G h
    obtain ⟨c0, _, hc0⟩ := universal_partner G h le_rfl x0 y0 xy0 ⟨p0, hx0, hy0⟩
    -- Check if there is any non-partner pair among the other 3 players.
    by_cases all : ∀ x y : Fin 4, x ≠ y → partners G x y
    · exact Or.inr (Or.inr all)
    push Not at all
    obtain ⟨a, b, ab, nab⟩ := all
    have ac0 : a ≠ c0 := fun e => nab (e.symm ▸ hc0 b (e ▸ ab.symm))
    have bc0 : b ≠ c0 := fun e => nab (e.symm ▸ sym (hc0 a (e ▸ ab)))
    -- Let c1 be the 4th player (distinct from c0, a, b).
    have ex_c1 : ∃ c1 : Fin 4, c1 ≠ c0 ∧ c1 ≠ a ∧ c1 ≠ b := by
      by_contra! none
      have sub : (Finset.univ : Finset (Fin 4)) ⊆ {c0, a, b} := by
        intro x _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra h'
        push Not at h'
        exact h'.2.2 (none x h'.1 h'.2.1)
      have hcard := Finset.card_le_card sub
      have h3 : ({c0, a, b} : Finset (Fin 4)).card ≤ 3 := by
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨c1, c10, c1a, c1b⟩ := ex_c1
    have all4 (x : Fin 4) : x = c0 ∨ x = c1 ∨ x = a ∨ x = b := by
      have s : ({c0, c1, a, b} : Finset (Fin 4)) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
          rw [Finset.card_univ, Fintype.card_fin]
          have : ({c0, c1, a, b} : Finset (Fin 4)).card = 4 := by
            simp [Finset.card_insert_of_notMem, c1a, c1b, ab, c10.symm, ac0.symm, bc0.symm]
          omega)
      have hx : x ∈ ({c0, c1, a, b} : Finset (Fin 4)) := s.symm ▸ Finset.mem_univ x
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
    by_cases ha1 : partners G c1 a
    · -- Then one of c1, a is universal. Since ¬ partners a b, c1 must be universal!
      obtain ⟨u, hu, huniv⟩ := universal_partner G h le_rfl c1 a c1a ha1
      have uc1 : u = c1 := by
        rcases hu with rfl | rfl
        · rfl
        · exact (nab (huniv b ab.symm)).elim
      subst u
      exact Or.inr (Or.inl ⟨c0, c1, a, b, c10.symm, ac0.symm, bc0.symm, c1a, c1b, ab, nab, hc0, huniv⟩)
    by_cases hb1 : partners G c1 b
    · obtain ⟨u, hu, huniv⟩ := universal_partner G h le_rfl c1 b c1b hb1
      have uc1 : u = c1 := by
        rcases hu with rfl | rfl
        · rfl
        · exact (nab (sym (huniv a ab))).elim
      subst u
      exact Or.inr (Or.inl ⟨c0, c1, a, b, c10.symm, ac0.symm, bc0.symm, c1a, c1b, ab, nab, hc0, huniv⟩)
    -- Neither (c1, a), (c1, b), nor (a, b) are partners: Star K_{1,3} with center c0!
    refine Or.inl ⟨c0, hc0, ?_⟩
    intro x y hx hy xy
    rcases all4 x with rfl | rfl | rfl | rfl <;> rcases all4 y with rfl | rfl | rfl | rfl
    all_goals try exact (hx rfl).elim
    all_goals try exact (hy rfl).elim
    all_goals try exact (xy rfl).elim
    · exact ha1
    · exact hb1
    · exact fun hp => ha1 (sym hp)
    · exact nab
    · exact fun hp => hb1 (sym hp)
    · exact fun hp => nab (sym hp)
  have extend_along_path {m k : ℕ} (G : Game m k) (p : Profile G) (A : Set (Fin m)) (n : ℕ)
      (hA : A = {v | ∃ t < n, play G p.val t = v})
      (ρ : ℕ → Fin m) (d : ℕ) (h0 : ρ 0 = play G p.val n)
      (step : ∀ t < d, G.E (ρ t) (ρ (t + 1)) ∧ ρ t ∉ A) :
      ∃ (s : Profile G) (l : ℕ), (∀ v ∈ A, s.val v = p.val v) ∧ play G s.val (n + l) = ρ d := by
    classical
    -- Shorten to minimal length so ρ 0, ..., ρ (d - 1) are pairwise distinct.
    have hex : ∃ l, ∃ σ : ℕ → Fin m, σ 0 = play G p.val n ∧ σ l = ρ d ∧
        ∀ t < l, G.E (σ t) (σ (t + 1)) ∧ σ t ∉ A := ⟨d, ρ, h0, rfl, step⟩
    let l := Nat.find hex
    obtain ⟨σ, hs0, hsl, hstep⟩ := Nat.find_spec hex
    have hinj : ∀ a b, a < l → b < l → σ a = σ b → a = b := by
      intro a b ha hb eq
      by_contra ne
      wlog lt : a < b generalizing a b
      · exact this b a hb ha eq.symm (Ne.symm ne) (by omega)
      let τ : ℕ → Fin m := fun t => if t < a then σ t else σ (t + (b - a))
      have hlt' : l - (b - a) < l := by omega
      refine Nat.find_min hex hlt' ⟨τ, ?_, ?_, ?_⟩
      · dsimp [τ]; split_ifs with h
        · exact hs0
        · have ha0 : a = 0 := by omega
          subst ha0; rw [zero_add]; exact eq.symm.trans hs0
      · dsimp [τ]
        rw [if_neg (by omega), show l - (b - a) + (b - a) = l by omega]
        exact hsl
      · intro t ht
        dsimp [τ]
        by_cases h1 : t + 1 < a
        · rw [if_pos (by omega), if_pos h1]; exact hstep t (by omega)
        · by_cases h2 : t < a
          · have he : t + 1 = a := by omega
            rw [if_pos h2, if_neg h1, show t + 1 + (b - a) = b by omega, ← eq, ← he]
            exact hstep t (by omega)
          · rw [if_neg h2, if_neg (by omega),
              show t + 1 + (b - a) = (t + (b - a)) + 1 by omega]
            exact hstep (t + (b - a)) (by omega)
    let f : Fin m → Fin m := fun v =>
      if hv : ∃ t < l, σ t = v then σ (Classical.choose hv + 1) else p.val v
    have hf_leg : ∀ v, G.E v (f v) := fun v => by
      dsimp [f]
      split_ifs with hv
      · have hspec := Classical.choose_spec hv
        have := (hstep _ hspec.1).1
        rwa [hspec.2] at this
      · exact p.property v
    let s : Profile G := ⟨f, hf_leg⟩
    have hf_A : ∀ v ∈ A, s.val v = p.val v := by
      intro v hv
      change f v = p.val v
      dsimp [f]
      rw [dif_neg]
      rintro ⟨t, ht, eq⟩
      exact (hstep t ht).2 (eq.symm ▸ hv)
    have hf_σ : ∀ t < l, s.val (σ t) = σ (t + 1) := by
      intro t ht
      change f (σ t) = σ (t + 1)
      dsimp [f]
      have hex_t : ∃ r < l, σ r = σ t := ⟨t, ht, rfl⟩
      rw [dif_pos hex_t]
      have hspec := Classical.choose_spec hex_t
      rw [hinj _ _ hspec.1 ht hspec.2]
    have same_p : ∀ t ≤ n, play G s.val t = play G p.val t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        simp only [play, iterate_succ_apply'] at ih ⊢
        rw [ih (Nat.le_of_succ_le ht)]
        exact hf_A _ (hA ▸ ⟨t, ht, rfl⟩)
    have follow_σ : ∀ t ≤ l, play G s.val (n + t) = σ t := by
      intro t ht
      induction t with
      | zero => rw [add_zero, same_p n le_rfl, hs0]
      | succ t ih =>
        rw [show n + (t + 1) = (n + t) + 1 by omega, play, iterate_succ_apply']
        change s.val (play G s.val (n + t)) = σ (t + 1)
        rw [ih (Nat.le_of_succ_le ht)]
        exact hf_σ t ht
    exact ⟨s, l, hf_A, by rw [← hsl]; exact follow_σ l le_rfl⟩
  have path_from_extension {m k : ℕ} (G : Game m k) (p s : Profile G) (n : ℕ) (j : Fin k)
      (agree : ∀ t < n, s.val (play G p.val t) = p.val (play G p.val t))
      (miss : ∀ t < n, play G p.val t ∉ G.target j)
      (win : Wins G j (play G s.val)) :
      ∃ (ρ : ℕ → Fin m) (d : ℕ),
        ρ 0 = play G p.val n ∧ ρ d ∈ G.target j ∧
        ∀ t < d, G.E (ρ t) (ρ (t + 1)) ∧ ρ t ∉ {v | ∃ r < n, play G p.val r = v} := by
    classical
    let A : Set (Fin m) := {v | ∃ r < n, play G p.val r = v}
    have same_init : ∀ t ≤ n, play G s.val t = play G p.val t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        simp only [play, iterate_succ_apply'] at ih ⊢
        rw [ih (Nat.le_of_succ_le ht)]
        exact agree t ht
    obtain ⟨t1, ht1⟩ := win
    have ht1_ge : n ≤ t1 := by
      by_contra hlt
      exact miss t1 (by omega) (same_init t1 (by omega) ▸ ht1)
    -- Find the largest u with n ≤ u ≤ t1 such that play s u = play p n.
    have hU : ∃ r, r ≤ t1 - n ∧ play G s.val (t1 - r) = play G p.val n :=
      ⟨t1 - n, le_rfl, by rw [show t1 - (t1 - n) = n by omega]; exact same_init n le_rfl⟩
    let r0 := Nat.find hU
    have hr0 := Nat.find_spec hU
    let u := t1 - r0
    have hu_le : u ≤ t1 := by omega
    have hu_eq : play G s.val u = play G p.val n := hr0.2
    have hu_last : ∀ w, u < w → w ≤ t1 → play G s.val w ≠ play G p.val n := by
      intro w hgt hle eq
      exact Nat.find_min hU (show t1 - w < r0 by omega)
        ⟨by omega, by rwa [show t1 - (t1 - w) = w by omega]⟩
    -- For any w with u ≤ w < t1, play s w cannot lie in A!
    have avoid_A : ∀ w, u ≤ w → w < t1 → play G s.val w ∉ A := by
      rintro w hw1 hw2 ⟨r, hr, eq⟩
      have follow : ∀ δ ≤ n - r, play G s.val (w + δ) = play G p.val (r + δ) := by
        intro δ hδ
        induction δ with
        | zero => rw [add_zero, add_zero]; exact eq.symm
        | succ δ ih =>
          rw [show w + (δ + 1) = (w + δ) + 1 by omega, show r + (δ + 1) = (r + δ) + 1 by omega,
            play, iterate_succ_apply', play, iterate_succ_apply']
          change s.val (play G s.val (w + δ)) = p.val (play G p.val (r + δ))
          rw [ih (Nat.le_of_succ_le hδ)]
          exact agree (r + δ) (by omega)
      by_cases hreach : w + (n - r) ≤ t1
      · have := hu_last (w + (n - r)) (by omega) hreach
        apply this
        rw [follow (n - r) le_rfl, show r + (n - r) = n by omega]
      · have hδ : t1 - w ≤ n - r := by omega
        have hhit := follow (t1 - w) hδ
        rw [show w + (t1 - w) = t1 by omega] at hhit
        exact miss (r + (t1 - w)) (by omega) (hhit ▸ ht1)
    refine ⟨fun t => play G s.val (u + t), t1 - u, ?_, ?_, ?_⟩
    · simpa using hu_eq
    · dsimp only; rw [show u + (t1 - u) = t1 by omega]; exact ht1
    · intro t ht
      refine ⟨?_, avoid_A (u + t) (by omega) (by omega)⟩
      change G.E (s.val^[u + t] G.start) (s.val^[u + t + 1] G.start)
      rw [iterate_succ_apply']
      exact s.property _
  have exclusive_no_path {m k : ℕ} (G : Game m k) (bad : ¬ ∃ σ, IsPositionalNash G σ)
      (p : Profile G) (i b j : Fin k) (only : sole G p i)
      (nbrs : ∀ x, partners G b x → x = b ∨ x = i)
      (n : ℕ) (hit : play G p.val n ∈ G.target b)
      (jb : j ≠ b)
      (ρ : ℕ → Fin m) (d : ℕ) (h0 : ρ 0 = play G p.val n) (hd : ρ d ∈ G.target j)
      (step : ∀ t < d, G.E (ρ t) (ρ (t + 1)) ∧ ρ t ∉ {v | ∃ r < n, play G p.val r = v}) :
      False := by
    let A : Set (Fin m) := {v | ∃ r < n, play G p.val r = v}
    obtain ⟨s, l, agree, eq⟩ := extend_along_path G p A n rfl ρ d h0 step
    have same_p : ∀ t ≤ n, play G s.val t = play G p.val t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        simp only [play, iterate_succ_apply'] at ih ⊢
        rw [ih (Nat.le_of_succ_le ht)]
        exact agree _ ⟨t, ht, rfl⟩
    have wb : Wins G b (play G s.val) := ⟨n, (same_p n le_rfl).symm ▸ hit⟩
    have wj : Wins G j (play G s.val) := ⟨n + l, eq.symm ▸ hd⟩
    rcases nbrs j ⟨s, wb, wj⟩ with rfl | rfl
    · exact jb rfl
    · exact exclusive_prefix G bad p j b only nbrs n hit s
        (fun t lt => agree _ ⟨t, lt, rfl⟩) wj
  have diamond_corridor {m k : ℕ} (G : Game m k) (bad : ¬ ∃ σ, IsPositionalNash G σ)
      (p : Profile G) (u0 u1 a : Fin k) (only : sole G p u0)
      (nbrs : ∀ j, partners G a j → j = a ∨ j = u0 ∨ j = u1)
      (n : ℕ) (hit : play G p.val n ∈ G.target a)
      (miss_u1 : ∀ t < n, play G p.val t ∉ G.target u1)
      (ρ : ℕ → Fin m) (d : ℕ) (h0 : ρ 0 = play G p.val n) (hd : ρ d ∈ G.target u0)
      (step : ∀ t < d, G.E (ρ t) (ρ (t + 1)) ∧ ρ t ∉ {v | ∃ r < n, play G p.val r = v}) :
      ∃ (τ : ℕ → Fin m) (l : ℕ),
        τ 0 = play G p.val n ∧ τ l ∈ G.target u1 ∧
        ∀ t < l, G.E (τ t) (τ (t + 1)) ∧ τ t ∉ {v | ∃ r < n, play G p.val r = v} := by
    let A : Set (Fin m) := {v | ∃ r < n, play G p.val r = v}
    obtain ⟨q, l0, agree, eq⟩ := extend_along_path G p A n rfl ρ d h0 step
    have w0 : Wins G u0 (play G q.val) := ⟨n + l0, eq.symm ▸ hd⟩
    obtain ⟨_, s, sagree, _, w1⟩ :=
      diamond_prefix G bad p u0 a u1 only nbrs n hit q (fun t lt => agree _ ⟨t, lt, rfl⟩) w0
    exact path_from_extension G p s n u1 sagree miss_u1 w1
  have branch_reaches_branch {m k : ℕ} (G : Game m k) (h : tight G) (v w z : Fin m)
      (hw : G.E v w) (hz : G.E v z) (ne : z ≠ w) :
      ∃ (ρ : ℕ → Fin m) (d : ℕ), ρ 0 = w ∧
        (∀ t < d, G.E (ρ t) (ρ (t + 1))) ∧
        ∃ a b, G.E (ρ d) a ∧ G.E (ρ d) b ∧ a ≠ b := by
    classical
    by_contra! no_branch
    have det_from : ∀ (ρ : ℕ → Fin m) (d : ℕ), ρ 0 = w →
        (∀ t < d, G.E (ρ t) (ρ (t + 1))) →
        ∀ a b, G.E (ρ d) a → G.E (ρ d) b → a = b := by
      intro ρ d h0 hstep a b ea eb
      by_contra ab
      exact ab (no_branch ρ d h0 hstep a b ea eb)
    obtain ⟨ρ, d, h0, hd, hstep⟩ := branch_target_avoiding G h v w z hw hz ne
    obtain ⟨p, sole_p, ⟨n, hn⟩, act⟩ := edge_witness G h v w z hw hz ne
    have agree : ∀ t ≤ d, play G p.val (n + 1 + t) = ρ t := by
      intro t ht
      induction t with
      | zero =>
        rw [add_zero, play, iterate_succ_apply', show p.val^[n] G.start = v from hn, act, h0]
      | succ t ih =>
        have iht := ih (Nat.le_of_succ_le ht)
        rw [show n + 1 + (t + 1) = (n + 1 + t) + 1 by omega, play, iterate_succ_apply']
        change p.val (play G p.val (n + 1 + t)) = ρ (t + 1)
        rw [iht]
        exact det_from ρ t h0 (fun s hs => (hstep s (by omega)).1) _ _
          (p.property (ρ t)) (hstep t ht).1
    apply sole_p.1.1
    exact ⟨n + 1 + d, (agree d le_rfl).symm ▸ hd⟩
  have no_closed_fvs1_reachable {m k : ℕ} (G : Game m k) (h : tight G) (U : Set (Fin m))
      (closed : ∀ v ∈ U, ∀ w, G.E v w → w ∈ U)
      (reach : ∃ (ρ : ℕ → Fin m) (d : ℕ), ρ 0 = G.start ∧ ρ d ∈ U ∧
        ∀ t < d, G.E (ρ t) (ρ (t + 1)))
      (hub_v : Fin m) (hh : hub_v ∈ U)
      (hits : ∀ A : Set (Fin m), A ⊆ U → A.Nonempty →
        (∀ v ∈ A, ∃ w ∈ A, G.E v w) → hub_v ∈ A) : False := by
    classical
    obtain ⟨f, W, legal, win, lose⟩ := hub_ene G U closed hub_v hh hits
    -- First, U must be completely deterministic (every v ∈ U has out-degree 1), else restrict to f!
    have detU : ∀ v ∈ U, ∀ w, G.E v w → w = f v := by
      by_contra! hbranch
      obtain ⟨v0, hv0, w0, ew0, ne0⟩ := hbranch
      let R : Fin m → Fin m → Prop := fun a b => if a ∈ U then b = f a else G.E a b
      have hr : face G R := by
        refine ⟨?_, ?_, v0, w0, ew0, ?_⟩
        · intro a; dsimp [R]; split_ifs with ha
          · exact ⟨f a, rfl⟩
          · exact G.hasSucc a
        · intro a b hab; dsimp [R] at hab; split_ifs at hab with ha
          · exact hab ▸ (legal a ha).1
          · exact hab
        · dsimp [R]; rw [if_pos hv0]; exact ne0
      obtain ⟨σ, legR, neR⟩ := h.2.1 R hr G.target
      have legG : ∀ a, G.E a (σ a) := fun a => hr.2.1 a (σ a) (legR a)
      have onU : ∀ a ∈ U, σ a = f a := fun a ha => by
        have := legR a; dsimp [R] at this; rwa [if_pos ha] at this
      apply h.1
      refine ⟨σ, legG, ?_⟩
      intro i loss ρ ⟨h0, step⟩ ⟨t, hit⟩
      -- If ρ never enters U before (or at) t, follow ρ up to t then σ — valid deviation in R!
      by_cases enters : ∃ s ≤ t, ρ s ∈ U
      · let s0 := Nat.find enters
        have hs0 := Nat.find_spec enters
        have hbefore : ∀ s < s0, ρ s ∉ U := fun s hs => fun hu => Nat.find_min enters hs ⟨by omega, hu⟩
        -- If ρ hits T_i strictly after s0 (or at s0), player i wins from ρ s0 in U under f!
        have win_from_s0 : W (ρ s0) i := by
          by_contra nw
          have inv : ∀ r, s0 + r ≤ t → ρ (s0 + r) ∈ U ∧ ¬ W (ρ (s0 + r)) i := by
            intro r hr
            induction r with
            | zero => rw [add_zero]; exact ⟨hs0.2, nw⟩
            | succ r ih =>
              have ihr := ih (by omega)
              have st := step (s0 + r)
              have e : G.E (ρ (s0 + r)) (ρ (s0 + r + 1)) := st.1
              have ctl : G.owner (ρ (s0 + r)) ≠ i → ρ (s0 + r + 1) = f (ρ (s0 + r)) :=
                fun ho => (st.2 ho).trans (onU _ ihr.1)
              rw [show s0 + (r + 1) = s0 + r + 1 by omega]
              exact ⟨closed _ ihr.1 _ e, (lose _ ihr.1 i ihr.2).2 _ e ctl⟩
          have hlast := inv (t - s0) (by omega)
          rw [show s0 + (t - s0) = t by omega] at hlast
          exact (lose _ hlast.1 i hlast.2).1 hit
        obtain ⟨u, hu⟩ := win (ρ s0) hs0.2 i win_from_s0
        -- Build deviation in R: follow ρ up to s0, then follow σ (which equals f on U)!
        let τ : ℕ → Fin m := fun s => if s ≤ s0 then ρ s else σ^[s - s0] (ρ s0)
        have hstay : ∀ r, σ^[r] (ρ s0) = f^[r] (ρ s0) ∧ f^[r] (ρ s0) ∈ U := by
          intro r
          induction r with
          | zero => exact ⟨rfl, hs0.2⟩
          | succ r ih =>
            rw [iterate_succ_apply', iterate_succ_apply', ih.1, onU _ ih.2]
            exact ⟨rfl, (legal _ ih.2).2⟩
        apply neR i loss τ _ ⟨s0 + u, by
          dsimp [τ]
          by_cases hu0 : u = 0
          · subst hu0; rw [add_zero, if_pos le_rfl]; exact hu
          · rw [if_neg (by omega), show s0 + u - s0 = u by omega, (hstay u).1]; exact hu⟩
        refine ⟨by simpa [τ] using h0, ?_⟩
        intro s
        by_cases hlt : s < s0
        · have h1 : τ s = ρ s := if_pos (Nat.le_of_lt hlt)
          have h2 : τ (s + 1) = ρ (s + 1) := if_pos hlt
          rw [h1, h2]
          refine ⟨?_, (step s).2⟩
          dsimp [R]; rw [if_neg (hbefore s hlt)]; exact (step s).1
        · have h1 : τ s = σ^[s - s0] (ρ s0) := by
            by_cases he : s = s0
            · subst he; simp [τ]
            · exact if_neg (by omega)
          have h2 : τ (s + 1) = σ^[s + 1 - s0] (ρ s0) := if_neg (by omega)
          rw [h1, h2, show s + 1 - s0 = (s - s0) + 1 by omega, iterate_succ_apply']
          exact ⟨legR _, fun _ => rfl⟩
      · push Not at enters
        let τ : ℕ → Fin m := fun s => if s ≤ t then ρ s else σ^[s - t] (ρ t)
        apply neR i loss τ _ ⟨t, by simp [τ, hit]⟩
        refine ⟨by simpa [τ] using h0, ?_⟩
        intro s
        by_cases hlt : s < t
        · rw [show τ s = ρ s from if_pos (Nat.le_of_lt hlt),
              show τ (s + 1) = ρ (s + 1) from if_pos hlt]
          refine ⟨?_, (step s).2⟩
          dsimp [R]; rw [if_neg (enters s (Nat.le_of_lt hlt))]; exact (step s).1
        · have h1 : τ s = σ^[s - t] (ρ t) := by
            by_cases he : s = t
            · subst he; simp [τ]
            · exact if_neg (by omega)
          have h2 : τ (s + 1) = σ^[s + 1 - t] (ρ t) := if_neg (by omega)
          rw [h1, h2, show s + 1 - t = (s - t) + 1 by omega, iterate_succ_apply']
          exact ⟨legR _, fun _ => rfl⟩
    -- Now every vertex in U has out-degree 1, and U is reachable from G.start.
    obtain ⟨ρ, d, h0, hd, hstep⟩ := reach
    by_cases any_b : ∃ t < d, ∃ a b, G.E (ρ t) a ∧ G.E (ρ t) b ∧ a ≠ b
    · -- Take the largest t < d such that ρ t is branching!
      have hS : ∃ r, r < d ∧ ∃ a b, G.E (ρ (d - 1 - r)) a ∧ G.E (ρ (d - 1 - r)) b ∧ a ≠ b := by
        obtain ⟨t, ht, hab⟩ := any_b
        exact ⟨d - 1 - t, by omega, by rwa [show d - 1 - (d - 1 - t) = t by omega]⟩
      let r0 := Nat.find hS
      have hr0 := Nat.find_spec hS
      let t0 := d - 1 - r0
      have ht0_lt : t0 < d := by omega
      have hdet_after : ∀ s, t0 < s → s < d → ∀ a b, G.E (ρ s) a → G.E (ρ s) b → a = b := by
        intro s hgt hlt a b ea eb
        by_contra ne
        exact Nat.find_min hS (show d - 1 - s < r0 by omega)
          ⟨by omega, by rw [show d - 1 - (d - 1 - s) = s by omega]; exact ⟨a, b, ea, eb, ne⟩⟩
      obtain ⟨a, b, ea, eb, hab⟩ := hr0.2
      have ez : ∃ z, G.E (ρ t0) z ∧ z ≠ ρ (t0 + 1) := by
        by_cases h1 : a = ρ (t0 + 1)
        · exact ⟨b, eb, h1 ▸ hab.symm⟩
        · exact ⟨a, ea, h1⟩
      obtain ⟨z, hz, hne⟩ := ez
      obtain ⟨τ, l, hτ0, hτstep, x, y, ex, ey, hxy⟩ :=
        branch_reaches_branch G h (ρ t0) (ρ (t0 + 1)) z (hstep t0 ht0_lt) hz hne
      -- Follow τ from ρ (t0 + 1): every step matches ρ until entering U, then stays in deterministic U!
      have match_or_U : ∀ s ≤ l, (t0 + 1 + s < d ∧ τ s = ρ (t0 + 1 + s)) ∨ τ s ∈ U := by
        intro s hs
        induction s with
        | zero =>
          by_cases hlt : t0 + 1 < d
          · exact Or.inl ⟨by omega, hτ0⟩
          · have heq : t0 + 1 = d := by omega
            exact Or.inr (by rw [hτ0, heq]; exact hd)
        | succ s ih =>
          rcases ih (Nat.le_of_succ_le hs) with ⟨hlt, eq⟩ | hU
          · have hnext : τ (s + 1) = ρ (t0 + 1 + s + 1) :=
              hdet_after (t0 + 1 + s) (by omega) hlt _ _ (eq ▸ hτstep s hs) (hstep (t0 + 1 + s) hlt)
            by_cases hlt2 : t0 + 1 + (s + 1) < d
            · exact Or.inl ⟨hlt2, by rwa [show t0 + 1 + (s + 1) = t0 + 1 + s + 1 by omega]⟩
            · have heq : t0 + 1 + s + 1 = d := by omega
              exact Or.inr (by rw [hnext, heq]; exact hd)
          · exact Or.inr (closed _ hU _ (hτstep s hs))
      rcases match_or_U l le_rfl with ⟨hlt, eq⟩ | hU
      · exact hxy (hdet_after (t0 + 1 + l) (by omega) hlt x y (eq ▸ ex) (eq ▸ ey))
      · exact hxy ((detU _ hU x ex).trans (detU _ hU y ey).symm)
    · -- No branching vertex on ρ[0..d-1], and U is closed and deterministic → pNE exists!
      push Not at any_b
      choose σ leg using G.hasSucc
      apply h.1
      refine ⟨σ, leg, ?_⟩
      intro i loss τ ⟨hτ0, hτstep⟩ ⟨u, hit⟩
      have same_or_U : ∀ s ≤ u, (s < d ∧ τ s = play G σ s) ∨ (τ s ∈ U ∧ ∃ r, play G σ r = τ s) := by
        intro s hs
        induction s with
        | zero =>
          by_cases hd0 : 0 < d
          · exact Or.inl ⟨hd0, hτ0⟩
          · have he0 : d = 0 := by omega
            exact Or.inr ⟨by rw [hτ0, ← h0, ← he0]; exact hd, 0, hτ0.symm⟩
        | succ s ih =>
          rcases ih (Nat.le_of_succ_le hs) with ⟨hlt, eq⟩ | ⟨hU, r, hr⟩
          · have eq_ρ : ∀ q ≤ s, play G σ q = ρ q := by
              intro q hq
              induction q with
              | zero => exact h0.symm
              | succ q ihq =>
                have := ihq (Nat.le_of_succ_le hq)
                rw [play, iterate_succ_apply']
                exact any_b q (by omega) _ _ (this ▸ leg _) (hstep q (by omega))
            have hρs : play G σ s = ρ s := eq_ρ s le_rfl
            have hstep_eq : τ (s + 1) = play G σ (s + 1) := by
              rw [play, iterate_succ_apply']
              exact any_b s hlt _ _ (hρs ▸ eq ▸ (hτstep s).1) (hρs ▸ leg _)
            by_cases hlt2 : s + 1 < d
            · exact Or.inl ⟨hlt2, hstep_eq⟩
            · have he : s + 1 = d := by omega
              have hρ_next : play G σ (s + 1) = ρ d := by
                rw [play, iterate_succ_apply']
                have e1 : G.E (ρ s) (σ (play G σ s)) := hρs ▸ leg _
                have e2 : G.E (ρ s) (ρ d) := he ▸ hstep s hlt
                exact any_b s hlt _ _ e1 e2
              exact Or.inr ⟨by rw [hstep_eq, hρ_next]; exact hd, s + 1, hstep_eq.symm⟩
          · have hU' : τ (s + 1) ∈ U := closed _ hU _ (hτstep s).1
            have hdet : τ (s + 1) = σ (τ s) := (detU _ hU _ (hτstep s).1).trans (detU _ hU _ (leg _)).symm
            exact Or.inr ⟨hU', r + 1, by
              rw [play, iterate_succ_apply']
              change σ (play G σ r) = τ (s + 1)
              rw [hr, hdet]⟩
      rcases same_or_U u le_rfl with ⟨_, eq⟩ | ⟨_, r, hr⟩
      · exact loss ⟨u, eq ▸ hit⟩
      · exact loss ⟨r, hr ▸ hit⟩

  intro m k root
  by_contra bad
  obtain ⟨G, _, _, _, h⟩ := minimize root bad
  have fvs_closed : ∀ {m' k' : ℕ} (F : Game m' k'), tight F →
      ∀ U : Set (Fin m'), (∀ v ∈ U, ∀ w, F.E v w → w ∈ U) →
        (∃ (ρ : ℕ → Fin m') (d : ℕ), ρ 0 = F.start ∧ ρ d ∈ U ∧ ∀ t < d, F.E (ρ t) (ρ (t + 1))) →
        ∀ hv ∈ U, ∃ B : Set (Fin m'), B ⊆ U ∧ B.Nonempty ∧ hv ∉ B ∧
          ∀ v ∈ B, ∃ w ∈ B, F.E v w := by
    intro m' k' F hF U closed reach hv hh
    by_contra none
    exact no_closed_fvs1_reachable F hF U closed reach hv hh fun A sub ne step => by
      by_contra nh; exact none ⟨A, sub, ne, nh, step⟩
  rcases (four G h).1.eq_or_lt with eq | lt
  · subst eq
    rcases k4_partner_trichotomy G h with ⟨c0, univ0, star⟩ | ⟨u0, u1, a, b, u01, u0a, u0b, u1a, u1b, ab, nab, univ0, univ1⟩ | allK4
    · have star_nbrs : ∀ z, z ≠ c0 → ∀ j, partners G z j → j = z ∨ j = c0 := by
        intro z hz j hj
        by_contra h'; push Not at h'
        exact star z j hz h'.2 h'.1.symm hj
      exact h1 m G c0 h.1 h.2.1 h.2.2 univ0 star ((four G h).2 le_rfl)
        (no_fvs2_with_start G h.1)
        (fun z hz => star_entry_owner G h le_rfl c0 z star hz)
        (star_conflict_owner G h le_rfl c0 star)
        (fun p z j hz jz only n hit ρ d h0 hd step =>
          exclusive_no_path G h.1 p c0 z j only (star_nbrs z hz) n hit jz ρ d h0 hd step)
        (trap_subgame_exists G h)
    · have sym {x y : Fin 4} : partners G x y → partners G y x := fun ⟨p, hx, hy⟩ => ⟨p, hy, hx⟩
      have diam_nbrs : ∀ x y c, ((x = u0 ∧ y = u1) ∨ (x = u1 ∧ y = u0)) → (c = a ∨ c = b) →
          ∀ j, partners G c j → j = c ∨ j = x ∨ j = y := by
        intro x y c hxy hc j hj
        have all4 (z : Fin 4) : z = u0 ∨ z = u1 ∨ z = a ∨ z = b := by
          have s : ({u0, u1, a, b} : Finset (Fin 4)) = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
              rw [Finset.card_univ, Fintype.card_fin]
              have : ({u0, u1, a, b} : Finset (Fin 4)).card = 4 := by
                simp [Finset.card_insert_of_notMem, u01, u0a, u0b, u1a, u1b, ab]
              omega)
          have hz : z ∈ ({u0, u1, a, b} : Finset (Fin 4)) := s.symm ▸ Finset.mem_univ z
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc with rfl | rfl <;> rcases all4 j with rfl | rfl | rfl | rfl
        all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact (nab hj).elim | exact (nab (sym hj)).elim
      exact h2 m G u0 u1 a b h.1 h.2.1 h.2.2 u01 u0a u0b u1a u1b ab nab univ0 univ1
        ((four G h).2 le_rfl) (no_fvs2_with_start G h.1)
        (fun x y c hxy hc p only n hit miss ρ d h0 hd step =>
          diamond_corridor G h.1 p x y c only (diam_nbrs x y c hxy hc) n hit miss ρ d h0 hd step)
        (trap_subgame_exists G h)
    · exact h3 m G h.1 h.2.1 h.2.2 allK4 ((four G h).2 le_rfl)
        (no_fvs2_with_start G h.1) (branch_target_avoiding G h) (branch_reaches_branch G h)
        (trap_subgame_exists G h)
        (fun p x y c d xy xc xd yc yd cd nx ny hx hy lc ld =>
          (trap_patch_prefix_owner G h le_rfl p x y c d xy xc xd yc yd cd nx ny hx hy lc ld).1)
  · exact h4 m k G lt h.1 h.2.1 h.2.2 (conflict_two_partners G h)
      (branch_target_avoiding G h) (branch_reaches_branch G h)
      (fvs_closed G h) (no_fvs2_with_start G h.1)


end OMA.R_positional_nash_reachability_games_R3
