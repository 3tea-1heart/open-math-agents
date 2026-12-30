import OMAReductions.R_opg_decomposing_an_even_tournament_in_directed_paths_R2

-- Step opg-decomposing-an-even-tournament-in-directed-paths.R2.H1: hypothesis H1 of reduction opg-decomposing-an-even-tournament-in-directed-paths.R2
-- Credit: @zepedroc
-- H1 := ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],     IsTournament D → Even (Fintype.card V) →     4 * (∑ v : V, ((Finset.univ.filter (fun w => D.Adj v w)).card -           (Finset.univ.filter (fun w => D.Adj w v)).card)) =         Fintype.card V * Fintype.card V →     ∃ (len : Fin (∑ v : V, ((Finset.univ.filter (fun w => D.Adj v w)).card -           (Finset.univ.filter (fun w => D.Adj w v)).card)) → ℕ)       (path : ∀ j, Fin (len j + 1) → V),       (∀ j, IsDirectedPath D (path j)) ∧       ∀ u v, D.Adj u v → ∃! j, OnPath (path j) u v

/-!
# The extremal class `ex(T) = n² / 4`: a direct construction

Write `d⁺`, `d⁻` for out- and in-degrees and let `P` be the set of vertices with `d⁻ < d⁺`,
`Q = Pᶜ`.

**Structure.** Only the vertices of `P` contribute to `ex(T)`. Counting arcs,
`∑_{v ∈ P} d⁺(v) = I + O` and `∑_{v ∈ P} d⁻(v) = I + O'`, where `I` is the number of arcs inside
`P`, `O` the number of arcs `P → Q` and `O'` the number of arcs `Q → P`; moreover
`O + O' = |P| |Q|`. Hence `ex(T) + 2 O' = |P| |Q|`, and `4 ex(T) = (|P| + |Q|)²` forces
`(|P| - |Q|)² + 8 O' = 0`: so `|P| = |Q|`, `ex(T) = |P| |Q|` and every pair `(a, b) ∈ P × Q` is
an arc `a → b`.

**Construction.** Fix a bijection `e : P ≃ Q`, giving `f : P ⊕ P ≃ V` with `inl a ↦ a` and
`inr c ↦ e c`. The paths are indexed by the `|P|² = ex(T)` pairs `(a, c) ∈ P × P`: the path of
`(a, c)` is

  `[c →] a → e c [→ e a]`,

where the first arc is present iff `c → a` is an arc of `T` and the last one iff `e c → e a` is.
It has 1, 2 or 3 arcs and is vertex-simple (`a, c ∈ P`, `e c, e a ∈ Q`, no loops).
A cross arc `a → e c` lies only on the path of `(a, c)`; an arc `x → y` inside `P` lies only on the
path of `(y, x)`; an arc `e x → e y` inside `Q` lies only on the path of `(y, x)`; and there
are no arcs `Q → P`.

The degree-counting set-up (indicator sums over `P` and `Pᶜ`) follows the proof of the sibling
step `R2.H3` by @nunukim; here it is pushed to the equality case.
-/

open OMA.S_opg_decomposing_an_even_tournament_in_directed_paths in
theorem OMA.solution : OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R2.H1 :=
  by
  intro V _ _ D _ ⟨hloop, htour⟩ _ hex
  let A v := (Finset.univ.filter (D.Adj v ·)).card
  let B v := (Finset.univ.filter (D.Adj · v)).card
  generalize hN : ∑ v, (A v - B v) = N at hex ⊢
  let g : V → V → ℤ := fun v w => if D.Adj v w then 1 else 0
  let P := Finset.univ.filter fun v => B v < A v
  have h1 : (N : ℤ) = ∑ v ∈ P, ∑ w, (g v w - g w v) := by
    rw [← hN, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [g, A, B]
    split_ifs <;> omega
  have h0 : ∑ v ∈ P, ∑ w ∈ P, (g v w - g w v) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm, sub_self]
  have h2 : ∀ v ∈ P, ∀ w ∈ Pᶜ, g v w - g w v = 1 - 2 * g w v := fun v hv w hw => by
    have := htour v w fun h => Finset.mem_compl.1 hw (h ▸ hv)
    by_cases h : D.Adj v w <;> simp_all [g]
  simp (disch := assumption) only [← Finset.sum_add_sum_compl P, Finset.sum_add_distrib, h0, zero_add, h2] at h1
  simp [← Finset.mul_sum] at h1
  have hg : ∀ v w, 0 ≤ g v w := fun v w => by dsimp only [g]; split <;> decide
  have h3 := Finset.sum_nonneg fun v (_ : v ∈ P) => Finset.sum_nonneg fun w (_ : w ∈ Pᶜ) => hg w v
  rw [← Finset.card_add_card_compl P] at hex
  zify at hex
  have hO : ∑ v ∈ P, ∑ w ∈ Pᶜ, g w v = 0 := by nlinarith [sq_nonneg ((P.card : ℤ) - Pᶜ.card)]
  have hc : (Pᶜ.card : ℤ) = P.card := by nlinarith
  norm_cast at hc
  have hPQ : ∀ a ∈ P, ∀ b ∈ Pᶜ, D.Adj a b := fun a ha b hb => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hg w a).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => Finset.sum_nonneg fun w _ => hg w v).1 hO a ha) b hb
    refine (htour a b fun h => Finset.mem_compl.1 hb (h ▸ ha)).2 fun h => ?_
    simp [g, h] at this
  let e : P ≃ {x // x ∉ P} := Fintype.equivOfCardEq (by rw [Finset.card_compl] at hc; simp; omega)
  let f := (Equiv.sumCongr (.refl _) e).trans (Equiv.sumCompl _)
  have hf : ∀ a c : P, D.Adj (f (.inl a)) (f (.inr c)) := fun a c =>
    hPQ _ a.2 _ (Finset.mem_compl.2 (e c).2)
  have H : ∀ l : List V, 2 ≤ l.length → l.Nodup → l.IsChain D.Adj →
      ∃ (n : ℕ) (p : Fin (n + 1) → V), IsDirectedPath D p ∧ ∀ x y, OnPath p x y ↔ (x, y) ∈ l.zip l.tail := by
    intro l h2 hn hc
    obtain ⟨n, hl⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
    refine ⟨n, fun i => l[i.1]'(by omega), ⟨by omega, fun i j h => Fin.ext (hn.getElem_inj_iff.1 h),
      fun i => hc.getElem i.1 (by omega)⟩, fun x y => ?_⟩
    simp [OnPath, List.mem_iff_getElem, Fin.exists_iff, hl]
  have key : ∀ ac : P × P, ∃ (n : ℕ) (p : Fin (n + 1) → V), IsDirectedPath D p ∧
      ∀ x y, OnPath p (f x) (f y) ↔ (x = .inl ac.1 ∧ y = .inr ac.2) ∨
        (D.Adj (f (.inl ac.2)) (f (.inl ac.1)) ∧ x = .inl ac.2 ∧ y = .inl ac.1) ∨
        (D.Adj (f (.inr ac.2)) (f (.inr ac.1)) ∧ x = .inr ac.2 ∧ y = .inr ac.1) := fun ⟨a, c⟩ => by
    have := hf a c
    have h4 : D.Adj (f (.inl c)) (f (.inl a)) → c ≠ a := fun h e => hloop _ (e ▸ h)
    have h5 : D.Adj (f (.inr c)) (f (.inr a)) → c ≠ a := fun h e => hloop _ (e ▸ h)
    obtain ⟨n, p, hp, hon⟩ := H (List.map f ((if D.Adj (f (.inl c)) (f (.inl a)) then [.inl c] else []) ++
      .inl a :: .inr c :: if D.Adj (f (.inr c)) (f (.inr a)) then [.inr a] else []))
      (by simp; omega) (by refine List.Nodup.map f.injective ?_; split_ifs <;> simp [*, -htour])
      (by split_ifs <;> simp [*, -htour])
    refine ⟨n, p, hp, fun x y => (hon _ _).trans ?_⟩
    split_ifs <;> simp [*, -htour] <;> tauto
  choose len path hp hon using key
  let i := (Fintype.equivFinOfCardEq (show Fintype.card (P × P) = N by
    rw [hc, hO] at h1; simp; zify; linarith)).symm
  refine ⟨_, fun j => path (i j), fun j => hp _, fun x y hxy =>
    i.bijective.existsUnique_iff.1 (?_ : ∃! c, OnPath (path c) x y)⟩
  obtain ⟨x | x, rfl⟩ := f.surjective x <;> obtain ⟨y | y, rfl⟩ := f.surjective y
  on_goal 3 => exact ((htour _ _ fun h => hloop _ (h ▸ hxy)).1 hxy (hf y x)).elim
  on_goal 2 => refine ⟨(x, y), by simp [hon], ?_⟩
  all_goals try refine ⟨(y, x), by simp [hon, hxy], ?_⟩
  all_goals exact fun ⟨a, c⟩ h => by simp [hon] at h; simp [h]
