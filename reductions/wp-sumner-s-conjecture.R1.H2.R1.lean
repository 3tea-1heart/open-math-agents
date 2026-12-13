import OMAReductions.R_wp_sumner_s_conjecture_R1
import Mathlib

/-!
# Sumner's conjecture for arborescences

Parent leaf: `OMA.R_wp_sumner_s_conjecture_R1.H2`. These are the oriented trees on `n ≥ 2` vertices
that are not directed paths, to be embedded in every tournament on `2n - 2` vertices.

This reduction proves the case of *arborescences* in full. An out-arborescence is an oriented
tree in which every vertex has in-degree at most one; in-arborescences are the reverse. The
argument follows the median-order method of Havet and Thomassé.

* **Median order.** Take an ordering `v₀, …, v_{m-1}` of the tournament that maximises the
  number of forward arcs. Moving `vₐ` to just after `v_{s-1}` changes this number by
  `in - out`, computed inside the interval `(a, s)`. So `vₐ` dominates at least half of every
  interval that starts just after it (`feedback_idx`).
* **Sweep.** Put the root at `v₀`. Then scan the positions `t = 1, 2, …` in order. At each
  position, if some embedded vertex with an unembedded child dominates `v_t`, embed that child
  at `t`; otherwise skip `t`. The invariant `SwInv` records that a skipped position is
  dominated by no vertex that was still active when it was skipped.
* **Counting.** As long as some vertex is active, fewer positions have been skipped than used
  (`count_lemma`). Take an active vertex `u` at position `a`. Inside `(a, s)` every skipped
  position is an in-neighbour of `vₐ`, and every out-neighbour of `vₐ` is used, so the median
  property bounds the skipped positions by the used ones. Then recurse at the position of the
  parent of `u`, which was active when `u` was placed. With `m = 2n - 2` positions and at most
  `n - 1` used ones, the sweep cannot stop early, so the whole tree embeds.

In-arborescences follow by reversing every arc of both the tree and the tournament.

The remaining cases have a vertex of in-degree `≥ 2` and a vertex of out-degree `≥ 2`.
* `H1`: oriented paths of this kind, meaning undirected maximum degree `≤ 2`
  (Havet–Thomassé's oriented-path theorem covers them).
* `H2`: oriented trees of this kind with a vertex of undirected degree `≥ 3`.
-/

namespace OMA.R_wp_sumner_s_conjecture_R1_H2_R1

open OMA.S_wp_sumner_s_conjecture

/-- Oriented paths with a vertex of in-degree two and a vertex of out-degree two. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ (T : Fin (2 * n - 2) → Fin (2 * n - 2) → Prop), IsTournament T →
    ∀ (O : Fin n → Fin n → Prop), IsOrientedTree O →
    (∃ y x₁ x₂ : Fin n, O x₁ y ∧ O x₂ y ∧ x₁ ≠ x₂) →
    (∃ x y₁ y₂ : Fin n, O x y₁ ∧ O x y₂ ∧ y₁ ≠ y₂) →
    (∀ x y₁ y₂ y₃ : Fin n,
      (O x y₁ ∨ O y₁ x) → (O x y₂ ∨ O y₂ x) → (O x y₃ ∨ O y₃ x) →
      y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃) →
    ∃ f : Fin n → Fin (2 * n - 2), Function.Injective f ∧ ∀ x y, O x y → T (f x) (f y)

/-- Branched oriented trees with a vertex of in-degree two and a vertex of out-degree two. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ (T : Fin (2 * n - 2) → Fin (2 * n - 2) → Prop), IsTournament T →
    ∀ (O : Fin n → Fin n → Prop), IsOrientedTree O →
    (∃ y x₁ x₂ : Fin n, O x₁ y ∧ O x₂ y ∧ x₁ ≠ x₂) →
    (∃ x y₁ y₂ : Fin n, O x y₁ ∧ O x y₂ ∧ y₁ ≠ y₂) →
    (¬ ∀ x y₁ y₂ y₃ : Fin n,
      (O x y₁ ∨ O y₁ x) → (O x y₂ ∨ O y₂ x) → (O x y₃ ∨ O y₃ x) →
      y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃) →
    ∃ f : Fin n → Fin (2 * n - 2), Function.Injective f ∧ ∀ x y, O x y → T (f x) (f y)

section Basic

open Classical

/-! ### Median orders -/

private noncomputable def fwd {W : Type} (T : W → W → Prop) : List W → ℕ
  | [] => 0
  | x :: l => l.countP (fun y => decide (T x y)) + fwd T l

private noncomputable def cr {W : Type} (T : W → W → Prop) (l₁ l₂ : List W) : ℕ :=
  (l₁.map (fun x => l₂.countP (fun y => decide (T x y)))).sum

private theorem fwd_append {W : Type} (T : W → W → Prop) (l₁ l₂ : List W) :
    fwd T (l₁ ++ l₂) = fwd T l₁ + fwd T l₂ + cr T l₁ l₂ := by
  induction l₁ with
  | nil => simp [fwd, cr]
  | cons x l ih =>
    simp only [List.cons_append, fwd, ih, cr, List.map_cons, List.sum_cons, List.countP_append]
    simp only [cr] at ih
    omega

private theorem cr_perm {W : Type} (T : W → W → Prop) (l₁ : List W) {l₂ l₂' : List W}
    (h : l₂.Perm l₂') : cr T l₁ l₂ = cr T l₁ l₂' := by
  unfold cr
  congr 1
  apply List.map_congr_left
  intro x _
  exact h.countP_eq _

private theorem cr_cons_right {W : Type} (T : W → W → Prop) (B C : List W) (x : W) :
    cr T B (x :: C) = B.countP (fun y => decide (T y x)) + cr T B C := by
  induction B with
  | nil => simp [cr]
  | cons y B ih =>
    simp only [cr, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
    rw [ih]
    split_ifs <;> simp_all <;> omega

private theorem move_eq {W : Type} (T : W → W → Prop) (A B C : List W) (x : W) :
    fwd T (A ++ (B ++ x :: C)) + B.countP (fun y => decide (T x y)) =
      fwd T (A ++ x :: (B ++ C)) + B.countP (fun y => decide (T y x)) := by
  rw [fwd_append, fwd_append, cr_perm T A (List.perm_middle (a := x) (l₁ := B) (l₂ := C))]
  rw [fwd_append, cr_cons_right]
  simp only [fwd, List.countP_append, fwd_append]
  omega

private theorem median {W : Type} (T : W → W → Prop) (l0 : List W) :
    ∃ L : List W, L.Perm l0 ∧ ∀ (A B C : List W) (x : W), L = A ++ x :: (B ++ C) →
      B.countP (fun y => decide (T y x)) ≤ B.countP (fun y => decide (T x y)) := by
  obtain ⟨L, hL, hmax⟩ := Finset.exists_max_image l0.permutations.toFinset (fwd T)
    ⟨l0, by simp [List.mem_permutations]⟩
  refine ⟨L, by simpa [List.mem_permutations] using hL, ?_⟩
  intro A B C x hE
  have hp : (A ++ (B ++ x :: C)).Perm l0 := by
    have h1 : (A ++ (B ++ x :: C)).Perm L := by
      rw [hE]
      exact List.Perm.append_left A List.perm_middle
    exact h1.trans (by simpa [List.mem_permutations] using hL)
  have hle := hmax _ (by simpa [List.mem_permutations] using hp)
  have := move_eq T A B C x
  rw [← hE] at this
  omega


/-! ### Index form of the median property -/

private theorem take_drop_eq {W : Type} (L : List W) (j k : ℕ) (x0 : W) (h : j + k ≤ L.length) :
    (L.drop j).take k = (List.range' j k).map (fun p => L.getD p x0) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range']
    rw [List.getD_eq_getElem _ _ (by simp at h2; omega)]
    simp

private theorem countP_range' (P : ℕ → Prop) (j k : ℕ) :
    (List.range' j k).countP (fun p => decide (P p)) = ((Finset.Ico j (j + k)).filter P).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range'_1_concat, List.countP_append, ih, ← Nat.add_assoc,
      Nat.Ico_succ_right_eq_insert_Ico (by omega), Finset.filter_insert]
    have hn : j + k ∉ Finset.Ico j (j + k) := by simp
    by_cases hp : P (j + k)
    · rw [if_pos hp, Finset.card_insert_of_notMem (by simp)]
      simp [hp]
    · rw [if_neg hp]
      simp [hp]

private theorem feedback_idx {W : Type} (T : W → W → Prop) (L : List W) (x0 : W)
    (hL : ∀ (A B C : List W) (x : W), L = A ++ x :: (B ++ C) →
      B.countP (fun y => decide (T y x)) ≤ B.countP (fun y => decide (T x y)))
    (a s : ℕ) (has : a < s) (hs : s ≤ L.length) :
    ((Finset.Ico (a + 1) s).filter (fun p => T (L.getD p x0) (L.getD a x0))).card ≤
      ((Finset.Ico (a + 1) s).filter (fun p => T (L.getD a x0) (L.getD p x0))).card := by
  have ha : a < L.length := by omega
  have hdec : L = L.take a ++ L[a] :: ((L.drop (a + 1)).take (s - (a + 1)) ++ L.drop s) := by
    have e1 : L.drop (a + 1) = (L.drop (a + 1)).take (s - (a + 1)) ++ L.drop s := by
      conv_lhs => rw [← List.take_append_drop (s - (a + 1)) (L.drop (a + 1))]
      rw [List.drop_drop]
      congr 2
      omega
    rw [← e1, ← List.drop_eq_getElem_cons ha, List.take_append_drop]
  have h := hL _ _ _ _ hdec
  rw [take_drop_eq L (a + 1) (s - (a + 1)) x0 (by omega), List.countP_map, List.countP_map] at h
  have e2 : a + 1 + (s - (a + 1)) = s := by omega
  have hx : L.getD a x0 = L[a] := List.getD_eq_getElem _ _ ha
  rw [hx]
  have h' := h
  rw [show (fun y => decide (T y L[a])) ∘ (fun p => L.getD p x0) =
      (fun p => decide (T (L.getD p x0) L[a])) by funext p; rfl,
    show (fun y => decide (T L[a] y)) ∘ (fun p => L.getD p x0) =
      (fun p => decide (T L[a] (L.getD p x0))) by funext p; rfl,
    countP_range', countP_range', e2] at h'
  exact h'

/-! ### The sweep -/

/-- Sweep state after the positions `0, …, t - 1` of the order have been examined. -/
private def SwInv {V W : Type} (O : V → V → Prop) (T : W → W → Prop) (v : ℕ → W) (r : V)
    (t : ℕ) (E : Finset V) (φ : V → ℕ) : Prop :=
  (∀ c ∈ E, φ c < t) ∧
  (∀ c ∈ E, ∀ c' ∈ E, φ c = φ c' → c = c') ∧
  (∀ c ∈ E, ∀ u, O u c → u ∈ E ∧ φ u < φ c ∧ T (v (φ u)) (v (φ c))) ∧
  (∀ p < t, (∀ c ∈ E, φ c ≠ p) → ∀ u ∈ E, φ u < p →
      (∃ c, O u c ∧ (c ∉ E ∨ p < φ c)) → ¬ T (v (φ u)) (v p)) ∧
  (r ∈ E ∧ φ r = 0) ∧
  (∀ c ∈ E, c ≠ r → ∃ u, O u c)

private theorem inv_start {V W : Type} (O : V → V → Prop) (T : W → W → Prop) (v : ℕ → W)
    (r : V) (hr : ∀ u, ¬ O u r) : SwInv O T v r 1 {r} (fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c _; simp
  · intro c hc c' hc' _
    simp only [Finset.mem_singleton] at hc hc'
    rw [hc, hc']
  · intro c hc u hu
    simp only [Finset.mem_singleton] at hc
    subst hc
    exact absurd hu (hr u)
  · intro p hp hnot
    have : p = 0 := by omega
    exact absurd (this ▸ rfl) (hnot r (Finset.mem_singleton_self r))
  · exact ⟨Finset.mem_singleton_self r, rfl⟩
  · intro c hc hne
    simp only [Finset.mem_singleton] at hc
    exact absurd hc hne

private theorem inv_step {V W : Type} [DecidableEq V] (O : V → V → Prop) (T : W → W → Prop)
    (v : ℕ → W) (r : V) (hin : ∀ y x₁ x₂, O x₁ y → O x₂ y → x₁ = x₂)
    (t : ℕ) (E : Finset V) (φ : V → ℕ) (hI : SwInv O T v r t E φ) :
    ∃ (E' : Finset V) (φ' : V → ℕ), SwInv O T v r (t + 1) E' φ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  by_cases hA : ∃ u ∈ E, ∃ c, O u c ∧ c ∉ E ∧ T (v (φ u)) (v t)
  · obtain ⟨u, hu, c, huc, hc, hT⟩ := hA
    have hφ : ∀ x ∈ E, Function.update φ c t x = φ x := by
      intro x hx
      have : x ≠ c := fun h => hc (h ▸ hx)
      simp [Function.update_of_ne this]
    have hφc : Function.update φ c t c = t := by simp
    refine ⟨insert c E, Function.update φ c t, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [hφc]; omega
      · rw [hφ x hx]; have := h1 x hx; omega
    · intro x hx y hy hxy
      by_cases hxc : x = c <;> by_cases hyc : y = c
      · rw [hxc, hyc]
      · have hy' : y ∈ E := (Finset.mem_insert.mp hy).resolve_left hyc
        rw [hxc, hφc, hφ y hy'] at hxy; have := h1 y hy'; omega
      · have hx' : x ∈ E := (Finset.mem_insert.mp hx).resolve_left hxc
        rw [hyc, hφc, hφ x hx'] at hxy; have := h1 x hx'; omega
      · have hx' : x ∈ E := (Finset.mem_insert.mp hx).resolve_left hxc
        have hy' : y ∈ E := (Finset.mem_insert.mp hy).resolve_left hyc
        rw [hφ x hx', hφ y hy'] at hxy; exact h2 x hx' y hy' hxy
    · intro x hx w hw
      rcases Finset.mem_insert.mp hx with rfl | hx
      · have hwu : w = u := hin x w u hw huc
        subst hwu
        refine ⟨Finset.mem_insert_of_mem hu, ?_, ?_⟩
        · rw [hφc, hφ w hu]; exact h1 w hu
        · rw [hφc, hφ w hu]; exact hT
      · obtain ⟨hwE, hlt, hT'⟩ := h3 x hx w hw
        refine ⟨Finset.mem_insert_of_mem hwE, ?_, ?_⟩
        · rw [hφ x hx, hφ w hwE]; exact hlt
        · rw [hφ x hx, hφ w hwE]; exact hT'
    · intro p hp hnot w hw hwp hact
      have hpt : p ≠ t := by
        intro h; exact hnot c (Finset.mem_insert_self c E) (by rw [hφc, h])
      have hp' : p < t := by omega
      have hwE : w ∈ E := by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · rw [hφc] at hwp; omega
        · exact hw
      have hnot' : ∀ x ∈ E, φ x ≠ p := by
        intro x hx h
        exact hnot x (Finset.mem_insert_of_mem hx) (by rw [hφ x hx]; exact h)
      have hact' : ∃ c', O w c' ∧ (c' ∉ E ∨ p < φ c') := by
        obtain ⟨c', hwc', hc'⟩ := hact
        refine ⟨c', hwc', ?_⟩
        by_cases hc'E : c' ∈ E
        · right
          rcases hc' with h | h
          · exact absurd (Finset.mem_insert_of_mem hc'E) h
          · rw [hφ c' hc'E] at h; exact h
        · left; exact hc'E
      rw [hφ w hwE]
      exact h4 p hp' hnot' w hwE (by rw [hφ w hwE] at hwp; exact hwp) hact'
    · refine ⟨Finset.mem_insert_of_mem h5.1, ?_⟩
      rw [hφ r h5.1]; exact h5.2
    · intro x hx hne
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨u, huc⟩
      · exact h6 x hx hne
  · refine ⟨E, φ, ?_, h2, h3, ?_, h5, h6⟩
    · intro x hx; have := h1 x hx; omega
    · intro p hp hnot w hw hwp hact
      by_cases hpt : p < t
      · exact h4 p hpt hnot w hw hwp hact
      · have hpe : p = t := by omega
        subst hpe
        obtain ⟨c, hwc, hc⟩ := hact
        have hcE : c ∉ E := by
          rcases hc with h | h
          · exact h
          · intro hcE; have := h1 c hcE; omega
        intro hT
        exact hA ⟨w, hw, c, hwc, hcE, hT⟩

private theorem cnt_split (P : ℕ → Prop) [DecidablePred P] (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    ((Finset.Ico a c).filter P).card =
      ((Finset.Ico a b).filter P).card + ((Finset.Ico b c).filter P).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
      (Finset.Ico_disjoint_Ico_consecutive a b c))]

/-- The counting lemma: while some embedded vertex is still active, fewer positions have been
skipped than used. -/
private theorem count_lemma {V W : Type} (O : V → V → Prop) (T : W → W → Prop) (v : ℕ → W)
    (r : V) (m : ℕ)
    (hfb : ∀ a s, a < s → s ≤ m →
      ((Finset.Ico (a + 1) s).filter (fun p => T (v p) (v a))).card ≤
        ((Finset.Ico (a + 1) s).filter (fun p => T (v a) (v p))).card)
    (htour : ∀ p q, p < m → q < m → p ≠ q → T (v p) (v q) ∨ T (v q) (v p))
    (t : ℕ) (E : Finset V) (φ : V → ℕ) (hI : SwInv O T v r t E φ) :
    ∀ s, s ≤ t → s ≤ m → (∃ u ∈ E, φ u < s ∧ ∃ c, O u c ∧ (c ∉ E ∨ s ≤ φ c)) →
      ((Finset.Ico 0 s).filter (fun p => ∀ c ∈ E, φ c ≠ p)).card + 1 ≤
        ((Finset.Ico 0 s).filter (fun p => ∃ c ∈ E, φ c = p)).card := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro hst hsm ⟨u, hu, hus, c, huc, hc⟩
  set a := φ u with ha_def
  -- the interval strictly between `a` and `s`
  have hK : ((Finset.Ico (a + 1) s).filter (fun p => ∀ c ∈ E, φ c ≠ p)).card ≤
      ((Finset.Ico (a + 1) s).filter (fun p => ∃ c ∈ E, φ c = p)).card := by
    have e1 : ((Finset.Ico (a + 1) s).filter (fun p => ∀ c ∈ E, φ c ≠ p)).card ≤
        ((Finset.Ico (a + 1) s).filter (fun p => T (v p) (v a))).card := by
      apply Finset.card_le_card
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ico] at hp ⊢
      refine ⟨hp.1, ?_⟩
      have hnT : ¬ T (v a) (v p) := h4 p (by omega) hp.2 u hu (by omega)
        ⟨c, huc, by rcases hc with h | h; exact Or.inl h; exact Or.inr (by omega)⟩
      rcases htour a p (by omega) (by omega) (by omega) with h | h
      · exact absurd h hnT
      · exact h
    have e2 : ((Finset.Ico (a + 1) s).filter (fun p => T (v a) (v p))).card ≤
        ((Finset.Ico (a + 1) s).filter (fun p => ∃ c ∈ E, φ c = p)).card := by
      apply Finset.card_le_card
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ico] at hp ⊢
      refine ⟨hp.1, ?_⟩
      by_contra hne
      push Not at hne
      exact h4 p (by omega) hne u hu (by omega)
        ⟨c, huc, by rcases hc with h | h; exact Or.inl h; exact Or.inr (by omega)⟩ hp.2
    have := hfb a s hus hsm
    omega
  -- the position `a` itself is used
  have hsingle : Finset.Ico a (a + 1) = {a} := Nat.Ico_succ_singleton a
  have hUa : ((Finset.Ico a (a + 1)).filter (fun p => ∃ c ∈ E, φ c = p)).card = 1 := by
    rw [hsingle, Finset.filter_singleton, if_pos ⟨u, hu, rfl⟩]; rfl
  have hKa : ((Finset.Ico a (a + 1)).filter (fun p => ∀ c ∈ E, φ c ≠ p)).card = 0 := by
    rw [hsingle, Finset.filter_singleton, if_neg (fun h => h u hu rfl)]; rfl
  rw [cnt_split (fun p => ∀ c ∈ E, φ c ≠ p) 0 a s (by omega) (by omega),
    cnt_split (fun p => ∀ c ∈ E, φ c ≠ p) a (a + 1) s (by omega) (by omega),
    cnt_split (fun p => ∃ c ∈ E, φ c = p) 0 a s (by omega) (by omega),
    cnt_split (fun p => ∃ c ∈ E, φ c = p) a (a + 1) s (by omega) (by omega), hUa, hKa]
  by_cases ha0 : a = 0
  · have h0 : Finset.Ico 0 a = ∅ := by rw [ha0]; rfl
    rw [h0, Finset.filter_empty, Finset.filter_empty, Finset.card_empty]
    omega
  · -- `u` is not the root, so it has a parent which was active at time `a`
    have hur : u ≠ r := by
      intro h; apply ha0; rw [ha_def, h]; exact h5.2
    obtain ⟨w, hwu⟩ := h6 u hu hur
    obtain ⟨hwE, hwlt, _⟩ := h3 u hu w hwu
    have := ih a hus (by omega) (by omega) ⟨w, hwE, hwlt, u, hwu, Or.inr (le_refl _)⟩
    omega

/-! ### The tree side -/

private theorem root_exists {V : Type} [Fintype V] (O : V → V → Prop) (hO : IsOrientedTree O) :
    ∃ r, ∀ u, ¬ O u r := by
  by_contra hne
  push Not at hne
  choose g hg using hne
  let arcs := (Finset.univ : Finset (V × V)).filter (fun p => O p.1 p.2)
  have hA : Fintype.card V ≤ arcs.card := by
    have := Finset.card_le_card_of_injOn (fun c => (g c, c)) (s := Finset.univ) (t := arcs)
      (by intro c _; simp [arcs, hg c]) (by intro a _ b _ h; simpa using congrArg Prod.snd h)
    simpa using this
  have hB : arcs.card ≤ (SimpleGraph.fromRel O).edgeFinset.card := by
    apply Finset.card_le_card_of_injOn (fun p => s(p.1, p.2))
    · intro p hp
      have hp' : O p.1 p.2 := by simpa [arcs] using hp
      have hadj : (SimpleGraph.fromRel O).Adj p.1 p.2 := by
        rw [SimpleGraph.fromRel_adj]
        refine ⟨fun h => hO.1 p.2 ?_, Or.inl hp'⟩
        rw [h] at hp'
        exact hp'
      simpa using hadj
    · intro p hp q hq hpq
      have hp' : O p.1 p.2 := by simpa [arcs] using hp
      have hq' : O q.1 q.2 := by simpa [arcs] using hq
      rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · rw [h1, h2] at hp'
        exact absurd hp' (hO.2.1 q.1 q.2 hq')
  have hC := hO.2.2.card_edgeFinset
  omega

private theorem crossing {V : Type} (O : V → V → Prop) (hO : IsOrientedTree O) (E : Finset V)
    (r x : V) (hr : r ∈ E) (hx : x ∉ E) : ∃ a ∈ E, ∃ b, b ∉ E ∧ (O a b ∨ O b a) := by
  obtain ⟨p⟩ := hO.2.2.connected.preconnected r x
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (↑E : Set V) (by simpa using hr)
    (by simpa using hx)
  have hadj := d.adj
  rw [SimpleGraph.fromRel_adj] at hadj
  exact ⟨d.toProd.1, by simpa using hd1, d.toProd.2, by simpa using hd2, hadj.2⟩

private theorem sweep_all {V W : Type} [DecidableEq V] (O : V → V → Prop) (T : W → W → Prop)
    (v : ℕ → W) (r : V) (hr : ∀ u, ¬ O u r) (hin : ∀ y x₁ x₂, O x₁ y → O x₂ y → x₁ = x₂) :
    ∀ t, 1 ≤ t → ∃ (E : Finset V) (φ : V → ℕ), SwInv O T v r t E φ := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨{r}, fun _ => 0, inv_start O T v r hr⟩
  | succ t _ ih =>
    obtain ⟨E, φ, hI⟩ := ih
    exact inv_step O T v r hin t E φ hI

private theorem skip_add_used {V : Type} (E : Finset V) (φ : V → ℕ) (m : ℕ) :
    ((Finset.Ico 0 m).filter (fun p => ∀ c ∈ E, φ c ≠ p)).card +
      ((Finset.Ico 0 m).filter (fun p => ∃ c ∈ E, φ c = p)).card = m := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.Ico 0 m)
    (fun p => ∃ c ∈ E, φ c = p)
  have hneg : (Finset.Ico 0 m).filter (fun p => ¬ ∃ c ∈ E, φ c = p) =
      (Finset.Ico 0 m).filter (fun p => ∀ c ∈ E, φ c ≠ p) := by
    apply Finset.filter_congr
    intro p _
    push Not
    rfl
  rw [hneg, Nat.card_Ico] at h
  omega

private theorem used_le {V : Type} (E : Finset V) (φ : V → ℕ) (m : ℕ) :
    ((Finset.Ico 0 m).filter (fun p => ∃ c ∈ E, φ c = p)).card ≤ E.card := by
  calc _ ≤ (E.image φ).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter] at hp
        obtain ⟨_, c, hc, rfl⟩ := hp
        exact Finset.mem_image_of_mem φ hc
    _ ≤ E.card := Finset.card_image_le

/-- Out-arborescences embed along any order with the median feedback property. -/
private theorem out_arb {V W : Type} [Fintype V] [DecidableEq V] (O : V → V → Prop)
    (hO : IsOrientedTree O) (hin : ∀ y x₁ x₂, O x₁ y → O x₂ y → x₁ = x₂)
    (T : W → W → Prop) (v : ℕ → W) (m : ℕ) (hm : 2 * Fintype.card V ≤ m + 2) (hm1 : 1 ≤ m)
    (hfb : ∀ a s, a < s → s ≤ m →
      ((Finset.Ico (a + 1) s).filter (fun p => T (v p) (v a))).card ≤
        ((Finset.Ico (a + 1) s).filter (fun p => T (v a) (v p))).card)
    (htour : ∀ p q, p < m → q < m → p ≠ q → T (v p) (v q) ∨ T (v q) (v p)) :
    ∃ φ : V → ℕ, (∀ x, φ x < m) ∧ (∀ x y, φ x = φ y → x = y) ∧
      ∀ x y, O x y → T (v (φ x)) (v (φ y)) := by
  obtain ⟨r, hr⟩ := root_exists O hO
  obtain ⟨E, φ, hI⟩ := sweep_all O T v r hr hin m hm1
  have hE : ∀ x, x ∈ E := by
    by_contra hne
    push Not at hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨a, ha, b, hb, hab⟩ := crossing O hO E r x hI.2.2.2.2.1.1 hx
    have hab' : O a b := by
      rcases hab with h | h
      · exact h
      · exact absurd (hI.2.2.1 a ha b h).1 hb
    have hc := count_lemma O T v r m hfb htour m E φ hI m le_rfl le_rfl
      ⟨a, ha, hI.1 a ha, b, hab', Or.inl hb⟩
    have hsum := skip_add_used E φ m
    have hU := used_le E φ m
    have hEc : E.card < Fintype.card V := Finset.card_lt_univ_of_notMem hx
    omega
  exact ⟨φ, fun x => hI.1 x (hE x), fun x y h => hI.2.1 x (hE x) y (hE y) h,
    fun x y h => (hI.2.2.1 y (hE y) x h).2.2⟩

/-! ### Embedding arborescences in tournaments on `2n - 2` vertices -/

private theorem embed_out (n : ℕ) (hn : 2 ≤ n)
    (T : Fin (2 * n - 2) → Fin (2 * n - 2) → Prop) (hT : IsTournament T)
    (O : Fin n → Fin n → Prop) (hO : IsOrientedTree O)
    (hin : ∀ y x₁ x₂, O x₁ y → O x₂ y → x₁ = x₂) :
    ∃ f : Fin n → Fin (2 * n - 2), Function.Injective f ∧ ∀ x y, O x y → T (f x) (f y) := by
  obtain ⟨L, hL, hmed⟩ := median T (List.finRange (2 * n - 2))
  have hlen : L.length = 2 * n - 2 := by rw [hL.length_eq, List.length_finRange]
  have hnd : L.Nodup := hL.nodup_iff.mpr (List.nodup_finRange _)
  let x0 : Fin (2 * n - 2) := ⟨0, by omega⟩
  let v : ℕ → Fin (2 * n - 2) := fun p => L.getD p x0
  have hv : ∀ p q, p < 2 * n - 2 → q < 2 * n - 2 → v p = v q → p = q := by
    intro p q hp hq h
    simp only [v, List.getD_eq_getElem _ _ (show p < L.length by omega),
      List.getD_eq_getElem _ _ (show q < L.length by omega)] at h
    exact (hnd.getElem_inj_iff).mp h
  obtain ⟨φ, hφm, hφi, hφT⟩ := out_arb O hO hin T v (2 * n - 2)
    (by simp only [Fintype.card_fin]; omega) (by omega)
    (fun a s has hs => feedback_idx T L x0 hmed a s has (by omega))
    (fun p q hp hq hpq => hT.2.1 (v p) (v q) (fun h => hpq (hv p q hp hq h)))
  refine ⟨fun x => v (φ x), ?_, fun x y h => hφT x y h⟩
  intro x y h
  exact hφi x y (hv _ _ (hφm x) (hφm y) h)

private theorem embed_in (n : ℕ) (hn : 2 ≤ n)
    (T : Fin (2 * n - 2) → Fin (2 * n - 2) → Prop) (hT : IsTournament T)
    (O : Fin n → Fin n → Prop) (hO : IsOrientedTree O)
    (hout : ∀ x y₁ y₂, O x y₁ → O x y₂ → y₁ = y₂) :
    ∃ f : Fin n → Fin (2 * n - 2), Function.Injective f ∧ ∀ x y, O x y → T (f x) (f y) := by
  have hT' : IsTournament (fun x y => T y x) :=
    ⟨hT.1, fun x y hxy => (hT.2.1 x y hxy).symm, fun x y h => hT.2.2 y x h⟩
  have hgr : SimpleGraph.fromRel (fun x y => O y x) = SimpleGraph.fromRel O := by
    ext a b
    simp only [SimpleGraph.fromRel_adj]
    tauto
  have hO' : IsOrientedTree (fun x y => O y x) :=
    ⟨hO.1, fun x y h => hO.2.1 y x h, by rw [hgr]; exact hO.2.2⟩
  obtain ⟨f, hf, hfT⟩ := embed_out n hn (fun x y => T y x) hT' (fun x y => O y x) hO'
    (fun y x₁ x₂ h₁ h₂ => hout y x₁ x₂ h₁ h₂)
  exact ⟨f, hf, fun x y h => hfT y x h⟩

end Basic

theorem main : H1 → H2 → OMA.R_wp_sumner_s_conjecture_R1.H2 := by
  intro h1 h2 n hn T hT O hO _
  by_cases hin : ∀ y x₁ x₂, O x₁ y → O x₂ y → x₁ = x₂
  · exact embed_out n hn T hT O hO hin
  by_cases hout : ∀ x y₁ y₂, O x y₁ → O x y₂ → y₁ = y₂
  · exact embed_in n hn T hT O hO hout
  have hin' : ∃ y x₁ x₂ : Fin n, O x₁ y ∧ O x₂ y ∧ x₁ ≠ x₂ := by
    by_contra h
    apply hin
    intro y x₁ x₂ h₁ h₂
    by_contra hne
    exact h ⟨y, x₁, x₂, h₁, h₂, hne⟩
  have hout' : ∃ x y₁ y₂ : Fin n, O x y₁ ∧ O x y₂ ∧ y₁ ≠ y₂ := by
    by_contra h
    apply hout
    intro x y₁ y₂ h₁ h₂
    by_contra hne
    exact h ⟨x, y₁, y₂, h₁, h₂, hne⟩
  by_cases hdeg : ∀ x y₁ y₂ y₃ : Fin n,
      (O x y₁ ∨ O y₁ x) → (O x y₂ ∨ O y₂ x) → (O x y₃ ∨ O y₃ x) →
      y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃
  · exact h1 n hn T hT O hO hin' hout' hdeg
  · exact h2 n hn T hT O hO hin' hout' hdeg

end OMA.R_wp_sumner_s_conjecture_R1_H2_R1
