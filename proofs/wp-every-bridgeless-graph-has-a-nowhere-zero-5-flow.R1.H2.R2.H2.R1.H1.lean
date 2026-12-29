import OMAReductions.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2_H2_R1

-- Step wp-every-bridgeless-graph-has-a-nowhere-zero-5-flow.R1.H2.R2.H2.R1.H1
-- Credit: @bdolan02

/-!
# Nowhere-zero 5-flow for disconnected bridgeless graphs on at most 10 vertices

Proves `OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2_H2_R1.H1`.

## Attribution
- Tutte's 5-Flow Conjecture: W. T. Tutte (1954).
- 4-flow / supereulerian / triangle-contraction reduction methods: F. Jaeger (1979),
  P. A. Catlin (1988).
- Problem formalization (`statements/wp-every-bridgeless-graph-has-a-nowhere-zero-5-flow.lean`):
  `@mattdorman`.
- Reduction (`reductions/wp-every-bridgeless-graph-has-a-nowhere-zero-5-flow.R1.H2.R2.H2.R1.lean`):
  `@walterreade`.
- Lean 4 proof of `H1`: `@bdolan02`.

## Proof outline
1. Since `G` is disconnected on `≤ 10` vertices, every connected component `C` has order `≤ 9`
   (empty `V` contradicts `hnotA` via `A = false`). Bridgelessness of `G` implies every component
   satisfies the multigraph cut-capacity condition `MultiBridgeless` (`∀ S, cutCap w S ≠ 1`).
2. Prove by strong induction on `(n, totalWeight w)` that every `MultiBridgeless` loopless
   multigraph `w : Fin n → Fin n → ℕ` with `n ≤ 9` admits a nowhere-zero `ℤ₂ × ℤ₂`-flow
   (`HasZ2xZ2Flow w`):
   - Parallel edge (`w u v ≥ 2`): either decrementing `w u v` preserves `MultiBridgeless`
     (split one color `c ↦ c₁ + c₂`), or `cutCap w S = 2` splits `w` into two strictly smaller
     bridgeless induced multigraphs `w|_S` and `w|_{Sᶜ}` (assign `(1,0)` to both copies of `u v`).
   - Simple, `deg v = 0`: drop `v`; `deg v = 1`: impossible (`cutCap w {v} = 1`).
   - Simple, `deg v = 2`: suppress `v` unconditionally preserving `MultiBridgeless` (`n - 1`).
   - Simple, triangle `(v₀, v₁, v₂)`: contract `{v₀, v₁, v₂}` unconditionally preserving
     `MultiBridgeless` (`n - 2`), split incident multiplicities, and cancel the 3 `Bool × Bool`
     parity defects via pigeonhole (`4 > 3`).
   - Simple, triangle-free, `δ ≥ 3`, `n ≤ 9`: `n ≤ 5` is impossible; for `n ∈ {6, 7, 8, 9}`,
     picking max-degree `v₀` leaves `r = n - 1 - Δ ∈ {2, 3, 4}` (Handshaking rules out
     `(7, 3)` and `(9, 3)`), canonicalizing `G|_R` into `2 / 3 / 7` representatives and sorting
     `N(v₀)` reduces all graphs to **75** normalized cases, each verified supereulerian by
     `decide +kernel`.
3. From a connected spanning Eulerian subgraph `E₁ ≤ G`, taking the mod-2 XOR `walkXor` of
   walks in `E₁` joining endpoints of every edge outside `E₁` produces a second Eulerian
   subgraph `E₂ ≤ G` with `E₁ ∪ E₂ = G`, hence `HasZ2xZ2Flow`.
4. Gluing component `ℤ₂ × ℤ₂`-flows onto `V` and orienting `E₁, E₂` into balanced `{0,1}`
   circulations `B₁, B₂` via cycle peeling produces `A = ![false, B₁, B₂]`, contradicting `hnotA`
   (and equivalently giving the nowhere-zero 4-flow `f = B₁ + 2 B₂`).
-/

namespace OMA.P_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2_H2_R1_H1

open Finset SimpleGraph
open scoped BigOperators

/-! ### Section 1: Multigraphs, cut capacity, and `ℤ₂ × ℤ₂`-flows -/

private def cutCap {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (S : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v

private def totalWeight {V : Type*} [Fintype V] (w : V → V → ℕ) : ℕ :=
  ∑ u : V, ∑ v : V, w u v

private def MultiBridgeless {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℕ) : Prop :=
  (∀ u v, w u v = w v u) ∧ (∀ u, w u u = 0) ∧ ∀ S : Finset V, cutCap w S ≠ 1

private def HasZ2xZ2Flow {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℕ) : Prop :=
  ∃ c₁ c₂ c₃ : V → V → ℕ,
    (∀ u v, c₁ u v = c₁ v u ∧ c₂ u v = c₂ v u ∧ c₃ u v = c₃ v u) ∧
    (∀ u, c₁ u u = 0 ∧ c₂ u u = 0 ∧ c₃ u u = 0) ∧
    (∀ u v, c₁ u v + c₂ u v + c₃ u v = w u v) ∧
    (∀ u, Even (∑ v : V, (c₁ u v + c₃ u v)) ∧ Even (∑ v : V, (c₂ u v + c₃ u v)))

private lemma cutCap_compl {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (hsym : ∀ u v, w u v = w v u) (S : Finset V) :
    cutCap w Sᶜ = cutCap w S := by
  unfold cutCap
  rw [compl_compl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hsym v u

private lemma cutCap_equiv {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : W ≃ V) (w : V → V → ℕ) (S : Finset W) :
    cutCap (fun x y => w (e x) (e y)) S = cutCap w (S.map e.toEmbedding) := by
  unfold cutCap
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hcompl : (S.map e.toEmbedding)ᶜ = Sᶜ.map e.toEmbedding := by
    ext v
    simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      intro hm; exact h ⟨e.symm v, hm, e.apply_symm_apply v⟩
    · rintro ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      exact hx ((e.injective hyx) ▸ hy)
  rw [hcompl, Finset.sum_map]
  rfl

private lemma MultiBridgeless.of_equiv {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : W ≃ V) {w : V → V → ℕ}
    (hw : MultiBridgeless w) : MultiBridgeless (fun x y => w (e x) (e y)) := by
  refine ⟨fun x y => hw.1 (e x) (e y), fun x => hw.2.1 (e x), fun S => ?_⟩
  rw [cutCap_equiv e w S]
  exact hw.2.2 _

private lemma HasZ2xZ2Flow.of_equiv {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : W ≃ V) {w : V → V → ℕ}
    (h : HasZ2xZ2Flow (fun x y => w (e x) (e y))) : HasZ2xZ2Flow w := by
  obtain ⟨c₁, c₂, c₃, hsym, hloop, hsum, heven⟩ := h
  refine ⟨fun u v => c₁ (e.symm u) (e.symm v),
          fun u v => c₂ (e.symm u) (e.symm v),
          fun u v => c₃ (e.symm u) (e.symm v),
          fun u v => hsym _ _, fun u => hloop _,
          fun u v => by simpa [Equiv.apply_symm_apply] using hsum (e.symm u) (e.symm v),
          fun u => ?_⟩
  have he1 := (heven (e.symm u)).1
  have he2 := (heven (e.symm u)).2
  constructor
  · rwa [← Equiv.sum_comp e.symm (fun v => c₁ (e.symm u) v + c₃ (e.symm u) v)] at he1
  · rwa [← Equiv.sum_comp e.symm (fun v => c₂ (e.symm u) v + c₃ (e.symm u) v)] at he2

private lemma split2 (a₁ a₂ b₁ b₂ : ℕ) (h : a₁ + a₂ = b₁ + b₂) :
    ∃ x₁₁ x₁₂ x₂₁ x₂₂ : ℕ,
      x₁₁ + x₁₂ = a₁ ∧ x₂₁ + x₂₂ = a₂ ∧ x₁₁ + x₂₁ = b₁ ∧ x₁₂ + x₂₂ = b₂ := by
  refine ⟨min a₁ b₁, a₁ - min a₁ b₁, b₁ - min a₁ b₁, b₂ - (a₁ - min a₁ b₁), ?_, ?_, ?_, ?_⟩ <;>
    omega

private lemma split3 (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) (h : a₁ + a₂ + a₃ = b₁ + b₂ + b₃) :
    ∃ (x : Fin 3 → Fin 3 → ℕ),
      (x 0 0 + x 0 1 + x 0 2 = a₁) ∧
      (x 1 0 + x 1 1 + x 1 2 = a₂) ∧
      (x 2 0 + x 2 1 + x 2 2 = a₃) ∧
      (x 0 0 + x 1 0 + x 2 0 = b₁) ∧
      (x 0 1 + x 1 1 + x 2 1 = b₂) ∧
      (x 0 2 + x 1 2 + x 2 2 = b₃) := by
  obtain ⟨r1, r2, s1, s2, hr, hs, hc1, hc2⟩ := split2 a₁ (a₂ + a₃) b₁ (b₂ + b₃) (by omega)
  obtain ⟨r12, r13, u12, u13, h1, h2, h3, h4⟩ := split2 r2 s2 b₂ b₃ (by omega)
  obtain ⟨p21, p22, p31, p32, hp1, hp2, hp3, hp4⟩ := split2 a₂ a₃ s1 (u12 + u13) (by omega)
  obtain ⟨q22, q23, q32, q33, hq1, hq2, hq3, hq4⟩ := split2 p22 p32 u12 u13 (by omega)
  refine ⟨fun i j => match i, j with
    | 0, 0 => r1 | 0, 1 => r12 | 0, 2 => r13
    | 1, 0 => p21 | 1, 1 => q22 | 1, 2 => q23
    | 2, 0 => p31 | 2, 1 => q32 | 2, 2 => q33,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

/-! ### Section 2: Elementary multigraph reductions -/

private lemma deg1_impossible {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (hw : MultiBridgeless w) (v : V) (h1 : ∑ u : V, w v u = 1) : False := by
  have hcut : cutCap w {v} = 1 := by
    unfold cutCap
    simp only [Finset.sum_singleton]
    have hsplit : ∑ u : V, w v u = w v v + ∑ u ∈ ({v} : Finset V)ᶜ, w v u := by
      rw [← Finset.sum_singleton (f := fun u => w v u) v, Finset.sum_add_sum_compl]
    rw [hw.2.1 v, zero_add] at hsplit
    omega
  exact hw.2.2 {v} hcut

private lemma deg0_drop_lift {V : Type} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (hw : MultiBridgeless w) (v : V) (h0 : ∑ u : V, w v u = 0)
    (ih : ∀ {W : Type} [Fintype W] [DecidableEq W] (w' : W → W → ℕ),
      Fintype.card W < Fintype.card V → MultiBridgeless w' → HasZ2xZ2Flow w') :
    HasZ2xZ2Flow w := by
  have hv0 : ∀ u : V, w v u = 0 ∧ w u v = 0 := by
    intro u
    have h1 : w v u = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)).trans_eq h0)
    exact ⟨h1, by rw [hw.1, h1]⟩
  let V' := {x : V // x ≠ v}
  let w' : V' → V' → ℕ := fun x y => w x.val y.val
  have hcard : Fintype.card V' < Fintype.card V := by
    rw [Fintype.card_subtype]
    exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => by
      have := h (Finset.mem_univ v); simp at this⟩
  have hw' : MultiBridgeless w' := by
    refine ⟨fun x y => hw.1 x.val y.val, fun x => hw.2.1 x.val, fun S' => ?_⟩
    let S : Finset V := S'.image Subtype.val
    have hcut : cutCap w' S' = cutCap w S := by
      unfold cutCap
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsub : Sᶜ = insert v (S'ᶜ.image Subtype.val) := by
        ext y
        by_cases hyv : y = v
        · subst hyv; simp [S]
        · simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_image, hyv, false_or, S]
          constructor
          · intro hy; exact ⟨⟨y, hyv⟩, fun hm => hy ⟨⟨y, hyv⟩, hm, rfl⟩, rfl⟩
          · rintro ⟨⟨z, hz⟩, hzm, rfl⟩ ⟨⟨u, hu⟩, hum, hzu⟩
            exact hzm ((Subtype.ext hzu) ▸ hum)
      rw [hsub, Finset.sum_insert (by simp), (hv0 x.val).2, zero_add,
          Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    rw [hcut]; exact hw.2.2 S
  obtain ⟨c₁', c₂', c₃', hsym', hloop', hsum', heven'⟩ := ih w' hcard hw'
  let lift : (V' → V' → ℕ) → V → V → ℕ := fun c x y =>
    if hx : x = v then 0 else if hy : y = v then 0 else c ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨lift c₁', lift c₂', lift c₃', ?_, ?_, ?_, ?_⟩
  · intro x y; dsimp [lift]
    by_cases hx : x = v <;> by_cases hy : y = v <;> simp [hx, hy, hsym']
  · intro x; dsimp [lift]; by_cases hx : x = v <;> simp [hx, hloop']
  · intro x y; dsimp [lift]
    by_cases hx : x = v
    · subst hx; simp [(hv0 y).1]
    · by_cases hy : y = v
      · subst hy; simp [(hv0 x).2]
      · simp [hx, hy, hsum', w']
  · intro x
    by_cases hx : x = v
    · subst hx; simp [lift]
    · have hsum_lift : ∀ c : V' → V' → ℕ,
          ∑ y : V, lift c x y = ∑ y : V', c ⟨x, hx⟩ y := by
        intro c
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        have h0' : lift c x v = 0 := by simp [lift, hx]
        rw [h0', zero_add]
        refine Finset.sum_bij (fun y hy => ⟨y, (Finset.mem_erase.mp hy).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun y _ => ⟨y.val, Finset.mem_erase.mpr ⟨y.property, Finset.mem_univ _⟩, rfl⟩)
          (fun y hy => by simp [lift, hx, (Finset.mem_erase.mp hy).1])
      simp only [Finset.sum_add_distrib, hsum_lift]
      simpa only [Finset.sum_add_distrib] using heven' ⟨x, hx⟩

private lemma parallel_edge_lift {V : Type} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (hw : MultiBridgeless w) (u v : V) (huv : u ≠ v) (h2 : 2 ≤ w u v)
    (ih_edge : ∀ w' : V → V → ℕ, totalWeight w' < totalWeight w →
      MultiBridgeless w' → HasZ2xZ2Flow w')
    (ih_vert : ∀ {W : Type} [Fintype W] [DecidableEq W] (w' : W → W → ℕ),
      Fintype.card W < Fintype.card V → MultiBridgeless w' → HasZ2xZ2Flow w') :
    HasZ2xZ2Flow w := by
  let w' : V → V → ℕ := fun x y =>
    if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then w x y - 1 else w x y
  have hsym' : ∀ x y, w' x y = w' y x := by
    intro x y; dsimp [w']; by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · have h' : (y = u ∧ x = v) ∨ (y = v ∧ x = u) := by tauto
      simp [h, h', hw.1]
    · have h' : ¬ ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by tauto
      simp [h, h', hw.1]
  have hloop' : ∀ x, w' x x = 0 := by
    intro x; dsimp [w']
    have : ¬ ((x = u ∧ x = v) ∨ (x = v ∧ x = u)) := fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
    simp [this, hw.2.1]
  by_cases hmb' : MultiBridgeless w'
  · -- Case 1a: decrementing `w u v` stays bridgeless; split one color `c ↦ c₁ + c₂`
    have hlt : totalWeight w' < totalWeight w := by
      unfold totalWeight
      apply Finset.sum_lt_sum
      · intro x _; apply Finset.sum_le_sum; intro y _; dsimp [w']; split_ifs <;> omega
      · refine ⟨u, Finset.mem_univ u, ?_⟩
        apply Finset.sum_lt_sum
        · intro y _; dsimp [w']; split_ifs <;> omega
        · refine ⟨v, Finset.mem_univ v, ?_⟩
          simp [w']; omega
    obtain ⟨c₁', c₂', c₃', hcsym, hcloop, hcsum, hceven⟩ := ih_edge w' hlt hmb'
    have hpos : 1 ≤ c₁' u v + c₂' u v + c₃' u v := by
      rw [hcsum u v]; simp [w']; omega
    have h2vu : 2 ≤ w v u := hw.1 v u ▸ h2
    have hcases : (1 ≤ c₁' u v) ∨ (1 ≤ c₂' u v) ∨ (1 ≤ c₃' u v) := by omega
    rcases hcases with h1 | h2' | h3
    · -- Split one copy of `(1,0)` into `(0,1) + (1,1)`
      let c₁ : V → V → ℕ := fun x y => if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then c₁' x y - 1 else c₁' x y
      let c₂ : V → V → ℕ := fun x y => if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then c₂' x y + 1 else c₂' x y
      let c₃ : V → V → ℕ := fun x y => if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then c₃' x y + 1 else c₃' x y
      have hc1vu : 1 ≤ c₁' v u := by rw [(hcsym v u).1]; exact h1
      refine ⟨c₁, c₂, c₃, ?_, ?_, ?_, ?_⟩
      · intro x y; dsimp [c₁, c₂, c₃]
        by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
        · have h' : (y = u ∧ x = v) ∨ (y = v ∧ x = u) := by tauto
          simp [h, h', (hcsym x y).1, (hcsym x y).2.1, (hcsym x y).2.2]
        · have h' : ¬ ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by tauto
          simp [h, h', (hcsym x y).1, (hcsym x y).2.1, (hcsym x y).2.2]
      · intro x; dsimp [c₁, c₂, c₃]
        have : ¬ ((x = u ∧ x = v) ∨ (x = v ∧ x = u)) := fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
        simp [this, (hcloop x).1, (hcloop x).2.1, (hcloop x).2.2]
      · intro x y; dsimp [c₁, c₂, c₃]
        by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
        · simp only [h, ↓reduceIte]
          have hxy := hcsum x y; dsimp [w'] at hxy; simp only [h, ↓reduceIte] at hxy
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        · simp only [h, ↓reduceIte]
          have hxy := hcsum x y; dsimp [w'] at hxy; simp only [h, ↓reduceIte] at hxy; exact hxy
      · intro x
        have he1 : ∑ y : V, (c₁ x y + c₃ x y) = ∑ y : V, (c₁' x y + c₃' x y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp [c₁, c₃]
          by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
          · simp only [h, ↓reduceIte]; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          · simp [h]
        have he2 : ∑ y : V, (c₂ x y + c₃ x y) =
            (∑ y : V, (c₂' x y + c₃' x y)) + if x = u ∨ x = v then 2 else 0 := by
          by_cases hxu : x = u
          · subst hxu
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
                ← Finset.add_sum_erase _ (fun y => c₂' x y + c₃' x y) (Finset.mem_univ v)]
            have hrest : ∑ y ∈ Finset.univ.erase v, (c₂ x y + c₃ x y) =
                ∑ y ∈ Finset.univ.erase v, (c₂' x y + c₃' x y) := by
              refine Finset.sum_congr rfl fun y hy => ?_
              have hyv : y ≠ v := (Finset.mem_erase.mp hy).1
              simp [c₂, c₃, hyv, huv]
            rw [hrest]; simp [c₂, c₃]; omega
          · by_cases hxv : x = v
            · subst hxv
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
                  ← Finset.add_sum_erase _ (fun y => c₂' x y + c₃' x y) (Finset.mem_univ u)]
              have hrest : ∑ y ∈ Finset.univ.erase u, (c₂ x y + c₃ x y) =
                  ∑ y ∈ Finset.univ.erase u, (c₂' x y + c₃' x y) := by
                refine Finset.sum_congr rfl fun y hy => ?_
                have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
                simp [c₂, c₃, hyu, hxu]
              rw [hrest]; simp [c₂, c₃, hxu]; omega
            · simp only [hxu, hxv, or_self, ↓reduceIte, add_zero]
              refine Finset.sum_congr rfl fun y _ => ?_
              have hne : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by tauto
              simp [c₂, c₃, hne]
        refine ⟨by rw [he1]; exact (hceven x).1, ?_⟩
        rw [he2]
        split_ifs
        · exact (hceven x).2.add even_two
        · simpa using (hceven x).2
    · -- Split one copy of `(0,1)` into `(1,0) + (1,1)`
      let c₁ : V → V → ℕ := fun x y => if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then c₁' x y + 1 else c₁' x y
      let c₂ : V → V → ℕ := fun x y => if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then c₂' x y - 1 else c₂' x y
      let c₃ : V → V → ℕ := fun x y => if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then c₃' x y + 1 else c₃' x y
      have hc2vu : 1 ≤ c₂' v u := by rw [(hcsym v u).2.1]; exact h2'
      refine ⟨c₁, c₂, c₃, ?_, ?_, ?_, ?_⟩
      · intro x y; dsimp [c₁, c₂, c₃]
        by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
        · have h' : (y = u ∧ x = v) ∨ (y = v ∧ x = u) := by tauto
          simp [h, h', (hcsym x y).1, (hcsym x y).2.1, (hcsym x y).2.2]
        · have h' : ¬ ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by tauto
          simp [h, h', (hcsym x y).1, (hcsym x y).2.1, (hcsym x y).2.2]
      · intro x; dsimp [c₁, c₂, c₃]
        have : ¬ ((x = u ∧ x = v) ∨ (x = v ∧ x = u)) := fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
        simp [this, (hcloop x).1, (hcloop x).2.1, (hcloop x).2.2]
      · intro x y; dsimp [c₁, c₂, c₃]
        by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
        · simp only [h, ↓reduceIte]
          have hxy := hcsum x y; dsimp [w'] at hxy; simp only [h, ↓reduceIte] at hxy
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        · simp only [h, ↓reduceIte]
          have hxy := hcsum x y; dsimp [w'] at hxy; simp only [h, ↓reduceIte] at hxy; exact hxy
      · intro x
        have he2 : ∑ y : V, (c₂ x y + c₃ x y) = ∑ y : V, (c₂' x y + c₃' x y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp [c₂, c₃]
          by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
          · simp only [h, ↓reduceIte]; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          · simp [h]
        have he1 : ∑ y : V, (c₁ x y + c₃ x y) =
            (∑ y : V, (c₁' x y + c₃' x y)) + if x = u ∨ x = v then 2 else 0 := by
          by_cases hxu : x = u
          · subst hxu
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
                ← Finset.add_sum_erase _ (fun y => c₁' x y + c₃' x y) (Finset.mem_univ v)]
            have hrest : ∑ y ∈ Finset.univ.erase v, (c₁ x y + c₃ x y) =
                ∑ y ∈ Finset.univ.erase v, (c₁' x y + c₃' x y) := by
              refine Finset.sum_congr rfl fun y hy => ?_
              have hyv : y ≠ v := (Finset.mem_erase.mp hy).1
              simp [c₁, c₃, hyv, huv]
            rw [hrest]; simp [c₁, c₃]; omega
          · by_cases hxv : x = v
            · subst hxv
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
                  ← Finset.add_sum_erase _ (fun y => c₁' x y + c₃' x y) (Finset.mem_univ u)]
              have hrest : ∑ y ∈ Finset.univ.erase u, (c₁ x y + c₃ x y) =
                  ∑ y ∈ Finset.univ.erase u, (c₁' x y + c₃' x y) := by
                refine Finset.sum_congr rfl fun y hy => ?_
                have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
                simp [c₁, c₃, hyu, hxu]
              rw [hrest]; simp [c₁, c₃, hxu]; omega
            · simp only [hxu, hxv, or_self, ↓reduceIte, add_zero]
              refine Finset.sum_congr rfl fun y _ => ?_
              have hne : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by tauto
              simp [c₁, c₃, hne]
        refine ⟨?_, by rw [he2]; exact (hceven x).2⟩
        rw [he1]
        split_ifs
        · exact (hceven x).1.add even_two
        · simpa using (hceven x).1
    · -- Split one copy of `(1,1)` into `(1,0) + (0,1)`
      let c₁ : V → V → ℕ := fun x y => if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then c₁' x y + 1 else c₁' x y
      let c₂ : V → V → ℕ := fun x y => if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then c₂' x y + 1 else c₂' x y
      let c₃ : V → V → ℕ := fun x y => if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then c₃' x y - 1 else c₃' x y
      have hc3vu : 1 ≤ c₃' v u := by rw [(hcsym v u).2.2]; exact h3
      refine ⟨c₁, c₂, c₃, ?_, ?_, ?_, ?_⟩
      · intro x y; dsimp [c₁, c₂, c₃]
        by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
        · have h' : (y = u ∧ x = v) ∨ (y = v ∧ x = u) := by tauto
          simp [h, h', (hcsym x y).1, (hcsym x y).2.1, (hcsym x y).2.2]
        · have h' : ¬ ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by tauto
          simp [h, h', (hcsym x y).1, (hcsym x y).2.1, (hcsym x y).2.2]
      · intro x; dsimp [c₁, c₂, c₃]
        have : ¬ ((x = u ∧ x = v) ∨ (x = v ∧ x = u)) := fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
        simp [this, (hcloop x).1, (hcloop x).2.1, (hcloop x).2.2]
      · intro x y; dsimp [c₁, c₂, c₃]
        by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
        · simp only [h, ↓reduceIte]
          have hxy := hcsum x y; dsimp [w'] at hxy; simp only [h, ↓reduceIte] at hxy
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        · simp only [h, ↓reduceIte]
          have hxy := hcsum x y; dsimp [w'] at hxy; simp only [h, ↓reduceIte] at hxy; exact hxy
      · intro x
        have he1 : ∑ y : V, (c₁ x y + c₃ x y) = ∑ y : V, (c₁' x y + c₃' x y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp [c₁, c₃]
          by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
          · simp only [h, ↓reduceIte]; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          · simp [h]
        have he2 : ∑ y : V, (c₂ x y + c₃ x y) = ∑ y : V, (c₂' x y + c₃' x y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp [c₂, c₃]
          by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
          · simp only [h, ↓reduceIte]; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          · simp [h]
        exact ⟨by rw [he1]; exact (hceven x).1, by rw [he2]; exact (hceven x).2⟩
  · -- Case 1b: decrementing `w u v` creates a cut `S` of capacity 1 in `w'`.
    -- Then `u, v` lie on opposite sides of `S`, `w u v = 2`, and no other edge crosses `S`.
    -- Split into the two strictly smaller bridgeless induced multigraphs `w|_S` and `w|_{Sᶜ}`.
    have hexS : ∃ S : Finset V, cutCap w' S = 1 := by
      by_contra! hall
      exact hmb' ⟨hsym', hloop', hall⟩
    obtain ⟨S₀, hS₀⟩ := hexS
    have hsep0 : (u ∈ S₀ ∧ v ∉ S₀) ∨ (v ∈ S₀ ∧ u ∉ S₀) := by
      by_contra hsame
      have heq : cutCap w' S₀ = cutCap w S₀ := by
        unfold cutCap
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
        have hyn : y ∉ S₀ := Finset.mem_compl.mp hy
        have : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hsame (by tauto)
        simp [w', this]
      exact hw.2.2 S₀ (heq ▸ hS₀)
    -- Normalize `S` so that `u ∈ S` and `v ∉ S`
    obtain ⟨S, huS, hvS, hS1⟩ : ∃ S : Finset V, u ∈ S ∧ v ∉ S ∧ cutCap w' S = 1 := by
      rcases hsep0 with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact ⟨S₀, hu, hv, hS₀⟩
      · exact ⟨S₀ᶜ, Finset.mem_compl.mpr hu, by simp [hv], by rw [cutCap_compl w' hsym']; exact hS₀⟩
    have hcross : cutCap w S = 2 ∧ w u v = 2 ∧
        ∀ x ∈ S, ∀ y ∈ Sᶜ, (x ≠ u ∨ y ≠ v) → w x y = 0 := by
      have hvSc : v ∈ Sᶜ := Finset.mem_compl.mpr hvS
      have hdiff : cutCap w S = cutCap w' S + 1 := by
        unfold cutCap
        rw [← Finset.add_sum_erase _ _ huS, ← Finset.add_sum_erase _ (fun x => ∑ y ∈ Sᶜ, w' x y) huS]
        have hrest : ∑ x ∈ S.erase u, ∑ y ∈ Sᶜ, w x y = ∑ x ∈ S.erase u, ∑ y ∈ Sᶜ, w' x y := by
          refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
          have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
          have hxv : x ≠ v := fun h => hvS (h ▸ (Finset.mem_erase.mp hx).2)
          simp [w', hxu, hxv]
        rw [hrest, ← Finset.add_sum_erase _ _ hvSc,
            ← Finset.add_sum_erase _ (fun y => w' u y) hvSc]
        have hrest2 : ∑ y ∈ Sᶜ.erase v, w u y = ∑ y ∈ Sᶜ.erase v, w' u y := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hyv : y ≠ v := (Finset.mem_erase.mp hy).1
          simp [w', hyv, huv]
        rw [hrest2]; simp [w']; omega
      have hcut2 : cutCap w S = 2 := by omega
      have hle : w u v ≤ cutCap w S :=
        (Finset.single_le_sum (f := fun y => w u y) (fun _ _ => Nat.zero_le _) hvSc).trans
          (Finset.single_le_sum (f := fun x => ∑ y ∈ Sᶜ, w x y) (fun _ _ => Nat.zero_le _) huS)
      have hwuv2 : w u v = 2 := by omega
      refine ⟨hcut2, hwuv2, fun x hx y hy hne => ?_⟩
      by_contra hpos
      have hge1 : 1 ≤ w x y := Nat.pos_of_ne_zero hpos
      -- Pair `(x, y)` and `(u, v)` are distinct in `S × Sᶜ`, giving `cutCap w S ≥ 3`
      have hpair : (x, y) ≠ (u, v) := by intro h; cases h; tauto
      have hsum_prod : cutCap w S = ∑ p ∈ S ×ˢ Sᶜ, w p.1 p.2 := by
        unfold cutCap; rw [Finset.sum_product]
      have hmem1 : (u, v) ∈ S ×ˢ Sᶜ := Finset.mem_product.mpr ⟨huS, hvSc⟩
      have hmem2 : (x, y) ∈ (S ×ˢ Sᶜ).erase (u, v) :=
        Finset.mem_erase.mpr ⟨hpair, Finset.mem_product.mpr ⟨hx, hy⟩⟩
      rw [hsum_prod, ← Finset.add_sum_erase _ _ hmem1] at hcut2
      dsimp only at hcut2
      have hge3 : w u v + w x y ≤ w u v + ∑ p ∈ (S ×ˢ Sᶜ).erase (u, v), w p.1 p.2 :=
        Nat.add_le_add_left (Finset.single_le_sum (f := fun p : V × V => w p.1 p.2) (fun _ _ => Nat.zero_le _) hmem2) (w u v)
      omega
    obtain ⟨_, hwuv2, hzero_cross⟩ := hcross
    -- Induced multigraph on `S` (`card < card V`) is bridgeless
    let VS := {x : V // x ∈ S}
    let wS : VS → VS → ℕ := fun x y => w x.val y.val
    have hcardS : Fintype.card VS < Fintype.card V := by
      rw [Fintype.card_coe]
      exact Finset.card_lt_card ⟨Finset.subset_univ S, fun h => hvS (h (Finset.mem_univ v))⟩
    have hwS : MultiBridgeless wS := by
      refine ⟨fun x y => hw.1 x.val y.val, fun x => hw.2.1 x.val, fun T => ?_⟩
      let T' : Finset V := T.image Subtype.val
      have hTsub : T' ⊆ S := by rintro x hx; obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.mp hx; exact hz
      by_cases huT : u ∈ T'
      · -- `S \ T'` avoids `u`, so no edge crosses between `S \ T'` and `Sᶜ`
        have hcut : cutCap wS T = cutCap w (S \ T') := by
          rw [← cutCap_compl wS (fun x y => hw.1 x.val y.val) T]
          unfold cutCap
          have hST : S \ T' = Tᶜ.image Subtype.val := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_compl, T']
            constructor
            · rintro ⟨hxS, hxn⟩; exact ⟨⟨x, hxS⟩, fun hm => hxn ⟨⟨x, hxS⟩, hm, rfl⟩, rfl⟩
            · rintro ⟨⟨z, hz⟩, hzm, rfl⟩; exact ⟨hz, fun ⟨⟨a, ha⟩, ham, haz⟩ => hzm ((Subtype.ext haz) ▸ ham)⟩
          have hsplit : (Tᶜ.image Subtype.val)ᶜ = T' ∪ Sᶜ := by
            rw [← hST]; ext y; simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union]
            by_cases hy : y ∈ S <;> by_cases hy' : y ∈ T' <;> simp [hy, hy']
          rw [hST, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxu : x.val ≠ u := fun h => by
            have : x ∈ T := by
              obtain ⟨⟨a, ha⟩, ham, hau⟩ := Finset.mem_image.mp huT
              exact (Subtype.ext (h.trans hau.symm)) ▸ ham
            exact (Finset.mem_compl.mp hx) this
          have hdisj : Disjoint T' Sᶜ :=
            Finset.disjoint_left.mpr fun y hy hc => (Finset.mem_compl.mp hc) (hTsub hy)
          rw [compl_compl, hsplit, Finset.sum_union hdisj]
          have h0 : ∑ y ∈ Sᶜ, w x.val y = 0 := Finset.sum_eq_zero fun y hy => hzero_cross x.val x.property y hy (Or.inl hxu)
          rw [h0, add_zero, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        rw [hcut]; exact hw.2.2 (S \ T')
      · -- `T'` avoids `u`, so no edge crosses between `T'` and `Sᶜ`
        have hcut : cutCap wS T = cutCap w T' := by
          unfold cutCap
          rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxu : x.val ≠ u := fun h => huT (Finset.mem_image.mpr ⟨x, hx, h⟩)
          have hsplit : T'ᶜ = (Tᶜ.image Subtype.val) ∪ Sᶜ := by
            ext y; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_image, T']
            by_cases hy : y ∈ S
            · simp only [hy, not_true_eq_false, or_false]
              constructor
              · intro h; exact ⟨⟨y, hy⟩, fun hm => h ⟨⟨y, hy⟩, hm, rfl⟩, rfl⟩
              · rintro ⟨⟨z, hz⟩, hzm, rfl⟩ ⟨⟨a, ha⟩, ham, haz⟩; exact hzm ((Subtype.ext haz) ▸ ham)
            · simp only [hy, not_false_eq_true, or_true, iff_true]
              rintro ⟨⟨a, ha⟩, _, rfl⟩; exact hy ha
          have hdisj : Disjoint (Tᶜ.image Subtype.val) Sᶜ :=
            Finset.disjoint_left.mpr fun y hy hc => by
              obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.mp hy
              exact (Finset.mem_compl.mp hc) hz
          rw [hsplit, Finset.sum_union hdisj]
          have h0 : ∑ y ∈ Sᶜ, w x.val y = 0 := Finset.sum_eq_zero fun y hy => hzero_cross x.val x.property y hy (Or.inl hxu)
          rw [h0, add_zero, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        rw [hcut]; exact hw.2.2 T'
    -- Induced multigraph on `Sᶜ` (`card < card V`) is bridgeless (symmetric argument)
    let VSc := {x : V // x ∈ Sᶜ}
    let wSc : VSc → VSc → ℕ := fun x y => w x.val y.val
    have hcardSc : Fintype.card VSc < Fintype.card V := by
      rw [Fintype.card_coe]
      exact Finset.card_lt_card ⟨Finset.subset_univ Sᶜ, fun h => by simpa [huS] using h (Finset.mem_univ u)⟩
    have hwSc : MultiBridgeless wSc := by
      refine ⟨fun x y => hw.1 x.val y.val, fun x => hw.2.1 x.val, fun T => ?_⟩
      let T' : Finset V := T.image Subtype.val
      have hTsub : T' ⊆ Sᶜ := by rintro x hx; obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.mp hx; exact hz
      by_cases hvT : v ∈ T'
      · have hcut : cutCap wSc T = cutCap w (Sᶜ \ T') := by
          rw [← cutCap_compl wSc (fun x y => hw.1 x.val y.val) T]
          unfold cutCap
          have hST : Sᶜ \ T' = Tᶜ.image Subtype.val := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_compl, T']
            constructor
            · rintro ⟨hxS, hxn⟩; exact ⟨⟨x, Finset.mem_compl.mpr hxS⟩, fun hm => hxn ⟨⟨x, Finset.mem_compl.mpr hxS⟩, hm, rfl⟩, rfl⟩
            · rintro ⟨⟨z, hz⟩, hzm, rfl⟩; exact ⟨Finset.mem_compl.mp hz, fun ⟨⟨a, ha⟩, ham, haz⟩ => hzm ((Subtype.ext haz) ▸ ham)⟩
          have hsplit : (Tᶜ.image Subtype.val)ᶜ = T' ∪ S := by
            rw [← hST]; ext y; simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union]
            by_cases hy : y ∈ S <;> by_cases hy' : y ∈ T' <;> simp [hy, hy']
          rw [hST, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxv : x.val ≠ v := fun h => by
            have : x ∈ T := by
              obtain ⟨⟨a, ha⟩, ham, hav⟩ := Finset.mem_image.mp hvT
              exact (Subtype.ext (h.trans hav.symm)) ▸ ham
            exact (Finset.mem_compl.mp hx) this
          have hdisj : Disjoint T' S := Finset.disjoint_left.mpr fun y hy => Finset.mem_compl.mp (hTsub hy)
          rw [compl_compl, hsplit, Finset.sum_union hdisj]
          have h0 : ∑ y ∈ S, w x.val y = 0 := Finset.sum_eq_zero fun y hy => by
            rw [hw.1]; exact hzero_cross y hy x.val x.property (Or.inr hxv)
          rw [h0, add_zero, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        rw [hcut]; exact hw.2.2 (Sᶜ \ T')
      · have hcut : cutCap wSc T = cutCap w T' := by
          unfold cutCap
          rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxv : x.val ≠ v := fun h => hvT (Finset.mem_image.mpr ⟨x, hx, h⟩)
          have hsplit : T'ᶜ = (Tᶜ.image Subtype.val) ∪ S := by
            ext y; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_image, T']
            by_cases hy : y ∈ S
            · simp only [hy, or_true, iff_true]
              rintro ⟨⟨a, ha⟩, _, rfl⟩; exact (Finset.mem_compl.mp ha) hy
            · simp only [hy, or_false]
              constructor
              · intro h; exact ⟨⟨y, Finset.mem_compl.mpr hy⟩, fun hm => h ⟨⟨y, Finset.mem_compl.mpr hy⟩, hm, rfl⟩, rfl⟩
              · rintro ⟨⟨z, hz⟩, hzm, rfl⟩ ⟨⟨a, ha⟩, ham, haz⟩; exact hzm ((Subtype.ext haz) ▸ ham)
          have hdisj : Disjoint (Tᶜ.image Subtype.val) S :=
            Finset.disjoint_left.mpr fun y hy => by
              obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.mp hy
              exact Finset.mem_compl.mp hz
          rw [hsplit, Finset.sum_union hdisj]
          have h0 : ∑ y ∈ S, w x.val y = 0 := Finset.sum_eq_zero fun y hy => by
            rw [hw.1]; exact hzero_cross y hy x.val x.property (Or.inr hxv)
          rw [h0, add_zero, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        rw [hcut]; exact hw.2.2 T'
    obtain ⟨a₁, a₂, a₃, hasym, haloop, hasum, haeven⟩ := ih_vert wS hcardS hwS
    obtain ⟨b₁, b₂, b₃, hbsym, hbloop, hbsum, hbeven⟩ := ih_vert wSc hcardSc hwSc
    let glue (fa : VS → VS → ℕ) (fb : VSc → VSc → ℕ) (add2 : Bool) (x y : V) : ℕ :=
      if hx : x ∈ S then
        if hy : y ∈ S then fa ⟨x, hx⟩ ⟨y, hy⟩
        else if add2 ∧ x = u ∧ y = v then 2 else 0
      else
        if hy : y ∈ S then (if add2 ∧ x = v ∧ y = u then 2 else 0)
        else fb ⟨x, Finset.mem_compl.mpr hx⟩ ⟨y, Finset.mem_compl.mpr hy⟩
    refine ⟨glue a₁ b₁ true, glue a₂ b₂ false, glue a₃ b₃ false, ?_, ?_, ?_, ?_⟩
    · intro x y; dsimp [glue]
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy, hasym, hbsym, and_comm]
    · intro x; dsimp [glue]; by_cases hx : x ∈ S <;> simp [hx, haloop, hbloop]
    · intro x y; dsimp [glue]
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · simp [hx, hy, hasum, wS]
      · simp only [hx, hy, ↓reduceDIte, true_and, add_zero]
        by_cases hxy : x = u ∧ y = v
        · rcases hxy with ⟨rfl, rfl⟩; simp [hwuv2]
        · simp only [hxy, ↓reduceIte]
          exact (hzero_cross x hx y (Finset.mem_compl.mpr hy) (by tauto)).symm
      · simp only [hx, hy, ↓reduceDIte, true_and, add_zero]
        by_cases hxy : x = v ∧ y = u
        · rcases hxy with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; rw [hw.1]; exact hwuv2.symm
        · simp only [hxy, ↓reduceIte]
          rw [hw.1]; exact (hzero_cross y hy x (Finset.mem_compl.mpr hx) (by tauto)).symm
      · simp [hx, hy, hbsum, wSc]
    · intro x
      by_cases hx : x ∈ S
      · have hsumS : ∀ (fa : VS → VS → ℕ) (fb : VSc → VSc → ℕ) (add2 : Bool),
            ∑ y : V, glue fa fb add2 x y =
              (∑ y : VS, fa ⟨x, hx⟩ y) + if add2 ∧ x = u then 2 else 0 := by
          intro fa fb add2
          rw [← Finset.sum_add_sum_compl S (fun y => glue fa fb add2 x y)]
          have h1 : ∑ y ∈ S, glue fa fb add2 x y = ∑ y : VS, fa ⟨x, hx⟩ y := by
            refine Finset.sum_bij (fun y hy => ⟨y, hy⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h) (fun y _ => ⟨y.val, y.property, rfl⟩)
              (fun y hy => by simp [glue, hx, hy])
          have h2 : ∑ y ∈ Sᶜ, glue fa fb add2 x y = if add2 ∧ x = u then 2 else 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_compl.mpr hvS)]
            have hz : ∑ y ∈ Sᶜ.erase v, glue fa fb add2 x y = 0 := Finset.sum_eq_zero fun y hy => by
              have hyv : y ≠ v := (Finset.mem_erase.mp hy).1
              have hyn : y ∉ S := Finset.mem_compl.mp (Finset.mem_erase.mp hy).2
              simp [glue, hx, hyn, hyv]
            rw [hz, add_zero]; simp [glue, hx, hvS]
          rw [h1, h2]
        simp only [Finset.sum_add_distrib, hsumS, true_and,
          Bool.false_eq_true, false_and, ↓reduceIte, add_zero]
        have hev1 : Even (∑ y : VS, a₁ ⟨x, hx⟩ y + ∑ y : VS, a₃ ⟨x, hx⟩ y) := by
          simpa [Finset.sum_add_distrib] using (haeven ⟨x, hx⟩).1
        refine ⟨?_, by simpa [Finset.sum_add_distrib] using (haeven ⟨x, hx⟩).2⟩
        split_ifs
        · rw [add_right_comm]; exact hev1.add even_two
        · simpa using hev1
      · have hsumSc : ∀ (fa : VS → VS → ℕ) (fb : VSc → VSc → ℕ) (add2 : Bool),
            ∑ y : V, glue fa fb add2 x y =
              (∑ y : VSc, fb ⟨x, Finset.mem_compl.mpr hx⟩ y) + if add2 ∧ x = v then 2 else 0 := by
          intro fa fb add2
          rw [← Finset.sum_add_sum_compl S (fun y => glue fa fb add2 x y), add_comm]
          have h1 : ∑ y ∈ Sᶜ, glue fa fb add2 x y = ∑ y : VSc, fb ⟨x, Finset.mem_compl.mpr hx⟩ y := by
            refine Finset.sum_bij (fun y hy => ⟨y, hy⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h) (fun y _ => ⟨y.val, y.property, rfl⟩)
              (fun y hy => by simp [glue, hx, Finset.mem_compl.mp hy])
          have h2 : ∑ y ∈ S, glue fa fb add2 x y = if add2 ∧ x = v then 2 else 0 := by
            rw [← Finset.add_sum_erase _ _ huS]
            have hz : ∑ y ∈ S.erase u, glue fa fb add2 x y = 0 := Finset.sum_eq_zero fun y hy => by
              have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
              have hyS : y ∈ S := (Finset.mem_erase.mp hy).2
              simp [glue, hx, hyS, hyu]
            rw [hz, add_zero]; simp [glue, hx, huS]
          rw [h1, h2]
        simp only [Finset.sum_add_distrib, hsumSc, true_and,
          Bool.false_eq_true, false_and, ↓reduceIte, add_zero]
        have hev1 : Even (∑ y : VSc, b₁ ⟨x, Finset.mem_compl.mpr hx⟩ y + ∑ y : VSc, b₃ ⟨x, Finset.mem_compl.mpr hx⟩ y) := by
          simpa [Finset.sum_add_distrib] using (hbeven ⟨x, Finset.mem_compl.mpr hx⟩).1
        refine ⟨?_, by simpa [Finset.sum_add_distrib] using (hbeven ⟨x, Finset.mem_compl.mpr hx⟩).2⟩
        split_ifs
        · rw [add_right_comm]; exact hev1.add even_two
        · simpa using hev1

private lemma deg2_suppress_lift {V : Type} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (hw : MultiBridgeless w)
    (v a b : V) (hab : a ≠ b) (hva_ne : v ≠ a) (hvb_ne : v ≠ b)
    (hva : w v a = 1) (hvb : w v b = 1) (hrest : ∀ x, x ≠ a → x ≠ b → w v x = 0)
    (ih : ∀ {W : Type} [Fintype W] [DecidableEq W] (w' : W → W → ℕ),
      Fintype.card W < Fintype.card V → MultiBridgeless w' → HasZ2xZ2Flow w') :
    HasZ2xZ2Flow w := by
  let V' := {x : V // x ≠ v}
  let a' : V' := ⟨a, hva_ne.symm⟩
  let b' : V' := ⟨b, hvb_ne.symm⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  let w' : V' → V' → ℕ := fun x y =>
    w x.val y.val + if (x = a' ∧ y = b') ∨ (x = b' ∧ y = a') then 1 else 0
  have hcard : Fintype.card V' < Fintype.card V := by
    rw [Fintype.card_subtype]
    exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => by
      have := h (Finset.mem_univ v); simp at this⟩
  have hw' : MultiBridgeless w' := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y; dsimp [w']
      by_cases h : (x = a' ∧ y = b') ∨ (x = b' ∧ y = a')
      · have h' : (y = a' ∧ x = b') ∨ (y = b' ∧ x = a') := by tauto
        simp [h, h', hw.1]
      · have h' : ¬ ((y = a' ∧ x = b') ∨ (y = b' ∧ x = a')) := by tauto
        simp [h, h', hw.1]
    · intro x; dsimp [w']
      have : ¬ ((x = a' ∧ x = b') ∨ (x = b' ∧ x = a')) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hab' (h1.symm.trans h2)
        · exact hab' (h2.symm.trans h1)
      simp [this, hw.2.1]
    · intro S'
      -- Put `v` on the same side as `a'`; then `cutCap w' S' = cutCap w S`!
      let S : Finset V := (S'.image Subtype.val) ∪ (if a' ∈ S' then {v} else ∅)
      have hcut : cutCap w' S' = cutCap w S := by
        -- Every pair in `S' × S'ᶜ` contributes `w x y`, plus `+1` iff `a', b'` are separated;
        -- in `w`, `v` sits with `a'`, so `v - a` never crosses while `v - b` crosses iff `a', b'` are separated!
        have hS_iff : ∀ x : V', x.val ∈ S ↔ x ∈ S' := by
          intro x; simp only [S, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro (⟨y, hy, hyx⟩ | hv)
            · exact (Subtype.ext hyx) ▸ hy
            · split_ifs at hv
              · exact absurd (Finset.mem_singleton.mp hv) x.property
              · simp at hv
          · intro hx; exact Or.inl ⟨x, hx, rfl⟩
        have hvS_iff : v ∈ S ↔ a' ∈ S' := by
          simp only [S, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro (⟨y, _, hyv⟩ | h)
            · exact absurd hyv y.property
            · split_ifs at h with ha
              · exact ha
              · simp at h
          · intro ha; exact Or.inr (by simp [ha])
        unfold cutCap
        by_cases ha : a' ∈ S'
        · have hvS : v ∈ S := hvS_iff.mpr ha
          rw [← Finset.add_sum_erase _ _ hvS]
          have hS_er : S.erase v = S'.image Subtype.val := by
            ext y; simp only [Finset.mem_erase, Finset.mem_image]
            constructor
            · rintro ⟨hyv, hyS⟩; exact ⟨⟨y, hyv⟩, (hS_iff ⟨y, hyv⟩).mp hyS, rfl⟩
            · rintro ⟨x, hx, rfl⟩; exact ⟨x.property, (hS_iff x).mpr hx⟩
          have hSc : Sᶜ = S'ᶜ.image Subtype.val := by
            ext y; simp only [Finset.mem_compl, Finset.mem_image]
            constructor
            · intro hyn
              have hyv : y ≠ v := fun h => hyn (h ▸ hvS)
              exact ⟨⟨y, hyv⟩, fun hm => hyn ((hS_iff ⟨y, hyv⟩).mpr hm), rfl⟩
            · rintro ⟨x, hx, rfl⟩ hmem; exact hx ((hS_iff x).mp hmem)
          rw [hS_er, hSc, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
          simp_rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
          have hv_contrib : ∑ y ∈ S'ᶜ, w v y.val = if b' ∈ S'ᶜ then 1 else 0 := by
            by_cases hb : b' ∈ S'ᶜ
            · rw [if_pos hb, ← Finset.add_sum_erase _ _ hb]
              have hz : ∑ y ∈ S'ᶜ.erase b', w v y.val = 0 := Finset.sum_eq_zero fun y hy => by
                have hyb : y.val ≠ b := fun h => (Finset.mem_erase.mp hy).1 (show y = b' from Subtype.ext h)
                have hya : y.val ≠ a := fun h => (Finset.mem_compl.mp (Finset.mem_erase.mp hy).2) ((show y = a' from Subtype.ext h) ▸ ha)
                exact hrest y.val hya hyb
              rw [hz, add_zero]; exact hvb
            · rw [if_neg hb]
              exact Finset.sum_eq_zero fun y hy => by
                have hyb : y.val ≠ b := fun h => hb ((show y = b' from Subtype.ext h) ▸ hy)
                have hya : y.val ≠ a := fun h => (Finset.mem_compl.mp hy) ((show y = a' from Subtype.ext h) ▸ ha)
                exact hrest y.val hya hyb
          have hplus : ∑ x ∈ S', ∑ y ∈ S'ᶜ,
              (if (x = a' ∧ y = b') ∨ (x = b' ∧ y = a') then 1 else 0) =
              if b' ∈ S'ᶜ then 1 else 0 := by
            rw [← Finset.add_sum_erase _ _ ha]
            have hz1 : ∑ x ∈ S'.erase a', ∑ y ∈ S'ᶜ,
                (if (x = a' ∧ y = b') ∨ (x = b' ∧ y = a') then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by
                have hxa : x ≠ a' := (Finset.mem_erase.mp hx).1
                have hya : y ≠ a' := fun h => (Finset.mem_compl.mp hy) (h ▸ ha)
                simp [hxa, hya]
            rw [hz1, add_zero]
            by_cases hb : b' ∈ S'ᶜ
            · rw [if_pos hb, ← Finset.add_sum_erase _ _ hb]
              have hz2 : ∑ y ∈ S'ᶜ.erase b', (if (a' = a' ∧ y = b') ∨ (a' = b' ∧ y = a') then 1 else 0) = 0 :=
                Finset.sum_eq_zero fun y hy => by simp [(Finset.mem_erase.mp hy).1, hab']
              rw [hz2, add_zero]; simp
            · rw [if_neg hb]
              exact Finset.sum_eq_zero fun y hy => by
                have hyb : y ≠ b' := fun h => hb (h ▸ hy)
                simp [hyb, hab']
          simp_rw [w', Finset.sum_add_distrib]
          rw [hplus, hv_contrib, add_comm]
        · have hvS : v ∉ S := fun h => ha (hvS_iff.mp h)
          have hS_eq : S = S'.image Subtype.val := by
            ext y; simp only [S, ha, ↓reduceIte, Finset.union_empty, Finset.mem_image]
          have hSc : Sᶜ = insert v (S'ᶜ.image Subtype.val) := by
            ext y; by_cases hyv : y = v
            · subst hyv; simp [hvS]
            · simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_image, hyv, false_or, hS_eq]
              constructor
              · intro h; exact ⟨⟨y, hyv⟩, fun hm => h ⟨⟨y, hyv⟩, hm, rfl⟩, rfl⟩
              · rintro ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩; exact hx ((Subtype.ext hzx) ▸ hz)
          rw [hSc, hS_eq, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
          have hsum_v : ∑ x ∈ S', ∑ y ∈ insert v (S'ᶜ.image Subtype.val), w x.val y =
              (∑ x ∈ S', w x.val v) + ∑ x ∈ S', ∑ y ∈ S'ᶜ, w x.val y.val := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
          rw [hsum_v]
          have hv_contrib : ∑ x ∈ S', w x.val v = if b' ∈ S' then 1 else 0 := by
            by_cases hb : b' ∈ S'
            · rw [if_pos hb, ← Finset.add_sum_erase _ _ hb]
              have hz : ∑ x ∈ S'.erase b', w x.val v = 0 := Finset.sum_eq_zero fun x hx => by
                have hxb : x.val ≠ b := fun h => (Finset.mem_erase.mp hx).1 (show x = b' from Subtype.ext h)
                have hxa : x.val ≠ a := fun h => ha ((show x = a' from Subtype.ext h) ▸ (Finset.mem_erase.mp hx).2)
                rw [hw.1]; exact hrest x.val hxa hxb
              rw [hz, add_zero, hw.1]; exact hvb
            · rw [if_neg hb]
              exact Finset.sum_eq_zero fun x hx => by
                have hxb : x.val ≠ b := fun h => hb ((show x = b' from Subtype.ext h) ▸ hx)
                have hxa : x.val ≠ a := fun h => ha ((show x = a' from Subtype.ext h) ▸ hx)
                rw [hw.1]; exact hrest x.val hxa hxb
          have haSc : a' ∈ S'ᶜ := Finset.mem_compl.mpr ha
          have hplus : ∑ x ∈ S', ∑ y ∈ S'ᶜ,
              (if (x = a' ∧ y = b') ∨ (x = b' ∧ y = a') then 1 else 0) =
              if b' ∈ S' then 1 else 0 := by
            by_cases hb : b' ∈ S'
            · rw [if_pos hb, ← Finset.add_sum_erase _ _ hb]
              have hz1 : ∑ x ∈ S'.erase b', ∑ y ∈ S'ᶜ,
                  (if (x = a' ∧ y = b') ∨ (x = b' ∧ y = a') then 1 else 0) = 0 :=
                Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by
                  have hxb : x ≠ b' := (Finset.mem_erase.mp hx).1
                  have hxa : x ≠ a' := fun h => ha (h ▸ (Finset.mem_erase.mp hx).2)
                  simp [hxa, hxb]
              rw [hz1, add_zero, ← Finset.add_sum_erase _ _ haSc]
              have hz2 : ∑ y ∈ S'ᶜ.erase a', (if (b' = a' ∧ y = b') ∨ (b' = b' ∧ y = a') then 1 else 0) = 0 :=
                Finset.sum_eq_zero fun y hy => by simp [(Finset.mem_erase.mp hy).1, hab'.symm]
              rw [hz2, add_zero]; simp
            · rw [if_neg hb]
              exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => by
                have hxb : x ≠ b' := fun h => hb (h ▸ hx)
                have hxa : x ≠ a' := fun h => ha (h ▸ hx)
                simp [hxa, hxb]
          simp_rw [w', Finset.sum_add_distrib]
          rw [hplus, hv_contrib, add_comm]
      rw [hcut]; exact hw.2.2 S
  obtain ⟨c₁', c₂', c₃', hcsym, hcloop, hcsum, hceven⟩ := ih w' hcard hw'
  have hpos : 1 ≤ c₁' a' b' + c₂' a' b' + c₃' a' b' := by
    rw [hcsum a' b']; simp [w']
  -- Pick a color with ≥ 1 copy on `(a', b')` and move 1 copy onto `(v, a)` and `(v, b)`
  obtain ⟨pick, hpick⟩ : ∃ pick : Fin 3, match pick with
      | 0 => 1 ≤ c₁' a' b' ∧ 1 ≤ c₁' b' a'
      | 1 => 1 ≤ c₂' a' b' ∧ 1 ≤ c₂' b' a'
      | 2 => 1 ≤ c₃' a' b' ∧ 1 ≤ c₃' b' a' := by
    by_cases h1 : 1 ≤ c₁' a' b'
    · exact ⟨0, h1, by rw [(hcsym b' a').1]; exact h1⟩
    · by_cases h2 : 1 ≤ c₂' a' b'
      · exact ⟨1, h2, by rw [(hcsym b' a').2.1]; exact h2⟩
      · have h3 : 1 ≤ c₃' a' b' := by omega
        exact ⟨2, h3, by rw [(hcsym b' a').2.2]; exact h3⟩
  let liftC (idx : Fin 3) (c' : V' → V' → ℕ) (x y : V) : ℕ :=
    if hx : x = v then
      if pick = idx ∧ (y = a ∨ y = b) then 1 else 0
    else if hy : y = v then
      if pick = idx ∧ (x = a ∨ x = b) then 1 else 0
    else
      c' ⟨x, hx⟩ ⟨y, hy⟩ -
        if pick = idx ∧ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) then 1 else 0
  refine ⟨liftC 0 c₁', liftC 1 c₂', liftC 2 c₃', ?_, ?_, ?_, ?_⟩
  · intro x y; dsimp [liftC]
    by_cases hx : x = v <;> by_cases hy : y = v
    · subst hx; subst hy; simp [hva_ne, hvb_ne]
    · subst hx; simp [hy]
    · subst hy; simp [hx]
    · simp only [hx, hy, ↓reduceDIte]
      have h1 : ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ↔ ((y = a ∧ x = b) ∨ (y = b ∧ x = a)) := by tauto
      simp only [h1, (hcsym ⟨x, hx⟩ ⟨y, hy⟩).1, (hcsym ⟨x, hx⟩ ⟨y, hy⟩).2.1, (hcsym ⟨x, hx⟩ ⟨y, hy⟩).2.2, and_self]
  · intro x; dsimp [liftC]
    by_cases hx : x = v
    · subst hx; simp [hva_ne, hvb_ne]
    · simp only [hx, ↓reduceDIte]
      have : ¬ ((x = a ∧ x = b) ∨ (x = b ∧ x = a)) := fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hab rfl
      simp [this, (hcloop ⟨x, hx⟩).1, (hcloop ⟨x, hx⟩).2.1, (hcloop ⟨x, hx⟩).2.2]
  · intro x y; dsimp [liftC]
    by_cases hx : x = v
    · subst hx
      by_cases hya : y = a
      · subst hya; fin_cases pick <;> simp [hva]
      · by_cases hyb : y = b
        · subst hyb; fin_cases pick <;> simp [hvb]
        · simp [hya, hyb, hrest y hya hyb]
    · by_cases hy : y = v
      · subst hy
        by_cases hxa : x = a
        · subst hxa; rw [hw.1]; fin_cases pick <;> simp [hx, hva]
        · by_cases hxb : x = b
          · subst hxb; rw [hw.1]; fin_cases pick <;> simp [hx, hvb]
          · rw [hw.1]; simp [hx, hxa, hxb, hrest x hxa hxb]
      · simp only [hx, hy, ↓reduceDIte]
        by_cases hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
        · have hxy' : (⟨x, hx⟩ = a' ∧ ⟨y, hy⟩ = b') ∨ (⟨x, hx⟩ = b' ∧ ⟨y, hy⟩ = a') := by
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          have hs := hcsum ⟨x, hx⟩ ⟨y, hy⟩
          dsimp [w'] at hs; simp only [hxy', ↓reduceIte] at hs
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have ha' : (⟨x, hx⟩ : V') = a' := rfl
            have hb' : (⟨y, hy⟩ : V') = b' := rfl
            rw [ha', hb'] at hs ⊢
            fin_cases pick <;> simp at hpick ⊢ <;> omega
          · have ha' : (⟨x, hx⟩ : V') = b' := rfl
            have hb' : (⟨y, hy⟩ : V') = a' := rfl
            rw [ha', hb'] at hs ⊢
            fin_cases pick <;> simp at hpick ⊢ <;> omega
        · have hxy' : ¬ ((⟨x, hx⟩ = a' ∧ ⟨y, hy⟩ = b') ∨ (⟨x, hx⟩ = b' ∧ ⟨y, hy⟩ = a')) := by
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hxy (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
            · exact hxy (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
          have hs := hcsum ⟨x, hx⟩ ⟨y, hy⟩
          dsimp [w'] at hs; simp only [hxy', ↓reduceIte, add_zero] at hs
          simp [hxy, hs]
  · intro x
    -- Degree in each color `idx` is unchanged at every `x ≠ v` (loses 1 on `(a,b)`, gains 1 on `(x,v)`),
    -- and equals `2` (or `0`) at `x = v`!
    have hdeg_eq : ∀ (idx : Fin 3) (c' : V' → V' → ℕ),
        (pick = idx → 1 ≤ c' a' b' ∧ 1 ≤ c' b' a') →
        ∀ x : V, (if hx : x = v then (if pick = idx then 2 else 0)
                  else ∑ y : V', c' ⟨x, hx⟩ y) = ∑ y : V, liftC idx c' x y := by
      intro idx c' hpc x
      by_cases hx : x = v
      · subst hx; simp only [↓reduceDIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
        have hz : ∑ y ∈ (Finset.univ.erase a).erase b, liftC idx c' x y = 0 :=
          Finset.sum_eq_zero fun y hy => by
            have hyb : y ≠ b := (Finset.mem_erase.mp hy).1
            have hya : y ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
            simp [liftC, hya, hyb]
        rw [hz, add_zero]; simp [liftC]; split_ifs <;> omega
      · simp only [hx, ↓reduceDIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        have hbij : ∑ y ∈ Finset.univ.erase v, liftC idx c' x y =
            ∑ y : V', (c' ⟨x, hx⟩ y -
              if pick = idx ∧ ((x = a ∧ y.val = b) ∨ (x = b ∧ y.val = a)) then 1 else 0) :=
          Finset.sum_bij (fun y hy => ⟨y, (Finset.mem_erase.mp hy).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun y _ => ⟨y.val, Finset.mem_erase.mpr ⟨y.property, Finset.mem_univ _⟩, rfl⟩)
            (fun y hy => by simp [liftC, hx, (Finset.mem_erase.mp hy).1])
        rw [hbij]
        by_cases hp : pick = idx
        · obtain ⟨h1, h2⟩ := hpc hp
          by_cases hxa : x = a
          · subst hxa
            have hlv : liftC idx c' x v = 1 := by simp [liftC, hx, hp]
            rw [hlv, ← Finset.add_sum_erase _ (fun y => c' ⟨x, hx⟩ y) (Finset.mem_univ b'),
                ← Finset.add_sum_erase _ (fun y => c' ⟨x, hx⟩ y - if pick = idx ∧ ((x = x ∧ y.val = b) ∨ (x = b ∧ y.val = x)) then 1 else 0) (Finset.mem_univ b')]
            have hr : ∑ y ∈ Finset.univ.erase b',
                (c' ⟨x, hx⟩ y - if pick = idx ∧ ((x = x ∧ y.val = b) ∨ (x = b ∧ y.val = x)) then 1 else 0) =
                ∑ y ∈ Finset.univ.erase b', c' ⟨x, hx⟩ y := by
              refine Finset.sum_congr rfl fun y hy => ?_
              have hyb : y.val ≠ b := fun h => (Finset.mem_erase.mp hy).1 (show y = b' from Subtype.ext h)
              simp [hyb, hab]
            have hsub_b : c' ⟨x, hx⟩ b' -
                (if pick = idx ∧ ((x = x ∧ b'.val = b) ∨ (x = b ∧ b'.val = x)) then 1 else 0) =
                c' ⟨x, hx⟩ b' - 1 := by simp [hp, b']
            have hge1 : 1 ≤ c' ⟨x, hx⟩ b' := by convert h1
            rw [hr, hsub_b]; omega
          · by_cases hxb : x = b
            · subst hxb
              have hlv : liftC idx c' x v = 1 := by simp [liftC, hx, hp]
              rw [hlv, ← Finset.add_sum_erase _ (fun y => c' ⟨x, hx⟩ y) (Finset.mem_univ a'),
                  ← Finset.add_sum_erase _ (fun y => c' ⟨x, hx⟩ y - if pick = idx ∧ ((x = a ∧ y.val = x) ∨ (x = x ∧ y.val = a)) then 1 else 0) (Finset.mem_univ a')]
              have hr : ∑ y ∈ Finset.univ.erase a',
                  (c' ⟨x, hx⟩ y - if pick = idx ∧ ((x = a ∧ y.val = x) ∨ (x = x ∧ y.val = a)) then 1 else 0) =
                  ∑ y ∈ Finset.univ.erase a', c' ⟨x, hx⟩ y := by
                refine Finset.sum_congr rfl fun y hy => ?_
                have hya : y.val ≠ a := fun h => (Finset.mem_erase.mp hy).1 (show y = a' from Subtype.ext h)
                simp [hya, hab.symm]
              have hsub_a : c' ⟨x, hx⟩ a' -
                  (if pick = idx ∧ ((x = a ∧ a'.val = x) ∨ (x = x ∧ a'.val = a)) then 1 else 0) =
                  c' ⟨x, hx⟩ a' - 1 := by simp [hp, a']
              have hge1 : 1 ≤ c' ⟨x, hx⟩ a' := by convert h2
              rw [hr, hsub_a]; omega
            · have hlv : liftC idx c' x v = 0 := by simp [liftC, hx, hxa, hxb]
              rw [hlv, zero_add]
              refine Finset.sum_congr rfl fun y _ => by simp [hxa, hxb]
        · have hlv : liftC idx c' x v = 0 := by simp [liftC, hx, hp]
          rw [hlv, zero_add]
          refine Finset.sum_congr rfl fun y _ => by simp [hp]
    have hd0 := hdeg_eq 0 c₁' (fun h => by rw [h] at hpick; exact hpick) x
    have hd1 := hdeg_eq 1 c₂' (fun h => by rw [h] at hpick; exact hpick) x
    have hd2 := hdeg_eq 2 c₃' (fun h => by rw [h] at hpick; exact hpick) x
    simp only [Finset.sum_add_distrib]
    rw [← hd0, ← hd1, ← hd2]
    by_cases hx : x = v
    · simp only [hx, ↓reduceDIte]
      constructor <;> (split_ifs <;> simp [Nat.even_iff])
    · simp only [hx, ↓reduceDIte]
      simpa only [Finset.sum_add_distrib] using hceven ⟨x, hx⟩

/-! ### Section 3: Triangle contraction lifting (`|V| ↦ |V| - 2`) -/

private def bxor (a b : Bool × Bool) : Bool × Bool := (xor a.1 b.1, xor a.2 b.2)

private lemma triangle_color_completion (b₀ b₁ b₂ : Bool × Bool)
    (hsum : bxor (bxor b₀ b₁) b₂ = (false, false)) :
    ∃ x₀₁ x₁₂ x₂₀ : Bool × Bool,
      x₀₁ ≠ (false, false) ∧ x₁₂ ≠ (false, false) ∧ x₂₀ ≠ (false, false) ∧
      bxor x₂₀ x₀₁ = b₀ ∧ bxor x₀₁ x₁₂ = b₁ ∧ bxor x₁₂ x₂₀ = b₂ := by
  let x : Bool × Bool :=
    if (true, false) ≠ b₀ ∧ (true, false) ≠ b₁ then (true, false)
    else if (false, true) ≠ b₀ ∧ (false, true) ≠ b₁ then (false, true)
    else (true, true)
  refine ⟨x, bxor x b₁, bxor x b₀, ?_⟩
  rcases b₀ with ⟨a₀, c₀⟩; rcases b₁ with ⟨a₁, c₁⟩; rcases b₂ with ⟨a₂, c₂⟩
  cases a₀ <;> cases c₀ <;> cases a₁ <;> cases c₁ <;> cases a₂ <;> cases c₂ <;>
    simp [x, bxor] at hsum ⊢

private lemma triangle_contraction_lift {V : Type} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (hw : MultiBridgeless w)
    (v₀ v₁ v₂ : V) (h01 : v₀ ≠ v₁) (h12 : v₁ ≠ v₂) (h20 : v₂ ≠ v₀)
    (he01 : w v₀ v₁ = 1) (he12 : w v₁ v₂ = 1) (he20 : w v₂ v₀ = 1)
    (ih : ∀ {W : Type} [Fintype W] [DecidableEq W] (w' : W → W → ℕ),
      Fintype.card W < Fintype.card V → MultiBridgeless w' → HasZ2xZ2Flow w') :
    HasZ2xZ2Flow w := by
  let V' := {x : V // x ≠ v₁ ∧ x ≠ v₂}
  let v0' : V' := ⟨v₀, h01, h20.symm⟩
  let w' : V' → V' → ℕ := fun x y =>
    if x = y then 0
    else if x = v0' then w v₀ y.val + w v₁ y.val + w v₂ y.val
    else if y = v0' then w x.val v₀ + w x.val v₁ + w x.val v₂
    else w x.val y.val
  have hcard : Fintype.card V' < Fintype.card V := by
    have hsub : (Finset.univ.filter (fun x : V => x ≠ v₁ ∧ x ≠ v₂)).card < Finset.univ.card :=
      Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => by
        have := h (Finset.mem_univ v₁); simp at this⟩
    simpa [V', Fintype.card_subtype] using hsub
  have hw' : MultiBridgeless w' := by
    refine ⟨?_, fun x => by simp [w'], ?_⟩
    · intro x y; dsimp [w']
      by_cases hxy : x = y
      · subst hxy; simp
      · have hyx : y ≠ x := Ne.symm hxy
        simp only [hxy, hyx, ↓reduceIte]
        by_cases hx : x = v0'
        · have hy : y ≠ v0' := fun h => hxy (hx.trans h.symm)
          simp [hx, hy, hw.1]
        · by_cases hy : y = v0'
          · simp [hx, hy, hw.1]
          · simp [hx, hy, hw.1]
    · intro S'
      let S : Finset V := (S'.image Subtype.val) ∪ (if v0' ∈ S' then {v₁, v₂} else ∅)
      have hS_iff : ∀ x : V', x.val ∈ S ↔ x ∈ S' := by
        intro x; simp only [S, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (⟨y, hy, hyx⟩ | h)
          · exact (Subtype.ext hyx) ▸ hy
          · split_ifs at h
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h
              · exact absurd h x.property.1
              · exact absurd h x.property.2
            · simp at h
        · intro hx; exact Or.inl ⟨x, hx, rfl⟩
      have hcut : cutCap w' S' = cutCap w S := by
        unfold cutCap
        by_cases hv0 : v0' ∈ S'
        · have hS_eq : S = insert v₁ (insert v₂ (S'.image Subtype.val)) := by
            ext y; simp [S, hv0]
          have hv1_not : v₁ ∉ insert v₂ (S'.image Subtype.val) := by
            simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
            exact ⟨h12, fun x _ h => x.property.1 h⟩
          have hv2_not : v₂ ∉ S'.image Subtype.val := by
            simp only [Finset.mem_image, not_exists, not_and]
            exact fun x _ h => x.property.2 h
          have hSc : Sᶜ = S'ᶜ.image Subtype.val := by
            ext y; simp only [Finset.mem_compl, Finset.mem_image, hS_eq, Finset.mem_insert, not_or]
            constructor
            · rintro ⟨hy1, hy2, hyn⟩
              exact ⟨⟨y, hy1, hy2⟩, fun hm => hyn ⟨⟨y, hy1, hy2⟩, hm, rfl⟩, rfl⟩
            · rintro ⟨x, hx, rfl⟩
              exact ⟨x.property.1, x.property.2, fun ⟨z, hz, hzx⟩ => hx ((Subtype.ext hzx) ▸ hz)⟩
          rw [hSc, hS_eq, Finset.sum_insert hv1_not, Finset.sum_insert hv2_not,
              Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
          simp_rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
          rw [← Finset.add_sum_erase _ (fun x => ∑ y ∈ S'ᶜ, w' x y) hv0,
              ← Finset.add_sum_erase _ (fun x : V' => ∑ y ∈ S'ᶜ, w x.val y.val) hv0]
          have hrest : ∑ x ∈ S'.erase v0', ∑ y ∈ S'ᶜ, w' x y =
              ∑ x ∈ S'.erase v0', ∑ y ∈ S'ᶜ, w x.val y.val := by
            refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
            have hxv : x ≠ v0' := (Finset.mem_erase.mp hx).1
            have hyv : y ≠ v0' := fun h => (Finset.mem_compl.mp hy) (h ▸ hv0)
            have hxy : x ≠ y := fun h => (Finset.mem_compl.mp hy) (h ▸ (Finset.mem_erase.mp hx).2)
            simp [w', hxy, hxv, hyv]
          have hv0_term : ∑ y ∈ S'ᶜ, w' v0' y =
              (∑ y ∈ S'ᶜ, w v₀ y.val) + (∑ y ∈ S'ᶜ, w v₁ y.val) + (∑ y ∈ S'ᶜ, w v₂ y.val) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y hy => ?_
            have hne : v0' ≠ y := fun h => (Finset.mem_compl.mp hy) (h ▸ hv0)
            simp [w', hne]
          rw [hrest, hv0_term]; ring
        · have hv0c : v0' ∈ S'ᶜ := Finset.mem_compl.mpr hv0
          have hS_eq : S = S'.image Subtype.val := by simp [S, hv0]
          have hSc : Sᶜ = insert v₁ (insert v₂ (S'ᶜ.image Subtype.val)) := by
            ext y; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_image, hS_eq]
            by_cases hy1 : y = v₁
            · subst hy1; simp only [true_or, iff_true, not_exists, not_and]; exact fun x _ h => x.property.1 h
            · by_cases hy2 : y = v₂
              · subst hy2; simp only [true_or, or_true, iff_true, not_exists, not_and]; exact fun x _ h => x.property.2 h
              · simp only [hy1, hy2, false_or]
                constructor
                · intro h; exact ⟨⟨y, hy1, hy2⟩, fun hm => h ⟨⟨y, hy1, hy2⟩, hm, rfl⟩, rfl⟩
                · rintro ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩; exact hx ((Subtype.ext hzx) ▸ hz)
          have hv1_not : v₁ ∉ insert v₂ (S'ᶜ.image Subtype.val) := by
            simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
            exact ⟨h12, fun x _ h => x.property.1 h⟩
          have hv2_not : v₂ ∉ S'ᶜ.image Subtype.val := by
            simp only [Finset.mem_image, not_exists, not_and]
            exact fun x _ h => x.property.2 h
          rw [hSc, hS_eq, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.sum_insert hv1_not, Finset.sum_insert hv2_not,
              Finset.sum_image (fun _ _ _ _ h => Subtype.ext h),
              ← Finset.add_sum_erase _ _ hv0c,
              ← Finset.add_sum_erase _ (fun y => w x.val y.val) hv0c]
          have hxv : x ≠ v0' := fun h => hv0 (h ▸ hx)
          have hrest : ∑ y ∈ S'ᶜ.erase v0', w' x y = ∑ y ∈ S'ᶜ.erase v0', w x.val y.val := by
            refine Finset.sum_congr rfl fun y hy => ?_
            have hyv : y ≠ v0' := (Finset.mem_erase.mp hy).1
            have hxy : x ≠ y := fun h => (Finset.mem_compl.mp (Finset.mem_erase.mp hy).2) (h ▸ hx)
            simp [w', hxy, hxv, hyv]
          rw [hrest]; simp [w', hxv]; ring
      rw [hcut]; exact hw.2.2 S
  obtain ⟨c₁', c₂', c₃', hcsym, hcloop, hcsum, hceven⟩ := ih w' hcard hw'
  -- For every `y : V'` with `y ≠ v0'`, split `(c₁' v0' y, c₂' v0' y, c₃' v0' y)` across `v₀, v₁, v₂`
  have hsplit_y : ∀ y : V', y ≠ v0' →
      ∃ (s : Fin 3 → Fin 3 → ℕ),
        (s 0 0 + s 0 1 + s 0 2 = w v₀ y.val) ∧
        (s 1 0 + s 1 1 + s 1 2 = w v₁ y.val) ∧
        (s 2 0 + s 2 1 + s 2 2 = w v₂ y.val) ∧
        (s 0 0 + s 1 0 + s 2 0 = c₁' v0' y) ∧
        (s 0 1 + s 1 1 + s 2 1 = c₂' v0' y) ∧
        (s 0 2 + s 1 2 + s 2 2 = c₃' v0' y) := by
    intro y hy
    apply split3
    have := hcsum v0' y
    simp only [w', Ne.symm hy, ↓reduceIte] at this
    exact this.symm
  let sp (y : V') (hy : y ≠ v0') : Fin 3 → Fin 3 → ℕ := Classical.choose (hsplit_y y hy)
  have hsp (y : V') (hy : y ≠ v0') := Classical.choose_spec (hsplit_y y hy)
  -- Helper: flow of color `j : Fin 3` on non-triangle edges
  let baseC (j : Fin 3) (x y : V) : ℕ :=
    if hx1 : x = v₁ then
      if hy : y = v₀ ∨ y = v₁ ∨ y = v₂ then 0
      else sp ⟨y, by tauto, by tauto⟩ (fun h => hy (Or.inl (congrArg Subtype.val h))) 1 j
    else if hx2 : x = v₂ then
      if hy : y = v₀ ∨ y = v₁ ∨ y = v₂ then 0
      else sp ⟨y, by tauto, by tauto⟩ (fun h => hy (Or.inl (congrArg Subtype.val h))) 2 j
    else if hx0 : x = v₀ then
      if hy : y = v₀ ∨ y = v₁ ∨ y = v₂ then 0
      else sp ⟨y, by tauto, by tauto⟩ (fun h => hy (Or.inl (congrArg Subtype.val h))) 0 j
    else if hy1 : y = v₁ then
      sp ⟨x, hx1, hx2⟩ (fun h => hx0 (congrArg Subtype.val h)) 1 j
    else if hy2 : y = v₂ then
      sp ⟨x, hx1, hx2⟩ (fun h => hx0 (congrArg Subtype.val h)) 2 j
    else if hy0 : y = v₀ then
      sp ⟨x, hx1, hx2⟩ (fun h => hx0 (congrArg Subtype.val h)) 0 j
    else
      match j with
      | 0 => c₁' ⟨x, hx1, hx2⟩ ⟨y, hy1, hy2⟩
      | 1 => c₂' ⟨x, hx1, hx2⟩ ⟨y, hy1, hy2⟩
      | 2 => c₃' ⟨x, hx1, hx2⟩ ⟨y, hy1, hy2⟩
  -- Parity defects at `v₀, v₁, v₂` in `Bool × Bool`
  let par (v : V) : Bool × Bool :=
    ((∑ y : V, (baseC 0 v y + baseC 2 v y)) % 2 == 1,
     (∑ y : V, (baseC 1 v y + baseC 2 v y)) % 2 == 1)
  have hsum_par : bxor (bxor (par v₀) (par v₁)) (par v₂) = (false, false) := by
    -- Summing `baseC j v₀ y + baseC j v₁ y + baseC j v₂ y` over `y : V` equals
    -- `∑ y : V', c_j' v0' y`, whose `(0+2)` and `(1+2)` sums are even by `hceven v0'`!
    have hsum_j : ∀ j : Fin 3,
        (∑ y : V, baseC j v₀ y) + (∑ y : V, baseC j v₁ y) + (∑ y : V, baseC j v₂ y) =
          ∑ y : V', (match j with | 0 => c₁' v0' y | 1 => c₂' v0' y | 2 => c₃' v0' y) := by
      intro j
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hdrop : ∑ y : V, (baseC j v₀ y + baseC j v₁ y + baseC j v₂ y) =
          ∑ y ∈ ((Finset.univ.erase v₀).erase v₁).erase v₂,
            (baseC j v₀ y + baseC j v₁ y + baseC j v₂ y) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ v₁⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h20, Finset.mem_univ v₂⟩⟩)]
        simp [baseC, h01, h12, h20, h01.symm, h12.symm, h20.symm]
      rw [hdrop, ← Finset.add_sum_erase _ _ (Finset.mem_univ v0')]
      have h0loop : (match j with | 0 => c₁' v0' v0' | 1 => c₂' v0' v0' | 2 => c₃' v0' v0') = 0 := by
        fin_cases j <;> simp [(hcloop v0').1, (hcloop v0').2.1, (hcloop v0').2.2]
      rw [h0loop, zero_add]
      refine Finset.sum_bij
        (fun y hy => ⟨y, (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1, (Finset.mem_erase.mp hy).1⟩)
        (fun y hy => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun y hy => ⟨y.val, Finset.mem_erase.mpr ⟨y.property.2, Finset.mem_erase.mpr ⟨y.property.1,
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h), Finset.mem_univ _⟩⟩⟩, rfl⟩)
        (fun y hy => ?_)
      have hy2 : y ≠ v₂ := (Finset.mem_erase.mp hy).1
      have hy1 : y ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      have hy0 : y ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).1
      have hyn : ¬ (y = v₀ ∨ y = v₁ ∨ y = v₂) := by tauto
      have hsp_y := hsp ⟨y, hy1, hy2⟩ (fun h => hy0 (congrArg Subtype.val h))
      dsimp only [baseC]
      simp only [h01, h12.symm, h20.symm, hyn, ↓reduceDIte]
      fin_cases j
      · exact hsp_y.2.2.2.1
      · exact hsp_y.2.2.2.2.1
      · exact hsp_y.2.2.2.2.2
    have hbit : ∀ a b c : ℕ, Even (a + b + c) →
        xor (xor (a % 2 == 1) (b % 2 == 1)) (c % 2 == 1) = false := by
      intro a b c ⟨u, hu⟩
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
        simp [ha, hb, hc] <;> omega
    have hev1 : Even ((∑ y : V, (baseC 0 v₀ y + baseC 2 v₀ y)) +
        (∑ y : V, (baseC 0 v₁ y + baseC 2 v₁ y)) + (∑ y : V, (baseC 0 v₂ y + baseC 2 v₂ y))) := by
      have h0 := hsum_j 0; have h2 := hsum_j 2
      have htot : (∑ y : V, (baseC 0 v₀ y + baseC 2 v₀ y)) +
          (∑ y : V, (baseC 0 v₁ y + baseC 2 v₁ y)) + (∑ y : V, (baseC 0 v₂ y + baseC 2 v₂ y)) =
          ∑ y : V', (c₁' v0' y + c₃' v0' y) := by
        simp only [Finset.sum_add_distrib] at *; omega
      rw [htot]; exact (hceven v0').1
    have hev2 : Even ((∑ y : V, (baseC 1 v₀ y + baseC 2 v₀ y)) +
        (∑ y : V, (baseC 1 v₁ y + baseC 2 v₁ y)) + (∑ y : V, (baseC 1 v₂ y + baseC 2 v₂ y))) := by
      have h1 := hsum_j 1; have h2 := hsum_j 2
      have htot : (∑ y : V, (baseC 1 v₀ y + baseC 2 v₀ y)) +
          (∑ y : V, (baseC 1 v₁ y + baseC 2 v₁ y)) + (∑ y : V, (baseC 1 v₂ y + baseC 2 v₂ y)) =
          ∑ y : V', (c₂' v0' y + c₃' v0' y) := by
        simp only [Finset.sum_add_distrib] at *; omega
      rw [htot]; exact (hceven v0').2
    exact Prod.ext (hbit _ _ _ hev1) (hbit _ _ _ hev2)
  obtain ⟨x₀₁, x₁₂, x₂₀, hx01, hx12, hx20, hbx0, hbx1, hbx2⟩ :=
    triangle_color_completion (par v₀) (par v₁) (par v₂) hsum_par
  let colorOf (c : Bool × Bool) : Fin 3 :=
    match c with | (true, false) => 0 | (false, true) => 1 | _ => 2
  let triC (j : Fin 3) (x y : V) : ℕ :=
    if ((x = v₀ ∧ y = v₁) ∨ (x = v₁ ∧ y = v₀)) ∧ colorOf x₀₁ = j then 1
    else if ((x = v₁ ∧ y = v₂) ∨ (x = v₂ ∧ y = v₁)) ∧ colorOf x₁₂ = j then 1
    else if ((x = v₂ ∧ y = v₀) ∨ (x = v₀ ∧ y = v₂)) ∧ colorOf x₂₀ = j then 1
    else 0
  let fullC (j : Fin 3) (x y : V) : ℕ := baseC j x y + triC j x y
  refine ⟨fullC 0, fullC 1, fullC 2, ?_, ?_, ?_, ?_⟩
  · -- Symmetry of `fullC`
    intro x y
    have hbase_sym : ∀ j : Fin 3, baseC j x y = baseC j y x := by
      intro j; dsimp only [baseC]
      by_cases hx1 : x = v₁
      · subst hx1
        by_cases hy : y = v₀ ∨ y = x ∨ y = v₂
        · rcases hy with rfl | rfl | rfl <;>
            simp [h01, h12, h20, h01.symm, h12.symm, h20.symm]
        · push Not at hy
          simp [hy.1, hy.2.1, hy.2.2]
      · by_cases hx2 : x = v₂
        · subst hx2
          by_cases hy : y = v₀ ∨ y = v₁ ∨ y = x
          · rcases hy with rfl | rfl | rfl <;>
              simp [h01, h12, h20, h01.symm, h12.symm, h20.symm]
          · push Not at hy
            simp [hy.1, hy.2.1, hy.2.2, h12.symm]
        · by_cases hx0 : x = v₀
          · subst hx0
            by_cases hy : y = x ∨ y = v₁ ∨ y = v₂
            · rcases hy with rfl | rfl | rfl <;>
                simp [h01, h12, h20, h01.symm, h12.symm, h20.symm]
            · push Not at hy
              simp [hy.1, hy.2.1, hy.2.2, h01, h20.symm]
          · by_cases hy1 : y = v₁
            · subst hy1; simp [hx1, hx2, hx0]
            · by_cases hy2 : y = v₂
              · subst hy2; simp [hx1, hx2, hx0, h12.symm]
              · by_cases hy0 : y = v₀
                · subst hy0; simp [hx1, hx2, hx0, h01, h20.symm]
                · simp only [hx1, hx2, hx0, hy1, hy2, hy0, ↓reduceDIte]
                  fin_cases j
                  · exact (hcsym ⟨x, hx1, hx2⟩ ⟨y, hy1, hy2⟩).1
                  · exact (hcsym ⟨x, hx1, hx2⟩ ⟨y, hy1, hy2⟩).2.1
                  · exact (hcsym ⟨x, hx1, hx2⟩ ⟨y, hy1, hy2⟩).2.2
    have htri_sym : ∀ j : Fin 3, triC j x y = triC j y x := by
      intro j; dsimp only [triC]
      have h1 : ((x = v₀ ∧ y = v₁) ∨ (x = v₁ ∧ y = v₀)) ↔ ((y = v₀ ∧ x = v₁) ∨ (y = v₁ ∧ x = v₀)) := by
        simp only [and_comm, or_comm]
      have h2 : ((x = v₁ ∧ y = v₂) ∨ (x = v₂ ∧ y = v₁)) ↔ ((y = v₁ ∧ x = v₂) ∨ (y = v₂ ∧ x = v₁)) := by
        simp only [and_comm, or_comm]
      have h3 : ((x = v₂ ∧ y = v₀) ∨ (x = v₀ ∧ y = v₂)) ↔ ((y = v₂ ∧ x = v₀) ∨ (y = v₀ ∧ x = v₂)) := by
        simp only [and_comm, or_comm]
      simp only [h1, h2, h3]
    exact ⟨by dsimp only [fullC]; rw [hbase_sym, htri_sym],
           by dsimp only [fullC]; rw [hbase_sym, htri_sym],
           by dsimp only [fullC]; rw [hbase_sym, htri_sym]⟩
  · -- Looplessness of `fullC`
    intro x
    have hbl : ∀ j, baseC j x x = 0 := by
      intro j; dsimp only [baseC]
      by_cases h1 : x = v₁
      · subst h1; simp
      · by_cases h2 : x = v₂
        · subst h2; simp
        · by_cases h0 : x = v₀
          · subst h0; simp
          · simp only [h1, h2, h0, ↓reduceDIte]
            fin_cases j
            · exact (hcloop ⟨x, h1, h2⟩).1
            · exact (hcloop ⟨x, h1, h2⟩).2.1
            · exact (hcloop ⟨x, h1, h2⟩).2.2
    have htl : ∀ j, triC j x x = 0 := by
      intro j; dsimp only [triC]
      have h01' : ¬ (x = v₀ ∧ x = v₁) := fun ⟨a, b⟩ => h01 (a.symm.trans b)
      have h10' : ¬ (x = v₁ ∧ x = v₀) := fun ⟨a, b⟩ => h01 (b.symm.trans a)
      have h12' : ¬ (x = v₁ ∧ x = v₂) := fun ⟨a, b⟩ => h12 (a.symm.trans b)
      have h21' : ¬ (x = v₂ ∧ x = v₁) := fun ⟨a, b⟩ => h12 (b.symm.trans a)
      have h20' : ¬ (x = v₂ ∧ x = v₀) := fun ⟨a, b⟩ => h20 (a.symm.trans b)
      have h02' : ¬ (x = v₀ ∧ x = v₂) := fun ⟨a, b⟩ => h20 (b.symm.trans a)
      simp only [h01', h10', h12', h21', h20', h02', or_self, false_and, ↓reduceIte]
    exact ⟨by dsimp only [fullC]; rw [hbl, htl],
           by dsimp only [fullC]; rw [hbl, htl],
           by dsimp only [fullC]; rw [hbl, htl]⟩
  · -- Sum `fullC 0 + fullC 1 + fullC 2 = w`
    intro x y; dsimp only [fullC]
    have hcol : ∀ c : Fin 3,
        (if c = 0 then 1 else 0) + (if c = 1 then 1 else 0) + (if c = 2 then 1 else 0) = 1 := by
      intro c; fin_cases c <;> rfl
    by_cases hx1 : x = v₁
    · rw [hx1]
      by_cases hy : y = v₀ ∨ y = v₁ ∨ y = v₂
      · rcases hy with rfl | rfl | rfl
        · dsimp only [baseC, triC]
          simp only [h01, h12, h20, h01.symm, h12.symm, h20.symm, ↓reduceDIte, ↓reduceIte,
            true_and, false_and, true_or, or_true, false_or, or_false, zero_add]
          rw [hw.1, he01]; exact hcol (colorOf x₀₁)
        · dsimp only [baseC, triC]
          simp [h01, h12, h20, h01.symm, h12.symm, h20.symm, hw.2.1]
        · dsimp only [baseC, triC]
          simp only [h01, h12, h20, h01.symm, h12.symm, h20.symm, ↓reduceDIte, ↓reduceIte,
            true_and, false_and, true_or, or_true, false_or, or_false, zero_add]
          rw [he12]; exact hcol (colorOf x₁₂)
      · push Not at hy
        have hs := hsp ⟨y, hy.2.1, hy.2.2⟩ (fun h => hy.1 (congrArg Subtype.val h))
        dsimp only [baseC, triC]
        simp only [hy.1, hy.2.1, hy.2.2, or_self, ↓reduceDIte, ↓reduceIte, and_false, false_and,
          or_false, false_or, add_zero]
        exact hs.2.1
    · by_cases hx2 : x = v₂
      · rw [hx2]
        by_cases hy : y = v₀ ∨ y = v₁ ∨ y = v₂
        · rcases hy with rfl | rfl | rfl
          · dsimp only [baseC, triC]
            simp only [h01, h12, h20, h01.symm, h12.symm, h20.symm, ↓reduceDIte, ↓reduceIte,
              true_and, false_and, true_or, or_true, false_or, or_false, zero_add]
            rw [he20]; exact hcol (colorOf x₂₀)
          · dsimp only [baseC, triC]
            simp only [h01, h12, h20, h01.symm, h12.symm, h20.symm, ↓reduceDIte, ↓reduceIte,
              true_and, false_and, true_or, or_true, false_or, or_false, zero_add]
            rw [hw.1, he12]; exact hcol (colorOf x₁₂)
          · dsimp only [baseC, triC]
            simp [h01, h12, h20, h01.symm, h12.symm, h20.symm, hw.2.1]
        · push Not at hy
          have hs := hsp ⟨y, hy.2.1, hy.2.2⟩ (fun h => hy.1 (congrArg Subtype.val h))
          dsimp only [baseC, triC]
          simp only [h12.symm, hy.1, hy.2.1, hy.2.2, or_self, ↓reduceDIte, ↓reduceIte, and_false,
            false_and, or_false, false_or, add_zero]
          exact hs.2.2.1
      · by_cases hx0 : x = v₀
        · rw [hx0]
          by_cases hy : y = v₀ ∨ y = v₁ ∨ y = v₂
          · rcases hy with rfl | rfl | rfl
            · dsimp only [baseC, triC]
              simp [h01, h12, h20, h01.symm, h12.symm, h20.symm, hw.2.1]
            · dsimp only [baseC, triC]
              simp only [h01, h12, h20, h01.symm, h12.symm, h20.symm, ↓reduceDIte, ↓reduceIte,
                true_and, false_and, true_or, or_true, false_or, or_false, zero_add]
              rw [he01]; exact hcol (colorOf x₀₁)
            · dsimp only [baseC, triC]
              simp only [h01, h12, h20, h01.symm, h12.symm, h20.symm, ↓reduceDIte, ↓reduceIte,
                true_and, false_and, true_or, or_true, false_or, or_false, zero_add]
              rw [hw.1, he20]; exact hcol (colorOf x₂₀)
          · push Not at hy
            have hs := hsp ⟨y, hy.2.1, hy.2.2⟩ (fun h => hy.1 (congrArg Subtype.val h))
            dsimp only [baseC, triC]
            simp only [h01, h20.symm, hy.1, hy.2.1, hy.2.2, or_self, ↓reduceDIte, ↓reduceIte,
              and_false, false_and, or_false, false_or, add_zero]
            exact hs.1
        · by_cases hy1 : y = v₁
          · rw [hy1]
            have hs := hsp ⟨x, hx1, hx2⟩ (fun h => hx0 (congrArg Subtype.val h))
            dsimp only [baseC, triC]
            simp only [hx1, hx2, hx0, ↓reduceDIte, ↓reduceIte, false_and, and_false, or_false,
              false_or, add_zero]
            rw [hw.1]; exact hs.2.1
          · by_cases hy2 : y = v₂
            · rw [hy2]
              have hs := hsp ⟨x, hx1, hx2⟩ (fun h => hx0 (congrArg Subtype.val h))
              dsimp only [baseC, triC]
              simp only [hx1, hx2, hx0, h12.symm, ↓reduceDIte, ↓reduceIte, false_and, and_false,
                or_false, false_or, add_zero]
              rw [hw.1]; exact hs.2.2.1
            · by_cases hy0 : y = v₀
              · rw [hy0]
                have hs := hsp ⟨x, hx1, hx2⟩ (fun h => hx0 (congrArg Subtype.val h))
                dsimp only [baseC, triC]
                simp only [hx1, hx2, hx0, h01, h20.symm, ↓reduceDIte, ↓reduceIte, false_and,
                  and_false, or_false, false_or, add_zero]
                rw [hw.1]; exact hs.1
              · have hs := hcsum ⟨x, hx1, hx2⟩ ⟨y, hy1, hy2⟩
                have hxne : (⟨x, hx1, hx2⟩ : V') ≠ v0' := fun h => hx0 (congrArg Subtype.val h)
                have hyne : (⟨y, hy1, hy2⟩ : V') ≠ v0' := fun h => hy0 (congrArg Subtype.val h)
                dsimp only [baseC, triC]
                simp only [hx1, hx2, hx0, hy1, hy2, hy0, ↓reduceDIte, ↓reduceIte, false_and,
                  and_false, or_false, add_zero]
                dsimp only [w'] at hs
                simp only [hxne, hyne, ↓reduceIte] at hs
                by_cases hxy : (⟨x, hx1, hx2⟩ : V') = ⟨y, hy1, hy2⟩
                · have hxy' : x = y := congrArg Subtype.val hxy
                  subst hxy'; simp only [↓reduceIte] at hs; rw [hw.2.1]; exact hs
                · simp only [hxy, ↓reduceIte] at hs; exact hs
  · -- Even degrees at every vertex `x : V`
    intro x
    have hbit_of : ∀ (c : Bool × Bool), c ≠ (false, false) →
        ((if colorOf c = 0 then 1 else 0) + (if colorOf c = 2 then 1 else 0) = if c.1 then 1 else 0) ∧
        ((if colorOf c = 1 then 1 else 0) + (if colorOf c = 2 then 1 else 0) = if c.2 then 1 else 0) := by
      intro c hc; rcases c with ⟨a, b⟩; cases a <;> cases b <;> simp [colorOf] at hc ⊢
    have hpar_add : ∀ (n : ℕ) (a b : Bool),
        xor (xor a b) (n % 2 == 1) = false →
        Even (n + (if a then 1 else 0) + (if b then 1 else 0)) := by
      intro n a b h
      rw [Nat.even_iff]
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> cases a <;> cases b <;>
        simp [hn] at h ⊢ <;> omega
    by_cases hx0 : x = v₀
    · rw [hx0]
      have htri : ∀ j, ∑ y : V, triC j v₀ y =
          (if colorOf x₀₁ = j then 1 else 0) + (if colorOf x₂₀ = j then 1 else 0) := by
        intro j
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₁),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ v₂⟩)]
        have hz : ∑ y ∈ (Finset.univ.erase v₁).erase v₂, triC j v₀ y = 0 :=
          Finset.sum_eq_zero fun y hy => by
            have hy2 : y ≠ v₂ := (Finset.mem_erase.mp hy).1
            have hy1 : y ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
            simp [triC, hy1, hy2, h01, h20.symm]
        rw [hz, add_zero]; simp [triC, h01, h12, h20, h01.symm, h12.symm, h20.symm]
      simp only [fullC, Finset.sum_add_distrib, htri]
      have h1 := hbit_of x₀₁ hx01; have h2 := hbit_of x₂₀ hx20
      have hbx0_1 : xor (xor x₂₀.1 x₀₁.1) (par v₀).1 = false := by
        have := congrArg Prod.fst hbx0; simp [bxor] at this; rw [this]; simp
      have hbx0_2 : xor (xor x₂₀.2 x₀₁.2) (par v₀).2 = false := by
        have := congrArg Prod.snd hbx0; simp [bxor] at this; rw [this]; simp
      constructor
      · have he := hpar_add (∑ y : V, (baseC 0 v₀ y + baseC 2 v₀ y)) x₂₀.1 x₀₁.1 hbx0_1
        convert he using 1; rw [Finset.sum_add_distrib, ← h1.1, ← h2.1]; ring
      · have he := hpar_add (∑ y : V, (baseC 1 v₀ y + baseC 2 v₀ y)) x₂₀.2 x₀₁.2 hbx0_2
        convert he using 1; rw [Finset.sum_add_distrib, ← h1.2, ← h2.2]; ring
    · by_cases hx1 : x = v₁
      · rw [hx1]
        have htri : ∀ j, ∑ y : V, triC j v₁ y =
            (if colorOf x₀₁ = j then 1 else 0) + (if colorOf x₁₂ = j then 1 else 0) := by
          intro j
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h20, Finset.mem_univ v₂⟩)]
          have hz : ∑ y ∈ (Finset.univ.erase v₀).erase v₂, triC j v₁ y = 0 :=
            Finset.sum_eq_zero fun y hy => by
              have hy2 : y ≠ v₂ := (Finset.mem_erase.mp hy).1
              have hy0 : y ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
              simp [triC, hy0, hy2, h01.symm, h12]
          rw [hz, add_zero]; simp [triC, h01, h12, h20, h01.symm, h12.symm, h20.symm]
        simp only [fullC, Finset.sum_add_distrib, htri]
        have h1 := hbit_of x₀₁ hx01; have h2 := hbit_of x₁₂ hx12
        have hbx1_1 : xor (xor x₀₁.1 x₁₂.1) (par v₁).1 = false := by
          have := congrArg Prod.fst hbx1; simp [bxor] at this; rw [this]; simp
        have hbx1_2 : xor (xor x₀₁.2 x₁₂.2) (par v₁).2 = false := by
          have := congrArg Prod.snd hbx1; simp [bxor] at this; rw [this]; simp
        constructor
        · have he := hpar_add (∑ y : V, (baseC 0 v₁ y + baseC 2 v₁ y)) x₀₁.1 x₁₂.1 hbx1_1
          convert he using 1; rw [Finset.sum_add_distrib, ← h1.1, ← h2.1]; ring
        · have he := hpar_add (∑ y : V, (baseC 1 v₁ y + baseC 2 v₁ y)) x₀₁.2 x₁₂.2 hbx1_2
          convert he using 1; rw [Finset.sum_add_distrib, ← h1.2, ← h2.2]; ring
      · by_cases hx2 : x = v₂
        · rw [hx2]
          have htri : ∀ j, ∑ y : V, triC j v₂ y =
              (if colorOf x₁₂ = j then 1 else 0) + (if colorOf x₂₀ = j then 1 else 0) := by
            intro j
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₁),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01, Finset.mem_univ v₀⟩)]
            have hz : ∑ y ∈ (Finset.univ.erase v₁).erase v₀, triC j v₂ y = 0 :=
              Finset.sum_eq_zero fun y hy => by
                have hy0 : y ≠ v₀ := (Finset.mem_erase.mp hy).1
                have hy1 : y ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
                simp [triC, hy0, hy1, h12.symm, h20]
            rw [hz, add_zero]; simp [triC, h01, h12, h20, h01.symm, h12.symm, h20.symm]
          simp only [fullC, Finset.sum_add_distrib, htri]
          have h1 := hbit_of x₁₂ hx12; have h2 := hbit_of x₂₀ hx20
          have hbx2_1 : xor (xor x₁₂.1 x₂₀.1) (par v₂).1 = false := by
            have := congrArg Prod.fst hbx2; simp [bxor] at this; rw [this]; simp
          have hbx2_2 : xor (xor x₁₂.2 x₂₀.2) (par v₂).2 = false := by
            have := congrArg Prod.snd hbx2; simp [bxor] at this; rw [this]; simp
          constructor
          · have he := hpar_add (∑ y : V, (baseC 0 v₂ y + baseC 2 v₂ y)) x₁₂.1 x₂₀.1 hbx2_1
            convert he using 1; rw [Finset.sum_add_distrib, ← h1.1, ← h2.1]; ring
          · have he := hpar_add (∑ y : V, (baseC 1 v₂ y + baseC 2 v₂ y)) x₁₂.2 x₂₀.2 hbx2_2
            convert he using 1; rw [Finset.sum_add_distrib, ← h1.2, ← h2.2]; ring
        · -- External vertex `x ∉ {v₀, v₁, v₂}`: degree in each color `j` equals degree in `w'`!
          have htri0 : ∀ j y, triC j x y = 0 := fun j y => by simp [triC, hx0, hx1, hx2]
          let col' (j : Fin 3) (u v : V') : ℕ :=
            match j with | 0 => c₁' u v | 1 => c₂' u v | 2 => c₃' u v
          have hdeg_ext : ∀ j : Fin 3, ∑ y : V, fullC j x y = ∑ y : V', col' j ⟨x, hx1, hx2⟩ y := by
            intro j
            simp only [fullC, htri0, add_zero]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ v₁⟩),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h20, Finset.mem_univ v₂⟩⟩),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ v0')]
            have h3 : baseC j x v₀ + (baseC j x v₁ + baseC j x v₂) = col' j ⟨x, hx1, hx2⟩ v0' := by
              have hs := hsp ⟨x, hx1, hx2⟩ (fun h => hx0 (congrArg Subtype.val h))
              dsimp only [baseC, col']
              simp only [hx0, hx1, hx2, h01, h12.symm, h20.symm, ↓reduceDIte]
              fin_cases j
              · rw [(hcsym ⟨x, hx1, hx2⟩ v0').1, ← add_assoc]; exact hs.2.2.2.1
              · rw [(hcsym ⟨x, hx1, hx2⟩ v0').2.1, ← add_assoc]; exact hs.2.2.2.2.1
              · rw [(hcsym ⟨x, hx1, hx2⟩ v0').2.2, ← add_assoc]; exact hs.2.2.2.2.2
            have hrest : ∑ y ∈ ((Finset.univ.erase v₀).erase v₁).erase v₂, baseC j x y =
                ∑ y ∈ Finset.univ.erase v0', col' j ⟨x, hx1, hx2⟩ y :=
              Finset.sum_bij
                (fun y hy => ⟨y, (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1, (Finset.mem_erase.mp hy).1⟩)
                (fun y hy => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun y hy => ⟨y.val, Finset.mem_erase.mpr ⟨y.property.2, Finset.mem_erase.mpr ⟨y.property.1,
                  Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h), Finset.mem_univ _⟩⟩⟩, rfl⟩)
                (fun y hy => by
                  have hy2 : y ≠ v₂ := (Finset.mem_erase.mp hy).1
                  have hy1 : y ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
                  have hy0 : y ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).1
                  dsimp only [baseC, col']
                  simp only [hx0, hx1, hx2, hy0, hy1, hy2, ↓reduceDIte])
            rw [← h3, ← hrest]; ring
          simp only [Finset.sum_add_distrib, hdeg_ext 0, hdeg_ext 1, hdeg_ext 2, col']
          simpa only [Finset.sum_add_distrib] using hceven ⟨x, hx1, hx2⟩

/-! ### Section 4: Exhaustive 75-graph supereulerian certificate for triangle-free `δ ≥ 3`, `k ≤ 9` -/

private def canonTFEdges (r idx : ℕ) : List (ℕ × ℕ) :=
  match r, idx with
  | 2, 0 => []
  | 2, 1 => [(0, 1)]
  | 3, 0 => []
  | 3, 1 => [(0, 1)]
  | 3, 2 => [(0, 1), (1, 2)]
  | 4, 0 => []
  | 4, 1 => [(0, 1)]
  | 4, 2 => [(0, 1), (2, 3)]
  | 4, 3 => [(0, 1), (1, 2)]
  | 4, 4 => [(0, 1), (1, 2), (2, 3)]
  | 4, 5 => [(0, 1), (0, 2), (0, 3)]
  | 4, 6 => [(0, 1), (0, 3), (1, 2), (2, 3)]
  | _, _ => []

private def listAdj (es : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  es.any (fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a))

private def normAdj (k Δ rIdx : ℕ) (masks : List ℕ) (u v : ℕ) : Bool :=
  let r := k - 1 - Δ
  if u == v then false
  else if u == 0 then decide (1 ≤ v ∧ v ≤ Δ)
  else if v == 0 then decide (1 ≤ u ∧ u ≤ Δ)
  else if u ≤ Δ ∧ v ≤ Δ then false
  else if u ≤ Δ ∧ v < k then (masks.getD (u - 1) 0).testBit (v - Δ - 1)
  else if v ≤ Δ ∧ u < k then (masks.getD (v - 1) 0).testBit (u - Δ - 1)
  else if u < k ∧ v < k then listAdj (canonTFEdges r rIdx) (u - Δ - 1) (v - Δ - 1)
  else false

private def bfsStep (k : ℕ) (es : List (ℕ × ℕ)) (reach : List Bool) : List Bool :=
  (List.range k).map fun v =>
    reach.getD v false ||
      (List.range k).any fun u => reach.getD u false && listAdj es u v

private def bfsIter (k : ℕ) (es : List (ℕ × ℕ)) : ℕ → List Bool
  | 0 => (List.range k).map (· == 0)
  | t + 1 => bfsStep k es (bfsIter k es t)

private def bfsReach (k : ℕ) (es : List (ℕ × ℕ)) : List Bool :=
  bfsIter k es 4

private def checkWitness (k Δ rIdx : ℕ) (masks : List ℕ) (es : List (ℕ × ℕ)) : Bool :=
  es.all (fun e => decide (e.1 < e.2 ∧ e.2 < k) && normAdj k Δ rIdx masks e.1 e.2) &&
  (List.range k).all (fun v =>
    ((List.range k).countP (fun u => listAdj es v u)) % 2 == 0) &&
  (bfsReach k es).all id

/-- Complete verified table of all 75 normalized triangle-free `δ ≥ 3` graphs on `6 ≤ k ≤ 9`
    vertices, paired with their minimal connected spanning Eulerian subgraphs `E₁`. -/
private def witnessTable : List (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)) := [
  (6, 3, 0, [3, 3, 3], [(0, 2), (0, 3), (1, 4), (1, 5), (2, 5), (3, 4)]),
  (7, 4, 0, [3, 3, 3, 3], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 6), (3, 5), (4, 5)]),
  (8, 3, 4, [5, 9, 10], [(0, 1), (0, 3), (1, 6), (2, 4), (2, 7), (3, 7), (4, 5), (5, 6)]),
  (8, 3, 5, [6, 10, 12], [(0, 1), (0, 3), (1, 6), (2, 5), (2, 7), (3, 7), (4, 5), (4, 6)]),
  (8, 4, 0, [3, 5, 6, 7], [(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 6), (3, 7), (4, 5)]),
  (8, 4, 0, [3, 5, 7, 7], [(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 6), (3, 7), (4, 5)]),
  (8, 4, 0, [3, 6, 7, 7], [(0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 7), (3, 7), (4, 5)]),
  (8, 4, 0, [3, 7, 7, 7], [(0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 7), (3, 7), (4, 5)]),
  (8, 4, 0, [5, 6, 7, 7], [(0, 3), (0, 4), (1, 5), (1, 7), (2, 6), (2, 7), (3, 6), (4, 5)]),
  (8, 4, 0, [5, 7, 7, 7], [(0, 3), (0, 4), (1, 5), (1, 7), (2, 6), (2, 7), (3, 6), (4, 5)]),
  (8, 4, 0, [6, 7, 7, 7], [(0, 3), (0, 4), (1, 6), (1, 7), (2, 5), (2, 7), (3, 6), (4, 5)]),
  (8, 4, 0, [7, 7, 7, 7], [(0, 3), (0, 4), (1, 6), (1, 7), (2, 5), (2, 7), (3, 6), (4, 5)]),
  (8, 4, 1, [5, 5, 6, 6], [(0, 2), (0, 4), (1, 5), (1, 7), (2, 5), (3, 6), (3, 7), (4, 6)]),
  (8, 5, 0, [3, 3, 3, 3, 3], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 7), (3, 6), (4, 6), (5, 6)]),
  (9, 4, 0, [7, 11, 13, 14], [(0, 1), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 8), (3, 7), (3, 8), (4, 6)]),
  (9, 4, 1, [5, 9, 14, 14], [(0, 2), (0, 4), (1, 5), (1, 7), (2, 8), (3, 7), (3, 8), (4, 6), (5, 6)]),
  (9, 4, 1, [5, 10, 13, 14], [(0, 2), (0, 4), (1, 5), (1, 7), (2, 8), (3, 7), (3, 8), (4, 6), (5, 6)]),
  (9, 4, 1, [5, 13, 14, 14], [(0, 3), (0, 4), (1, 5), (1, 7), (2, 7), (2, 8), (3, 8), (4, 6), (5, 6)]),
  (9, 4, 1, [6, 9, 13, 14], [(0, 1), (0, 4), (1, 7), (2, 5), (2, 8), (3, 7), (3, 8), (4, 6), (5, 6)]),
  (9, 4, 1, [6, 10, 13, 13], [(0, 2), (0, 4), (1, 6), (1, 7), (2, 8), (3, 7), (3, 8), (4, 5), (5, 6)]),
  (9, 4, 1, [6, 13, 13, 14], [(0, 1), (0, 4), (1, 7), (2, 7), (2, 8), (3, 5), (3, 8), (4, 6), (5, 6)]),
  (9, 4, 1, [9, 13, 14, 14], [(0, 3), (0, 4), (1, 5), (1, 8), (2, 7), (2, 8), (3, 7), (4, 6), (5, 6)]),
  (9, 4, 1, [10, 13, 13, 14], [(0, 1), (0, 4), (1, 8), (2, 7), (2, 8), (3, 5), (3, 7), (4, 6), (5, 6)]),
  (9, 4, 1, [13, 13, 14, 14], [(0, 3), (0, 4), (1, 7), (1, 8), (2, 5), (2, 8), (3, 7), (4, 6), (5, 6)]),
  (9, 4, 2, [5, 5, 10, 10], [(0, 2), (0, 4), (1, 5), (1, 7), (2, 7), (3, 6), (3, 8), (4, 8), (5, 6)]),
  (9, 4, 2, [5, 6, 9, 10], [(0, 1), (0, 4), (1, 7), (2, 6), (2, 7), (3, 5), (3, 8), (4, 8), (5, 6)]),
  (9, 4, 2, [6, 6, 9, 9], [(0, 2), (0, 4), (1, 6), (1, 7), (2, 7), (3, 5), (3, 8), (4, 8), (5, 6)]),
  (9, 4, 3, [5, 9, 10, 12], [(0, 2), (0, 4), (1, 5), (1, 7), (2, 8), (3, 6), (3, 8), (4, 7), (5, 6)]),
  (9, 4, 3, [5, 9, 10, 13], [(0, 2), (0, 4), (1, 5), (1, 7), (2, 8), (3, 6), (3, 8), (4, 7), (5, 6)]),
  (9, 4, 3, [5, 10, 10, 13], [(0, 3), (0, 4), (1, 5), (1, 7), (2, 6), (2, 8), (3, 8), (4, 7), (5, 6)]),
  (9, 4, 3, [5, 10, 12, 13], [(0, 1), (0, 4), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (4, 5), (5, 6)]),
  (9, 4, 3, [5, 10, 13, 13], [(0, 1), (0, 4), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (4, 5), (5, 6)]),
  (9, 4, 3, [9, 10, 12, 13], [(0, 2), (0, 4), (1, 5), (1, 8), (2, 6), (3, 7), (3, 8), (4, 7), (5, 6)]),
  (9, 4, 3, [9, 10, 13, 13], [(0, 1), (0, 4), (1, 8), (2, 6), (2, 8), (3, 5), (3, 7), (4, 7), (5, 6)]),
  (9, 4, 3, [10, 10, 13, 13], [(0, 2), (0, 4), (1, 6), (1, 8), (2, 8), (3, 5), (3, 7), (4, 7), (5, 6)]),
  (9, 4, 3, [10, 12, 13, 13], [(0, 3), (0, 4), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 5), (5, 6)]),
  (9, 4, 3, [10, 13, 13, 13], [(0, 3), (0, 4), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 5), (5, 6)]),
  (9, 4, 4, [5, 5, 9, 10], [(0, 2), (0, 3), (1, 5), (1, 7), (2, 7), (3, 8), (4, 6), (4, 8), (5, 6)]),
  (9, 4, 4, [5, 5, 10, 10], [(0, 2), (0, 4), (1, 5), (1, 7), (2, 7), (3, 6), (3, 8), (4, 8), (5, 6)]),
  (9, 4, 4, [5, 9, 9, 10], [(0, 3), (0, 4), (1, 5), (1, 7), (2, 5), (2, 8), (3, 8), (4, 6), (6, 7)]),
  (9, 4, 4, [5, 9, 10, 10], [(0, 3), (0, 4), (1, 5), (1, 7), (2, 5), (2, 8), (3, 8), (4, 6), (6, 7)]),
  (9, 4, 5, [6, 6, 10, 12], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (2, 6), (3, 8), (4, 8), (5, 6), (5, 7)]),
  (9, 4, 5, [6, 10, 10, 12], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 8), (3, 8), (4, 7), (5, 6), (5, 7)]),
  (9, 4, 5, [6, 10, 12, 12], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 8), (3, 8), (4, 7), (5, 6), (5, 7)]),
  (9, 4, 5, [6, 10, 12, 14], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (2, 8), (3, 8), (4, 6), (5, 6), (5, 7)]),
  (9, 4, 6, [5, 5, 10, 10], [(0, 2), (0, 4), (1, 5), (1, 7), (2, 7), (3, 6), (3, 8), (4, 8), (5, 6)]),
  (9, 5, 0, [3, 3, 5, 5, 6], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 6), (3, 8), (4, 8), (5, 7)]),
  (9, 5, 0, [3, 3, 5, 5, 7], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 6)]),
  (9, 5, 0, [3, 3, 5, 6, 6], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 6), (3, 8), (4, 8), (5, 7)]),
  (9, 5, 0, [3, 3, 5, 6, 7], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 6)]),
  (9, 5, 0, [3, 3, 5, 7, 7], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 6)]),
  (9, 5, 0, [3, 3, 6, 6, 7], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 6)]),
  (9, 5, 0, [3, 3, 6, 7, 7], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 6)]),
  (9, 5, 0, [3, 3, 7, 7, 7], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 6)]),
  (9, 5, 0, [3, 5, 5, 6, 6], [(0, 1), (0, 3), (0, 4), (0, 5), (1, 6), (2, 6), (2, 8), (3, 8), (4, 7), (5, 7)]),
  (9, 5, 0, [3, 5, 5, 6, 7], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 8), (3, 8), (4, 7), (5, 6)]),
  (9, 5, 0, [3, 5, 5, 7, 7], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 8), (3, 8), (4, 7), (5, 6)]),
  (9, 5, 0, [3, 5, 6, 6, 7], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 8), (3, 8), (4, 7), (5, 6)]),
  (9, 5, 0, [3, 5, 6, 7, 7], [(0, 1), (0, 2), (0, 4), (0, 5), (1, 7), (2, 8), (3, 7), (3, 8), (4, 6), (5, 6)]),
  (9, 5, 0, [3, 5, 7, 7, 7], [(0, 1), (0, 2), (0, 4), (0, 5), (1, 7), (2, 8), (3, 7), (3, 8), (4, 6), (5, 6)]),
  (9, 5, 0, [3, 6, 6, 7, 7], [(0, 1), (0, 3), (0, 4), (0, 5), (1, 7), (2, 7), (2, 8), (3, 8), (4, 6), (5, 6)]),
  (9, 5, 0, [3, 6, 7, 7, 7], [(0, 1), (0, 3), (0, 4), (0, 5), (1, 7), (2, 7), (2, 8), (3, 8), (4, 6), (5, 6)]),
  (9, 5, 0, [3, 7, 7, 7, 7], [(0, 1), (0, 3), (0, 4), (0, 5), (1, 7), (2, 7), (2, 8), (3, 8), (4, 6), (5, 6)]),
  (9, 5, 0, [5, 5, 6, 6, 7], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 8), (2, 8), (3, 7), (4, 7), (5, 6)]),
  (9, 5, 0, [5, 5, 6, 7, 7], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 8), (2, 8), (3, 7), (4, 7), (5, 6)]),
  (9, 5, 0, [5, 5, 7, 7, 7], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 8), (2, 8), (3, 7), (4, 7), (5, 6)]),
  (9, 5, 0, [5, 6, 6, 7, 7], [(0, 1), (0, 3), (0, 4), (0, 5), (1, 8), (2, 7), (2, 8), (3, 7), (4, 6), (5, 6)]),
  (9, 5, 0, [5, 6, 7, 7, 7], [(0, 1), (0, 3), (0, 4), (0, 5), (1, 8), (2, 7), (2, 8), (3, 7), (4, 6), (5, 6)]),
  (9, 5, 0, [5, 7, 7, 7, 7], [(0, 1), (0, 3), (0, 4), (0, 5), (1, 8), (2, 7), (2, 8), (3, 7), (4, 6), (5, 6)]),
  (9, 5, 0, [6, 6, 7, 7, 7], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 8), (3, 7), (4, 6), (5, 6)]),
  (9, 5, 0, [6, 7, 7, 7, 7], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 8), (3, 7), (4, 6), (5, 6)]),
  (9, 5, 0, [7, 7, 7, 7, 7], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 8), (3, 7), (4, 6), (5, 6)]),
  (9, 5, 1, [5, 5, 5, 6, 6], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 8), (2, 8), (3, 6), (4, 7), (5, 7)]),
  (9, 5, 1, [5, 5, 6, 6, 6], [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 8), (2, 6), (3, 8), (4, 7), (5, 7)]),
  (9, 6, 0, [3, 3, 3, 3, 3, 3], [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 8), (2, 8), (3, 7), (4, 7), (5, 7), (6, 7)])
]

private def validMasks (r rIdx Δ : ℕ) : List ℕ :=
  (List.range (2 ^ r)).filter fun m =>
    let bits := (List.range r).filter fun i => m.testBit i
    decide (2 ≤ bits.length ∧ bits.length ≤ Δ - 1) &&
    bits.all fun a => bits.all fun b => !listAdj (canonTFEdges r rIdx) a b

private def nondecTuplesAux (v : ℕ) (rec_vs : ℕ → List (List ℕ)) : ℕ → List (List ℕ)
  | 0 => [[]]
  | d + 1 => (nondecTuplesAux v rec_vs d).map (v :: ·) ++ rec_vs (d + 1)

private def nondecTuples : List ℕ → ℕ → List (List ℕ)
  | [], 0 => [[]]
  | [], _ + 1 => []
  | v :: vs, d => nondecTuplesAux v (nondecTuples vs) d

private def rCount : ℕ → ℕ | 2 => 2 | 3 => 3 | 4 => 7 | _ => 0

private def allKD : List (ℕ × ℕ) :=
  [(6, 3), (7, 4), (8, 3), (8, 4), (8, 5), (9, 4), (9, 5), (9, 6)]

private def lookupWitness (k Δ rIdx : ℕ) (masks : List ℕ) : Option (List (ℕ × ℕ)) :=
  (witnessTable.find? fun t =>
    t.1 == k && t.2.1 == Δ && t.2.2.1 == rIdx && t.2.2.2.1 == masks).map (·.2.2.2.2)

private def checkOneTuple (k Δ rIdx : ℕ) (masks : List ℕ) : Bool :=
  let r := k - 1 - Δ
  if (List.range r).all (fun j =>
       let d := (List.range k).countP (normAdj k Δ rIdx masks (Δ + 1 + j))
       decide (3 ≤ d ∧ d ≤ Δ)) then
    match lookupWitness k Δ rIdx masks with
    | some es => checkWitness k Δ rIdx masks es
    | none => false
  else true

private def checkKDR (k Δ rIdx : ℕ) : Bool :=
  (nondecTuples (validMasks (k - 1 - Δ) rIdx Δ) Δ).all (checkOneTuple k Δ rIdx)

private def checkAllNormalized : Bool :=
  allKD.all fun (k, Δ) =>
    (List.range (rCount (k - 1 - Δ))).all (checkKDR k Δ)

private lemma checkChunk_k678 :
    [(6, 3), (7, 4), (8, 3), (8, 4), (8, 5)].all
      (fun (k, Δ) => (List.range (rCount (k - 1 - Δ))).all (checkKDR k Δ)) = true := by
  decide +kernel

private lemma checkChunk_9_4_0 : checkKDR 9 4 0 = true := by decide +kernel
private lemma checkChunk_9_4_1 : checkKDR 9 4 1 = true := by decide +kernel

private lemma checkChunk_9_4_26 :
    [2, 3, 4, 5, 6].all (checkKDR 9 4) = true := by decide +kernel

private lemma checkChunk_9_5 :
    (List.range 3).all (checkKDR 9 5) = true := by decide +kernel

private lemma checkChunk_9_6 :
    (List.range 2).all (checkKDR 9 6) = true := by decide +kernel

private lemma checkAllNormalized_true : checkAllNormalized = true := by
  have h678 := List.all_eq_true.mp checkChunk_k678
  have h9426 := List.all_eq_true.mp checkChunk_9_4_26
  rw [checkAllNormalized, List.all_eq_true]
  intro p hp
  simp only [allKD, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h678 (6, 3) (by simp)
  · exact h678 (7, 4) (by simp)
  · exact h678 (8, 3) (by simp)
  · exact h678 (8, 4) (by simp)
  · exact h678 (8, 5) (by simp)
  · rw [List.all_eq_true]
    intro rIdx hrIdx
    have hr7 : rIdx < 7 := by simpa [rCount] using hrIdx
    interval_cases rIdx
    · exact checkChunk_9_4_0
    · exact checkChunk_9_4_1
    · exact h9426 2 (by simp)
    · exact h9426 3 (by simp)
    · exact h9426 4 (by simp)
    · exact h9426 5 (by simp)
    · exact h9426 6 (by simp)
  · exact checkChunk_9_5
  · exact checkChunk_9_6

/-- Canonical triangle-free classification on `Fin r` for `r ∈ {2, 3, 4}` (pure `Bool` `decide +kernel`). -/
private def pairsOf : (r : ℕ) → List (Fin r × Fin r)
  | 2 => [(0, 1)]
  | 3 => [(0, 1), (0, 2), (1, 2)]
  | 4 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  | _ => []

private def allPerms : (r : ℕ) → List (List (Fin r))
  | 2 => [[0, 1], [1, 0]]
  | 3 => [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]
  | 4 =>
    [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
     [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
     [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
     [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]
  | _ => []

private def maskAdj (r : ℕ) (mask : ℕ) (a b : Fin r) : Bool :=
  let ps := pairsOf r
  (ps.zipIdx).any fun (e, idx) =>
    mask.testBit idx && ((e.1 == a && e.2 == b) || (e.1 == b && e.2 == a))

private def isTFMask (r mask : ℕ) : Bool :=
  (List.finRange r).all fun a =>
    (List.finRange r).all fun b =>
      (List.finRange r).all fun c =>
        !(maskAdj r mask a b && maskAdj r mask b c && maskAdj r mask a c)

private def checkPermsSurj (r : ℕ) : Bool :=
  (allPerms r).all fun p =>
    (List.finRange r).all fun y =>
      (List.finRange r).any fun i => p.getD i.val i == y

private def checkTFIso (r : ℕ) : Bool :=
  (List.range (2 ^ (pairsOf r).length)).all fun mask =>
    !isTFMask r mask ||
    (allPerms r).any fun p =>
      (List.range (rCount r)).any fun idx =>
        (List.finRange r).all fun a =>
          (List.finRange r).all fun b =>
            maskAdj r mask (p.getD a.val a) (p.getD b.val b) ==
              listAdj (canonTFEdges r idx) a.val b.val

private lemma checkPermsSurj_2 : checkPermsSurj 2 = true := by decide
private lemma checkPermsSurj_3 : checkPermsSurj 3 = true := by decide
private lemma checkPermsSurj_4 : checkPermsSurj 4 = true := by decide

private lemma checkTFIso_2 : checkTFIso 2 = true := by decide
private lemma checkTFIso_3 : checkTFIso 3 = true := by decide
private lemma checkTFIso_4 : checkTFIso 4 = true := by decide +kernel

private lemma tf_iso_of_check {r : ℕ} (hsurj : checkPermsSurj r = true)
    (hiso : checkTFIso r = true) {mask : ℕ}
    (hmask : mask < 2 ^ (pairsOf r).length) (htf : isTFMask r mask = true) :
    ∃ (π : Equiv.Perm (Fin r)) (idx : ℕ), idx < rCount r ∧
      ∀ a b : Fin r, maskAdj r mask (π a) (π b) = listAdj (canonTFEdges r idx) a.val b.val := by
  simp only [checkTFIso, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hiso
  have h1 := hiso mask hmask
  rw [htf] at h1
  rcases h1 with hfalse | ⟨p, hp, idx, hidx, hadj⟩
  · simp at hfalse
  · have hpsurj : Function.Surjective (fun i : Fin r => p.getD i.val i) := by
      intro y
      simp only [checkPermsSurj, List.all_eq_true, List.mem_finRange, true_implies,
        List.any_eq_true, beq_iff_eq] at hsurj
      obtain ⟨i, _, hi⟩ := hsurj p hp y
      exact ⟨i, hi⟩
    let π : Equiv.Perm (Fin r) :=
      Equiv.ofBijective (fun i : Fin r => p.getD i.val i) (Finite.surjective_iff_bijective.mp hpsurj)
    exact ⟨π, idx, hidx, fun a b => hadj a b⟩

private def bitMaskAux {α : Type*} (f : α → Bool) (bit : α → ℕ) : List α → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => bitMaskAux f bit xs (if f x then acc ||| (2 ^ bit x) else acc)

private def bitMask {α : Type*} (l : List α) (f : α → Bool) (bit : α → ℕ) : ℕ :=
  bitMaskAux f bit l 0

private lemma bitMaskAux_testBit {α : Type*} (f : α → Bool) (bit : α → ℕ) (k : ℕ) :
    ∀ (l : List α) (acc : ℕ),
      (bitMaskAux f bit l acc).testBit k = (acc.testBit k || l.any (fun x => f x && (bit x == k)))
  | [], acc => by simp [bitMaskAux]
  | x :: xs, acc => by
    simp only [bitMaskAux, bitMaskAux_testBit, List.any_cons]
    have h2 : (2 ^ bit x).testBit k = (bit x == k) := by
      by_cases h : bit x = k
      · subst h; simp
      · simp [Nat.testBit_two_pow_of_ne h, h]
    cases hfx : f x <;> simp [h2, Bool.or_assoc]

private lemma bitMask_testBit {α : Type*} (l : List α) (f : α → Bool) (bit : α → ℕ) (k : ℕ) :
    (bitMask l f bit).testBit k = l.any (fun x => f x && (bit x == k)) := by
  simp [bitMask, bitMaskAux_testBit, Nat.zero_testBit]

private lemma bitMaskAux_lt_two_pow {α : Type*} (f : α → Bool) (bit : α → ℕ) (n : ℕ) :
    ∀ (l : List α) (acc : ℕ), acc < 2 ^ n → (∀ x ∈ l, bit x < n) →
      bitMaskAux f bit l acc < 2 ^ n
  | [], acc, hacc, _ => hacc
  | x :: xs, acc, hacc, hl => by
    dsimp [bitMaskAux]
    apply bitMaskAux_lt_two_pow f bit n xs _ _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    split_ifs
    · apply Nat.bitwise_lt_two_pow hacc
      exact Nat.pow_lt_pow_right (by omega) (hl x List.mem_cons_self)
    · exact hacc

private lemma bitMask_lt_two_pow {α : Type*} (l : List α) (f : α → Bool) (bit : α → ℕ) (n : ℕ)
    (hl : ∀ x ∈ l, bit x < n) : bitMask l f bit < 2 ^ n :=
  bitMaskAux_lt_two_pow f bit n l 0 (Nat.two_pow_pos n) hl

private def checkPairsOk (r : ℕ) : Bool :=
  let zs := (pairsOf r).zipIdx
  zs.all (fun p => decide (p.2 < (pairsOf r).length ∧ p.1.1 ≠ p.1.2)) &&
  zs.all (fun p => zs.all (fun q => !(p.2 == q.2) || (p.1.1 == q.1.1 && p.1.2 == q.1.2))) &&
  (List.finRange r).all (fun a => (List.finRange r).all (fun b =>
    (a == b) || zs.any (fun p => (p.1.1 == a && p.1.2 == b) || (p.1.1 == b && p.1.2 == a))))

private lemma checkPairsOk_2 : checkPairsOk 2 = true := by decide
private lemma checkPairsOk_3 : checkPairsOk 3 = true := by decide
private lemma checkPairsOk_4 : checkPairsOk 4 = true := by decide

private lemma mem_nondecTuples {vals : List ℕ} {d : ℕ} {l : List ℕ}
    (hlen : l.length = d) (hsub : ∀ x ∈ l, x ∈ vals)
    (hsort : l.Pairwise (· ≤ ·)) (hvsort : vals.Pairwise (· < ·)) :
    l ∈ nondecTuples vals d := by
  induction vals generalizing d l with
  | nil =>
    cases d with
    | zero => cases l with | nil => simp [nondecTuples] | cons _ _ => simp at hlen
    | succ d =>
      cases l with
      | nil => simp at hlen
      | cons x xs => exfalso; exact List.not_mem_nil (hsub x List.mem_cons_self)
  | cons v vs ih_vals =>
    induction d generalizing l with
    | zero => cases l with | nil => simp [nondecTuples, nondecTuplesAux] | cons _ _ => simp at hlen
    | succ d ih_d =>
      cases l with
      | nil => simp at hlen
      | cons x xs =>
        simp only [nondecTuples, nondecTuplesAux, List.mem_append, List.mem_map]
        have hx := hsub x List.mem_cons_self
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxvs
        · left
          refine ⟨xs, ?_, rfl⟩
          exact ih_d (by simpa using hlen)
            (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
            (List.Pairwise.of_cons hsort)
        · right
          have hvlt : ∀ y ∈ vs, v < y := (List.pairwise_cons.mp hvsort).1
          have hv_lt_x : v < x := hvlt x hxvs
          have hxs_le : ∀ y ∈ xs, x ≤ y := (List.pairwise_cons.mp hsort).1
          exact ih_vals hlen (fun y hy => by
            rcases List.mem_cons.mp (hsub y hy) with hyv | hmem
            · rcases List.mem_cons.mp hy with rfl | hyxs
              · omega
              · have := hxs_le y hyxs; omega
            · exact hmem) hsort (List.Pairwise.of_cons hvsort)

private lemma bfsReach_sound {k : ℕ} (hk : 0 < k) (es : List (ℕ × ℕ))
    (hreach : (bfsReach k es).all id = true) :
    let E : SimpleGraph (Fin k) :=
      { Adj := fun u v => u ≠ v ∧ listAdj es u.val v.val = true
        symm := ⟨fun u v ⟨hne, h⟩ => ⟨hne.symm, by
          simp only [listAdj, List.any_eq_true] at h ⊢
          obtain ⟨e, he, h'⟩ := h; exact ⟨e, he, by simp_all [Bool.or_eq_true, Bool.and_eq_true, or_comm]⟩⟩⟩
        loopless := ⟨fun u h => h.1 rfl⟩ }
    E.Connected := by
  intro E
  have hstep : ∀ (t : ℕ) (v : Fin k),
      (bfsIter k es t).getD v.val false = true →
      E.Reachable ⟨0, hk⟩ v := by
    intro t
    induction t with
    | zero =>
      intro v hv
      have hlen0 : v.val < (bfsIter k es 0).length := by simp [bfsIter, v.isLt]
      rw [List.getD_eq_getElem _ _ hlen0] at hv
      simp only [bfsIter, List.getElem_map, List.getElem_range, beq_iff_eq] at hv
      have : v = ⟨0, hk⟩ := Fin.ext hv
      rw [this]
    | succ t ih =>
      intro v hv
      have hlenS : v.val < (bfsIter k es (t + 1)).length := by simp [bfsIter, bfsStep, v.isLt]
      rw [List.getD_eq_getElem _ _ hlenS] at hv
      simp only [bfsIter, bfsStep, List.getElem_map, List.getElem_range, Bool.or_eq_true,
        List.any_eq_true, List.mem_range, Bool.and_eq_true] at hv
      rcases hv with hprev | ⟨u, hu, hru, hadj⟩
      · exact ih v hprev
      · have hru' := ih ⟨u, hu⟩ hru
        by_cases huv : (⟨u, hu⟩ : Fin k) = v
        · exact huv ▸ hru'
        · exact hru'.trans (SimpleGraph.Adj.reachable ⟨huv, hadj⟩)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨0, hk⟩, fun v => hstep 4 v ?_⟩
  have hlen : (bfsReach k es).length = k := by
    have : ∀ t, (bfsIter k es t).length = k := by
      intro t; induction t with | zero => simp [bfsIter] | succ _ _ => simp [bfsIter, bfsStep]
    exact this 4
  rw [List.all_eq_true] at hreach
  have hlt : v.val < (bfsReach k es).length := by omega
  have hv := hreach _ (List.getElem_mem hlt)
  change (bfsReach k es).getD v.val false = true
  rwa [List.getD_eq_getElem _ _ hlt]

private lemma tf_minDeg3_card_ge_six {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (htf : ∀ a b c : Fin k, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a))
    (hdeg : ∀ v : Fin k, 3 ≤ G.degree v) (hkpos : 0 < k) : 6 ≤ k := by
  let v₀ : Fin k := ⟨0, hkpos⟩
  have hN0 : 3 ≤ (G.neighborFinset v₀).card := by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg v₀
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v₀).card)
  have huv : G.Adj v₀ u := (G.mem_neighborFinset v₀ u).mp hu
  have hNu : 3 ≤ (G.neighborFinset u).card := by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg u
  have hdisj : Disjoint (G.neighborFinset v₀) (G.neighborFinset u) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact htf v₀ u w ⟨huv, (G.mem_neighborFinset u w).mp hw2, ((G.mem_neighborFinset v₀ w).mp hw1).symm⟩
  have hcard := Finset.card_le_univ (G.neighborFinset v₀ ∪ G.neighborFinset u)
  rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hcard
  omega

private lemma pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_finRange]
  exact hij

private lemma length_filter_range_eq_card_fin {k : ℕ} (p : ℕ → Bool) :
    ((List.range k).filter p).length =
      (Finset.univ.filter (fun v : Fin k => p v.val = true)).card := by
  have hnodup : ((List.range k).filter p).Nodup := List.Nodup.filter p List.nodup_range
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij
    (fun (x : ℕ) hx => ⟨x, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hx)).1⟩)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (List.mem_filter.mp (List.mem_toFinset.mp hx)).2⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun v hv => ⟨v.val, List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, (Finset.mem_filter.mp hv).2⟩), rfl⟩)

private lemma degree_eq_sum_ite {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) : G.degree u = ∑ v : V, if G.Adj u v then 1 else 0 := by
  have hnb : G.neighborFinset u = Finset.univ.filter (G.Adj u) := by
    ext v; simp [SimpleGraph.mem_neighborFinset]
  rw [← G.card_neighborFinset_eq_degree, hnb, Finset.card_filter]

private lemma supereulerian_of_tf_minDeg3 {k : ℕ} (hk6 : 6 ≤ k) (hk9 : k ≤ 9)
    (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (htf : ∀ a b c : Fin k, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a))
    (hdeg : ∀ v : Fin k, 3 ≤ G.degree v) :
    ∃ (E : SimpleGraph (Fin k)) (_ : DecidableRel E.Adj),
      E ≤ G ∧ E.Connected ∧ ∀ v : Fin k, Even (E.degree v) := by
  have hkpos : 0 < k := by omega
  -- Pick `v₀` attaining maximum degree `Δ`
  obtain ⟨v₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun v => G.degree v) ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩
  let Δ := G.degree v₀
  have hΔ3 : 3 ≤ Δ := hdeg v₀
  have hleΔ : ∀ v, G.degree v ≤ Δ := fun v => hmax v (Finset.mem_univ v)
  let N₀ : Finset (Fin k) := G.neighborFinset v₀
  have hN0_card : N₀.card = Δ := rfl
  have hv0_not_N0 : v₀ ∉ N₀ := by simp [N₀, SimpleGraph.mem_neighborFinset]
  let R : Finset (Fin k) := (Finset.univ.erase v₀) \ N₀
  have hR_card : R.card = k - 1 - Δ := by
    have hsub : N₀ ⊆ Finset.univ.erase v₀ := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hv0_not_N0 (h ▸ hx), Finset.mem_univ _⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hN0_card]
  -- Every `u ∈ N₀` has all neighbors outside `v₀` inside `R` (by triangle-freeness)
  have hN0_indep : ∀ u ∈ N₀, ∀ w ∈ N₀, ¬ G.Adj u w := fun u hu w hw hadj =>
    htf v₀ u w ⟨(G.mem_neighborFinset v₀ u).mp hu, hadj, ((G.mem_neighborFinset v₀ w).mp hw).symm⟩
  have hNu_R : ∀ u ∈ N₀, 2 ≤ (G.neighborFinset u ∩ R).card ∧ (G.neighborFinset u ∩ R).card ≤ Δ - 1 := by
    intro u hu
    have hvu : G.Adj u v₀ := ((G.mem_neighborFinset v₀ u).mp hu).symm
    have heq : G.neighborFinset u ∩ R = (G.neighborFinset u).erase v₀ := by
      ext w; simp only [Finset.mem_inter, Finset.mem_erase, R, Finset.mem_sdiff, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hwu, hwv, _⟩; exact ⟨hwv, hwu⟩
      · rintro ⟨hwv, hwu⟩
        exact ⟨hwu, hwv, fun hwN => hN0_indep u hu w hwN ((G.mem_neighborFinset u w).mp hwu)⟩
    rw [heq, Finset.card_erase_of_mem ((G.mem_neighborFinset u v₀).mpr hvu),
        SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg u; have := hleΔ u; omega
  have hr_ge2 : 2 ≤ R.card := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < N₀.card)
    exact (hNu_R u hu).1.trans (Finset.card_le_card Finset.inter_subset_right)
  -- Handshaking excludes `(k, Δ) = (7, 3)` and `(9, 3)`
  have hnot_odd_cubic : ¬ (Δ = 3 ∧ (k = 7 ∨ k = 9)) := by
    rintro ⟨h3, hk79⟩
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hall3 : ∀ v : Fin k, G.degree v = 3 := fun v => le_antisymm (h3 ▸ hleΔ v) (hdeg v)
    simp only [hall3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  have hkD_mem : (k, Δ) ∈ allKD := by
    simp only [allKD, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    omega
  let r := k - 1 - Δ
  have hr_cases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
  -- Canonicalize `G|_R` using pure-`Bool` `checkTFIso_{2,3,4}`
  let eR0 : Fin r ≃ {x : Fin k // x ∈ R} := (Fintype.equivFinOfCardEq (by simp [hR_card, r])).symm
  have hR_canon_aux : ∀ (r' : ℕ), (r' = 2 ∨ r' = 3 ∨ r' = 4) → (eR0 : Fin r' ≃ {x : Fin k // x ∈ R}) →
      ∃ (eR : Fin r' ≃ {x : Fin k // x ∈ R}) (rIdx : ℕ), rIdx < rCount r' ∧
        ∀ a b : Fin r', decide (G.Adj (eR a).val (eR b).val) = listAdj (canonTFEdges r' rIdx) a.val b.val := by
    intro r' hr'_cases eR0
    have hpairs_ok : checkPairsOk r' = true := by
      rcases hr'_cases with rfl | rfl | rfl
      · exact checkPairsOk_2
      · exact checkPairsOk_3
      · exact checkPairsOk_4
    simp only [checkPairsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_finRange, true_implies,
      beq_iff_eq, beq_eq_false_iff_ne] at hpairs_ok
    obtain ⟨⟨hpairs_lt, hpairs_uniq⟩, hpairs_cov⟩ := hpairs_ok
    let mask : ℕ := bitMask ((pairsOf r').zipIdx)
      (fun p => decide (G.Adj (eR0 p.1.1).val (eR0 p.1.2).val)) Prod.snd
    have hmask_lt : mask < 2 ^ (pairsOf r').length :=
      bitMask_lt_two_pow _ _ _ _ fun p hp => (hpairs_lt p hp).1
    have hmask_bit : ∀ p ∈ (pairsOf r').zipIdx,
        mask.testBit p.2 = decide (G.Adj (eR0 p.1.1).val (eR0 p.1.2).val) := by
      intro p hp
      rw [bitMask_testBit]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨q, hq, hadj, hidx⟩
        rcases hpairs_uniq p hp q hq with hne | ⟨h1, h2⟩
        · exact absurd hidx.symm hne
        · rwa [h1, h2]
      · intro hadj
        exact ⟨p, hp, hadj, rfl⟩
    have hmask_adj : ∀ a b : Fin r', maskAdj r' mask a b = decide (G.Adj (eR0 a).val (eR0 b).val) := by
      intro a b
      apply Bool.eq_iff_iff.mpr
      simp only [maskAdj, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq]
      constructor
      · rintro ⟨p, hp, hbit, hpair⟩
        rw [hmask_bit p hp, decide_eq_true_eq] at hbit
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [← h1, ← h2]
        · rw [← h1, ← h2]; exact hbit.symm
      · intro hadj
        have hab : a ≠ b := fun h => by subst h; exact G.loopless.irrefl _ hadj
        rcases hpairs_cov a b with heq | ⟨p, hp, hpair⟩
        · exact absurd heq hab
        · refine ⟨p, hp, ?_, hpair⟩
          rw [hmask_bit p hp, decide_eq_true_eq]
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rwa [h1, h2]
          · rw [h1, h2]; exact hadj.symm
    have htf_mask : isTFMask r' mask = true := by
      simp only [isTFMask, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        hmask_adj, decide_eq_false_iff_not]
      intro a _ b _ c _
      by_contra h; push Not at h
      exact htf _ _ _ ⟨h.1.1, h.1.2, h.2.symm⟩
    rcases hr'_cases with rfl | rfl | rfl
    · obtain ⟨π, idx, hidx, hπ⟩ := tf_iso_of_check checkPermsSurj_2 checkTFIso_2 hmask_lt htf_mask
      exact ⟨π.trans eR0, idx, hidx, fun a b => by rw [← hπ a b, hmask_adj]; exact decide_eq_decide.mpr Iff.rfl⟩
    · obtain ⟨π, idx, hidx, hπ⟩ := tf_iso_of_check checkPermsSurj_3 checkTFIso_3 hmask_lt htf_mask
      exact ⟨π.trans eR0, idx, hidx, fun a b => by rw [← hπ a b, hmask_adj]; exact decide_eq_decide.mpr Iff.rfl⟩
    · obtain ⟨π, idx, hidx, hπ⟩ := tf_iso_of_check checkPermsSurj_4 checkTFIso_4 hmask_lt htf_mask
      exact ⟨π.trans eR0, idx, hidx, fun a b => by rw [← hπ a b, hmask_adj]; exact decide_eq_decide.mpr Iff.rfl⟩
  obtain ⟨eR, rIdx, hrIdx, hR_adj⟩ := hR_canon_aux r hr_cases eR0
  -- Neighbor bitmask of `u ∈ N₀` in `R` along `eR`
  let nbrMask (u : {x : Fin k // x ∈ N₀}) : ℕ :=
    bitMask (List.finRange r) (fun w => decide (G.Adj u.val (eR w).val)) Fin.val
  have hnbrMask_bit : ∀ (u : {x : Fin k // x ∈ N₀}) (w : Fin r),
      (nbrMask u).testBit w.val = decide (G.Adj u.val (eR w).val) := by
    intro u w
    rw [bitMask_testBit]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    exact ⟨fun ⟨x, hx, hxw⟩ => (Fin.ext hxw) ▸ hx, fun h => ⟨w, h, rfl⟩⟩
  -- Sort `N₀` in nondecreasing order of `nbrMask`
  let eN0 : Fin Δ ≃ {x : Fin k // x ∈ N₀} := (Fintype.equivFinOfCardEq (by simp [hN0_card])).symm
  let permSort : Equiv.Perm (Fin Δ) := Tuple.sort (fun i => nbrMask (eN0 i))
  let eN : Fin Δ ≃ {x : Fin k // x ∈ N₀} := permSort.trans eN0
  let masks : List ℕ := (List.finRange Δ).map (fun i => nbrMask (eN i))
  have hmasks_sort : masks.Pairwise (· ≤ ·) := by
    have hmono : Monotone (fun i : Fin Δ => nbrMask (eN i)) := Tuple.monotone_sort (fun i => nbrMask (eN0 i))
    exact List.pairwise_map.mpr ((pairwise_lt_finRange Δ).imp fun {a b} h => hmono h.le)
  have hmasks_valid : ∀ m ∈ masks, m ∈ validMasks r rIdx Δ := by
    intro m hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    simp only [validMasks, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_true']
    have hlt : nbrMask (eN i) < 2 ^ r :=
      bitMask_lt_two_pow _ _ _ r fun w _ => w.isLt
    have hbits_card : ((List.range r).filter (fun w => (nbrMask (eN i)).testBit w)).length =
        (G.neighborFinset (eN i).val ∩ R).card := by
      rw [length_filter_range_eq_card_fin]
      refine Finset.card_bij (fun w _ => (eR w).val)
        (fun w hw => Finset.mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr
          (of_decide_eq_true (by simpa [hnbrMask_bit] using (Finset.mem_filter.mp hw).2)), (eR w).property⟩)
        (fun w₁ _ w₂ _ h => eR.injective (Subtype.ext h))
        (fun z hz => ⟨eR.symm ⟨z, (Finset.mem_inter.mp hz).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hnbrMask_bit]; simp [(G.mem_neighborFinset ..).mp (Finset.mem_inter.mp hz).1]⟩,
          by simp⟩)
    refine ⟨hlt, ⟨by rw [hbits_card]; exact (hNu_R _ (eN i).property).1,
                  by rw [hbits_card]; exact (hNu_R _ (eN i).property).2⟩, ?_⟩
    intro a ha b hb
    rw [← hR_adj ⟨a, ha.1⟩ ⟨b, hb.1⟩]
    simp only [decide_eq_false_iff_not]
    have ha' : G.Adj (eN i).val (eR ⟨a, ha.1⟩).val :=
      of_decide_eq_true (by rw [← hnbrMask_bit (eN i) ⟨a, ha.1⟩]; exact ha.2)
    have hb' : G.Adj (eN i).val (eR ⟨b, hb.1⟩).val :=
      of_decide_eq_true (by rw [← hnbrMask_bit (eN i) ⟨b, hb.1⟩]; exact hb.2)
    exact fun hab => htf _ _ _ ⟨ha', hab, hb'.symm⟩
  -- Build the normalizing equivalence `e : Fin k ≃ Fin k`
  let eFun (i : Fin k) : Fin k :=
    if h0 : i.val = 0 then v₀
    else if h1 : i.val ≤ Δ then (eN ⟨i.val - 1, by omega⟩).val
    else (eR ⟨i.val - Δ - 1, by omega⟩).val
  have he_inj : Function.Injective eFun := by
    intro i j hij
    dsimp [eFun] at hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · simp only [hi0, hj0, ↓reduceDIte] at hij
      split_ifs at hij with hj1
      · exact absurd (hij ▸ (eN ⟨j.val - 1, by omega⟩).property) hv0_not_N0
      · have := (eR ⟨j.val - Δ - 1, by omega⟩).property; simp [R, ← hij] at this
    · simp only [hi0, hj0, ↓reduceDIte] at hij
      split_ifs at hij with hi1
      · exact absurd (hij.symm ▸ (eN ⟨i.val - 1, by omega⟩).property) hv0_not_N0
      · have := (eR ⟨i.val - Δ - 1, by omega⟩).property; simp [R, hij] at this
    · simp only [hi0, hj0, ↓reduceDIte] at hij
      by_cases hi1 : i.val ≤ Δ <;> by_cases hj1 : j.val ≤ Δ
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        have h := congrArg Fin.val (eN.injective (Subtype.ext hij)); dsimp only at h; exact Fin.ext (by omega)
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        have h1 := (eN ⟨i.val - 1, by omega⟩).property
        have h2 := (eR ⟨j.val - Δ - 1, by omega⟩).property
        simp [R, ← hij, h1] at h2
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        have h1 := (eN ⟨j.val - 1, by omega⟩).property
        have h2 := (eR ⟨i.val - Δ - 1, by omega⟩).property
        simp [R, hij, h1] at h2
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        have h := congrArg Fin.val (eR.injective (Subtype.ext hij)); dsimp only at h; exact Fin.ext (by omega)
  let e : Fin k ≃ Fin k := Equiv.ofBijective eFun (Finite.injective_iff_bijective.mp he_inj)
  have he0 : ∀ i : Fin k, i.val = 0 → e i = v₀ := fun i hi0 => by
    change eFun i = v₀; simp [eFun, hi0]
  have heN : ∀ (i : Fin k) (hi0 : i.val ≠ 0) (hi1 : i.val ≤ Δ),
      e i = (eN ⟨i.val - 1, by omega⟩).val := fun i hi0 hi1 => by
    change eFun i = _; simp [eFun, hi0, hi1]
  have heR : ∀ (i : Fin k) (hi0 : i.val ≠ 0) (hi1 : ¬ i.val ≤ Δ),
      e i = (eR ⟨i.val - Δ - 1, by omega⟩).val := fun i hi0 hi1 => by
    change eFun i = _; simp [eFun, hi0, hi1]
  -- Show `G` pulled back along `e` matches `normAdj k Δ rIdx masks`
  have hnorm_adj : ∀ u v : Fin k, decide (G.Adj (e u) (e v)) = normAdj k Δ rIdx masks u.val v.val := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [normAdj]
    have hval_ne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    dsimp only [normAdj]
    simp only [beq_iff_eq, hval_ne, ↓reduceIte]
    by_cases hu0 : u.val = 0
    · have hv0 : v.val ≠ 0 := by omega
      rw [he0 u hu0]
      simp only [hu0, ↓reduceIte]
      by_cases hv1 : v.val ≤ Δ
      · rw [heN v hv0 hv1]
        have h1 : 1 ≤ v.val ∧ v.val ≤ Δ := by omega
        have hadj : G.Adj v₀ (eN ⟨v.val - 1, by omega⟩).val :=
          (G.mem_neighborFinset v₀ _).mp (eN ⟨v.val - 1, by omega⟩).property
        simp [h1, hadj]
      · rw [heR v hv0 hv1]
        have hnot : ¬ (1 ≤ v.val ∧ v.val ≤ Δ) := by omega
        have hmem := (eR ⟨v.val - Δ - 1, by omega⟩).property
        simp only [R, Finset.mem_sdiff, N₀, SimpleGraph.mem_neighborFinset] at hmem
        simp only [hnot, hmem.2, decide_false]
    · by_cases hv0 : v.val = 0
      · rw [he0 v hv0]
        simp only [hu0, hv0, ↓reduceIte]
        by_cases hu1 : u.val ≤ Δ
        · rw [heN u hu0 hu1]
          have h1 : 1 ≤ u.val ∧ u.val ≤ Δ := by omega
          have hadj : G.Adj (eN ⟨u.val - 1, by omega⟩).val v₀ :=
            ((G.mem_neighborFinset v₀ _).mp (eN ⟨u.val - 1, by omega⟩).property).symm
          simp [h1, hadj]
        · rw [heR u hu0 hu1]
          have hnot : ¬ (1 ≤ u.val ∧ u.val ≤ Δ) := by omega
          have hmem := (eR ⟨u.val - Δ - 1, by omega⟩).property
          simp only [R, Finset.mem_sdiff, N₀, SimpleGraph.mem_neighborFinset] at hmem
          have hna : ¬ G.Adj (eR ⟨u.val - Δ - 1, by omega⟩).val v₀ := fun h => hmem.2 h.symm
          simp only [hnot, hna, decide_false]
      · simp only [hu0, hv0, ↓reduceIte]
        by_cases hu1 : u.val ≤ Δ <;> by_cases hv1 : v.val ≤ Δ
        · rw [heN u hu0 hu1, heN v hv0 hv1]
          simp only [hu1, hv1, and_self, ↓reduceIte, decide_eq_false_iff_not]
          exact hN0_indep _ (eN _).property _ (eN _).property
        · rw [heN u hu0 hu1, heR v hv0 hv1]
          simp only [hu1, hv1, v.isLt, and_false, and_true, ↓reduceIte]
          have hget : masks.getD (u.val - 1) 0 = nbrMask (eN ⟨u.val - 1, by omega⟩) := by
            have hlen : u.val - 1 < masks.length := by simp [masks]; omega
            rw [List.getD_eq_getElem _ _ hlen]; simp [masks]
          rw [hget, hnbrMask_bit (eN ⟨u.val - 1, by omega⟩) ⟨v.val - Δ - 1, by omega⟩]
        · rw [heR u hu0 hu1, heN v hv0 hv1]
          simp only [hu1, hv1, u.isLt, v.isLt, and_true, ↓reduceIte]
          have hget : masks.getD (v.val - 1) 0 = nbrMask (eN ⟨v.val - 1, by omega⟩) := by
            have hlen : v.val - 1 < masks.length := by simp [masks]; omega
            rw [List.getD_eq_getElem _ _ hlen]; simp [masks]
          rw [hget, hnbrMask_bit (eN ⟨v.val - 1, by omega⟩) ⟨u.val - Δ - 1, by omega⟩]
          simp only [decide_eq_decide]; exact G.adj_comm _ _
        · rw [heR u hu0 hu1, heR v hv0 hv1]
          simp only [hu1, hv1, u.isLt, v.isLt, false_and, and_self, ↓reduceIte]
          exact hR_adj ⟨u.val - Δ - 1, by omega⟩ ⟨v.val - Δ - 1, by omega⟩
  -- Invoke `checkAllNormalized_true` to extract the verified supereulerian witness `es`
  have hmem_nd : masks ∈ nondecTuples (validMasks r rIdx Δ) Δ :=
    mem_nondecTuples (by simp [masks]) hmasks_valid hmasks_sort
      (List.Pairwise.filter _ List.pairwise_lt_range)
  have hcheck := checkAllNormalized_true
  simp only [checkAllNormalized, checkKDR, checkOneTuple, List.all_eq_true, List.mem_range] at hcheck
  have hcase := hcheck (k, Δ) hkD_mem rIdx hrIdx masks hmem_nd
  have hdegs_ok : (List.range r).all (fun j =>
      let d := (List.range k).countP (normAdj k Δ rIdx masks (Δ + 1 + j))
      decide (3 ≤ d ∧ d ≤ Δ)) = true := by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro j hj
    have hlt : Δ + 1 + j < k := by omega
    have hcnt : (List.range k).countP (normAdj k Δ rIdx masks (Δ + 1 + j)) =
        G.degree (e ⟨Δ + 1 + j, hlt⟩) := by
      rw [← G.card_neighborFinset_eq_degree, List.countP_eq_length_filter, length_filter_range_eq_card_fin]
      refine Finset.card_bij (fun v _ => e v)
        (fun v hv => (G.mem_neighborFinset ..).mpr
          (of_decide_eq_true (by simpa [hnorm_adj ⟨Δ + 1 + j, hlt⟩ v] using (Finset.mem_filter.mp hv).2)))
        (fun _ _ _ _ h => e.injective h)
        (fun z hz => ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hnorm_adj ⟨Δ + 1 + j, hlt⟩ (e.symm z)]; simp [(G.mem_neighborFinset ..).mp hz]⟩, e.apply_symm_apply z⟩)
    rw [hcnt]
    exact ⟨hdeg _, hleΔ _⟩
  dsimp only at hcase
  rw [if_pos (by simpa only [List.all_eq_true, List.mem_range] using hdegs_ok)] at hcase
  cases hlook : lookupWitness k Δ rIdx masks with
  | none => rw [hlook] at hcase; simp at hcase
  | some es =>
    rw [hlook] at hcase
    simp only [checkWitness, Bool.and_eq_true, List.all_eq_true] at hcase
    obtain ⟨⟨hes_sub, hes_even⟩, hes_bfs⟩ := hcase
    -- Build `E'` on `Fin k` from `es`, then transport back along `e.symm`
    let E' : SimpleGraph (Fin k) :=
      { Adj := fun u v => u ≠ v ∧ listAdj es u.val v.val = true
        symm := ⟨fun u v ⟨hne, h⟩ => ⟨hne.symm, by
          simp only [listAdj, List.any_eq_true] at h ⊢
          obtain ⟨p, hp, h'⟩ := h; exact ⟨p, hp, by simp_all [Bool.or_eq_true, Bool.and_eq_true, or_comm]⟩⟩⟩
        loopless := ⟨fun u h => h.1 rfl⟩ }
    have : DecidableRel E'.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ listAdj es u.val v.val = true))
    have hE'_sub : ∀ u v : Fin k, E'.Adj u v → G.Adj (e u) (e v) := by
      intro u v ⟨_, hadj⟩
      simp only [listAdj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
      obtain ⟨p, hp, hcasep⟩ := hadj
      have hpf := hes_sub p hp
      simp only [decide_eq_true_eq] at hpf
      rcases hcasep with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hna := hpf.2; rw [h1, h2, ← hnorm_adj u v] at hna; exact of_decide_eq_true hna
      · have hna := hpf.2; rw [h1, h2, ← hnorm_adj v u] at hna; exact (of_decide_eq_true hna).symm
    have hE'_conn : E'.Connected := bfsReach_sound hkpos es (List.all_eq_true.mpr hes_bfs)
    have hE'_even : ∀ u : Fin k, Even (E'.degree u) := by
      intro u
      have h1 := hes_even u.val (List.mem_range.mpr u.isLt)
      simp only [beq_iff_eq] at h1
      have hdeg_eq : E'.degree u = (List.range k).countP (fun v => listAdj es u.val v) := by
        rw [← E'.card_neighborFinset_eq_degree, List.countP_eq_length_filter, length_filter_range_eq_card_fin]
        -- Note `listAdj es u.val u.val = false` because every `(a, b) ∈ es` has `a < b`
        have hno_loop : listAdj es u.val u.val = false := by
          simp only [listAdj, List.any_eq_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, not_or, not_and]
          intro p hp
          have hlt := (hes_sub p hp).1
          simp only [decide_eq_true_eq] at hlt
          exact ⟨fun h1 h2 => by omega, fun h1 h2 => by omega⟩
        congr 1; ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, E']
        exact ⟨fun h => h.2, fun h => ⟨fun heq => by subst heq; rw [hno_loop] at h; simp at h, h⟩⟩
      rw [hdeg_eq]; exact Nat.even_iff.mpr h1
    -- Transport `E'` back along `e.symm` to a subgraph `E ≤ G`
    let E : SimpleGraph (Fin k) := SimpleGraph.comap e.symm E'
    refine ⟨E, inferInstance,
      fun u v h => by simpa [E, Equiv.apply_symm_apply] using hE'_sub (e.symm u) (e.symm v) h, ?_, ?_⟩
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨e ⟨0, hkpos⟩, fun v => ?_⟩
      obtain ⟨p⟩ := hE'_conn ⟨0, hkpos⟩ (e.symm v)
      have hp : E.Reachable (e ⟨0, hkpos⟩) (e (e.symm v)) :=
        ⟨p.map ⟨e, fun {a b} hab => by simpa [E] using hab⟩⟩
      simpa using hp
    · intro u
      have hdeg_iso : E.degree u = E'.degree (e.symm u) := by
        rw [← E.card_neighborFinset_eq_degree, ← E'.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun v _ => e.symm v)
          (fun v hv => (E'.mem_neighborFinset ..).mpr ((E.mem_neighborFinset ..).mp hv))
          (fun _ _ _ _ h => e.symm.injective h)
          (fun w hw => ⟨e w, (E.mem_neighborFinset ..).mpr (by simpa [E] using (E'.mem_neighborFinset ..).mp hw), e.symm_apply_apply w⟩)
      rw [hdeg_iso]; exact hE'_even (e.symm u)

/-! ### Section 5: Supereulerian → `ℤ₂ × ℤ₂`-flow (`walkXor`), main `n ≤ 9` theorem, and Eulerian orientation -/

private def walkXor {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → V → V → Bool
  | _, _, .nil => fun _ _ => false
  | a, _, .cons (v := b) _ rest => fun x y =>
      xor (decide ((x = a ∧ y = b) ∨ (x = b ∧ y = a))) (walkXor rest x y)

private lemma walkXor_symm {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (x y : V) : walkXor p x y = walkXor p y x := by
  induction p with
  | nil => rfl
  | @cons a b c _ rest ih =>
    simp only [walkXor, ih]
    congr 1; simp [and_comm, or_comm]

private lemma walkXor_loopless {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (x : V) : walkXor p x x = false := by
  induction p with
  | nil => rfl
  | @cons a b c h _ ih =>
    have hne : a ≠ b := h.ne
    simp only [walkXor, ih, Bool.xor_false, decide_eq_false_iff_not]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hne rfl

private lemma walkXor_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) {x y : V} (h : walkXor p x y = true) : G.Adj x y := by
  induction p with
  | nil => simp [walkXor] at h
  | @cons a b c hadj rest ih =>
    by_cases h1 : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · simp only [walkXor, h1, decide_false, Bool.false_xor] at h
      exact ih h

private lemma walkXor_deg_parity {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (x : V) :
    (∑ y : V, (if walkXor p x y = true then 1 else 0)) % 2 =
      if (decide (x = u) != decide (x = v)) then 1 else 0 := by
  induction p with
  | nil => simp [walkXor]
  | @cons a b c hadj rest ih =>
    have hne : a ≠ b := hadj.ne
    have hflip : ∀ (f : V → Bool) (z : V),
        (∑ y : V, (if xor (decide (y = z)) (f y) = true then 1 else 0)) % 2 =
          ((∑ y : V, (if f y = true then 1 else 0)) + 1) % 2 := by
      intro f z
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z),
          ← Finset.add_sum_erase _ (fun y => if f y = true then 1 else 0) (Finset.mem_univ z)]
      have hr : ∑ y ∈ Finset.univ.erase z, (if xor (decide (y = z)) (f y) = true then 1 else 0) =
          ∑ y ∈ Finset.univ.erase z, (if f y = true then 1 else 0) :=
        Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_erase.mp hy).1]
      rw [hr]; cases f z <;> simp <;> omega
    by_cases hxa : x = a
    · subst hxa
      have heq : (fun y => walkXor (.cons hadj rest) x y) =
          fun y => xor (decide (y = b)) (walkXor rest x y) := by
        funext y; simp [walkXor, hne]
      rw [show (∑ y : V, if walkXor (.cons hadj rest) x y = true then 1 else 0) =
            ∑ y : V, if xor (decide (y = b)) (walkXor rest x y) = true then 1 else 0 from
            Finset.sum_congr rfl fun y _ => by rw [congrFun heq y]]
      rw [hflip, Nat.add_mod, ih]
      by_cases hxc : x = c
      · subst hxc; simp [hne]
      · simp [hne, hxc]
    · by_cases hxb : x = b
      · subst hxb
        have heq : (fun y => walkXor (.cons hadj rest) x y) =
            fun y => xor (decide (y = a)) (walkXor rest x y) := by
          funext y; simp [walkXor, hne.symm]
        rw [show (∑ y : V, if walkXor (.cons hadj rest) x y = true then 1 else 0) =
              ∑ y : V, if xor (decide (y = a)) (walkXor rest x y) = true then 1 else 0 from
              Finset.sum_congr rfl fun y _ => by rw [congrFun heq y]]
        rw [hflip, Nat.add_mod, ih]
        by_cases hxc : x = c
        · subst hxc; simp [hxa]
        · simp [hxa, hxc]
      · have heq : (fun y => walkXor (.cons hadj rest) x y) = fun y => walkXor rest x y := by
          funext y; simp [walkXor, hxa, hxb]
        rw [show (∑ y : V, if walkXor (.cons hadj rest) x y = true then 1 else 0) =
              ∑ y : V, if walkXor rest x y = true then 1 else 0 from
              Finset.sum_congr rfl fun y _ => by rw [congrFun heq y]]
        rw [ih]; simp [hxa, hxb]

private lemma fourFlow_of_supereulerian {k : ℕ}
    (G E₁ : SimpleGraph (Fin k)) [DecidableRel G.Adj] [DecidableRel E₁.Adj]
    (hsub : E₁ ≤ G) (hconn : E₁.Connected) (heven : ∀ u, Even (E₁.degree u)) :
    HasZ2xZ2Flow (fun u v => if G.Adj u v then 1 else 0) := by
  -- For each unordered edge `(u, v)` (`u < v`) of `G \ E₁`, pick a walk in `E₁` from `u` to `v`
  -- and form its fundamental even subgraph `cyc u v`
  let extras : Finset (Fin k × Fin k) :=
    Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ ¬ E₁.Adj p.1 p.2
  let cyc (p : Fin k × Fin k) (x y : Fin k) : Bool :=
    xor (decide ((x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1)))
      (walkXor (hconn p.1 p.2).some x y)
  have hcyc_sym : ∀ p x y, cyc p x y = cyc p y x := fun p x y => by
    dsimp [cyc]; rw [walkXor_symm]; congr 1; simp [and_comm, or_comm]
  have hcyc_loop : ∀ p ∈ extras, ∀ x, cyc p x x = false := fun p hp x => by
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2.1
    simp only [cyc, walkXor_loopless, Bool.xor_false, decide_eq_false_iff_not]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact absurd (h1.symm.trans h2) (ne_of_lt hlt)
    · exact absurd (h2.symm.trans h1) (ne_of_lt hlt)
  have hcyc_adj : ∀ p ∈ extras, ∀ x y, cyc p x y = true → G.Adj x y := fun p hp x y h => by
    have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2.2.1
    by_cases h1 : (x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · simp only [cyc, h1, decide_false, Bool.false_xor] at h
      exact hsub (walkXor_adj _ h)
  have hcyc_even : ∀ p ∈ extras, ∀ x, (∑ y : Fin k, if cyc p x y = true then 1 else 0) % 2 = 0 := by
    intro p hp x
    have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2.1
    have hw := walkXor_deg_parity (hconn p.1 p.2).some x
    have hflip : ∀ (f : Fin k → Bool) (z : Fin k),
        (∑ y : Fin k, if xor (decide (y = z)) (f y) = true then 1 else 0) % 2 =
          ((∑ y : Fin k, if f y = true then 1 else 0) + 1) % 2 := by
      intro f z
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z),
          ← Finset.add_sum_erase _ (fun y => if f y = true then 1 else 0) (Finset.mem_univ z)]
      have hr : ∑ y ∈ Finset.univ.erase z, (if xor (decide (y = z)) (f y) = true then 1 else 0) =
          ∑ y ∈ Finset.univ.erase z, (if f y = true then 1 else 0) :=
        Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_erase.mp hy).1]
      rw [hr]; cases f z <;> simp <;> omega
    by_cases hx1 : x = p.1
    · subst hx1
      have heq : (fun y => cyc p p.1 y) = fun y => xor (decide (y = p.2)) (walkXor (hconn p.1 p.2).some p.1 y) := by
        funext y; simp [cyc, hne]
      rw [show (∑ y : Fin k, if cyc p p.1 y = true then 1 else 0) =
            ∑ y : Fin k, if xor (decide (y = p.2)) (walkXor (hconn p.1 p.2).some p.1 y) = true then 1 else 0 from
            Finset.sum_congr rfl fun y _ => by rw [congrFun heq y]]
      rw [hflip, Nat.add_mod, hw]; simp [hne]
    · by_cases hx2 : x = p.2
      · subst hx2
        have heq : (fun y => cyc p p.2 y) = fun y => xor (decide (y = p.1)) (walkXor (hconn p.1 p.2).some p.2 y) := by
          funext y; simp [cyc, hne.symm]
        rw [show (∑ y : Fin k, if cyc p p.2 y = true then 1 else 0) =
              ∑ y : Fin k, if xor (decide (y = p.1)) (walkXor (hconn p.1 p.2).some p.2 y) = true then 1 else 0 from
              Finset.sum_congr rfl fun y _ => by rw [congrFun heq y]]
        rw [hflip, Nat.add_mod, hw]; simp [hx1]
      · have heq : (fun y => cyc p x y) = fun y => walkXor (hconn p.1 p.2).some x y := by
          funext y; simp [cyc, hx1, hx2]
        rw [show (∑ y : Fin k, if cyc p x y = true then 1 else 0) =
              ∑ y : Fin k, if walkXor (hconn p.1 p.2).some x y = true then 1 else 0 from
              Finset.sum_congr rfl fun y _ => by rw [congrFun heq y]]
        rw [hw]; simp [hx1, hx2]
  -- XOR all `cyc p` over `p ∈ extras` to get `E₂ : Fin k → Fin k → Bool`
  let E₂ (x y : Fin k) : Bool :=
    ((extras.filter fun p => cyc p x y = true).card % 2) == 1
  have hE₂_sym : ∀ x y, E₂ x y = E₂ y x := fun x y => by
    simp only [E₂, hcyc_sym]
  have hE₂_loop : ∀ x, E₂ x x = false := fun x => by
    have : extras.filter (fun p => cyc p x x = true) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p hp => by simp [hcyc_loop p hp x]
    simp [E₂, this]
  have hE₂_adj : ∀ x y, E₂ x y = true → G.Adj x y := fun x y h => by
    simp only [E₂, beq_iff_eq] at h
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (extras.filter fun p => cyc p x y = true).card)
    exact hcyc_adj p (Finset.mem_filter.mp hp).1 x y (Finset.mem_filter.mp hp).2
  have hE₂_cov : ∀ x y, G.Adj x y → ¬ E₁.Adj x y → E₂ x y = true := by
    intro x y hadj hnot1
    wlog hlt : x < y generalizing x y
    · rw [hE₂_sym]; exact this y x hadj.symm (fun h => hnot1 h.symm) (lt_of_le_of_ne (not_lt.mp hlt) hadj.ne.symm)
    have hmem : (x, y) ∈ extras := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj, hnot1⟩
    have hfilt : extras.filter (fun p => cyc p x y = true) = {(x, y)} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hc⟩
        have hwx : walkXor (hconn p.1 p.2).some x y = false := by
          by_contra h; simp only [Bool.not_eq_false] at h; exact hnot1 (walkXor_adj _ h)
        simp only [cyc, hwx, Bool.xor_false, decide_eq_true_eq] at hc
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1.symm h2.symm
        · have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2.1; omega
      · rintro rfl
        have hwx : walkXor (hconn x y).some x y = false := by
          by_contra h; simp only [Bool.not_eq_false] at h; exact hnot1 (walkXor_adj _ h)
        exact ⟨hmem, by simp [cyc, hwx]⟩
    simp [E₂, hfilt]
  have hE₂_even : ∀ x, Even (∑ y : Fin k, if E₂ x y = true then 1 else 0) := by
    intro x
    rw [Nat.even_iff]
    have hmod_sum : ∀ {α : Type} [DecidableEq α] (S : Finset α) (g : α → ℕ),
        (∑ y ∈ S, g y % 2) % 2 = (∑ y ∈ S, g y) % 2 := by
      intro α _ S g; induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, ih]; omega
    have h1 : (∑ y : Fin k, if E₂ x y = true then 1 else 0) % 2 =
        (∑ y : Fin k, (extras.filter fun p => cyc p x y = true).card) % 2 := by
      rw [← hmod_sum (Finset.univ : Finset (Fin k)) (fun y : Fin k => (extras.filter fun p => cyc p x y = true).card)]
      congr 1; refine Finset.sum_congr rfl fun y _ => ?_
      dsimp [E₂]; rcases Nat.mod_two_eq_zero_or_one ((extras.filter fun p => cyc p x y = true).card) with h | h <;> simp [h]
    rw [h1]
    have hswap : ∑ y : Fin k, (extras.filter fun p => cyc p x y = true).card =
        ∑ p ∈ extras, ∑ y : Fin k, if cyc p x y = true then 1 else 0 := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap, ← hmod_sum extras (fun p => ∑ y : Fin k, if cyc p x y = true then 1 else 0)]
    have hz : ∑ p ∈ extras, (∑ y : Fin k, if cyc p x y = true then 1 else 0) % 2 = 0 :=
      Finset.sum_eq_zero fun p hp => hcyc_even p hp x
    rw [hz]
  -- Combine `E₁` and `E₂` into `(c₁, c₂, c₃)`
  let c₁ (u v : Fin k) : ℕ := if E₁.Adj u v ∧ E₂ u v = false then 1 else 0
  let c₂ (u v : Fin k) : ℕ := if ¬ E₁.Adj u v ∧ E₂ u v = true then 1 else 0
  let c₃ (u v : Fin k) : ℕ := if E₁.Adj u v ∧ E₂ u v = true then 1 else 0
  refine ⟨c₁, c₂, c₃, ?_, ?_, ?_, ?_⟩
  · intro u v; refine ⟨?_, ?_, ?_⟩ <;> simp only [c₁, c₂, c₃, E₁.adj_comm u v, hE₂_sym u v]
  · intro u; simp [c₁, c₂, c₃, hE₂_loop u]
  · intro u v; dsimp [c₁, c₂, c₃]
    by_cases h1 : E₁.Adj u v <;> cases h2 : E₂ u v
    · simp [h1, hsub h1]
    · simp [h1, hsub h1]
    · by_cases hadj : G.Adj u v
      · exfalso; have hcov2 := hE₂_cov u v hadj h1; rw [h2] at hcov2; exact Bool.false_ne_true hcov2
      · simp [h1, hadj]
    · simp [h1, hE₂_adj u v h2]
  · intro u
    have h1 : ∑ v : Fin k, (c₁ u v + c₃ u v) = E₁.degree u := by
      rw [degree_eq_sum_ite]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp [c₁, c₃]; by_cases h : E₁.Adj u v <;> cases E₂ u v <;> simp [h]
    have h2 : ∑ v : Fin k, (c₂ u v + c₃ u v) = ∑ v : Fin k, if E₂ u v = true then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp [c₂, c₃]; by_cases h : E₁.Adj u v <;> cases E₂ u v <;> simp [h]
    exact ⟨by rw [h1]; exact heven u, by rw [h2]; exact hE₂_even u⟩

/-- Main multigraph theorem: every bridgeless loopless multigraph on `n ≤ 9` vertices
    admits a nowhere-zero `ℤ₂ × ℤ₂`-flow. -/
private theorem fourFlow_fin : ∀ (n : ℕ), n ≤ 9 →
    ∀ (w : Fin n → Fin n → ℕ), MultiBridgeless w → HasZ2xZ2Flow w := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro hn w
    induction hw_tot : totalWeight w using Nat.strong_induction_on generalizing w with
    | h tw ih_w =>
      intro hw
      have ih_vert : ∀ {W : Type} [Fintype W] [DecidableEq W] (w' : W → W → ℕ),
          Fintype.card W < Fintype.card (Fin n) → MultiBridgeless w' → HasZ2xZ2Flow w' := by
        intro W _ _ w' hlt hw'
        rw [Fintype.card_fin] at hlt
        let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
        exact HasZ2xZ2Flow.of_equiv e (ih_n (Fintype.card W) hlt (by omega) _ (hw'.of_equiv e))
      -- 1. Parallel edge (`w u v ≥ 2`)
      by_cases hpar : ∃ u v : Fin n, 2 ≤ w u v
      · obtain ⟨u, v, h2⟩ := hpar
        have huv : u ≠ v := fun h => by subst h; rw [hw.2.1] at h2; omega
        exact parallel_edge_lift w hw u v huv h2
          (fun w' hlt' hw' => ih_w (totalWeight w') (hw_tot ▸ hlt') w' rfl hw') ih_vert
      push Not at hpar
      have hsimple : ∀ u v, w u v ≤ 1 := fun u v => by have := hpar u v; omega
      -- 2. Degree 0 vertex
      by_cases hdeg0 : ∃ v : Fin n, ∑ u : Fin n, w v u = 0
      · obtain ⟨v, hv0⟩ := hdeg0
        exact deg0_drop_lift w hw v hv0 ih_vert
      -- 3. Degree 2 vertex
      by_cases hdeg2 : ∃ v : Fin n, ∑ u : Fin n, w v u = 2
      · obtain ⟨v, hv2⟩ := hdeg2
        let nbrs := Finset.univ.filter fun u : Fin n => w v u = 1
        have hncard : nbrs.card = 2 := by
          have : ∑ u : Fin n, w v u = nbrs.card := by
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun u _ => by have := hsimple v u; split_ifs <;> omega
          omega
        obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hncard
        have hva : w v a = 1 := (Finset.mem_filter.mp (show a ∈ nbrs by rw [hpair]; simp)).2
        have hvb : w v b = 1 := (Finset.mem_filter.mp (show b ∈ nbrs by rw [hpair]; simp)).2
        have hva_ne : v ≠ a := fun h => by subst h; rw [hw.2.1] at hva; omega
        have hvb_ne : v ≠ b := fun h => by subst h; rw [hw.2.1] at hvb; omega
        have hrest : ∀ x, x ≠ a → x ≠ b → w v x = 0 := fun x hxa hxb => by
          by_contra hne
          have h1 : w v x = 1 := by have := hsimple v x; omega
          have : x ∈ nbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          rw [hpair] at this; simp [hxa, hxb] at this
        exact deg2_suppress_lift w hw v a b hab hva_ne hvb_ne hva hvb hrest ih_vert
      -- 4. Triangle `(v₀, v₁, v₂)`
      by_cases htri : ∃ v₀ v₁ v₂ : Fin n, w v₀ v₁ = 1 ∧ w v₁ v₂ = 1 ∧ w v₂ v₀ = 1
      · obtain ⟨v₀, v₁, v₂, h01, h12, h20⟩ := htri
        have hn01 : v₀ ≠ v₁ := fun h => by subst h; rw [hw.2.1] at h01; omega
        have hn12 : v₁ ≠ v₂ := fun h => by subst h; rw [hw.2.1] at h12; omega
        have hn20 : v₂ ≠ v₀ := fun h => by subst h; rw [hw.2.1] at h20; omega
        exact triangle_contraction_lift w hw v₀ v₁ v₂ hn01 hn12 hn20 h01 h12 h20 ih_vert
      -- 5. Base case: simple, triangle-free, `δ ≥ 3`, `n ≤ 9`
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · exact ⟨fun u _ => Fin.elim0 u, fun u _ => Fin.elim0 u, fun u _ => Fin.elim0 u,
               fun u => Fin.elim0 u, fun u => Fin.elim0 u, fun u => Fin.elim0 u, fun u => Fin.elim0 u⟩
      let G : SimpleGraph (Fin n) :=
        { Adj := fun u v => w u v = 1
          symm := ⟨fun u v h => by rw [hw.1]; exact h⟩
          loopless := ⟨fun u h => by rw [hw.2.1] at h; omega⟩ }
      have hw_eq : w = fun u v => if G.Adj u v then 1 else 0 := by
        funext u v; dsimp [G]; have := hsimple u v; split_ifs <;> omega
      have htf : ∀ a b c : Fin n, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) := by
        intro a b c ⟨h1, h2, h3⟩; exact htri ⟨a, b, c, h1, h2, h3⟩
      have hdeg3 : ∀ v : Fin n, 3 ≤ G.degree v := by
        intro v
        have hdeq : G.degree v = ∑ u : Fin n, w v u := by
          rw [degree_eq_sum_ite]
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp [G]; have := hsimple v u; split_ifs <;> omega
        rw [hdeq]
        have h0 : ∑ u : Fin n, w v u ≠ 0 := fun h => hdeg0 ⟨v, h⟩
        have h1 : ∑ u : Fin n, w v u ≠ 1 := fun h => deg1_impossible w hw v h
        have h2 : ∑ u : Fin n, w v u ≠ 2 := fun h => hdeg2 ⟨v, h⟩
        omega
      have hn6 : 6 ≤ n := tf_minDeg3_card_ge_six G htf hdeg3 hn_pos
      obtain ⟨E₁, _, hsub, hconn, heven⟩ := supereulerian_of_tf_minDeg3 hn6 hn G htf hdeg3
      rw [hw_eq]
      exact fourFlow_of_supereulerian G E₁ hsub hconn heven

/-! ### Section 6: Orienting an Eulerian simple graph via cycle peeling -/

section ClassicalBridge
open scoped Classical

private lemma orient_eulerian {V : Type*} [Fintype V] [DecidableEq V]
    (E : SimpleGraph V) [DecidableRel E.Adj] (heven : ∀ u, Even (E.degree u)) :
    ∃ B : V → V → Bool,
      (∀ u v, B u v = true → E.Adj u v ∧ B v u = false) ∧
      (∀ u v, E.Adj u v → B u v = true ∨ B v u = true) ∧
      (∀ u, (∑ v : V, (if B u v = true then 1 else 0 : ℤ)) =
        ∑ v : V, (if B v u = true then 1 else 0 : ℤ)) := by
  induction hm : E.edgeFinset.card using Nat.strong_induction_on generalizing E with
  | h m ih =>
    by_cases hempty : E.edgeFinset = ∅
    · refine ⟨fun _ _ => false, fun _ _ h => by simp at h, fun u v h => ?_, fun _ => by simp⟩
      have : s(u, v) ∈ E.edgeFinset := E.mem_edgeFinset.mpr h
      rw [hempty] at this; simp at this
    · obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      rcases e0 with ⟨u₀, v₀⟩
      have huv0 : E.Adj u₀ v₀ := E.mem_edgeFinset.mp he0
      -- Extend a non-backtracking walk `seq : ℕ → V` starting `u₀, v₀, ...`
      have hnext : ∀ (prev cur : V), E.Adj prev cur → ∃ nxt, nxt ≠ prev ∧ E.Adj cur nxt := by
        intro prev cur hpc
        have hmem : prev ∈ E.neighborFinset cur := (E.mem_neighborFinset cur prev).mpr hpc.symm
        have hpos : 1 ≤ E.degree cur := by
          rw [← E.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨prev, hmem⟩
        have hge2 : 2 ≤ (E.neighborFinset cur).card := by
          rw [E.card_neighborFinset_eq_degree]
          rcases heven cur with ⟨r, hr⟩; omega
        obtain ⟨nxt, hnxt⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hmem]; omega : 0 < ((E.neighborFinset cur).erase prev).card)
        exact ⟨nxt, (Finset.mem_erase.mp hnxt).1, (E.mem_neighborFinset cur nxt).mp (Finset.mem_erase.mp hnxt).2⟩
      let step : ℕ → V × V :=
        Nat.rec (u₀, v₀) fun _ p =>
          if h : E.Adj p.1 p.2 then (p.2, Classical.choose (hnext p.1 p.2 h)) else (p.2, p.2)
      have hstep_adj : ∀ n, E.Adj (step n).1 (step n).2 := by
        intro n; induction n with
        | zero => exact huv0
        | succ n ihs =>
          change E.Adj (if h : E.Adj (step n).1 (step n).2 then ((step n).2, Classical.choose (hnext _ _ h)) else ((step n).2, (step n).2)).1
                       (if h : E.Adj (step n).1 (step n).2 then ((step n).2, Classical.choose (hnext _ _ h)) else ((step n).2, (step n).2)).2
          simp only [ihs, ↓reduceDIte]
          exact (Classical.choose_spec (hnext _ _ ihs)).2
      have hstep_ne : ∀ n, (step (n + 1)).2 ≠ (step n).1 := by
        intro n
        change (if h : E.Adj (step n).1 (step n).2 then ((step n).2, Classical.choose (hnext _ _ h)) else ((step n).2, (step n).2)).2 ≠ (step n).1
        simp only [hstep_adj n, ↓reduceDIte]
        exact (Classical.choose_spec (hnext _ _ (hstep_adj n))).1
      have hstep_fst : ∀ n, (step (n + 1)).1 = (step n).2 := fun n => by
        change (if h : E.Adj (step n).1 (step n).2 then ((step n).2, Classical.choose (hnext _ _ h)) else ((step n).2, (step n).2)).1 = (step n).2
        simp [hstep_adj n]
      let seq (n : ℕ) : V := (step n).1
      have hseq_adj : ∀ n, E.Adj (seq n) (seq (n + 1)) := fun n => by
        simpa [seq, hstep_fst] using hstep_adj n
      have hseq_ne2 : ∀ n, seq (n + 2) ≠ seq n := fun n => by
        simpa [seq, hstep_fst] using hstep_ne n
      -- First repeat `j` with `∃ i < j, seq i = seq j`
      have hrep : ∃ j, ∃ i < j, seq i = seq j := by
        obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨b, a, h, heq⟩
        · exact ⟨a, b, h, heq.symm⟩
      let j := Nat.find hrep
      obtain ⟨i, hij, hseq_ij⟩ := Nat.find_spec hrep
      have hdistinct : ∀ a b, i ≤ a → a < b → b < j → seq a ≠ seq b := fun a b _ hab hbj heq =>
        Nat.find_min hrep hbj ⟨a, hab, heq⟩
      have hlen3 : i + 3 ≤ j := by
        by_contra hlt
        have h1 : j ≠ i + 1 := fun h => (hseq_adj i).ne (h ▸ hseq_ij)
        have h2 : j ≠ i + 2 := fun h => hseq_ne2 i (h ▸ hseq_ij.symm)
        omega
      -- Orient the cycle `seq i → seq (i+1) → ... → seq j (= seq i)`
      let cycB (u v : V) : Bool :=
        decide (∃ t ∈ Finset.Ico i j, seq t = u ∧ seq (t + 1) = v)
      have hcyc_adj : ∀ u v, cycB u v = true → E.Adj u v := by
        intro u v h; simp only [cycB, decide_eq_true_eq] at h
        obtain ⟨t, _, rfl, rfl⟩ := h; exact hseq_adj t
      have hcyc_asym : ∀ u v, cycB u v = true → cycB v u = false := by
        intro u v h; simp only [cycB, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
        obtain ⟨t, ht, rfl, rfl⟩ := h
        rintro ⟨s, hs, h1, h2⟩
        simp only [Finset.mem_Ico] at ht hs
        -- Both `t, s ∈ [i, j)` with `(seq s, seq (s+1)) = (seq (t+1), seq t)` is impossible for `j - i ≥ 3`
        have hmod : ∀ a, i ≤ a → a ≤ j → seq a = seq (if a = j then i else a) := by
          intro a _ _; split_ifs with h
          · rw [h]; exact hseq_ij.symm
          · rfl
        have hs1 : (if s + 1 = j then i else s + 1) = t := by
          have := h1; have hlt1 : (if s + 1 = j then i else s + 1) < j := by split_ifs <;> omega
          have hge1 : i ≤ (if s + 1 = j then i else s + 1) := by split_ifs <;> omega
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · exact hdistinct _ _ hge1 h ht.2 ((hmod (s + 1) (by omega) (by omega)).symm.trans h2)
          · exact hdistinct _ _ ht.1 h hlt1 (h2.symm.trans (hmod (s + 1) (by omega) (by omega)))
        have ht1 : (if t + 1 = j then i else t + 1) = s := by
          have hlt1 : (if t + 1 = j then i else t + 1) < j := by split_ifs <;> omega
          have hge1 : i ≤ (if t + 1 = j then i else t + 1) := by split_ifs <;> omega
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · exact hdistinct _ _ hge1 h hs.2 ((hmod (t + 1) (by omega) (by omega)).symm.trans h1.symm)
          · exact hdistinct _ _ hs.1 h hlt1 (h1.trans (hmod (t + 1) (by omega) (by omega)))
        split_ifs at hs1 ht1 <;> omega
      -- Delete the cycle's edges to form `E'`
      let E' : SimpleGraph V :=
        { Adj := fun u v => E.Adj u v ∧ cycB u v = false ∧ cycB v u = false
          symm := ⟨fun u v ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
          loopless := ⟨fun u h => E.loopless.irrefl u h.1⟩ }
      -- Every vertex `u` has out-degree = in-degree ∈ {0, 1} in `cycB`
      have hcyc_deg : ∀ u : V,
          (∑ v : V, (if cycB u v = true then 1 else 0 : ℕ)) = (if ∃ t ∈ Finset.Ico i j, seq t = u then 1 else 0) ∧
          (∑ v : V, (if cycB v u = true then 1 else 0 : ℕ)) = (if ∃ t ∈ Finset.Ico i j, seq t = u then 1 else 0) := by
        intro u
        by_cases hu : ∃ t ∈ Finset.Ico i j, seq t = u
        · obtain ⟨t, ht, rfl⟩ := hu
          have huniq : ∀ s ∈ Finset.Ico i j, seq s = seq t → s = t := fun s hs heq => by
            simp only [Finset.mem_Ico] at ht hs
            by_contra hne; rcases lt_or_gt_of_ne hne with h | h
            · exact hdistinct s t hs.1 h ht.2 heq
            · exact hdistinct t s ht.1 h hs.2 heq.symm
          have hmem : ∃ t' ∈ Finset.Ico i j, seq t' = seq t := ⟨t, ht, rfl⟩
          simp only [hmem, ↓reduceIte]
          constructor
          · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (seq (t + 1)))]
            have h1 : cycB (seq t) (seq (t + 1)) = true := by simp [cycB]; exact ⟨t, Finset.mem_Ico.mp ht, rfl, rfl⟩
            have hz : ∑ v ∈ Finset.univ.erase (seq (t + 1)), (if cycB (seq t) v = true then 1 else 0 : ℕ) = 0 :=
              Finset.sum_eq_zero fun v hv => by
                simp only [ite_eq_right_iff, one_ne_zero, imp_false, Bool.not_eq_true, cycB, decide_eq_false_iff_not]
                rintro ⟨s, hs, hst, rfl⟩
                exact (Finset.mem_erase.mp hv).1 (congrArg (fun k => seq (k + 1)) (huniq s hs hst))
            rw [h1, hz]; simp
          · let tprev := if t = i then j - 1 else t - 1
            have htprev : tprev ∈ Finset.Ico i j ∧ seq (tprev + 1) = seq t := by
              simp only [Finset.mem_Ico] at ht ⊢
              dsimp [tprev]; split_ifs with hti
              · refine ⟨⟨by omega, by omega⟩, ?_⟩
                rw [show j - 1 + 1 = j by omega, ← hseq_ij, hti]
              · refine ⟨⟨by omega, by omega⟩, ?_⟩
                rw [show t - 1 + 1 = t by omega]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (seq tprev))]
            have h1 : cycB (seq tprev) (seq t) = true := by simp [cycB]; exact ⟨tprev, Finset.mem_Ico.mp htprev.1, rfl, htprev.2⟩
            have hz : ∑ v ∈ Finset.univ.erase (seq tprev), (if cycB v (seq t) = true then 1 else 0 : ℕ) = 0 :=
              Finset.sum_eq_zero fun v hv => by
                simp only [ite_eq_right_iff, one_ne_zero, imp_false, Bool.not_eq_true, cycB, decide_eq_false_iff_not]
                rintro ⟨s, hs, rfl, hs1⟩
                have hseq_eq : s = tprev := by
                  simp only [Finset.mem_Ico] at ht hs
                  dsimp [tprev]
                  by_cases hsi : s + 1 = j
                  · have hti : t = i := by
                      by_contra hne
                      exact hdistinct i t le_rfl (by omega) ht.2 (hseq_ij.trans (by change seq j = seq t; rw [← hsi]; exact hs1))
                    simp [hti]; omega
                  · have hst : s + 1 = t := by
                      by_contra hne; rcases lt_or_gt_of_ne hne with h | h
                      · exact hdistinct (s + 1) t (by omega) h ht.2 hs1
                      · exact hdistinct t (s + 1) ht.1 h (by omega) hs1.symm
                    have hti : t ≠ i := by omega
                    simp [hti]; omega
                exact (Finset.mem_erase.mp hv).1 (congrArg seq hseq_eq)
            rw [h1, hz]; simp
        · simp only [hu, ↓reduceIte]
          constructor
          · exact Finset.sum_eq_zero fun v _ => by
              simp only [ite_eq_right_iff, one_ne_zero, imp_false, Bool.not_eq_true, cycB, decide_eq_false_iff_not]
              rintro ⟨t, ht, rfl, _⟩; exact hu ⟨t, ht, rfl⟩
          · exact Finset.sum_eq_zero fun v _ => by
              simp only [ite_eq_right_iff, one_ne_zero, imp_false, Bool.not_eq_true, cycB, decide_eq_false_iff_not]
              rintro ⟨t, ht, _, rfl⟩
              simp only [Finset.mem_Ico] at ht
              by_cases h : t + 1 = j
              · exact hu ⟨i, Finset.mem_Ico.mpr ⟨le_rfl, hij⟩, hseq_ij.trans (h ▸ rfl)⟩
              · exact hu ⟨t + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
      have hE'_lt : E'.edgeFinset.card < m := by
        rw [← hm]
        apply Finset.card_lt_card
        refine ⟨fun e he => ?_, fun hsub => ?_⟩
        · induction e using Sym2.ind with
          | _ a b => exact E.mem_edgeFinset.mpr ((E'.mem_edgeFinset.mp he).1)
        · have hmem : s(seq i, seq (i + 1)) ∈ E.edgeFinset := E.mem_edgeFinset.mpr (hseq_adj i)
          have hmem' : E'.Adj (seq i) (seq (i + 1)) := E'.mem_edgeFinset.mp (hsub hmem)
          have hcyci : cycB (seq i) (seq (i + 1)) = true := by
            simp [cycB]; exact ⟨i, ⟨le_rfl, hij⟩, rfl, rfl⟩
          simp [E', hcyci] at hmem'
      have hE'_even : ∀ u, Even (E'.degree u) := by
        intro u
        have hsplit : E.degree u = E'.degree u +
            (∑ v : V, if cycB u v = true then 1 else 0) +
            (∑ v : V, if cycB v u = true then 1 else 0) := by
          rw [degree_eq_sum_ite E, degree_eq_sum_ite E',
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          dsimp only [E']
          by_cases hE : E.Adj u v
          · cases h1 : cycB u v <;> cases h2 : cycB v u
            · simp [hE]
            · simp [hE]
            · simp [hE]
            · exfalso; have := hcyc_asym u v h1; rw [h2] at this; simp at this
          · have h1 : cycB u v = false := by
              by_contra h; simp only [Bool.not_eq_false] at h; exact hE (hcyc_adj u v h)
            have h2 : cycB v u = false := by
              by_contra h; simp only [Bool.not_eq_false] at h; exact hE (hcyc_adj v u h).symm
            simp [hE, h1, h2]
        obtain ⟨hd1, hd2⟩ := hcyc_deg u
        rcases heven u with ⟨r, hr⟩
        rw [hd1, hd2] at hsplit
        split_ifs at hsplit
        · exact ⟨r - 1, by omega⟩
        · exact ⟨r, by omega⟩
      obtain ⟨B', hB'_adj, hB'_cov, hB'_bal⟩ := ih E'.edgeFinset.card hE'_lt E' hE'_even rfl
      refine ⟨fun u v => B' u v || cycB u v, ?_, ?_, ?_⟩
      · intro u v h
        simp only [Bool.or_eq_true] at h
        rcases h with h1 | h2
        · obtain ⟨hE', hB'f⟩ := hB'_adj u v h1
          exact ⟨hE'.1, by simp [hB'f, hE'.2.2]⟩
        · have hB'f : B' v u = false := by
            by_contra h; simp only [Bool.not_eq_false] at h
            have := (hB'_adj v u h).1.2.2; rw [h2] at this; simp at this
          exact ⟨hcyc_adj u v h2, by simp [hB'f, hcyc_asym u v h2]⟩
      · intro u v h
        cases h1 : cycB u v <;> cases h2 : cycB v u
        · rcases hB'_cov u v ⟨h, h1, h2⟩ with hb | hb <;> simp [hb]
        · right; simp [h2]
        · left; simp [h1]
        · left; simp [h1]
      · intro u
        have hdisj_out : ∀ v, ¬ (B' u v = true ∧ cycB u v = true) := fun v ⟨h1, h2⟩ => by
          have := (hB'_adj u v h1).1.2.1; rw [h2] at this; simp at this
        have hdisj_in : ∀ v, ¬ (B' v u = true ∧ cycB v u = true) := fun v ⟨h1, h2⟩ => by
          have := (hB'_adj v u h1).1.2.1; rw [h2] at this; simp at this
        have hout : (∑ v : V, (if (B' u v || cycB u v) = true then 1 else 0 : ℤ)) =
            (∑ v : V, (if B' u v = true then 1 else 0 : ℤ)) +
            (∑ v : V, (if cycB u v = true then 1 else 0 : ℤ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          cases h1 : B' u v <;> cases h2 : cycB u v <;> simp
          exact absurd ⟨h1, h2⟩ (hdisj_out v)
        have hin : (∑ v : V, (if (B' v u || cycB v u) = true then 1 else 0 : ℤ)) =
            (∑ v : V, (if B' v u = true then 1 else 0 : ℤ)) +
            (∑ v : V, (if cycB v u = true then 1 else 0 : ℤ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          cases h1 : B' v u <;> cases h2 : cycB v u <;> simp
          exact absurd ⟨h1, h2⟩ (hdisj_in v)
        have hcyc_int : (∑ v : V, (if cycB u v = true then 1 else 0 : ℤ)) =
            ∑ v : V, (if cycB v u = true then 1 else 0 : ℤ) := by
          have h := (hcyc_deg u).1.trans (hcyc_deg u).2.symm
          exact_mod_cast h
        rw [hout, hin, hB'_bal u, hcyc_int]

/-! ### Section 7: Component decomposition (`|V| ≤ 10`, disconnected) & exact theorem `main` -/

private lemma walk_crosses_cut {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, s(x, y) ∈ p.edges := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hadj rest ih =>
    by_cases hb : b ∈ S
    · obtain ⟨x, hx, y, hy, he⟩ := ih hb hv
      exact ⟨x, hx, y, hy, List.mem_cons_of_mem _ he⟩
    · exact ⟨a, hu, b, hb, List.mem_cons_self ..⟩

private lemma walk_stays_in_comp {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) {u v : V} (p : G.Walk u v) (hu : u ∈ C.supp) :
    ∀ x ∈ p.support, x ∈ C.supp := by
  induction p with
  | nil => intro x hx; simpa using (List.mem_singleton.mp hx) ▸ hu
  | @cons a b c hadj rest ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hu
    · exact ih ((SimpleGraph.ConnectedComponent.mem_supp_congr_adj C hadj).mp hu) x hx'

private lemma component_bridgeless {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hbridge : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (C : G.ConnectedComponent) :
    let wC : C.supp → C.supp → ℕ := fun x y => if G.Adj x.val y.val then 1 else 0
    MultiBridgeless wC := by
  intro wC
  refine ⟨fun x y => by simp [wC, G.adj_comm], fun x => by simp [wC], fun S hcut => ?_⟩
  -- `cutCap wC S = 1` gives a unique crossing edge `(x₀, y₀) ∈ S × Sᶜ`
  have hprod : ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1.val p.2.val)).card = 1 := by
    rw [Finset.card_filter, Finset.sum_product]
    simpa [cutCap, wC] using hcut
  obtain ⟨⟨x₀, y₀⟩, huniq⟩ := Finset.card_eq_one.mp hprod
  have hmem0 : (x₀, y₀) ∈ (S ×ˢ Sᶜ).filter (fun p => G.Adj p.1.val p.2.val) := by
    rw [huniq]; exact Finset.mem_singleton_self _
  obtain ⟨hprod0, hadj0⟩ := Finset.mem_filter.mp hmem0
  obtain ⟨hx0S, hy0Sc⟩ := Finset.mem_product.mp hprod0
  have hbr : G.IsBridge s(x₀.val, y₀.val) := by
    rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
    intro p
    let SV : Finset V := S.image Subtype.val
    have hx0V : x₀.val ∈ SV := Finset.mem_image.mpr ⟨x₀, hx0S, rfl⟩
    have hy0V : y₀.val ∉ SV := fun hy => by
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_compl.mp hy0Sc) ((show z = y₀ from Subtype.ext hzy) ▸ hz)
    obtain ⟨a, haS, b, hbSc, hab_mem⟩ := walk_crosses_cut SV p hx0V hy0V
    have haC : a ∈ C.supp := walk_stays_in_comp C p x₀.property a (p.fst_mem_support_of_mem_edges hab_mem)
    have hbC : b ∈ C.supp := walk_stays_in_comp C p x₀.property b (p.snd_mem_support_of_mem_edges hab_mem)
    have hadj_ab : G.Adj a b := G.mem_edgeSet.mp (p.edges_subset_edgeSet hab_mem)
    have ha' : (⟨a, haC⟩ : C.supp) ∈ S := by
      obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp haS
      exact (show z = ⟨a, haC⟩ from Subtype.ext hza) ▸ hz
    have hb' : (⟨b, hbC⟩ : C.supp) ∈ Sᶜ := Finset.mem_compl.mpr fun hm =>
      hbSc (Finset.mem_image.mpr ⟨⟨b, hbC⟩, hm, rfl⟩)
    have hmem_ab : ((⟨a, haC⟩ : C.supp), (⟨b, hbC⟩ : C.supp)) ∈
        (S ×ˢ Sᶜ).filter (fun q => G.Adj q.1.val q.2.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha', hb'⟩, hadj_ab⟩
    rw [huniq, Finset.mem_singleton] at hmem_ab
    have ha_eq : a = x₀.val := congrArg (fun q => q.1.val) hmem_ab
    have hb_eq : b = y₀.val := congrArg (fun q => q.2.val) hmem_ab
    have hsym : s(a, b) = s(x₀.val, y₀.val) := by rw [ha_eq, hb_eq]
    rwa [← hsym]
  exact hbridge s(x₀.val, y₀.val) (G.mem_edgeSet.mpr hadj0) hbr

private lemma component_card_le_nine {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hcard : Fintype.card V ≤ 10) (hdisc : ¬ G.Connected)
    (C : G.ConnectedComponent) : Fintype.card C.supp ≤ 9 := by
  obtain ⟨x, hx⟩ := C.nonempty_supp
  have hex : ∃ y : V, ¬ G.Reachable x y := by
    by_contra! hall
    exact hdisc ((SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨x, hall⟩)
  obtain ⟨y, hny⟩ := hex
  have hy_not : y ∉ C.supp := fun hy => hny (SimpleGraph.ConnectedComponent.exact (hx.trans hy.symm))
  have hlt : Fintype.card C.supp < Fintype.card V := by
    rw [Fintype.card_subtype]
    exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h =>
      hy_not (by simpa using h (Finset.mem_univ y))⟩
  omega

/-- Target theorem: `OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2_H2_R1.H1`. -/
theorem main :
    OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2_H2_R1.H1 := by
  intro V _ G hcard hbridge _ hdisc hnotA
  -- For each connected component `C`, transport `fourFlow_fin` (since `|C.supp| ≤ 9`)
  have hcomp_flow : ∀ C : G.ConnectedComponent,
      HasZ2xZ2Flow (fun (x y : C.supp) => if G.Adj x.val y.val then 1 else 0) := by
    intro C
    have hle9 : Fintype.card C.supp ≤ 9 := component_card_le_nine G hcard hdisc C
    let e : Fin (Fintype.card C.supp) ≃ C.supp := (Fintype.equivFin C.supp).symm
    have hmb := (component_bridgeless G hbridge C).of_equiv e
    exact HasZ2xZ2Flow.of_equiv e (fourFlow_fin (Fintype.card C.supp) hle9 _ hmb)
  -- Glue component `ℤ₂ × ℤ₂`-flows onto `V` (zero between distinct components)
  choose c1C c2C c3C hspecC using hcomp_flow
  let E₁ : SimpleGraph V :=
    { Adj := fun u v =>
        ∃ (C : G.ConnectedComponent) (hu : u ∈ C.supp) (hv : v ∈ C.supp),
          0 < c1C C ⟨u, hu⟩ ⟨v, hv⟩ + c3C C ⟨u, hu⟩ ⟨v, hv⟩
      symm := ⟨fun u v ⟨C, hu, hv, hpos⟩ => by
        have hs := (hspecC C).1 ⟨u, hu⟩ ⟨v, hv⟩
        exact ⟨C, hv, hu, by rw [← hs.1, ← hs.2.2]; exact hpos⟩⟩
      loopless := ⟨fun u ⟨C, hu, hv, hpos⟩ => by
        have hl := (hspecC C).2.1 ⟨u, hu⟩
        rw [hl.1, hl.2.2] at hpos; omega⟩ }
  let E₂ : SimpleGraph V :=
    { Adj := fun u v =>
        ∃ (C : G.ConnectedComponent) (hu : u ∈ C.supp) (hv : v ∈ C.supp),
          0 < c2C C ⟨u, hu⟩ ⟨v, hv⟩ + c3C C ⟨u, hu⟩ ⟨v, hv⟩
      symm := ⟨fun u v ⟨C, hu, hv, hpos⟩ => by
        have hs := (hspecC C).1 ⟨u, hu⟩ ⟨v, hv⟩
        exact ⟨C, hv, hu, by rw [← hs.2.1, ← hs.2.2]; exact hpos⟩⟩
      loopless := ⟨fun u ⟨C, hu, hv, hpos⟩ => by
        have hl := (hspecC C).2.1 ⟨u, hu⟩
        rw [hl.2.1, hl.2.2] at hpos; omega⟩ }
  have hE₁_sub : E₁ ≤ G := fun u v ⟨C, hu, hv, hpos⟩ => by
    have hsum := (hspecC C).2.2.1 ⟨u, hu⟩ ⟨v, hv⟩
    by_contra hna; simp [hna] at hsum; omega
  have hE₂_sub : E₂ ≤ G := fun u v ⟨C, hu, hv, hpos⟩ => by
    have hsum := (hspecC C).2.2.1 ⟨u, hu⟩ ⟨v, hv⟩
    by_contra hna; simp [hna] at hsum; omega
  have hcov : ∀ u v, G.Adj u v → E₁.Adj u v ∨ E₂.Adj u v := fun u v hadj => by
    let C := G.connectedComponentMk u
    have hv : v ∈ C.supp := (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm
    have hsum := (hspecC C).2.2.1 ⟨u, rfl⟩ ⟨v, hv⟩
    simp only [hadj, ↓reduceIte] at hsum
    by_cases h1 : 0 < c1C C ⟨u, rfl⟩ ⟨v, hv⟩ + c3C C ⟨u, rfl⟩ ⟨v, hv⟩
    · exact Or.inl ⟨C, rfl, hv, h1⟩
    · exact Or.inr ⟨C, rfl, hv, by omega⟩
  have hE₁_even : ∀ u, Even (E₁.degree u) := by
    intro u
    let C := G.connectedComponentMk u
    have hE₁_iff : ∀ v : V, E₁.Adj u v ↔
        ∃ hv : v ∈ C.supp, 0 < c1C C ⟨u, rfl⟩ ⟨v, hv⟩ + c3C C ⟨u, rfl⟩ ⟨v, hv⟩ := by
      intro v; constructor
      · rintro ⟨C', hu', hv', hpos⟩
        have hCC : C' = C := hu'.symm
        subst hCC
        exact ⟨hv', hpos⟩
      · rintro ⟨hv, hpos⟩; exact ⟨C, rfl, hv, hpos⟩
    have hdeg_eq : E₁.degree u = ∑ v : C.supp, (c1C C ⟨u, rfl⟩ v + c3C C ⟨u, rfl⟩ v) := by
      rw [← E₁.card_neighborFinset_eq_degree]
      have hcard_bij : (E₁.neighborFinset u).card =
          (Finset.univ.filter fun v : C.supp => 0 < c1C C ⟨u, rfl⟩ v + c3C C ⟨u, rfl⟩ v).card :=
        Finset.card_bij (fun v hv => ⟨v, ((hE₁_iff v).mp ((E₁.mem_neighborFinset u v).mp hv)).1⟩)
          (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((hE₁_iff v).mp ((E₁.mem_neighborFinset u v).mp hv)).2⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun v hv => ⟨v.val, (E₁.mem_neighborFinset u v.val).mpr
            ((hE₁_iff v.val).mpr ⟨v.property, (Finset.mem_filter.mp hv).2⟩), rfl⟩)
      rw [hcard_bij, Finset.card_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hsum := (hspecC C).2.2.1 ⟨u, rfl⟩ v
      dsimp only at hsum
      have hle1 : c1C C ⟨u, rfl⟩ v + c3C C ⟨u, rfl⟩ v ≤ 1 := by split_ifs at hsum <;> omega
      split_ifs <;> omega
    rw [hdeg_eq]; exact ((hspecC C).2.2.2 ⟨u, rfl⟩).1
  have hE₂_even : ∀ u, Even (E₂.degree u) := by
    intro u
    let C := G.connectedComponentMk u
    have hE₂_iff : ∀ v : V, E₂.Adj u v ↔
        ∃ hv : v ∈ C.supp, 0 < c2C C ⟨u, rfl⟩ ⟨v, hv⟩ + c3C C ⟨u, rfl⟩ ⟨v, hv⟩ := by
      intro v; constructor
      · rintro ⟨C', hu', hv', hpos⟩
        have hCC : C' = C := hu'.symm
        subst hCC
        exact ⟨hv', hpos⟩
      · rintro ⟨hv, hpos⟩; exact ⟨C, rfl, hv, hpos⟩
    have hdeg_eq : E₂.degree u = ∑ v : C.supp, (c2C C ⟨u, rfl⟩ v + c3C C ⟨u, rfl⟩ v) := by
      rw [← E₂.card_neighborFinset_eq_degree]
      have hcard_bij : (E₂.neighborFinset u).card =
          (Finset.univ.filter fun v : C.supp => 0 < c2C C ⟨u, rfl⟩ v + c3C C ⟨u, rfl⟩ v).card :=
        Finset.card_bij (fun v hv => ⟨v, ((hE₂_iff v).mp ((E₂.mem_neighborFinset u v).mp hv)).1⟩)
          (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((hE₂_iff v).mp ((E₂.mem_neighborFinset u v).mp hv)).2⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun v hv => ⟨v.val, (E₂.mem_neighborFinset u v.val).mpr
            ((hE₂_iff v.val).mpr ⟨v.property, (Finset.mem_filter.mp hv).2⟩), rfl⟩)
      rw [hcard_bij, Finset.card_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hsum := (hspecC C).2.2.1 ⟨u, rfl⟩ v
      dsimp only at hsum
      have hle1 : c2C C ⟨u, rfl⟩ v + c3C C ⟨u, rfl⟩ v ≤ 1 := by split_ifs at hsum <;> omega
      split_ifs <;> omega
    rw [hdeg_eq]; exact ((hspecC C).2.2.2 ⟨u, rfl⟩).2
  -- Orient `E₁` and `E₂` into balanced circulations `B₁, B₂` and contradict `hnotA`!
  obtain ⟨B₁, hB₁_adj, hB₁_cov, hB₁_bal⟩ := orient_eulerian E₁ hE₁_even
  obtain ⟨B₂, hB₂_adj, hB₂_cov, hB₂_bal⟩ := orient_eulerian E₂ hE₂_even
  let A : Fin 3 → V → V → Bool := fun i =>
    match i with
    | ⟨0, _⟩ => fun _ _ => false
    | ⟨1, _⟩ => B₁
    | ⟨2, _⟩ => B₂
  exfalso
  apply hnotA
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · intro i u v h
    fin_cases i
    · simp [A] at h
    · exact ⟨hE₁_sub (hB₁_adj u v h).1, (hB₁_adj u v h).2⟩
    · exact ⟨hE₂_sub (hB₂_adj u v h).1, (hB₂_adj u v h).2⟩
  · intro i u
    fin_cases i
    · simp [A]
    · exact hB₁_bal u
    · exact hB₂_bal u
  · intro u v hadj
    rcases hcov u v hadj with h1 | h2
    · exact ⟨1, hB₁_cov u v h1⟩
    · exact ⟨2, hB₂_cov u v h2⟩
  · intro u v h; simp [A] at h
  · intro u v h; simp [A] at h

end ClassicalBridge

end OMA.P_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2_H2_R1_H1

theorem OMA.solution :
    OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2_H2_R1.H1 :=
  OMA.P_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2_H2_R1_H1.main
