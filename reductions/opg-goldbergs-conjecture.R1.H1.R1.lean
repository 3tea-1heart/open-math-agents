import OMAReductions.R_opg_goldbergs_conjecture_R1

/-!
# Boundary vs. Strict-Surplus Split of Goldberg's Conjecture (`R1.H1`)

Unconditionally establishes from `k`-criticality (`k ≥ Δ + 1`) that:
- `3 ≤ k` (every `k ≤ 2` multigraph with `Δ + 1 ≤ k` has `Δ ≤ 1` and is trivially `k`-edge-colorable), and
- `k + 1 ≤ F.card` (any edge set of size `≤ k` admits an injective `k`-edge-coloring),

and splits `opg-goldbergs-conjecture.R1.H1` into:
- `H1`: the tight Vizing-boundary regime `k = Δ + 1` (`∃ v, deg v + 1 = k`);
- `H2`: the strict-surplus regime `k ≥ Δ + 2` (`∀ v, deg v + 2 ≤ k`), where every vertex has at
  least two missing colors in any `k`-edge-coloring of `F - e`.
-/

namespace OMA.R_opg_goldbergs_conjecture_R1_H1_R1

open Classical

private lemma three_le_k_of_not_colorable
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V)
    {k : ℕ} (hdeg : ∀ v : V, (Finset.univ.filter fun d => v ∈ ends d).card + 1 ≤ k)
    {F : Finset E} {e : E}
    (hFn : ¬ ∃ c : E → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b) :
    3 ≤ k := by
  have hk2 : 2 ≤ k := by
    have hex : ∃ v : V, v ∈ ends e := by
      generalize ends e = z
      induction z using Sym2.ind with
      | _ x y => exact ⟨x, Sym2.mem_mk_left x y⟩
    obtain ⟨v, hv⟩ := hex
    have hmem : e ∈ Finset.univ.filter (fun d => v ∈ ends d) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, hv⟩
    have hpos : 1 ≤ (Finset.univ.filter fun d => v ∈ ends d).card :=
      Finset.card_pos.mpr ⟨e, hmem⟩
    have := hdeg v
    omega
  by_contra hlt
  have hk_eq : k = 2 := by omega
  apply hFn
  refine ⟨fun _ => ⟨0, by omega⟩, fun a _ b _ hab ⟨v, hva, hvb⟩ => ?_⟩
  have hsub : ({a, b} : Finset E) ⊆ Finset.univ.filter (fun d => v ∈ ends d) := by
    intro d hd
    rw [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Finset.mem_filter]
    rcases hd with rfl | rfl
    · exact ⟨Finset.mem_univ _, hva⟩
    · exact ⟨Finset.mem_univ _, hvb⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at hcard
  have := hdeg v
  omega

private lemma k_add_one_le_card_of_not_colorable
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V)
    {k : ℕ} (hk : 1 ≤ k) {F : Finset E}
    (hFn : ¬ ∃ c : E → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b) :
    k + 1 ≤ F.card := by
  by_contra hlt
  have hle : F.card ≤ k := by omega
  let eF : F ≃ Fin F.card := F.equivFin
  apply hFn
  refine ⟨fun a => if ha : a ∈ F then ⟨(eF ⟨a, ha⟩).val, lt_of_lt_of_le (eF ⟨a, ha⟩).isLt hle⟩
      else ⟨0, by omega⟩, ?_⟩
  intro a ha b hb hab _ heq
  dsimp only at heq
  rw [dif_pos ha, dif_pos hb] at heq
  have hval : (eF ⟨a, ha⟩).val = (eF ⟨b, hb⟩).val := congrArg (Fin.val : Fin k → ℕ) heq
  have hsub : (⟨a, ha⟩ : F) = ⟨b, hb⟩ := eF.injective (Fin.ext hval)
  exact hab (congrArg Subtype.val hsub)

/-- Tight boundary regime `k = Δ + 1` (`∃ v, deg v + 1 = k`) with `3 ≤ k` and `k + 1 ≤ F.card`. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ k : ℕ, 3 ≤ k →
    (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 1 ≤ k) →
    (∃ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 1 = k) →
    ∀ (F : Finset E) (e : E), e ∈ F → k + 1 ≤ F.card →
    (¬ ∃ c : E → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b) →
    (∀ d ∈ F, ∃ c : E → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ d → b ≠ d → a ≠ b →
      (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b) →
    ∃ (U : Finset V) (ψ : E → Fin k),
      (∀ a ∈ F, ∀ b ∈ F, a ≠ e → b ≠ e → a ≠ b →
        (∃ v, v ∈ ends a ∧ v ∈ ends b) → ψ a ≠ ψ b) ∧
      (∀ v ∈ ends e, v ∈ U) ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ α : Fin k,
        (∃ a ∈ F, a ≠ e ∧ u ∈ ends a ∧ ψ a = α) ∨ (∃ a ∈ F, a ≠ e ∧ v ∈ ends a ∧ ψ a = α)) ∧
      (∀ a ∈ F, a ≠ e → (∃ u ∈ U, u ∈ ends a) → (∃ w, w ∉ U ∧ w ∈ ends a) →
        ∀ u ∈ U, ∃ b ∈ F, b ≠ e ∧ u ∈ ends b ∧ ψ b = ψ a) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ e → b ≠ e → a ≠ b →
        (∃ u ∈ U, u ∈ ends a) → (∃ w, w ∉ U ∧ w ∈ ends a) →
        (∃ u ∈ U, u ∈ ends b) → (∃ w, w ∉ U ∧ w ∈ ends b) → ψ a ≠ ψ b)

/-- Strict-surplus regime `k ≥ Δ + 2` (`∀ v, deg v + 2 ≤ k`) with `3 ≤ k` and `k + 1 ≤ F.card`. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ k : ℕ, 3 ≤ k →
    (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 2 ≤ k) →
    ∀ (F : Finset E) (e : E), e ∈ F → k + 1 ≤ F.card →
    (¬ ∃ c : E → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b) →
    (∀ d ∈ F, ∃ c : E → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ d → b ≠ d → a ≠ b →
      (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b) →
    ∃ (U : Finset V) (ψ : E → Fin k),
      (∀ a ∈ F, ∀ b ∈ F, a ≠ e → b ≠ e → a ≠ b →
        (∃ v, v ∈ ends a ∧ v ∈ ends b) → ψ a ≠ ψ b) ∧
      (∀ v ∈ ends e, v ∈ U) ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ α : Fin k,
        (∃ a ∈ F, a ≠ e ∧ u ∈ ends a ∧ ψ a = α) ∨ (∃ a ∈ F, a ≠ e ∧ v ∈ ends a ∧ ψ a = α)) ∧
      (∀ a ∈ F, a ≠ e → (∃ u ∈ U, u ∈ ends a) → (∃ w, w ∉ U ∧ w ∈ ends a) →
        ∀ u ∈ U, ∃ b ∈ F, b ≠ e ∧ u ∈ ends b ∧ ψ b = ψ a) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ e → b ≠ e → a ≠ b →
        (∃ u ∈ U, u ∈ ends a) → (∃ w, w ∉ U ∧ w ∈ ends a) →
        (∃ u ∈ U, u ∈ ends b) → (∃ w, w ∉ U ∧ w ∈ ends b) → ψ a ≠ ψ b)

theorem main : H1 → H2 → OMA.R_opg_goldbergs_conjecture_R1.H1 := by
  intro h1 h2 V E _ _ _ ends hnl k hdeg F e he hFn hcrit
  have hk3 : 3 ≤ k := three_le_k_of_not_colorable ends hdeg (e := e) hFn
  have hFcard : k + 1 ≤ F.card := k_add_one_le_card_of_not_colorable ends (by omega) hFn
  by_cases htight : ∃ v : V, (Finset.univ.filter fun d => v ∈ ends d).card + 1 = k
  · exact h1 V E ends hnl k hk3 hdeg htight F e he hFcard hFn hcrit
  · push Not at htight
    have hdeg2 : ∀ v : V, (Finset.univ.filter fun d => v ∈ ends d).card + 2 ≤ k := by
      intro v
      have h1v := hdeg v
      have hnev := htight v
      omega
    exact h2 V E ends hnl k hk3 hdeg2 F e he hFcard hFn hcrit

end OMA.R_opg_goldbergs_conjecture_R1_H1_R1
