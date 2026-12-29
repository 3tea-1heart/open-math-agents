import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1` (A2H2.H3.H2 S0 Wave 7):
Tightens color-critical pure-`L_3` subcore `S0` via Maximum-Matching Augmenting-Path Coloring,
Exact `|S0| = n + 4` Elimination, and Bondy-Boppana-Siegel Kernel-Perfect Orientation Obstruction:
- `H1` (proved in `.H1`): Derives `False` unconditionally whenever `|S0| = n + 4`, or a maximum matching `M`
  satisfies `|S0| > 2 * |M| + (n - 2)` or `|M| + n ≥ |S0|`, or `L(S0)` admits a kernel-perfect orientation `D` with `outdeg_D < n`.
- `H2`: Strictly narrowed pure-`L_3` critical subcore `S0` with **`n + 5 ≤ |S0|`**, **`4 ≤ |M|`**,
  **`|S0| ≤ 2 * |M| + (n - 2)`**, **`|M| + n + 1 ≤ |S0|`**, and no `< n`-outdegree kernel-perfect orientation! -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-- H1: Unconditionally contradictory `S0` regimes (`|S0| = n + 4`, `|S0| > 2ν + n - 2`, `ν + n ≥ |S0|`, or KP orientation on `L(S0)`). -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  14 ≤ n →
  (∃ S0 ⊆ L.filter (fun a => 3 ≤ a.card),
    let isM (M : Finset (Finset (Fin n) × Finset (Fin n))) :=
      M ⊆ S0 ×ˢ S0 ∧ (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧
      ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2
    let col (T : Finset (Finset (Fin n))) := ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y
    (∀ I ⊆ S0, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).Nonempty) → I.card ≤ n - 1) ∧ ¬ col S0 ∧
    ∃ M, isM M ∧ (∀ M', isM M' → M'.card ≤ M.card) ∧
      (S0.card = n + 4 ∨ 2 * M.card + (n - 2) < S0.card ∨ S0.card ≤ M.card + n ∨ (∃ D : Finset (Fin n) → Finset (Fin n) → Prop, (∀ S ⊆ S0, S.Nonempty → ∃ K ⊆ S, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → Disjoint x y) ∧ ∀ x ∈ S \ K, ∃ y ∈ K, (x ∩ y).Nonempty ∧ D x y) ∧ ∀ a ∈ S0, ((S0.erase a).filter fun b => (a ∩ b).Nonempty ∧ D a b).card < n))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: Narrowed color-critical pure-`L_3` subcore `S0` with `n + 5 ≤ |S0|`, `4 ≤ ν(H)`, `|S0| ≤ 2ν + n - 2`, `ν + n + 1 ≤ |S0|`, and no `< n`-KP orientation. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  14 ≤ n → (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  let nb (S : Finset (Finset (Fin n))) a := ((S.erase a).filter fun b => (a ∩ b).Nonempty).card
  let col (T : Finset (Finset (Fin n))) := ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧ ∀ a ∈ S, n ≤ nb S a) →
  (∀ b ∈ L, 2 * b.card < n) →
  (∃ S0 ⊆ L.filter (fun a => 3 ≤ a.card), n + 5 ≤ S0.card ∧
    (∀ a ∈ S0, n ≤ nb S0 a) ∧ (∃ a ∈ S0, nb S0 a + a.card < S0.card) ∧
    (∀ I ⊆ S0, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).Nonempty) → I.card ≤ n - 1) ∧
    (∃ M ⊆ S0 ×ˢ S0, (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      4 ≤ M.card ∧ S0.card ≤ 2 * M.card + (n - 2) ∧ M.card + n + 1 ≤ S0.card) ∧
    (∀ a ∈ S0, col (S0.erase a)) ∧ ¬ col S0 ∧ ¬ (∃ D : Finset (Fin n) → Finset (Fin n) → Prop, (∀ S ⊆ S0, S.Nonempty → ∃ K ⊆ S, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → Disjoint x y) ∧ ∀ x ∈ S \ K, ∃ y ∈ K, (x ∩ y).Nonempty ∧ D x y) ∧ ∀ a ∈ S0, ((S0.erase a).filter fun b => (a ∩ b).Nonempty ∧ D a b).card < n)) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 n L hn_min hsize hlin hcov
  dsimp only
  rintro hcore hsmall ⟨S0, hS0L3, hS0_ge4, hS0_deg, hS0_loc, hcap, _, hcrit, hbad⟩
  let isM (M : Finset (Finset (Fin n) × Finset (Fin n))) :=
    M ⊆ S0 ×ˢ S0 ∧ (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧
    ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2
  let cands := (S0 ×ˢ S0).powerset.filter isM
  have hc_ne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.empty_subset _, by simp, by simp⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image cands Finset.card hc_ne
  have hM : isM M := (Finset.mem_filter.mp hM_mem).2
  have hmax : ∀ M', isM M' → M'.card ≤ M.card := fun M' hM' =>
    hM_max M' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'.1, hM'⟩)
  by_cases hcond : S0.card = n + 4 ∨ 2 * M.card + (n - 2) < S0.card ∨ S0.card ≤ M.card + n ∨ (∃ D : Finset (Fin n) → Finset (Fin n) → Prop, (∀ S ⊆ S0, S.Nonempty → ∃ K ⊆ S, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → Disjoint x y) ∧ ∀ x ∈ S \ K, ∃ y ∈ K, (x ∩ y).Nonempty ∧ D x y) ∧ ∀ a ∈ S0, ((S0.erase a).filter fun b => (a ∩ b).Nonempty ∧ D a b).card < n)
  · exact h1 n L hn_min ⟨S0, hS0L3, hcap, hbad, M, hM, hmax, hcond⟩
  · have hne4 : S0.card ≠ n + 4 := fun h => hcond (Or.inl h)
    have hle2M : S0.card ≤ 2 * M.card + (n - 2) := by
      by_contra h; exact hcond (Or.inr (Or.inl (by omega)))
    have hgtMn : M.card + n < S0.card := by
      by_contra h; exact hcond (Or.inr (Or.inr (Or.inl (by omega))))
    have hnoKP : ¬ (∃ D : Finset (Fin n) → Finset (Fin n) → Prop, (∀ S ⊆ S0, S.Nonempty → ∃ K ⊆ S, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → Disjoint x y) ∧ ∀ x ∈ S \ K, ∃ y ∈ K, (x ∩ y).Nonempty ∧ D x y) ∧ ∀ a ∈ S0, ((S0.erase a).filter fun b => (a ∩ b).Nonempty ∧ D a b).card < n) := fun h => hcond (Or.inr (Or.inr (Or.inr h)))
    have hge5 : n + 5 ≤ S0.card := by omega
    have hMge4 : 4 ≤ M.card := by omega
    exact h2 n L hn_min hsize hlin hcov hcore hsmall
      ⟨S0, hS0L3, hge5, hS0_deg, hS0_loc, hcap,
       ⟨M, hM.1, hM.2.1, hM.2.2, hMge4, hle2M, by omega⟩, hcrit, hbad, hnoKP⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
