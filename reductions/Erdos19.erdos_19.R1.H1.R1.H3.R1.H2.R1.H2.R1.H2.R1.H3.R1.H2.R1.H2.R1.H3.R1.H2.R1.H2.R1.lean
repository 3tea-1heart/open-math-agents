import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1` (A2H2.H3.H2 S0 Wave 8):
Tightens color-critical pure-`L_3` subcore `S0` via Exact Sharp `|S0| = n + 5` Elimination
(using `Δ(H) ≥ 3` from Local-Degree Sum-of-Squares + 4-matching + König + Ramsey `R(3,3)/R(3,4)`)
and Alon-Tarsi Polynomial Obstruction on `L(S0)` (via Combinatorial Nullstellensatz):
- `H1` (proved in `.H1`): Derives `False` unconditionally whenever `|S0| = n + 5` OR `L(S0)` admits
  an Alon-Tarsi orientation `A` (`EE(A) ≠ EO(A)`) with `outdeg_A < n`.
- `H2`: Strictly narrowed pure-`L_3` critical subcore `S0` with **`n + 6 ≤ |S0|`**, **`4 ≤ |M|`**,
  **`|S0| ≤ 2 * |M| + (n - 2)`**, **`|M| + n + 1 ≤ |S0|`**, and no `< n`-outdegree Alon-Tarsi orientation! -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-- H1: Unconditionally contradictory `S0` regimes (`|S0| = n + 5` or `< n`-outdegree Alon-Tarsi orientation on `L(S0)`). -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  14 ≤ n →
  (∃ S0 ⊆ L.filter (fun a => 3 ≤ a.card),
    let nb (S : Finset (Finset (Fin n))) a := ((S.erase a).filter fun b => (a ∩ b).Nonempty).card
    let isM (M : Finset (Finset (Fin n) × Finset (Fin n))) :=
      M ⊆ S0 ×ˢ S0 ∧ (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧
      ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2
    let col (T : Finset (Finset (Fin n))) := ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y
    (∃ a ∈ S0, nb S0 a + a.card < S0.card) ∧
    (∀ I ⊆ S0, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).Nonempty) → I.card ≤ n - 1) ∧ ¬ col S0 ∧
    ∃ M, isM M ∧ (∀ M', isM M' → M'.card ≤ M.card) ∧ 4 ≤ M.card ∧ M.card + n + 1 ≤ S0.card ∧
      (S0.card = n + 5 ∨ (∃ A ⊆ S0 ×ˢ S0, (∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ A ∨ (y, x) ∈ A) ∧ (let F := A.powerset.filter fun H => ∀ v ∈ S0, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card; (F.filter (Even ·.card)).card ≠ (F.filter (Odd ·.card)).card) ∧ ∀ a ∈ S0, (A.filter (·.1 = a)).card < n))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: Narrowed color-critical pure-`L_3` subcore `S0` with `n + 6 ≤ |S0|`, `4 ≤ ν(H)`, `|S0| ≤ 2ν + n - 2`, `ν + n + 1 ≤ |S0|`, and no `< n`-Alon-Tarsi orientation. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  14 ≤ n → (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  let nb (S : Finset (Finset (Fin n))) a := ((S.erase a).filter fun b => (a ∩ b).Nonempty).card
  let col (T : Finset (Finset (Fin n))) := ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧ ∀ a ∈ S, n ≤ nb S a) →
  (∀ b ∈ L, 2 * b.card < n) →
  (∃ S0 ⊆ L.filter (fun a => 3 ≤ a.card), n + 6 ≤ S0.card ∧
    (∀ a ∈ S0, n ≤ nb S0 a) ∧ (∃ a ∈ S0, nb S0 a + a.card < S0.card) ∧
    (∀ I ⊆ S0, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).Nonempty) → I.card ≤ n - 1) ∧
    (∃ M ⊆ S0 ×ˢ S0, (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      4 ≤ M.card ∧ S0.card ≤ 2 * M.card + (n - 2) ∧ M.card + n + 1 ≤ S0.card) ∧
    (∀ a ∈ S0, col (S0.erase a)) ∧ ¬ col S0 ∧ ¬ (∃ A ⊆ S0 ×ˢ S0, (∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ A ∨ (y, x) ∈ A) ∧ (let F := A.powerset.filter fun H => ∀ v ∈ S0, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card; (F.filter (Even ·.card)).card ≠ (F.filter (Odd ·.card)).card) ∧ ∀ a ∈ S0, (A.filter (·.1 = a)).card < n)) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n L hn_min hsize hlin hcov
  dsimp only
  rintro hcore hsmall ⟨S0, hS0L3, hS0_ge5, hS0_deg, hS0_loc, hcap, ⟨M0, hM0sub, hM0d, hM0pw, hM0ge4, hM0le2, hM0up⟩, hcrit, hbad, _⟩
  let isM (M : Finset (Finset (Fin n) × Finset (Fin n))) :=
    M ⊆ S0 ×ˢ S0 ∧ (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧
    ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2
  let cands := (S0 ×ˢ S0).powerset.filter isM
  have hc_ne : cands.Nonempty := ⟨M0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM0sub, hM0sub, hM0d, hM0pw⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image cands Finset.card hc_ne
  have hM : isM M := (Finset.mem_filter.mp hM_mem).2
  have hmax : ∀ M', isM M' → M'.card ≤ M.card := fun M' hM' =>
    hM_max M' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'.1, hM'⟩)
  have hMgeM0 : M0.card ≤ M.card := hmax M0 ⟨hM0sub, hM0d, hM0pw⟩
  have hMge4 : 4 ≤ M.card := le_trans hM0ge4 hMgeM0
  have hMle2 : S0.card ≤ 2 * M.card + (n - 2) := by omega
  -- Also M.card + n + 1 ≤ S0.card (else direct matching coloring contradicts hbad!)
  have hMup : M.card + n + 1 ≤ S0.card := by
    by_contra hlt
    have hVMsub : M.image Prod.fst ∪ M.image Prod.snd ⊆ S0 := by
      intro x hx; rcases Finset.mem_union.mp hx with h | h <;> obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      · exact (Finset.mem_product.mp (hM.1 hp)).1
      · exact (Finset.mem_product.mp (hM.1 hp)).2
    have hVMcard : (M.image Prod.fst ∪ M.image Prod.snd).card = 2 * M.card := by
      have hd : Disjoint (M.image Prod.fst) (M.image Prod.snd) := Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp h2
        by_cases hpq : p = q; subst hpq; exact (hM.2.1 p hp).1 hqp.symm; exact (hM.2.2 p hp q hq hpq).2.1 hqp.symm
      have hi1 : Set.InjOn Prod.fst (M : Set (Finset (Fin n) × Finset (Fin n))) := fun p hp q hq h => by
        by_contra hne; exact (hM.2.2 p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) hne).1 h
      have hi2 : Set.InjOn Prod.snd (M : Set (Finset (Fin n) × Finset (Fin n))) := fun p hp q hq h => by
        by_contra hne; exact (hM.2.2 p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) hne).2.2.2 h
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn hi1, Finset.card_image_of_injOn hi2]; omega
    let R := S0 \ (M.image Prod.fst ∪ M.image Prod.snd)
    have hRcard : R.card + 2 * M.card = S0.card := by rw [← hVMcard]; exact Finset.card_sdiff_add_card_eq_card hVMsub
    let eM := M.equivFin; let eR := R.equivFin
    have hexM : ∀ x ∈ M.image Prod.fst ∪ M.image Prod.snd, ∃ p ∈ M, x = p.1 ∨ x = p.2 := fun x hx => by
      rcases Finset.mem_union.mp hx with h | h <;> obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      · exact ⟨p, hp, Or.inl rfl⟩
      · exact ⟨p, hp, Or.inr rfl⟩
    let c (x : Finset (Fin n)) : Fin n :=
      if h1 : x ∈ M.image Prod.fst ∪ M.image Prod.snd then
        ⟨(eM ⟨(hexM x h1).choose, (hexM x h1).choose_spec.1⟩).1, by have := (eM ⟨_, (hexM x h1).choose_spec.1⟩).2; omega⟩
      else if h2 : x ∈ R then
        ⟨M.card + (eR ⟨x, h2⟩).1, by have := (eR ⟨x, h2⟩).2; omega⟩
      else ⟨0, by omega⟩
    apply hbad; refine ⟨c, fun x hx y hy hxy hmeet heq => ?_⟩
    dsimp only [c] at heq
    by_cases hx1 : x ∈ M.image Prod.fst ∪ M.image Prod.snd <;> by_cases hy1 : y ∈ M.image Prod.fst ∪ M.image Prod.snd
    · rw [dif_pos hx1, dif_pos hy1] at heq
      have hpq : (hexM x hx1).choose = (hexM y hy1).choose :=
        congrArg Subtype.val (eM.injective (Fin.ext (by simpa using congrArg Fin.val heq)))
      have hpx := (hexM x hx1).choose_spec.2
      have hpy : y = (hexM x hx1).choose.1 ∨ y = (hexM x hx1).choose.2 := by
        rw [hpq]; exact (hexM y hy1).choose_spec.2
      have hd := (hM.2.1 _ (hexM x hx1).choose_spec.1).2
      rcases hpx with hx' | hx' <;> rcases hpy with hy' | hy'
      · exact hxy (hx'.trans hy'.symm)
      · rw [hx', hy'] at hmeet; exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd)
      · rw [hx', hy'] at hmeet; exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd.symm)
      · exact hxy (hx'.trans hy'.symm)
    · have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hy, hy1⟩
      rw [dif_pos hx1, dif_neg hy1, dif_pos hyR] at heq
      have hv := congrArg Fin.val heq; simp only at hv; have := (eM ⟨_, (hexM x hx1).choose_spec.1⟩).2; omega
    · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hx, hx1⟩
      rw [dif_neg hx1, dif_pos hxR, dif_pos hy1] at heq
      have hv := congrArg Fin.val heq; simp only at hv; have := (eM ⟨_, (hexM y hy1).choose_spec.1⟩).2; omega
    · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hx, hx1⟩
      have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hy, hy1⟩
      rw [dif_neg hx1, dif_pos hxR, dif_neg hy1, dif_pos hyR] at heq
      have hv : M.card + (eR ⟨x, hxR⟩).1 = M.card + (eR ⟨y, hyR⟩).1 := by
        simpa using congrArg Fin.val heq
      have hveq : eR ⟨x, hxR⟩ = eR ⟨y, hyR⟩ := Fin.ext (by omega)
      exact hxy (congrArg Subtype.val (eR.injective hveq))
  by_cases hcond : S0.card = n + 5 ∨ (∃ A ⊆ S0 ×ˢ S0, (∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ A ∨ (y, x) ∈ A) ∧ (let F := A.powerset.filter fun H => ∀ v ∈ S0, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card; (F.filter (Even ·.card)).card ≠ (F.filter (Odd ·.card)).card) ∧ ∀ a ∈ S0, (A.filter (·.1 = a)).card < n)
  · exact h1 n L hn_min ⟨S0, hS0L3, hS0_loc, hcap, hbad, M, hM, hmax, hMge4, hMup, hcond⟩
  · have hne5 : S0.card ≠ n + 5 := fun h => hcond (Or.inl h)
    have hnoAT : ¬ (∃ A ⊆ S0 ×ˢ S0, (∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ A ∨ (y, x) ∈ A) ∧ (let F := A.powerset.filter fun H => ∀ v ∈ S0, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card; (F.filter (Even ·.card)).card ≠ (F.filter (Odd ·.card)).card) ∧ ∀ a ∈ S0, (A.filter (·.1 = a)).card < n) := fun h => hcond (Or.inr h)
    have hge6 : n + 6 ≤ S0.card := by omega
    exact h2 n L hn_min hsize hlin hcov hcore hsmall
      ⟨S0, hS0L3, hge6, hS0_deg, hS0_loc, hcap,
       ⟨M, hM.1, hM.2.1, hM.2.2, hMge4, hMle2, hMup⟩, hcrit, hbad, hnoAT⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
