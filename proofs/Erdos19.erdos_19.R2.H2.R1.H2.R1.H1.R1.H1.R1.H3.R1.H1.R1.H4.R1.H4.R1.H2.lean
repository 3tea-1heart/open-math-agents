import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1

-- Step Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.H2: hypothesis H2 of reduction Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1
-- Credit: @minimumnz

/- The strategy for combining the two branches was recorded by @JJYYY-JJY
   in the desk notes for this step. Both arguments in the other branch
   work without their seven-line lower bound. Here we use the port of
   the matching and coloring machinery in the R2 reduction chain. -/

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9101820f0383cba9c4ffa364a13b79b2a86f4722/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.H2.R1.H3.lean (via LTS Wiki)

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.H2.R1.H3`

Any linear space on `Fin 13` with `55 <= |L|`, `7 <= |L3| <= 11`, `max|b| <= 5`,
full 13-point support, and `not 6-colorable(L3)` contains seven pairwise
intersecting large lines (`K_7`).

Outline:
1. Cost budget from `55 <= |L|`: `sum_{a in L3} (|a|*(|a|-1) - 2) <= 46`.
2. Pass to a 7-critical subfamily `H0 subseteq L3` (`7 <= |H0| <= 11`).
3. Hall marriage theorem from `OptMCVCPort.tutte_involution_cover`.
4. Gallai disconnected-complement theorem for `k`-critical `H` with
   `2 <= 2*k - n`, `n - k <= 4`, and `n - k <= 2*k - n + 1`.
5. Join decomposition yields `u >= 7, 4, 3, 1` universal blocks for
   `n = 7, 9, 10, 11` (and rules out `n = 8`).
6. Unified kill of `n = 9, 10` (`U union R` gives `K_7`).
7. Exact 5-partition kill of `n = 11` (`(5,5,0), (5,4,1), (5,3,2), (4,4,2), (4,3,3)`).
-/

namespace E19N13H4H2H3

open Finset
open scoped Classical

/-- Proper `k`-coloring of a family of blocks by intersection. -/
private def ColK (k : ℕ) (H : Finset (Finset (Fin 13))) : Prop :=
  ∃ c : H → Fin k, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- Complement graph on a family of blocks: adjacent iff distinct and disjoint. -/
private def compGraph (H : Finset (Finset (Fin 13))) : SimpleGraph H where
  Adj A B := A ≠ B ∧ Disjoint A.1 B.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma compGraph_adj {H : Finset (Finset (Fin 13))} {A B : H} :
    (compGraph H).Adj A B ↔ A ≠ B ∧ Disjoint A.1 B.1 := Iff.rfl

/-- `k`-criticality: not `(k-1)`-colorable, every proper erasure is `(k-1)`-colorable. -/
private def IsCrit (k : ℕ) (H : Finset (Finset (Fin 13))) : Prop :=
  1 ≤ k ∧ ¬ ColK (k - 1) H ∧ ∀ B ∈ H, ColK (k - 1) (H.erase B)

/-- Universal blocks in `H`: those intersecting every other block of `H`. -/
def univBlocks (H : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  H.filter fun A => ∀ B ∈ H, B ≠ A → (A ∩ B).Nonempty

/-- A matching of a simple graph represented as a partial involution. -/
private def IsMatchFn {V : Type*} (G : SimpleGraph V) (f : V → Option V) : Prop :=
  ∀ u v : V, f u = some v → G.Adj u v ∧ f v = some u

/- ## Section 1: Pair-budget cost bound -/

lemma cost_bound
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) :
    ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card * (a.card - 1) - 2) ≤ 46 := by
  set L3 := L.filter (fun b => 3 ≤ b.card)
  set L2 := L.filter (fun b => b.card = 2)
  have hdeg_sum : ∑ v : Fin 13,
      ((L2.filter fun e => v ∈ e).card +
       ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1)) = 156 := by
    have hpt : ∀ v : Fin 13,
        (L2.filter fun e => v ∈ e).card +
        ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) = 12 := fun v =>
      E19H4Analytic.deg_L2_add_sum_L3 L hsize hlin hcov v
    simp [hpt]
  rw [Finset.sum_add_distrib] at hdeg_sum
  have hsum2 : ∑ v : Fin 13, (L2.filter fun e => v ∈ e).card = 2 * L2.card := by
    have hrew : ∀ v : Fin 13,
        (L2.filter fun e => v ∈ e).card =
        ∑ e ∈ L2, if v ∈ e then 1 else 0 := fun v => by rw [Finset.card_filter]
    have h1 : ∑ v : Fin 13, (L2.filter fun e => v ∈ e).card =
        ∑ v : Fin 13, ∑ e ∈ L2, if v ∈ e then 1 else 0 :=
      Finset.sum_congr rfl fun v _ => hrew v
    rw [h1, Finset.sum_comm]
    have h2 : ∀ e ∈ L2, (∑ v : Fin 13, if v ∈ e then 1 else 0) = 2 := by
      intro e he
      rw [← Finset.card_filter]
      have hfe : (Finset.univ.filter fun v : Fin 13 => v ∈ e) = e := by ext v; simp
      rw [hfe]
      exact (Finset.mem_filter.mp he).2
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum3 : ∑ v : Fin 13, ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) =
      ∑ a ∈ L3, a.card * (a.card - 1) := by
    have h1 : ∑ v : Fin 13, ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) =
        ∑ v : Fin 13, ∑ a ∈ L3, if v ∈ a then a.card - 1 else 0 :=
      Finset.sum_congr rfl fun v _ => Finset.sum_filter _ _
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hfa : (Finset.univ.filter fun v : Fin 13 => v ∈ a) = a := by ext v; simp
    rw [hfa]
  rw [hsum2, hsum3] at hdeg_sum
  have hpart : L2.card + L3.card = L.card := by
    have hdisj : Disjoint L2 L3 := by
      rw [Finset.disjoint_left]; intro a h1 h2
      have c1 := (Finset.mem_filter.mp h1).2
      have c2 := (Finset.mem_filter.mp h2).2
      omega
    have hu : L2 ∪ L3 = L := by
      ext a; simp only [L2, L3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ha; have := hsize a ha
        by_cases hc : a.card = 2
        · exact Or.inl ⟨ha, hc⟩
        · exact Or.inr ⟨ha, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hu]
  have hsum_add : ∑ a ∈ L3, (a.card * (a.card - 1) - 2) + 2 * L3.card =
      ∑ a ∈ L3, a.card * (a.card - 1) := by
    have h2 : 2 * L3.card = ∑ _a ∈ L3, 2 := by simp [mul_comm]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha3 : 3 ≤ a.card := (Finset.mem_filter.mp ha).2
    have hge : 2 ≤ a.card * (a.card - 1) := by
      have h1 : 2 ≤ a.card - 1 := by omega
      nlinarith
    omega
  omega

private lemma card_ge4_le_one
    {L3 H : Finset (Finset (Fin 13))}
    (hHL3 : H ⊆ L3)
    (hL3 : ∀ a ∈ L3, 3 ≤ a.card)
    (hcost : ∑ a ∈ L3, (a.card * (a.card - 1) - 2) ≤ 46)
    (hH9 : 9 ≤ H.card) :
    (H.filter fun a => 4 ≤ a.card).card ≤ 1 := by
  have hsub : ∑ a ∈ H, (a.card * (a.card - 1) - 2) ≤ 46 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hHL3 (fun _ _ _ => Nat.zero_le _)).trans hcost
  set G4 := H.filter fun a => 4 ≤ a.card
  set G3 := H.filter fun a => ¬ 4 ≤ a.card
  have hpart : G4.card + G3.card = H.card := Finset.card_filter_add_card_filter_not _
  have hsplit : ∑ a ∈ G4, (a.card * (a.card - 1) - 2) +
      ∑ a ∈ G3, (a.card * (a.card - 1) - 2) =
      ∑ a ∈ H, (a.card * (a.card - 1) - 2) := Finset.sum_filter_add_sum_filter_not _ _ _
  have hG4 : 10 * G4.card ≤ ∑ a ∈ G4, (a.card * (a.card - 1) - 2) := by
    calc 10 * G4.card = ∑ _a ∈ G4, 10 := by simp [mul_comm]
      _ ≤ ∑ a ∈ G4, (a.card * (a.card - 1) - 2) := Finset.sum_le_sum fun a ha => by
          have h4 := (Finset.mem_filter.mp ha).2
          have h3 : 3 ≤ a.card - 1 := by omega
          have h12 : 12 ≤ a.card * (a.card - 1) := by nlinarith
          omega
  have hG3 : 4 * G3.card ≤ ∑ a ∈ G3, (a.card * (a.card - 1) - 2) := by
    calc 4 * G3.card = ∑ _a ∈ G3, 4 := by simp [mul_comm]
      _ ≤ ∑ a ∈ G3, (a.card * (a.card - 1) - 2) := Finset.sum_le_sum fun a ha => by
          have h3 := hL3 a (hHL3 (Finset.mem_filter.mp ha).1)
          have h2 : 2 ≤ a.card - 1 := by omega
          have h6 : 6 ≤ a.card * (a.card - 1) := by nlinarith
          omega
  omega

private lemma all_card_three_of_card11
    {L3 H : Finset (Finset (Fin 13))}
    (hHL3 : H ⊆ L3)
    (hL3 : ∀ a ∈ L3, 3 ≤ a.card)
    (hcost : ∑ a ∈ L3, (a.card * (a.card - 1) - 2) ≤ 46)
    (hH11 : 11 ≤ H.card) :
    ∀ a ∈ H, a.card = 3 := by
  have hsub : ∑ a ∈ H, (a.card * (a.card - 1) - 2) ≤ 46 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hHL3 (fun _ _ _ => Nat.zero_le _)).trans hcost
  intro a ha
  have ha3 : 3 ≤ a.card := hL3 a (hHL3 ha)
  by_contra hne
  have ha4 : 4 ≤ a.card := by omega
  have hsplit := Finset.add_sum_erase H (fun x => x.card * (x.card - 1) - 2) ha
  have her : 4 * (H.erase a).card ≤ ∑ x ∈ H.erase a, (x.card * (x.card - 1) - 2) := by
    calc 4 * (H.erase a).card = ∑ _x ∈ H.erase a, 4 := by simp [mul_comm]
      _ ≤ ∑ x ∈ H.erase a, (x.card * (x.card - 1) - 2) := Finset.sum_le_sum fun x hx => by
          have h3 := hL3 x (hHL3 (Finset.mem_erase.mp hx).2)
          have h2 : 2 ≤ x.card - 1 := by omega
          have h6 : 6 ≤ x.card * (x.card - 1) := by nlinarith
          omega
  have hca : (H.erase a).card = H.card - 1 := Finset.card_erase_of_mem ha
  have ha10 : 10 ≤ a.card * (a.card - 1) - 2 := by
    have h3 : 3 ≤ a.card - 1 := by omega
    have h12 : 12 ≤ a.card * (a.card - 1) := by nlinarith
    omega
  omega

private lemma card_le4_of_card9
    {L3 H : Finset (Finset (Fin 13))}
    (hHL3 : H ⊆ L3)
    (hL3 : ∀ a ∈ L3, 3 ≤ a.card)
    (hcost : ∑ a ∈ L3, (a.card * (a.card - 1) - 2) ≤ 46)
    (hH9 : 9 ≤ H.card) :
    ∀ a ∈ H, a.card ≤ 4 := by
  have hsub : ∑ a ∈ H, (a.card * (a.card - 1) - 2) ≤ 46 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hHL3 (fun _ _ _ => Nat.zero_le _)).trans hcost
  intro a ha
  by_contra hgt
  have ha5 : 5 ≤ a.card := by omega
  have hsplit := Finset.add_sum_erase H (fun x => x.card * (x.card - 1) - 2) ha
  have her : 4 * (H.erase a).card ≤ ∑ x ∈ H.erase a, (x.card * (x.card - 1) - 2) := by
    calc 4 * (H.erase a).card = ∑ _x ∈ H.erase a, 4 := by simp [mul_comm]
      _ ≤ ∑ x ∈ H.erase a, (x.card * (x.card - 1) - 2) := Finset.sum_le_sum fun x hx => by
          have h3 := hL3 x (hHL3 (Finset.mem_erase.mp hx).2)
          have h2 : 2 ≤ x.card - 1 := by omega
          have h6 : 6 ≤ x.card * (x.card - 1) := by nlinarith
          omega
  have hca : (H.erase a).card = H.card - 1 := Finset.card_erase_of_mem ha
  have ha18 : 18 ≤ a.card * (a.card - 1) - 2 := by
    have h4 : 4 ≤ a.card - 1 := by omega
    have h20 : 20 ≤ a.card * (a.card - 1) := by nlinarith
    omega
  omega

/- ## Section 2: Coloring and criticality basics -/

private lemma colK_mono {k₁ k₂ : ℕ} {H : Finset (Finset (Fin 13))} (hk : k₁ ≤ k₂)
    (hc : ColK k₁ H) : ColK k₂ H := by
  rcases hc with ⟨c, hc⟩
  exact ⟨fun x => Fin.castLE hk (c x), fun A B hne hmeet heq =>
    hc A B hne hmeet (Fin.castLE_injective hk heq)⟩

private lemma colK_subset {k : ℕ} {H₁ H₂ : Finset (Finset (Fin 13))} (hsub : H₁ ⊆ H₂)
    (hc : ColK k H₂) : ColK k H₁ := by
  rcases hc with ⟨c, hc⟩
  exact ⟨fun x => c ⟨x.1, hsub x.2⟩, fun A B hne hmeet heq =>
    hc ⟨A.1, hsub A.2⟩ ⟨B.1, hsub B.2⟩ (fun h => hne (Subtype.ext (congrArg (fun z : H₂ => z.1) h))) hmeet heq⟩

private lemma colK_of_card_le {k : ℕ} {H : Finset (Finset (Fin 13))} (h : H.card ≤ k) :
    ColK k H := by
  let e : H ≃ Fin H.card := Fintype.equivFinOfCardEq (Fintype.card_coe H)
  exact ⟨fun x => Fin.castLE h (e x), fun A B hne _ heq =>
    hne (e.injective (Fin.castLE_injective h heq))⟩

private lemma colK_empty (k : ℕ) : ColK k ∅ := colK_of_card_le (Nat.zero_le k)

private lemma colK_union {k₁ k₂ : ℕ} {H₁ H₂ : Finset (Finset (Fin 13))}
    (hc1 : ColK k₁ H₁) (hc2 : ColK k₂ H₂) : ColK (k₁ + k₂) (H₁ ∪ H₂) := by
  rcases hc1 with ⟨c1, hc1⟩
  rcases hc2 with ⟨c2, hc2⟩
  refine ⟨fun x => if hx : x.1 ∈ H₁ then Fin.castAdd k₂ (c1 ⟨x.1, hx⟩)
    else Fin.natAdd k₁ (c2 ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩), ?_⟩
  intro A B hne hmeet heq
  by_cases hA : A.1 ∈ H₁ <;> by_cases hB : B.1 ∈ H₁
  · simp only [dif_pos hA, dif_pos hB] at heq
    have := Fin.val_eq_of_eq heq
    simp only [Fin.val_castAdd] at this
    exact hc1 ⟨A.1, hA⟩ ⟨B.1, hB⟩ (fun h => hne (Subtype.ext (congrArg (fun z : H₁ => z.1) h))) hmeet
      (Fin.ext this)
  · simp only [dif_pos hA, dif_neg hB] at heq
    have := Fin.val_eq_of_eq heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  · simp only [dif_neg hA, dif_pos hB] at heq
    have := Fin.val_eq_of_eq heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  · simp only [dif_neg hA, dif_neg hB] at heq
    have := Fin.val_eq_of_eq heq
    simp only [Fin.val_natAdd] at this
    exact hc2 ⟨A.1, (Finset.mem_union.mp A.2).resolve_left hA⟩
      ⟨B.1, (Finset.mem_union.mp B.2).resolve_left hB⟩
      (fun h => hne (Subtype.ext (congrArg (fun z : H₂ => z.1) h))) hmeet
      (Fin.ext (by omega))

private lemma colK_of_image_le {k m : ℕ} {H : Finset (Finset (Fin 13))}
    (c : H → Fin m) (hc : ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (himg : (Finset.univ.image c).card ≤ k) : ColK k H := by
  let S := Finset.univ.image c
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  refine ⟨fun x => Fin.castLE himg (e ⟨c x, Finset.mem_image_of_mem c (Finset.mem_univ x)⟩), ?_⟩
  intro A B hne hmeet heq
  have h1 := e.injective (Fin.castLE_injective himg heq)
  exact hc A B hne hmeet (congrArg Subtype.val h1)

lemma exists_critical {k : ℕ} (hk : 1 ≤ k) {H : Finset (Finset (Fin 13))}
    (hno : ¬ ColK (k - 1) H) : ∃ H0 ⊆ H, IsCrit k H0 := by
  induction hn : H.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_cases hmin : ∀ B ∈ H, ColK (k - 1) (H.erase B)
    · exact ⟨H, Subset.rfl, hk, hno, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨B, hBH, hnoB⟩
      have hlt : (H.erase B).card < n := by rw [Finset.card_erase_of_mem hBH, hn]; have := Finset.card_pos.mpr ⟨B, hBH⟩; omega
      obtain ⟨H0, hsub, hcrit⟩ := ih (H.erase B).card hlt hnoB rfl
      exact ⟨H0, hsub.trans (Finset.erase_subset B H), hcrit⟩

private lemma crit_card_ge {k : ℕ} {H : Finset (Finset (Fin 13))} (hc : IsCrit k H) :
    k ≤ H.card := by
  by_contra hlt
  exact hc.2.1 (colK_of_card_le (by omega))

private lemma crit_deg_ge {k : ℕ} {H : Finset (Finset (Fin 13))} (hc : IsCrit k H)
    {B : Finset (Fin 13)} (hBH : B ∈ H) :
    k - 1 ≤ (H.filter fun A => A ≠ B ∧ (A ∩ B).Nonempty).card := by
  by_contra hlt
  obtain ⟨c, hc_prop⟩ := hc.2.2 B hBH
  let N := (H.erase B).attach.filter fun x => (x.1 ∩ B).Nonempty
  have hN_card : N.card < k - 1 := by
    have hbij : N.card = (H.filter fun A => A ≠ B ∧ (A ∩ B).Nonempty).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        have hxe := Finset.mem_erase.mp x.2
        exact Finset.mem_filter.mpr ⟨hxe.2, hxe.1, hx'.2⟩
      · intro x _ y _ hxy; exact Subtype.ext hxy
      · intro A hA
        have hA' := Finset.mem_filter.mp hA
        refine ⟨⟨A, Finset.mem_erase.mpr ⟨hA'.2.1, hA'.1⟩⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hA'.2.2⟩
    omega
  have hfree : ((Finset.univ : Finset (Fin (k - 1))) \ N.image c).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hsub : (Finset.univ : Finset (Fin (k - 1))) ⊆ N.image c := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hle
    have := Finset.card_image_le (f := c) (s := N)
    omega
  obtain ⟨colB, hcolB⟩ := hfree
  have hcolB_not : colB ∉ N.image c := (Finset.mem_sdiff.mp hcolB).2
  apply hc.2.1
  refine ⟨fun x => if hx : x.1 = B then colB else c ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩, ?_⟩
  intro X Y hne hmeet heq
  by_cases hX : X.1 = B <;> by_cases hY : Y.1 = B
  · exact hne (Subtype.ext (hX.trans hY.symm))
  · simp only [dif_pos hX, dif_neg hY] at heq
    apply hcolB_not
    refine Finset.mem_image.mpr ⟨⟨Y.1, Finset.mem_erase.mpr ⟨hY, Y.2⟩⟩, ?_, heq.symm⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
    rw [Finset.inter_comm]; exact hX ▸ hmeet
  · simp only [dif_neg hX, dif_pos hY] at heq
    apply hcolB_not
    refine Finset.mem_image.mpr ⟨⟨X.1, Finset.mem_erase.mpr ⟨hX, X.2⟩⟩, ?_, heq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hY ▸ hmeet⟩
  · simp only [dif_neg hX, dif_neg hY] at heq
    exact hc_prop ⟨X.1, Finset.mem_erase.mpr ⟨hX, X.2⟩⟩ ⟨Y.1, Finset.mem_erase.mpr ⟨hY, Y.2⟩⟩
      (fun h => hne (Subtype.ext (congrArg (fun z : H.erase B => z.1) h))) hmeet heq

/-- A matching in `compGraph H` with `H.card + unmatched <= 2 * k` yields a `k`-coloring of `H`. -/
private lemma colK_of_matching {k : ℕ} {H : Finset (Finset (Fin 13))}
    (f : H → Option H) (hf : IsMatchFn (compGraph H) f)
    (hcard : H.card + (Finset.univ.filter fun v : H => (f v).isNone).card ≤ 2 * k) :
    ColK k H := by
  let eH : H ≃ Fin H.card := Fintype.equivFinOfCardEq (Fintype.card_coe H)
  let rep : H → H := fun v => match f v with
    | none => v
    | some w => if eH v ≤ eH w then v else w
  let R := Finset.univ.image rep
  have hR_le : R.card ≤ k := by
    let U := Finset.univ.filter fun v : H => (f v).isNone
    let M := Finset.univ.filter fun v : H => (f v).isSome
    let R1 := M.filter fun v => rep v = v
    have hR_sub : R ⊆ U ∪ R1 := by
      intro r hr
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr
      cases hfv : f v with
      | none =>
        dsimp only [rep]; rw [hfv]; dsimp only
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfv]⟩)
      | some w =>
        have hfw : f w = some v := (hf v w hfv).2
        have hne : v ≠ w := (hf v w hfv).1.ne
        dsimp only [rep]; rw [hfv]; dsimp only
        by_cases hle : eH v ≤ eH w
        · rw [if_pos hle]
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfv]⟩, by dsimp only [rep]; rw [hfv]; dsimp only; rw [if_pos hle]⟩)
        · rw [if_neg hle]
          have hle2 : eH w ≤ eH v := le_of_not_ge hle
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfw]⟩, by dsimp only [rep]; rw [hfw]; dsimp only; rw [if_pos hle2]⟩)
    let R2 := M.filter fun v => ¬ (rep v = v)
    have hR1_eq_R2 : R1.card = R2.card := by
      refine Finset.card_bij (fun v _ => (f v).getD v) ?_ ?_ ?_
      · intro v hv
        have hvM := (Finset.mem_filter.mp hv).1
        have hv_rep := (Finset.mem_filter.mp hv).2
        have hsome := (Finset.mem_filter.mp hvM).2
        cases hfv : f v with
        | none => simp [hfv] at hsome
        | some w =>
          simp only [Option.getD_some]
          have hfw : f w = some v := (hf v w hfv).2
          have hne : v ≠ w := (hf v w hfv).1.ne
          have hlt : eH v < eH w := by
            dsimp only [rep] at hv_rep; rw [hfv] at hv_rep; dsimp only at hv_rep
            by_cases hle : eH v ≤ eH w
            · exact lt_of_le_of_ne hle (fun h => hne (eH.injective h))
            · rw [if_neg hle] at hv_rep; exact (hne hv_rep.symm).elim
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfw]⟩, ?_⟩
          dsimp only [rep]; rw [hfw]; dsimp only; rw [if_neg (not_le.mpr hlt)]; exact hne
      · intro v₁ hv₁ v₂ hv₂ heq
        have hs1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
        have hs2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
        cases hf1 : f v₁ with
        | none => simp [hf1] at hs1
        | some w₁ =>
          cases hf2 : f v₂ with
          | none => simp [hf2] at hs2
          | some w₂ =>
            simp only [hf1, hf2, Option.getD_some] at heq
            subst heq
            have h1 := (hf v₁ w₁ hf1).2
            have h2 := (hf v₂ w₁ hf2).2
            exact Option.some.inj (h1.symm.trans h2)
      · intro w hw
        have hwM := (Finset.mem_filter.mp hw).1
        have hw_nrep := (Finset.mem_filter.mp hw).2
        have hsome := (Finset.mem_filter.mp hwM).2
        cases hfw : f w with
        | none => simp [hfw] at hsome
        | some v =>
          have hfv : f v = some w := (hf w v hfw).2
          have hne : w ≠ v := (hf w v hfw).1.ne
          have hlt : eH v < eH w := by
            dsimp only [rep] at hw_nrep; rw [hfw] at hw_nrep; dsimp only at hw_nrep
            by_cases hle : eH w ≤ eH v
            · rw [if_pos hle] at hw_nrep; exact (hw_nrep rfl).elim
            · exact not_le.mp hle
          refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfv]⟩, ?_⟩, ?_⟩
          · dsimp only [rep]; rw [hfv]; dsimp only; rw [if_pos (le_of_lt hlt)]
          · simp [hfv]
    have hM_part : R1.card + R2.card = M.card := Finset.card_filter_add_card_filter_not _
    have hUM : U.card + M.card = H.card := by
      have h1 : M = Finset.univ.filter fun v : H => ¬ (f v).isNone := by
        ext v; simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_ne_none, Option.isNone_iff_eq_none]
      rw [h1]
      have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset H))
        (p := fun v => (f v).isNone)
      simpa [U, Fintype.card_coe] using h2
    have hR_le_UR1 : R.card ≤ U.card + R1.card :=
      (Finset.card_le_card hR_sub).trans (Finset.card_union_le U R1)
    change H.card + U.card ≤ 2 * k at hcard
    omega
  let eR : R ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  refine ⟨fun v => Fin.castLE hR_le (eR ⟨rep v, Finset.mem_image_of_mem rep (Finset.mem_univ v)⟩), ?_⟩
  intro A B hne hmeet heq
  have hrep_eq : rep A = rep B :=
    congrArg Subtype.val (eR.injective (Fin.castLE_injective hR_le heq))
  have hAB_f : f A = some B ∨ A = B := by
    cases hfA : f A with
    | none =>
      dsimp only [rep] at hrep_eq; rw [hfA] at hrep_eq
      cases hfB : f B with
      | none => rw [hfB] at hrep_eq; exact Or.inr hrep_eq
      | some wB =>
        rw [hfB] at hrep_eq
        dsimp only at hrep_eq
        split_ifs at hrep_eq
        · exact Or.inr hrep_eq
        · have hfw : f wB = some B := (hf B wB hfB).2
          rw [← hrep_eq, hfA] at hfw; cases hfw
    | some wA =>
      dsimp only [rep] at hrep_eq; rw [hfA] at hrep_eq
      cases hfB : f B with
      | none =>
        rw [hfB] at hrep_eq
        dsimp only at hrep_eq
        split_ifs at hrep_eq
        · exact Or.inr hrep_eq
        · have hfw : f wA = some A := (hf A wA hfA).2
          rw [hrep_eq, hfB] at hfw; cases hfw
      | some wB =>
        rw [hfB] at hrep_eq
        dsimp only at hrep_eq
        split_ifs at hrep_eq
        · exact Or.inr hrep_eq
        · have hfw := (hf B wB hfB).2; rw [← hrep_eq, hfA] at hfw
          exact Or.inl hfw
        · exact Or.inl (congrArg some hrep_eq)
        · have h1 := (hf A wA hfA).2; have h2 := (hf B wB hfB).2
          rw [hrep_eq] at h1
          exact Or.inr (Option.some.inj (h1.symm.trans h2))
  rcases hAB_f with hAB | rfl
  · exact Finset.disjoint_iff_ne.mp (compGraph_adj.mp (hf A B hAB).1).2 _ (Finset.mem_inter.mp hmeet.choose_spec).1 _ (Finset.mem_inter.mp hmeet.choose_spec).2 rfl
  · exact hne rfl

/- ## Section 3: Hall marriage theorem via `OptMCVCPort.tutte_involution_cover` -/

private lemma hall_matching {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (A : Finset α) (B : Finset β) (adj : α → β → Prop)
    (hhall : ∀ X ⊆ A, X.card ≤ (B.filter fun b => ∃ a ∈ X, adj a b).card) :
    ∃ g : α → β, (∀ a ∈ A, g a ∈ B ∧ adj a (g a)) ∧ Set.InjOn g A := by
  let V := A ⊕ B
  let G : SimpleGraph V := {
    Adj := fun x y => match x, y with
      | Sum.inl a, Sum.inr b => adj a.1 b.1
      | Sum.inr b, Sum.inl a => adj a.1 b.1
      | _, _ => False
    symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
    loopless := ⟨by rintro (a | b) h <;> exact h⟩
  }
  let T : Finset V := Finset.univ.image Sum.inl
  have htutte : ∀ S : Finset V,
      let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
      ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard ≤ S.card + 0 := by
    intro S
    dsimp only
    let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
    let Cset : Set GS.ConnectedComponent := {c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}
    have hsing : ∀ c ∈ Cset, ∃ a : A, ∃ haS : Sum.inl a ∉ S,
        c = GS.connectedComponentMk ⟨Sum.inl a, ⟨trivial, haS⟩⟩ ∧
        ∀ b : B, adj a.1 b.1 → Sum.inr b ∈ S := by
      intro c hc
      obtain ⟨x, hx⟩ := c.nonempty_supp
      have hxT : x.1 ∈ T := hc.2 x hx
      obtain ⟨a, _, hxa⟩ := Finset.mem_image.mp hxT
      have haS : Sum.inl a ∉ S := by rw [hxa]; exact x.2.2
      have hxeq : x = ⟨Sum.inl a, ⟨trivial, haS⟩⟩ := Subtype.ext hxa.symm
      have hceq : c = GS.connectedComponentMk ⟨Sum.inl a, ⟨trivial, haS⟩⟩ := by
        rw [← hxeq]; exact ((SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx).symm
      refine ⟨a, haS, hceq, fun b hab => ?_⟩
      by_contra hbS
      let y : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨Sum.inr b, ⟨trivial, hbS⟩⟩
      have hadj : GS.Adj ⟨Sum.inl a, ⟨trivial, haS⟩⟩ y :=
        SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨by simp, haS, by simp, hbS, hab⟩)
      have hyc : y ∈ c.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, hceq, SimpleGraph.ConnectedComponent.eq]
        exact SimpleGraph.Adj.reachable hadj.symm
      have hyT : y.1 ∈ T := hc.2 y hyc
      obtain ⟨a', _, ha'⟩ := Finset.mem_image.mp hyT
      cases ha'
    let X : Finset α := A.filter fun a => ∃ haA : a ∈ A, ∃ haS : Sum.inl (⟨a, haA⟩ : A) ∉ S,
      GS.connectedComponentMk ⟨Sum.inl ⟨a, haA⟩, ⟨trivial, haS⟩⟩ ∈ Cset
    have hC_le_X : Cset.ncard ≤ X.card := by
      have hsub : Cset ⊆ (fun x : X =>
          have hx := Finset.mem_filter.mp x.2
          GS.connectedComponentMk ⟨Sum.inl ⟨x.1, hx.1⟩, ⟨trivial, hx.2.choose_spec.choose⟩⟩) '' Set.univ := by
        intro c hc
        obtain ⟨a, haS, hceq, _⟩ := hsing c hc
        have haX : a.1 ∈ X := Finset.mem_filter.mpr ⟨a.2, a.2, haS, hceq ▸ hc⟩
        refine ⟨⟨a.1, haX⟩, Set.mem_univ _, ?_⟩
        rw [hceq]
      calc Cset.ncard ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ (Set.univ : Set X).ncard := Set.ncard_image_le (Set.toFinite _)
        _ = X.card := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hN_sub : (B.filter fun b => ∃ a ∈ X, adj a b).card ≤ S.card := by
      let NB := B.filter fun b => ∃ a ∈ X, adj a b
      have hinj : ∀ b ∈ NB, ∃ hbB : b ∈ B, Sum.inr (⟨b, hbB⟩ : B) ∈ S := by
        intro b hb
        have hb' := Finset.mem_filter.mp hb
        obtain ⟨a, haX, hab⟩ := hb'.2
        have ha' := Finset.mem_filter.mp haX
        obtain ⟨haA, haS, hcC⟩ := ha'.2
        obtain ⟨a', haS', hceq, hnb⟩ := hsing _ hcC
        have ha_eq : a' = ⟨a, haA⟩ := by
          have hmem : (⟨Sum.inl ⟨a, haA⟩, ⟨trivial, haS⟩⟩ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts) ∈
              (GS.connectedComponentMk ⟨Sum.inl ⟨a, haA⟩, ⟨trivial, haS⟩⟩).supp :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
          rw [hceq] at hmem
          have hreach : GS.Reachable ⟨Sum.inl ⟨a, haA⟩, ⟨trivial, haS⟩⟩ ⟨Sum.inl a', ⟨trivial, haS'⟩⟩ :=
            SimpleGraph.ConnectedComponent.eq.mp ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hmem)
          rcases hreach with ⟨w⟩
          cases w with
          | nil => rfl
          | @cons u v z huv _ =>
            have hvt : v.1 ∈ T := hcC.2 v (by
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
              exact SimpleGraph.Adj.reachable huv.symm)
            obtain ⟨a'', _, ha''⟩ := Finset.mem_image.mp hvt
            have h1 : G.Adj (Sum.inl ⟨a, haA⟩) v.1 := (SimpleGraph.Subgraph.deleteVerts_adj.mp huv).2.2.2.2
            rw [← ha''] at h1
            exact h1.elim
        exact ⟨hb'.1, hnb ⟨b, hb'.1⟩ (by simpa [ha_eq] using hab)⟩
      calc NB.card = (NB.attach.image fun b => Sum.inr (⟨b.1, (Finset.mem_filter.mp b.2).1⟩ : B)).card := by
            rw [Finset.card_image_of_injective]
            · simp
            · intro x y hxy; dsimp only at hxy; exact Subtype.ext (congrArg (fun z : B => z.1) (Sum.inr.inj (α := A) (β := B) hxy))
        _ ≤ S.card := Finset.card_le_card fun s hs => by
            obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hs
            exact (hinj b.1 b.2).2
    have hX_le := hhall X (Finset.filter_subset _ A)
    change Cset.ncard ≤ S.card + 0
    omega
  obtain ⟨f, hf, hnone⟩ := OptMCVCPort.tutte_involution_cover G T 0 htutte
  have hall_some : ∀ a : A, ∃ b : B, f (Sum.inl a) = some (Sum.inr b) ∧ adj a.1 b.1 := by
    intro a
    have haT : Sum.inl a ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ a)
    have hnotNone : ¬ (f (Sum.inl a)).isNone := by
      intro h
      have hmem : Sum.inl a ∈ T.filter (fun v => (f v).isNone) := Finset.mem_filter.mpr ⟨haT, h⟩
      have hpos : 0 < (T.filter (fun v => (f v).isNone)).card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    cases hfa : f (Sum.inl a) with
    | none => simp [hfa] at hnotNone
    | some y =>
      have hadj := (hf (Sum.inl a) y hfa).1
      cases y with
      | inl a' => exact hadj.elim
      | inr b => exact ⟨b, rfl, hadj⟩
  by_cases hBne : B.Nonempty
  · obtain ⟨b0, _⟩ := hBne
    let g : α → β := fun a => if ha : a ∈ A then (hall_some ⟨a, ha⟩).choose.1 else b0
    refine ⟨g, fun a ha => ?_, fun a₁ ha₁ a₂ ha₂ heq => ?_⟩
    · dsimp only [g]; rw [dif_pos ha]
      exact ⟨(hall_some ⟨a, ha⟩).choose.2, (hall_some ⟨a, ha⟩).choose_spec.2⟩
    · dsimp only [g] at heq
      rw [Finset.mem_coe] at ha₁ ha₂
      rw [dif_pos ha₁, dif_pos ha₂] at heq
      have hbe : (hall_some ⟨a₁, ha₁⟩).choose = (hall_some ⟨a₂, ha₂⟩).choose := Subtype.ext heq
      have h1 := (hf _ _ (hall_some ⟨a₁, ha₁⟩).choose_spec.1).2
      have h2 := (hf _ _ (hall_some ⟨a₂, ha₂⟩).choose_spec.1).2
      rw [hbe] at h1
      have h3 := Sum.inl.inj (Option.some.inj (h1.symm.trans h2))
      exact congrArg Subtype.val h3
  · have hAempty : A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have h1 := hhall {a} (Finset.singleton_subset_iff.mpr ha)
      simp only [Finset.card_singleton] at h1
      have h0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
      simp [h0] at h1
    subst hAempty
    exact ⟨fun _ => Classical.arbitrary β, fun _ ha => (Finset.notMem_empty _ ha).elim,
      fun _ ha => (Finset.notMem_empty _ ha).elim⟩

/- ## Section 4: Gallai disconnected-complement theorem for small critical graphs -/

private lemma gallai_disconnected {k : ℕ} {H : Finset (Finset (Fin 13))}
    (hcrit : IsCrit k H)
    (hk2 : 2 ≤ k)
    (hkn : k ≤ H.card)
    (h2k : 2 ≤ 2 * k - H.card)
    (hdiff : H.card - k ≤ 4)
    (hdiff2 : H.card - k ≤ 2 * k - H.card + 1) :
    ¬ (compGraph H).Connected := by
  intro hconn
  set G := compGraph H
  set n := H.card
  set deficit := 2 * k - n
  have hno_match : ¬ ∃ f : H → Option H, IsMatchFn G f ∧
      (Finset.univ.filter fun v : H => (f v).isNone).card ≤ deficit - 1 := by
    rintro ⟨f, hf, hle⟩
    apply hcrit.2.1
    refine colK_of_matching f hf ?_
    have hpar : (n - (Finset.univ.filter fun v : H => (f v).isNone).card) % 2 = 0 := by
      let M := Finset.univ.filter fun v : H => (f v).isSome
      have hUM : (Finset.univ.filter fun v : H => (f v).isNone).card + M.card = n := by
        have h1 : M = Finset.univ.filter fun v : H => ¬ (f v).isNone := by
          ext v; simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_ne_none, Option.isNone_iff_eq_none]
        rw [h1]
        simpa [n, Fintype.card_coe] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset H))
            (p := fun v => (f v).isNone)
      let eH : H ≃ Fin n := Fintype.equivFinOfCardEq (Fintype.card_coe H)
      let M1 := M.filter fun v => match f v with | some w => eH v < eH w | none => False
      let M2 := M.filter fun v => ¬ (match f v with | some w => eH v < eH w | none => False)
      have hM12 : M1.card = M2.card := by
        refine Finset.card_bij (fun v _ => (f v).getD v) ?_ ?_ ?_
        · intro v hv
          have hv1 := Finset.mem_filter.mp hv
          have hsome := (Finset.mem_filter.mp hv1.1).2
          cases hfv : f v with
          | none => simp [hfv] at hsome
          | some w =>
            simp only [Option.getD_some]
            have hlt : eH v < eH w := by simpa [hfv] using hv1.2
            have hfw : f w = some v := (hf v w hfv).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfw]⟩, ?_⟩
            simp [hfw, not_lt.mpr (le_of_lt hlt)]
        · intro v₁ hv₁ v₂ hv₂ heq
          have hs1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
          have hs2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
          cases hf1 : f v₁ with
          | none => simp [hf1] at hs1
          | some w₁ =>
            cases hf2 : f v₂ with
            | none => simp [hf2] at hs2
            | some w₂ =>
              simp only [hf1, hf2, Option.getD_some] at heq
              subst heq
              exact Option.some.inj ((hf v₁ w₁ hf1).2.symm.trans (hf v₂ w₁ hf2).2)
        · intro w hw
          have hw2 := Finset.mem_filter.mp hw
          have hsome := (Finset.mem_filter.mp hw2.1).2
          cases hfw : f w with
          | none => simp [hfw] at hsome
          | some v =>
            have hfv : f v = some w := (hf w v hfw).2
            have hne : w ≠ v := (hf w v hfw).1.ne
            have hnotlt : ¬ eH w < eH v := by simpa [hfw] using hw2.2
            have hlt : eH v < eH w := lt_of_le_of_ne (not_lt.mp hnotlt) (fun h => hne (eH.injective h.symm))
            refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfv]⟩, by simp [hfv, hlt]⟩, ?_⟩
            simp [hfv]
      have hMp : M1.card + M2.card = M.card := Finset.card_filter_add_card_filter_not _
      omega
    omega
  have hexS : ∃ S : Finset H,
      S.card + deficit ≤ ((⊤ : G.Subgraph).deleteVerts (S : Set H)).coe.oddComponents.ncard := by
    by_contra hno
    push Not at hno
    apply hno_match
    obtain ⟨f, hf, hle⟩ := OptMCVCPort.tutte_involution_cover G Finset.univ (deficit - 1) fun S => by
      have hS := hno S
      have hsub : {c ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set H)).coe.oddComponents |
          ∀ x ∈ c.supp, x.1 ∈ (Finset.univ : Finset H)} ⊆
          ((⊤ : G.Subgraph).deleteVerts (S : Set H)).coe.oddComponents := fun _ hc => hc.1
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    exact ⟨f, fun u v h => hf u v h, hle⟩
  let P : Finset H → Prop := fun S =>
    S.card + deficit ≤ ((⊤ : G.Subgraph).deleteVerts (S : Set H)).coe.oddComponents.ncard
  have hminS : ∃ S : Finset H, P S ∧ ∀ S' : Finset H, P S' → S.card ≤ S'.card := by
    obtain ⟨S0, hS0⟩ := hexS
    let vals : Finset ℕ := (Finset.range (n + 1)).filter fun m => ∃ S : Finset H, P S ∧ S.card = m
    have hne : vals.Nonempty := ⟨S0.card, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.card_le_univ S0; rw [Fintype.card_coe] at this; omega), S0, hS0, rfl⟩⟩
    let m := vals.min' hne
    obtain ⟨S, hPS, hSm⟩ := (Finset.mem_filter.mp (Finset.min'_mem vals hne)).2
    refine ⟨S, hPS, fun S' hPS' => ?_⟩
    rw [hSm]
    exact Finset.min'_le vals S'.card (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.card_le_univ S'; rw [Fintype.card_coe] at this; omega), S', hPS', rfl⟩)
  obtain ⟨S, hPS, hSmin⟩ := hminS
  set GS := ((⊤ : G.Subgraph).deleteVerts (S : Set H)).coe
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hPS0 : deficit ≤ GS.oddComponents.ncard := by
      have h1 : S.card + deficit ≤ GS.oddComponents.ncard := hPS
      have hS0 : S.card = 0 := by rw [hemp]; rfl
      omega
    have hGne : Nonempty H := by
      have : 0 < H.card := by omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp this
      exact ⟨⟨b, hb⟩⟩
    obtain ⟨v0⟩ := hGne
    have hv0S : v0 ∉ S := by simp [hemp]
    let c0 := GS.connectedComponentMk ⟨v0, ⟨trivial, hv0S⟩⟩
    have hsub : GS.oddComponents ⊆ {c0} := by
      intro c _
      rw [Set.mem_singleton_iff]
      obtain ⟨x, hx⟩ := c.nonempty_supp
      have hreachG : G.Reachable x.1 v0 := hconn x.1 v0
      have hreachGS : ∀ (a : ((⊤ : G.Subgraph).deleteVerts (S : Set H)).verts),
          G.Reachable a.1 v0 → GS.Reachable a ⟨v0, ⟨trivial, hv0S⟩⟩ := by
        intro a ⟨w⟩
        have hw : ∀ (u v : H), G.Walk u v → ∀ (hu : u ∉ S) (hv : v ∉ S),
            GS.Reachable ⟨u, ⟨trivial, hu⟩⟩ ⟨v, ⟨trivial, hv⟩⟩ := by
          intro u v walk
          induction walk with
          | nil => intro hu hv; exact SimpleGraph.Reachable.refl _
          | @cons p q r hpq _ ih =>
            intro hp hr
            have hq : q ∉ S := by simp [hemp]
            exact (SimpleGraph.Adj.reachable (SimpleGraph.Subgraph.Adj.coe
              (SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨by simp, hp, by simp, hq, hpq⟩))).trans (ih hq hr)
        exact hw a.1 v0 w a.2.2 hv0S
      rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx]
      exact SimpleGraph.ConnectedComponent.eq.mpr (hreachGS x hreachG)
    have hle1 : GS.oddComponents.ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
    omega
  let I1 : Finset H := Finset.univ.filter fun u => u ∉ S ∧ ∀ v : H, v ∉ S → ¬ G.Adj u v
  let O1 : Set GS.ConnectedComponent := {c ∈ GS.oddComponents | c.supp.ncard = 1}
  let O3 : Set GS.ConnectedComponent := {c ∈ GS.oddComponents | 3 ≤ c.supp.ncard}
  have hOpart : GS.oddComponents = O1 ∪ O3 := by
    ext c; simp only [O1, O3, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hc
      have hodd : Odd c.supp.ncard := hc
      rcases hodd with ⟨m, hm⟩
      by_cases hm0 : m = 0
      · left; exact ⟨hc, by omega⟩
      · right; exact ⟨hc, by omega⟩
    · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
  have hOdisj : Disjoint O1 O3 := by
    rw [Set.disjoint_left]; intro c h1 h3; have := h1.2; have := h3.2; omega
  have hO_sum : O1.ncard + O3.ncard = GS.oddComponents.ncard := by
    rw [← Set.ncard_union_eq hOdisj (Set.toFinite _) (Set.toFinite _), ← hOpart]
  have hI1_eq_O1 : I1.card = O1.ncard := by
    let fO : I1 → GS.ConnectedComponent := fun u =>
      GS.connectedComponentMk ⟨u.1, ⟨trivial, (Finset.mem_filter.mp u.2).2.1⟩⟩
    have hfO_supp : ∀ u : I1, (fO u).supp = {⟨u.1, ⟨trivial, (Finset.mem_filter.mp u.2).2.1⟩⟩} := by
      intro u
      have hu := Finset.mem_filter.mp u.2
      ext x
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
      constructor
      · intro h
        rcases SimpleGraph.ConnectedComponent.eq.mp h.symm with ⟨w⟩
        cases w with
        | nil => rfl
        | @cons a b _ hab _ => exact (hu.2.2 b.1 b.2.2 (SimpleGraph.Subgraph.deleteVerts_adj.mp hab).2.2.2.2).elim
      · intro hx; rw [hx]
    have hfO_mem : ∀ u : I1, fO u ∈ O1 := by
      intro u
      have hnc : (fO u).supp.ncard = 1 := by rw [hfO_supp u, Set.ncard_singleton]
      exact ⟨by show Odd (fO u).supp.ncard; rw [hnc]; exact odd_one, hnc⟩
    have hfO_inj : Function.Injective fO := by
      intro u₁ u₂ heq
      have hmem : (⟨u₂.1, ⟨trivial, (Finset.mem_filter.mp u₂.2).2.1⟩⟩ : ((⊤ : G.Subgraph).deleteVerts (S : Set H)).verts) ∈ (fO u₁).supp := by
        rw [heq]; exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
      rw [hfO_supp u₁, Set.mem_singleton_iff] at hmem
      exact Subtype.ext (congrArg Subtype.val hmem).symm
    have hfO_surj : Set.range fO = O1 := by
      ext c; constructor
      · rintro ⟨u, rfl⟩; exact hfO_mem u
      · intro hc
        obtain ⟨x, hx⟩ := c.nonempty_supp
        have hsupp_eq : c.supp = {x} := by
          have hsub : {x} ⊆ c.supp := Set.singleton_subset_iff.mpr hx
          exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hc.2, Set.ncard_singleton]) (Set.toFinite _)).symm
        have hxI1 : x.1 ∈ I1 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.2, fun v hvS hadj => ?_⟩
          have hyc : (⟨v, ⟨trivial, hvS⟩⟩ : ((⊤ : G.Subgraph).deleteVerts (S : Set H)).verts) ∈ c.supp := by
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx]
            exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable
              (SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨by simp, hvS, by simp, x.2.2, hadj.symm⟩)))
          rw [hsupp_eq, Set.mem_singleton_iff] at hyc
          have : v = x.1 := congrArg Subtype.val hyc
          exact hadj.ne this.symm
        refine ⟨⟨x.1, hxI1⟩, ?_⟩
        exact (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx
    rw [← hfO_surj, Set.ncard_range_of_injective hfO_inj, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hvert_count : I1.card + 3 * O3.ncard + S.card ≤ n := by
    let F_O1 : Finset GS.ConnectedComponent := O1.toFinset
    let F_O3 : Finset GS.ConnectedComponent := O3.toFinset
    have hdisjF : Disjoint F_O1 F_O3 := by
      rw [Finset.disjoint_left]; intro c h1 h3
      exact Set.disjoint_left.mp hOdisj (Set.mem_toFinset.mp h1) (Set.mem_toFinset.mp h3)
    let Uall := (F_O1 ∪ F_O3).biUnion fun c => c.supp.toFinset
    have hpw : ((F_O1 ∪ F_O3 : Finset GS.ConnectedComponent) : Set GS.ConnectedComponent).PairwiseDisjoint
        (fun c => c.supp.toFinset) := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₁ x).mp (Set.mem_toFinset.mp hx1)
      have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₂ x).mp (Set.mem_toFinset.mp hx2)
      exact hne (h1.symm.trans h2)
    have hUcard : Uall.card ≤ n - S.card := by
      have hle : Uall.card ≤ Fintype.card ((⊤ : G.Subgraph).deleteVerts (S : Set H)).verts := Finset.card_le_univ Uall
      have hfc : Fintype.card ((⊤ : G.Subgraph).deleteVerts (S : Set H)).verts = n - S.card := by
        have hcompl : (Finset.univ \ S).card = n - S.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe]
        rw [← hcompl, ← Fintype.card_coe]
        refine Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2.2⟩⟩,
          fun x => ⟨x.1, ⟨trivial, (Finset.mem_sdiff.mp x.2).2⟩⟩, fun _ => rfl, fun _ => rfl⟩
      omega
    have hUeq : Uall.card = ∑ c ∈ F_O1, c.supp.toFinset.card + ∑ c ∈ F_O3, c.supp.toFinset.card := by
      rw [Finset.card_biUnion hpw, Finset.sum_union hdisjF]
    have hS1 : F_O1.card ≤ ∑ c ∈ F_O1, c.supp.toFinset.card := by
      calc F_O1.card = ∑ _c ∈ F_O1, 1 := by simp
        _ ≤ ∑ c ∈ F_O1, c.supp.toFinset.card := Finset.sum_le_sum fun c hc => by
            have h1 := (Set.mem_toFinset.mp hc).2
            rw [Set.ncard_eq_toFinset_card'] at h1; omega
    have hS3 : 3 * F_O3.card ≤ ∑ c ∈ F_O3, c.supp.toFinset.card := by
      calc 3 * F_O3.card = ∑ _c ∈ F_O3, 3 := by simp [mul_comm]
        _ ≤ ∑ c ∈ F_O3, c.supp.toFinset.card := Finset.sum_le_sum fun c hc => by
            have h3 := (Set.mem_toFinset.mp hc).2
            rw [Set.ncard_eq_toFinset_card'] at h3; omega
    have hF1 : F_O1.card = O1.ncard := (Set.ncard_eq_toFinset_card' O1).symm
    have hF3 : F_O3.card = O3.ncard := (Set.ncard_eq_toFinset_card' O3).symm
    have hSle : S.card ≤ n := by have := Finset.card_le_univ S; rwa [Fintype.card_coe] at this
    omega
  have hr3S : O3.ncard + S.card ≤ n - k := by
    have hPS' : S.card + deficit ≤ I1.card + O3.ncard := by
      change S.card + deficit ≤ GS.oddComponents.ncard at hPS
      omega
    omega
  have hhall : ∀ A ⊆ S, A.card ≤ (I1.filter fun u => ∃ v ∈ A, G.Adj v u).card := by
    intro A hAS
    by_cases hAne : A.Nonempty
    · have hApos : 1 ≤ A.card := Finset.card_pos.mpr hAne
      by_contra hlt
      let NB := I1.filter fun u => ∃ v ∈ A, G.Adj v u
      have hNB_le : NB.card ≤ A.card - 1 := by
        change (I1.filter fun u => ∃ v ∈ A, G.Adj v u).card ≤ A.card - 1
        omega
      let S' := S \ A
      have hS'_lt : S'.card < S.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAS]
        have := Finset.card_pos.mpr hAne
        have := Finset.card_le_card hAS
        omega
      let GS' := ((⊤ : G.Subgraph).deleteVerts (S' : Set H)).coe
      let J := I1 \ NB
      have hJ_card : I1.card - NB.card ≤ J.card := by
        have := Finset.card_sdiff_add_card_inter I1 NB
        have : (I1 ∩ NB).card ≤ NB.card := Finset.card_le_card Finset.inter_subset_right
        change I1.card - NB.card ≤ (I1 \ NB).card
        omega
      have hJ_iso : ∀ u ∈ J, ∃ huS' : u ∉ S',
          GS'.connectedComponentMk ⟨u, ⟨trivial, huS'⟩⟩ ∈ GS'.oddComponents ∧
          (GS'.connectedComponentMk ⟨u, ⟨trivial, huS'⟩⟩).supp = {⟨u, ⟨trivial, huS'⟩⟩} := by
        intro u huJ
        have huI1 := (Finset.mem_sdiff.mp huJ).1
        have huNB := (Finset.mem_sdiff.mp huJ).2
        have huS : u ∉ S := (Finset.mem_filter.mp huI1).2.1
        have huS' : u ∉ S' := fun h => huS (Finset.mem_sdiff.mp h).1
        have hnoAdj : ∀ v : H, v ∉ S' → ¬ G.Adj u v := by
          intro v hvS' hadj
          by_cases hvS : v ∈ S
          · have hvA : v ∈ A := by
              by_contra hvA; exact hvS' (Finset.mem_sdiff.mpr ⟨hvS, hvA⟩)
            exact huNB (Finset.mem_filter.mpr ⟨huI1, v, hvA, hadj.symm⟩)
          · exact (Finset.mem_filter.mp huI1).2.2 v hvS hadj
        have hsupp : (GS'.connectedComponentMk ⟨u, ⟨trivial, huS'⟩⟩).supp = {⟨u, ⟨trivial, huS'⟩⟩} := by
          ext x
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
          constructor
          · intro h
            rcases SimpleGraph.ConnectedComponent.eq.mp h.symm with ⟨w⟩
            cases w with
            | nil => rfl
            | @cons a b _ hab _ => exact (hnoAdj b.1 b.2.2 (SimpleGraph.Subgraph.deleteVerts_adj.mp hab).2.2.2.2).elim
          · intro hx; rw [hx]
        refine ⟨huS', ?_, hsupp⟩
        show Odd (GS'.connectedComponentMk ⟨u, ⟨trivial, huS'⟩⟩).supp.ncard
        rw [hsupp, Set.ncard_singleton]; exact odd_one
      have hJ_le_odd : J.card ≤ GS'.oddComponents.ncard := by
        let g : J → GS'.ConnectedComponent := fun u =>
          GS'.connectedComponentMk ⟨u.1, ⟨trivial, (hJ_iso u.1 u.2).choose⟩⟩
        have hg_sub : Set.range g ⊆ GS'.oddComponents := by
          rintro _ ⟨u, rfl⟩; exact (hJ_iso u.1 u.2).choose_spec.1
        have hg_inj : Function.Injective g := by
          intro u₁ u₂ heq
          have hmem : (⟨u₂.1, ⟨trivial, (hJ_iso u₂.1 u₂.2).choose⟩⟩ : ((⊤ : G.Subgraph).deleteVerts (S' : Set H)).verts) ∈ (g u₁).supp := by
            rw [heq]; exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
          rw [(hJ_iso u₁.1 u₁.2).choose_spec.2, Set.mem_singleton_iff] at hmem
          exact Subtype.ext (congrArg Subtype.val hmem).symm
        calc J.card = (Set.range g).ncard := by
              rw [Set.ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card, Fintype.card_coe]
          _ ≤ GS'.oddComponents.ncard := Set.ncard_le_ncard hg_sub (Set.toFinite _)
      have hS'_card : S'.card = S.card - A.card := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAS]
      have hAleS : A.card ≤ S.card := Finset.card_le_card hAS
      have hnotP : GS'.oddComponents.ncard < S'.card + deficit := by
        by_contra hge
        have := hSmin S' (not_lt.mp hge)
        omega
      have hPS' : S.card + deficit ≤ I1.card + O3.ncard := by
        change S.card + deficit ≤ GS.oddComponents.ncard at hPS
        omega
      by_cases hr3_1 : O3.ncard ≤ 1
      · omega
      · have hJ_pos_conn : ∀ (hS'e : S' = ∅), J.card = 0 := by
          intro hS'e
          by_contra hpos
          obtain ⟨u, huJ⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
          have hsupp := (hJ_iso u huJ).choose_spec.2
          have huS' := (hJ_iso u huJ).choose
          have hH2 : 2 ≤ H.card := by omega
          obtain ⟨w, hwne⟩ : ∃ w : H, w ≠ u := by
            by_contra hall; push Not at hall
            have hle1 : H.card ≤ 1 := by
              rw [← Fintype.card_coe]
              calc Fintype.card H = (Finset.univ : Finset H).card := rfl
                _ ≤ ({u} : Finset H).card := Finset.card_le_card fun x _ => Finset.mem_singleton.mpr (hall x)
                _ = 1 := Finset.card_singleton u
            omega
          have hwS' : w ∉ S' := by simp [hS'e]
          have hreachGS' : GS'.Reachable ⟨u, ⟨trivial, huS'⟩⟩ ⟨w, ⟨trivial, hwS'⟩⟩ := by
            rcases hconn u w with ⟨walk⟩
            have hw : ∀ (a b : H), G.Walk a b → ∀ (ha : a ∉ S') (hb : b ∉ S'),
                GS'.Reachable ⟨a, ⟨trivial, ha⟩⟩ ⟨b, ⟨trivial, hb⟩⟩ := by
              intro a b wk
              induction wk with
              | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
              | @cons p q r hpq _ ih =>
                intro hp hr
                have hq : q ∉ S' := by simp [hS'e]
                exact (SimpleGraph.Adj.reachable (SimpleGraph.Subgraph.Adj.coe
                  (SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨by simp, hp, by simp, hq, hpq⟩))).trans (ih hq hr)
            exact hw u w walk huS' hwS'
          have hmem : (⟨w, ⟨trivial, hwS'⟩⟩ : ((⊤ : G.Subgraph).deleteVerts (S' : Set H)).verts) ∈
              (GS'.connectedComponentMk ⟨u, ⟨trivial, huS'⟩⟩).supp :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
              (SimpleGraph.ConnectedComponent.eq.mpr hreachGS'.symm)
          rw [hsupp, Set.mem_singleton_iff] at hmem
          exact hwne (congrArg Subtype.val hmem)
        by_cases hS1 : S.card = 1
        · have hAS_eq : A = S := Finset.eq_of_subset_of_card_le hAS (by have := Finset.card_pos.mpr hAne; omega)
          have hS'e : S' = ∅ := by simp [S', hAS_eq]
          have hJ0 := hJ_pos_conn hS'e
          omega
        · have hS2 : S.card = 2 := by omega
          have hO3_2 : O3.ncard = 2 := by omega
          by_cases hA2 : A.card = 2
          · have hAS_eq : A = S := Finset.eq_of_subset_of_card_le hAS (by omega)
            have hS'e : S' = ∅ := by simp [S', hAS_eq]
            have hJ0 := hJ_pos_conn hS'e
            omega
          · have hA1 : A.card = 1 := by have := Finset.card_pos.mpr hAne; omega
            have hNB0 : NB.card = 0 := by omega
            have hpar := SimpleGraph.odd_ncard_oddComponents (G := GS')
            have hcardGS' : Nat.card ((⊤ : G.Subgraph).deleteVerts (S' : Set H)).verts = n - 1 := by
              rw [Nat.card_eq_fintype_card]
              have hcompl : (Finset.univ \ S').card = n - 1 := by
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe]
                omega
              rw [← hcompl, ← Fintype.card_coe]
              refine Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2.2⟩⟩,
                fun x => ⟨x.1, ⟨trivial, (Finset.mem_sdiff.mp x.2).2⟩⟩, fun _ => rfl, fun _ => rfl⟩
            have hodd_iff : GS'.oddComponents.ncard % 2 = (n - 1) % 2 := by
              by_cases ho : Odd GS'.oddComponents.ncard
              · have ho2 := hpar.mp ho; rw [hcardGS'] at ho2
                rcases ho with ⟨x, hx⟩; rcases ho2 with ⟨y, hy⟩; omega
              · have he1 := Nat.not_odd_iff_even.mp ho
                have he2 := Nat.not_odd_iff_even.mp (fun h => ho (hpar.mpr h))
                rw [hcardGS'] at he2
                rcases he1 with ⟨x, hx⟩; rcases he2 with ⟨y, hy⟩; omega
            omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]; simp
  obtain ⟨v0, hv0S⟩ := hSne
  have : Nonempty H := ⟨v0⟩
  obtain ⟨g, hg_mem, hg_inj⟩ := hall_matching S I1 G.Adj hhall
  have hsub_er : H.filter (fun B => ∃ hB : B ∈ H, (⟨B, hB⟩ : H) ∉ S) ⊆ H.erase v0.1 := by
    intro B hB
    have hB' := Finset.mem_filter.mp hB
    refine Finset.mem_erase.mpr ⟨?_, hB'.1⟩
    intro heq
    obtain ⟨hBH, hnotS⟩ := hB'.2
    have : (⟨B, hBH⟩ : H) = v0 := Subtype.ext heq
    exact hnotS (this ▸ hv0S)
  set Hrest := H.filter fun B => ∃ hB : B ∈ H, (⟨B, hB⟩ : H) ∉ S
  obtain ⟨c0, hc0⟩ := colK_subset hsub_er (hcrit.2.2 v0.1 v0.2)
  have hI1_rest : ∀ u ∈ I1, u.1 ∈ Hrest := fun u hu =>
    Finset.mem_filter.mpr ⟨u.2, u.2, (Finset.mem_filter.mp hu).2.1⟩
  have hI1_uniq : ∀ u (hu : u ∈ I1), ∀ w : Hrest, w.1 ≠ u.1 →
      c0 w ≠ c0 ⟨u.1, hI1_rest u hu⟩ := by
    intro u hu w hne
    have hw_notS : (⟨w.1, (Finset.mem_filter.mp w.2).1⟩ : H) ∉ S :=
      (Finset.mem_filter.mp w.2).2.choose_spec
    have hnotAdj : ¬ G.Adj u ⟨w.1, (Finset.mem_filter.mp w.2).1⟩ :=
      (Finset.mem_filter.mp hu).2.2 _ hw_notS
    have hmeet : (w.1 ∩ u.1).Nonempty := by
      by_contra hdisj
      apply hnotAdj
      have hne' : u ≠ ⟨w.1, (Finset.mem_filter.mp w.2).1⟩ := fun h => hne (congrArg Subtype.val h).symm
      have hd' : Disjoint u.1 w.1 :=
        Finset.disjoint_iff_inter_eq_empty.mpr (by rw [Finset.inter_comm]; exact Finset.not_nonempty_iff_eq_empty.mp hdisj)
      exact compGraph_adj.mpr ⟨hne', hd'⟩
    exact hc0 w ⟨u.1, hI1_rest u hu⟩ (fun h => hne (congrArg (fun z : Hrest => z.1) h)) hmeet
  apply hcrit.2.1
  refine ⟨fun x => if hx : x ∈ S then c0 ⟨(g x).1, hI1_rest (g x) (hg_mem x hx).1⟩
    else c0 ⟨x.1, Finset.mem_filter.mpr ⟨x.2, x.2, hx⟩⟩, ?_⟩
  intro A B hne hmeet heq
  by_cases hA : A ∈ S <;> by_cases hB : B ∈ S
  · simp only [dif_pos hA, dif_pos hB] at heq
    have hgne : g A ≠ g B := fun h => hne (hg_inj hA hB h)
    exact hI1_uniq (g B) (hg_mem B hB).1 ⟨(g A).1, hI1_rest (g A) (hg_mem A hA).1⟩
      (fun h => hgne (Subtype.ext h)) heq
  · simp only [dif_pos hA, dif_neg hB] at heq
    by_cases hBg : B.1 = (g A).1
    · have hAdj := (hg_mem A hA).2
      dsimp only [G, compGraph] at hAdj
      have hdisj : Disjoint A.1 (g A).1 := hAdj.2
      rw [← hBg] at hdisj
      exact Finset.disjoint_iff_ne.mp hdisj _ (Finset.mem_inter.mp hmeet.choose_spec).1 _ (Finset.mem_inter.mp hmeet.choose_spec).2 rfl
    · exact hI1_uniq (g A) (hg_mem A hA).1 ⟨B.1, Finset.mem_filter.mpr ⟨B.2, B.2, hB⟩⟩ hBg heq.symm
  · simp only [dif_neg hA, dif_pos hB] at heq
    by_cases hAg : A.1 = (g B).1
    · have hAdj := (hg_mem B hB).2
      dsimp only [G, compGraph] at hAdj
      have hdisj : Disjoint B.1 (g B).1 := hAdj.2
      rw [← hAg] at hdisj
      exact Finset.disjoint_iff_ne.mp hdisj.symm _ (Finset.mem_inter.mp hmeet.choose_spec).1 _ (Finset.mem_inter.mp hmeet.choose_spec).2 rfl
    · exact hI1_uniq (g B) (hg_mem B hB).1 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, A.2, hA⟩⟩ hAg heq
  · simp only [dif_neg hA, dif_neg hB] at heq
    exact hc0 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, A.2, hA⟩⟩
      ⟨B.1, Finset.mem_filter.mpr ⟨B.2, B.2, hB⟩⟩
      (fun h => hne (Subtype.ext (congrArg (fun z : Hrest => z.1) h))) hmeet heq

/- ## Section 5: Join decomposition and universal block lower bounds -/

private lemma join_split_of_not_connected {k : ℕ} {H : Finset (Finset (Fin 13))}
    (hcrit : IsCrit k H) (hnd : ¬ (compGraph H).Connected) :
    ∃ H1 H2 : Finset (Finset (Fin 13)), ∃ k1 k2 : ℕ,
      H1 ∪ H2 = H ∧ Disjoint H1 H2 ∧ H1.Nonempty ∧ H2.Nonempty ∧
      (∀ a ∈ H1, ∀ b ∈ H2, (a ∩ b).Nonempty) ∧
      k1 + k2 = k ∧ IsCrit k1 H1 ∧ IsCrit k2 H2 := by
  have hHne : H.Nonempty := by
    have := crit_card_ge hcrit; have := hcrit.1; exact Finset.card_pos.mp (by omega)
  obtain ⟨A0, hA0⟩ := hHne
  set G := compGraph H
  let H1 : Finset (Finset (Fin 13)) :=
    H.filter fun B => ∃ hB : B ∈ H, G.Reachable ⟨A0, hA0⟩ ⟨B, hB⟩
  let H2 : Finset (Finset (Fin 13)) := H \ H1
  have hu : H1 ∪ H2 = H := Finset.union_sdiff_of_subset (Finset.filter_subset _ H)
  have hdisj : Disjoint H1 H2 := Finset.disjoint_sdiff
  have hH1ne : H1.Nonempty := ⟨A0, Finset.mem_filter.mpr ⟨hA0, hA0, SimpleGraph.Reachable.refl _⟩⟩
  have hH2ne : H2.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hH1eq : H1 = H := by rw [← hu, hemp, Finset.union_empty]
    apply hnd
    have : Nonempty H := ⟨⟨A0, hA0⟩⟩
    refine ⟨fun x y => ?_⟩
    have hx1 : x.1 ∈ H1 := by rw [hH1eq]; exact x.2
    have hy1 : y.1 ∈ H1 := by rw [hH1eq]; exact y.2
    have hx : G.Reachable ⟨A0, hA0⟩ x := (Finset.mem_filter.mp hx1).2.choose_spec
    have hy : G.Reachable ⟨A0, hA0⟩ y := (Finset.mem_filter.mp hy1).2.choose_spec
    exact hx.symm.trans hy
  have hmeet_all : ∀ a ∈ H1, ∀ b ∈ H2, (a ∩ b).Nonempty := by
    intro a ha b hb
    have ha' := Finset.mem_filter.mp ha
    have hbH : b ∈ H := (Finset.mem_sdiff.mp hb).1
    have hbnot : b ∉ H1 := (Finset.mem_sdiff.mp hb).2
    by_contra hdisj_ab
    apply hbnot
    have hne' : (⟨a, ha'.1⟩ : H) ≠ ⟨b, hbH⟩ := fun heq => by
      have hab : a = b := congrArg Subtype.val heq
      exact hbnot (hab ▸ ha)
    have hd' : Disjoint a b := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hdisj_ab)
    have hadj : G.Adj ⟨a, ha'.1⟩ ⟨b, hbH⟩ := compGraph_adj.mpr ⟨hne', hd'⟩
    exact Finset.mem_filter.mpr ⟨hbH, hbH, ha'.2.choose_spec.trans (SimpleGraph.Adj.reachable hadj)⟩
  -- Let k1 = chi(H1), k2 = chi(H2).
  have hex_chi : ∀ F : Finset (Finset (Fin 13)), F.Nonempty →
      ∃ c : ℕ, 1 ≤ c ∧ ColK c F ∧ ¬ ColK (c - 1) F := by
    intro F hFne
    let S := (Finset.range (F.card + 1)).filter fun m => ColK m F
    have hSne : S.Nonempty := ⟨F.card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), colK_of_card_le le_rfl⟩⟩
    let c := S.min' hSne
    have hc : ColK c F := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hc1 : 1 ≤ c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      rw [hc0] at hc
      rcases hc with ⟨col, _⟩
      obtain ⟨x, hx⟩ := hFne
      exact Fin.elim0 (col ⟨x, hx⟩)
    refine ⟨c, hc1, hc, fun hlt => ?_⟩
    have hmem : c - 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem S hSne)).1; omega), hlt⟩
    have := Finset.min'_le S (c - 1) hmem
    omega
  obtain ⟨k1, hk1_pos, hk1_col, hk1_no⟩ := hex_chi H1 hH1ne
  obtain ⟨k2, hk2_pos, hk2_col, hk2_no⟩ := hex_chi H2 hH2ne
  have hsum_ge : k ≤ k1 + k2 := by
    by_contra hlt
    have hcol : ColK (k - 1) H := hu ▸ colK_mono (by omega) (colK_union hk1_col hk2_col)
    exact hcrit.2.1 hcol
  -- Helper: erasing B from H1 gives ColK (k - 1 - k2) (H1.erase B)
  have her1 : ∀ B ∈ H1, ColK (k - 1 - k2) (H1.erase B) := by
    intro B hB
    have hBH : B ∈ H := hu ▸ Finset.mem_union_left H2 hB
    obtain ⟨c, hc⟩ := hcrit.2.2 B hBH
    have hsub1 : H1.erase B ⊆ H.erase B := Finset.erase_subset_erase B (hu ▸ Finset.subset_union_left)
    have hsub2 : H2 ⊆ H.erase B := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun heq => Finset.disjoint_left.mp hdisj (heq ▸ hB) hx, hu ▸ Finset.mem_union_right H1 hx⟩
    let c1 : (H1.erase B) → Fin (k - 1) := fun x => c ⟨x.1, hsub1 x.2⟩
    let c2 : H2 → Fin (k - 1) := fun x => c ⟨x.1, hsub2 x.2⟩
    let I1 := Finset.univ.image c1
    let I2 := Finset.univ.image c2
    have hI_disj : Disjoint I1 I2 := by
      rw [Finset.disjoint_left]; intro col h1 h2
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h2
      have hx1 : x.1 ∈ H1 := (Finset.mem_erase.mp x.2).2
      have hne_xy : x.1 ≠ y.1 := fun h => Finset.disjoint_left.mp hdisj hx1 (h ▸ y.2)
      exact hc ⟨x.1, hsub1 x.2⟩ ⟨y.1, hsub2 y.2⟩ (fun h => hne_xy (congrArg Subtype.val h))
        (hmeet_all x.1 hx1 y.1 y.2) hy.symm
    have hI2_ge : k2 ≤ I2.card := by
      by_contra hlt
      exact hk2_no (colK_of_image_le c2 (fun X Y hne hmeet heq =>
        hc ⟨X.1, hsub2 X.2⟩ ⟨Y.1, hsub2 Y.2⟩ (fun h => hne (Subtype.ext (congrArg (fun z : H.erase B => z.1) h))) hmeet heq) (by change I2.card ≤ k2 - 1; omega))
    have hI_sum : I1.card + I2.card ≤ k - 1 := by
      rw [← Finset.card_union_of_disjoint hI_disj]
      exact (Finset.card_le_univ _).trans (by simp)
    exact colK_of_image_le c1 (fun X Y hne hmeet heq =>
      hc ⟨X.1, hsub1 X.2⟩ ⟨Y.1, hsub1 Y.2⟩ (fun h => hne (Subtype.ext (congrArg (fun z : H.erase B => z.1) h))) hmeet heq) (by change I1.card ≤ k - 1 - k2; omega)
  have hsum_le : k1 + k2 ≤ k := by
    obtain ⟨B, hB⟩ := hH1ne
    have hBH : B ∈ H := hu ▸ Finset.mem_union_left H2 hB
    have hk2_lt : k2 ≤ k - 1 := by
      by_contra hge
      have hsub2 : H2 ⊆ H.erase B := fun x hx =>
        Finset.mem_erase.mpr ⟨fun heq => Finset.disjoint_left.mp hdisj (heq ▸ hB) hx, hu ▸ Finset.mem_union_right H1 hx⟩
      exact hk2_no (colK_mono (by omega) (colK_subset hsub2 (hcrit.2.2 B hBH)))
    have hcolB : ColK (k - 1 - k2 + 1) H1 := by
      have huB : H1.erase B ∪ {B} = H1 := by rw [Finset.union_comm, Finset.singleton_union, Finset.insert_erase hB]
      rw [← huB]
      exact colK_union (her1 B hB) (colK_of_card_le (by simp))
    by_contra hgt
    exact hk1_no (colK_mono (by omega) hcolB)
  have hsum_eq : k1 + k2 = k := by omega
  have her2 : ∀ B ∈ H2, ColK (k2 - 1) (H2.erase B) := by
    intro B hB
    have hBH : B ∈ H := hu ▸ Finset.mem_union_right H1 hB
    obtain ⟨c, hc⟩ := hcrit.2.2 B hBH
    have hsub2 : H2.erase B ⊆ H.erase B := Finset.erase_subset_erase B (hu ▸ Finset.subset_union_right)
    have hsub1 : H1 ⊆ H.erase B := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun heq => Finset.disjoint_left.mp hdisj hx (heq.symm ▸ hB), hu ▸ Finset.mem_union_left H2 hx⟩
    let c1 : H1 → Fin (k - 1) := fun x => c ⟨x.1, hsub1 x.2⟩
    let c2 : (H2.erase B) → Fin (k - 1) := fun x => c ⟨x.1, hsub2 x.2⟩
    let I1 := Finset.univ.image c1
    let I2 := Finset.univ.image c2
    have hI_disj : Disjoint I1 I2 := by
      rw [Finset.disjoint_left]; intro col h1 h2
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h2
      have hy2 : y.1 ∈ H2 := (Finset.mem_erase.mp y.2).2
      have hne_xy : x.1 ≠ y.1 := fun h => Finset.disjoint_left.mp hdisj x.2 (h ▸ hy2)
      exact hc ⟨x.1, hsub1 x.2⟩ ⟨y.1, hsub2 y.2⟩ (fun h => hne_xy (congrArg Subtype.val h))
        (hmeet_all x.1 x.2 y.1 hy2) hy.symm
    have hI1_ge : k1 ≤ I1.card := by
      by_contra hlt
      exact hk1_no (colK_of_image_le c1 (fun X Y hne hmeet heq =>
        hc ⟨X.1, hsub1 X.2⟩ ⟨Y.1, hsub1 Y.2⟩ (fun h => hne (Subtype.ext (congrArg (fun z : H.erase B => z.1) h))) hmeet heq) (by change I1.card ≤ k1 - 1; omega))
    have hI_sum : I1.card + I2.card ≤ k - 1 := by
      rw [← Finset.card_union_of_disjoint hI_disj]
      exact (Finset.card_le_univ _).trans (by simp)
    exact colK_of_image_le c2 (fun X Y hne hmeet heq =>
      hc ⟨X.1, hsub2 X.2⟩ ⟨Y.1, hsub2 Y.2⟩ (fun h => hne (Subtype.ext (congrArg (fun z : H.erase B => z.1) h))) hmeet heq) (by change I2.card ≤ k2 - 1; omega)
  refine ⟨H1, H2, k1, k2, hu, hdisj, hH1ne, hH2ne, hmeet_all, hsum_eq,
    ⟨hk1_pos, hk1_no, fun B hB => by rw [show k1 - 1 = k - 1 - k2 by omega]; exact her1 B hB⟩,
    ⟨hk2_pos, hk2_no, her2⟩⟩

private lemma univ_union_ge {H H1 H2 : Finset (Finset (Fin 13))}
    (hu : H1 ∪ H2 = H) (hdisj : Disjoint H1 H2)
    (hmeet : ∀ a ∈ H1, ∀ b ∈ H2, (a ∩ b).Nonempty) :
    (univBlocks H1).card + (univBlocks H2).card ≤ (univBlocks H).card := by
  have hsub1 : univBlocks H1 ⊆ univBlocks H := by
    intro A hA
    have hA' := Finset.mem_filter.mp hA
    refine Finset.mem_filter.mpr ⟨hu ▸ Finset.mem_union_left H2 hA'.1, fun B hBH hBA => ?_⟩
    rcases Finset.mem_union.mp (hu.symm ▸ hBH) with hB1 | hB2
    · exact hA'.2 B hB1 hBA
    · exact hmeet A hA'.1 B hB2
  have hsub2 : univBlocks H2 ⊆ univBlocks H := by
    intro A hA
    have hA' := Finset.mem_filter.mp hA
    refine Finset.mem_filter.mpr ⟨hu ▸ Finset.mem_union_right H1 hA'.1, fun B hBH hBA => ?_⟩
    rcases Finset.mem_union.mp (hu.symm ▸ hBH) with hB1 | hB2
    · rw [Finset.inter_comm]; exact hmeet B hB1 A hA'.1
    · exact hA'.2 B hB2 hBA
  have hdu : Disjoint (univBlocks H1) (univBlocks H2) :=
    hdisj.mono (Finset.filter_subset _ H1) (Finset.filter_subset _ H2)
  rw [← Finset.card_union_of_disjoint hdu]
  exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)

private lemma crit_univ_bounds_1_to_6 :
    ∀ k : ℕ, 1 ≤ k → k ≤ 6 → ∀ H : Finset (Finset (Fin 13)), IsCrit k H →
      (k = 1 → H.card = 1 ∧ (univBlocks H).card = 1) ∧
      (k = 2 → H.card = 2 ∧ (univBlocks H).card = 2) ∧
      (k = 3 → (H.card = 3 ∧ (univBlocks H).card = 3) ∨ 5 ≤ H.card) ∧
      (k = 4 → (H.card = 4 ∧ (univBlocks H).card = 4) ∨ (H.card = 6 ∧ 1 ≤ (univBlocks H).card) ∨ 7 ≤ H.card) ∧
      (k = 5 → (H.card = 5 ∧ (univBlocks H).card = 5) ∨ (H.card = 7 ∧ 2 ≤ (univBlocks H).card) ∨ (H.card = 8 ∧ 1 ≤ (univBlocks H).card) ∨ 9 ≤ H.card) ∧
      (k = 6 → (H.card = 6 ∧ (univBlocks H).card = 6) ∨ (H.card = 8 ∧ 3 ≤ (univBlocks H).card) ∨ (H.card = 9 ∧ 2 ≤ (univBlocks H).card) ∨ 10 ≤ H.card) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1 hk6 H hcrit
    have hkn := crit_card_ge hcrit
    have huniv_eq : ∀ (hkeq : H.card = k), (univBlocks H).card = k := by
      intro hkeq
      have hall : univBlocks H = H := by
        ext A; simp only [univBlocks, Finset.mem_filter, and_iff_left_iff_imp]
        intro hAH B hBH hBA
        have hdeg := crit_deg_ge hcrit hAH
        have hsub : H.filter (fun X => X ≠ A ∧ (X ∩ A).Nonempty) ⊆ H.erase A :=
          fun X hX => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hX).2.1, (Finset.mem_filter.mp hX).1⟩
        have heq : H.filter (fun X => X ≠ A ∧ (X ∩ A).Nonempty) = H.erase A :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hAH, hkeq]; omega)
        have hBmem : B ∈ H.filter (fun X => X ≠ A ∧ (X ∩ A).Nonempty) := by
          rw [heq]; exact Finset.mem_erase.mpr ⟨hBA, hBH⟩
        rw [Finset.inter_comm]; exact (Finset.mem_filter.mp hBmem).2.2
      rw [hall, hkeq]
    have hsplit_of : ∀ (hnd : ¬ (compGraph H).Connected),
        ∃ H1 H2 k1 k2, H1.card + H2.card = H.card ∧
          (univBlocks H1).card + (univBlocks H2).card ≤ (univBlocks H).card ∧
          k1 + k2 = k ∧ 1 ≤ k1 ∧ 1 ≤ k2 ∧ k1 < k ∧ k2 < k ∧ IsCrit k1 H1 ∧ IsCrit k2 H2 := by
      intro hnd
      obtain ⟨H1, H2, k1, k2, hu, hdisj, _, _, hmeet, hsum, hc1, hc2⟩ := join_split_of_not_connected hcrit hnd
      have hk1p := hc1.1; have hk2p := hc2.1
      exact ⟨H1, H2, k1, k2, by rw [← Finset.card_union_of_disjoint hdisj, hu],
        univ_union_ge hu hdisj hmeet, hsum, hk1p, hk2p, by omega, by omega, hc1, hc2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hk; subst hk
      have h1 : H.card = 1 := by
        by_contra hne
        have hge2 : 2 ≤ H.card := by omega
        obtain ⟨B, hB⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
        obtain ⟨c, _⟩ := hcrit.2.2 B hB
        obtain ⟨A, hA⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hB]; omega : 0 < (H.erase B).card)
        exact Fin.elim0 (c ⟨A, hA⟩)
      exact ⟨h1, huniv_eq h1⟩
    · intro hk; subst hk
      have h2 : H.card = 2 := by
        by_contra hne
        have hge3 : 3 ≤ H.card := by omega
        -- Every block in H has deg >= 1; pick intersecting pair A, B in H; erasing a third block C still contains {A, B} so not 1-colorable!
        obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
        have hdegA := crit_deg_ge hcrit hA
        obtain ⟨B, hB⟩ := Finset.card_pos.mp (by omega : 0 < (H.filter fun X => X ≠ A ∧ (X ∩ A).Nonempty).card)
        have hB' := Finset.mem_filter.mp hB
        have h3 : ((H.erase A).erase B).Nonempty := by
          refine Finset.card_pos.mp ?_
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hB'.2.1, hB'.1⟩), Finset.card_erase_of_mem hA]; omega
        obtain ⟨C, hC⟩ := h3
        have hCA : C ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hC).2).1
        have hCB : C ≠ B := (Finset.mem_erase.mp hC).1
        have hCH : C ∈ H := (Finset.mem_erase.mp (Finset.mem_erase.mp hC).2).2
        obtain ⟨col, hcol⟩ := hcrit.2.2 C hCH
        have h1 := hcol ⟨A, Finset.mem_erase.mpr ⟨hCA.symm, hA⟩⟩
          ⟨B, Finset.mem_erase.mpr ⟨hCB.symm, hB'.1⟩⟩
          (fun h => hB'.2.1 (congrArg Subtype.val h).symm)
          (by rw [Finset.inter_comm]; exact hB'.2.2)
        exact h1 (Fin.ext (by omega))
      exact ⟨h2, huniv_eq h2⟩
    · intro hk; subst hk
      by_cases h3 : H.card = 3
      · exact Or.inl ⟨h3, huniv_eq h3⟩
      · right
        by_contra hlt
        have h4 : H.card = 4 := by omega
        have hnd := gallai_disconnected hcrit (by omega) (by omega) (by omega) (by omega) (by omega)
        obtain ⟨H1, H2, k1, k2, hcard_sum, _, hsum, hk1p, hk2p, hk1lt, hk2lt, hc1, hc2⟩ := hsplit_of hnd
        have b1 := ih k1 hk1lt hk1p (by omega) H1 hc1
        have b2 := ih k2 hk2lt hk2p (by omega) H2 hc2
        have : k1 = 1 ∧ k2 = 2 ∨ k1 = 2 ∧ k2 = 1 := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have := b1.1 rfl; have := b2.2.1 rfl; omega
        · have := b1.2.1 rfl; have := b2.1 rfl; omega
    · intro hk; subst hk
      by_cases h4 : H.card = 4
      · exact Or.inl ⟨h4, huniv_eq h4⟩
      · by_cases h7 : 7 ≤ H.card
        · exact Or.inr (Or.inr h7)
        · have hnd := gallai_disconnected hcrit (by omega) (by omega) (by omega) (by omega) (by omega)
          obtain ⟨H1, H2, k1, k2, hcard_sum, huniv_sum, hsum, hk1p, hk2p, hk1lt, hk2lt, hc1, hc2⟩ := hsplit_of hnd
          have b1 := ih k1 hk1lt hk1p (by omega) H1 hc1
          have b2 := ih k2 hk2lt hk2p (by omega) H2 hc2
          have : (k1 = 1 ∧ k2 = 3) ∨ (k1 = 2 ∧ k2 = 2) ∨ (k1 = 3 ∧ k2 = 1) := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have := b1.1 rfl; rcases b2.2.2.1 rfl with ⟨_, _⟩ | _
            · omega
            · right; left; omega
          · have := b1.2.1 rfl; have := b2.2.1 rfl; omega
          · have := b2.1 rfl; rcases b1.2.2.1 rfl with ⟨_, _⟩ | _
            · omega
            · right; left; omega
    · intro hk; subst hk
      by_cases h5 : H.card = 5
      · exact Or.inl ⟨h5, huniv_eq h5⟩
      · by_cases h9 : 9 ≤ H.card
        · exact Or.inr (Or.inr (Or.inr h9))
        · have hnd := gallai_disconnected hcrit (by omega) (by omega) (by omega) (by omega) (by omega)
          obtain ⟨H1, H2, k1, k2, hcard_sum, huniv_sum, hsum, hk1p, hk2p, hk1lt, hk2lt, hc1, hc2⟩ := hsplit_of hnd
          have b1 := ih k1 hk1lt hk1p (by omega) H1 hc1
          have b2 := ih k2 hk2lt hk2p (by omega) H2 hc2
          have : (k1 = 1 ∧ k2 = 4) ∨ (k1 = 2 ∧ k2 = 3) ∨ (k1 = 3 ∧ k2 = 2) ∨ (k1 = 4 ∧ k2 = 1) := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have := b1.1 rfl; rcases b2.2.2.2.1 rfl with ⟨_, _⟩ | ⟨_, _⟩ | _
            · omega
            · right; left; omega
            · right; right; left; omega
          · have := b1.2.1 rfl; rcases b2.2.2.1 rfl with ⟨_, _⟩ | _
            · omega
            · by_cases h7 : H.card = 7
              · right; left; omega
              · right; right; left; omega
          · have := b2.2.1 rfl; rcases b1.2.2.1 rfl with ⟨_, _⟩ | _
            · omega
            · by_cases h7 : H.card = 7
              · right; left; omega
              · right; right; left; omega
          · have := b2.1 rfl; rcases b1.2.2.2.1 rfl with ⟨_, _⟩ | ⟨_, _⟩ | _
            · omega
            · right; left; omega
            · right; right; left; omega
    · intro hk; subst hk
      by_cases h6 : H.card = 6
      · exact Or.inl ⟨h6, huniv_eq h6⟩
      · by_cases h10 : 10 ≤ H.card
        · exact Or.inr (Or.inr (Or.inr h10))
        · have hnd := gallai_disconnected hcrit (by omega) (by omega) (by omega) (by omega) (by omega)
          obtain ⟨H1, H2, k1, k2, hcard_sum, huniv_sum, hsum, hk1p, hk2p, hk1lt, hk2lt, hc1, hc2⟩ := hsplit_of hnd
          have b1 := ih k1 hk1lt hk1p (by omega) H1 hc1
          have b2 := ih k2 hk2lt hk2p (by omega) H2 hc2
          have : (k1 = 1 ∧ k2 = 5) ∨ (k1 = 2 ∧ k2 = 4) ∨ (k1 = 3 ∧ k2 = 3) ∨ (k1 = 4 ∧ k2 = 2) ∨ (k1 = 5 ∧ k2 = 1) := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have := b1.1 rfl; rcases b2.2.2.2.2.1 rfl with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _
            · omega
            · right; left; omega
            · right; right; left; omega
            · omega
          · have := b1.2.1 rfl; rcases b2.2.2.2.1 rfl with ⟨_, _⟩ | ⟨_, _⟩ | _
            · omega
            · right; left; omega
            · right; right; left; omega
          · rcases b1.2.2.1 rfl with ⟨_, _⟩ | _ <;> rcases b2.2.2.1 rfl with ⟨_, _⟩ | _
            · omega
            · by_cases h8 : H.card = 8
              · right; left; omega
              · right; right; left; omega
            · by_cases h8 : H.card = 8
              · right; left; omega
              · right; right; left; omega
            · omega
          · have := b2.2.1 rfl; rcases b1.2.2.2.1 rfl with ⟨_, _⟩ | ⟨_, _⟩ | _
            · omega
            · right; left; omega
            · right; right; left; omega
          · have := b2.1 rfl; rcases b1.2.2.2.2.1 rfl with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _
            · omega
            · right; left; omega
            · right; right; left; omega
            · omega

lemma crit7_univ_bounds {H : Finset (Finset (Fin 13))}
    (hcrit : IsCrit 7 H) (hle11 : H.card ≤ 11) :
    (H.card = 7 ∧ (univBlocks H).card = 7) ∨
    (H.card = 9 ∧ 4 ≤ (univBlocks H).card) ∨
    (H.card = 10 ∧ 3 ≤ (univBlocks H).card) ∨
    (H.card = 11 ∧ 1 ≤ (univBlocks H).card) := by
  have hge7 := crit_card_ge hcrit
  by_cases h7 : H.card = 7
  · left; refine ⟨h7, ?_⟩
    have hall : univBlocks H = H := by
      ext A; simp only [univBlocks, Finset.mem_filter, and_iff_left_iff_imp]
      intro hAH B hBH hBA
      have hdeg := crit_deg_ge hcrit hAH
      have hsub : H.filter (fun X => X ≠ A ∧ (X ∩ A).Nonempty) ⊆ H.erase A :=
        fun X hX => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hX).2.1, (Finset.mem_filter.mp hX).1⟩
      have heq : H.filter (fun X => X ≠ A ∧ (X ∩ A).Nonempty) = H.erase A :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hAH, h7]; omega)
      have hBmem : B ∈ H.filter (fun X => X ≠ A ∧ (X ∩ A).Nonempty) := by
        rw [heq]; exact Finset.mem_erase.mpr ⟨hBA, hBH⟩
      rw [Finset.inter_comm]; exact (Finset.mem_filter.mp hBmem).2.2
    rw [hall, h7]
  · have hnd := gallai_disconnected hcrit (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨H1, H2, k1, k2, hu, hdisj, _, _, hmeet, hsum, hc1, hc2⟩ := join_split_of_not_connected hcrit hnd
    have hcard_sum : H1.card + H2.card = H.card := by rw [← Finset.card_union_of_disjoint hdisj, hu]
    have huniv_sum := univ_union_ge hu hdisj hmeet
    have b1 := crit_univ_bounds_1_to_6 k1 hc1.1 (by have := hc2.1; omega) H1 hc1
    have b2 := crit_univ_bounds_1_to_6 k2 hc2.1 (by have := hc1.1; omega) H2 hc2
    have hcases : (k1 = 1 ∧ k2 = 6) ∨ (k1 = 2 ∧ k2 = 5) ∨ (k1 = 3 ∧ k2 = 4) ∨
        (k1 = 4 ∧ k2 = 3) ∨ (k1 = 5 ∧ k2 = 2) ∨ (k1 = 6 ∧ k2 = 1) := by
      have := hc1.1; have := hc2.1; omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := b1.1 rfl; rcases b2.2.2.2.2.2 rfl with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega
    · have := b1.2.1 rfl; rcases b2.2.2.2.2.1 rfl with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega
    · rcases b1.2.2.1 rfl with ⟨_, _⟩ | _ <;> rcases b2.2.2.2.1 rfl with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega
    · rcases b2.2.2.1 rfl with ⟨_, _⟩ | _ <;> rcases b1.2.2.2.1 rfl with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega
    · have := b2.2.1 rfl; rcases b1.2.2.2.2.1 rfl with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega
    · have := b2.1 rfl; rcases b1.2.2.2.2.2 rfl with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega

/- ## Section 6: Unified kill for `|H0| = 9` and `|H0| = 10` -/

lemma exists_K7_of_card9_or_10
    {L3 H0 : Finset (Finset (Fin 13))}
    (hHL3 : H0 ⊆ L3)
    (hL3 : ∀ a ∈ L3, 3 ≤ a.card)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : ∑ a ∈ L3, (a.card * (a.card - 1) - 2) ≤ 46)
    (hcrit : IsCrit 7 H0)
    (hcard : (H0.card = 9 ∧ 4 ≤ (univBlocks H0).card) ∨
             (H0.card = 10 ∧ 3 ≤ (univBlocks H0).card)) :
    ∃ F ⊆ L3, F.card = 7 ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty := by
  have hH9 : 9 ≤ H0.card := by rcases hcard with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hge4 := card_ge4_le_one hHL3 hL3 hcost hH9
  have hle4 := card_le4_of_card9 hHL3 hL3 hcost hH9
  have hu3 : 3 ≤ (univBlocks H0).card := by rcases hcard with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  -- At most one block in H0 has card >= 4, so at least 2 universal blocks are triples!
  let U3 := (univBlocks H0).filter fun a => a.card = 3
  have hU3_ge2 : 2 ≤ U3.card := by
    have hsub : (univBlocks H0).filter (fun a => ¬ a.card = 3) ⊆ H0.filter (fun a => 4 ≤ a.card) := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      have haH : a ∈ H0 := (Finset.mem_filter.mp ha'.1).1
      have ha3 := hL3 a (hHL3 haH)
      exact Finset.mem_filter.mpr ⟨haH, by omega⟩
    have hsplit := Finset.card_filter_add_card_filter_not (s := univBlocks H0) (p := fun a => a.card = 3)
    have hle1 : ((univBlocks H0).filter fun a => ¬ a.card = 3).card ≤ 1 := (Finset.card_le_card hsub).trans hge4
    show 2 ≤ ((univBlocks H0).filter fun a => a.card = 3).card
    omega
  obtain ⟨A1, hA1, A2, hA2, hA12⟩ := Finset.one_lt_card.mp (by omega : 1 < U3.card)
  have hA1U := (Finset.mem_filter.mp hA1).1
  have hA2U := (Finset.mem_filter.mp hA2).1
  have hA1H := (Finset.mem_filter.mp hA1U).1
  have hA2H := (Finset.mem_filter.mp hA2U).1
  have hA1c := (Finset.mem_filter.mp hA1).2
  have hA2c := (Finset.mem_filter.mp hA2).2
  -- Linear degree bound: for any universal triple A and v ∉ A, d_{H0}(v) <= 3.
  have hdeg_off : ∀ A ∈ U3, ∀ v : Fin 13, v ∉ A →
      (H0.filter fun B => v ∈ B).card ≤ 3 := by
    intro A hAU v hvA
    have hAU' := Finset.mem_filter.mp hAU
    have hAH := (Finset.mem_filter.mp hAU'.1).1
    have hAuniv := (Finset.mem_filter.mp hAU'.1).2
    let Sv := H0.filter fun B => v ∈ B
    have hmeetA : ∀ B ∈ Sv, ∃ x ∈ A, x ∈ B := by
      intro B hB
      have hBH := (Finset.mem_filter.mp hB).1
      have hBA : B ≠ A := fun h => hvA (h ▸ (Finset.mem_filter.mp hB).2)
      obtain ⟨x, hx⟩ := hAuniv B hBH hBA
      exact ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
    let φ : Sv → Fin 13 := fun B => (hmeetA B.1 B.2).choose
    have hφ_mem : ∀ B : Sv, φ B ∈ A := fun B => (hmeetA B.1 B.2).choose_spec.1
    have hφ_inj : Function.Injective φ := by
      intro B1 B2 heq
      by_contra hne
      have hx : φ B1 ∈ B1.1 ∩ B2.1 := Finset.mem_inter.mpr
        ⟨(hmeetA B1.1 B1.2).choose_spec.2, heq ▸ (hmeetA B2.1 B2.2).choose_spec.2⟩
      have hv : v ∈ B1.1 ∩ B2.1 := Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp B1.2).2, (Finset.mem_filter.mp B2.2).2⟩
      have hxv : φ B1 ≠ v := fun h => hvA (h ▸ hφ_mem B1)
      have h2 : 2 ≤ (B1.1 ∩ B2.1).card :=
        (Finset.card_pair hxv).symm ▸ Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hv⟩)
      have := hlin B1.1 (hHL3 (Finset.mem_filter.mp B1.2).1) B2.1 (hHL3 (Finset.mem_filter.mp B2.2).1)
        (fun h => hne (Subtype.ext h))
      omega
    calc Sv.card = (Finset.univ.image φ).card := by
          rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_coe]
      _ ≤ A.card := Finset.card_le_card fun x hx => by obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hx; exact hφ_mem B
      _ = 3 := hAU'.2
  -- Intersection of A1 and A2 is a single point p.
  obtain ⟨p, hp12⟩ := (Finset.mem_filter.mp hA1U).2 A2 hA2H hA12.symm
  have hp1 : p ∈ A1 := (Finset.mem_inter.mp hp12).1
  have hp2 : p ∈ A2 := (Finset.mem_inter.mp hp12).2
  have hdeg_ne_p : ∀ v : Fin 13, v ≠ p → (H0.filter fun B => v ∈ B).card ≤ 3 := by
    intro v hvp
    by_cases hv1 : v ∈ A1
    · have hv2 : v ∉ A2 := by
        intro hv2
        have hsub : ({v, p} : Finset (Fin 13)) ⊆ A1 ∩ A2 :=
          Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hv1, hv2⟩, Finset.singleton_subset_iff.mpr hp12⟩
        have h2 : 2 ≤ (A1 ∩ A2).card := (Finset.card_pair hvp).symm ▸ Finset.card_le_card hsub
        have := hlin A1 (hHL3 hA1H) A2 (hHL3 hA2H) hA12; omega
      exact hdeg_off A2 hA2 v hv2
    · exact hdeg_off A1 hA1 v hv1
  -- Sum of degrees over A1 equals H0.card + 2 (since A1 is universal and linear!).
  have hsum_A1 : ∑ v ∈ A1, (H0.filter fun B => v ∈ B).card = H0.card + 2 := by
    have hrew : ∑ v ∈ A1, (H0.filter fun B => v ∈ B).card =
        ∑ B ∈ H0, (A1 ∩ B).card := by
      have h1 : ∑ v ∈ A1, (H0.filter fun B => v ∈ B).card =
          ∑ v ∈ A1, ∑ B ∈ H0, if v ∈ B then 1 else 0 :=
        Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [← Finset.card_filter]; exact congrArg Finset.card (Finset.filter_mem_eq_inter)
    rw [hrew, ← Finset.add_sum_erase H0 (fun B => (A1 ∩ B).card) hA1H]
    rw [Finset.inter_self, hA1c]
    have her : ∑ B ∈ H0.erase A1, (A1 ∩ B).card = (H0.erase A1).card := by
      calc ∑ B ∈ H0.erase A1, (A1 ∩ B).card = ∑ _B ∈ H0.erase A1, 1 := Finset.sum_congr rfl fun B hB => by
            have hBe := Finset.mem_erase.mp hB
            have hge1 : 1 ≤ (A1 ∩ B).card := Finset.card_pos.mpr ((Finset.mem_filter.mp hA1U).2 B hBe.2 hBe.1)
            have hle1 : (A1 ∩ B).card ≤ 1 := hlin A1 (hHL3 hA1H) B (hHL3 hBe.2) hBe.1.symm
            omega
        _ = (H0.erase A1).card := by simp
    rw [her, Finset.card_erase_of_mem hA1H]; omega
  set StarP := H0.filter fun B => p ∈ B
  -- From hsum_A1 and hdeg_ne_p: H0.card - 4 <= StarP.card <= 6.
  have hStarP_ge : H0.card - 4 ≤ StarP.card := by
    rw [← Finset.add_sum_erase A1 (fun v => (H0.filter fun B => v ∈ B).card) hp1] at hsum_A1
    have hrem : ∑ v ∈ A1.erase p, (H0.filter fun B => v ∈ B).card ≤ 3 * (A1.erase p).card := by
      calc ∑ v ∈ A1.erase p, (H0.filter fun B => v ∈ B).card ≤ ∑ _v ∈ A1.erase p, 3 :=
            Finset.sum_le_sum fun v hv => hdeg_ne_p v (Finset.mem_erase.mp hv).1
        _ = 3 * (A1.erase p).card := by simp [mul_comm]
    rw [Finset.card_erase_of_mem hp1, hA1c] at hrem
    change StarP.card + _ = _ at hsum_A1
    omega
  have hStarP_le6 : StarP.card ≤ 6 := by
    have hpw : (StarP : Set (Finset (Fin 13))).PairwiseDisjoint (fun B => B.erase p) := by
      intro B1 h1 B2 h2 hne
      change Disjoint (B1.erase p) (B2.erase p)
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have hsub : ({p, u} : Finset (Fin 13)) ⊆ B1 ∩ B2 :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hu1).2, (Finset.mem_erase.mp hu2).2⟩)⟩
      have h2c : 2 ≤ (B1 ∩ B2).card := (Finset.card_pair (Finset.mem_erase.mp hu1).1.symm).symm ▸ Finset.card_le_card hsub
      have := hlin B1 (hHL3 (Finset.mem_filter.mp h1).1) B2 (hHL3 (Finset.mem_filter.mp h2).1) hne; omega
    have hle12 : (StarP.biUnion fun B => B.erase p).card ≤ 12 := by
      have hsub : (StarP.biUnion fun B => B.erase p) ⊆ Finset.univ.erase p := by
        intro u hu; obtain ⟨B, _, huB⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp huB).1, Finset.mem_univ u⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin])
    rw [Finset.card_biUnion hpw] at hle12
    have h2 : 2 * StarP.card ≤ ∑ B ∈ StarP, (B.erase p).card := by
      calc 2 * StarP.card = ∑ _B ∈ StarP, 2 := by simp [mul_comm]
        _ ≤ ∑ B ∈ StarP, (B.erase p).card := Finset.sum_le_sum fun B hB => by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hB).2]
            have := hL3 B (hHL3 (Finset.mem_filter.mp hB).1); omega
    omega
  set R := H0 \ StarP
  have hR_card : R.card = H0.card - StarP.card := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ H0)]
  -- For any B in R, the number of blocks in StarP intersecting B is at most B.card!
  have hhit_StarP : ∀ B ∈ R, (StarP.filter fun A => (A ∩ B).Nonempty).card ≤ B.card := by
    intro B hB
    have hpB : p ∉ B := fun hp => (Finset.mem_sdiff.mp hB).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hB).1, hp⟩)
    let hit := StarP.filter fun A => (A ∩ B).Nonempty
    let φ : hit → Fin 13 := fun A => (Finset.mem_filter.mp A.2).2.choose
    have hφB : ∀ A : hit, φ A ∈ B := fun A => (Finset.mem_inter.mp (Finset.mem_filter.mp A.2).2.choose_spec).2
    have hφA : ∀ A : hit, φ A ∈ A.1 := fun A => (Finset.mem_inter.mp (Finset.mem_filter.mp A.2).2.choose_spec).1
    have hφ_inj : Function.Injective φ := by
      intro X1 X2 heq
      by_contra hne
      have hxp : φ X1 ≠ p := fun h => hpB (h ▸ hφB X1)
      have hsub : ({p, φ X1} : Finset (Fin 13)) ⊆ X1.1 ∩ X2.1 :=
        Finset.insert_subset_iff.mpr
          ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp X1.2).1).2,
                                 (Finset.mem_filter.mp (Finset.mem_filter.mp X2.2).1).2⟩,
           Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hφA X1, heq ▸ hφA X2⟩)⟩
      have h2c : 2 ≤ (X1.1 ∩ X2.1).card := (Finset.card_pair hxp.symm).symm ▸ Finset.card_le_card hsub
      have := hlin X1.1 (hHL3 (Finset.mem_filter.mp (Finset.mem_filter.mp X1.2).1).1)
        X2.1 (hHL3 (Finset.mem_filter.mp (Finset.mem_filter.mp X2.2).1).1)
        (fun h => hne (Subtype.ext h))
      omega
    calc hit.card = (Finset.univ.image φ).card := by
          rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_coe]
      _ ≤ B.card := Finset.card_le_card fun x hx => by obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hx; exact hφB X
  -- No block of R can be universal (since every block in H0 has card <= 4 < 5 <= StarP.card)!
  have hU_sub_StarP : univBlocks H0 ⊆ StarP := by
    intro B hBU
    have hBH := (Finset.mem_filter.mp hBU).1
    by_contra hnotP
    have hBR : B ∈ R := Finset.mem_sdiff.mpr ⟨hBH, hnotP⟩
    have hsub : StarP ⊆ StarP.filter fun A => (A ∩ B).Nonempty := by
      intro A hAP
      refine Finset.mem_filter.mpr ⟨hAP, ?_⟩
      have hAB : A ≠ B := fun h => hnotP (h ▸ hAP)
      rw [Finset.inter_comm]
      exact (Finset.mem_filter.mp hBU).2 A (Finset.mem_filter.mp hAP).1 hAB
    have h1 := (Finset.card_le_card hsub).trans (hhit_StarP B hBR)
    have h2 := hle4 B hBH
    omega
  -- If R.card = 3 (only possible for H0.card = 9, StarP.card = 6), a triple in R has deg <= 3 + 2 = 5 < 6!
  have hR4 : R.card = 4 := by
    by_contra hne4
    have hR3 : R.card = 3 := by omega
    have hR3_triple : ∃ B ∈ R, B.card = 3 := by
      by_contra hno; push Not at hno
      have hsub : R ⊆ H0.filter fun a => 4 ≤ a.card := fun a ha =>
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, by have := hL3 a (hHL3 (Finset.mem_sdiff.mp ha).1); have := hno a ha; omega⟩
      have := (Finset.card_le_card hsub).trans hge4; omega
    obtain ⟨B, hBR, hBc3⟩ := hR3_triple
    have hdeg := crit_deg_ge hcrit (Finset.mem_sdiff.mp hBR).1
    have hsub : H0.filter (fun A => A ≠ B ∧ (A ∩ B).Nonempty) ⊆
        (StarP.filter fun A => (A ∩ B).Nonempty) ∪ (R.erase B) := by
      intro A hA
      have hA' := Finset.mem_filter.mp hA
      by_cases hAP : A ∈ StarP
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAP, hA'.2.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hA'.2.1, Finset.mem_sdiff.mpr ⟨hA'.1, hAP⟩⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hsp := hhit_StarP B hBR
    rw [Finset.card_erase_of_mem hBR, hR3] at hle
    rw [hBc3] at hsp
    omega
  -- Now R.card = 4! Every triple B in R has deg >= 6 and hits <= 3 in StarP, so MUST hit all 3 others in R!
  -- Since at most 1 block in R has card >= 4, at least 3 blocks in R are triples, so R is pairwise intersecting (K_4)!
  have hR_clique : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).Nonempty := by
    have htriple_hits : ∀ B ∈ R, B.card = 3 → ∀ A ∈ R, A ≠ B → (A ∩ B).Nonempty := by
      intro B hBR hBc3 A hAR hAB
      have hdeg := crit_deg_ge hcrit (Finset.mem_sdiff.mp hBR).1
      have hsub : H0.filter (fun X => X ≠ B ∧ (X ∩ B).Nonempty) ⊆
          (StarP.filter fun X => (X ∩ B).Nonempty) ∪ (R.filter fun X => X ≠ B ∧ (X ∩ B).Nonempty) := by
        intro X hX; have hX' := Finset.mem_filter.mp hX
        by_cases hXP : X ∈ StarP
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hXP, hX'.2.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hX'.1, hXP⟩, hX'.2⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hsp := hhit_StarP B hBR
      have hRhit_ge : 3 ≤ (R.filter fun X => X ≠ B ∧ (X ∩ B).Nonempty).card := by omega
      have hRsub : R.filter (fun X => X ≠ B ∧ (X ∩ B).Nonempty) ⊆ R.erase B :=
        fun X hX => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hX).2.1, (Finset.mem_filter.mp hX).1⟩
      have heq : R.filter (fun X => X ≠ B ∧ (X ∩ B).Nonempty) = R.erase B :=
        Finset.eq_of_subset_of_card_le hRsub (by rw [Finset.card_erase_of_mem hBR, hR4]; omega)
      have hAmem : A ∈ R.filter (fun X => X ≠ B ∧ (X ∩ B).Nonempty) := by
        rw [heq]; exact Finset.mem_erase.mpr ⟨hAB, hAR⟩
      exact (Finset.mem_filter.mp hAmem).2.2
    intro A hAR B hBR hAB
    by_cases hBc : B.card = 3
    · exact htriple_hits B hBR hBc A hAR hAB
    · have hAc : A.card = 3 := by
        by_contra hAnc
        have hsub : ({A, B} : Finset (Finset (Fin 13))) ⊆ H0.filter fun x => 4 ≤ x.card := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hAR).1, by have := hL3 _ (hHL3 (Finset.mem_sdiff.mp hAR).1); omega⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hBR).1, by have := hL3 _ (hHL3 (Finset.mem_sdiff.mp hBR).1); omega⟩
        have h2 := (Finset.card_pair hAB).symm ▸ Finset.card_le_card hsub
        omega
      rw [Finset.inter_comm]; exact htriple_hits A hAR hAc B hBR hAB.symm
  -- Take 3 blocks from univBlocks H0 (⊆ StarP, disjoint from R) union R (size 4) = K_7!
  obtain ⟨Usub, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hu3
  have hdisjUR : Disjoint Usub R :=
    Finset.disjoint_sdiff.mono_left (hUsub.trans hU_sub_StarP)
  refine ⟨Usub ∪ R, (Finset.union_subset (hUsub.trans (Finset.filter_subset _ H0)) Finset.sdiff_subset).trans hHL3, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisjUR, hUcard, hR4]
  · intro A hA B hB hAB
    rcases Finset.mem_union.mp hA with hAU | hAR <;> rcases Finset.mem_union.mp hB with hBU | hBR
    · exact (Finset.mem_filter.mp (hUsub hAU)).2 B (Finset.mem_filter.mp (hUsub hBU)).1 hAB.symm
    · exact (Finset.mem_filter.mp (hUsub hAU)).2 B (Finset.mem_sdiff.mp hBR).1 hAB.symm
    · rw [Finset.inter_comm]
      exact (Finset.mem_filter.mp (hUsub hBU)).2 A (Finset.mem_sdiff.mp hAR).1 hAB
    · exact hR_clique A hAR B hBR hAB

/- ## Section 7: Exact 5-partition kill for `|H0| = 11` -/

/-- A matching of 2-sets `M` has every 2-set `e` intersecting at most 2 edges of `M`. -/
private lemma card_inter_matching_le_two {M : Finset (Finset (Fin 13))}
    (hMdisj : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → Disjoint x y)
    {e : Finset (Fin 13)} (he2 : e.card = 2) :
    (M.filter fun x => (x ∩ e).Nonempty).card ≤ 2 := by
  let hit := M.filter fun x => (x ∩ e).Nonempty
  let φ : hit → Fin 13 := fun x => (Finset.mem_filter.mp x.2).2.choose
  have hφe : ∀ x : hit, φ x ∈ e := fun x => (Finset.mem_inter.mp (Finset.mem_filter.mp x.2).2.choose_spec).2
  have hφx : ∀ x : hit, φ x ∈ x.1 := fun x => (Finset.mem_inter.mp (Finset.mem_filter.mp x.2).2.choose_spec).1
  have hφ_inj : Function.Injective φ := by
    intro x1 x2 heq
    by_contra hne
    exact Finset.disjoint_left.mp
      (hMdisj x1.1 (Finset.mem_filter.mp x1.2).1 x2.1 (Finset.mem_filter.mp x2.2).1 (fun h => hne (Subtype.ext h)))
      (hφx x1) (heq ▸ hφx x2)
  calc hit.card = (Finset.univ.image φ).card := by
        rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_coe]
    _ ≤ e.card := Finset.card_le_card fun v hv => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact hφe x
    _ = 2 := he2

private lemma card_disj_matching_ge {M : Finset (Finset (Fin 13))}
    (hMdisj : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → Disjoint x y)
    {e : Finset (Fin 13)} (he2 : e.card = 2) :
    M.card - 2 ≤ (M.filter fun x => Disjoint x e).card := by
  have h1 := card_inter_matching_le_two hMdisj he2
  have h2 := Finset.card_filter_add_card_filter_not (s := M) (p := fun x => (x ∩ e).Nonempty)
  have heq : (M.filter fun x => ¬ (x ∩ e).Nonempty) = M.filter fun x => Disjoint x e := by
    ext x; simp [Finset.disjoint_iff_inter_eq_empty, Finset.not_nonempty_iff_eq_empty]
  rw [heq] at h2
  omega

/-- Two disjoint edges of `M` that both intersect two disjoint edges of `N` form a `C4` on the same 4-set. -/
private lemma union_eq_of_hit_both {x1 x2 y1 y2 : Finset (Fin 13)}
    (hx1 : x1.card = 2) (hx2 : x2.card = 2) (hxd : Disjoint x1 x2)
    (hy1 : y1.card = 2) (hy2 : y2.card = 2) (hyd : Disjoint y1 y2)
    (h11 : (x1 ∩ y1).Nonempty) (h12 : (x1 ∩ y2).Nonempty)
    (h21 : (x2 ∩ y1).Nonempty) (h22 : (x2 ∩ y2).Nonempty) :
    x1 ∪ x2 = y1 ∪ y2 := by
  have hsub_x1 : x1 ⊆ y1 ∪ y2 := by
    obtain ⟨u, hu⟩ := h11; obtain ⟨v, hv⟩ := h12
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hyd (Finset.mem_inter.mp hu).2 (h ▸ (Finset.mem_inter.mp hv).2)
    have hpair : ({u, v} : Finset (Fin 13)) = x1 :=
      Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨(Finset.mem_inter.mp hu).1, Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hv).1⟩)
        (by rw [Finset.card_pair huv, hx1])
    rw [← hpair]
    exact Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hu).2,
       Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (Finset.mem_inter.mp hv).2)⟩
  have hsub_x2 : x2 ⊆ y1 ∪ y2 := by
    obtain ⟨u, hu⟩ := h21; obtain ⟨v, hv⟩ := h22
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hyd (Finset.mem_inter.mp hu).2 (h ▸ (Finset.mem_inter.mp hv).2)
    have hpair : ({u, v} : Finset (Fin 13)) = x2 :=
      Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨(Finset.mem_inter.mp hu).1, Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hv).1⟩)
        (by rw [Finset.card_pair huv, hx2])
    rw [← hpair]
    exact Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hu).2,
       Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (Finset.mem_inter.mp hv).2)⟩
  exact Finset.eq_of_subset_of_card_le (Finset.union_subset hsub_x1 hsub_x2)
    (by rw [Finset.card_union_of_disjoint hxd, Finset.card_union_of_disjoint hyd, hx1, hx2, hy1, hy2])

/-- A `K_4` (two disjoint edges from each of `M0, M1, M2` on the same 4-set `W`) gives `K_7` with `A`. -/
private lemma exists_K7_of_K4
    {H0 : Finset (Finset (Fin 13))} {a0 a1 a2 : Fin 13}
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha12 : a1 ≠ a2)
    (hA : ({a0, a1, a2} : Finset (Fin 13)) ∈ H0)
    {M0 M1 M2 : Finset (Finset (Fin 13))}
    (hM0_mem : ∀ e ∈ M0, insert a0 e ∈ H0 ∧ e.card = 2 ∧ a0 ∉ e ∧ a1 ∉ e ∧ a2 ∉ e)
    (hM1_mem : ∀ e ∈ M1, insert a1 e ∈ H0 ∧ e.card = 2 ∧ a0 ∉ e ∧ a1 ∉ e ∧ a2 ∉ e)
    (hM2_mem : ∀ e ∈ M2, insert a2 e ∈ H0 ∧ e.card = 2 ∧ a0 ∉ e ∧ a1 ∉ e ∧ a2 ∉ e)
    (hM01 : Disjoint M0 M1) (hM02 : Disjoint M0 M2) (hM12 : Disjoint M1 M2)
    {x1 x2 u1 u2 v1 v2 : Finset (Fin 13)}
    (hx1 : x1 ∈ M0) (hx2 : x2 ∈ M0) (hx12 : x1 ≠ x2) (hxd : Disjoint x1 x2)
    (hu1 : u1 ∈ M1) (hu2 : u2 ∈ M1) (hu12 : u1 ≠ u2) (hud : Disjoint u1 u2)
    (hv1 : v1 ∈ M2) (hv2 : v2 ∈ M2) (hv12 : v1 ≠ v2) (_hvd : Disjoint v1 v2)
    (hW1 : x1 ∪ x2 = u1 ∪ u2) (hW2 : x1 ∪ x2 = v1 ∪ v2) :
    ∃ F ⊆ H0, F.card = 7 ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty := by
  let A : Finset (Fin 13) := {a0, a1, a2}
  let B0 := insert a0 x1; let B1 := insert a0 x2
  let B2 := insert a1 u1; let B3 := insert a1 u2
  let B4 := insert a2 v1; let B5 := insert a2 v2
  -- Two distinct 2-subsets of a 4-set W that are NOT disjoint must intersect;
  -- any edge of M_i and any edge of M_j (i != j) inside W are distinct (since M_i, M_j disjoint),
  -- and cannot be disjoint because the complement of e in W is the OTHER edge of M_i!
  have hmeet_diff : ∀ {e1 e2 e1' : Finset (Fin 13)},
      e1.card = 2 → e2.card = 2 → e1'.card = 2 →
      Disjoint e1 e1' → e2 ⊆ e1 ∪ e1' → e2 ≠ e1' → (e1 ∩ e2).Nonempty := by
    intro e1 e2 e1' hc1 hc2 hc1' hd hsub hne
    by_contra hno
    have hd12 : Disjoint e1 e2 := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hno)
    have hsub' : e2 ⊆ e1' := fun z hz => (Finset.mem_union.mp (hsub hz)).resolve_left (Finset.disjoint_right.mp hd12 hz)
    exact hne (Finset.eq_of_subset_of_card_le hsub' (by omega))
  have hsub_u1 : u1 ⊆ x1 ∪ x2 := hW1 ▸ Finset.subset_union_left
  have hsub_u2 : u2 ⊆ x1 ∪ x2 := hW1 ▸ Finset.subset_union_right
  have hsub_v1 : v1 ⊆ x1 ∪ x2 := hW2 ▸ Finset.subset_union_left
  have hsub_v2 : v2 ⊆ x1 ∪ x2 := hW2 ▸ Finset.subset_union_right
  have hsub_v1u : v1 ⊆ u1 ∪ u2 := (hW1.symm.trans hW2) ▸ Finset.subset_union_left
  have hsub_v2u : v2 ⊆ u1 ∪ u2 := (hW1.symm.trans hW2) ▸ Finset.subset_union_right
  have hne_pair : ∀ {a b : Fin 13} {e f : Finset (Fin 13)},
      a ≠ b → a ∉ f → insert a e ≠ insert b f := by
    intro a b e f hab haf h
    exact haf (by have : a ∈ insert b f := h ▸ Finset.mem_insert_self a e; exact (Finset.mem_insert.mp this).resolve_left hab)
  have hne_same : ∀ {a : Fin 13} {e f : Finset (Fin 13)},
      a ∉ e → a ∉ f → e ≠ f → insert a e ≠ insert a f := by
    intro a e f hae haf hef h
    apply hef
    ext z
    constructor
    · intro hz
      have : z ∈ insert a f := h ▸ Finset.mem_insert_of_mem hz
      exact (Finset.mem_insert.mp this).resolve_left (fun hza => hae (hza ▸ hz))
    · intro hz
      have : z ∈ insert a e := h.symm ▸ Finset.mem_insert_of_mem hz
      exact (Finset.mem_insert.mp this).resolve_left (fun hza => haf (hza ▸ hz))
  have hne_A : ∀ {a : Fin 13} {e : Finset (Fin 13)},
      a ∈ A → a0 ∉ e → a1 ∉ e → a2 ∉ e → e.card = 2 → A ≠ insert a e := by
    intro a e _ h0 h1 h2 hc h
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    have hzA : z ∈ A := h.symm ▸ Finset.mem_insert_of_mem hz
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hzA
    rcases hzA with rfl | rfl | rfl
    · exact h0 hz
    · exact h1 hz
    · exact h2 hz
  let F : Finset (Finset (Fin 13)) := {A, B0, B1, B2, B3, B4, B5}
  have hF_sub : F ⊆ H0 := by
    intro X hX; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hA
    · exact (hM0_mem x1 hx1).1
    · exact (hM0_mem x2 hx2).1
    · exact (hM1_mem u1 hu1).1
    · exact (hM1_mem u2 hu2).1
    · exact (hM2_mem v1 hv1).1
    · exact (hM2_mem v2 hv2).1
  have hne01 : B0 ≠ B1 := hne_same (hM0_mem x1 hx1).2.2.1 (hM0_mem x2 hx2).2.2.1 hx12
  have hne23 : B2 ≠ B3 := hne_same (hM1_mem u1 hu1).2.2.2.1 (hM1_mem u2 hu2).2.2.2.1 hu12
  have hne45 : B4 ≠ B5 := hne_same (hM2_mem v1 hv1).2.2.2.2 (hM2_mem v2 hv2).2.2.2.2 hv12
  have hF_card : F.card = 7 := by
    have hA_not : A ∉ ({B0, B1, B2, B3, B4, B5} : Finset (Finset (Fin 13))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hne_A (by simp [A]) (hM0_mem x1 hx1).2.2.1 (hM0_mem x1 hx1).2.2.2.1 (hM0_mem x1 hx1).2.2.2.2 (hM0_mem x1 hx1).2.1,
              hne_A (by simp [A]) (hM0_mem x2 hx2).2.2.1 (hM0_mem x2 hx2).2.2.2.1 (hM0_mem x2 hx2).2.2.2.2 (hM0_mem x2 hx2).2.1,
              hne_A (by simp [A]) (hM1_mem u1 hu1).2.2.1 (hM1_mem u1 hu1).2.2.2.1 (hM1_mem u1 hu1).2.2.2.2 (hM1_mem u1 hu1).2.1,
              hne_A (by simp [A]) (hM1_mem u2 hu2).2.2.1 (hM1_mem u2 hu2).2.2.2.1 (hM1_mem u2 hu2).2.2.2.2 (hM1_mem u2 hu2).2.1,
              hne_A (by simp [A]) (hM2_mem v1 hv1).2.2.1 (hM2_mem v1 hv1).2.2.2.1 (hM2_mem v1 hv1).2.2.2.2 (hM2_mem v1 hv1).2.1,
              hne_A (by simp [A]) (hM2_mem v2 hv2).2.2.1 (hM2_mem v2 hv2).2.2.2.1 (hM2_mem v2 hv2).2.2.2.2 (hM2_mem v2 hv2).2.1⟩
    have hB0_not : B0 ∉ ({B1, B2, B3, B4, B5} : Finset (Finset (Fin 13))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne01,
        hne_pair ha01 (hM1_mem u1 hu1).2.2.1, hne_pair ha01 (hM1_mem u2 hu2).2.2.1,
        hne_pair ha02 (hM2_mem v1 hv1).2.2.1, hne_pair ha02 (hM2_mem v2 hv2).2.2.1⟩
    have hB1_not : B1 ∉ ({B2, B3, B4, B5} : Finset (Finset (Fin 13))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_pair ha01 (hM1_mem u1 hu1).2.2.1, hne_pair ha01 (hM1_mem u2 hu2).2.2.1,
        hne_pair ha02 (hM2_mem v1 hv1).2.2.1, hne_pair ha02 (hM2_mem v2 hv2).2.2.1⟩
    have hB2_not : B2 ∉ ({B3, B4, B5} : Finset (Finset (Fin 13))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne23, hne_pair ha12 (hM2_mem v1 hv1).2.2.2.1, hne_pair ha12 (hM2_mem v2 hv2).2.2.2.1⟩
    have hB3_not : B3 ∉ ({B4, B5} : Finset (Finset (Fin 13))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_pair ha12 (hM2_mem v1 hv1).2.2.2.1, hne_pair ha12 (hM2_mem v2 hv2).2.2.2.1⟩
    have hB4_not : B4 ∉ ({B5} : Finset (Finset (Fin 13))) := by simp [hne45]
    rw [Finset.card_insert_of_notMem hA_not, Finset.card_insert_of_notMem hB0_not,
      Finset.card_insert_of_notMem hB1_not, Finset.card_insert_of_notMem hB2_not,
      Finset.card_insert_of_notMem hB3_not, Finset.card_insert_of_notMem hB4_not,
      Finset.card_singleton]
  have hne_u1x2 : u1 ≠ x2 := fun h => Finset.disjoint_left.mp hM01 (h ▸ hx2) hu1
  have hne_u2x2 : u2 ≠ x2 := fun h => Finset.disjoint_left.mp hM01 (h ▸ hx2) hu2
  have hne_u1x1 : u1 ≠ x1 := fun h => Finset.disjoint_left.mp hM01 (h ▸ hx1) hu1
  have hne_u2x1 : u2 ≠ x1 := fun h => Finset.disjoint_left.mp hM01 (h ▸ hx1) hu2
  have hne_v1x2 : v1 ≠ x2 := fun h => Finset.disjoint_left.mp hM02 (h ▸ hx2) hv1
  have hne_v2x2 : v2 ≠ x2 := fun h => Finset.disjoint_left.mp hM02 (h ▸ hx2) hv2
  have hne_v1x1 : v1 ≠ x1 := fun h => Finset.disjoint_left.mp hM02 (h ▸ hx1) hv1
  have hne_v2x1 : v2 ≠ x1 := fun h => Finset.disjoint_left.mp hM02 (h ▸ hx1) hv2
  have hne_v1u2 : v1 ≠ u2 := fun h => Finset.disjoint_left.mp hM12 (h ▸ hu2) hv1
  have hne_v2u2 : v2 ≠ u2 := fun h => Finset.disjoint_left.mp hM12 (h ▸ hu2) hv2
  have hne_v1u1 : v1 ≠ u1 := fun h => Finset.disjoint_left.mp hM12 (h ▸ hu1) hv1
  have hne_v2u1 : v2 ≠ u1 := fun h => Finset.disjoint_left.mp hM12 (h ▸ hu1) hv2
  have lift : ∀ {a b : Fin 13} {e f : Finset (Fin 13)}, (e ∩ f).Nonempty →
      (insert a e ∩ insert b f).Nonempty := fun ⟨z, hz⟩ =>
    ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).1,
                              Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).2⟩⟩
  refine ⟨F, hF_sub, hF_card, fun X hX Y hY hXY => ?_⟩
  simp only [F, Finset.mem_insert, Finset.mem_singleton] at hX hY
  rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hY with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact (hXY rfl).elim
    | (refine ⟨a0, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩ <;> simp only [A, B0, B1, Finset.mem_insert, Finset.mem_singleton, true_or])
    | (refine ⟨a1, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩ <;> simp only [A, B2, B3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
    | (refine ⟨a2, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩ <;> simp only [A, B4, B5, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
    | exact lift (hmeet_diff (hM0_mem x1 hx1).2.1 (hM1_mem u1 hu1).2.1 (hM0_mem x2 hx2).2.1 hxd hsub_u1 hne_u1x2)
    | exact lift (hmeet_diff (hM0_mem x1 hx1).2.1 (hM1_mem u2 hu2).2.1 (hM0_mem x2 hx2).2.1 hxd hsub_u2 hne_u2x2)
    | exact lift (hmeet_diff (hM0_mem x2 hx2).2.1 (hM1_mem u1 hu1).2.1 (hM0_mem x1 hx1).2.1 hxd.symm (Finset.union_comm x1 x2 ▸ hsub_u1) hne_u1x1)
    | exact lift (hmeet_diff (hM0_mem x2 hx2).2.1 (hM1_mem u2 hu2).2.1 (hM0_mem x1 hx1).2.1 hxd.symm (Finset.union_comm x1 x2 ▸ hsub_u2) hne_u2x1)
    | exact lift (hmeet_diff (hM0_mem x1 hx1).2.1 (hM2_mem v1 hv1).2.1 (hM0_mem x2 hx2).2.1 hxd hsub_v1 hne_v1x2)
    | exact lift (hmeet_diff (hM0_mem x1 hx1).2.1 (hM2_mem v2 hv2).2.1 (hM0_mem x2 hx2).2.1 hxd hsub_v2 hne_v2x2)
    | exact lift (hmeet_diff (hM0_mem x2 hx2).2.1 (hM2_mem v1 hv1).2.1 (hM0_mem x1 hx1).2.1 hxd.symm (Finset.union_comm x1 x2 ▸ hsub_v1) hne_v1x1)
    | exact lift (hmeet_diff (hM0_mem x2 hx2).2.1 (hM2_mem v2 hv2).2.1 (hM0_mem x1 hx1).2.1 hxd.symm (Finset.union_comm x1 x2 ▸ hsub_v2) hne_v2x1)
    | exact lift (hmeet_diff (hM1_mem u1 hu1).2.1 (hM2_mem v1 hv1).2.1 (hM1_mem u2 hu2).2.1 hud hsub_v1u hne_v1u2)
    | exact lift (hmeet_diff (hM1_mem u1 hu1).2.1 (hM2_mem v2 hv2).2.1 (hM1_mem u2 hu2).2.1 hud hsub_v2u hne_v2u2)
    | exact lift (hmeet_diff (hM1_mem u2 hu2).2.1 (hM2_mem v1 hv1).2.1 (hM1_mem u1 hu1).2.1 hud.symm (Finset.union_comm u1 u2 ▸ hsub_v1u) hne_v1u1)
    | exact lift (hmeet_diff (hM1_mem u2 hu2).2.1 (hM2_mem v2 hv2).2.1 (hM1_mem u1 hu1).2.1 hud.symm (Finset.union_comm u1 u2 ▸ hsub_v2u) hne_v2u1)
    | (rw [Finset.inter_comm]; exact lift (hmeet_diff (hM0_mem x1 hx1).2.1 (hM1_mem u1 hu1).2.1 (hM0_mem x2 hx2).2.1 hxd hsub_u1 hne_u1x2))
    | (rw [Finset.inter_comm]; exact lift (hmeet_diff (hM0_mem x1 hx1).2.1 (hM1_mem u2 hu2).2.1 (hM0_mem x2 hx2).2.1 hxd hsub_u2 hne_u2x2))
    | (rw [Finset.inter_comm]; exact lift (hmeet_diff (hM0_mem x2 hx2).2.1 (hM1_mem u1 hu1).2.1 (hM0_mem x1 hx1).2.1 hxd.symm (Finset.union_comm x1 x2 ▸ hsub_u1) hne_u1x1))
    | (rw [Finset.inter_comm]; exact lift (hmeet_diff (hM0_mem x2 hx2).2.1 (hM1_mem u2 hu2).2.1 (hM0_mem x1 hx1).2.1 hxd.symm (Finset.union_comm x1 x2 ▸ hsub_u2) hne_u2x1))
    | (rw [Finset.inter_comm]; exact lift (hmeet_diff (hM0_mem x1 hx1).2.1 (hM2_mem v1 hv1).2.1 (hM0_mem x2 hx2).2.1 hxd hsub_v1 hne_v1x2))
    | (rw [Finset.inter_comm]; exact lift (hmeet_diff (hM0_mem x1 hx1).2.1 (hM2_mem v2 hv2).2.1 (hM0_mem x2 hx2).2.1 hxd hsub_v2 hne_v2x2))
    | (rw [Finset.inter_comm]; exact lift (hmeet_diff (hM0_mem x2 hx2).2.1 (hM2_mem v1 hv1).2.1 (hM0_mem x1 hx1).2.1 hxd.symm (Finset.union_comm x1 x2 ▸ hsub_v1) hne_v1x1))
    | (rw [Finset.inter_comm]; exact lift (hmeet_diff (hM0_mem x2 hx2).2.1 (hM2_mem v2 hv2).2.1 (hM0_mem x1 hx1).2.1 hxd.symm (Finset.union_comm x1 x2 ▸ hsub_v2) hne_v2x1))
    | (rw [Finset.inter_comm]; exact lift (hmeet_diff (hM1_mem u1 hu1).2.1 (hM2_mem v1 hv1).2.1 (hM1_mem u2 hu2).2.1 hud hsub_v1u hne_v1u2))
    | (rw [Finset.inter_comm]; exact lift (hmeet_diff (hM1_mem u1 hu1).2.1 (hM2_mem v2 hv2).2.1 (hM1_mem u2 hu2).2.1 hud hsub_v2u hne_v2u2))
    | (rw [Finset.inter_comm]; exact lift (hmeet_diff (hM1_mem u2 hu2).2.1 (hM2_mem v1 hv1).2.1 (hM1_mem u1 hu1).2.1 hud.symm (Finset.union_comm u1 u2 ▸ hsub_v1u) hne_v1u1))
    | (rw [Finset.inter_comm]; exact lift (hmeet_diff (hM1_mem u2 hu2).2.1 (hM2_mem v2 hv2).2.1 (hM1_mem u1 hu1).2.1 hud.symm (Finset.union_comm u1 u2 ▸ hsub_v2u) hne_v2u1))

/-- Convert a bijection/matching of pairs in `H0 \ {A}` into a 6-coloring of `H0` (contradicting `¬ ColK 6 H0`). -/
private lemma col6_of_five_classes
    {H0 : Finset (Finset (Fin 13))} {A : Finset (Fin 13)} (_hAH : A ∈ H0)
    (c5 : Fin 5 → Finset (Finset (Fin 13)))
    (hcov : ∀ B ∈ H0.erase A, ∃ i : Fin 5, B ∈ c5 i)
    (hdisj : ∀ i : Fin 5, ∀ B1 ∈ c5 i, ∀ B2 ∈ c5 i, B1 ≠ B2 → Disjoint B1 B2) :
    ColK 6 H0 := by
  refine ⟨fun x => if hx : x.1 = A then ⟨5, by decide⟩
    else Fin.castLE (by decide : 5 ≤ 6) (hcov x.1 (Finset.mem_erase.mpr ⟨hx, x.2⟩)).choose, ?_⟩
  intro X Y hne hmeet heq
  by_cases hX : X.1 = A <;> by_cases hY : Y.1 = A
  · exact hne (Subtype.ext (hX.trans hY.symm))
  · simp only [dif_pos hX, dif_neg hY] at heq
    have := Fin.val_eq_of_eq heq; simp only [Fin.val_castLE] at this; omega
  · simp only [dif_neg hX, dif_pos hY] at heq
    have := Fin.val_eq_of_eq heq; simp only [Fin.val_castLE] at this; omega
  · simp only [dif_neg hX, dif_neg hY] at heq
    have hi : (hcov X.1 (Finset.mem_erase.mpr ⟨hX, X.2⟩)).choose =
        (hcov Y.1 (Finset.mem_erase.mpr ⟨hY, Y.2⟩)).choose :=
      Fin.castLE_injective (by decide : 5 ≤ 6) heq
    have hd := hdisj _ X.1 (hcov X.1 (Finset.mem_erase.mpr ⟨hX, X.2⟩)).choose_spec
      Y.1 (hi ▸ (hcov Y.1 (Finset.mem_erase.mpr ⟨hY, Y.2⟩)).choose_spec)
      (fun h => hne (Subtype.ext h))
    exact Finset.disjoint_iff_ne.mp hd _ (Finset.mem_inter.mp hmeet.choose_spec).1 _ (Finset.mem_inter.mp hmeet.choose_spec).2 rfl

/-- Matching `M_L` (size `k`) injectively into `M_R` (size `k`) with disjoint edges yields `k` disjoint pairs of triples. -/
private lemma col_bipartite_of_hall
    {H0 : Finset (Finset (Fin 13))} {A : Finset (Fin 13)} (_hAH : A ∈ H0)
    {S1 S2 : Finset (Finset (Fin 13))} {k : ℕ}
    (hS1c : S1.card = k) (hS2c : S2.card = k) (_hdisj12 : Disjoint S1 S2)
    (hhall : ∀ X ⊆ S1, X.card ≤ (S2.filter fun y => ∃ x ∈ X, Disjoint x y).card) :
    ∃ classes : Fin k → Finset (Finset (Fin 13)),
      (∀ B ∈ S1 ∪ S2, ∃ i : Fin k, B ∈ classes i) ∧
      (∀ i, ∀ B1 ∈ classes i, ∀ B2 ∈ classes i, B1 ≠ B2 → Disjoint B1 B2) := by
  obtain ⟨g, hg_mem, hg_inj⟩ := hall_matching S1 S2 Disjoint (fun X hX => by convert hhall X hX)
  have hg_img : S1.image g = S2 :=
    Finset.eq_of_subset_of_card_le
      (fun y hy => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact (hg_mem x hx).1)
      (by rw [Finset.card_image_of_injOn hg_inj, hS1c, hS2c])
  let e : S1 ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS1c])
  refine ⟨fun i => {(e.symm i).1, g (e.symm i).1}, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_union.mp hB with hB1 | hB2
    · refine ⟨e ⟨B, hB1⟩, ?_⟩; simp
    · rw [← hg_img] at hB2
      obtain ⟨x, hx1, rfl⟩ := Finset.mem_image.mp hB2
      refine ⟨e ⟨x, hx1⟩, ?_⟩; simp
  · intro i B1 hB1 B2 hB2 hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB1 hB2
    rcases hB1 with rfl | rfl <;> rcases hB2 with rfl | rfl
    · exact (hne rfl).elim
    · exact (hg_mem _ (e.symm i).2).2
    · exact (hg_mem _ (e.symm i).2).2.symm
    · exact (hne rfl).elim

set_option maxHeartbeats 800000 in
lemma exists_K7_of_card11_ordered
    {H0 : Finset (Finset (Fin 13))}
    (hno6 : ¬ ColK 6 H0)
    (hlin : ∀ a ∈ H0, ∀ b ∈ H0, a ≠ b → (a ∩ b).card ≤ 1)
    {a0 a1 a2 : Fin 13}
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha12 : a1 ≠ a2)
    (hA : ({a0, a1, a2} : Finset (Fin 13)) ∈ H0)
    {M0 M1 M2 : Finset (Finset (Fin 13))}
    (hM0_mem : ∀ e ∈ M0, insert a0 e ∈ H0 ∧ e.card = 2 ∧ a0 ∉ e ∧ a1 ∉ e ∧ a2 ∉ e)
    (hM1_mem : ∀ e ∈ M1, insert a1 e ∈ H0 ∧ e.card = 2 ∧ a0 ∉ e ∧ a1 ∉ e ∧ a2 ∉ e)
    (hM2_mem : ∀ e ∈ M2, insert a2 e ∈ H0 ∧ e.card = 2 ∧ a0 ∉ e ∧ a1 ∉ e ∧ a2 ∉ e)
    (hM0d : ∀ x ∈ M0, ∀ y ∈ M0, x ≠ y → Disjoint x y)
    (hM1d : ∀ x ∈ M1, ∀ y ∈ M1, x ≠ y → Disjoint x y)
    (hM2d : ∀ x ∈ M2, ∀ y ∈ M2, x ≠ y → Disjoint x y)
    (hM01 : Disjoint M0 M1) (hM02 : Disjoint M0 M2) (hM12 : Disjoint M1 M2)
    (hpart : H0.erase ({a0, a1, a2} : Finset (Fin 13)) =
      (M0.image (insert a0)) ∪ (M1.image (insert a1)) ∪ (M2.image (insert a2)))
    (hsum10 : M0.card + M1.card + M2.card = 10)
    (hord1 : M1.card ≤ M0.card) (hord2 : M2.card ≤ M1.card) (hle5 : M0.card ≤ 5) :
    ∃ F ⊆ H0, F.card = 7 ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty := by
  let A : Finset (Fin 13) := {a0, a1, a2}
  let L0 := M0.image (insert a0)
  let L1 := M1.image (insert a1)
  let L2 := M2.image (insert a2)
  -- Helper: insert a_i is injective on M_i, and L0, L1, L2 are pairwise disjoint.
  have hinj0 : Set.InjOn (insert a0) (M0 : Set (Finset (Fin 13))) := fun x hx y hy heq => by
    ext z; have := Finset.ext_iff.mp heq z
    simp only [Finset.mem_insert] at this
    constructor <;> intro hz
    · exact (this.mp (Or.inr hz)).resolve_left (fun h => (hM0_mem x hx).2.2.1 (h ▸ hz))
    · exact (this.mpr (Or.inr hz)).resolve_left (fun h => (hM0_mem y hy).2.2.1 (h ▸ hz))
  have hinj1 : Set.InjOn (insert a1) (M1 : Set (Finset (Fin 13))) := fun x hx y hy heq => by
    ext z; have := Finset.ext_iff.mp heq z
    simp only [Finset.mem_insert] at this
    constructor <;> intro hz
    · exact (this.mp (Or.inr hz)).resolve_left (fun h => (hM1_mem x hx).2.2.2.1 (h ▸ hz))
    · exact (this.mpr (Or.inr hz)).resolve_left (fun h => (hM1_mem y hy).2.2.2.1 (h ▸ hz))
  have hinj2 : Set.InjOn (insert a2) (M2 : Set (Finset (Fin 13))) := fun x hx y hy heq => by
    ext z; have := Finset.ext_iff.mp heq z
    simp only [Finset.mem_insert] at this
    constructor <;> intro hz
    · exact (this.mp (Or.inr hz)).resolve_left (fun h => (hM2_mem x hx).2.2.2.2 (h ▸ hz))
    · exact (this.mpr (Or.inr hz)).resolve_left (fun h => (hM2_mem y hy).2.2.2.2 (h ▸ hz))
  have hdisj_ins01 : ∀ e ∈ M0, ∀ f ∈ M1, Disjoint e f → Disjoint (insert a0 e) (insert a1 f) := by
    intro e he f hf hd
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_insert.mp hz1 with rfl | hze <;> rcases Finset.mem_insert.mp hz2 with hza | hzf
    · exact ha01 hza
    · exact (hM1_mem f hf).2.2.1 hzf
    · exact (hM0_mem e he).2.2.2.1 (hza ▸ hze)
    · exact Finset.disjoint_left.mp hd hze hzf
  have hdisj_ins02 : ∀ e ∈ M0, ∀ f ∈ M2, Disjoint e f → Disjoint (insert a0 e) (insert a2 f) := by
    intro e he f hf hd
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_insert.mp hz1 with rfl | hze <;> rcases Finset.mem_insert.mp hz2 with hza | hzf
    · exact ha02 hza
    · exact (hM2_mem f hf).2.2.1 hzf
    · exact (hM0_mem e he).2.2.2.2 (hza ▸ hze)
    · exact Finset.disjoint_left.mp hd hze hzf
  have hdisj_ins12 : ∀ e ∈ M1, ∀ f ∈ M2, Disjoint e f → Disjoint (insert a1 e) (insert a2 f) := by
    intro e he f hf hd
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_insert.mp hz1 with rfl | hze <;> rcases Finset.mem_insert.mp hz2 with hza | hzf
    · exact ha12 hza
    · exact (hM2_mem f hf).2.2.2.1 hzf
    · exact (hM1_mem e he).2.2.2.2 (hza ▸ hze)
    · exact Finset.disjoint_left.mp hd hze hzf
  have hL01_disj : Disjoint L0 L1 := by
    rw [Finset.disjoint_left]; intro B h1 h2
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨f, hf, heq⟩ := Finset.mem_image.mp h2
    have : a0 ∈ insert a1 f := heq ▸ Finset.mem_insert_self a0 e
    exact (hM1_mem f hf).2.2.1 ((Finset.mem_insert.mp this).resolve_left ha01)
  have hL02_disj : Disjoint L0 L2 := by
    rw [Finset.disjoint_left]; intro B h1 h2
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨f, hf, heq⟩ := Finset.mem_image.mp h2
    have : a0 ∈ insert a2 f := heq ▸ Finset.mem_insert_self a0 e
    exact (hM2_mem f hf).2.2.1 ((Finset.mem_insert.mp this).resolve_left ha02)
  have hL12_disj : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]; intro B h1 h2
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨f, hf, heq⟩ := Finset.mem_image.mp h2
    have : a1 ∈ insert a2 f := heq ▸ Finset.mem_insert_self a1 e
    exact (hM2_mem f hf).2.2.2.1 ((Finset.mem_insert.mp this).resolve_left ha12)
  -- Helper: from a matching of M0_sub (size m) into R_sub (size m, subset of L1 U L2) plus (5 - m) explicit classes, contradict hno6!
  have hkill_bip5 : ∀ (S1 S2 : Finset (Finset (Fin 13))),
      S1 ∪ S2 = H0.erase A → Disjoint S1 S2 → S1.card = 5 → S2.card = 5 →
      (∀ X ⊆ S1, X.card ≤ (S2.filter fun y => ∃ x ∈ X, Disjoint x y).card) → False := by
    intro S1 S2 hu hd hc1 hc2 hh
    obtain ⟨cls, hcov, hdisj⟩ := col_bipartite_of_hall hA hc1 hc2 hd hh
    exact hno6 (col6_of_five_classes hA cls (fun B hB => hcov B (hu.symm ▸ hB)) hdisj)
  have hkill_bip4 : ∀ (C0 S1 S2 : Finset (Finset (Fin 13))),
      C0 ∪ (S1 ∪ S2) = H0.erase A → Disjoint S1 S2 → S1.card = 4 → S2.card = 4 →
      (∀ B1 ∈ C0, ∀ B2 ∈ C0, B1 ≠ B2 → Disjoint B1 B2) →
      (∀ X ⊆ S1, X.card ≤ (S2.filter fun y => ∃ x ∈ X, Disjoint x y).card) → False := by
    intro C0 S1 S2 hu hd hc1 hc2 hC0 hh
    obtain ⟨cls, hcov, hdisj⟩ := col_bipartite_of_hall hA hc1 hc2 hd hh
    let c5 : Fin 5 → Finset (Finset (Fin 13)) := fun i =>
      if hi : i.1 < 4 then cls ⟨i.1, hi⟩ else C0
    apply hno6
    refine col6_of_five_classes hA c5 ?_ ?_
    · intro B hB
      rcases Finset.mem_union.mp (hu.symm ▸ hB) with hB0 | hB12
      · exact ⟨⟨4, by decide⟩, by simp [c5, hB0]⟩
      · obtain ⟨j, hj⟩ := hcov B hB12
        exact ⟨⟨j.1, by omega⟩, by simp [c5, j.2, hj]⟩
    · intro i; dsimp only [c5]; split_ifs with hi
      · exact hdisj ⟨i.1, hi⟩
      · exact hC0
  have hkill_bip3 : ∀ (C0 C1 S1 S2 : Finset (Finset (Fin 13))),
      C0 ∪ C1 ∪ (S1 ∪ S2) = H0.erase A → Disjoint S1 S2 → S1.card = 3 → S2.card = 3 →
      (∀ B1 ∈ C0, ∀ B2 ∈ C0, B1 ≠ B2 → Disjoint B1 B2) →
      (∀ B1 ∈ C1, ∀ B2 ∈ C1, B1 ≠ B2 → Disjoint B1 B2) →
      (∀ X ⊆ S1, X.card ≤ (S2.filter fun y => ∃ x ∈ X, Disjoint x y).card) → False := by
    intro C0 C1 S1 S2 hu hd hc1 hc2 hC0 hC1 hh
    obtain ⟨cls, hcov, hdisj⟩ := col_bipartite_of_hall hA hc1 hc2 hd hh
    let c5 : Fin 5 → Finset (Finset (Fin 13)) := fun i =>
      if hi : i.1 < 3 then cls ⟨i.1, hi⟩ else if i.1 = 3 then C0 else C1
    apply hno6
    refine col6_of_five_classes hA c5 ?_ ?_
    · intro B hB
      rcases Finset.mem_union.mp (hu.symm ▸ hB) with h01 | h12
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · exact ⟨⟨3, by decide⟩, by simp [c5, h0]⟩
        · exact ⟨⟨4, by decide⟩, by simp [c5, h1]⟩
      · obtain ⟨j, hj⟩ := hcov B h12
        exact ⟨⟨j.1, by omega⟩, by simp [c5, j.2, hj]⟩
    · intro i; dsimp only [c5]; split_ifs with h1 h2
      · exact hdisj ⟨i.1, h1⟩
      · exact hC0
      · exact hC1
  -- The 5 partitions of 10 with 5 >= a >= b >= c >= 0:
  have h5parts :
      (M0.card = 5 ∧ M1.card = 5 ∧ M2.card = 0) ∨
      (M0.card = 5 ∧ M1.card = 4 ∧ M2.card = 1) ∨
      (M0.card = 5 ∧ M1.card = 3 ∧ M2.card = 2) ∨
      (M0.card = 4 ∧ M1.card = 4 ∧ M2.card = 2) ∨
      (M0.card = 4 ∧ M1.card = 3 ∧ M2.card = 3) := by omega
  rcases h5parts with ⟨hc0, hc1, hc2⟩ | ⟨hc0, hc1, hc2⟩ | ⟨hc0, hc1, hc2⟩ | ⟨hc0, hc1, hc2⟩ | ⟨hc0, hc1, hc2⟩
  · -- Case 1: (5, 5, 0) -> 5x5 Hall L0 <-> L1!
    exfalso
    have hM2e : M2 = ∅ := Finset.card_eq_zero.mp hc2
    have hL2e : L2 = ∅ := by simp [L2, hM2e]
    have hL0c : L0.card = 5 := by rw [Finset.card_image_of_injOn hinj0, hc0]
    have hL1c : L1.card = 5 := by rw [Finset.card_image_of_injOn hinj1, hc1]
    refine hkill_bip5 L0 L1 (by rw [hpart, hM2e, Finset.image_empty, Finset.union_empty]) hL01_disj hL0c hL1c fun X hX => ?_
    by_cases hX0 : X.card = 0
    · omega
    · by_cases hX3 : X.card ≤ 3
      · obtain ⟨B, hBX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
        obtain ⟨e, he0, rfl⟩ := Finset.mem_image.mp (hX hBX)
        have hge3 : 3 ≤ (M1.filter fun f => Disjoint f e).card := by
          have := card_disj_matching_ge hM1d (hM0_mem e he0).2.1; omega
        have hsub : (M1.filter fun f => Disjoint f e).image (insert a1) ⊆
            L1.filter fun y => ∃ x ∈ X, Disjoint x y := by
          intro y hy; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
          have hf' := Finset.mem_filter.mp hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hf'.1, insert a0 e, hBX,
            hdisj_ins01 e he0 f hf'.1 hf'.2.symm⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn (hinj1.mono (Finset.filter_subset _ M1))] at this
        omega
      · -- |X| >= 4: EVERY y in L1 is disjoint from >= 5 - 2 = 3 of L0, hence hits X!
        have hall : L1.filter (fun y => ∃ x ∈ X, Disjoint x y) = L1 := by
          ext y; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hy
          obtain ⟨f, hf1, rfl⟩ := Finset.mem_image.mp hy
          have hge3 : 3 ≤ (M0.filter fun e => Disjoint e f).card := by
            have := card_disj_matching_ge hM0d (hM1_mem f hf1).2.1; omega
          have hdisj_L0 : 3 ≤ (L0.filter fun x => Disjoint x (insert a1 f)).card := by
            have hsub : (M0.filter fun e => Disjoint e f).image (insert a0) ⊆
                L0.filter fun x => Disjoint x (insert a1 f) := by
              intro x hx; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
              have he' := Finset.mem_filter.mp he
              exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he'.1, hdisj_ins01 e he'.1 f hf1 he'.2⟩
            have := Finset.card_le_card hsub
            rw [Finset.card_image_of_injOn (hinj0.mono (Finset.filter_subset _ M0))] at this
            omega
          have hinter : (X ∩ L0.filter fun x => Disjoint x (insert a1 f)).Nonempty := by
            by_contra hemp
            have hd := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
            have hle := Finset.card_le_card (Finset.union_subset hX (Finset.filter_subset (fun x => Disjoint x (insert a1 f)) L0))
            rw [Finset.card_union_of_disjoint hd, hL0c] at hle; omega
          obtain ⟨x, hx⟩ := hinter
          exact ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2⟩
        rw [hall, hL1c]; have := Finset.card_le_card hX; omega
  · -- Case 2: (5, 4, 1) -> pair z in M2 with disjoint e0 in M0, then 4x4 Hall!
    exfalso
    obtain ⟨z, hMz⟩ := Finset.card_eq_one.mp hc2
    have hz2 : z ∈ M2 := by rw [hMz]; exact Finset.mem_singleton_self z
    have hge3 : 3 ≤ (M0.filter fun e => Disjoint e z).card := by
      have := card_disj_matching_ge hM0d (hM2_mem z hz2).2.1; omega
    obtain ⟨e0, he0f⟩ := Finset.card_pos.mp (by omega : 0 < (M0.filter fun e => Disjoint e z).card)
    have he0 : e0 ∈ M0 := (Finset.mem_filter.mp he0f).1
    have he0z : Disjoint e0 z := (Finset.mem_filter.mp he0f).2
    let C0 : Finset (Finset (Fin 13)) := {insert a0 e0, insert a2 z}
    let L0' := L0.erase (insert a0 e0)
    have hL0c : L0.card = 5 := by rw [Finset.card_image_of_injOn hinj0, hc0]
    have hL0'c : L0'.card = 4 := by rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ he0), hL0c]
    have hL1c : L1.card = 4 := by rw [Finset.card_image_of_injOn hinj1, hc1]
    have hu : C0 ∪ (L0' ∪ L1) = H0.erase A := by
      rw [hpart]; ext B; simp only [C0, L0', L0, L1, hMz, Finset.image_singleton,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro ((rfl | rfl) | (⟨_, h0⟩ | h1))
        · exact Or.inl (Or.inl (Finset.mem_image_of_mem _ he0))
        · exact Or.inr rfl
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr h1)
      · rintro ((h0 | h1) | rfl)
        · by_cases hB : B = insert a0 e0
          · exact Or.inl (Or.inl hB)
          · exact Or.inr (Or.inl ⟨hB, h0⟩)
        · exact Or.inr (Or.inr h1)
        · exact Or.inl (Or.inr rfl)
    refine hkill_bip4 C0 L0' L1 hu (hL01_disj.mono_left (Finset.erase_subset _ _)) hL0'c hL1c ?_ fun X hX => ?_
    · intro B1 h1 B2 h2 hne
      simp only [C0, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact (hne rfl).elim
      · exact hdisj_ins02 e0 he0 z hz2 he0z
      · exact (hdisj_ins02 e0 he0 z hz2 he0z).symm
      · exact (hne rfl).elim
    · by_cases hX0 : X.card = 0
      · omega
      · by_cases hX2 : X.card ≤ 2
        · obtain ⟨B, hBX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.erase_subset _ _ (hX hBX))
          have hge2 : 2 ≤ (M1.filter fun f => Disjoint f e).card := by
            have := card_disj_matching_ge hM1d (hM0_mem e he).2.1; omega
          have hsub : (M1.filter fun f => Disjoint f e).image (insert a1) ⊆
              L1.filter fun y => ∃ x ∈ X, Disjoint x y := by
            intro y hy; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
            have hf' := Finset.mem_filter.mp hf
            exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hf'.1, insert a0 e, hBX,
              hdisj_ins01 e he f hf'.1 hf'.2.symm⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_image_of_injOn (hinj1.mono (Finset.filter_subset _ M1))] at this
          omega
        · -- |X| >= 3: every y in L1 hits <= 2 of L0 (hence <= 2 of L0'), so is disjoint from >= 2 of L0' -> hits X!
          have hall : L1.filter (fun y => ∃ x ∈ X, Disjoint x y) = L1 := by
            ext y; simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hy
            obtain ⟨f, hf1, rfl⟩ := Finset.mem_image.mp hy
            have hge3 : 3 ≤ (M0.filter fun e => Disjoint e f).card := by
              have := card_disj_matching_ge hM0d (hM1_mem f hf1).2.1; omega
            have hge2 : 2 ≤ (L0'.filter fun x => Disjoint x (insert a1 f)).card := by
              have hsub : ((M0.filter fun e => Disjoint e f).erase e0).image (insert a0) ⊆
                  L0'.filter fun x => Disjoint x (insert a1 f) := by
                intro x hx; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
                have hee := Finset.mem_erase.mp he
                have hef := Finset.mem_filter.mp hee.2
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_erase.mpr ⟨fun h => hee.1 (hinj0 hef.1 he0 h), Finset.mem_image_of_mem _ hef.1⟩,
                   hdisj_ins01 e hef.1 f hf1 hef.2⟩
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_image_of_injOn (hinj0.mono ((Finset.erase_subset _ _).trans (Finset.filter_subset _ M0)))] at h1
              have h2 : (M0.filter fun e => Disjoint e f).card - 1 ≤ ((M0.filter fun e => Disjoint e f).erase e0).card :=
                Finset.pred_card_le_card_erase
              omega
            have hinter : (X ∩ L0'.filter fun x => Disjoint x (insert a1 f)).Nonempty := by
              by_contra hemp
              have hd := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
              have hle := Finset.card_le_card (Finset.union_subset hX (Finset.filter_subset (fun x => Disjoint x (insert a1 f)) L0'))
              rw [Finset.card_union_of_disjoint hd, hL0'c] at hle; omega
            obtain ⟨x, hx⟩ := hinter
            exact ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2⟩
          rw [hall, hL1c]; have := Finset.card_le_card hX; omega
  · -- Case 3: (5, 3, 2) -> 5x5 Hall (L1 U L2) <-> L0! Failure at |X|=4 forces K_4 -> K_7!
    have hL0c : L0.card = 5 := by rw [Finset.card_image_of_injOn hinj0, hc0]
    have hL1c : L1.card = 3 := by rw [Finset.card_image_of_injOn hinj1, hc1]
    have hL2c : L2.card = 2 := by rw [Finset.card_image_of_injOn hinj2, hc2]
    let R := L1 ∪ L2
    have hRc : R.card = 5 := by rw [Finset.card_union_of_disjoint hL12_disj, hL1c, hL2c]
    have hRL0_disj : Disjoint R L0 := Finset.disjoint_union_left.mpr ⟨hL01_disj.symm, hL02_disj.symm⟩
    by_cases hh : ∀ X ⊆ R, X.card ≤ (L0.filter fun y => ∃ x ∈ X, Disjoint x y).card
    · exfalso
      have hu : R ∪ L0 = H0.erase A := by rw [hpart]; ext B; simp only [R, L0, L1, L2, Finset.mem_union]; tauto
      exact hkill_bip5 R L0 hu hRL0_disj hRc hL0c hh
    · push Not at hh
      obtain ⟨X, hXR, hXfail⟩ := hh
      -- Every x in R is disjoint from >= 5 - 2 = 3 of L0!
      have hdegR : ∀ x ∈ R, 3 ≤ (L0.filter fun y => Disjoint x y).card := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · obtain ⟨f, hf1, rfl⟩ := Finset.mem_image.mp hx1
          have hge3 : 3 ≤ (M0.filter fun e => Disjoint e f).card := by
            have := card_disj_matching_ge hM0d (hM1_mem f hf1).2.1; omega
          have hsub : (M0.filter fun e => Disjoint e f).image (insert a0) ⊆
              L0.filter fun y => Disjoint (insert a1 f) y := by
            intro y hy; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
            have he' := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he'.1, (hdisj_ins01 e he'.1 f hf1 he'.2).symm⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_image_of_injOn (hinj0.mono (Finset.filter_subset _ M0))] at this; omega
        · obtain ⟨f, hf2, rfl⟩ := Finset.mem_image.mp hx2
          have hge3 : 3 ≤ (M0.filter fun e => Disjoint e f).card := by
            have := card_disj_matching_ge hM0d (hM2_mem f hf2).2.1; omega
          have hsub : (M0.filter fun e => Disjoint e f).image (insert a0) ⊆
              L0.filter fun y => Disjoint (insert a2 f) y := by
            intro y hy; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
            have he' := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he'.1, (hdisj_ins02 e he'.1 f hf2 he'.2).symm⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_image_of_injOn (hinj0.mono (Finset.filter_subset _ M0))] at this; omega
      have hX_ge4 : 4 ≤ X.card := by
        by_contra hle3
        by_cases hX0 : X.card = 0
        · omega
        · obtain ⟨x, hxX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
          have hsub : L0.filter (fun y => Disjoint x y) ⊆ L0.filter fun y => ∃ x' ∈ X, Disjoint x' y :=
            fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, x, hxX, (Finset.mem_filter.mp hy).2⟩
          have := (hdegR x (hXR hxX)).trans (Finset.card_le_card hsub); omega
      -- Let Bad = L0 \ N(X) = blocks in L0 intersecting ALL blocks of X!
      let Bad := L0.filter fun y => ∀ x ∈ X, (x ∩ y).Nonempty
      have hBad_card : 2 ≤ Bad.card := by
        have hcomp : (L0.filter fun y => ∃ x ∈ X, Disjoint x y).card + Bad.card = L0.card := by
          have heq : Bad = L0.filter fun y => ¬ (∃ x ∈ X, Disjoint x y) := by
            ext y; simp only [Bad, Finset.mem_filter, not_exists, Finset.disjoint_iff_inter_eq_empty,
              Finset.not_nonempty_iff_eq_empty]; push Not; simp [Finset.nonempty_iff_ne_empty]
          rw [heq]; exact Finset.card_filter_add_card_filter_not _
        have hN_le3 : (L0.filter fun y => ∃ x ∈ X, Disjoint x y).card ≤ 3 := by
          -- If |X| = 5, could |N| <= 4? Then some y in L0 hits ALL 3 of L1 (impossible, y hits <= 2 of M1!).
          by_cases hX5 : X.card = 5
          · have hXeq : X = R := Finset.eq_of_subset_of_card_le hXR (by omega)
            have hBad0 : Bad.card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro y hy
              have hy' := Finset.mem_filter.mp hy
              obtain ⟨e, he0, rfl⟩ := Finset.mem_image.mp hy'.1
              have hall1 : M1.filter (fun f => (f ∩ e).Nonempty) = M1 := by
                ext f; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hf1
                have hmeet := hy'.2 (insert a1 f) (hXeq.symm ▸ Finset.mem_union_left L2 (Finset.mem_image_of_mem _ hf1))
                obtain ⟨z, hz⟩ := hmeet
                have hz1 := (Finset.mem_inter.mp hz).1; have hz0 := (Finset.mem_inter.mp hz).2
                rcases Finset.mem_insert.mp hz1 with rfl | hzf
                · exact ((hM0_mem e he0).2.2.2.1 ((Finset.mem_insert.mp hz0).resolve_left ha01.symm)).elim
                · rcases Finset.mem_insert.mp hz0 with rfl | hze
                  · exact ((hM1_mem f hf1).2.2.1 hzf).elim
                  · exact ⟨z, Finset.mem_inter.mpr ⟨hzf, hze⟩⟩
              have := card_inter_matching_le_two hM1d (hM0_mem e he0).2.1
              rw [hall1, hc1] at this; omega
            omega
          · have hXle5 : X.card ≤ 5 := hRc ▸ Finset.card_le_card hXR
            omega
        omega
      -- Pick 2 distinct blocks in Bad -> x1 != x2 in M0 hitting ALL of X!
      obtain ⟨B1, hB1, B2, hB2, hB12⟩ := Finset.one_lt_card.mp (by omega : 1 < Bad.card)
      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB1).1
      obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB2).1
      have hx12 : x1 ≠ x2 := fun h => hB12 (by rw [h])
      -- X splits into X1 = X ∩ L1 (card <= 2 since x1 hits all of X1!) and X2 = X ∩ L2 (card <= 2)!
      let X1 := X ∩ L1; let X2 := X ∩ L2
      have hX_eq : X1 ∪ X2 = X := by
        ext z; simp only [X1, X2, Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hz; rcases Finset.mem_union.mp (hXR hz) with h1 | h2
          · exact Or.inl ⟨hz, h1⟩
          · exact Or.inr ⟨hz, h2⟩
      have hX12_disj : Disjoint X1 X2 := hL12_disj.mono Finset.inter_subset_right Finset.inter_subset_right
      have hX1_le2 : X1.card ≤ 2 := by
        have hsub : X1 ⊆ (M1.filter fun f => (f ∩ x1).Nonempty).image (insert a1) := by
          intro B hB
          obtain ⟨f, hf1, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hB).2
          refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hf1, ?_⟩)
          obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hB1).2 (insert a1 f) (Finset.mem_inter.mp hB).1
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).1 with rfl | hzf
          · exact ((hM0_mem x1 hx1).2.2.2.1 ((Finset.mem_insert.mp (Finset.mem_inter.mp hz).2).resolve_left ha01.symm)).elim
          · rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).2 with rfl | hzx
            · exact ((hM1_mem f hf1).2.2.1 hzf).elim
            · exact ⟨z, Finset.mem_inter.mpr ⟨hzf, hzx⟩⟩
        exact (Finset.card_le_card hsub).trans
          (Finset.card_image_le.trans (card_inter_matching_le_two hM1d (hM0_mem x1 hx1).2.1))
      have hX2_le2 : X2.card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
      have hXsum : X1.card + X2.card = X.card := by rw [← Finset.card_union_of_disjoint hX12_disj, hX_eq]
      have hX1c : X1.card = 2 := by omega
      have hX2c : X2.card = 2 := by omega
      obtain ⟨U1, hU1, U2, hU2, hU12⟩ := Finset.one_lt_card.mp (by omega : 1 < X1.card)
      obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hU1).2
      obtain ⟨u2, hu2, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hU2).2
      have hu12 : u1 ≠ u2 := fun h => hU12 (by rw [h])
      obtain ⟨V1, hV1, V2, hV2, hV12⟩ := Finset.one_lt_card.mp (by omega : 1 < X2.card)
      obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hV1).2
      obtain ⟨v2, hv2, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hV2).2
      have hv12 : v1 ≠ v2 := fun h => hV12 (by rw [h])
      have strip01 : ∀ {e f}, e ∈ M0 → f ∈ M1 → (insert a1 f ∩ insert a0 e).Nonempty → (e ∩ f).Nonempty := by
        intro e f he hf ⟨z, hz⟩
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).1 with rfl | hzf
        · exact ((hM0_mem e he).2.2.2.1 ((Finset.mem_insert.mp (Finset.mem_inter.mp hz).2).resolve_left ha01.symm)).elim
        · rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).2 with rfl | hze
          · exact ((hM1_mem f hf).2.2.1 hzf).elim
          · exact ⟨z, Finset.mem_inter.mpr ⟨hze, hzf⟩⟩
      have strip02 : ∀ {e f}, e ∈ M0 → f ∈ M2 → (insert a2 f ∩ insert a0 e).Nonempty → (e ∩ f).Nonempty := by
        intro e f he hf ⟨z, hz⟩
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).1 with rfl | hzf
        · exact ((hM0_mem e he).2.2.2.2 ((Finset.mem_insert.mp (Finset.mem_inter.mp hz).2).resolve_left ha02.symm)).elim
        · rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).2 with rfl | hze
          · exact ((hM2_mem f hf).2.2.1 hzf).elim
          · exact ⟨z, Finset.mem_inter.mpr ⟨hze, hzf⟩⟩
      have hW1 : x1 ∪ x2 = u1 ∪ u2 := union_eq_of_hit_both
        (hM0_mem x1 hx1).2.1 (hM0_mem x2 hx2).2.1 (hM0d x1 hx1 x2 hx2 hx12)
        (hM1_mem u1 hu1).2.1 (hM1_mem u2 hu2).2.1 (hM1d u1 hu1 u2 hu2 hu12)
        (strip01 hx1 hu1 ((Finset.mem_filter.mp hB1).2 _ (Finset.mem_inter.mp hU1).1))
        (strip01 hx1 hu2 ((Finset.mem_filter.mp hB1).2 _ (Finset.mem_inter.mp hU2).1))
        (strip01 hx2 hu1 ((Finset.mem_filter.mp hB2).2 _ (Finset.mem_inter.mp hU1).1))
        (strip01 hx2 hu2 ((Finset.mem_filter.mp hB2).2 _ (Finset.mem_inter.mp hU2).1))
      have hW2 : x1 ∪ x2 = v1 ∪ v2 := union_eq_of_hit_both
        (hM0_mem x1 hx1).2.1 (hM0_mem x2 hx2).2.1 (hM0d x1 hx1 x2 hx2 hx12)
        (hM2_mem v1 hv1).2.1 (hM2_mem v2 hv2).2.1 (hM2d v1 hv1 v2 hv2 hv12)
        (strip02 hx1 hv1 ((Finset.mem_filter.mp hB1).2 _ (Finset.mem_inter.mp hV1).1))
        (strip02 hx1 hv2 ((Finset.mem_filter.mp hB1).2 _ (Finset.mem_inter.mp hV2).1))
        (strip02 hx2 hv1 ((Finset.mem_filter.mp hB2).2 _ (Finset.mem_inter.mp hV1).1))
        (strip02 hx2 hv2 ((Finset.mem_filter.mp hB2).2 _ (Finset.mem_inter.mp hV2).1))
      exact exists_K7_of_K4 ha01 ha02 ha12 hA hM0_mem hM1_mem hM2_mem hM01 hM02 hM12
        hx1 hx2 hx12 (hM0d x1 hx1 x2 hx2 hx12) hu1 hu2 hu12 (hM1d u1 hu1 u2 hu2 hu12)
        hv1 hv2 hv12 (hM2d v1 hv1 v2 hv2 hv12) hW1 hW2
  · -- Case 4: (4, 4, 2) -> pick e0 in M0 disj z1, e1 in M1 disj z2 breaking all C4s in M0 U M1!
    obtain ⟨z1, hz1_mem, z2, hz2_mem, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < M2.card)
    have hM2eq : M2 = {z1, z2} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hz1_mem, Finset.singleton_subset_iff.mpr hz2_mem⟩)
        (by rw [Finset.card_pair hz12, hc2])).symm
    -- Helper: given e0 in M0 disj z_a and e1 in M1 disj z_b (with {z_a, z_b} = {z1, z2}),
    -- if M0\e0 and M1\e1 have NO C4, then 3x3 Hall kills it!
    have h3x3 : ∀ {e0 e1 za zb : Finset (Fin 13)},
        e0 ∈ M0 → e1 ∈ M1 → ({za, zb} : Finset (Finset (Fin 13))) = M2 →
        Disjoint e0 za → Disjoint e1 zb →
        (¬ ∃ x1 ∈ M0.erase e0, ∃ x2 ∈ M0.erase e0, ∃ y1 ∈ M1.erase e1, ∃ y2 ∈ M1.erase e1,
          x1 ≠ x2 ∧ y1 ≠ y2 ∧ x1 ∪ x2 = y1 ∪ y2) → False := by
      intro e0 e1 za zb he0 he1 hzab hd0 hd1 hnoC4
      have hza2 : za ∈ M2 := hzab ▸ Finset.mem_insert_self _ _
      have hzb2 : zb ∈ M2 := hzab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      let C0 : Finset (Finset (Fin 13)) := {insert a0 e0, insert a2 za}
      let C1 : Finset (Finset (Fin 13)) := {insert a1 e1, insert a2 zb}
      let M0' := M0.erase e0; let M1' := M1.erase e1
      let L0' := M0'.image (insert a0); let L1' := M1'.image (insert a1)
      have hM0'c : M0'.card = 3 := by rw [Finset.card_erase_of_mem he0, hc0]
      have hM1'c : M1'.card = 3 := by rw [Finset.card_erase_of_mem he1, hc1]
      have hL0'c : L0'.card = 3 := by rw [Finset.card_image_of_injOn (hinj0.mono (Finset.erase_subset _ _)), hM0'c]
      have hL1'c : L1'.card = 3 := by rw [Finset.card_image_of_injOn (hinj1.mono (Finset.erase_subset _ _)), hM1'c]
      have hu : C0 ∪ C1 ∪ (L0' ∪ L1') = H0.erase A := by
        rw [hpart]; ext B; simp only [C0, C1, L0', L1', M0', M1', ← hzab,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro (((rfl | rfl) | (rfl | rfl)) | (⟨e, ⟨_, he⟩, rfl⟩ | ⟨f, ⟨_, hf⟩, rfl⟩))
          · exact Or.inl (Or.inl ⟨e0, he0, rfl⟩)
          · exact Or.inr ⟨za, Or.inl rfl, rfl⟩
          · exact Or.inl (Or.inr ⟨e1, he1, rfl⟩)
          · exact Or.inr ⟨zb, Or.inr rfl, rfl⟩
          · exact Or.inl (Or.inl ⟨e, he, rfl⟩)
          · exact Or.inl (Or.inr ⟨f, hf, rfl⟩)
        · rintro ((⟨e, he, rfl⟩ | ⟨f, hf, rfl⟩) | ⟨z, hz, rfl⟩)
          · by_cases h : e = e0
            · exact Or.inl (Or.inl (Or.inl (by rw [h])))
            · exact Or.inr (Or.inl ⟨e, ⟨h, he⟩, rfl⟩)
          · by_cases h : f = e1
            · exact Or.inl (Or.inr (Or.inl (by rw [h])))
            · exact Or.inr (Or.inr ⟨f, ⟨h, hf⟩, rfl⟩)
          · rcases hz with rfl | rfl
            · exact Or.inl (Or.inl (Or.inr rfl))
            · exact Or.inl (Or.inr (Or.inr rfl))
      have hdL' : Disjoint L0' L1' :=
        hL01_disj.mono (Finset.image_subset_image (Finset.erase_subset _ _))
                       (Finset.image_subset_image (Finset.erase_subset _ _))
      refine hkill_bip3 C0 C1 L0' L1' hu hdL' hL0'c hL1'c ?_ ?_ fun X hX => ?_
      · intro B1 h1 B2 h2 hne
        simp only [C0, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact (hne rfl).elim
        · exact hdisj_ins02 e0 he0 za hza2 hd0
        · exact (hdisj_ins02 e0 he0 za hza2 hd0).symm
        · exact (hne rfl).elim
      · intro B1 h1 B2 h2 hne
        simp only [C1, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact (hne rfl).elim
        · exact hdisj_ins12 e1 he1 zb hzb2 hd1
        · exact (hdisj_ins12 e1 he1 zb hzb2 hd1).symm
        · exact (hne rfl).elim
      · -- 3x3 Hall on L0' vs L1': deg >= 1 on both sides, so only |X| = 2 can fail -> C4!
        by_cases hX0 : X.card = 0
        · omega
        · by_cases hX1 : X.card = 1
          · obtain ⟨B, hBX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
            obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp (hX hBX)
            have he0' : e ∈ M0 := (Finset.mem_erase.mp he').2
            have hge1 : 1 ≤ (M1'.filter fun f => Disjoint f e).card := by
              have h1 := card_disj_matching_ge (M := M1') (fun x hx y hy hne => hM1d x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 hne) (hM0_mem e he0').2.1
              omega
            obtain ⟨f, hf⟩ := Finset.card_pos.mp hge1
            have hf' := Finset.mem_filter.mp hf
            have hpos : 0 < (L1'.filter fun y => ∃ x ∈ X, Disjoint x y).card :=
              Finset.card_pos.mpr ⟨insert a1 f, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hf'.1,
                insert a0 e, hBX, hdisj_ins01 e he0' f (Finset.mem_erase.mp hf'.1).2 hf'.2.symm⟩⟩
            omega
          · by_cases hX3 : X.card = 3
            · have hXeq : X = L0' := Finset.eq_of_subset_of_card_le hX (by omega)
              have hall : L1'.filter (fun y => ∃ x ∈ X, Disjoint x y) = L1' := by
                ext y; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hy
                obtain ⟨f, hf', rfl⟩ := Finset.mem_image.mp hy
                have hf1' : f ∈ M1 := (Finset.mem_erase.mp hf').2
                have hge1 : 1 ≤ (M0'.filter fun e => Disjoint e f).card := by
                  have h1 := card_disj_matching_ge (M := M0') (fun x hx y hy hne => hM0d x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 hne) (hM1_mem f hf1').2.1
                  omega
                obtain ⟨e, he⟩ := Finset.card_pos.mp hge1
                have he' := Finset.mem_filter.mp he
                exact ⟨insert a0 e, hXeq.symm ▸ Finset.mem_image_of_mem _ he'.1,
                  hdisj_ins01 e (Finset.mem_erase.mp he'.1).2 f hf1' he'.2⟩
              rw [hall, hL1'c]; omega
            · -- |X| = 2: if |N(X)| <= 1, then >= 2 edges of M1' hit BOTH edges of X -> C4!
              have hX2 : X.card = 2 := by have := Finset.card_le_card hX; omega
              by_contra hlt
              let Bad1 := L1'.filter fun y => ∀ x ∈ X, (x ∩ y).Nonempty
              have hBad1_ge2 : 2 ≤ Bad1.card := by
                have hcomp : (L1'.filter fun y => ∃ x ∈ X, Disjoint x y).card + Bad1.card = L1'.card := by
                  have heq : Bad1 = L1'.filter fun y => ¬ (∃ x ∈ X, Disjoint x y) := by
                    ext y; simp only [Bad1, Finset.mem_filter, not_exists, Finset.disjoint_iff_inter_eq_empty,
                      Finset.not_nonempty_iff_eq_empty]; push Not; simp [Finset.nonempty_iff_ne_empty]
                  rw [heq]; exact Finset.card_filter_add_card_filter_not _
                omega
              obtain ⟨X1, hX1m, X2, hX2m, hX12⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
              obtain ⟨x1, hx1', rfl⟩ := Finset.mem_image.mp (hX hX1m)
              obtain ⟨x2, hx2', rfl⟩ := Finset.mem_image.mp (hX hX2m)
              have hx12 : x1 ≠ x2 := fun h => hX12 (by rw [h])
              obtain ⟨Y1, hY1m, Y2, hY2m, hY12⟩ := Finset.one_lt_card.mp (by omega : 1 < Bad1.card)
              obtain ⟨y1, hy1', rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hY1m).1
              obtain ⟨y2, hy2', rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hY2m).1
              have hy12 : y1 ≠ y2 := fun h => hY12 (by rw [h])
              have strip : ∀ {e f}, e ∈ M0 → f ∈ M1 → (insert a0 e ∩ insert a1 f).Nonempty → (e ∩ f).Nonempty := by
                intro e f he hf ⟨v, hv⟩
                rcases Finset.mem_insert.mp (Finset.mem_inter.mp hv).1 with rfl | hve
                · exact ((hM1_mem f hf).2.2.1 ((Finset.mem_insert.mp (Finset.mem_inter.mp hv).2).resolve_left ha01)).elim
                · rcases Finset.mem_insert.mp (Finset.mem_inter.mp hv).2 with rfl | hvf
                  · exact ((hM0_mem e he).2.2.2.1 hve).elim
                  · exact ⟨v, Finset.mem_inter.mpr ⟨hve, hvf⟩⟩
              have hx1m := (Finset.mem_erase.mp hx1').2; have hx2m := (Finset.mem_erase.mp hx2').2
              have hy1m := (Finset.mem_erase.mp hy1').2; have hy2m := (Finset.mem_erase.mp hy2').2
              have hW := union_eq_of_hit_both
                (hM0_mem x1 hx1m).2.1 (hM0_mem x2 hx2m).2.1 (hM0d x1 hx1m x2 hx2m hx12)
                (hM1_mem y1 hy1m).2.1 (hM1_mem y2 hy2m).2.1 (hM1d y1 hy1m y2 hy2m hy12)
                (strip hx1m hy1m ((Finset.mem_filter.mp hY1m).2 _ hX1m))
                (strip hx1m hy2m ((Finset.mem_filter.mp hY2m).2 _ hX1m))
                (strip hx2m hy1m ((Finset.mem_filter.mp hY1m).2 _ hX2m))
                (strip hx2m hy2m ((Finset.mem_filter.mp hY2m).2 _ hX2m))
              exact hnoC4 ⟨x1, hx1', x2, hx2', y1, hy1', y2, hy2', hx12, hy12, hW⟩
    -- Helper: if e in M2 is NOT a subset of W = x1 ∪ x2 (where x1, x2 are disjoint 2-sets),
    -- then e is disjoint from either x1 or x2!
    have hdisj_or_sub : ∀ {e x1 x2 : Finset (Fin 13)}, e.card = 2 → Disjoint x1 x2 →
        ¬ e ⊆ x1 ∪ x2 → Disjoint x1 e ∨ Disjoint x2 e := by
      intro e x1 x2 he2 hxd hnsub
      by_contra hno; push Not at hno
      obtain ⟨h1, h2⟩ := hno
      have h1ne : (x1 ∩ e).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => h1 (Finset.disjoint_iff_inter_eq_empty.mpr h))
      have h2ne : (x2 ∩ e).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => h2 (Finset.disjoint_iff_inter_eq_empty.mpr h))
      obtain ⟨u, hu⟩ := h1ne; obtain ⟨v, hv⟩ := h2ne
      have huv : u ≠ v := fun h => Finset.disjoint_left.mp hxd (Finset.mem_inter.mp hu).1 (h ▸ (Finset.mem_inter.mp hv).1)
      have heq : ({u, v} : Finset (Fin 13)) = e := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨(Finset.mem_inter.mp hu).2, Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hv).2⟩)
        (by rw [Finset.card_pair huv, he2])
      apply hnsub; rw [← heq]
      exact Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hu).1,
         Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (Finset.mem_inter.mp hv).1)⟩
    -- Any e in M0 disj z_a and e1 in M1 disj z_b exist (since 4 - 2 = 2 >= 1).
    have hex0 : ∀ z ∈ M2, ∃ e ∈ M0, Disjoint e z := fun z hz => by
      have h1 := card_disj_matching_ge hM0d (hM2_mem z hz).2.1
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (M0.filter fun x => Disjoint x z).card)
      exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
    have hex1 : ∀ z ∈ M2, ∃ e ∈ M1, Disjoint e z := fun z hz => by
      have h1 := card_disj_matching_ge hM1d (hM2_mem z hz).2.1
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (M1.filter fun x => Disjoint x z).card)
      exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
    -- Now case split on C4s in M0 U M1!
    by_cases hC4_1 : ∃ x1 ∈ M0, ∃ x2 ∈ M0, ∃ y1 ∈ M1, ∃ y2 ∈ M1, x1 ≠ x2 ∧ y1 ≠ y2 ∧ x1 ∪ x2 = y1 ∪ y2
    · rcases hC4_1 with ⟨x1, hx1, x2, hx2, y1, hy1, y2, hy2, hx12, hy12, hW⟩
      -- Check if the complementary 2 edges of M0 and M1 ALSO form a C4!
      let M0rem := (M0.erase x1).erase x2; let M1rem := (M1.erase y1).erase y2
      have hM0rem_c : M0rem.card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx12.symm, hx2⟩), Finset.card_erase_of_mem hx1, hc0]
      have hM1rem_c : M1rem.card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy12.symm, hy2⟩), Finset.card_erase_of_mem hy1, hc1]
      obtain ⟨x3, hx3r, x4, hx4r, hx34⟩ := Finset.one_lt_card.mp (by omega : 1 < M0rem.card)
      obtain ⟨y3, hy3r, y4, hy4r, hy34⟩ := Finset.one_lt_card.mp (by omega : 1 < M1rem.card)
      have hx3 : x3 ∈ M0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx3r).2).2
      have hx4 : x4 ∈ M0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx4r).2).2
      have hy3 : y3 ∈ M1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy3r).2).2
      have hy4 : y4 ∈ M1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy4r).2).2
      have hM0_eq : M0 = {x1, x2, x3, x4} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;> assumption
        · have hx31 : x3 ≠ x1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx3r).2).1
          have hx32 : x3 ≠ x2 := (Finset.mem_erase.mp hx3r).1
          have hx41 : x4 ≠ x1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx4r).2).1
          have hx42 : x4 ≠ x2 := (Finset.mem_erase.mp hx4r).1
          rw [Finset.card_insert_of_notMem (by simp [hx12, hx31.symm, hx41.symm]),
            Finset.card_insert_of_notMem (by simp [hx32.symm, hx42.symm]),
            Finset.card_pair hx34, hc0]
      have hM1_eq : M1 = {y1, y2, y3, y4} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;> assumption
        · have hy31 : y3 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy3r).2).1
          have hy32 : y3 ≠ y2 := (Finset.mem_erase.mp hy3r).1
          have hy41 : y4 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy4r).2).1
          have hy42 : y4 ≠ y2 := (Finset.mem_erase.mp hy4r).1
          rw [Finset.card_insert_of_notMem (by simp [hy12, hy31.symm, hy41.symm]),
            Finset.card_insert_of_notMem (by simp [hy32.symm, hy42.symm]),
            Finset.card_pair hy34, hc1]
      -- Note: any C4 in M0 U M1 must use EITHER {x1,x2} and {y1,y2}, OR {x3,x4} and {y3,y4}!
      -- (Because x1, x2 lie inside W = y1 U y2 while y3, y4 are disjoint from W!)
      have hC4_only : ∀ a ∈ M0, ∀ b ∈ M0, ∀ c ∈ M1, ∀ d ∈ M1,
          a ≠ b → c ≠ d → a ∪ b = c ∪ d →
          ({a, b} : Finset (Finset (Fin 13))) = {x1, x2} ∨
          ({a, b} : Finset (Finset (Fin 13))) = {x3, x4} ∧ ({c, d} : Finset (Finset (Fin 13))) = {y3, y4} := by
        intro a ha b hb c hc d hd hab hcd heq
        have hdisj_x12 : ∀ e ∈ ({x3, x4} : Finset (Finset (Fin 13))), Disjoint e (x1 ∪ x2) := by
          intro e he; rw [Finset.disjoint_union_right]
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with h | h <;> rw [h]
          · exact ⟨hM0d x3 hx3 x1 hx1 (Finset.mem_erase.mp (Finset.mem_erase.mp hx3r).2).1,
                   hM0d x3 hx3 x2 hx2 (Finset.mem_erase.mp hx3r).1⟩
          · exact ⟨hM0d x4 hx4 x1 hx1 (Finset.mem_erase.mp (Finset.mem_erase.mp hx4r).2).1,
                   hM0d x4 hx4 x2 hx2 (Finset.mem_erase.mp hx4r).1⟩
        have hdisj_y12 : ∀ e ∈ ({y3, y4} : Finset (Finset (Fin 13))), Disjoint e (x1 ∪ x2) := by
          intro e he; rw [hW, Finset.disjoint_union_right]
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with h | h <;> rw [h]
          · exact ⟨hM1d y3 hy3 y1 hy1 (Finset.mem_erase.mp (Finset.mem_erase.mp hy3r).2).1,
                   hM1d y3 hy3 y2 hy2 (Finset.mem_erase.mp hy3r).1⟩
          · exact ⟨hM1d y4 hy4 y1 hy1 (Finset.mem_erase.mp (Finset.mem_erase.mp hy4r).2).1,
                   hM1d y4 hy4 y2 hy2 (Finset.mem_erase.mp hy4r).1⟩
        have hx_in : ∀ e ∈ ({x1, x2} : Finset (Finset (Fin 13))), e ⊆ x1 ∪ x2 := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.subset_union_left
          · exact Finset.subset_union_right
        have hy_in : ∀ e ∈ ({y1, y2} : Finset (Finset (Fin 13))), e ⊆ x1 ∪ x2 := by
          intro e he; rw [hW]; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.subset_union_left
          · exact Finset.subset_union_right
        -- Count |((a ∪ b) ∩ (x1 ∪ x2))| = |((c ∪ d) ∩ (x1 ∪ x2))|!
        -- Wait: each of a,b is either subset of W (adds 2) or disjoint from W (adds 0);
        -- can't have 1 inside W and 1 outside W because then c, d also has 1 inside W (2 pts) and 1 outside W,
        -- forcing the inside edge of M0 = inside edge of M1 (contradicting M0 cap M1 = empty)!
        have ha4 : a ∈ ({x1, x2} : Finset (Finset (Fin 13))) ∨ a ∈ ({x3, x4} : Finset (Finset (Fin 13))) := by
          rw [hM0_eq] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl <;> simp
        have hb4 : b ∈ ({x1, x2} : Finset (Finset (Fin 13))) ∨ b ∈ ({x3, x4} : Finset (Finset (Fin 13))) := by
          rw [hM0_eq] at hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb ⊢; rcases hb with rfl | rfl | rfl | rfl <;> simp
        have hc4 : c ∈ ({y1, y2} : Finset (Finset (Fin 13))) ∨ c ∈ ({y3, y4} : Finset (Finset (Fin 13))) := by
          rw [hM1_eq] at hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢; rcases hc with rfl | rfl | rfl | rfl <;> simp
        have hd4 : d ∈ ({y1, y2} : Finset (Finset (Fin 13))) ∨ d ∈ ({y3, y4} : Finset (Finset (Fin 13))) := by
          rw [hM1_eq] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢; rcases hd with rfl | rfl | rfl | rfl <;> simp
        have hno_mix : ∀ {e0 e1 : Finset (Fin 13)}, e0 ∈ M0 → e1 ∈ M1 →
            e0 = e1 → False := fun h0 h1 h => Finset.disjoint_left.mp hM01 h0 (h ▸ h1)
        rcases ha4 with ha12 | ha34 <;> rcases hb4 with hb12 | hb34
        · left
          exact Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨ha12, Finset.singleton_subset_iff.mpr hb12⟩)
            (by rw [Finset.card_pair hx12, Finset.card_pair hab])
        · exfalso
          have h1 : (a ∪ b) ∩ (x1 ∪ x2) = a := by
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (hx_in a ha12),
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj_x12 b hb34), Finset.union_empty]
          rw [heq] at h1
          rcases hc4 with hc12 | hc34 <;> rcases hd4 with hd12 | hd34
          · have h2 : (c ∪ d) ∩ (x1 ∪ x2) = c ∪ d := Finset.inter_eq_left.mpr (Finset.union_subset (hy_in c hc12) (hy_in d hd12))
            rw [h2] at h1; have := congrArg Finset.card h1
            rw [Finset.card_union_of_disjoint (hM1d c hc d hd hcd), (hM1_mem c hc).2.1, (hM1_mem d hd).2.1, (hM0_mem a ha).2.1] at this; omega
          · have h2 : (c ∪ d) ∩ (x1 ∪ x2) = c := by
              rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (hy_in c hc12),
                Finset.disjoint_iff_inter_eq_empty.mp (hdisj_y12 d hd34), Finset.union_empty]
            rw [h2] at h1; exact hno_mix ha hc h1.symm
          · have h2 : (c ∪ d) ∩ (x1 ∪ x2) = d := by
              rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (hy_in d hd12),
                Finset.disjoint_iff_inter_eq_empty.mp (hdisj_y12 c hc34), Finset.empty_union]
            rw [h2] at h1; exact hno_mix ha hd h1.symm
          · have h2 : (c ∪ d) ∩ (x1 ∪ x2) = ∅ := by
              rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp (hdisj_y12 c hc34),
                Finset.disjoint_iff_inter_eq_empty.mp (hdisj_y12 d hd34), Finset.empty_union]
            rw [h2] at h1; have := (hM0_mem a ha).2.1; rw [← h1] at this; simp at this
        · exfalso
          have h1 : (a ∪ b) ∩ (x1 ∪ x2) = b := by
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (hx_in b hb12),
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj_x12 a ha34), Finset.empty_union]
          rw [heq] at h1
          rcases hc4 with hc12 | hc34 <;> rcases hd4 with hd12 | hd34
          · have h2 : (c ∪ d) ∩ (x1 ∪ x2) = c ∪ d := Finset.inter_eq_left.mpr (Finset.union_subset (hy_in c hc12) (hy_in d hd12))
            rw [h2] at h1; have := congrArg Finset.card h1
            rw [Finset.card_union_of_disjoint (hM1d c hc d hd hcd), (hM1_mem c hc).2.1, (hM1_mem d hd).2.1, (hM0_mem b hb).2.1] at this; omega
          · have h2 : (c ∪ d) ∩ (x1 ∪ x2) = c := by
              rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (hy_in c hc12),
                Finset.disjoint_iff_inter_eq_empty.mp (hdisj_y12 d hd34), Finset.union_empty]
            rw [h2] at h1; exact hno_mix hb hc h1.symm
          · have h2 : (c ∪ d) ∩ (x1 ∪ x2) = d := by
              rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (hy_in d hd12),
                Finset.disjoint_iff_inter_eq_empty.mp (hdisj_y12 c hc34), Finset.empty_union]
            rw [h2] at h1; exact hno_mix hb hd h1.symm
          · have h2 : (c ∪ d) ∩ (x1 ∪ x2) = ∅ := by
              rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp (hdisj_y12 c hc34),
                Finset.disjoint_iff_inter_eq_empty.mp (hdisj_y12 d hd34), Finset.empty_union]
            rw [h2] at h1; have := (hM0_mem b hb).2.1; rw [← h1] at this; simp at this
        · right
          have h1 : (a ∪ b) ∩ (x1 ∪ x2) = ∅ := by
            rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp (hdisj_x12 a ha34),
              Finset.disjoint_iff_inter_eq_empty.mp (hdisj_x12 b hb34), Finset.empty_union]
          rw [heq] at h1
          have hc34' : c ∈ ({y3, y4} : Finset (Finset (Fin 13))) := by
            rcases hc4 with hc12 | hc34
            · exfalso
              have hsub : c ⊆ (c ∪ d) ∩ (x1 ∪ x2) := Finset.subset_inter Finset.subset_union_left (hy_in c hc12)
              rw [h1] at hsub; have := (hM1_mem c hc).2.1; have h0 := Finset.card_le_card hsub; rw [Finset.card_empty] at h0; omega
            · exact hc34
          have hd34' : d ∈ ({y3, y4} : Finset (Finset (Fin 13))) := by
            rcases hd4 with hd12 | hd34
            · exfalso
              have hsub : d ⊆ (c ∪ d) ∩ (x1 ∪ x2) := Finset.subset_inter Finset.subset_union_right (hy_in d hd12)
              rw [h1] at hsub; have := (hM1_mem d hd).2.1; have h0 := Finset.card_le_card hsub; rw [Finset.card_empty] at h0; omega
            · exact hd34
          exact ⟨Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨ha34, Finset.singleton_subset_iff.mpr hb34⟩)
              (by rw [Finset.card_pair hx34, Finset.card_pair hab]),
            Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨hc34', Finset.singleton_subset_iff.mpr hd34'⟩)
              (by rw [Finset.card_pair hy34, Finset.card_pair hcd])⟩
      -- Subcase 4b vs 4c: does x3 ∪ x4 = y3 ∪ y4?
      by_cases hW2 : x3 ∪ x4 = y3 ∪ y4
      · -- Subcase 4c: TWO C4s W1 = x1 ∪ x2 and W2 = x3 ∪ x4!
        by_cases hz1W1 : z1 ⊆ x1 ∪ x2
        · by_cases hz2W1 : z2 ⊆ x1 ∪ x2
          · -- BOTH z1, z2 ⊆ W1 -> K_4 on W1 -> K_7!
            have hW1z : x1 ∪ x2 = z1 ∪ z2 :=
              (Finset.eq_of_subset_of_card_le (Finset.union_subset hz1W1 hz2W1)
                (by rw [Finset.card_union_of_disjoint (hM0d x1 hx1 x2 hx2 hx12),
                        Finset.card_union_of_disjoint (hM2d z1 hz1_mem z2 hz2_mem hz12),
                        (hM0_mem x1 hx1).2.1, (hM0_mem x2 hx2).2.1, (hM2_mem z1 hz1_mem).2.1, (hM2_mem z2 hz2_mem).2.1])).symm
            exact exists_K7_of_K4 ha01 ha02 ha12 hA hM0_mem hM1_mem hM2_mem hM01 hM02 hM12
              hx1 hx2 hx12 (hM0d x1 hx1 x2 hx2 hx12) hy1 hy2 hy12 (hM1d y1 hy1 y2 hy2 hy12)
              hz1_mem hz2_mem hz12 (hM2d z1 hz1_mem z2 hz2_mem hz12) hW hW1z
          · -- z1 ⊆ W1 (disj W2 -> disj x3!), z2 ⊈ W1 (disj y1 or y2!): pair (x3, z1) and (y1/y2, z2)!
            exfalso
            have hz1_x3 : Disjoint x3 z1 := by
              have hdx : Disjoint x3 (x1 ∪ x2) := Finset.disjoint_union_right.mpr
                ⟨hM0d x3 hx3 x1 hx1 (Finset.mem_erase.mp (Finset.mem_erase.mp hx3r).2).1,
                 hM0d x3 hx3 x2 hx2 (Finset.mem_erase.mp hx3r).1⟩
              exact hdx.mono_right hz1W1
            have hz2_y : Disjoint y1 z2 ∨ Disjoint y2 z2 :=
              hdisj_or_sub (hM2_mem z2 hz2_mem).2.1 (hM1d y1 hy1 y2 hy2 hy12) (hW ▸ hz2W1)
            have hkill_pair : ∀ y ∈ ({y1, y2} : Finset (Finset (Fin 13))), y ∈ M1 → Disjoint y z2 → False := by
              intro y hy12m hyM1 hyd
              refine h3x3 hx3 hyM1 hM2eq.symm hz1_x3 hyd ?_
              rintro ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, heq⟩
              rcases hC4_only a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2
                  c (Finset.mem_erase.mp hc).2 d (Finset.mem_erase.mp hd).2 hab hcd heq with h1 | ⟨h2, _⟩
              · -- {a, b} = {x1, x2}, so c ∪ d = x1 ∪ x2 = y1 ∪ y2, hence {c, d} = {y1, y2}, contradicting y not in M1.erase y!
                have hcd_eq : c ∪ d = y1 ∪ y2 := heq.symm.trans (by
                  have h1' : a ∪ b = x1 ∪ x2 := by
                    have hmem1 : a ∈ ({x1, x2} : Finset (Finset (Fin 13))) := h1 ▸ Finset.mem_insert_self a {b}
                    have hmem2 : b ∈ ({x1, x2} : Finset (Finset (Fin 13))) := h1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
                    rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
                    · exact (hab rfl).elim
                    · rfl
                    · exact Finset.union_comm _ _
                    · exact (hab rfl).elim
                  exact h1'.trans hW)
                have hy_sub : y ⊆ c ∪ d := hcd_eq ▸ by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hy12m
                  rcases hy12m with rfl | rfl
                  · exact Finset.subset_union_left
                  · exact Finset.subset_union_right
                obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(hM1_mem y hyM1).2.1]; decide : 0 < y.card)
                rcases Finset.mem_union.mp (hy_sub hv) with hvc | hvd
                · exact Finset.disjoint_left.mp (hM1d y hyM1 c (Finset.mem_erase.mp hc).2 (Finset.mem_erase.mp hc).1.symm) hv hvc
                · exact Finset.disjoint_left.mp (hM1d y hyM1 d (Finset.mem_erase.mp hd).2 (Finset.mem_erase.mp hd).1.symm) hv hvd
              · have hx3m : x3 ∈ ({a, b} : Finset (Finset (Fin 13))) := h2.symm ▸ Finset.mem_insert_self x3 {x4}
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx3m
                rcases hx3m with h | h
                · exact (Finset.mem_erase.mp ha).1 h.symm
                · exact (Finset.mem_erase.mp hb).1 h.symm
            rcases hz2_y with hd1 | hd2
            · exact hkill_pair y1 (by simp) hy1 hd1
            · exact hkill_pair y2 (by simp) hy2 hd2
        · -- z1 ⊈ W1!
          by_cases hz2W2 : z2 ⊆ x3 ∪ x4
          · by_cases hz1W2 : z1 ⊆ x3 ∪ x4
            · -- BOTH z1, z2 ⊆ W2 -> K_4 on W2 -> K_7!
              have hW2z : x3 ∪ x4 = z1 ∪ z2 :=
                (Finset.eq_of_subset_of_card_le (Finset.union_subset hz1W2 hz2W2)
                  (by rw [Finset.card_union_of_disjoint (hM0d x3 hx3 x4 hx4 hx34),
                          Finset.card_union_of_disjoint (hM2d z1 hz1_mem z2 hz2_mem hz12),
                          (hM0_mem x3 hx3).2.1, (hM0_mem x4 hx4).2.1, (hM2_mem z1 hz1_mem).2.1, (hM2_mem z2 hz2_mem).2.1])).symm
              exact exists_K7_of_K4 ha01 ha02 ha12 hA hM0_mem hM1_mem hM2_mem hM01 hM02 hM12
                hx3 hx4 hx34 (hM0d x3 hx3 x4 hx4 hx34) hy3 hy4 hy34 (hM1d y3 hy3 y4 hy4 hy34)
                hz1_mem hz2_mem hz12 (hM2d z1 hz1_mem z2 hz2_mem hz12) hW2 hW2z
            · -- z2 ⊆ W2 (disj W1 -> disj y1!), z1 ⊈ W2 (disj x3 or x4!): pair (x3/x4, z1) and (y1, z2)!
              exfalso
              have hz2_y1 : Disjoint y1 z2 := by
                have hdy : Disjoint y1 (x3 ∪ x4) := by
                  rw [hW2, Finset.disjoint_union_right]
                  exact ⟨hM1d y1 hy1 y3 hy3 (Finset.mem_erase.mp (Finset.mem_erase.mp hy3r).2).1.symm,
                         hM1d y1 hy1 y4 hy4 (Finset.mem_erase.mp (Finset.mem_erase.mp hy4r).2).1.symm⟩
                exact hdy.mono_right hz2W2
              have hz1_x : Disjoint x3 z1 ∨ Disjoint x4 z1 :=
                hdisj_or_sub (hM2_mem z1 hz1_mem).2.1 (hM0d x3 hx3 x4 hx4 hx34) hz1W2
              have hkill_pair : ∀ x ∈ ({x3, x4} : Finset (Finset (Fin 13))), x ∈ M0 → Disjoint x z1 → False := by
                intro x hx34m hxM0 hyd
                refine h3x3 hxM0 hy1 hM2eq.symm hyd hz2_y1 ?_
                rintro ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, heq⟩
                rcases hC4_only a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2
                    c (Finset.mem_erase.mp hc).2 d (Finset.mem_erase.mp hd).2 hab hcd heq with h1 | ⟨h2, _⟩
                · have hcd_eq : c ∪ d = y1 ∪ y2 := heq.symm.trans (by
                    have h1' : a ∪ b = x1 ∪ x2 := by
                      have hm1 : a ∈ ({x1, x2} : Finset (Finset (Fin 13))) := h1 ▸ Finset.mem_insert_self a {b}
                      have hm2 : b ∈ ({x1, x2} : Finset (Finset (Fin 13))) := h1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
                      rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                      · exact (hab rfl).elim
                      · rfl
                      · exact Finset.union_comm _ _
                      · exact (hab rfl).elim
                    exact h1'.trans hW)
                  have hy1_sub : y1 ⊆ c ∪ d := hcd_eq ▸ Finset.subset_union_left
                  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(hM1_mem y1 hy1).2.1]; decide : 0 < y1.card)
                  rcases Finset.mem_union.mp (hy1_sub hv) with hvc | hvd
                  · exact Finset.disjoint_left.mp (hM1d y1 hy1 c (Finset.mem_erase.mp hc).2 (Finset.mem_erase.mp hc).1.symm) hv hvc
                  · exact Finset.disjoint_left.mp (hM1d y1 hy1 d (Finset.mem_erase.mp hd).2 (Finset.mem_erase.mp hd).1.symm) hv hvd
                · have hxm : x ∈ ({a, b} : Finset (Finset (Fin 13))) := h2.symm ▸ hx34m
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
                  rcases hxm with h | h
                  · exact (Finset.mem_erase.mp ha).1 h.symm
                  · exact (Finset.mem_erase.mp hb).1 h.symm
              rcases hz1_x with hd1 | hd2
              · exact hkill_pair x3 (by simp) hx3 hd1
              · exact hkill_pair x4 (by simp) hx4 hd2
          · -- z1 ⊈ W1 (disj x1 or x2!) AND z2 ⊈ W2 (disj y3 or y4!): pair (x1/x2, z1) and (y3/y4, z2)!
            exfalso
            have hz1_x : Disjoint x1 z1 ∨ Disjoint x2 z1 :=
              hdisj_or_sub (hM2_mem z1 hz1_mem).2.1 (hM0d x1 hx1 x2 hx2 hx12) hz1W1
            have hz2_y : Disjoint y3 z2 ∨ Disjoint y4 z2 :=
              hdisj_or_sub (hM2_mem z2 hz2_mem).2.1 (hM1d y3 hy3 y4 hy4 hy34) (hW2 ▸ hz2W2)
            have hkill : ∀ x ∈ ({x1, x2} : Finset (Finset (Fin 13))), x ∈ M0 → Disjoint x z1 →
                ∀ y ∈ ({y3, y4} : Finset (Finset (Fin 13))), y ∈ M1 → Disjoint y z2 → False := by
              intro x hx12m hxM0 hdx y hy34m hyM1 hdy
              refine h3x3 hxM0 hyM1 hM2eq.symm hdx hdy ?_
              rintro ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, heq⟩
              rcases hC4_only a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2
                  c (Finset.mem_erase.mp hc).2 d (Finset.mem_erase.mp hd).2 hab hcd heq with h1 | ⟨_, h2⟩
              · have hxm : x ∈ ({a, b} : Finset (Finset (Fin 13))) := h1.symm ▸ hx12m
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
                rcases hxm with h | h
                · exact (Finset.mem_erase.mp ha).1 h.symm
                · exact (Finset.mem_erase.mp hb).1 h.symm
              · have hym : y ∈ ({c, d} : Finset (Finset (Fin 13))) := h2.symm ▸ hy34m
                simp only [Finset.mem_insert, Finset.mem_singleton] at hym
                rcases hym with h | h
                · exact (Finset.mem_erase.mp hc).1 h.symm
                · exact (Finset.mem_erase.mp hd).1 h.symm
            rcases hz1_x with hx | hx <;> rcases hz2_y with hy | hy
            · exact hkill x1 (by simp) hx1 hx y3 (by simp) hy3 hy
            · exact hkill x1 (by simp) hx1 hx y4 (by simp) hy4 hy
            · exact hkill x2 (by simp) hx2 hx y3 (by simp) hy3 hy
            · exact hkill x2 (by simp) hx2 hx y4 (by simp) hy4 hy
      · -- Subcase 4b: ONLY ONE C4 (W = x1 ∪ x2 = y1 ∪ y2)!
        have honly1 : ∀ a ∈ M0, ∀ b ∈ M0, ∀ c ∈ M1, ∀ d ∈ M1,
            a ≠ b → c ≠ d → a ∪ b = c ∪ d → ({a, b} : Finset (Finset (Fin 13))) = {x1, x2} := by
          intro a ha b hb c hc d hd hab hcd heq
          rcases hC4_only a ha b hb c hc d hd hab hcd heq with h1 | ⟨h2, h3⟩
          · exact h1
          · exfalso; apply hW2
            have h1' : a ∪ b = x3 ∪ x4 := by
              have hm1 : a ∈ ({x3, x4} : Finset (Finset (Fin 13))) := h2 ▸ Finset.mem_insert_self a {b}
              have hm2 : b ∈ ({x3, x4} : Finset (Finset (Fin 13))) := h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
              rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
              · exact (hab rfl).elim
              · rfl
              · exact Finset.union_comm _ _
              · exact (hab rfl).elim
            have h2' : c ∪ d = y3 ∪ y4 := by
              have hm1 : c ∈ ({y3, y4} : Finset (Finset (Fin 13))) := h3 ▸ Finset.mem_insert_self c {d}
              have hm2 : d ∈ ({y3, y4} : Finset (Finset (Fin 13))) := h3 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
              rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
              · exact (hcd rfl).elim
              · rfl
              · exact Finset.union_comm _ _
              · exact (hcd rfl).elim
            exact h1'.symm.trans (heq.trans h2')
        by_cases hz1W : z1 ⊆ x1 ∪ x2
        · by_cases hz2W : z2 ⊆ x1 ∪ x2
          · have hWz : x1 ∪ x2 = z1 ∪ z2 :=
              (Finset.eq_of_subset_of_card_le (Finset.union_subset hz1W hz2W)
                (by rw [Finset.card_union_of_disjoint (hM0d x1 hx1 x2 hx2 hx12),
                        Finset.card_union_of_disjoint (hM2d z1 hz1_mem z2 hz2_mem hz12),
                        (hM0_mem x1 hx1).2.1, (hM0_mem x2 hx2).2.1, (hM2_mem z1 hz1_mem).2.1, (hM2_mem z2 hz2_mem).2.1])).symm
            exact exists_K7_of_K4 ha01 ha02 ha12 hA hM0_mem hM1_mem hM2_mem hM01 hM02 hM12
              hx1 hx2 hx12 (hM0d x1 hx1 x2 hx2 hx12) hy1 hy2 hy12 (hM1d y1 hy1 y2 hy2 hy12)
              hz1_mem hz2_mem hz12 (hM2d z1 hz1_mem z2 hz2_mem hz12) hW hWz
          · exfalso
            obtain ⟨e0, he0, hd0⟩ := hex0 z1 hz1_mem
            have hz2_y : Disjoint y1 z2 ∨ Disjoint y2 z2 :=
              hdisj_or_sub (hM2_mem z2 hz2_mem).2.1 (hM1d y1 hy1 y2 hy2 hy12) (hW ▸ hz2W)
            have hkill_y : ∀ y ∈ ({y1, y2} : Finset (Finset (Fin 13))), y ∈ M1 → Disjoint y z2 → False := by
              intro y hy12m hyM1 hdy
              refine h3x3 he0 hyM1 hM2eq.symm hd0 hdy ?_
              rintro ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, heq⟩
              have h1 := honly1 a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2
                c (Finset.mem_erase.mp hc).2 d (Finset.mem_erase.mp hd).2 hab hcd heq
              have hcd_eq : c ∪ d = y1 ∪ y2 := heq.symm.trans (by
                have h1' : a ∪ b = x1 ∪ x2 := by
                  have hm1 : a ∈ ({x1, x2} : Finset (Finset (Fin 13))) := h1 ▸ Finset.mem_insert_self a {b}
                  have hm2 : b ∈ ({x1, x2} : Finset (Finset (Fin 13))) := h1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
                  rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                  · exact (hab rfl).elim
                  · rfl
                  · exact Finset.union_comm _ _
                  · exact (hab rfl).elim
                exact h1'.trans hW)
              have hy_sub : y ⊆ c ∪ d := hcd_eq ▸ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy12m
                rcases hy12m with rfl | rfl
                · exact Finset.subset_union_left
                · exact Finset.subset_union_right
              obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(hM1_mem y hyM1).2.1]; decide : 0 < y.card)
              rcases Finset.mem_union.mp (hy_sub hv) with hvc | hvd
              · exact Finset.disjoint_left.mp (hM1d y hyM1 c (Finset.mem_erase.mp hc).2 (Finset.mem_erase.mp hc).1.symm) hv hvc
              · exact Finset.disjoint_left.mp (hM1d y hyM1 d (Finset.mem_erase.mp hd).2 (Finset.mem_erase.mp hd).1.symm) hv hvd
            rcases hz2_y with hy | hy
            · exact hkill_y y1 (by simp) hy1 hy
            · exact hkill_y y2 (by simp) hy2 hy
        · exfalso
          obtain ⟨e1, he1, hd1⟩ := hex1 z2 hz2_mem
          have hz1_x : Disjoint x1 z1 ∨ Disjoint x2 z1 :=
            hdisj_or_sub (hM2_mem z1 hz1_mem).2.1 (hM0d x1 hx1 x2 hx2 hx12) hz1W
          have hkill_x : ∀ x ∈ ({x1, x2} : Finset (Finset (Fin 13))), x ∈ M0 → Disjoint x z1 → False := by
            intro x hx12m hxM0 hdx
            refine h3x3 hxM0 he1 hM2eq.symm hdx hd1 ?_
            rintro ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, heq⟩
            have h1 := honly1 a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2
              c (Finset.mem_erase.mp hc).2 d (Finset.mem_erase.mp hd).2 hab hcd heq
            have hxm : x ∈ ({a, b} : Finset (Finset (Fin 13))) := h1.symm ▸ hx12m
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
            rcases hxm with h | h
            · exact (Finset.mem_erase.mp ha).1 h.symm
            · exact (Finset.mem_erase.mp hb).1 h.symm
          rcases hz1_x with hx | hx
          · exact hkill_x x1 (by simp) hx1 hx
          · exact hkill_x x2 (by simp) hx2 hx
    · -- Subcase 4a: ZERO C4s in M0 U M1!
      exfalso
      obtain ⟨e0, he0, hd0⟩ := hex0 z1 hz1_mem
      obtain ⟨e1, he1, hd1⟩ := hex1 z2 hz2_mem
      refine h3x3 he0 he1 hM2eq.symm hd0 hd1 ?_
      rintro ⟨x1, hx1, x2, hx2, y1, hy1, y2, hy2, hx12, hy12, hW⟩
      exact hC4_1 ⟨x1, (Finset.mem_erase.mp hx1).2, x2, (Finset.mem_erase.mp hx2).2,
        y1, (Finset.mem_erase.mp hy1).2, y2, (Finset.mem_erase.mp hy2).2, hx12, hy12, hW⟩
  · -- Case 5: (4, 3, 3)!
    -- Core helper for any disjoint (f1, f2) in M1 x M2:
    -- EITHER 4x4 Hall M0 <-> R' kills it,
    -- OR |X| = 4 fails -> {x, f1, f2} color 0 + 3x4 Hall gives K_4 -> K_7,
    -- OR |X| = 3 fails -> returns a K_4 - e!
    have h433_step : ∀ f1 ∈ M1, ∀ f2 ∈ M2, Disjoint f1 f2 →
        (∃ F ⊆ H0, F.card = 7 ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty) ∨
        (∃ x1 ∈ M0, ∃ x2 ∈ M0, ∃ u1 ∈ M1.erase f1, ∃ u2 ∈ M1.erase f1, ∃ v1 ∈ M2.erase f2,
          x1 ≠ x2 ∧ u1 ≠ u2 ∧ x1 ∪ x2 = u1 ∪ u2 ∧ v1 ⊆ x1 ∪ x2) ∨
        (∃ x1 ∈ M0, ∃ x2 ∈ M0, ∃ v1 ∈ M2.erase f2, ∃ v2 ∈ M2.erase f2, ∃ u1 ∈ M1.erase f1,
          x1 ≠ x2 ∧ v1 ≠ v2 ∧ x1 ∪ x2 = v1 ∪ v2 ∧ u1 ⊆ x1 ∪ x2) := by
      intro f1 hf1 f2 hf2 hf12
      let M1' := M1.erase f1; let M2' := M2.erase f2
      let L1' := M1'.image (insert a1); let L2' := M2'.image (insert a2)
      let R' := L1' ∪ L2'
      let C0 : Finset (Finset (Fin 13)) := {insert a1 f1, insert a2 f2}
      have hM1'c : M1'.card = 2 := by rw [Finset.card_erase_of_mem hf1, hc1]
      have hM2'c : M2'.card = 2 := by rw [Finset.card_erase_of_mem hf2, hc2]
      have hL0c : L0.card = 4 := by rw [Finset.card_image_of_injOn hinj0, hc0]
      have hL1'c : L1'.card = 2 := by rw [Finset.card_image_of_injOn (hinj1.mono (Finset.erase_subset _ _)), hM1'c]
      have hL2'c : L2'.card = 2 := by rw [Finset.card_image_of_injOn (hinj2.mono (Finset.erase_subset _ _)), hM2'c]
      have hL12'_disj : Disjoint L1' L2' :=
        hL12_disj.mono (Finset.image_subset_image (Finset.erase_subset _ _))
                       (Finset.image_subset_image (Finset.erase_subset _ _))
      have hR'c : R'.card = 4 := by rw [Finset.card_union_of_disjoint hL12'_disj, hL1'c, hL2'c]
      have hR'L0_disj : Disjoint R' L0 := Finset.disjoint_union_left.mpr
        ⟨(hL01_disj.mono_right (Finset.image_subset_image (Finset.erase_subset _ _))).symm,
         (hL02_disj.mono_right (Finset.image_subset_image (Finset.erase_subset _ _))).symm⟩
      by_cases hh : ∀ X ⊆ R', X.card ≤ (L0.filter fun y => ∃ x ∈ X, Disjoint x y).card
      · exfalso
        have hu : C0 ∪ (R' ∪ L0) = H0.erase A := by
          rw [hpart]; ext B; simp only [C0, R', L1', L2', M1', M2', L0,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ((rfl | rfl) | ((⟨u, ⟨_, hu⟩, rfl⟩ | ⟨v, ⟨_, hv⟩, rfl⟩) | ⟨e, he, rfl⟩))
            · exact Or.inl (Or.inr ⟨f1, hf1, rfl⟩)
            · exact Or.inr ⟨f2, hf2, rfl⟩
            · exact Or.inl (Or.inr ⟨u, hu, rfl⟩)
            · exact Or.inr ⟨v, hv, rfl⟩
            · exact Or.inl (Or.inl ⟨e, he, rfl⟩)
          · rintro ((⟨e, he, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨v, hv, rfl⟩)
            · exact Or.inr (Or.inr ⟨e, he, rfl⟩)
            · by_cases h : u = f1
              · exact Or.inl (Or.inl (by rw [h]))
              · exact Or.inr (Or.inl (Or.inl ⟨u, ⟨h, hu⟩, rfl⟩))
            · by_cases h : v = f2
              · exact Or.inl (Or.inr (by rw [h]))
              · exact Or.inr (Or.inl (Or.inr ⟨v, ⟨h, hv⟩, rfl⟩))
        refine hkill_bip4 C0 R' L0 hu hR'L0_disj hR'c hL0c ?_ hh
        intro B1 h1 B2 h2 hne
        simp only [C0, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact (hne rfl).elim
        · exact hdisj_ins12 f1 hf1 f2 hf2 hf12
        · exact (hdisj_ins12 f1 hf1 f2 hf2 hf12).symm
        · exact (hne rfl).elim
      · push Not at hh
        obtain ⟨X, hXR', hXfail⟩ := hh
        -- Every x in R' is disjoint from >= 4 - 2 = 2 of L0!
        have hdegR' : ∀ x ∈ R', 2 ≤ (L0.filter fun y => Disjoint x y).card := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · obtain ⟨u, hu', rfl⟩ := Finset.mem_image.mp hx1
            have hu1 := (Finset.mem_erase.mp hu').2
            have hge2 : 2 ≤ (M0.filter fun e => Disjoint e u).card := by
              have := card_disj_matching_ge hM0d (hM1_mem u hu1).2.1; omega
            have hsub : (M0.filter fun e => Disjoint e u).image (insert a0) ⊆
                L0.filter fun y => Disjoint (insert a1 u) y := by
              intro y hy; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
              have he' := Finset.mem_filter.mp he
              exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he'.1, (hdisj_ins01 e he'.1 u hu1 he'.2).symm⟩
            have := Finset.card_le_card hsub
            rw [Finset.card_image_of_injOn (hinj0.mono (Finset.filter_subset _ M0))] at this; omega
          · obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp hx2
            have hv2 := (Finset.mem_erase.mp hv').2
            have hge2 : 2 ≤ (M0.filter fun e => Disjoint e v).card := by
              have := card_disj_matching_ge hM0d (hM2_mem v hv2).2.1; omega
            have hsub : (M0.filter fun e => Disjoint e v).image (insert a0) ⊆
                L0.filter fun y => Disjoint (insert a2 v) y := by
              intro y hy; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
              have he' := Finset.mem_filter.mp he
              exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he'.1, (hdisj_ins02 e he'.1 v hv2 he'.2).symm⟩
            have := Finset.card_le_card hsub
            rw [Finset.card_image_of_injOn (hinj0.mono (Finset.filter_subset _ M0))] at this; omega
        have hX_ge3 : 3 ≤ X.card := by
          by_contra hle2
          by_cases hX0 : X.card = 0
          · omega
          · obtain ⟨x, hxX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
            have hsub : L0.filter (fun y => Disjoint x y) ⊆ L0.filter fun y => ∃ x' ∈ X, Disjoint x' y :=
              fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, x, hxX, (Finset.mem_filter.mp hy).2⟩
            have := (hdegR' x (hXR' hxX)).trans (Finset.card_le_card hsub); omega
        have strip01 : ∀ {e u}, e ∈ M0 → u ∈ M1 → (insert a1 u ∩ insert a0 e).Nonempty → (e ∩ u).Nonempty := by
          intro e u he hu ⟨z, hz⟩
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).1 with rfl | hzu
          · exact ((hM0_mem e he).2.2.2.1 ((Finset.mem_insert.mp (Finset.mem_inter.mp hz).2).resolve_left ha01.symm)).elim
          · rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).2 with rfl | hze
            · exact ((hM1_mem u hu).2.2.1 hzu).elim
            · exact ⟨z, Finset.mem_inter.mpr ⟨hze, hzu⟩⟩
        have strip02 : ∀ {e v}, e ∈ M0 → v ∈ M2 → (insert a2 v ∩ insert a0 e).Nonempty → (e ∩ v).Nonempty := by
          intro e v he hv ⟨z, hz⟩
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).1 with rfl | hzv
          · exact ((hM0_mem e he).2.2.2.2 ((Finset.mem_insert.mp (Finset.mem_inter.mp hz).2).resolve_left ha02.symm)).elim
          · rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).2 with rfl | hze
            · exact ((hM2_mem v hv).2.2.1 hzv).elim
            · exact ⟨z, Finset.mem_inter.mpr ⟨hze, hzv⟩⟩
        let Bad := L0.filter fun y => ∀ x ∈ X, (x ∩ y).Nonempty
        have hBad_eq : (L0.filter fun y => ∃ x ∈ X, Disjoint x y).card + Bad.card = L0.card := by
          have heq : Bad = L0.filter fun y => ¬ (∃ x ∈ X, Disjoint x y) := by
            ext y; simp only [Bad, Finset.mem_filter, not_exists, Finset.disjoint_iff_inter_eq_empty,
              Finset.not_nonempty_iff_eq_empty]; push Not; simp [Finset.nonempty_iff_ne_empty]
          rw [heq]; exact Finset.card_filter_add_card_filter_not _
        by_cases hX4 : X.card = 4
        · -- |X| = 4 -> X = R', some x in M0 hits ALL 4 of R' -> {x, f1, f2} color 0 + 3x4 Hall!
          left
          have hXeq : X = R' := Finset.eq_of_subset_of_card_le hXR' (by omega)
          obtain ⟨Bx, hBx⟩ := Finset.card_pos.mp (by omega : 0 < Bad.card)
          obtain ⟨x, hx0, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hBx).1
          obtain ⟨u1, hu1', u2, hu2', hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < M1'.card)
          obtain ⟨v1, hv1', v2, hv2', hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < M2'.card)
          have hu1 := (Finset.mem_erase.mp hu1').2; have hu2 := (Finset.mem_erase.mp hu2').2
          have hv1 := (Finset.mem_erase.mp hv1').2; have hv2 := (Finset.mem_erase.mp hv2').2
          have hM1'eq : M1' = {u1, u2} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hu1', Finset.singleton_subset_iff.mpr hu2'⟩) (by rw [Finset.card_pair hu12, hM1'c])).symm
          have hM2'eq : M2' = {v1, v2} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hv1', Finset.singleton_subset_iff.mpr hv2'⟩) (by rw [Finset.card_pair hv12, hM2'c])).symm
          have hxu1 := strip01 hx0 hu1 ((Finset.mem_filter.mp hBx).2 _ (hXeq.symm ▸ Finset.mem_union_left L2' (Finset.mem_image_of_mem _ hu1')))
          have hxu2 := strip01 hx0 hu2 ((Finset.mem_filter.mp hBx).2 _ (hXeq.symm ▸ Finset.mem_union_left L2' (Finset.mem_image_of_mem _ hu2')))
          have hxv1 := strip02 hx0 hv1 ((Finset.mem_filter.mp hBx).2 _ (hXeq.symm ▸ Finset.mem_union_right L1' (Finset.mem_image_of_mem _ hv1')))
          have hxv2 := strip02 hx0 hv2 ((Finset.mem_filter.mp hBx).2 _ (hXeq.symm ▸ Finset.mem_union_right L1' (Finset.mem_image_of_mem _ hv2')))
          -- x ⊆ u1 ∪ u2 and x ⊆ v1 ∪ v2, so x is disjoint from f1 and f2!
          have hx_sub_u : x ⊆ u1 ∪ u2 := by
            obtain ⟨p, hp⟩ := hxu1; obtain ⟨q, hq⟩ := hxu2
            have hpq : p ≠ q := fun h => Finset.disjoint_left.mp (hM1d u1 hu1 u2 hu2 hu12) (Finset.mem_inter.mp hp).2 (h ▸ (Finset.mem_inter.mp hq).2)
            have heq : ({p, q} : Finset (Fin 13)) = x := Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨(Finset.mem_inter.mp hp).1, Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hq).1⟩)
              (by rw [Finset.card_pair hpq, (hM0_mem x hx0).2.1])
            rw [← heq]; exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hp).2, Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (Finset.mem_inter.mp hq).2)⟩
          have hx_sub_v : x ⊆ v1 ∪ v2 := by
            obtain ⟨p, hp⟩ := hxv1; obtain ⟨q, hq⟩ := hxv2
            have hpq : p ≠ q := fun h => Finset.disjoint_left.mp (hM2d v1 hv1 v2 hv2 hv12) (Finset.mem_inter.mp hp).2 (h ▸ (Finset.mem_inter.mp hq).2)
            have heq : ({p, q} : Finset (Fin 13)) = x := Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨(Finset.mem_inter.mp hp).1, Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hq).1⟩)
              (by rw [Finset.card_pair hpq, (hM0_mem x hx0).2.1])
            rw [← heq]; exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hp).2, Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (Finset.mem_inter.mp hq).2)⟩
          have hxf1 : Disjoint x f1 := (Finset.disjoint_union_left.mpr
            ⟨hM1d u1 hu1 f1 hf1 (Finset.mem_erase.mp hu1').1, hM1d u2 hu2 f1 hf1 (Finset.mem_erase.mp hu2').1⟩).mono_left hx_sub_u
          have hxf2 : Disjoint x f2 := (Finset.disjoint_union_left.mpr
            ⟨hM2d v1 hv1 f2 hf2 (Finset.mem_erase.mp hv1').1, hM2d v2 hv2 f2 hf2 (Finset.mem_erase.mp hv2').1⟩).mono_left hx_sub_v
          -- Check if some y in M0.erase x ALSO hits all 4 of R' -> K_4 on x ∪ y!
          by_cases hy_bad : ∃ y ∈ M0.erase x, (y ∩ u1).Nonempty ∧ (y ∩ u2).Nonempty ∧ (y ∩ v1).Nonempty ∧ (y ∩ v2).Nonempty
          · rcases hy_bad with ⟨y, hy', hyu1, hyu2, hyv1, hyv2⟩
            have hy0 := (Finset.mem_erase.mp hy').2; have hxy : x ≠ y := (Finset.mem_erase.mp hy').1.symm
            have hW1 := union_eq_of_hit_both (hM0_mem x hx0).2.1 (hM0_mem y hy0).2.1 (hM0d x hx0 y hy0 hxy)
              (hM1_mem u1 hu1).2.1 (hM1_mem u2 hu2).2.1 (hM1d u1 hu1 u2 hu2 hu12) hxu1 hxu2 hyu1 hyu2
            have hW2 := union_eq_of_hit_both (hM0_mem x hx0).2.1 (hM0_mem y hy0).2.1 (hM0d x hx0 y hy0 hxy)
              (hM2_mem v1 hv1).2.1 (hM2_mem v2 hv2).2.1 (hM2d v1 hv1 v2 hv2 hv12) hxv1 hxv2 hyv1 hyv2
            exact exists_K7_of_K4 ha01 ha02 ha12 hA hM0_mem hM1_mem hM2_mem hM01 hM02 hM12
              hx0 hy0 hxy (hM0d x hx0 y hy0 hxy) hu1 hu2 hu12 (hM1d u1 hu1 u2 hu2 hu12)
              hv1 hv2 hv12 (hM2d v1 hv1 v2 hv2 hv12) hW1 hW2
          · -- 3x4 Hall from L0' = (M0.erase x).image (insert a0) into R' -> 5-coloring of H0 \ {A}!
            exfalso
            push Not at hy_bad
            let L0' := (M0.erase x).image (insert a0)
            have hL0'c : L0'.card = 3 := by
              rw [Finset.card_image_of_injOn (hinj0.mono (Finset.erase_subset _ _)), Finset.card_erase_of_mem hx0, hc0]
            -- Every r in R' has ONLY 1 vertex outside x, so hits <= 1 block of L0'!
            have hhit1 : ∀ r ∈ R', (L0'.filter fun y => (y ∩ r).Nonempty).card ≤ 1 := by
              intro r hr
              have hrx : (r ∩ insert a0 x).Nonempty := (Finset.mem_filter.mp hBx).2 r (hXeq.symm ▸ hr)
              have hex_s : ∃ s ∈ r, s ∈ x ∧ (r.erase s).card ≤ 2 := by
                rcases Finset.mem_union.mp hr with hr1 | hr2
                · obtain ⟨u, hu', rfl⟩ := Finset.mem_image.mp hr1
                  obtain ⟨s, hs⟩ := strip01 hx0 (Finset.mem_erase.mp hu').2 hrx
                  refine ⟨s, Finset.mem_insert_of_mem (Finset.mem_inter.mp hs).2, (Finset.mem_inter.mp hs).1, ?_⟩
                  rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (Finset.mem_inter.mp hs).2),
                    Finset.card_insert_of_notMem (hM1_mem u (Finset.mem_erase.mp hu').2).2.2.2.1,
                    (hM1_mem u (Finset.mem_erase.mp hu').2).2.1]
                · obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp hr2
                  obtain ⟨s, hs⟩ := strip02 hx0 (Finset.mem_erase.mp hv').2 hrx
                  refine ⟨s, Finset.mem_insert_of_mem (Finset.mem_inter.mp hs).2, (Finset.mem_inter.mp hs).1, ?_⟩
                  rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (Finset.mem_inter.mp hs).2),
                    Finset.card_insert_of_notMem (hM2_mem v (Finset.mem_erase.mp hv').2).2.2.2.2,
                    (hM2_mem v (Finset.mem_erase.mp hv').2).2.1]
              -- Even cleaner: the 2-edge underlying r has 1 point in x, so ONLY 1 point outside x,
              -- which can lie in at most 1 edge of M0.erase x!
              by_contra hgt1
              obtain ⟨Y1, hY1, Y2, hY2, hY12⟩ := Finset.one_lt_card.mp (by omega : 1 < (L0'.filter fun y => (y ∩ r).Nonempty).card)
              obtain ⟨y1, hy1', rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hY1).1
              obtain ⟨y2, hy2', rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hY2).1
              have hy12 : y1 ≠ y2 := fun h => hY12 (by rw [h])
              have hy1m := (Finset.mem_erase.mp hy1').2; have hy2m := (Finset.mem_erase.mp hy2').2
              have hy1x := (Finset.mem_erase.mp hy1').1; have hy2x := (Finset.mem_erase.mp hy2').1
              rcases Finset.mem_union.mp hr with hr1 | hr2
              · obtain ⟨u, hu', rfl⟩ := Finset.mem_image.mp hr1
                have hum := (Finset.mem_erase.mp hu').2
                obtain ⟨p0, hp0⟩ := strip01 hx0 hum hrx
                obtain ⟨p1, hp1⟩ := strip01 hy1m hum (by rw [Finset.inter_comm]; exact (Finset.mem_filter.mp hY1).2)
                obtain ⟨p2, hp2⟩ := strip01 hy2m hum (by rw [Finset.inter_comm]; exact (Finset.mem_filter.mp hY2).2)
                have h01 : p0 ≠ p1 := fun h => Finset.disjoint_left.mp (hM0d x hx0 y1 hy1m hy1x.symm) (Finset.mem_inter.mp hp0).1 (h ▸ (Finset.mem_inter.mp hp1).1)
                have h02 : p0 ≠ p2 := fun h => Finset.disjoint_left.mp (hM0d x hx0 y2 hy2m hy2x.symm) (Finset.mem_inter.mp hp0).1 (h ▸ (Finset.mem_inter.mp hp2).1)
                have h12 : p1 ≠ p2 := fun h => Finset.disjoint_left.mp (hM0d y1 hy1m y2 hy2m hy12) (Finset.mem_inter.mp hp1).1 (h ▸ (Finset.mem_inter.mp hp2).1)
                have hsub : ({p0, p1, p2} : Finset (Fin 13)) ⊆ u := Finset.insert_subset_iff.mpr
                  ⟨(Finset.mem_inter.mp hp0).2, Finset.insert_subset_iff.mpr ⟨(Finset.mem_inter.mp hp1).2, Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hp2).2⟩⟩
                have h3 : 3 ≤ u.card := by
                  have hc3 := Finset.card_le_card hsub
                  rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12] at hc3; exact hc3
                have := (hM1_mem u hum).2.1; omega
              · obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp hr2
                have hvm := (Finset.mem_erase.mp hv').2
                obtain ⟨p0, hp0⟩ := strip02 hx0 hvm hrx
                obtain ⟨p1, hp1⟩ := strip02 hy1m hvm (by rw [Finset.inter_comm]; exact (Finset.mem_filter.mp hY1).2)
                obtain ⟨p2, hp2⟩ := strip02 hy2m hvm (by rw [Finset.inter_comm]; exact (Finset.mem_filter.mp hY2).2)
                have h01 : p0 ≠ p1 := fun h => Finset.disjoint_left.mp (hM0d x hx0 y1 hy1m hy1x.symm) (Finset.mem_inter.mp hp0).1 (h ▸ (Finset.mem_inter.mp hp1).1)
                have h02 : p0 ≠ p2 := fun h => Finset.disjoint_left.mp (hM0d x hx0 y2 hy2m hy2x.symm) (Finset.mem_inter.mp hp0).1 (h ▸ (Finset.mem_inter.mp hp2).1)
                have h12 : p1 ≠ p2 := fun h => Finset.disjoint_left.mp (hM0d y1 hy1m y2 hy2m hy12) (Finset.mem_inter.mp hp1).1 (h ▸ (Finset.mem_inter.mp hp2).1)
                have hsub : ({p0, p1, p2} : Finset (Fin 13)) ⊆ v := Finset.insert_subset_iff.mpr
                  ⟨(Finset.mem_inter.mp hp0).2, Finset.insert_subset_iff.mpr ⟨(Finset.mem_inter.mp hp1).2, Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hp2).2⟩⟩
                have h3 : 3 ≤ v.card := by
                  have hc3 := Finset.card_le_card hsub
                  rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12] at hc3; exact hc3
                have := (hM2_mem v hvm).2.1; omega
            -- Hall from L0' (size 3) into R' (size 4)!
            have hh34 : ∀ Y ⊆ L0', Y.card ≤ (R'.filter fun r => ∃ y ∈ Y, Disjoint y r).card := by
              intro Y hY
              by_cases hY0 : Y.card = 0
              · omega
              · by_cases hY1 : Y.card = 1
                · obtain ⟨By, hByY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
                  obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp (hY hByY)
                  have hy0 := (Finset.mem_erase.mp hy').2
                  -- By hy_bad, y is disjoint from at least one of u1, u2, v1, v2!
                  have hnotall : ¬ ((y ∩ u1).Nonempty ∧ (y ∩ u2).Nonempty ∧ (y ∩ v1).Nonempty ∧ (y ∩ v2).Nonempty) :=
                    fun ⟨h1, h2, h3, h4⟩ => Finset.not_nonempty_iff_eq_empty.mpr (hy_bad y hy' h1 h2 h3) h4
                  have hexr : ∃ r ∈ R', Disjoint (insert a0 y) r := by
                    by_cases h1 : (y ∩ u1).Nonempty
                    · by_cases h2 : (y ∩ u2).Nonempty
                      · by_cases h3 : (y ∩ v1).Nonempty
                        · have h4 : ¬ (y ∩ v2).Nonempty := fun h4 => hnotall ⟨h1, h2, h3, h4⟩
                          exact ⟨insert a2 v2, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv2'),
                            hdisj_ins02 y hy0 v2 hv2 (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h4))⟩
                        · exact ⟨insert a2 v1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv1'),
                            hdisj_ins02 y hy0 v1 hv1 (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h3))⟩
                      · exact ⟨insert a1 u2, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu2'),
                          hdisj_ins01 y hy0 u2 hu2 (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h2))⟩
                    · exact ⟨insert a1 u1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu1'),
                        hdisj_ins01 y hy0 u1 hu1 (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h1))⟩
                  obtain ⟨r, hr, hdr⟩ := hexr
                  have hpos : 0 < (R'.filter fun r => ∃ y ∈ Y, Disjoint y r).card :=
                    Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, insert a0 y, hByY, hdr⟩⟩
                  omega
                · -- |Y| >= 2: EVERY r in R' hits <= 1 of L0', so is disjoint from >= 1 of Y -> ALL 4 of R' are in N(Y)!
                  have hall : R'.filter (fun r => ∃ y ∈ Y, Disjoint y r) = R' := by
                    ext r; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hr
                    have hle1 := hhit1 r hr
                    have hne : (Y \ L0'.filter fun y => (y ∩ r).Nonempty).Nonempty := by
                      refine Finset.card_pos.mp ?_
                      have := Finset.card_sdiff_add_card_inter Y (L0'.filter fun y => (y ∩ r).Nonempty)
                      have hle : (Y ∩ L0'.filter fun y => (y ∩ r).Nonempty).card ≤ 1 :=
                        (Finset.card_le_card Finset.inter_subset_right).trans hle1
                      omega
                    obtain ⟨y, hy⟩ := hne
                    have hyY := (Finset.mem_sdiff.mp hy).1
                    have hynot := (Finset.mem_sdiff.mp hy).2
                    refine ⟨y, hyY, Finset.disjoint_iff_inter_eq_empty.mpr ?_⟩
                    by_contra hne'
                    exact hynot (Finset.mem_filter.mpr ⟨hY hyY, Finset.nonempty_iff_ne_empty.mpr hne'⟩)
                  rw [hall, hR'c]; have := Finset.card_le_card hY; omega
            obtain ⟨g, hg_mem, hg_inj⟩ := hall_matching L0' R' Disjoint (fun X hX => by convert hh34 X hX)
            -- Leftover 1 block r0 in R' \ L0'.image g gets its own singleton color; {insert a0 x, insert a1 f1, insert a2 f2} gets color 4!
            have hrem_c : (R' \ L0'.image g).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (fun r hr => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr; exact (hg_mem y hy).1),
                Finset.card_image_of_injOn hg_inj, hR'c, hL0'c]
            obtain ⟨r0, hr0_eq⟩ := Finset.card_eq_one.mp hrem_c
            let e3 : L0' ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hL0'c])
            let c5 : Fin 5 → Finset (Finset (Fin 13)) := fun i =>
              if hi : i.1 < 3 then {(e3.symm ⟨i.1, hi⟩).1, g (e3.symm ⟨i.1, hi⟩).1}
              else if i.1 = 3 then {r0}
              else {insert a0 x, insert a1 f1, insert a2 f2}
            apply hno6
            refine col6_of_five_classes hA c5 ?_ ?_
            · intro B hB
              rw [hpart] at hB
              rcases Finset.mem_union.mp hB with h01 | h2
              · rcases Finset.mem_union.mp h01 with h0 | h1
                · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h0
                  by_cases hex : e = x
                  · exact ⟨⟨4, by decide⟩, by simp [c5, hex]⟩
                  · have heL : insert a0 e ∈ L0' := Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hex, he⟩)
                    refine ⟨⟨(e3 ⟨insert a0 e, heL⟩).1, by omega⟩, ?_⟩
                    simp [c5, (e3 ⟨insert a0 e, heL⟩).2]
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
                  by_cases huf : u = f1
                  · exact ⟨⟨4, by decide⟩, by simp [c5, huf]⟩
                  · have huR : insert a1 u ∈ R' := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨huf, hu⟩))
                    by_cases him : insert a1 u ∈ L0'.image g
                    · obtain ⟨y, hy, hgy⟩ := Finset.mem_image.mp him
                      refine ⟨⟨(e3 ⟨y, hy⟩).1, by omega⟩, ?_⟩
                      simp [c5, (e3 ⟨y, hy⟩).2, hgy]
                    · have : insert a1 u = r0 := Finset.mem_singleton.mp (hr0_eq ▸ Finset.mem_sdiff.mpr ⟨huR, him⟩)
                      exact ⟨⟨3, by decide⟩, by simp [c5, this]⟩
              · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h2
                by_cases hvf : v = f2
                · exact ⟨⟨4, by decide⟩, by simp [c5, hvf]⟩
                · have hvR : insert a2 v ∈ R' := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hvf, hv⟩))
                  by_cases him : insert a2 v ∈ L0'.image g
                  · obtain ⟨y, hy, hgy⟩ := Finset.mem_image.mp him
                    refine ⟨⟨(e3 ⟨y, hy⟩).1, by omega⟩, ?_⟩
                    simp [c5, (e3 ⟨y, hy⟩).2, hgy]
                  · have : insert a2 v = r0 := Finset.mem_singleton.mp (hr0_eq ▸ Finset.mem_sdiff.mpr ⟨hvR, him⟩)
                    exact ⟨⟨3, by decide⟩, by simp [c5, this]⟩
            · intro i B1 hB1 B2 hB2 hne
              dsimp only [c5] at hB1 hB2
              split_ifs at hB1 hB2 with h1 h2
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hB1 hB2
                rcases hB1 with rfl | rfl <;> rcases hB2 with rfl | rfl
                · exact (hne rfl).elim
                · exact (hg_mem _ (e3.symm ⟨i.1, h1⟩).2).2
                · exact (hg_mem _ (e3.symm ⟨i.1, h1⟩).2).2.symm
                · exact (hne rfl).elim
              · simp only [Finset.mem_singleton] at hB1 hB2; exact (hne (hB1.trans hB2.symm)).elim
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hB1 hB2
                rcases hB1 with rfl | rfl | rfl <;> rcases hB2 with rfl | rfl | rfl
                · exact (hne rfl).elim
                · exact hdisj_ins01 x hx0 f1 hf1 hxf1
                · exact hdisj_ins02 x hx0 f2 hf2 hxf2
                · exact (hdisj_ins01 x hx0 f1 hf1 hxf1).symm
                · exact (hne rfl).elim
                · exact hdisj_ins12 f1 hf1 f2 hf2 hf12
                · exact (hdisj_ins02 x hx0 f2 hf2 hxf2).symm
                · exact (hdisj_ins12 f1 hf1 f2 hf2 hf12).symm
                · exact (hne rfl).elim
        · -- |X| = 3 -> |Bad| >= 2 (x1 != x2 in M0 hitting all 3 of X -> K_4 - e)!
          have hX3 : X.card = 3 := by have := Finset.card_le_card hXR'; omega
          have hBad2 : 2 ≤ Bad.card := by omega
          obtain ⟨B1, hB1, B2, hB2, hB12⟩ := Finset.one_lt_card.mp (by omega : 1 < Bad.card)
          obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB1).1
          obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB2).1
          have hx12 : x1 ≠ x2 := fun h => hB12 (by rw [h])
          let X1 := X ∩ L1'; let X2 := X ∩ L2'
          have hXeq : X1 ∪ X2 = X := by
            ext z; simp only [X1, X2, Finset.mem_union, Finset.mem_inter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hz; rcases Finset.mem_union.mp (hXR' hz) with h1 | h2
              · exact Or.inl ⟨hz, h1⟩
              · exact Or.inr ⟨hz, h2⟩
          have hXsum : X1.card + X2.card = 3 := by
            rw [← Finset.card_union_of_disjoint (hL12'_disj.mono Finset.inter_subset_right Finset.inter_subset_right), hXeq, hX3]
          have hX1le : X1.card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
          have hX2le : X2.card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
          have hsub_of_hit : ∀ {e : Finset (Fin 13)}, e.card = 2 → (x1 ∩ e).Nonempty → (x2 ∩ e).Nonempty → e ⊆ x1 ∪ x2 := by
            intro e he2 h1 h2
            obtain ⟨p, hp⟩ := h1; obtain ⟨q, hq⟩ := h2
            have hpq : p ≠ q := fun h => Finset.disjoint_left.mp (hM0d x1 hx1 x2 hx2 hx12) (Finset.mem_inter.mp hp).1 (h ▸ (Finset.mem_inter.mp hq).1)
            have heq : ({p, q} : Finset (Fin 13)) = e := Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨(Finset.mem_inter.mp hp).2, Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hq).2⟩)
              (by rw [Finset.card_pair hpq, he2])
            rw [← heq]; exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hp).1, Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (Finset.mem_inter.mp hq).1)⟩
          by_cases hX1c : X1.card = 2
          · right; left
            obtain ⟨U1, hU1, U2, hU2, hU12⟩ := Finset.one_lt_card.mp (by omega : 1 < X1.card)
            obtain ⟨u1, hu1', rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hU1).2
            obtain ⟨u2, hu2', rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hU2).2
            have hu12 : u1 ≠ u2 := fun h => hU12 (by rw [h])
            obtain ⟨V1, hV1⟩ := Finset.card_pos.mp (by omega : 0 < X2.card)
            obtain ⟨v1, hv1', rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hV1).2
            have hu1 := (Finset.mem_erase.mp hu1').2; have hu2 := (Finset.mem_erase.mp hu2').2
            have hv1 := (Finset.mem_erase.mp hv1').2
            have hW1 := union_eq_of_hit_both (hM0_mem x1 hx1).2.1 (hM0_mem x2 hx2).2.1 (hM0d x1 hx1 x2 hx2 hx12)
              (hM1_mem u1 hu1).2.1 (hM1_mem u2 hu2).2.1 (hM1d u1 hu1 u2 hu2 hu12)
              (strip01 hx1 hu1 ((Finset.mem_filter.mp hB1).2 _ (Finset.mem_inter.mp hU1).1))
              (strip01 hx1 hu2 ((Finset.mem_filter.mp hB1).2 _ (Finset.mem_inter.mp hU2).1))
              (strip01 hx2 hu1 ((Finset.mem_filter.mp hB2).2 _ (Finset.mem_inter.mp hU1).1))
              (strip01 hx2 hu2 ((Finset.mem_filter.mp hB2).2 _ (Finset.mem_inter.mp hU2).1))
            have hv1sub := hsub_of_hit (hM2_mem v1 hv1).2.1
              (strip02 hx1 hv1 ((Finset.mem_filter.mp hB1).2 _ (Finset.mem_inter.mp hV1).1))
              (strip02 hx2 hv1 ((Finset.mem_filter.mp hB2).2 _ (Finset.mem_inter.mp hV1).1))
            exact ⟨x1, hx1, x2, hx2, u1, hu1', u2, hu2', v1, hv1', hx12, hu12, hW1, hv1sub⟩
          · right; right
            have hX2c : X2.card = 2 := by omega
            obtain ⟨V1, hV1, V2, hV2, hV12⟩ := Finset.one_lt_card.mp (by omega : 1 < X2.card)
            obtain ⟨v1, hv1', rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hV1).2
            obtain ⟨v2, hv2', rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hV2).2
            have hv12 : v1 ≠ v2 := fun h => hV12 (by rw [h])
            obtain ⟨U1, hU1⟩ := Finset.card_pos.mp (by omega : 0 < X1.card)
            obtain ⟨u1, hu1', rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hU1).2
            have hv1 := (Finset.mem_erase.mp hv1').2; have hv2 := (Finset.mem_erase.mp hv2').2
            have hu1 := (Finset.mem_erase.mp hu1').2
            have hW2 := union_eq_of_hit_both (hM0_mem x1 hx1).2.1 (hM0_mem x2 hx2).2.1 (hM0d x1 hx1 x2 hx2 hx12)
              (hM2_mem v1 hv1).2.1 (hM2_mem v2 hv2).2.1 (hM2d v1 hv1 v2 hv2 hv12)
              (strip02 hx1 hv1 ((Finset.mem_filter.mp hB1).2 _ (Finset.mem_inter.mp hV1).1))
              (strip02 hx1 hv2 ((Finset.mem_filter.mp hB1).2 _ (Finset.mem_inter.mp hV2).1))
              (strip02 hx2 hv1 ((Finset.mem_filter.mp hB2).2 _ (Finset.mem_inter.mp hV1).1))
              (strip02 hx2 hv2 ((Finset.mem_filter.mp hB2).2 _ (Finset.mem_inter.mp hV2).1))
            have hu1sub := hsub_of_hit (hM1_mem u1 hu1).2.1
              (strip01 hx1 hu1 ((Finset.mem_filter.mp hB1).2 _ (Finset.mem_inter.mp hU1).1))
              (strip01 hx2 hu1 ((Finset.mem_filter.mp hB2).2 _ (Finset.mem_inter.mp hU1).1))
            exact ⟨x1, hx1, x2, hx2, v1, hv1', v2, hv2', u1, hu1', hx12, hv12, hW2, hu1sub⟩
    -- Pick ANY disjoint (f1, f2) in M1 x M2!
    obtain ⟨f10, hf10⟩ := Finset.card_pos.mp (by omega : 0 < M1.card)
    have hdisj_f2 : 1 ≤ (M2.filter fun v => Disjoint v f10).card := by
      have := card_disj_matching_ge hM2d (hM1_mem f10 hf10).2.1; omega
    obtain ⟨f20, hf20f⟩ := Finset.card_pos.mp hdisj_f2
    rcases h433_step f10 hf10 f20 (Finset.mem_filter.mp hf20f).1 (Finset.mem_filter.mp hf20f).2.symm with
      hK7 | hK4e1 | hK4e2
    · exact hK7
    · -- Got K_4 - e: x1, x2 in M0, u1, u2 in M1, v1 in M2 with x1 ∪ x2 = u1 ∪ u2 and v1 ⊆ x1 ∪ x2!
      -- Pick u3 = unique third edge of M1 (disjoint from u1 ∪ u2 ⊇ v1!), and run h433_step on (u3, v1)!
      rcases hK4e1 with ⟨x1, hx1, x2, hx2, u1, hu1', u2, hu2', v1, hv1', hx12, hu12, hW, hv1sub⟩
      have hu1 := (Finset.mem_erase.mp hu1').2; have hu2 := (Finset.mem_erase.mp hu2').2
      have hv1 := (Finset.mem_erase.mp hv1').2
      have hu3_ex : ((M1.erase u1).erase u2).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, hu2⟩), Finset.card_erase_of_mem hu1, hc1]
      obtain ⟨u3, hu3eq⟩ := Finset.card_eq_one.mp hu3_ex
      have hu3m : u3 ∈ (M1.erase u1).erase u2 := by rw [hu3eq]; exact Finset.mem_singleton_self u3
      have hu3 : u3 ∈ M1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3m).2).2
      have hu31 : u3 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3m).2).1
      have hu32 : u3 ≠ u2 := (Finset.mem_erase.mp hu3m).1
      have hu3v1 : Disjoint u3 v1 := (Finset.disjoint_union_right.mpr ⟨hM1d u3 hu3 u1 hu1 hu31, hM1d u3 hu3 u2 hu2 hu32⟩).mono_right (hW ▸ hv1sub)
      have hM1_er_u3 : M1.erase u3 = {u1, u2} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨hu31.symm, hu1⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hu32.symm, hu2⟩)⟩)
          (by rw [Finset.card_pair hu12, Finset.card_erase_of_mem hu3, hc1])).symm
      rcases h433_step u3 hu3 v1 hv1 hu3v1 with hK7 | h1 | h2
      · exact hK7
      · rcases h1 with ⟨a1', ha1', a2', ha2', c1', hc1', c2', hc2', w1, hw1', ha12', hc12', hWa, hw1sub⟩
        -- {c1', c2'} = M1.erase u3 = {u1, u2}, so a1' ∪ a2' = u1 ∪ u2 = x1 ∪ x2 and w1 ∈ M2.erase v1 has w1 ⊆ x1 ∪ x2!
        have hc_eq : c1' ∪ c2' = u1 ∪ u2 := by
          rw [hM1_er_u3] at hc1' hc2'; simp only [Finset.mem_insert, Finset.mem_singleton] at hc1' hc2'
          rcases hc1' with rfl | rfl <;> rcases hc2' with rfl | rfl
          · exact (hc12' rfl).elim
          · rfl
          · exact Finset.union_comm _ _
          · exact (hc12' rfl).elim
        have hw1m := (Finset.mem_erase.mp hw1').2; have hw1ne := (Finset.mem_erase.mp hw1').1
        have hw1subW : w1 ⊆ x1 ∪ x2 := (hWa.trans (hc_eq.trans hW.symm)) ▸ hw1sub
        have hW2 : x1 ∪ x2 = v1 ∪ w1 :=
          (Finset.eq_of_subset_of_card_le (Finset.union_subset hv1sub hw1subW)
            (by rw [Finset.card_union_of_disjoint (hM0d x1 hx1 x2 hx2 hx12),
                    Finset.card_union_of_disjoint (hM2d v1 hv1 w1 hw1m hw1ne.symm),
                    (hM0_mem x1 hx1).2.1, (hM0_mem x2 hx2).2.1, (hM2_mem v1 hv1).2.1, (hM2_mem w1 hw1m).2.1])).symm
        exact exists_K7_of_K4 ha01 ha02 ha12 hA hM0_mem hM1_mem hM2_mem hM01 hM02 hM12
          hx1 hx2 hx12 (hM0d x1 hx1 x2 hx2 hx12) hu1 hu2 hu12 (hM1d u1 hu1 u2 hu2 hu12)
          hv1 hw1m hw1ne.symm (hM2d v1 hv1 w1 hw1m hw1ne.symm) hW hW2
      · rcases h2 with ⟨a1', ha1', a2', ha2', w1, hw1', w2, hw2', c1', hc1', ha12', hw12', hWa, hc1sub⟩
        -- c1' ∈ M1.erase u3 = {u1, u2}, so c1' ⊆ x1 ∪ x2 = u1 ∪ u2 AND c1' ⊆ a1' ∪ a2' = w1 ∪ w2!
        -- Meanwhile w1, w2 ∈ M2.erase v1 are BOTH disjoint from v1 (⊆ x1 ∪ x2), so (w1 ∪ w2) ∩ (x1 ∪ x2) has <= 2 points!
        -- Actually c1' ⊆ (x1 ∪ x2) ∩ (w1 ∪ w2) and v1 ⊆ x1 ∪ x2 is disjoint from w1 ∪ w2 -> (x1 ∪ x2) = c1' ∪ v1!
        -- IMPOSSIBLE because c1' ∪ v1 has size 4, wait: c1' = u1 or u2, AND v1 hits BOTH u1 and u2 (since v1 ⊆ u1 ∪ u2 and v1 != u1, u2)!
        exfalso
        have hw1m := (Finset.mem_erase.mp hw1').2; have hw2m := (Finset.mem_erase.mp hw2').2
        have hw1ne := (Finset.mem_erase.mp hw1').1; have hw2ne := (Finset.mem_erase.mp hw2').1
        have hdv1 : Disjoint v1 (w1 ∪ w2) := Finset.disjoint_union_right.mpr
          ⟨hM2d v1 hv1 w1 hw1m hw1ne.symm, hM2d v1 hv1 w2 hw2m hw2ne.symm⟩
        have hdc1v1 : Disjoint c1' v1 := (hdv1.mono_right (hWa ▸ hc1sub)).symm
        rw [hM1_er_u3] at hc1'; simp only [Finset.mem_insert, Finset.mem_singleton] at hc1'
        rcases hc1' with rfl | rfl
        · have hv1_u2 : v1 ⊆ u2 := fun z hz => (Finset.mem_union.mp ((hW ▸ hv1sub) hz)).resolve_left (Finset.disjoint_right.mp hdc1v1 hz)
          have heq : v1 = u2 := Finset.eq_of_subset_of_card_le hv1_u2 (by rw [(hM2_mem v1 hv1).2.1, (hM1_mem u2 hu2).2.1])
          exact Finset.disjoint_left.mp hM12 hu2 (heq ▸ hv1)
        · have hv1_u1 : v1 ⊆ u1 := fun z hz => (Finset.mem_union.mp ((hW ▸ hv1sub) hz)).resolve_right (Finset.disjoint_right.mp hdc1v1 hz)
          have heq : v1 = u1 := Finset.eq_of_subset_of_card_le hv1_u1 (by rw [(hM2_mem v1 hv1).2.1, (hM1_mem u1 hu1).2.1])
          exact Finset.disjoint_left.mp hM12 hu1 (heq ▸ hv1)
    · -- Symmetric K_4 - e: x1, x2 in M0, v1, v2 in M2, u1 in M1 with x1 ∪ x2 = v1 ∪ v2 and u1 ⊆ x1 ∪ x2!
      -- Pick v3 = unique third edge of M2 (disjoint from v1 ∪ v2 ⊇ u1!), run h433_step on (u1, v3)!
      rcases hK4e2 with ⟨x1, hx1, x2, hx2, v1, hv1', v2, hv2', u1, hu1', hx12, hv12, hW, hu1sub⟩
      have hv1 := (Finset.mem_erase.mp hv1').2; have hv2 := (Finset.mem_erase.mp hv2').2
      have hu1 := (Finset.mem_erase.mp hu1').2
      have hv3_ex : ((M2.erase v1).erase v2).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv12.symm, hv2⟩), Finset.card_erase_of_mem hv1, hc2]
      obtain ⟨v3, hv3eq⟩ := Finset.card_eq_one.mp hv3_ex
      have hv3m : v3 ∈ (M2.erase v1).erase v2 := by rw [hv3eq]; exact Finset.mem_singleton_self v3
      have hv3 : v3 ∈ M2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv3m).2).2
      have hv31 : v3 ≠ v1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv3m).2).1
      have hv32 : v3 ≠ v2 := (Finset.mem_erase.mp hv3m).1
      have hu1v3 : Disjoint u1 v3 := ((Finset.disjoint_union_right.mpr ⟨hM2d v3 hv3 v1 hv1 hv31, hM2d v3 hv3 v2 hv2 hv32⟩).mono_right (hW ▸ hu1sub)).symm
      have hM2_er_v3 : M2.erase v3 = {v1, v2} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨hv31.symm, hv1⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hv32.symm, hv2⟩)⟩)
          (by rw [Finset.card_pair hv12, Finset.card_erase_of_mem hv3, hc2])).symm
      rcases h433_step u1 hu1 v3 hv3 hu1v3 with hK7 | h1 | h2
      · exact hK7
      · rcases h1 with ⟨a1', ha1', a2', ha2', w1, hw1', w2, hw2', c1', hc1', ha12', hw12', hWa, hc1sub⟩
        exfalso
        have hw1m := (Finset.mem_erase.mp hw1').2; have hw2m := (Finset.mem_erase.mp hw2').2
        have hw1ne := (Finset.mem_erase.mp hw1').1; have hw2ne := (Finset.mem_erase.mp hw2').1
        have hdu1 : Disjoint u1 (w1 ∪ w2) := Finset.disjoint_union_right.mpr
          ⟨hM1d u1 hu1 w1 hw1m hw1ne.symm, hM1d u1 hu1 w2 hw2m hw2ne.symm⟩
        have hdc1u1 : Disjoint c1' u1 := (hdu1.mono_right (hWa ▸ hc1sub)).symm
        rw [hM2_er_v3] at hc1'; simp only [Finset.mem_insert, Finset.mem_singleton] at hc1'
        rcases hc1' with rfl | rfl
        · have hu1_v2 : u1 ⊆ v2 := fun z hz => (Finset.mem_union.mp ((hW ▸ hu1sub) hz)).resolve_left (Finset.disjoint_right.mp hdc1u1 hz)
          have heq : u1 = v2 := Finset.eq_of_subset_of_card_le hu1_v2 (by rw [(hM1_mem u1 hu1).2.1, (hM2_mem v2 hv2).2.1])
          exact Finset.disjoint_left.mp hM12 hu1 (heq ▸ hv2)
        · have hu1_v1 : u1 ⊆ v1 := fun z hz => (Finset.mem_union.mp ((hW ▸ hu1sub) hz)).resolve_right (Finset.disjoint_right.mp hdc1u1 hz)
          have heq : u1 = v1 := Finset.eq_of_subset_of_card_le hu1_v1 (by rw [(hM1_mem u1 hu1).2.1, (hM2_mem v1 hv1).2.1])
          exact Finset.disjoint_left.mp hM12 hu1 (heq ▸ hv1)
      · rcases h2 with ⟨a1', ha1', a2', ha2', c1', hc1', c2', hc2', w1, hw1', ha12', hc12', hWa, hw1sub⟩
        have hc_eq : c1' ∪ c2' = v1 ∪ v2 := by
          rw [hM2_er_v3] at hc1' hc2'; simp only [Finset.mem_insert, Finset.mem_singleton] at hc1' hc2'
          rcases hc1' with rfl | rfl <;> rcases hc2' with rfl | rfl
          · exact (hc12' rfl).elim
          · rfl
          · exact Finset.union_comm _ _
          · exact (hc12' rfl).elim
        have hw1m := (Finset.mem_erase.mp hw1').2; have hw1ne := (Finset.mem_erase.mp hw1').1
        have hw1subW : w1 ⊆ x1 ∪ x2 := (hWa.trans (hc_eq.trans hW.symm)) ▸ hw1sub
        have hW1 : x1 ∪ x2 = u1 ∪ w1 :=
          (Finset.eq_of_subset_of_card_le (Finset.union_subset hu1sub hw1subW)
            (by rw [Finset.card_union_of_disjoint (hM0d x1 hx1 x2 hx2 hx12),
                    Finset.card_union_of_disjoint (hM1d u1 hu1 w1 hw1m hw1ne.symm),
                    (hM0_mem x1 hx1).2.1, (hM0_mem x2 hx2).2.1, (hM1_mem u1 hu1).2.1, (hM1_mem w1 hw1m).2.1])).symm
        exact exists_K7_of_K4 ha01 ha02 ha12 hA hM0_mem hM1_mem hM2_mem hM01 hM02 hM12
          hx1 hx2 hx12 (hM0d x1 hx1 x2 hx2 hx12) hu1 hw1m hw1ne.symm (hM1d u1 hu1 w1 hw1m hw1ne.symm)
          hv1 hv2 hv12 (hM2d v1 hv1 v2 hv2 hv12) hW1 hW

set_option maxHeartbeats 800000 in
lemma exists_K7_of_card11
    {L3 H0 : Finset (Finset (Fin 13))}
    (hHL3 : H0 ⊆ L3)
    (hL3 : ∀ a ∈ L3, 3 ≤ a.card)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : ∑ a ∈ L3, (a.card * (a.card - 1) - 2) ≤ 46)
    (hcrit : IsCrit 7 H0)
    (hH11 : H0.card = 11)
    (hu1 : 1 ≤ (univBlocks H0).card) :
    ∃ F ⊆ L3, F.card = 7 ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty := by
  have hall3 := all_card_three_of_card11 hHL3 hL3 hcost (by omega)
  obtain ⟨A, hAU⟩ := Finset.card_pos.mp (by omega : 0 < (univBlocks H0).card)
  have hAH : A ∈ H0 := (Finset.mem_filter.mp hAU).1
  have hAuniv := (Finset.mem_filter.mp hAU).2
  have hAc3 : A.card = 3 := hall3 A hAH
  -- Write A = {a0, a1, a2}.
  obtain ⟨a0, a1, a2, ha01, ha02, ha12, hAeq⟩ := Finset.card_eq_three.mp hAc3
  subst hAeq
  -- Partition H0.erase A into 3 matchings M_0, M_1, M_2 by which point of {a0, a1, a2} each block contains.
  let mkM : Fin 13 → Finset (Finset (Fin 13)) := fun a =>
    ((H0.erase {a0, a1, a2}).filter fun B => a ∈ B).image fun B => B.erase a
  let P0 := mkM a0; let P1 := mkM a1; let P2 := mkM a2
  have hP_prop : ∀ a ∈ ({a0, a1, a2} : Finset (Fin 13)),
      (∀ e ∈ mkM a, insert a e ∈ H0 ∧ e.card = 2 ∧ a0 ∉ e ∧ a1 ∉ e ∧ a2 ∉ e) ∧
      (∀ x ∈ mkM a, ∀ y ∈ mkM a, x ≠ y → Disjoint x y) ∧
      ((mkM a).image (insert a) = (H0.erase {a0, a1, a2}).filter fun B => a ∈ B) := by
    intro a haA
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp he
      have hBe := Finset.mem_erase.mp (Finset.mem_filter.mp hBf).1
      have haB : a ∈ B := (Finset.mem_filter.mp hBf).2
      have hins : insert a (B.erase a) = B := Finset.insert_erase haB
      have hnotA : ∀ z ∈ ({a0, a1, a2} : Finset (Fin 13)), z ∉ B.erase a := by
        intro z hzA hmem
        have hne_a : z ≠ a := (Finset.mem_erase.mp hmem).1
        have hinB : z ∈ B := (Finset.mem_erase.mp hmem).2
        have hsub : ({z, a} : Finset (Fin 13)) ⊆ B ∩ {a0, a1, a2} :=
          Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hinB, hzA⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨haB, haA⟩)⟩
        have h2 : 2 ≤ (B ∩ {a0, a1, a2}).card := (Finset.card_pair hne_a).symm ▸ Finset.card_le_card hsub
        have := hlin B (hHL3 hBe.2) {a0, a1, a2} (hHL3 hAH) hBe.1; omega
      exact ⟨by rw [hins]; exact hBe.2, by rw [Finset.card_erase_of_mem haB, hall3 B hBe.2],
        hnotA a0 (by simp), hnotA a1 (by simp), hnotA a2 (by simp)⟩
    · intro x hx y hy hxy
      obtain ⟨B1, hB1f, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨B2, hB2f, rfl⟩ := Finset.mem_image.mp hy
      have hB1e := Finset.mem_erase.mp (Finset.mem_filter.mp hB1f).1
      have hB2e := Finset.mem_erase.mp (Finset.mem_filter.mp hB2f).1
      have ha1' := (Finset.mem_filter.mp hB1f).2; have ha2' := (Finset.mem_filter.mp hB2f).2
      have hB12 : B1 ≠ B2 := fun h => hxy (by rw [h])
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have hsub : ({z, a} : Finset (Fin 13)) ⊆ B1 ∩ B2 :=
        Finset.insert_subset_iff.mpr
          ⟨Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hz1).2, (Finset.mem_erase.mp hz2).2⟩,
           Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨ha1', ha2'⟩)⟩
      have h2 : 2 ≤ (B1 ∩ B2).card := (Finset.card_pair (Finset.mem_erase.mp hz1).1).symm ▸ Finset.card_le_card hsub
      have := hlin B1 (hHL3 hB1e.2) B2 (hHL3 hB2e.2) hB12; omega
    · ext B; simp only [mkM, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨B', ⟨hB'e, haB'⟩, rfl⟩, rfl⟩
        rw [Finset.insert_erase haB']; exact ⟨hB'e, haB'⟩
      · rintro ⟨hBe, haB⟩
        exact ⟨B.erase a, ⟨B, ⟨hBe, haB⟩, rfl⟩, Finset.insert_erase haB⟩
  have hP0 := hP_prop a0 (by simp)
  have hP1 := hP_prop a1 (by simp)
  have hP2 := hP_prop a2 (by simp)
  have hP_disj : ∀ {x y : Fin 13}, x ∈ ({a0, a1, a2} : Finset (Fin 13)) → y ∈ ({a0, a1, a2} : Finset (Fin 13)) →
      x ≠ y → Disjoint (mkM x) (mkM y) := by
    intro x y hx hy hxy
    rw [Finset.disjoint_left]; intro e he1 he2
    have h1 := (hP_prop x hx).1 e he1; have h2 := (hP_prop y hy).1 e he2
    have hne : insert x e ≠ insert y e := by
      intro heq
      have hx' : x ∈ insert y e := heq ▸ Finset.mem_insert_self x e
      have hxe : x ∈ e := (Finset.mem_insert.mp hx').resolve_left hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h1.2.2.1 hxe
      · exact h1.2.2.2.1 hxe
      · exact h1.2.2.2.2 hxe
    have hsub : e ⊆ insert x e ∩ insert y e := Finset.subset_inter (Finset.subset_insert _ _) (Finset.subset_insert _ _)
    have h2c : 2 ≤ (insert x e ∩ insert y e).card := h1.2.1 ▸ Finset.card_le_card hsub
    have := hlin (insert x e) (hHL3 h1.1) (insert y e) (hHL3 h2.1) hne; omega
  have hP01 := hP_disj (by simp) (by simp) ha01
  have hP02 := hP_disj (by simp) (by simp) ha02
  have hP12 := hP_disj (by simp) (by simp) ha12
  have hpart_all : H0.erase {a0, a1, a2} =
      (P0.image (insert a0)) ∪ (P1.image (insert a1)) ∪ (P2.image (insert a2)) := by
    rw [hP0.2.2, hP1.2.2, hP2.2.2]
    ext B; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hBe
      have hBe' := Finset.mem_erase.mp hBe
      obtain ⟨x, hx⟩ := hAuniv B hBe'.2 hBe'.1
      have hxA := (Finset.mem_inter.mp hx).1; have hxB := (Finset.mem_inter.mp hx).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨hBe, hxB⟩)
      · exact Or.inl (Or.inr ⟨hBe, hxB⟩)
      · exact Or.inr ⟨hBe, hxB⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hcard_le5 : ∀ a ∈ ({a0, a1, a2} : Finset (Fin 13)), (mkM a).card ≤ 5 := by
    intro a ha
    have hhp := hP_prop a ha
    have hpw : (mkM a : Set (Finset (Fin 13))).PairwiseDisjoint id := fun x hx y hy hxy => hhp.2.1 x hx y hy hxy
    have hsub : (mkM a).biUnion id ⊆ Finset.univ \ ({a0, a1, a2} : Finset (Fin 13)) := by
      intro z hz; obtain ⟨e, he, hze⟩ := Finset.mem_biUnion.mp hz
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => (hhp.1 e he).2.2.1 (h ▸ hze),
             fun h => (hhp.1 e he).2.2.2.1 (h ▸ hze),
             fun h => (hhp.1 e he).2.2.2.2 (h ▸ hze)⟩
    have hle10 : ((mkM a).biUnion id).card ≤ 10 := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hAc3]
    rw [Finset.card_biUnion hpw] at hle10
    simp only [id] at hle10
    have h2 : ∑ e ∈ mkM a, e.card = 2 * (mkM a).card := by
      calc ∑ e ∈ mkM a, e.card = ∑ _e ∈ mkM a, 2 := Finset.sum_congr rfl fun e he => (hhp.1 e he).2.1
        _ = 2 * (mkM a).card := by simp [mul_comm]
    omega
  have hsum10 : P0.card + P1.card + P2.card = 10 := by
    have hinj : ∀ a ∈ ({a0, a1, a2} : Finset (Fin 13)), Set.InjOn (insert a) (mkM a : Set (Finset (Fin 13))) := by
      intro a ha x hx y hy heq
      have hhp := hP_prop a ha
      have hna : ∀ e ∈ mkM a, a ∉ e := fun e he => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact (hhp.1 e he).2.2.1
        · exact (hhp.1 e he).2.2.2.1
        · exact (hhp.1 e he).2.2.2.2
      ext z; have := Finset.ext_iff.mp heq z; simp only [Finset.mem_insert] at this
      constructor <;> intro hz
      · exact (this.mp (Or.inr hz)).resolve_left (fun h => hna x hx (h ▸ hz))
      · exact (this.mpr (Or.inr hz)).resolve_left (fun h => hna y hy (h ▸ hz))
    have hd_img : ∀ {x y : Fin 13}, x ∈ ({a0, a1, a2} : Finset (Fin 13)) → y ∈ ({a0, a1, a2} : Finset (Fin 13)) →
        x ≠ y → Disjoint ((mkM x).image (insert x)) ((mkM y).image (insert y)) := by
      intro x y hx hy hxy
      rw [(hP_prop x hx).2.2, (hP_prop y hy).2.2, Finset.disjoint_left]
      intro B h1 h2
      have hBe := Finset.mem_erase.mp (Finset.mem_filter.mp h1).1
      have hsub : ({x, y} : Finset (Fin 13)) ⊆ B ∩ {a0, a1, a2} :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, hx⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h2).2, hy⟩)⟩
      have h2c : 2 ≤ (B ∩ {a0, a1, a2}).card := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
      have := hlin B (hHL3 hBe.2) {a0, a1, a2} (hHL3 hAH) hBe.1; omega
    have hc10 : (H0.erase {a0, a1, a2}).card = 10 := by rw [Finset.card_erase_of_mem hAH, hH11]
    rw [hpart_all, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hd_img (by simp) (by simp) ha02, hd_img (by simp) (by simp) ha12⟩),
      Finset.card_union_of_disjoint (hd_img (by simp) (by simp) ha01),
      Finset.card_image_of_injOn (hinj a0 (by simp)),
      Finset.card_image_of_injOn (hinj a1 (by simp)),
      Finset.card_image_of_injOn (hinj a2 (by simp))] at hc10
    exact hc10
  have hlinH0 : ∀ a ∈ H0, ∀ b ∈ H0, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb => hlin a (hHL3 ha) b (hHL3 hb)
  -- Sort (P0, P1, P2) in descending order by cardinality (6 permutations) and apply exists_K7_of_card11_ordered!
  have hrun : ∀ {b0 b1 b2 : Fin 13} {Q0 Q1 Q2 : Finset (Finset (Fin 13))},
      b0 ≠ b1 → b0 ≠ b2 → b1 ≠ b2 → ({b0, b1, b2} : Finset (Fin 13)) = {a0, a1, a2} →
      (∀ e ∈ Q0, insert b0 e ∈ H0 ∧ e.card = 2 ∧ b0 ∉ e ∧ b1 ∉ e ∧ b2 ∉ e) →
      (∀ e ∈ Q1, insert b1 e ∈ H0 ∧ e.card = 2 ∧ b0 ∉ e ∧ b1 ∉ e ∧ b2 ∉ e) →
      (∀ e ∈ Q2, insert b2 e ∈ H0 ∧ e.card = 2 ∧ b0 ∉ e ∧ b1 ∉ e ∧ b2 ∉ e) →
      (∀ x ∈ Q0, ∀ y ∈ Q0, x ≠ y → Disjoint x y) →
      (∀ x ∈ Q1, ∀ y ∈ Q1, x ≠ y → Disjoint x y) →
      (∀ x ∈ Q2, ∀ y ∈ Q2, x ≠ y → Disjoint x y) →
      Disjoint Q0 Q1 → Disjoint Q0 Q2 → Disjoint Q1 Q2 →
      H0.erase {b0, b1, b2} = Q0.image (insert b0) ∪ Q1.image (insert b1) ∪ Q2.image (insert b2) →
      Q0.card + Q1.card + Q2.card = 10 → Q1.card ≤ Q0.card → Q2.card ≤ Q1.card → Q0.card ≤ 5 →
      ∃ F ⊆ L3, F.card = 7 ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty := by
    intro b0 b1 b2 Q0 Q1 Q2 h01 h02 h12 hset h0m h1m h2m h0d h1d h2d hd01 hd02 hd12 hp hs ho1 ho2 hl5
    obtain ⟨F, hFH, hFc, hFcl⟩ := exists_K7_of_card11_ordered hcrit.2.1 hlinH0 h01 h02 h12 (hset.symm ▸ hAH)
      h0m h1m h2m h0d h1d h2d hd01 hd02 hd12 hp hs ho1 ho2 hl5
    exact ⟨F, hFH.trans hHL3, hFc, hFcl⟩
  have h50 : P0.card ≤ 5 := hcard_le5 a0 (by simp)
  have h51 : P1.card ≤ 5 := hcard_le5 a1 (by simp)
  have h52 : P2.card ≤ 5 := hcard_le5 a2 (by simp)
  by_cases h01 : P1.card ≤ P0.card
  · by_cases h12 : P2.card ≤ P1.card
    · exact hrun ha01 ha02 ha12 rfl hP0.1 hP1.1 hP2.1 hP0.2.1 hP1.2.1 hP2.2.1 hP01 hP02 hP12 hpart_all hsum10 h01 h12 h50
    · by_cases h02 : P2.card ≤ P0.card
      · exact hrun (Q0 := P0) (Q1 := P2) (Q2 := P1) ha02 ha01 ha12.symm (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          (fun e he => ⟨(hP0.1 e he).1, (hP0.1 e he).2.1, (hP0.1 e he).2.2.1, (hP0.1 e he).2.2.2.2, (hP0.1 e he).2.2.2.1⟩)
          (fun e he => ⟨(hP2.1 e he).1, (hP2.1 e he).2.1, (hP2.1 e he).2.2.1, (hP2.1 e he).2.2.2.2, (hP2.1 e he).2.2.2.1⟩)
          (fun e he => ⟨(hP1.1 e he).1, (hP1.1 e he).2.1, (hP1.1 e he).2.2.1, (hP1.1 e he).2.2.2.2, (hP1.1 e he).2.2.2.1⟩)
          hP0.2.1 hP2.2.1 hP1.2.1 hP02 hP01 hP12.symm
          (by rw [show ({a0, a2, a1} : Finset (Fin 13)) = {a0, a1, a2} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, hpart_all]; ext B; simp only [Finset.mem_union]; tauto)
          (by omega) h02 (by omega) h50
      · exact hrun (Q0 := P2) (Q1 := P0) (Q2 := P1) ha02.symm ha12.symm ha01 (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          (fun e he => ⟨(hP2.1 e he).1, (hP2.1 e he).2.1, (hP2.1 e he).2.2.2.2, (hP2.1 e he).2.2.1, (hP2.1 e he).2.2.2.1⟩)
          (fun e he => ⟨(hP0.1 e he).1, (hP0.1 e he).2.1, (hP0.1 e he).2.2.2.2, (hP0.1 e he).2.2.1, (hP0.1 e he).2.2.2.1⟩)
          (fun e he => ⟨(hP1.1 e he).1, (hP1.1 e he).2.1, (hP1.1 e he).2.2.2.2, (hP1.1 e he).2.2.1, (hP1.1 e he).2.2.2.1⟩)
          hP2.2.1 hP0.2.1 hP1.2.1 hP02.symm hP12.symm hP01
          (by rw [show ({a2, a0, a1} : Finset (Fin 13)) = {a0, a1, a2} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, hpart_all]; ext B; simp only [Finset.mem_union]; tauto)
          (by omega) (by omega) h01 h52
  · by_cases h02 : P2.card ≤ P0.card
    · exact hrun (Q0 := P1) (Q1 := P0) (Q2 := P2) ha01.symm ha12 ha02 (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        (fun e he => ⟨(hP1.1 e he).1, (hP1.1 e he).2.1, (hP1.1 e he).2.2.2.1, (hP1.1 e he).2.2.1, (hP1.1 e he).2.2.2.2⟩)
        (fun e he => ⟨(hP0.1 e he).1, (hP0.1 e he).2.1, (hP0.1 e he).2.2.2.1, (hP0.1 e he).2.2.1, (hP0.1 e he).2.2.2.2⟩)
        (fun e he => ⟨(hP2.1 e he).1, (hP2.1 e he).2.1, (hP2.1 e he).2.2.2.1, (hP2.1 e he).2.2.1, (hP2.1 e he).2.2.2.2⟩)
        hP1.2.1 hP0.2.1 hP2.2.1 hP01.symm hP12 hP02
        (by rw [show ({a1, a0, a2} : Finset (Fin 13)) = {a0, a1, a2} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, hpart_all]; ext B; simp only [Finset.mem_union]; tauto)
        (by omega) (by omega) h02 h51
    · by_cases h12 : P2.card ≤ P1.card
      · exact hrun (Q0 := P1) (Q1 := P2) (Q2 := P0) ha12 ha01.symm ha02.symm (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          (fun e he => ⟨(hP1.1 e he).1, (hP1.1 e he).2.1, (hP1.1 e he).2.2.2.1, (hP1.1 e he).2.2.2.2, (hP1.1 e he).2.2.1⟩)
          (fun e he => ⟨(hP2.1 e he).1, (hP2.1 e he).2.1, (hP2.1 e he).2.2.2.1, (hP2.1 e he).2.2.2.2, (hP2.1 e he).2.2.1⟩)
          (fun e he => ⟨(hP0.1 e he).1, (hP0.1 e he).2.1, (hP0.1 e he).2.2.2.1, (hP0.1 e he).2.2.2.2, (hP0.1 e he).2.2.1⟩)
          hP1.2.1 hP2.2.1 hP0.2.1 hP12 hP01.symm hP02.symm
          (by rw [show ({a1, a2, a0} : Finset (Fin 13)) = {a0, a1, a2} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, hpart_all]; ext B; simp only [Finset.mem_union]; tauto)
          (by omega) h12 (by omega) h51
      · exact hrun (Q0 := P2) (Q1 := P1) (Q2 := P0) ha12.symm ha02.symm ha01.symm (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          (fun e he => ⟨(hP2.1 e he).1, (hP2.1 e he).2.1, (hP2.1 e he).2.2.2.2, (hP2.1 e he).2.2.2.1, (hP2.1 e he).2.2.1⟩)
          (fun e he => ⟨(hP1.1 e he).1, (hP1.1 e he).2.1, (hP1.1 e he).2.2.2.2, (hP1.1 e he).2.2.2.1, (hP1.1 e he).2.2.1⟩)
          (fun e he => ⟨(hP0.1 e he).1, (hP0.1 e he).2.1, (hP0.1 e he).2.2.2.2, (hP0.1 e he).2.2.2.1, (hP0.1 e he).2.2.1⟩)
          hP2.2.1 hP1.2.1 hP0.2.1 hP12.symm hP02.symm hP01.symm
          (by rw [show ({a2, a1, a0} : Finset (Fin 13)) = {a0, a1, a2} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, hpart_all]; ext B; simp only [Finset.mem_union]; tauto)
          (by omega) (by omega) (by omega) h52

end E19N13H4H2H3

private theorem seven_of_not_six :
    ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    55 ≤ L.card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
    (∀ b ∈ L, b.card ≤ 5) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13 →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ∃ F ⊆ L.filter (fun b => 3 ≤ b.card), F.card = 7 ∧
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty := by
  intro L minimum linear cover total high _ _ noSix
  set L3 := L.filter fun b => 3 ≤ b.card
  have hL3 : ∀ a ∈ L3, 3 ≤ a.card := fun a ha => (Finset.mem_filter.mp ha).2
  have hlin3 : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    linear a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
  have hcost := E19N13H4H2H3.cost_bound L minimum linear cover total
  obtain ⟨H0, hHL3, hcrit⟩ := E19N13H4H2H3.exists_critical (k := 7) (by omega) noSix
  have hHle11 : H0.card ≤ 11 := (Finset.card_le_card hHL3).trans high
  rcases E19N13H4H2H3.crit7_univ_bounds hcrit hHle11 with ⟨h7, hu7⟩ | ⟨h9, hu9⟩ | ⟨h10, hu10⟩ | ⟨h11, hu11⟩
  · refine ⟨H0, hHL3, h7, fun a ha b hb hab => ?_⟩
    have hu_eq : E19N13H4H2H3.univBlocks H0 = H0 :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ H0) (by omega)
    have haU : a ∈ E19N13H4H2H3.univBlocks H0 := hu_eq.symm ▸ ha
    exact (Finset.mem_filter.mp haU).2 b hb hab.symm
  · exact E19N13H4H2H3.exists_K7_of_card9_or_10 hHL3 hL3 hlin3 hcost hcrit (Or.inl ⟨h9, hu9⟩)
  · exact E19N13H4H2H3.exists_K7_of_card9_or_10 hHL3 hL3 hlin3 hcost hcrit (Or.inr ⟨h10, hu10⟩)
  · exact E19N13H4H2H3.exists_K7_of_card11 hHL3 hL3 hlin3 hcost hcrit h11 hu11

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0beee220387bfa34d0e2236b4a1221d4093ea35a/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.H2.R1.H1.lean (via LTS Wiki)

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.H2.R1.H1`

Any linear space on `Fin 13` with `55 <= |L|`, `7 <= |L3| <= 11`, `max|b| <= 5`,
non-5-colorable `L3`, full 13-point support, and a proper 6-coloring of `L3`
admits a proper 13-coloring.

Outline:
1. Pair-budget cost bound, minimum per-color cost `minCost`, and `sumSq`-maximizing
   sorted proper 6-coloring `3 = s_0 <= s_1 <= ... <= s_5 <= 13`.
2. Two-tier Tutte matching lemma via alternating-component swapping (`card_altComp_endpoints_le_two`).
3. Uniform and non-uniform Tutte-Berge degree helpers using `OptMCVCPort.tutte_involution_cover`.
4. Arithmetic and structural helpers for the two tight profiles `(3,4,6,6,6,6)` and `(3,6,6,6,6,6)`.
5. Unified-slack 6-step matching sequence `c = 5, 4, 3, 2, 1, 0` leaving max residual degree
   at most `7` with at most `2` vertices of degree `7`.
6. Final assembly via `E19H4CorePort.color_of_match_absorb_fournier`.
-/

namespace E19N13H4H2H1

open Finset
open scoped Classical

/- ## Section 1: Pair-budget cost bound and `sumSq`-maximal sorted 6-coloring -/

lemma cost_bound
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) :
    ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card * (a.card - 1) - 2) ≤ 46 := by
  set L3 := L.filter (fun b => 3 ≤ b.card)
  set L2 := L.filter (fun b => b.card = 2)
  have hdeg_sum : ∑ v : Fin 13,
      ((L2.filter fun e => v ∈ e).card +
       ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1)) = 156 := by
    have hpt : ∀ v : Fin 13,
        (L2.filter fun e => v ∈ e).card +
        ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) = 12 := fun v =>
      E19H4Analytic.deg_L2_add_sum_L3 L hsize hlin hcov v
    simp [hpt]
  rw [Finset.sum_add_distrib] at hdeg_sum
  have hsum2 : ∑ v : Fin 13, (L2.filter fun e => v ∈ e).card = 2 * L2.card := by
    have h1 : ∑ v : Fin 13, (L2.filter fun e => v ∈ e).card =
        ∑ v : Fin 13, ∑ e ∈ L2, if v ∈ e then 1 else 0 :=
      Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have h2 : ∀ e ∈ L2, (∑ v : Fin 13, if v ∈ e then 1 else 0) = 2 := by
      intro e he
      rw [← Finset.card_filter]
      have hfe : (Finset.univ.filter fun v : Fin 13 => v ∈ e) = e := by ext v; simp
      rw [hfe]; exact (Finset.mem_filter.mp he).2
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum3 : ∑ v : Fin 13, ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) =
      ∑ a ∈ L3, a.card * (a.card - 1) := by
    have h1 : ∑ v : Fin 13, ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) =
        ∑ v : Fin 13, ∑ a ∈ L3, if v ∈ a then a.card - 1 else 0 :=
      Finset.sum_congr rfl fun v _ => Finset.sum_filter _ _
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hfa : (Finset.univ.filter fun v : Fin 13 => v ∈ a) = a := by ext v; simp
    rw [hfa]
  rw [hsum2, hsum3] at hdeg_sum
  have hpart : L2.card + L3.card = L.card := by
    have hdisj : Disjoint L2 L3 := by
      rw [Finset.disjoint_left]; intro a h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hu : L2 ∪ L3 = L := by
      ext a; simp only [L2, L3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ha; have := hsize a ha
        by_cases hc : a.card = 2
        · exact Or.inl ⟨ha, hc⟩
        · exact Or.inr ⟨ha, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hu]
  have hsum_add : ∑ a ∈ L3, (a.card * (a.card - 1) - 2) + 2 * L3.card =
      ∑ a ∈ L3, a.card * (a.card - 1) := by
    have h2 : 2 * L3.card = ∑ _a ∈ L3, 2 := by simp [mul_comm]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha3 : 3 ≤ a.card := (Finset.mem_filter.mp ha).2
    have hge : 2 ≤ a.card * (a.card - 1) := by
      have h1 : 2 ≤ a.card - 1 := by omega
      nlinarith
    omega
  omega

/-- Minimum half-cost `sum (|b|(|b|-1)/2 - 1)` of a color class of total size `s` with blocks in `{3,4,5}`. -/
def minCost : ℕ → ℕ
  | 3 => 2 | 4 => 5 | 5 => 9 | 6 => 4 | 7 => 7 | 8 => 10
  | 9 => 6 | 10 => 9 | 11 => 12 | 12 => 8 | 13 => 11 | _ => 0

lemma minCost_le_of_blocks
    (cls : Finset (Finset (Fin 13)))
    (hsz : ∀ b ∈ cls, 3 ≤ b.card ∧ b.card ≤ 5)
    (hdisj : ∀ b1 ∈ cls, ∀ b2 ∈ cls, b1 ≠ b2 → Disjoint b1 b2)
    (hne : cls.Nonempty) :
    2 * minCost (cls.biUnion id).card ≤ ∑ b ∈ cls, (b.card * (b.card - 1) - 2) := by
  have hpw : (cls : Set (Finset (Fin 13))).PairwiseDisjoint id := fun a ha b hb hab => hdisj a ha b hb hab
  have hcard_eq : (cls.biUnion id).card = ∑ b ∈ cls, b.card := by
    rw [Finset.card_biUnion hpw]; rfl
  let a := (cls.filter fun b => b.card = 3).card
  let b4 := (cls.filter fun b => b.card = 4).card
  let c5 := (cls.filter fun b => b.card = 5).card
  have hpart : ∀ s : Finset (Finset (Fin 13)), (∀ x ∈ s, 3 ≤ x.card ∧ x.card ≤ 5) →
      (∑ x ∈ s, x.card = 3 * (s.filter fun x => x.card = 3).card +
        4 * (s.filter fun x => x.card = 4).card + 5 * (s.filter fun x => x.card = 5).card) ∧
      (∑ x ∈ s, (x.card * (x.card - 1) - 2) = 4 * (s.filter fun x => x.card = 3).card +
        10 * (s.filter fun x => x.card = 4).card + 18 * (s.filter fun x => x.card = 5).card) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert x s hx ih =>
      intro hs
      have hx35 := hs x (Finset.mem_insert_self x s)
      obtain ⟨ih1, ih2⟩ := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
      rw [Finset.sum_insert hx, Finset.sum_insert hx,
        Finset.filter_insert, Finset.filter_insert, Finset.filter_insert]
      have hx_cases : x.card = 3 ∨ x.card = 4 ∨ x.card = 5 := by omega
      rcases hx_cases with h3 | h4 | h5
      · rw [if_pos h3, if_neg (by omega), if_neg (by omega),
            Finset.card_insert_of_notMem (by simp [hx]), h3]; omega
      · rw [if_neg (by omega), if_pos h4, if_neg (by omega),
            Finset.card_insert_of_notMem (by simp [hx]), h4]; omega
      · rw [if_neg (by omega), if_neg (by omega), if_pos h5,
            Finset.card_insert_of_notMem (by simp [hx]), h5]; omega
  obtain ⟨hsum_sz, hsum_cost⟩ := hpart cls hsz
  have hs_ge3 : 3 ≤ (cls.biUnion id).card := by
    obtain ⟨x, hx⟩ := hne
    exact (hsz x hx).1.trans (Finset.card_le_card fun v hv => Finset.mem_biUnion.mpr ⟨x, hx, hv⟩)
  have hs_le13 : (cls.biUnion id).card ≤ 13 := (Finset.card_le_univ _).trans (by simp)
  set s := (cls.biUnion id).card
  rw [← hcard_eq] at hsum_sz
  rw [hsum_cost]
  have hs_cases : s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 := by omega
  rcases hs_cases with h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] at hsum_sz ⊢ <;> simp only [minCost] <;> omega

/-- Proper coloring predicate for `L3 → Fin 6`. -/
private def IsProper6 (L3 : Finset (Finset (Fin 13))) (c : L3 → Fin 6) : Prop :=
  ∀ X Y : L3, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c X ≠ c Y

/-- Support of color `i` under `c : L3 → Fin 6`. -/
private def colorSupp (L3 : Finset (Finset (Fin 13))) (c : L3 → Fin 6) (i : Fin 6) : Finset (Fin 13) :=
  (L3.attach.filter fun X => c X = i).biUnion fun X => X.1

/-- Sum of squared color-support sizes. -/
private def sumSq6 (L3 : Finset (Finset (Fin 13))) (c : L3 → Fin 6) : ℕ :=
  ∑ i : Fin 6, (colorSupp L3 c i).card * (colorSupp L3 c i).card

lemma exists_sorted_sumSq_max_6col
    {L3 : Finset (Finset (Fin 13))}
    (hsz : ∀ b ∈ L3, 3 ≤ b.card ∧ b.card ≤ 5)
    (hcost : ∑ b ∈ L3, (b.card * (b.card - 1) - 2) ≤ 46)
    (hno5 : ¬ ∃ c5 : L3 → Fin 5, ∀ X Y : L3, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c5 X ≠ c5 Y)
    (h6 : ∃ c6 : L3 → Fin 6, IsProper6 L3 c6) :
    ∃ c3 : L3 → Fin 6,
      IsProper6 L3 c3 ∧
      (∀ i : Fin 6, 3 ≤ (colorSupp L3 c3 i).card) ∧
      (colorSupp L3 c3 ⟨0, by decide⟩).card = 3 ∧
      (∀ i j : Fin 6, i ≤ j → (colorSupp L3 c3 i).card ≤ (colorSupp L3 c3 j).card) ∧
      (∑ i : Fin 6, minCost (colorSupp L3 c3 i).card ≤ 23) ∧
      (∀ X : L3, ∀ j : Fin 6, j ≠ c3 X →
        (colorSupp L3 c3 (c3 X)).card ≤ (colorSupp L3 c3 j).card + 2 →
        (X.1 ∩ colorSupp L3 c3 j).Nonempty) := by
  -- Step 1: maximize sumSq6 over proper 6-colorings!
  have hbd : ∀ c : L3 → Fin 6, IsProper6 L3 c → sumSq6 L3 c ≤ 6 * 169 := fun c _ => by
    calc sumSq6 L3 c ≤ ∑ _i : Fin 6, 169 := Finset.sum_le_sum fun i _ => by
          have : (colorSupp L3 c i).card ≤ 13 := (Finset.card_le_univ _).trans (by simp)
          nlinarith
      _ = 6 * 169 := by simp
  let Svals : Finset ℕ := (Finset.range (6 * 169 + 1)).filter fun m => ∃ c : L3 → Fin 6, IsProper6 L3 c ∧ sumSq6 L3 c = m
  have hSvals_ne : Svals.Nonempty := by
    obtain ⟨c, hc⟩ := h6
    exact ⟨sumSq6 L3 c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbd c hc)), c, hc, rfl⟩⟩
  let m0 := Svals.max' hSvals_ne
  have hm0_mem : m0 ∈ Svals := Finset.max'_mem Svals hSvals_ne
  obtain ⟨c0, hc0_prop, hc0_eq⟩ := (Finset.mem_filter.mp hm0_mem).2
  have hc0_max : ∀ c : L3 → Fin 6, IsProper6 L3 c → sumSq6 L3 c ≤ sumSq6 L3 c0 := fun c hc => by
    rw [hc0_eq]
    exact Finset.le_max' Svals (sumSq6 L3 c) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbd c hc)), c, hc, rfl⟩)
  -- Step 2: sort the 6 colors by nondecreasing |colorSupp L3 c0 i|!
  have hex_perm : ∃ π : Equiv.Perm (Fin 6),
      ∀ i j : Fin 6, i ≤ j → (colorSupp L3 c0 (π i)).card ≤ (colorSupp L3 c0 (π j)).card := by
    let f : Fin 6 → ℕ := fun i => (colorSupp L3 c0 i).card
    have hsort : ∃ σ : Equiv.Perm (Fin 6), Monotone (f ∘ σ) :=
      ⟨Tuple.sort f, Tuple.monotone_sort f⟩
    obtain ⟨σ, hσ⟩ := hsort
    exact ⟨σ, fun i j hij => hσ hij⟩
  obtain ⟨π, hπ_mono⟩ := hex_perm
  let c3 : L3 → Fin 6 := fun X => π.symm (c0 X)
  have hc3_prop : IsProper6 L3 c3 := fun X Y hne hmeet heq =>
    hc0_prop X Y hne hmeet (π.symm.injective heq)
  have hS_eq : ∀ i : Fin 6, colorSupp L3 c3 i = colorSupp L3 c0 (π i) := by
    intro i; ext v; simp only [colorSupp, c3, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨X, hX, hv⟩; exact ⟨X, by rw [← hX, Equiv.apply_symm_apply], hv⟩
    · rintro ⟨X, hX, hv⟩; exact ⟨X, by rw [hX, Equiv.symm_apply_apply], hv⟩
  have hc3_max : ∀ c' : L3 → Fin 6, IsProper6 L3 c' → sumSq6 L3 c' ≤ sumSq6 L3 c3 := by
    intro c' hc'
    have hsum_eq : sumSq6 L3 c3 = sumSq6 L3 c0 := by
      simp only [sumSq6, hS_eq]
      exact Equiv.sum_comp π (fun i => (colorSupp L3 c0 i).card * (colorSupp L3 c0 i).card)
    rw [hsum_eq]; exact hc0_max c' hc'
  -- Every color class is nonempty (otherwise 5-colorable)!
  have hcls_ne : ∀ i : Fin 6, (L3.attach.filter fun X => c3 X = i).Nonempty := by
    intro i; by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hno_i : ∀ X : L3, c3 X ≠ i := fun X hX => by
      have : X ∈ L3.attach.filter fun Y => c3 Y = i := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hX⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    let e5 : ({j : Fin 6 | j ≠ i} : Finset (Fin 6)) ≃ Fin 5 :=
      Fintype.equivFinOfCardEq (by
        have hfeq : (Finset.univ.filter fun j : Fin 6 => j ≠ i) = Finset.univ.erase i := by
          ext j; simp [Finset.mem_erase]
        rw [Fintype.card_coe, hfeq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin])
    refine hno5 ⟨fun X => e5 ⟨c3 X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno_i X⟩⟩, ?_⟩
    intro X Y hne hmeet heq
    exact hc3_prop X Y hne hmeet (congrArg Subtype.val (e5.injective heq))
  have hs_ge3 : ∀ i : Fin 6, 3 ≤ (colorSupp L3 c3 i).card := by
    intro i; obtain ⟨X, hX⟩ := hcls_ne i
    exact (hsz X.1 X.2).1.trans (Finset.card_le_card fun v hv => Finset.mem_biUnion.mpr ⟨X, hX, hv⟩)
  -- minCost sum <= 23!
  have hminCost_sum : ∑ i : Fin 6, minCost (colorSupp L3 c3 i).card ≤ 23 := by
    let cls : Fin 6 → Finset (Finset (Fin 13)) := fun i => (L3.attach.filter fun X => c3 X = i).image Subtype.val
    have hcls_bi : ∀ i, (cls i).biUnion id = colorSupp L3 c3 i := by
      intro i; ext v; simp only [cls, colorSupp, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, id]
      constructor
      · rintro ⟨_, ⟨X, hX, rfl⟩, hv⟩; exact ⟨X, hX, hv⟩
      · rintro ⟨X, hX, hv⟩; exact ⟨X.1, ⟨X, hX, rfl⟩, hv⟩
    have hper : ∀ i : Fin 6, 2 * minCost (colorSupp L3 c3 i).card ≤ ∑ b ∈ cls i, (b.card * (b.card - 1) - 2) := by
      intro i; rw [← hcls_bi i]
      refine minCost_le_of_blocks (cls i)
        (fun b hb => by obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hb; exact hsz X.1 X.2)
        (fun b1 h1 b2 h2 hne => by
          obtain ⟨X1, hX1, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨X2, hX2, rfl⟩ := Finset.mem_image.mp h2
          rw [Finset.disjoint_iff_inter_eq_empty]
          by_contra hne'
          exact hc3_prop X1 X2 (fun h => hne (congrArg Subtype.val h)) (Finset.nonempty_iff_ne_empty.mpr hne')
            ((Finset.mem_filter.mp hX1).2.trans (Finset.mem_filter.mp hX2).2.symm))
        (by obtain ⟨X, hX⟩ := hcls_ne i; exact ⟨X.1, Finset.mem_image.mpr ⟨X, hX, rfl⟩⟩)
    have hpw : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint cls := by
      intro i _ j _ hij; change Disjoint (cls i) (cls j)
      rw [Finset.disjoint_left]; intro b h1 h2
      obtain ⟨X1, hX1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨X2, hX2, hXeq⟩ := Finset.mem_image.mp h2
      have h12 : X1 = X2 := Subtype.ext hXeq.symm
      exact hij ((Finset.mem_filter.mp hX1).2.symm.trans (h12 ▸ (Finset.mem_filter.mp hX2).2))
    have hbi_eq : Finset.univ.biUnion cls = L3 := by
      ext b; simp only [cls, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, Finset.mem_attach]
      constructor
      · rintro ⟨_, X, _, rfl⟩; exact X.2
      · intro hb; exact ⟨c3 ⟨b, hb⟩, ⟨b, hb⟩, rfl, rfl⟩
    have hsum_le : 2 * ∑ i : Fin 6, minCost (colorSupp L3 c3 i).card ≤ ∑ b ∈ L3, (b.card * (b.card - 1) - 2) := by
      calc 2 * ∑ i : Fin 6, minCost (colorSupp L3 c3 i).card
          = ∑ i : Fin 6, 2 * minCost (colorSupp L3 c3 i).card := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin 6, ∑ b ∈ cls i, (b.card * (b.card - 1) - 2) := Finset.sum_le_sum fun i _ => hper i
        _ = ∑ b ∈ Finset.univ.biUnion cls, (b.card * (b.card - 1) - 2) := (Finset.sum_biUnion hpw).symm
        _ = ∑ b ∈ L3, (b.card * (b.card - 1) - 2) := by rw [hbi_eq]
    omega
  -- s_0 = 3 (if s_0 >= 4, every color has minCost >= 4, sum >= 24 > 23)!
  have hs0_eq3 : (colorSupp L3 c3 ⟨0, by decide⟩).card = 3 := by
    have hge3 := hs_ge3 ⟨0, by decide⟩
    by_contra hne3
    have hall4 : ∀ i : Fin 6, 4 ≤ (colorSupp L3 c3 i).card := fun i => by
      have h1 : (colorSupp L3 c3 ⟨0, by decide⟩).card ≤ (colorSupp L3 c3 i).card := by
        rw [hS_eq, hS_eq]; exact hπ_mono ⟨0, by decide⟩ i (Fin.zero_le i)
      omega
    have hmc4 : ∀ i : Fin 6, 4 ≤ minCost (colorSupp L3 c3 i).card := fun i => by
      have h1 := hall4 i; have h2 : (colorSupp L3 c3 i).card ≤ 13 := (Finset.card_le_univ _).trans (by simp)
      set s := (colorSupp L3 c3 i).card
      have hc : s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 := by omega
      rcases hc with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    have h24 : 24 ≤ ∑ i : Fin 6, minCost (colorSupp L3 c3 i).card := by
      calc 24 = ∑ _i : Fin 6, 4 := by decide
        _ ≤ ∑ i : Fin 6, minCost (colorSupp L3 c3 i).card := Finset.sum_le_sum fun i _ => hmc4 i
    omega
  -- sumSq-MAX intersection lemma!
  have hinter : ∀ X : L3, ∀ j : Fin 6, j ≠ c3 X →
      (colorSupp L3 c3 (c3 X)).card ≤ (colorSupp L3 c3 j).card + 2 →
      (X.1 ∩ colorSupp L3 c3 j).Nonempty := by
    intro X j hjne hle2
    by_contra hemp
    have hdisj_Xj : Disjoint X.1 (colorSupp L3 c3 j) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
    let c' : L3 → Fin 6 := fun Y => if Y = X then j else c3 Y
    have hc'_prop : IsProper6 L3 c' := by
      intro Y Z hne hmeet heq; dsimp only [c'] at heq
      by_cases hY : Y = X <;> by_cases hZ : Z = X
      · exact hne (hY.trans hZ.symm)
      · rw [if_pos hY, if_neg hZ] at heq
        have hz_in : hmeet.choose ∈ colorSupp L3 c3 j :=
          Finset.mem_biUnion.mpr ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, heq.symm⟩,
            (Finset.mem_inter.mp hmeet.choose_spec).2⟩
        exact Finset.disjoint_left.mp hdisj_Xj (hY ▸ (Finset.mem_inter.mp hmeet.choose_spec).1) hz_in
      · rw [if_neg hY, if_pos hZ] at heq
        have hz_in : hmeet.choose ∈ colorSupp L3 c3 j :=
          Finset.mem_biUnion.mpr ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, heq⟩,
            (Finset.mem_inter.mp hmeet.choose_spec).1⟩
        exact Finset.disjoint_left.mp hdisj_Xj (hZ ▸ (Finset.mem_inter.mp hmeet.choose_spec).2) hz_in
      · rw [if_neg hY, if_neg hZ] at heq; exact hc3_prop Y Z hne hmeet heq
    set i0 := c3 X
    -- Compare colorSupp L3 c' k vs colorSupp L3 c3 k for all k!
    have hother : ∀ k : Fin 6, k ≠ i0 → k ≠ j → colorSupp L3 c' k = colorSupp L3 c3 k := by
      intro k hki hkj; ext v; simp only [colorSupp, c', Finset.mem_biUnion, Finset.mem_filter, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨Y, hY, hv⟩
        by_cases hYX : Y = X
        · rw [if_pos hYX] at hY; exact (hkj hY.symm).elim
        · rw [if_neg hYX] at hY; exact ⟨Y, hY, hv⟩
      · rintro ⟨Y, hY, hv⟩
        have hYX : Y ≠ X := fun h => hki (hY.symm.trans (congrArg c3 h))
        exact ⟨Y, by rw [if_neg hYX]; exact hY, hv⟩
    have hSj : colorSupp L3 c' j = colorSupp L3 c3 j ∪ X.1 := by
      ext v; simp only [colorSupp, c', Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨Y, hY, hv⟩
        by_cases hYX : Y = X
        · exact Or.inr (hYX ▸ hv)
        · rw [if_neg hYX] at hY; exact Or.inl ⟨Y, hY, hv⟩
      · rintro (⟨Y, hY, hv⟩ | hv)
        · have hYX : Y ≠ X := fun h => hjne (hY.symm.trans (congrArg c3 h))
          exact ⟨Y, by rw [if_neg hYX]; exact hY, hv⟩
        · exact ⟨X, by simp, hv⟩
    have hSi0 : colorSupp L3 c' i0 = colorSupp L3 c3 i0 \ X.1 := by
      ext v; simp only [colorSupp, c', Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨Y, hY, hv⟩
        have hYX : Y ≠ X := fun h => by rw [if_pos h] at hY; exact hjne hY
        rw [if_neg hYX] at hY
        refine ⟨⟨Y, hY, hv⟩, fun hvX => hc3_prop Y X hYX ⟨v, Finset.mem_inter.mpr ⟨hv, hvX⟩⟩ hY⟩
      · rintro ⟨⟨Y, hY, hv⟩, hvnotX⟩
        have hYX : Y ≠ X := fun h => hvnotX (h ▸ hv)
        exact ⟨Y, by rw [if_neg hYX]; exact hY, hv⟩
    have hXsub : X.1 ⊆ colorSupp L3 c3 i0 := fun v hv =>
      Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, hv⟩
    have hcj : (colorSupp L3 c' j).card = (colorSupp L3 c3 j).card + X.1.card := by
      rw [hSj, Finset.card_union_of_disjoint hdisj_Xj.symm]
    have hci0 : (colorSupp L3 c' i0).card = (colorSupp L3 c3 i0).card - X.1.card := by
      rw [hSi0, Finset.card_sdiff, Finset.inter_eq_left.mpr hXsub]
    have hmax := hc3_max c' hc'_prop
    -- Split sumSq6 over {i0, j} and rest!
    have hsplit : ∀ f : Fin 6 → ℕ, ∑ k : Fin 6, f k = f i0 + f j + ∑ k ∈ (Finset.univ.erase i0).erase j, f k := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩), add_assoc]
    have hrest_eq : ∑ k ∈ (Finset.univ.erase i0).erase j, (colorSupp L3 c' k).card * (colorSupp L3 c' k).card =
        ∑ k ∈ (Finset.univ.erase i0).erase j, (colorSupp L3 c3 k).card * (colorSupp L3 c3 k).card :=
      Finset.sum_congr rfl fun k hk => by
        rw [hother k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]
    simp only [sumSq6] at hmax
    rw [hsplit, hsplit, hrest_eq, hcj, hci0] at hmax
    have hXge3 : 3 ≤ X.1.card := (hsz X.1 X.2).1
    have hXle : X.1.card ≤ (colorSupp L3 c3 i0).card := Finset.card_le_card hXsub
    set a := (colorSupp L3 c3 i0).card
    set b := (colorSupp L3 c3 j).card
    set k := X.1.card
    zify [hXle] at hmax
    nlinarith
  exact ⟨c3, hc3_prop, hs_ge3, hs0_eq3, fun i j hij => by rw [hS_eq, hS_eq]; exact hπ_mono i j hij, hminCost_sum, hinter⟩

/- ## Section 2: Local matching involutions and Two-Tier Tutte Lemma -/

private def IsMatchFn {V : Type*} (G : SimpleGraph V) (f : V → Option V) : Prop :=
  ∀ u v : V, f u = some v → G.Adj u v ∧ f v = some u

private def AltAdj {V : Type*} (f₁ f₂ : V → Option V) (u v : V) : Prop :=
  (f₁ u = some v ∧ f₂ u ≠ some v) ∨ (f₂ u = some v ∧ f₁ u ≠ some v)

private def AltReach {V : Type*} (f₁ f₂ : V → Option V) (u v : V) : Prop :=
  Relation.ReflTransGen (AltAdj f₁ f₂) u v

private lemma altAdj_symm {V : Type*} {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) {u v : V}
    (h : AltAdj f₁ f₂ u v) : AltAdj f₁ f₂ v u := by
  rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · left; refine ⟨(hf₁ u v h1).2, fun hvu => h2 (hf₂ v u hvu).2⟩
  · right; refine ⟨(hf₂ u v h2).2, fun hvu => h1 (hf₁ v u hvu).2⟩

private lemma altReach_symm {V : Type*} {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) {u v : V}
    (h : AltReach f₁ f₂ u v) : AltReach f₁ f₂ v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (altAdj_symm hf₁ hf₂ hstep) ih

private noncomputable def swapComp {V : Type*} (f₁ f₂ : V → Option V) (x : V) : V → Option V :=
  fun v => if AltReach f₁ f₂ x v then f₂ v else f₁ v

private lemma isMatchFn_swapComp {V : Type*} {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) (x : V) :
    IsMatchFn G (swapComp f₁ f₂ x) := by
  intro u v huv; dsimp only [swapComp] at huv ⊢
  by_cases hu : AltReach f₁ f₂ x u
  · rw [if_pos hu] at huv
    refine ⟨(hf₂ u v huv).1, ?_⟩
    by_cases h1 : f₁ u = some v
    · split_ifs
      · exact (hf₂ u v huv).2
      · exact (hf₁ u v h1).2
    · have hv : AltReach f₁ f₂ x v := Relation.ReflTransGen.trans hu (Relation.ReflTransGen.single (Or.inr ⟨huv, h1⟩))
      rw [if_pos hv]; exact (hf₂ u v huv).2
  · rw [if_neg hu] at huv
    refine ⟨(hf₁ u v huv).1, ?_⟩
    by_cases h2 : f₂ u = some v
    · split_ifs
      · exact (hf₂ u v h2).2
      · exact (hf₁ u v huv).2
    · have hv : ¬ AltReach f₁ f₂ x v := fun hv =>
        hu (Relation.ReflTransGen.trans hv (Relation.ReflTransGen.single (altAdj_symm hf₁ hf₂ (Or.inl ⟨huv, h2⟩))))
      rw [if_neg hv]; exact (hf₁ u v huv).2

private lemma sum_deg_ge_connected {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (hsymm : ∀ u v, adj u v → adj v u)
    (K : Finset V) (hKne : K.Nonempty)
    (hclosed : ∀ u ∈ K, ∀ v, adj u v → v ∈ K)
    (hconn : ∀ u ∈ K, ∀ v ∈ K, Relation.ReflTransGen adj u v) :
    2 * (K.card - 1) ≤ ∑ v ∈ K, (K.filter (fun w => adj v w)).card := by
  suffices h : ∀ k : ℕ, 1 ≤ k → k ≤ K.card →
      ∃ A : Finset V, A ⊆ K ∧ A.card = k ∧
        2 * (k - 1) ≤ ∑ v ∈ A, (A.filter (fun w => adj v w)).card by
    obtain ⟨A, hAK, hAcard, hsum⟩ := h K.card (Finset.card_pos.mpr hKne) le_rfl
    have hAeq : A = K := Finset.eq_of_subset_of_card_le hAK (le_of_eq hAcard.symm)
    rw [hAeq] at hsum; exact hsum
  intro k hk1 hkK
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; obtain ⟨v₀, hv₀⟩ := hKne
      exact ⟨{v₀}, Finset.singleton_subset_iff.mpr hv₀, Finset.card_singleton v₀, by simp⟩
    · obtain ⟨A, hAK, hAcard, hAsum⟩ := ih (by omega) (by omega)
      have hne_diff : (K \ A).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
      have hex_edge : ∃ u ∈ A, ∃ w ∈ K \ A, adj u w := by
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        obtain ⟨w₀, hw₀⟩ := hne_diff
        have hr : Relation.ReflTransGen adj u₀ w₀ := hconn u₀ (hAK hu₀) w₀ (Finset.mem_sdiff.mp hw₀).1
        have hstep : ∀ y, Relation.ReflTransGen adj u₀ y → y ∈ K \ A → ∃ u ∈ A, ∃ w ∈ K \ A, adj u w := by
          intro y hry
          induction hry with
          | refl => intro h; exact ((Finset.mem_sdiff.mp h).2 hu₀).elim
          | @tail b c _ hbc ih2 =>
            intro hc
            by_cases hbA : b ∈ A
            · exact ⟨b, hbA, c, hc, hbc⟩
            · exact ih2 (Finset.mem_sdiff.mpr ⟨hclosed c (Finset.mem_sdiff.mp hc).1 b (hsymm b c hbc), hbA⟩)
        exact hstep w₀ hr hw₀
      obtain ⟨u, huA, w, hwKA, huw⟩ := hex_edge
      have hwK := (Finset.mem_sdiff.mp hwKA).1; have hwA := (Finset.mem_sdiff.mp hwKA).2
      refine ⟨insert w A, Finset.insert_subset_iff.mpr ⟨hwK, hAK⟩,
        by rw [Finset.card_insert_of_notMem hwA, hAcard], ?_⟩
      rw [Finset.sum_insert hwA]
      have hw_deg : 1 ≤ ((insert w A).filter (fun z => adj w z)).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem huA, hsymm u w huw⟩⟩
      have hA_gain : (∑ v ∈ A, (A.filter (fun z => adj v z)).card) + 1 ≤
          ∑ v ∈ A, ((insert w A).filter (fun z => adj v z)).card := by
        have h1 : ∀ v ∈ A, (A.filter (fun z => adj v z)).card ≤ ((insert w A).filter (fun z => adj v z)).card :=
          fun v _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert w A))
        have hu_strict : (A.filter (fun z => adj u z)).card + 1 ≤ ((insert w A).filter (fun z => adj u z)).card := by
          have hsub : insert w (A.filter (fun z => adj u z)) ⊆ (insert w A).filter (fun z => adj u z) := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, huw⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mp hz').1, (Finset.mem_filter.mp hz').2⟩
          have hw_not : w ∉ A.filter (fun z => adj u z) := fun h => hwA (Finset.mem_filter.mp h).1
          rw [← Finset.card_insert_of_notMem hw_not]; exact Finset.card_le_card hsub
        rw [← Finset.add_sum_erase _ _ huA, ← Finset.add_sum_erase _ _ huA]
        have hrest : ∑ v ∈ A.erase u, (A.filter (fun z => adj v z)).card ≤
            ∑ v ∈ A.erase u, ((insert w A).filter (fun z => adj v z)).card :=
          Finset.sum_le_sum fun v hv => h1 v (Finset.mem_of_mem_erase hv)
        omega
      omega

private lemma card_altComp_endpoints_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) (x : V) :
    ((Finset.univ.filter fun v => AltReach f₁ f₂ x v).filter (fun v => (f₁ v).isNone ∧ (f₂ v).isSome)).card +
    ((Finset.univ.filter fun v => AltReach f₁ f₂ x v).filter (fun v => (f₁ v).isSome ∧ (f₂ v).isNone)).card ≤ 2 := by
  set K := Finset.univ.filter fun v => AltReach f₁ f₂ x v
  set E₂ := K.filter fun v => (f₁ v).isNone ∧ (f₂ v).isSome
  set E₁ := K.filter fun v => (f₁ v).isSome ∧ (f₂ v).isNone
  set L := E₂ ∪ E₁
  have hdisj : Disjoint E₂ E₁ := by
    rw [Finset.disjoint_left]; intro v h2 h1
    have a := (Finset.mem_filter.mp h2).2.1; have b := (Finset.mem_filter.mp h1).2.1
    cases hfv : f₁ v <;> simp [hfv] at a b
  rw [← Finset.card_union_of_disjoint hdisj]
  change L.card ≤ 2
  have hLsub : L ⊆ K := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hKclosed : ∀ u ∈ K, ∀ v, AltAdj f₁ f₂ u v → v ∈ K := fun u hu v huv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.trans (Finset.mem_filter.mp hu).2 (Relation.ReflTransGen.single huv)⟩
  have hKconn : ∀ u ∈ K, ∀ v ∈ K, Relation.ReflTransGen (AltAdj f₁ f₂) u v := fun u hu v hv =>
    Relation.ReflTransGen.trans (altReach_symm hf₁ hf₂ (Finset.mem_filter.mp hu).2) (Finset.mem_filter.mp hv).2
  have hKne : K.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
  have hlow := sum_deg_ge_connected (AltAdj f₁ f₂) (fun _ _ h => altAdj_symm hf₁ hf₂ h) K hKne hKclosed hKconn
  have hopt_le1 : ∀ o : Option V, o.toFinset.card ≤ 1 := fun o => by cases o <;> simp
  have hdeg_le2 : ∀ v : V, (K.filter fun w => AltAdj f₁ f₂ v w).card ≤ 2 := fun v => by
    have hsub : K.filter (fun w => AltAdj f₁ f₂ v w) ⊆ (f₁ v).toFinset ∪ (f₂ v).toFinset := fun w hw => by
      rcases (Finset.mem_filter.mp hw).2 with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Finset.mem_union_left _ (by simp [h1])
      · exact Finset.mem_union_right _ (by simp [h2])
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (hopt_le1 _) (hopt_le1 _)))
  have hLdeg : ∀ v ∈ L, (K.filter fun w => AltAdj f₁ f₂ v w).card ≤ 1 := fun v hv => by
    rcases Finset.mem_union.mp hv with h2 | h1
    · have hn : f₁ v = none := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp h2).2.1
      have hsub : K.filter (fun w => AltAdj f₁ f₂ v w) ⊆ (f₂ v).toFinset := fun w hw => by
        rcases (Finset.mem_filter.mp hw).2 with ⟨h, _⟩ | ⟨h, _⟩
        · rw [hn] at h; cases h
        · simp [h]
      exact (Finset.card_le_card hsub).trans (hopt_le1 _)
    · have hn : f₂ v = none := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp h1).2.2
      have hsub : K.filter (fun w => AltAdj f₁ f₂ v w) ⊆ (f₁ v).toFinset := fun w hw => by
        rcases (Finset.mem_filter.mp hw).2 with ⟨h, _⟩ | ⟨h, _⟩
        · simp [h]
        · rw [hn] at h; cases h
      exact (Finset.card_le_card hsub).trans (hopt_le1 _)
  have hsplit : ∑ v ∈ K, (K.filter fun w => AltAdj f₁ f₂ v w).card =
      (∑ v ∈ L, (K.filter fun w => AltAdj f₁ f₂ v w).card) + ∑ v ∈ K \ L, (K.filter fun w => AltAdj f₁ f₂ v w).card :=
    (Finset.sum_sdiff hLsub).symm.trans (add_comm _ _)
  have hup1 : ∑ v ∈ L, (K.filter fun w => AltAdj f₁ f₂ v w).card ≤ L.card :=
    (Finset.sum_le_sum hLdeg).trans (by simp)
  have hup2 : ∑ v ∈ K \ L, (K.filter fun w => AltAdj f₁ f₂ v w).card ≤ 2 * (K \ L).card :=
    (Finset.sum_le_sum fun v _ => hdeg_le2 v).trans (by simp [mul_comm])
  have hcard_sdiff : (K \ L).card + L.card = K.card := Finset.card_sdiff_add_card_eq_card hLsub
  have hKpos : 1 ≤ K.card := Finset.card_pos.mpr hKne
  omega

/-- Two-tier Tutte matching combination: if `T_must ⊆ T_risk`, one matching covers `T_must` with `0` misses,
and another covers `T_risk` with `<= d` misses, then a single matching achieves both simultaneously. -/
lemma two_tier_tutte {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {T_must T_risk : Finset V} (hsub : T_must ⊆ T_risk) {d : ℕ}
    (hmust : ∃ fm : V → Option V, IsMatchFn G fm ∧ (T_must.filter fun v => (fm v).isNone).card = 0)
    (hrisk : ∃ fr : V → Option V, IsMatchFn G fr ∧ (T_risk.filter fun v => (fr v).isNone).card ≤ d) :
    ∃ f : V → Option V, IsMatchFn G f ∧
      (T_must.filter fun v => (f v).isNone).card = 0 ∧
      (T_risk.filter fun v => (f v).isNone).card ≤ d := by
  obtain ⟨fm, hfm, hfm0⟩ := hmust
  have hfm_some : ∀ v ∈ T_must, (fm v).isSome := by
    intro v hv; by_contra hns
    have hnone : (fm v).isNone := by cases h : fm v <;> simp [h] at hns ⊢
    have hpos : 0 < (T_must.filter fun u => (fm u).isNone).card := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hnone⟩⟩
    omega
  suffices h : ∀ k : ℕ, ∀ f : V → Option V, IsMatchFn G f →
      (T_risk.filter fun v => (f v).isNone).card ≤ d →
      (T_must.filter fun v => (f v).isNone).card = k →
      ∃ f' : V → Option V, IsMatchFn G f' ∧
        (T_must.filter fun v => (f' v).isNone).card = 0 ∧
        (T_risk.filter fun v => (f' v).isNone).card ≤ d by
    obtain ⟨fr, hfr, hfrd⟩ := hrisk
    exact h _ fr hfr hfrd rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro f hf hfd hfk
    by_cases hk0 : k = 0
    · exact ⟨f, hf, hfk.trans hk0, hfd⟩
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (T_must.filter fun v => (f v).isNone).card)
      have hxM := (Finset.mem_filter.mp hx).1; have hxf := (Finset.mem_filter.mp hx).2
      have hxm : (fm x).isSome := hfm_some x hxM
      let f' := swapComp f fm x
      have hf' : IsMatchFn G f' := isMatchFn_swapComp hf hfm x
      set K := Finset.univ.filter fun v => AltReach f fm x v
      set E₂ := K.filter fun v => (f v).isNone ∧ (fm v).isSome
      set E₁ := K.filter fun v => (f v).isSome ∧ (fm v).isNone
      have hle2 := card_altComp_endpoints_le_two hf hfm x
      have hxE₂ : x ∈ E₂ := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, Relation.ReflTransGen.refl⟩, hxf, hxm⟩
      have hE₂_pos : 1 ≤ E₂.card := Finset.card_pos.mpr ⟨x, hxE₂⟩
      have hE₁_le1 : E₁.card ≤ 1 := by change E₂.card + E₁.card ≤ 2 at hle2; omega
      -- f' strictly decreases misses in T_must:
      have hM_sub : T_must.filter (fun v => (f' v).isNone) ⊆ (T_must.filter fun v => (f v).isNone).erase x := by
        intro v hv
        have hvM := (Finset.mem_filter.mp hv).1; have hvf' := (Finset.mem_filter.mp hv).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hvM, ?_⟩⟩
        · intro hvx; subst hvx; dsimp only [f', swapComp] at hvf'
          rw [if_pos (show AltReach f fm v v from Relation.ReflTransGen.refl)] at hvf'; cases h : fm v <;> simp [h] at hxm hvf'
        · dsimp only [f', swapComp] at hvf'
          by_cases hr : AltReach f fm x v
          · rw [if_pos hr] at hvf'; have hs := hfm_some v hvM; cases h : fm v <;> simp [h] at hs hvf'
          · rw [if_neg hr] at hvf'; exact hvf'
      have hM_lt : (T_must.filter fun v => (f' v).isNone).card < k := by
        have h1 := Finset.card_le_card hM_sub
        rw [Finset.card_erase_of_mem hx, hfk] at h1; omega
      -- f' does not increase misses in T_risk:
      have hR_sub : T_risk.filter (fun v => (f' v).isNone) ⊆ ((T_risk.filter fun v => (f v).isNone).erase x) ∪ E₁ := by
        intro v hv
        have hvR := (Finset.mem_filter.mp hv).1; have hvf' := (Finset.mem_filter.mp hv).2
        dsimp only [f', swapComp] at hvf'
        by_cases hr : AltReach f fm x v
        · rw [if_pos hr] at hvf'
          by_cases hfv : (f v).isNone
          · by_cases hvx : v = x
            · subst hvx; cases h : fm v <;> simp [h] at hxm hvf'
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvx, Finset.mem_filter.mpr ⟨hvR, hfv⟩⟩)
          · have hfs : (f v).isSome := by cases h : f v <;> simp [h] at hfv ⊢
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hr⟩, hfs, hvf'⟩)
        · rw [if_neg hr] at hvf'
          have hvx : v ≠ x := fun h => hr (h ▸ Relation.ReflTransGen.refl)
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvx, Finset.mem_filter.mpr ⟨hvR, hvf'⟩⟩)
      have hxR : x ∈ T_risk.filter fun v => (f v).isNone := Finset.mem_filter.mpr ⟨hsub hxM, hxf⟩
      have hR_le : (T_risk.filter fun v => (f' v).isNone).card ≤ d := by
        have h1 := (Finset.card_le_card hR_sub).trans (Finset.card_union_le _ _)
        rw [Finset.card_erase_of_mem hxR] at h1
        have hpos : 1 ≤ (T_risk.filter fun v => (f v).isNone).card := Finset.card_pos.mpr ⟨x, hxR⟩
        omega
      exact ih _ hM_lt f' hf' hR_le rfl

/- ## Section 3: Uniform and non-uniform Tutte-Berge degree helpers -/

/-- Minimum odd size `m >= 1` satisfying `D <= s + (m - 1)`. -/
def oddMin (D s : ℕ) : ℕ :=
  if D ≤ s then 1 else if (D - s + 1) % 2 = 1 then D - s + 1 else D - s + 2

lemma oddMin_le_of_odd_deg {D s m : ℕ} (hm_odd : Odd m) (hdeg : D ≤ s + (m - 1)) :
    oddMin D s ≤ m := by
  obtain ⟨k, rfl⟩ := hm_odd
  dsimp only [oddMin]
  split_ifs with h1 h2 <;> omega

/-- Core component-size bound in `G - S` for any odd component having a vertex `x` with `deg_G(x) >= D`. -/
private lemma oddComp_card_ge_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (S : Finset V)
    (c : (((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe).ConnectedComponent)
    (hodd : c ∈ (((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe).oddComponents)
    (D : ℕ) (x : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts)
    (hx : x ∈ c.supp) (hdeg : D ≤ (G.neighborFinset x.1).card) :
    oddMin D S.card ≤ c.supp.ncard := by
  have hodd_m : Odd c.supp.ncard := hodd
  have hm_pos : 1 ≤ c.supp.ncard := by obtain ⟨k, hk⟩ := hodd_m; omega
  -- Every neighbor y of x.1 in G lies either in S or in (c.supp.image Subtype.val).erase x.1!
  let C13 : Finset V := Finset.univ.filter fun v => ∃ hv : v ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts,
    (⟨v, hv⟩ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts) ∈ c.supp
  have hC13_card : C13.card = c.supp.ncard := by
    have hfin : c.supp.Finite := Set.toFinite _
    rw [← Set.ncard_coe_finset C13]
    have himg : (C13 : Set V) = Subtype.val '' c.supp := by
      ext v; simp only [C13, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image]
      constructor
      · rintro ⟨hv, hmem⟩; exact ⟨⟨v, hv⟩, hmem, rfl⟩
      · rintro ⟨⟨w, hw⟩, hmem, rfl⟩; exact ⟨hw, hmem⟩
    rw [himg, Set.ncard_image_of_injective c.supp Subtype.val_injective]
  have hsub : G.neighborFinset x.1 ⊆ S ∪ C13.erase x.1 := by
    intro y hy
    have hadj : G.Adj x.1 y := (SimpleGraph.mem_neighborFinset G x.1 y).mp hy
    by_cases hyS : y ∈ S
    · exact Finset.mem_union_left _ hyS
    · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨trivial, hyS⟩, ?_⟩⟩)
      have hGS_adj : (((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe).Adj x ⟨y, ⟨trivial, hyS⟩⟩ :=
        SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨by simp, x.2.2, by simp, hyS, hadj⟩)
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
      rw [← hx, SimpleGraph.ConnectedComponent.eq]
      exact SimpleGraph.Adj.reachable hGS_adj.symm
  have hxC13 : x.1 ∈ C13 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hx⟩
  have hle : D ≤ S.card + (c.supp.ncard - 1) := by
    have h1 := hdeg.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
    rw [Finset.card_erase_of_mem hxC13, hC13_card] at h1; exact h1
  exact oddMin_le_of_odd_deg hodd_m hle

/-- Core component-size bound in `G - S` for any odd component whose vertices all have `deg_G >= D`. -/
private lemma oddComp_card_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (S : Finset V)
    (c : (((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe).ConnectedComponent)
    (hodd : c ∈ (((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe).oddComponents)
    (D : ℕ) (hdeg : ∀ x ∈ c.supp, D ≤ (G.neighborFinset x.1).card) :
    oddMin D S.card ≤ c.supp.ncard := by
  obtain ⟨x, hx⟩ := c.nonempty_supp
  exact oddComp_card_ge_of_mem S c hodd D x hx (hdeg x hx)

/-- Uniform degree Tutte-Berge wrapper: checks purely arithmetically via `oddMin`. -/
lemma tutte_uniform_d {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T : Finset V) (D d : ℕ)
    (hdeg : ∀ v ∈ T, D ≤ (G.neighborFinset v).card)
    (harith : ∀ s r : ℕ, r * oddMin D s ≤ T.card → s + r * oddMin D s ≤ Fintype.card V → r ≤ s + d) :
    ∃ f : V → Option V, IsMatchFn G f ∧ (T.filter fun v => (f v).isNone).card ≤ d := by
  have htutte : ∀ S : Finset V,
      let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
      ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard ≤ S.card + d := by
    intro S; dsimp only
    let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
    let Cset : Finset GS.ConnectedComponent := Finset.univ.filter fun c => c ∈ GS.oddComponents ∧ ∀ x ∈ c.supp, x.1 ∈ T
    have hncard : ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard = Cset.card := by
      rw [← Set.ncard_coe_finset Cset]; congr 1; ext c; simp [Cset]
    rw [hncard]
    let suppV : GS.ConnectedComponent → Finset V := fun c =>
      Finset.univ.filter fun v => ∃ hv : v ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts, (⟨v, hv⟩ : _ ) ∈ c.supp
    have hsupp_card : ∀ c, (suppV c).card = c.supp.ncard := fun c => by
      rw [← Set.ncard_coe_finset (suppV c)]
      have himg : (suppV c : Set V) = Subtype.val '' c.supp := by
        ext v; simp only [suppV, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image]
        exact ⟨fun ⟨hv, hm⟩ => ⟨⟨v, hv⟩, hm, rfl⟩, fun ⟨⟨w, hw⟩, hm, heq⟩ => heq ▸ ⟨hw, hm⟩⟩
      rw [himg, Set.ncard_image_of_injective c.supp Subtype.val_injective]
    have hpw : (Cset : Set GS.ConnectedComponent).PairwiseDisjoint suppV := by
      intro c1 _ c2 _ hne; change Disjoint (suppV c1) (suppV c2)
      rw [Finset.disjoint_left]; intro v hv1 hv2
      obtain ⟨h1, hm1⟩ := (Finset.mem_filter.mp hv1).2
      obtain ⟨h2, hm2⟩ := (Finset.mem_filter.mp hv2).2
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hm1 hm2
      exact hne (hm1.symm.trans hm2)
    have hge_om : ∀ c ∈ Cset, oddMin D S.card ≤ (suppV c).card := fun c hc => by
      rw [hsupp_card c]
      exact oddComp_card_ge S c (Finset.mem_filter.mp hc).2.1 D (fun x hx => hdeg x.1 ((Finset.mem_filter.mp hc).2.2 x hx))
    have hsub_T : Cset.biUnion suppV ⊆ T := fun v hv => by
      obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨h1, hm1⟩ := (Finset.mem_filter.mp hvc).2
      exact (Finset.mem_filter.mp hc).2.2 ⟨v, h1⟩ hm1
    have hdisj_S : Disjoint S (Cset.biUnion suppV) := by
      rw [Finset.disjoint_left]; intro v hvS hvc
      obtain ⟨c, _, hvm⟩ := Finset.mem_biUnion.mp hvc
      exact (Finset.mem_filter.mp hvm).2.1.2 hvS
    have hbi_ge : Cset.card * oddMin D S.card ≤ (Cset.biUnion suppV).card := by
      rw [Finset.card_biUnion hpw]
      calc Cset.card * oddMin D S.card = ∑ _c ∈ Cset, oddMin D S.card := by simp
        _ ≤ ∑ c ∈ Cset, (suppV c).card := Finset.sum_le_sum hge_om
    have hle_T : Cset.card * oddMin D S.card ≤ T.card := hbi_ge.trans (Finset.card_le_card hsub_T)
    have hle_V : S.card + Cset.card * oddMin D S.card ≤ Fintype.card V := by
      have h1 : S.card + (Cset.biUnion suppV).card ≤ Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisj_S]; exact Finset.card_le_univ _
      omega
    exact harith S.card Cset.card hle_T hle_V
  obtain ⟨f, hf, hnone⟩ := OptMCVCPort.tutte_involution_cover G T d htutte
  exact ⟨f, fun u v h => hf u v h, hnone⟩

/-- Non-uniform `d = 0` Tutte-Berge wrapper (`T = T_lo ∪ T_hi`, `D_lo <= D_hi`). -/
lemma tutte_nonuniform_d0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T T_lo : Finset V) (D_lo D_hi : ℕ)
    (hD : D_lo ≤ D_hi)
    (hdeg_lo : ∀ v ∈ T, D_lo ≤ (G.neighborFinset v).card)
    (hdeg_hi : ∀ v ∈ T, v ∉ T_lo → D_hi ≤ (G.neighborFinset v).card)
    (harith : ∀ s r_lo r_hi : ℕ,
      r_lo * oddMin D_lo s ≤ T_lo.card →
      r_lo * oddMin D_lo s + r_hi * oddMin D_hi s ≤ T.card →
      s + r_lo * oddMin D_lo s + r_hi * oddMin D_hi s ≤ Fintype.card V →
      r_lo + r_hi ≤ s) :
    ∃ f : V → Option V, IsMatchFn G f ∧ (T.filter fun v => (f v).isNone).card = 0 := by
  have htutte : ∀ S : Finset V,
      let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
      ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard ≤ S.card + 0 := by
    intro S; dsimp only
    let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
    let Cset : Finset GS.ConnectedComponent := Finset.univ.filter fun c => c ∈ GS.oddComponents ∧ ∀ x ∈ c.supp, x.1 ∈ T
    have hncard : ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard = Cset.card := by
      rw [← Set.ncard_coe_finset Cset]; congr 1; ext c; simp [Cset]
    rw [hncard, add_zero]
    let suppV : GS.ConnectedComponent → Finset V := fun c =>
      Finset.univ.filter fun v => ∃ hv : v ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts, (⟨v, hv⟩ : _) ∈ c.supp
    have hsupp_card : ∀ c, (suppV c).card = c.supp.ncard := fun c => by
      rw [← Set.ncard_coe_finset (suppV c)]
      have himg : (suppV c : Set V) = Subtype.val '' c.supp := by
        ext v; simp only [suppV, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image]
        exact ⟨fun ⟨hv, hm⟩ => ⟨⟨v, hv⟩, hm, rfl⟩, fun ⟨⟨w, hw⟩, hm, heq⟩ => heq ▸ ⟨hw, hm⟩⟩
      rw [himg, Set.ncard_image_of_injective c.supp Subtype.val_injective]
    have hpw : (Cset : Set GS.ConnectedComponent).PairwiseDisjoint suppV := by
      intro c1 _ c2 _ hne; change Disjoint (suppV c1) (suppV c2)
      rw [Finset.disjoint_left]; intro v hv1 hv2
      obtain ⟨_, hm1⟩ := (Finset.mem_filter.mp hv1).2
      obtain ⟨_, hm2⟩ := (Finset.mem_filter.mp hv2).2
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hm1 hm2
      exact hne (hm1.symm.trans hm2)
    let Clo := Cset.filter fun c => suppV c ⊆ T_lo
    let Chi := Cset.filter fun c => ¬ (suppV c ⊆ T_lo)
    have hpartC : Clo.card + Chi.card = Cset.card := Finset.card_filter_add_card_filter_not _
    have hge_lo : ∀ c ∈ Clo, oddMin D_lo S.card ≤ (suppV c).card := fun c hc => by
      rw [hsupp_card c]
      exact oddComp_card_ge S c (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2.1 D_lo
        (fun x hx => hdeg_lo x.1 ((Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2.2 x hx))
    have hClo_le : Clo.card * oddMin D_lo S.card ≤ T_lo.card := by
      have hpw_lo : (Clo : Set GS.ConnectedComponent).PairwiseDisjoint suppV := fun c1 h1 c2 h2 hne =>
        hpw (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne
      calc Clo.card * oddMin D_lo S.card = ∑ _c ∈ Clo, oddMin D_lo S.card := by simp
        _ ≤ ∑ c ∈ Clo, (suppV c).card := Finset.sum_le_sum hge_lo
        _ = (Clo.biUnion suppV).card := (Finset.card_biUnion hpw_lo).symm
        _ ≤ T_lo.card := Finset.card_le_card fun v hv => by
            obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp hv; exact (Finset.mem_filter.mp hc).2 hvc
    have hge_hi : ∀ c ∈ Chi, oddMin D_hi S.card ≤ (suppV c).card := fun c hc => by
      rw [hsupp_card c]
      obtain ⟨v, hv_supp, hv_not⟩ := Finset.not_subset.mp (Finset.mem_filter.mp hc).2
      obtain ⟨hv_verts, hv_mem⟩ := (Finset.mem_filter.mp hv_supp).2
      exact oddComp_card_ge_of_mem S c (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2.1 D_hi
        ⟨v, hv_verts⟩ hv_mem
        (hdeg_hi v ((Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2.2 ⟨v, hv_verts⟩ hv_mem) hv_not)
    have hsub_T : Cset.biUnion suppV ⊆ T := fun v hv => by
      obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨h1, hm1⟩ := (Finset.mem_filter.mp hvc).2
      exact (Finset.mem_filter.mp hc).2.2 ⟨v, h1⟩ hm1
    have hdisj_S : Disjoint S (Cset.biUnion suppV) := by
      rw [Finset.disjoint_left]; intro v hvS hvc
      obtain ⟨c, _, hvm⟩ := Finset.mem_biUnion.mp hvc
      exact (Finset.mem_filter.mp hvm).2.1.2 hvS
    have hsum_split : ∑ c ∈ Cset, (suppV c).card = (∑ c ∈ Clo, (suppV c).card) + ∑ c ∈ Chi, (suppV c).card :=
      (Finset.sum_filter_add_sum_filter_not Cset (fun c => suppV c ⊆ T_lo) (fun c => (suppV c).card)).symm
    have hbi_ge : Clo.card * oddMin D_lo S.card + Chi.card * oddMin D_hi S.card ≤ (Cset.biUnion suppV).card := by
      rw [Finset.card_biUnion hpw, hsum_split]
      have h1 : Clo.card * oddMin D_lo S.card ≤ ∑ c ∈ Clo, (suppV c).card := by
        calc Clo.card * oddMin D_lo S.card = ∑ _c ∈ Clo, oddMin D_lo S.card := by simp
          _ ≤ ∑ c ∈ Clo, (suppV c).card := Finset.sum_le_sum hge_lo
      have h2 : Chi.card * oddMin D_hi S.card ≤ ∑ c ∈ Chi, (suppV c).card := by
        calc Chi.card * oddMin D_hi S.card = ∑ _c ∈ Chi, oddMin D_hi S.card := by simp
          _ ≤ ∑ c ∈ Chi, (suppV c).card := Finset.sum_le_sum hge_hi
      omega
    have hle_T : Clo.card * oddMin D_lo S.card + Chi.card * oddMin D_hi S.card ≤ T.card :=
      hbi_ge.trans (Finset.card_le_card hsub_T)
    have hle_V : S.card + Clo.card * oddMin D_lo S.card + Chi.card * oddMin D_hi S.card ≤ Fintype.card V := by
      have h1 : S.card + (Cset.biUnion suppV).card ≤ Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisj_S]; exact Finset.card_le_univ _
      omega
    have hres := harith S.card Clo.card Chi.card hClo_le hle_T hle_V
    omega
  obtain ⟨f, hf, hnone⟩ := OptMCVCPort.tutte_involution_cover G T 0 htutte
  exact ⟨f, fun u v h => hf u v h, by omega⟩

/- ## Section 4: Arithmetic Tutte tables and structural helpers for the two tight profiles -/

def c0Val (h D : ℕ) : ℕ :=
  if D = 0 then 0
  else if D = 1 then if h ≤ 2 then h else 1
  else if D = 2 then if h ≤ 2 then h else 2
  else if D = 3 then if h ≤ 4 then h else if h ≤ 6 then 4 else 3
  else if D = 4 then if h ≤ 4 then h else 4
  else if h ≤ 6 then h else 6

def dVal (h D : ℕ) : ℕ :=
  if D = 0 then h
  else if D = 1 then if h ≤ 2 then 0 else h - 2
  else if D = 2 then if h ≤ 2 then 0 else if h ≤ 5 then 1 else h - 4
  else if D = 3 then if h ≤ 4 then 0 else if h ≤ 7 then 1 else h - 6
  else if D = 4 then if h ≤ 4 then 0 else if h ≤ 9 then 1 else 2
  else if h ≤ 6 then 0 else 1

lemma oddMin_mono {D₁ D₂ s : ℕ} (h : D₁ ≤ D₂) : oddMin D₁ s ≤ oddMin D₂ s := by
  dsimp only [oddMin]; split_ifs <;> omega

def checkC0Arith : Bool :=
  (List.range 11).all fun h =>
    (List.range 7).all fun D =>
      (List.range D).all fun s =>
        let m := oddMin D s
        min (c0Val h D / m) ((h - s) / m) ≤ s

lemma checkC0Arith_true : checkC0Arith = true := by decide

def checkDArith : Bool :=
  (List.range 11).all fun h =>
    (List.range 7).all fun D =>
      (List.range D).all fun s =>
        let m := oddMin D s
        min (h / m) ((h - s) / m) ≤ s + dVal h D

lemma checkDArith_true : checkDArith = true := by decide

lemma c0Val_arith {h D s r : ℕ} (hh : h ≤ 10)
    (hT : r * oddMin D s ≤ c0Val h D) (hV : s + r * oddMin D s ≤ h) : r ≤ s := by
  set D' := min D 6
  have hD'_le : D' ≤ D := Nat.min_le_left D 6
  have hD'_le6 : D' ≤ 6 := Nat.min_le_right D 6
  have hc0_eq : c0Val h D = c0Val h D' := by
    by_cases hD6 : D ≤ 6
    · dsimp only [D']; rw [Nat.min_eq_left hD6]
    · dsimp only [D']; rw [Nat.min_eq_right (by omega)]
      dsimp only [c0Val]
      simp [show D ≠ 0 by omega, show D ≠ 1 by omega, show D ≠ 2 by omega, show D ≠ 3 by omega, show D ≠ 4 by omega]
  have hom_le : oddMin D' s ≤ oddMin D s := oddMin_mono hD'_le
  have hT' : r * oddMin D' s ≤ c0Val h D' := by
    rw [← hc0_eq]; exact (Nat.mul_le_mul_left r hom_le).trans hT
  have hV' : s + r * oddMin D' s ≤ h := by
    have := Nat.mul_le_mul_left r hom_le; omega
  by_cases hDs : D' ≤ s
  · have hom : oddMin D' s = 1 := by simp [oddMin, hDs]
    rw [hom, mul_one] at hT' hV'
    dsimp only [c0Val] at hT'
    split_ifs at hT' <;> omega
  · have hDgt : s < D' := by omega
    have hm_pos : 0 < oddMin D' s := by dsimp only [oddMin]; split_ifs <;> omega
    have hr1 : r ≤ c0Val h D' / oddMin D' s := (Nat.le_div_iff_mul_le hm_pos).mpr hT'
    have hr2 : r ≤ (h - s) / oddMin D' s := (Nat.le_div_iff_mul_le hm_pos).mpr (by omega)
    have hchk := checkC0Arith_true
    simp only [checkC0Arith, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
    have hbd := hchk h (by omega) D' (by omega) s hDgt
    omega

lemma dVal_arith {h D s r : ℕ} (hh : h ≤ 10)
    (hT : r * oddMin D s ≤ h) (hV : s + r * oddMin D s ≤ h) : r ≤ s + dVal h D := by
  set D' := min D 6
  have hD'_le : D' ≤ D := Nat.min_le_left D 6
  have hD'_le6 : D' ≤ 6 := Nat.min_le_right D 6
  have hd_eq : dVal h D = dVal h D' := by
    by_cases hD6 : D ≤ 6
    · dsimp only [D']; rw [Nat.min_eq_left hD6]
    · dsimp only [D']; rw [Nat.min_eq_right (by omega)]
      dsimp only [dVal]
      simp [show D ≠ 0 by omega, show D ≠ 1 by omega, show D ≠ 2 by omega, show D ≠ 3 by omega, show D ≠ 4 by omega]
  rw [hd_eq]
  have hom_le : oddMin D' s ≤ oddMin D s := oddMin_mono hD'_le
  have hT' : r * oddMin D' s ≤ h := (Nat.mul_le_mul_left r hom_le).trans hT
  have hV' : s + r * oddMin D' s ≤ h := by
    have := Nat.mul_le_mul_left r hom_le; omega
  by_cases hDs : D' ≤ s
  · have hom : oddMin D' s = 1 := by simp [oddMin, hDs]
    rw [hom, mul_one] at hT' hV'
    dsimp only [dVal]
    split_ifs <;> omega
  · have hDgt : s < D' := by omega
    have hm_pos : 0 < oddMin D' s := by dsimp only [oddMin]; split_ifs <;> omega
    have hr1 : r ≤ h / oddMin D' s := (Nat.le_div_iff_mul_le hm_pos).mpr hT'
    have hr2 : r ≤ (h - s) / oddMin D' s := (Nat.le_div_iff_mul_le hm_pos).mpr (by omega)
    have hchk := checkDArith_true
    simp only [checkDArith, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
    have hbd := hchk h (by omega) D' (by omega) s hDgt
    omega

/-- Non-uniform `d = 0` arithmetic for `(h = 9, |T| <= 5, |T_lo| <= 2, D_lo = 4, D_hi = 5)`. -/
lemma nonunif_h9_arith {s r_lo r_hi : ℕ}
    (hlo : r_lo * oddMin 4 s ≤ 2)
    (hT : r_lo * oddMin 4 s + r_hi * oddMin 5 s ≤ 5)
    (hV : s + r_lo * oddMin 4 s + r_hi * oddMin 5 s ≤ 9) : r_lo + r_hi ≤ s := by
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ 5 ≤ s := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | hs5
  · simp [oddMin] at hlo hT hV; omega
  · simp [oddMin] at hlo hT hV; omega
  · simp [oddMin] at hlo hT hV; omega
  · simp [oddMin] at hlo hT hV; omega
  · simp [oddMin] at hlo hT hV; omega
  · simp [oddMin, show 4 ≤ s by omega, show 5 ≤ s by omega] at hlo hT hV; omega

/-- Non-uniform `d = 0` arithmetic for `(h = 7, |T| <= 3, |T_lo| <= 1, D_lo = 2, D_hi = 3)`. -/
lemma nonunif_h7_arith {s r_lo r_hi : ℕ}
    (hlo : r_lo * oddMin 2 s ≤ 1)
    (hT : r_lo * oddMin 2 s + r_hi * oddMin 3 s ≤ 3)
    (hV : s + r_lo * oddMin 2 s + r_hi * oddMin 3 s ≤ 7) : r_lo + r_hi ≤ s := by
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ 3 ≤ s := by omega
  rcases hs with rfl | rfl | rfl | hs3
  · simp [oddMin] at hlo hT hV; omega
  · simp [oddMin] at hlo hT hV; omega
  · simp [oddMin] at hlo hT hV; omega
  · simp [oddMin, show 2 ≤ s by omega, show 3 ≤ s by omega] at hlo hT hV; omega

/-- Check that a monotone tuple `(3, s1, s2, s3, s4, s5)` passes the plain unified `u_slack` 5-step trace. -/
def passPlain (s1 s2 s3 s4 s5 : ℕ) : Bool :=
  let n1_5 := dVal (13 - s5) (11 - s5)
  let ok4 := min n1_5 (13 - s4) ≤ c0Val (13 - s4) (11 - s4)
  let n1_4 := n1_5 + dVal (13 - s4) (10 - s4)
  let ok3 := min n1_4 (13 - s3) ≤ c0Val (13 - s3) (10 - s3)
  let n1_3 := n1_4 + dVal (13 - s3) (9 - s3)
  let ok2 := min n1_3 (13 - s2) ≤ c0Val (13 - s2) (9 - s2)
  let n1_2 := n1_3 + dVal (13 - s2) (8 - s2)
  let ok1 := min n1_2 (13 - s1) ≤ c0Val (13 - s1) (8 - s1)
  ok4 && ok3 && ok2 && ok1

/-- Pruned verifier over all monotone `(s1..s5)` in `[3..13]` with `2 + sum minCost <= 23`. -/
def checkAllPlain : Bool :=
  (List.range 11).all fun i1 =>
    let s1 := i1 + 3
    let rem1 := 21 - minCost s1
    if 21 < minCost s1 then true else
    (List.range (14 - s1)).all fun i2 =>
      let s2 := s1 + i2
      if rem1 < minCost s2 then true else
      let rem2 := rem1 - minCost s2
      (List.range (14 - s2)).all fun i3 =>
        let s3 := s2 + i3
        if rem2 < minCost s3 then true else
        let rem3 := rem2 - minCost s3
        (List.range (14 - s3)).all fun i4 =>
          let s4 := s3 + i4
          if rem3 < minCost s4 then true else
          let rem4 := rem3 - minCost s4
          (List.range (14 - s4)).all fun i5 =>
            let s5 := s4 + i5
            if rem4 < minCost s5 then true else
            if (s1 == 4 && s2 == 6 && s3 == 6 && s4 == 6 && s5 == 6) ||
               (s1 == 6 && s2 == 6 && s3 == 6 && s4 == 6 && s5 == 6) then true
            else passPlain s1 s2 s3 s4 s5

set_option maxHeartbeats 800000 in
lemma checkAllPlain_true : checkAllPlain = true := by decide

lemma passPlain_of_bounds {s1 s2 s3 s4 s5 : ℕ}
    (h1 : 3 ≤ s1) (h12 : s1 ≤ s2) (h23 : s2 ≤ s3) (h34 : s3 ≤ s4) (h45 : s4 ≤ s5) (h5 : s5 ≤ 13)
    (hcost : 2 + minCost s1 + minCost s2 + minCost s3 + minCost s4 + minCost s5 ≤ 23)
    (hne1 : ¬ (s1 = 4 ∧ s2 = 6 ∧ s3 = 6 ∧ s4 = 6 ∧ s5 = 6))
    (hne2 : ¬ (s1 = 6 ∧ s2 = 6 ∧ s3 = 6 ∧ s4 = 6 ∧ s5 = 6)) :
    passPlain s1 s2 s3 s4 s5 = true := by
  have hall := checkAllPlain_true
  simp only [checkAllPlain, List.all_eq_true, List.mem_range] at hall
  have hstep := hall (s1 - 3) (by omega)
  have hs1 : s1 - 3 + 3 = s1 := by omega
  rw [hs1, if_neg (by omega)] at hstep
  simp only [List.all_eq_true, List.mem_range] at hstep
  have hstep2 := hstep (s2 - s1) (by omega)
  have hs2 : s1 + (s2 - s1) = s2 := by omega
  rw [hs2, if_neg (by omega)] at hstep2
  simp only [List.all_eq_true, List.mem_range] at hstep2
  have hstep3 := hstep2 (s3 - s2) (by omega)
  have hs3 : s2 + (s3 - s2) = s3 := by omega
  rw [hs3, if_neg (by omega)] at hstep3
  simp only [List.all_eq_true, List.mem_range] at hstep3
  have hstep4 := hstep3 (s4 - s3) (by omega)
  have hs4 : s3 + (s4 - s3) = s4 := by omega
  rw [hs4, if_neg (by omega)] at hstep4
  simp only [List.all_eq_true, List.mem_range] at hstep4
  have hstep5 := hstep4 (s5 - s4) (by omega)
  have hs5 : s4 + (s5 - s4) = s5 := by omega
  rw [hs5, if_neg (by omega)] at hstep5
  have hcond : ((s1 == 4 && s2 == 6 && s3 == 6 && s4 == 6 && s5 == 6) ||
                (s1 == 6 && s2 == 6 && s3 == 6 && s4 == 6 && s5 == 6)) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    constructor <;> tauto
  rw [hcond] at hstep5
  simpa using hstep5

/-- Double-counting lemma: if `R : Finset (Fin 13)` satisfies `|R| = 6` and
`4 * (∑_{v ∈ R} d3 v) > 6 * |L3| + 30`, contradiction! Hence on `s_5 = 6` with `4*(S_tot - 7) > 6*|L3| + 30`,
at most `6` vertices of `U_5` have `d3 v = 1`. -/
lemma linear_sum_inter_4x_le
    {L3 : Finset (Finset (Fin 13))}
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (R : Finset (Fin 13)) :
    4 * (∑ v ∈ R, (L3.filter fun b => v ∈ b).card) ≤ 6 * L3.card + R.card * (R.card - 1) := by
  have hswap : ∑ v ∈ R, (L3.filter fun b => v ∈ b).card = ∑ b ∈ L3, (b ∩ R).card := by
    calc ∑ v ∈ R, (L3.filter fun b => v ∈ b).card
        = ∑ v ∈ R, ∑ b ∈ L3, if v ∈ b then 1 else 0 := Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
      _ = ∑ b ∈ L3, ∑ v ∈ R, if v ∈ b then 1 else 0 := Finset.sum_comm
      _ = ∑ b ∈ L3, (b ∩ R).card := Finset.sum_congr rfl fun b _ => by
          rw [← Finset.card_filter]; congr 1; ext v; simp [Finset.mem_inter, and_comm]
  rw [hswap, Finset.mul_sum]
  have hpt : ∀ b ∈ L3, 4 * (b ∩ R).card ≤ 6 + (b ∩ R).card * ((b ∩ R).card - 1) := fun b _ => by
    set x := (b ∩ R).card
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ 3 ≤ x := by omega
    rcases hx with hx0 | hx1 | hx2 | hx3
    · rw [hx0]; decide
    · rw [hx1]; decide
    · rw [hx2]
    · zify [show 1 ≤ x by omega]; nlinarith
  have hpairs : ∑ b ∈ L3, (b ∩ R).card * ((b ∩ R).card - 1) ≤ R.card * (R.card - 1) := by
    -- Ordered pairs (u, v) in R x R with u != v: each lies in <= 1 block of L3!
    let P : Finset (Fin 13 × Fin 13) := (R ×ˢ R).filter fun p => p.1 ≠ p.2
    have hPcard : P.card = R.card * (R.card - 1) := by
      have hdiag : (R ×ˢ R).filter (fun p => p.1 = p.2) = R.image fun v => (v, v) := by
        ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hu, _⟩, heq⟩ => ⟨u, hu, rfl, heq⟩, fun ⟨w, hw, h1, h2⟩ => ⟨⟨h1 ▸ hw, h2 ▸ hw⟩, h1.symm.trans h2⟩⟩
      have hcomp : P.card + ((R ×ˢ R).filter fun p => p.1 = p.2).card = (R ×ˢ R).card := by
        have := Finset.card_filter_add_card_filter_not (s := R ×ˢ R) (p := fun p => p.1 ≠ p.2)
        simpa [P] using this
      rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_product] at hcomp
      rcases Nat.eq_zero_or_pos R.card with h0 | hpos
      · simp [h0] at hcomp ⊢; omega
      · zify [hpos] at hcomp ⊢; nlinarith
    let Pb : Finset (Fin 13) → Finset (Fin 13 × Fin 13) := fun b => ((b ∩ R) ×ˢ (b ∩ R)).filter fun p => p.1 ≠ p.2
    have hPb_card : ∀ b, (Pb b).card = (b ∩ R).card * ((b ∩ R).card - 1) := fun b => by
      have hdiag : ((b ∩ R) ×ˢ (b ∩ R)).filter (fun p => p.1 = p.2) = (b ∩ R).image fun v => (v, v) := by
        ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hu, _⟩, heq⟩ => ⟨u, hu, rfl, heq⟩, fun ⟨w, hw, h1, h2⟩ => ⟨⟨h1 ▸ hw, h2 ▸ hw⟩, h1.symm.trans h2⟩⟩
      have hcomp : (Pb b).card + (((b ∩ R) ×ˢ (b ∩ R)).filter fun p => p.1 = p.2).card = ((b ∩ R) ×ˢ (b ∩ R)).card := by
        have := Finset.card_filter_add_card_filter_not (s := (b ∩ R) ×ˢ (b ∩ R)) (p := fun p => p.1 ≠ p.2)
        simpa [Pb] using this
      rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_product] at hcomp
      rcases Nat.eq_zero_or_pos (b ∩ R).card with h0 | hpos
      · simp [h0] at hcomp ⊢; omega
      · zify [hpos] at hcomp ⊢; nlinarith
    have hpw : (L3 : Set (Finset (Fin 13))).PairwiseDisjoint Pb := by
      intro b1 hb1 b2 hb2 hne; change Disjoint (Pb b1) (Pb b2)
      rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
      have h1' := Finset.mem_filter.mp h1; have h2' := Finset.mem_filter.mp h2
      have huv : u ≠ v := h1'.2
      have hsub : ({u, v} : Finset (Fin 13)) ⊆ b1 ∩ b2 := Finset.insert_subset_iff.mpr
        ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_product.mp h1'.1).1).1,
                               (Finset.mem_inter.mp (Finset.mem_product.mp h2'.1).1).1⟩,
         Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
           ⟨(Finset.mem_inter.mp (Finset.mem_product.mp h1'.1).2).1,
            (Finset.mem_inter.mp (Finset.mem_product.mp h2'.1).2).1⟩)⟩
      have h2c : 2 ≤ (b1 ∩ b2).card := (Finset.card_pair huv).symm ▸ Finset.card_le_card hsub
      have := hlin b1 hb1 b2 hb2 hne; omega
    have hsubP : L3.biUnion Pb ⊆ P := fun ⟨u, v⟩ h => by
      obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp h
      have hb' := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_inter.mp (Finset.mem_product.mp hb'.1).1).2,
        (Finset.mem_inter.mp (Finset.mem_product.mp hb'.1).2).2⟩, hb'.2⟩
    calc ∑ b ∈ L3, (b ∩ R).card * ((b ∩ R).card - 1)
        = ∑ b ∈ L3, (Pb b).card := Finset.sum_congr rfl fun b _ => (hPb_card b).symm
      _ = (L3.biUnion Pb).card := (Finset.card_biUnion hpw).symm
      _ ≤ P.card := Finset.card_le_card hsubP
      _ = R.card * (R.card - 1) := hPcard
  calc ∑ b ∈ L3, 4 * (b ∩ R).card
      ≤ ∑ b ∈ L3, (6 + (b ∩ R).card * ((b ∩ R).card - 1)) := Finset.sum_le_sum hpt
    _ = 6 * L3.card + ∑ b ∈ L3, (b ∩ R).card * ((b ∩ R).card - 1) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 6 * L3.card + R.card * (R.card - 1) := Nat.add_le_add_left hpairs _

/-- Same pair-budget lemma with `2 * x <= 2 + x * (x - 1)` (used for `exists_pair_inter_le_3`). -/
lemma linear_sum_inter_2x_le
    {L3 : Finset (Finset (Fin 13))}
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (R : Finset (Fin 13)) :
    2 * (∑ v ∈ R, (L3.filter fun b => v ∈ b).card) ≤ 2 * L3.card + R.card * (R.card - 1) := by
  have hswap : ∑ v ∈ R, (L3.filter fun b => v ∈ b).card = ∑ b ∈ L3, (b ∩ R).card := by
    calc ∑ v ∈ R, (L3.filter fun b => v ∈ b).card
        = ∑ v ∈ R, ∑ b ∈ L3, if v ∈ b then 1 else 0 := Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
      _ = ∑ b ∈ L3, ∑ v ∈ R, if v ∈ b then 1 else 0 := Finset.sum_comm
      _ = ∑ b ∈ L3, (b ∩ R).card := Finset.sum_congr rfl fun b _ => by
          rw [← Finset.card_filter]; congr 1; ext v; simp [Finset.mem_inter, and_comm]
  -- Reuse exact pairs bound via 4*x vs 2*x directly:
  have hpairs : ∑ b ∈ L3, (b ∩ R).card * ((b ∩ R).card - 1) ≤ R.card * (R.card - 1) := by
    let P : Finset (Fin 13 × Fin 13) := (R ×ˢ R).filter fun p => p.1 ≠ p.2
    have hPcard : P.card = R.card * (R.card - 1) := by
      have hdiag : (R ×ˢ R).filter (fun p => p.1 = p.2) = R.image fun v => (v, v) := by
        ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hu, _⟩, heq⟩ => ⟨u, hu, rfl, heq⟩, fun ⟨w, hw, h1, h2⟩ => ⟨⟨h1 ▸ hw, h2 ▸ hw⟩, h1.symm.trans h2⟩⟩
      have hcomp : P.card + ((R ×ˢ R).filter fun p => p.1 = p.2).card = (R ×ˢ R).card := by
        have := Finset.card_filter_add_card_filter_not (s := R ×ˢ R) (p := fun p => p.1 ≠ p.2); simpa [P] using this
      rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_product] at hcomp
      rcases Nat.eq_zero_or_pos R.card with h0 | hpos
      · simp [h0] at hcomp ⊢; omega
      · zify [hpos] at hcomp ⊢; nlinarith
    let Pb : Finset (Fin 13) → Finset (Fin 13 × Fin 13) := fun b => ((b ∩ R) ×ˢ (b ∩ R)).filter fun p => p.1 ≠ p.2
    have hPb_card : ∀ b, (Pb b).card = (b ∩ R).card * ((b ∩ R).card - 1) := fun b => by
      have hdiag : ((b ∩ R) ×ˢ (b ∩ R)).filter (fun p => p.1 = p.2) = (b ∩ R).image fun v => (v, v) := by
        ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hu, _⟩, heq⟩ => ⟨u, hu, rfl, heq⟩, fun ⟨w, hw, h1, h2⟩ => ⟨⟨h1 ▸ hw, h2 ▸ hw⟩, h1.symm.trans h2⟩⟩
      have hcomp : (Pb b).card + (((b ∩ R) ×ˢ (b ∩ R)).filter fun p => p.1 = p.2).card = ((b ∩ R) ×ˢ (b ∩ R)).card := by
        have := Finset.card_filter_add_card_filter_not (s := (b ∩ R) ×ˢ (b ∩ R)) (p := fun p => p.1 ≠ p.2); simpa [Pb] using this
      rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_product] at hcomp
      rcases Nat.eq_zero_or_pos (b ∩ R).card with h0 | hpos
      · simp [h0] at hcomp ⊢; omega
      · zify [hpos] at hcomp ⊢; nlinarith
    have hpw : (L3 : Set (Finset (Fin 13))).PairwiseDisjoint Pb := by
      intro b1 hb1 b2 hb2 hne; change Disjoint (Pb b1) (Pb b2)
      rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
      have h1' := Finset.mem_filter.mp h1; have h2' := Finset.mem_filter.mp h2
      have hsub : ({u, v} : Finset (Fin 13)) ⊆ b1 ∩ b2 := Finset.insert_subset_iff.mpr
        ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_product.mp h1'.1).1).1,
                               (Finset.mem_inter.mp (Finset.mem_product.mp h2'.1).1).1⟩,
         Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
           ⟨(Finset.mem_inter.mp (Finset.mem_product.mp h1'.1).2).1,
            (Finset.mem_inter.mp (Finset.mem_product.mp h2'.1).2).1⟩)⟩
      have h2c : 2 ≤ (b1 ∩ b2).card := (Finset.card_pair h1'.2).symm ▸ Finset.card_le_card hsub
      have := hlin b1 hb1 b2 hb2 hne; omega
    have hsubP : L3.biUnion Pb ⊆ P := fun ⟨u, v⟩ h => by
      obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp h
      have hb' := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_inter.mp (Finset.mem_product.mp hb'.1).1).2,
        (Finset.mem_inter.mp (Finset.mem_product.mp hb'.1).2).2⟩, hb'.2⟩
    calc ∑ b ∈ L3, (b ∩ R).card * ((b ∩ R).card - 1)
        = ∑ b ∈ L3, (Pb b).card := Finset.sum_congr rfl fun b _ => (hPb_card b).symm
      _ = (L3.biUnion Pb).card := (Finset.card_biUnion hpw).symm
      _ ≤ P.card := Finset.card_le_card hsubP
      _ = R.card * (R.card - 1) := hPcard
  rw [hswap, Finset.mul_sum]
  calc ∑ b ∈ L3, 2 * (b ∩ R).card
      ≤ ∑ b ∈ L3, (2 + (b ∩ R).card * ((b ∩ R).card - 1)) := Finset.sum_le_sum fun b _ => by
          set x := (b ∩ R).card
          have : x = 0 ∨ x = 1 ∨ 2 ≤ x := by omega
          rcases this with hx0 | hx1 | hx2
          · rw [hx0]; decide
          · rw [hx1]
          · zify [show 1 ≤ x by omega]; nlinarith
    _ = 2 * L3.card + ∑ b ∈ L3, (b ∩ R).card * ((b ∩ R).card - 1) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * L3.card + R.card * (R.card - 1) := Nat.add_le_add_left hpairs _

set_option maxHeartbeats 1200000 in
/-- In `(3, 6, 6, 6, 6, 6)`, all 11 blocks of `L3` are triples, and two of the five size-6 colors
intersect in at most 3 points. -/
lemma exists_pair_inter_le_3
    {L3 : Finset (Finset (Fin 13))} {c3 : L3 → Fin 6}
    (hc3 : IsProper6 L3 c3)
    (hsz : ∀ b ∈ L3, 3 ≤ b.card ∧ b.card ≤ 5)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : ∑ b ∈ L3, (b.card * (b.card - 1) - 2) ≤ 46)
    (hsupp : (L3.biUnion id).card = 13)
    (hs0 : (colorSupp L3 c3 ⟨0, by decide⟩).card = 3)
    (hs15 : ∀ i : Fin 6, 1 ≤ i.1 → (colorSupp L3 c3 i).card = 6)
    (hinter0 : ∀ j : Fin 6, 1 ≤ j.1 → (colorSupp L3 c3 ⟨0, by decide⟩ ∩ colorSupp L3 c3 j).Nonempty) :
    (∀ b ∈ L3, b.card = 3) ∧ L3.card = 11 ∧
    ∃ i j : Fin 6, 1 ≤ i.1 ∧ 1 ≤ j.1 ∧ i ≠ j ∧ (colorSupp L3 c3 i ∩ colorSupp L3 c3 j).card ≤ 3 := by
  -- First show all blocks are triples and L3.card = 11!
  have hsum_sz : ∑ b ∈ L3, b.card = 33 := by
    let cls : Fin 6 → Finset (Finset (Fin 13)) := fun i => (L3.attach.filter fun X => c3 X = i).image Subtype.val
    have hpw : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint cls := by
      intro i _ j _ hij; change Disjoint (cls i) (cls j)
      rw [Finset.disjoint_left]; intro b h1 h2
      obtain ⟨X1, hX1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨X2, hX2, hXeq⟩ := Finset.mem_image.mp h2
      have h12 : X1 = X2 := Subtype.ext hXeq.symm
      exact hij ((Finset.mem_filter.mp hX1).2.symm.trans (h12 ▸ (Finset.mem_filter.mp hX2).2))
    have hbi : Finset.univ.biUnion cls = L3 := by
      ext b; simp only [cls, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, Finset.mem_attach]
      exact ⟨fun ⟨_, X, _, h⟩ => h ▸ X.2, fun hb => ⟨c3 ⟨b, hb⟩, ⟨b, hb⟩, rfl, rfl⟩⟩
    have hper : ∀ i : Fin 6, ∑ b ∈ cls i, b.card = (colorSupp L3 c3 i).card := fun i => by
      have hpw_i : (cls i : Set (Finset (Fin 13))).PairwiseDisjoint id := by
        intro b1 h1 b2 h2 hne
        obtain ⟨X1, hX1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨X2, hX2, rfl⟩ := Finset.mem_image.mp h2
        change Disjoint X1.1 X2.1
        rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hemp
        exact hc3 X1 X2 (fun h => hne (congrArg Subtype.val h)) (Finset.nonempty_iff_ne_empty.mpr hemp)
          ((Finset.mem_filter.mp hX1).2.trans (Finset.mem_filter.mp hX2).2.symm)
      have heq : (cls i).biUnion id = colorSupp L3 c3 i := by
        ext v; simp only [cls, colorSupp, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, id]
        exact ⟨fun ⟨_, ⟨X, hX, rfl⟩, hv⟩ => ⟨X, hX, hv⟩, fun ⟨X, hX, hv⟩ => ⟨X.1, ⟨X, hX, rfl⟩, hv⟩⟩
      rw [← heq, Finset.card_biUnion hpw_i]; rfl
    rw [← hbi, Finset.sum_biUnion hpw]
    calc ∑ i : Fin 6, ∑ b ∈ cls i, b.card = ∑ i : Fin 6, (colorSupp L3 c3 i).card := Finset.sum_congr rfl fun i _ => hper i
      _ = 33 := by
          rw [Fin.sum_univ_six]
          change (colorSupp L3 c3 ⟨0, by decide⟩).card + (colorSupp L3 c3 ⟨1, by decide⟩).card +
            (colorSupp L3 c3 ⟨2, by decide⟩).card + (colorSupp L3 c3 ⟨3, by decide⟩).card +
            (colorSupp L3 c3 ⟨4, by decide⟩).card + (colorSupp L3 c3 ⟨5, by decide⟩).card = 33
          rw [hs0, hs15 ⟨1, by decide⟩ (by decide), hs15 ⟨2, by decide⟩ (by decide),
              hs15 ⟨3, by decide⟩ (by decide), hs15 ⟨4, by decide⟩ (by decide), hs15 ⟨5, by decide⟩ (by decide)]
  have hall3 : ∀ b ∈ L3, b.card = 3 := by
    have hdiff : ∑ b ∈ L3, (3 * (b.card * (b.card - 1) - 2) - 4 * b.card) ≤ 6 := by
      have h1 : 3 * ∑ b ∈ L3, (b.card * (b.card - 1) - 2) ≤ 138 := by omega
      have h2 : 4 * ∑ b ∈ L3, b.card = 132 := by omega
      have hpt : ∀ b ∈ L3, 4 * b.card ≤ 3 * (b.card * (b.card - 1) - 2) := fun b hb => by
        have := hsz b hb; have : b.card = 3 ∨ b.card = 4 ∨ b.card = 5 := by omega
        rcases this with h | h | h <;> rw [h] <;> decide
      have heq : ∑ b ∈ L3, (3 * (b.card * (b.card - 1) - 2) - 4 * b.card) + ∑ b ∈ L3, 4 * b.card =
          ∑ b ∈ L3, 3 * (b.card * (b.card - 1) - 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b hb => Nat.sub_add_cancel (hpt b hb)
      rw [← Finset.mul_sum, ← Finset.mul_sum] at heq; omega
    intro b hb; by_contra hne3
    have h14 : 14 ≤ 3 * (b.card * (b.card - 1) - 2) - 4 * b.card := by
      have := hsz b hb; have : b.card = 4 ∨ b.card = 5 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    have hle := Finset.single_le_sum (f := fun x => 3 * (x.card * (x.card - 1) - 2) - 4 * x.card) (fun _ _ => Nat.zero_le _) hb
    omega
  have hL3_11 : L3.card = 11 := by
    have : ∑ b ∈ L3, b.card = 3 * L3.card := by
      calc ∑ b ∈ L3, b.card = ∑ _b ∈ L3, 3 := Finset.sum_congr rfl fun b hb => hall3 b hb
        _ = 3 * L3.card := by simp [mul_comm]
    omega
  refine ⟨hall3, hL3_11, ?_⟩
  by_contra hall_ge4; push Not at hall_ge4
  -- Let L' = blocks of colors 1..5 (card 10), and d' v = #{i >= 1 : v in S i} = #{b in L' : v in b}!
  let I15 : Finset (Fin 6) := Finset.univ.erase ⟨0, by decide⟩
  let S : Fin 6 → Finset (Fin 13) := colorSupp L3 c3
  let d' : Fin 13 → ℕ := fun v => (I15.filter fun i => v ∈ S i).card
  let L' : Finset (Finset (Fin 13)) := (L3.attach.filter fun X => 1 ≤ (c3 X).1).image Subtype.val
  have hL'sub : L' ⊆ L3 := fun b hb => by obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hb; exact X.2
  have hcls0_card : (L3.attach.filter fun X => c3 X = ⟨0, by decide⟩).card = 1 := by
    have hpw : ((L3.attach.filter fun X => c3 X = ⟨0, by decide⟩) : Set L3).PairwiseDisjoint (fun X => X.1) := by
      intro X hX Y hY hne; change Disjoint X.1 Y.1
      rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hemp
      exact hc3 X Y hne (Finset.nonempty_iff_ne_empty.mpr hemp)
        ((Finset.mem_filter.mp hX).2.trans (Finset.mem_filter.mp hY).2.symm)
    have hc3' : 3 * (L3.attach.filter fun X => c3 X = ⟨0, by decide⟩).card = 3 := by
      calc 3 * (L3.attach.filter fun X => c3 X = ⟨0, by decide⟩).card
          = ∑ _X ∈ L3.attach.filter (fun X => c3 X = ⟨0, by decide⟩), 3 := by simp [mul_comm]
        _ = ∑ X ∈ L3.attach.filter (fun X => c3 X = ⟨0, by decide⟩), X.1.card := Finset.sum_congr rfl fun X _ => (hall3 X.1 X.2).symm
        _ = (colorSupp L3 c3 ⟨0, by decide⟩).card := (Finset.card_biUnion hpw).symm
        _ = 3 := hs0
    omega
  have hL'card : L'.card = 10 := by
    have hinj : Set.InjOn (Subtype.val : L3 → Finset (Fin 13)) (L3.attach.filter fun X => 1 ≤ (c3 X).1) :=
      fun _ _ _ _ h => Subtype.ext h
    rw [Finset.card_image_of_injOn hinj]
    have hcomp : (L3.attach.filter fun X => 1 ≤ (c3 X).1).card + (L3.attach.filter fun X => c3 X = ⟨0, by decide⟩).card = L3.attach.card := by
      have heq : (L3.attach.filter fun X => c3 X = ⟨0, by decide⟩) = L3.attach.filter fun X => ¬ 1 ≤ (c3 X).1 := by
        ext X; simp only [Finset.mem_filter, Finset.mem_attach, true_and, Fin.ext_iff]; omega
      rw [heq]; exact Finset.card_filter_add_card_filter_not _
    rw [Finset.card_attach, hL3_11, hcls0_card] at hcomp; omega
  have hd'_eq : ∀ v : Fin 13, d' v = (L'.filter fun b => v ∈ b).card := fun v => by
    symm
    refine Finset.card_bij (fun b hb => c3 ⟨b, hL'sub (Finset.mem_filter.mp hb).1⟩) ?_ ?_ ?_
    · intro b hb
      have hb' := Finset.mem_filter.mp hb
      obtain ⟨X, hXf, hXeq⟩ := Finset.mem_image.mp hb'.1
      have hX1 : 1 ≤ (c3 X).1 := (Finset.mem_filter.mp hXf).2
      have hXeq' : (⟨b, hL'sub hb'.1⟩ : L3) = X := Subtype.ext hXeq.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 => by rw [← hXeq', h0] at hX1; simp at hX1, Finset.mem_univ _⟩, ?_⟩
      exact Finset.mem_biUnion.mpr ⟨⟨b, hL'sub hb'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, hb'.2⟩
    · intro b1 h1 b2 h2 heq
      by_contra hne
      exact hc3 ⟨b1, hL'sub (Finset.mem_filter.mp h1).1⟩ ⟨b2, hL'sub (Finset.mem_filter.mp h2).1⟩
        (fun h => hne (congrArg Subtype.val h))
        ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩⟩ heq
    · intro i hi
      have hi' := Finset.mem_filter.mp hi
      have hi1 : 1 ≤ i.1 := by have hne0 := (Finset.mem_erase.mp hi'.1).1; have : i.1 ≠ 0 := fun h => hne0 (Fin.ext h); omega
      obtain ⟨X, hXf, hvX⟩ := Finset.mem_biUnion.mp hi'.2
      have hXc : c3 X = i := (Finset.mem_filter.mp hXf).2
      refine ⟨X.1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hXc ▸ hi1⟩, rfl⟩, hvX⟩, hXc⟩
  have hd'_le5 : ∀ v : Fin 13, d' v ≤ 5 := fun v =>
    (Finset.card_le_card (Finset.filter_subset _ I15)).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
  have hsum_d' : ∑ v : Fin 13, d' v = 30 := by
    calc ∑ v : Fin 13, d' v
        = ∑ v : Fin 13, ∑ i ∈ I15, if v ∈ S i then 1 else 0 := Finset.sum_congr rfl fun v _ => by dsimp only [d']; rw [Finset.card_filter]
      _ = ∑ i ∈ I15, ∑ v : Fin 13, if v ∈ S i then 1 else 0 := Finset.sum_comm
      _ = ∑ i ∈ I15, (S i).card := Finset.sum_congr rfl fun i _ => by rw [← Finset.card_filter]; congr 1; ext v; simp
      _ = ∑ _i ∈ I15, 6 := Finset.sum_congr rfl fun i hi => hs15 i (by have h := (Finset.mem_erase.mp hi).1; have : i.1 ≠ 0 := fun h0 => h (Fin.ext h0); omega)
      _ = 30 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  -- Sum over distinct ordered pairs (i, j) in I15 of |S i ∩ S j| >= 20 * 4 = 80!
  have hsum_pairs : 80 ≤ ∑ v : Fin 13, d' v * (d' v - 1) := by
    let P15 : Finset (Fin 6 × Fin 6) := (I15 ×ˢ I15).filter fun p => p.1 ≠ p.2
    have hP15_c : P15.card = 20 := by decide
    have hpt4 : ∀ p ∈ P15, 4 ≤ (S p.1 ∩ S p.2).card := fun ⟨i, j⟩ hp => by
      have hp' := Finset.mem_filter.mp hp
      have hi1 : 1 ≤ i.1 := by have h := (Finset.mem_erase.mp (Finset.mem_product.mp hp'.1).1).1; have : i.1 ≠ 0 := fun h0 => h (Fin.ext h0); omega
      have hj1 : 1 ≤ j.1 := by have h := (Finset.mem_erase.mp (Finset.mem_product.mp hp'.1).2).1; have : j.1 ≠ 0 := fun h0 => h (Fin.ext h0); omega
      exact hall_ge4 i j hi1 hj1 hp'.2
    have hdouble : ∑ p ∈ P15, (S p.1 ∩ S p.2).card = ∑ v : Fin 13, d' v * (d' v - 1) := by
      calc ∑ p ∈ P15, (S p.1 ∩ S p.2).card
          = ∑ p ∈ P15, ∑ v : Fin 13, if v ∈ S p.1 ∧ v ∈ S p.2 then 1 else 0 :=
              Finset.sum_congr rfl fun p _ => by rw [← Finset.card_filter]; congr 1; ext v; simp [Finset.mem_inter]
        _ = ∑ v : Fin 13, ∑ p ∈ P15, if v ∈ S p.1 ∧ v ∈ S p.2 then 1 else 0 := Finset.sum_comm
        _ = ∑ v : Fin 13, d' v * (d' v - 1) := Finset.sum_congr rfl fun v _ => by
            rw [← Finset.card_filter]
            let Av := I15.filter fun i => v ∈ S i
            have heq : P15.filter (fun p => v ∈ S p.1 ∧ v ∈ S p.2) = (Av ×ˢ Av).filter fun p => p.1 ≠ p.2 := by
              ext ⟨i, j⟩; simp only [P15, Av, Finset.mem_filter, Finset.mem_product]
              exact ⟨fun ⟨⟨⟨hi, hj⟩, hne⟩, hvi, hvj⟩ => ⟨⟨⟨hi, hvi⟩, ⟨hj, hvj⟩⟩, hne⟩,
                     fun ⟨⟨⟨hi, hvi⟩, ⟨hj, hvj⟩⟩, hne⟩ => ⟨⟨⟨hi, hj⟩, hne⟩, hvi, hvj⟩⟩
            rw [heq]
            have hdiag : (Av ×ˢ Av).filter (fun p => p.1 = p.2) = Av.image fun i => (i, i) := by
              ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
              exact ⟨fun ⟨⟨hi, _⟩, h⟩ => ⟨i, hi, rfl, h⟩, fun ⟨k, hk, h1, h2⟩ => ⟨⟨h1 ▸ hk, h2 ▸ hk⟩, h1.symm.trans h2⟩⟩
            have hcomp : ((Av ×ˢ Av).filter fun p => p.1 ≠ p.2).card + ((Av ×ˢ Av).filter fun p => p.1 = p.2).card = (Av ×ˢ Av).card := by
              simpa using Finset.card_filter_add_card_filter_not (s := Av ×ˢ Av) (p := fun p => p.1 ≠ p.2)
            rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_product] at hcomp
            change ((Av ×ˢ Av).filter fun p => p.1 ≠ p.2).card = Av.card * (Av.card - 1)
            rcases Nat.eq_zero_or_pos Av.card with h0 | hpos
            · simp [h0] at hcomp ⊢; omega
            · zify [hpos] at hcomp ⊢; nlinarith
    calc 80 = ∑ _p ∈ P15, 4 := by rw [Finset.sum_const, smul_eq_mul, hP15_c]
      _ ≤ ∑ p ∈ P15, (S p.1 ∩ S p.2).card := Finset.sum_le_sum hpt4
      _ = ∑ v : Fin 13, d' v * (d' v - 1) := hdouble
  -- Let W = {v | 4 <= d' v}, k = W.card, SW = sum_{v in W} d' v, M12 = {v | d' v = 1 ∨ d' v = 2}!
  let W : Finset (Fin 13) := Finset.univ.filter fun v => 4 ≤ d' v
  let M12 : Finset (Fin 13) := Finset.univ.filter fun v => d' v = 1 ∨ d' v = 2
  set k := W.card; set SW := ∑ v ∈ W, d' v; set m := M12.card
  -- Key identity: for every v with d' v <= 5:
  --   d'(v)*(d'(v)-1) + 2*1_{v in M12} <= 2*d'(v) + (if v in W then 6*d'(v) - 20 else 0)!
  have hkey_pt : ∀ v : Fin 13,
      d' v * (d' v - 1) + (if v ∈ M12 then 2 else 0) = 2 * d' v + (if v ∈ W then 6 * d' v - 20 else 0) := by
    intro v; have h5 := hd'_le5 v
    have hc : d' v = 0 ∨ d' v = 1 ∨ d' v = 2 ∨ d' v = 3 ∨ d' v = 4 ∨ d' v = 5 := by omega
    rcases hc with h | h | h | h | h | h <;> simp [W, M12, h]
  have hsum_key : ∑ v : Fin 13, d' v * (d' v - 1) + 2 * m = 2 * 30 + (6 * SW - 20 * k) := by
    have h1 : ∑ v : Fin 13, (d' v * (d' v - 1) + if v ∈ M12 then 2 else 0) =
        ∑ v : Fin 13, (2 * d' v + if v ∈ W then 6 * d' v - 20 else 0) := Finset.sum_congr rfl fun v _ => hkey_pt v
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_d'] at h1
    have hm_eq : ∑ v : Fin 13, (if v ∈ M12 then 2 else 0) = 2 * m := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      have hfm : (Finset.univ.filter fun v : Fin 13 => v ∈ M12) = M12 := by ext v; simp
      rw [hfm]
    have hW_eq : ∑ v : Fin 13, (if v ∈ W then 6 * d' v - 20 else 0) = 6 * SW - 20 * k := by
      rw [← Finset.sum_filter]
      have hfw : Finset.univ.filter (fun v : Fin 13 => v ∈ W) = W := by ext v; simp
      rw [hfw]
      have hge20 : ∀ v ∈ W, 20 ≤ 6 * d' v := fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
      have hadd : ∑ v ∈ W, (6 * d' v - 20) + ∑ _v ∈ W, 20 = ∑ v ∈ W, 6 * d' v := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (hge20 v hv)
      rw [Finset.sum_const, smul_eq_mul, mul_comm, ← Finset.mul_sum] at hadd
      change ∑ v ∈ W, (6 * d' v - 20) = 6 * SW - 20 * k
      omega
    rw [hm_eq, hW_eq] at h1; exact h1
  have hSW_ge4k : 4 * k ≤ SW := by
    calc 4 * k = ∑ _v ∈ W, 4 := by simp [k, mul_comm]
      _ ≤ ∑ v ∈ W, d' v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
  have hSW_le5k : SW ≤ 5 * k := by
    calc SW = ∑ v ∈ W, d' v := rfl
      _ ≤ ∑ _v ∈ W, 5 := Finset.sum_le_sum fun v _ => hd'_le5 v
      _ = 5 * k := by simp [k, mul_comm]
  have hSW_ge_eq : 20 + 2 * m ≤ 6 * SW - 20 * k := by omega
  -- Apply linear_sum_inter_2x_le and linear_sum_inter_4x_le to L' (card 10) and R = W!
  have hlin' : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb => hlin a (hL'sub ha) b (hL'sub hb)
  have h2x := linear_sum_inter_2x_le hlin' W
  have h4x := linear_sum_inter_4x_le hlin' W
  have hSW_eq : ∑ v ∈ W, (L'.filter fun b => v ∈ b).card = SW := Finset.sum_congr rfl fun v _ => (hd'_eq v).symm
  rw [hSW_eq, hL'card] at h2x h4x
  change 2 * SW ≤ 2 * 10 + k * (k - 1) at h2x
  change 4 * SW ≤ 6 * 10 + k * (k - 1) at h4x
  -- At least 11 vertices have d' v >= 1 (since Fin 13 \ S 0 has 10 verts and S 0 meets S 5)!
  have hnz_ge11 : 11 ≤ (Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v).card := by
    obtain ⟨p, hp⟩ := hinter0 ⟨5, by decide⟩ (by decide)
    have hsub : insert p (Finset.univ \ S ⟨0, by decide⟩) ⊆ Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v := by
      intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hvU
      · exact Finset.card_pos.mpr ⟨⟨5, by decide⟩, Finset.mem_filter.mpr ⟨by decide, (Finset.mem_inter.mp hp).2⟩⟩
      · have hUeq : L3.biUnion id = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hsupp, Finset.card_univ, Fintype.card_fin])
        obtain ⟨b, hbL3, hvb⟩ := Finset.mem_biUnion.mp (hUeq.symm ▸ Finset.mem_univ v)
        have hne0 : c3 ⟨b, hbL3⟩ ≠ ⟨0, by decide⟩ := fun h0 =>
          (Finset.mem_sdiff.mp hvU).2 (Finset.mem_biUnion.mpr ⟨⟨b, hbL3⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h0⟩, hvb⟩)
        exact Finset.card_pos.mpr ⟨c3 ⟨b, hbL3⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩,
          Finset.mem_biUnion.mpr ⟨⟨b, hbL3⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, hvb⟩⟩⟩
    have hpnot : p ∉ Finset.univ \ S ⟨0, by decide⟩ := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hp).1
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hpnot, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hs0] at h1
    exact h1
  -- When m = 0, every v ∉ W has d' v ∈ {0, 3}, so 3 ∣ (30 - SW)!
  have hm0_div3 : m = 0 → 3 ∣ (30 - SW) := by
    intro hm0
    have hrem_eq : 30 - SW = ∑ v ∈ Finset.univ \ W, d' v := by
      have hsp := Finset.sum_sdiff (Finset.subset_univ W) (f := d')
      rw [hsum_d'] at hsp; change 30 - SW = _; omega
    rw [hrem_eq]
    refine Finset.dvd_sum fun v hv => ?_
    have hlt4 : d' v < 4 := by have := (Finset.mem_sdiff.mp hv).2; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
    have hnot12 : ¬ (d' v = 1 ∨ d' v = 2) := fun h12 => by
      have : 0 < m := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h12⟩⟩
      omega
    have : d' v = 0 ∨ d' v = 3 := by omega
    rcases this with h0 | h3
    · simp [h0]
    · simp [h3]
  -- Also 30 - SW >= 11 - k (each of the >= 11 - k nonzero verts outside W contributes >= 1)!
  have hrem_ge : 11 - k ≤ 30 - SW := by
    have hsub : (Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v) \ W ⊆ Finset.univ \ W := Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
    have hrem_eq : 30 - SW = ∑ v ∈ Finset.univ \ W, d' v := by
      have hsp := Finset.sum_sdiff (Finset.subset_univ W) (f := d'); rw [hsum_d'] at hsp; omega
    have h1 : ((Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v) \ W).card ≤ 30 - SW := by
      rw [hrem_eq]
      calc ((Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v) \ W).card
          = ∑ _v ∈ (Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v) \ W, 1 := by simp
        _ ≤ ∑ v ∈ (Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v) \ W, d' v :=
            Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
        _ ≤ ∑ v ∈ Finset.univ \ W, d' v := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have h2 : ((Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v) \ W).card ≥ 11 - k := by
      rw [Finset.card_sdiff]
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := W) (s₂ := Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v))
      omega
    omega
  -- Now finish all k ∈ 0..13!
  have hSW_le30 : SW ≤ 30 := by
    rw [← hsum_d']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) (fun _ _ _ => Nat.zero_le _)
  have hk_le6 : k ≤ 6 := by omega
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk_cases with hk | hk | hk | hk | hk | hk | hk
  · rw [hk] at hSW_le5k hSW_ge_eq; omega
  · rw [hk] at hSW_le5k hSW_ge_eq; omega
  · rw [hk] at hSW_le5k hSW_ge4k hSW_ge_eq
    have hSW10 : SW = 10 := by omega
    have hm0 : m = 0 := by omega
    have hd3 := hm0_div3 hm0; rw [hSW10] at hd3; omega
  · rw [hk] at h2x hSW_ge_eq; omega
  · rw [hk] at h2x hSW_ge_eq; omega
  · rw [hk] at h2x hSW_ge4k hSW_ge_eq
    have hSW20 : SW = 20 := by omega
    have hm0 : m = 0 := by omega
    have hd3 := hm0_div3 hm0; rw [hSW20] at hd3; omega
  · rw [hk] at h4x hSW_ge4k; omega

/-- Case B helper for `(3, 6, 6, 6, 6, 6)`: if `S_0` has `>= 2` vertices of `L3`-degree 1,
then the 3rd vertex `p ∈ S_0` lies in a triple of every color `1..5`, covering all 10 vertices of `U_0`. -/
lemma caseB_all_U0_hit_S0
    {L3 : Finset (Finset (Fin 13))} {c3 : L3 → Fin 6}
    (hc3 : IsProper6 L3 c3)
    (hall3 : ∀ b ∈ L3, b.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hs0 : (colorSupp L3 c3 ⟨0, by decide⟩).card = 3)
    (hinter0 : ∀ j : Fin 6, 1 ≤ j.1 → (colorSupp L3 c3 ⟨0, by decide⟩ ∩ colorSupp L3 c3 j).Nonempty)
    (hge2 : 2 ≤ ((colorSupp L3 c3 ⟨0, by decide⟩).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card) :
    ∀ u ∈ Finset.univ \ colorSupp L3 c3 ⟨0, by decide⟩,
      ∃ X : L3, 1 ≤ (c3 X).1 ∧ u ∈ X.1 ∧ (X.1 ∩ colorSupp L3 c3 ⟨0, by decide⟩).Nonempty := by
  set S0 := colorSupp L3 c3 ⟨0, by decide⟩
  set N10 := S0.filter fun v => (L3.filter fun b => v ∈ b).card = 1
  -- Every v ∈ S0 has a block of color 0; so if v ∈ N10, v lies in NO block of color != 0!
  have hN10_not : ∀ v ∈ N10, ∀ j : Fin 6, 1 ≤ j.1 → v ∉ colorSupp L3 c3 j := by
    intro v hv j hj hvj
    obtain ⟨X0, hX0f, hvX0⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hv).1
    obtain ⟨Xj, hXjf, hvXj⟩ := Finset.mem_biUnion.mp hvj
    have hXne : X0.1 ≠ Xj.1 := fun h => by
      have heq : X0 = Xj := Subtype.ext h
      have h0 := (Finset.mem_filter.mp hX0f).2; have hj' := (Finset.mem_filter.mp hXjf).2
      rw [heq, hj'] at h0; have := congrArg Fin.val h0; simp at this; omega
    have h2 : 2 ≤ (L3.filter fun b => v ∈ b).card := (Finset.card_pair hXne).symm ▸ Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨X0.2, hvX0⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Xj.2, hvXj⟩)⟩)
    have h1 := (Finset.mem_filter.mp hv).2; omega
  -- Pick p ∈ S0 ∩ S 5; then p ∉ N10, so S0 \ N10 = {p}!
  obtain ⟨p, hp⟩ := hinter0 ⟨5, by decide⟩ (by decide)
  have hpS0 := (Finset.mem_inter.mp hp).1; have hpS5 := (Finset.mem_inter.mp hp).2
  have hpnotN10 : p ∉ N10 := fun h => hN10_not p h ⟨5, by decide⟩ (by decide) hpS5
  have hS0_sub : S0 ⊆ insert p N10 := by
    have hle : N10.card ≤ 2 := by
      have hsub : N10 ⊆ S0.erase p := fun v hv => Finset.mem_erase.mpr ⟨fun h => hpnotN10 (h ▸ hv), (Finset.mem_filter.mp hv).1⟩
      have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hpS0, hs0] at this; exact this
    have heq : insert p N10 = S0 := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hpS0 (Finset.filter_subset _ S0))
      (by rw [Finset.card_insert_of_notMem hpnotN10, hs0]; omega)
    exact heq.symm.subset
  -- Therefore p lies in colorSupp L3 c3 j for EVERY j ∈ {1..5}!
  have hp_in_all : ∀ j : Fin 6, 1 ≤ j.1 → ∃ X : L3, c3 X = j ∧ p ∈ X.1 := by
    intro j hj
    obtain ⟨q, hq⟩ := hinter0 j hj
    have hqS0 := (Finset.mem_inter.mp hq).1; have hqSj := (Finset.mem_inter.mp hq).2
    have hqp : q = p := by
      rcases Finset.mem_insert.mp (hS0_sub hqS0) with rfl | hqN
      · rfl
      · exact (hN10_not q hqN j hj hqSj).elim
    obtain ⟨X, hXf, hqX⟩ := Finset.mem_biUnion.mp hqSj
    exact ⟨X, (Finset.mem_filter.mp hXf).2, hqp ▸ hqX⟩
  -- Pick one block X_j for each j ∈ I15 = univ.erase 0; their (X_j.erase p) are 5 disjoint 2-sets in U0 (card 10)!
  let I15 : Finset (Fin 6) := Finset.univ.erase ⟨0, by decide⟩
  let blk : Fin 6 → Finset (Fin 13) := fun j => if h : 1 ≤ j.1 then (hp_in_all j h).choose.1 else ∅
  have hblk_prop : ∀ j ∈ I15, ∃ X : L3, blk j = X.1 ∧ c3 X = j ∧ p ∈ X.1 := fun j hj => by
    have hj1 : 1 ≤ j.1 := by have h := (Finset.mem_erase.mp hj).1; have : j.1 ≠ 0 := fun h0 => h (Fin.ext h0); omega
    refine ⟨(hp_in_all j hj1).choose, by simp [blk, hj1], (hp_in_all j hj1).choose_spec⟩
  have hpw : (I15 : Set (Fin 6)).PairwiseDisjoint (fun j => (blk j).erase p) := by
    intro j1 h1 j2 h2 hne; change Disjoint ((blk j1).erase p) ((blk j2).erase p)
    obtain ⟨X1, hX1e, hX1c, hp1⟩ := hblk_prop j1 h1
    obtain ⟨X2, hX2e, hX2c, hp2⟩ := hblk_prop j2 h2
    have hXne : X1.1 ≠ X2.1 := fun h => hne (hX1c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hX2c))
    rw [hX1e, hX2e, Finset.disjoint_left]; intro z hz1 hz2
    have hsub : ({z, p} : Finset (Fin 13)) ⊆ X1.1 ∩ X2.1 := Finset.insert_subset_iff.mpr
      ⟨Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hz1).2, (Finset.mem_erase.mp hz2).2⟩,
       Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hp1, hp2⟩)⟩
    have h2c : 2 ≤ (X1.1 ∩ X2.1).card := (Finset.card_pair (Finset.mem_erase.mp hz1).1).symm ▸ Finset.card_le_card hsub
    have := hlin X1.1 X1.2 X2.1 X2.2 hXne; omega
  have hsubU0 : I15.biUnion (fun j => (blk j).erase p) ⊆ Finset.univ \ S0 := by
    intro u hu
    obtain ⟨j, hj, huj⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨X, hXe, hXc, hpX⟩ := hblk_prop j hj
    rw [hXe] at huj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huS0 => ?_⟩
    have hj1 : 1 ≤ j.1 := by have h := (Finset.mem_erase.mp hj).1; have : j.1 ≠ 0 := fun h0 => h (Fin.ext h0); omega
    rcases Finset.mem_insert.mp (hS0_sub huS0) with rfl | huN
    · exact (Finset.mem_erase.mp huj).1 rfl
    · exact hN10_not u huN j hj1 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hXc⟩, (Finset.mem_erase.mp huj).2⟩)
  have hbi_card : (I15.biUnion fun j => (blk j).erase p).card = 10 := by
    rw [Finset.card_biUnion hpw]
    calc ∑ j ∈ I15, ((blk j).erase p).card = ∑ _j ∈ I15, 2 := Finset.sum_congr rfl fun j hj => by
          obtain ⟨X, hXe, _, hpX⟩ := hblk_prop j hj
          rw [hXe, Finset.card_erase_of_mem hpX, hall3 X.1 X.2]
      _ = 10 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hbi_eq : I15.biUnion (fun j => (blk j).erase p) = Finset.univ \ S0 :=
    Finset.eq_of_subset_of_card_le hsubU0
      (by rw [hbi_card, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hs0])
  intro u hu
  obtain ⟨j, hj, huj⟩ := Finset.mem_biUnion.mp (hbi_eq.symm ▸ hu)
  obtain ⟨X, hXe, hXc, hpX⟩ := hblk_prop j hj
  have hj1 : 1 ≤ j.1 := by have h := (Finset.mem_erase.mp hj).1; have : j.1 ≠ 0 := fun h0 => h (Fin.ext h0); omega
  exact ⟨X, hXc.symm ▸ hj1, (Finset.mem_erase.mp (hXe ▸ huj)).2, ⟨p, Finset.mem_inter.mpr ⟨hpX, hpS0⟩⟩⟩

/- ## Section 5: Unified-slack matching step engine (`c = 5, 4, 3, 2, 1, 0`) -/

/-- Convert a matching involution `f` on `U` into a Finset of pairwise disjoint 2-element edges in `G_edges`. -/
private lemma matchFn_to_edges
    {U : Finset (Fin 13)} {G_edges : Finset (Finset (Fin 13))}
    (hG2 : ∀ e ∈ G_edges, e.card = 2)
    (G : SimpleGraph U)
    (hGadj : ∀ x y : U, G.Adj x y → ({x.1, y.1} : Finset (Fin 13)) ∈ G_edges)
    (f : U → Option U) (hf : IsMatchFn G f) :
    ∃ M : Finset (Finset (Fin 13)),
      M ⊆ G_edges ∧
      (∀ e ∈ M, e ⊆ U) ∧
      (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2) ∧
      (∀ x : U, (∃ e ∈ M, x.1 ∈ e) ↔ (f x).isSome) := by
  let M : Finset (Finset (Fin 13)) :=
    (Finset.univ.filter fun x : U => (f x).isSome).image fun x =>
      if h : (f x).isSome then {x.1, (Option.get (f x) h).1} else ∅
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hxf, rfl⟩ := Finset.mem_image.mp he
    have hs : (f x).isSome := (Finset.mem_filter.mp hxf).2
    rw [dif_pos hs]
    exact hGadj x (Option.get (f x) hs) (hf x _ (Option.some_get hs).symm).1
  · intro e he
    obtain ⟨x, hxf, rfl⟩ := Finset.mem_image.mp he
    have hs : (f x).isSome := (Finset.mem_filter.mp hxf).2
    rw [dif_pos hs]
    exact Finset.insert_subset_iff.mpr ⟨x.2, Finset.singleton_subset_iff.mpr (Option.get (f x) hs).2⟩
  · intro e1 h1 e2 h2 hne
    obtain ⟨x1, hx1f, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨x2, hx2f, rfl⟩ := Finset.mem_image.mp h2
    have hs1 : (f x1).isSome := (Finset.mem_filter.mp hx1f).2
    have hs2 : (f x2).isSome := (Finset.mem_filter.mp hx2f).2
    rw [dif_pos hs1, dif_pos hs2] at hne ⊢
    set y1 := Option.get (f x1) hs1; set y2 := Option.get (f x2) hs2
    have hfx1 : f x1 = some y1 := (Option.some_get hs1).symm
    have hfy1 : f y1 = some x1 := (hf x1 y1 hfx1).2
    have hfx2 : f x2 = some y2 := (Option.some_get hs2).symm
    have hfy2 : f y2 = some x2 := (hf x2 y2 hfx2).2
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    apply hne
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
    · have h12 : x1 = x2 := Subtype.ext h; subst h12
      have hy : y1 = y2 := Option.some.inj (hfx1.symm.trans hfx2); rw [hy]
    · have h12 : x1 = y2 := Subtype.ext h
      have hy : y1 = x2 := Option.some.inj (hfx1.symm.trans (h12 ▸ hfy2)); rw [h12, hy, Finset.pair_comm]
    · have h12 : y1 = x2 := Subtype.ext h
      have hy : x1 = y2 := Option.some.inj (hfy1.symm.trans (h12 ▸ hfx2)); rw [h12, hy, Finset.pair_comm]
    · have hy : y1 = y2 := Subtype.ext h
      have h12 : x1 = x2 := Option.some.inj (hfy1.symm.trans (hy ▸ hfy2)); rw [h12, hy]
  · intro x; constructor
    · rintro ⟨e, heM, hxe⟩
      obtain ⟨u, huf, rfl⟩ := Finset.mem_image.mp heM
      have hs : (f u).isSome := (Finset.mem_filter.mp huf).2
      rw [dif_pos hs] at hxe
      set y := Option.get (f u) hs
      rcases Finset.mem_insert.mp hxe with h1 | h2
      · have : x = u := Subtype.ext h1; exact this ▸ hs
      · have : x = y := Subtype.ext (Finset.mem_singleton.mp h2)
        rw [this, (hf u y (Option.some_get hs).symm).2]; rfl
    · intro hs
      exact ⟨{x.1, (Option.get (f x) hs).1},
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hs⟩, by simp [hs]⟩,
        Finset.mem_insert_self _ _⟩

set_option maxHeartbeats 800000 in
/-- Master degree bound inside `G_rem[U_c]` from unified slack `u_slack(c, v) = 7 + rem(c, v) - deg(v)`. -/
lemma deg_induced_ge_of_uslack
    {L L3 L2 : Finset (Finset (Fin 13))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3_sub : L3 ⊆ L) (hL3_ge3 : ∀ b ∈ L3, 3 ≤ b.card)
    (hL2_sub : L2 ⊆ L) (hL2_2 : ∀ e ∈ L2, e.card = 2)
    {c3 : L3 → Fin 6}
    (hc3 : IsProper6 L3 c3)
    (hs_mono : ∀ i j : Fin 6, i ≤ j → (colorSupp L3 c3 i).card ≤ (colorSupp L3 c3 j).card)
    (hinter : ∀ X : L3, ∀ j : Fin 6, j ≠ c3 X →
      (colorSupp L3 c3 (c3 X)).card ≤ (colorSupp L3 c3 j).card + 2 →
      (X.1 ∩ colorSupp L3 c3 j).Nonempty)
    (G_rem : Finset (Finset (Fin 13)))
    (hGrem_sub : G_rem ⊆ L2)
    (c : Fin 6)
    (v : Fin 13) (hvU : v ∈ Finset.univ \ colorSupp L3 c3 c)
    (bonus : ℕ)
    (hbonus : bonus ≤ (L3.attach.filter fun X =>
      c < c3 X ∧ v ∈ X.1 ∧ (X.1 ∩ colorSupp L3 c3 c).Nonempty).card) :
    let S := colorSupp L3 c3
    let U := Finset.univ \ S c
    let G : SimpleGraph ↑U := {
      Adj := fun x y : ↑U => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G_rem,
      symm := ⟨fun _ _ ⟨hne, he⟩ => ⟨hne.symm, by rw [Finset.pair_comm]; exact he⟩⟩,
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
    }
    let rem := (Finset.univ.filter fun j : Fin 6 => j ≤ c ∧ v ∉ S j).card
    let deg := (G_rem.filter fun e => v ∈ e).card
    (deg : ℤ) - ((S c).card : ℤ) + ((c.1 + 1 - rem : ℕ) : ℤ) + (bonus : ℤ) ≤
      ((G.neighborFinset ⟨v, hvU⟩).card : ℤ) := by
  intro S U G rem deg
  have hvnotSc : v ∉ S c := (Finset.mem_sdiff.mp hvU).2
  -- Split G_rem edges at v into those with other endpoint in U vs those with other endpoint in S c!
  let N_U := (G_rem.filter fun e => v ∈ e).filter fun e => e ⊆ U
  let N_S := (G_rem.filter fun e => v ∈ e).filter fun e => ¬ e ⊆ U
  have hsplit_deg : N_U.card + N_S.card = deg := Finset.card_filter_add_card_filter_not _
  have hNU_eq : N_U.card = (G.neighborFinset ⟨v, hvU⟩).card := by
    refine Finset.card_bij (fun e he =>
      have he1 := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
      have he2 : e.card = 2 := hL2_2 e (hGrem_sub he1.1)
      have hpos : 0 < (e.erase v).card := by rw [Finset.card_erase_of_mem he1.2, he2]; decide
      ⟨(Finset.card_pos.mp hpos).choose, (Finset.mem_filter.mp he).2 (Finset.mem_erase.mp (Finset.card_pos.mp hpos).choose_spec).2⟩) ?_ ?_ ?_
    · intro e he
      have he1 := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
      have he2 : e.card = 2 := hL2_2 e (hGrem_sub he1.1)
      have hpos : 0 < (e.erase v).card := by rw [Finset.card_erase_of_mem he1.2, he2]; decide
      set w := (Finset.card_pos.mp hpos).choose
      have hw_ne : w ≠ v := (Finset.mem_erase.mp (Finset.card_pos.mp hpos).choose_spec).1
      have hw_in : w ∈ e := (Finset.mem_erase.mp (Finset.card_pos.mp hpos).choose_spec).2
      have heq : ({v, w} : Finset (Fin 13)) = e := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨he1.2, Finset.singleton_subset_iff.mpr hw_in⟩)
        (by rw [Finset.card_pair hw_ne.symm, he2])
      exact (SimpleGraph.mem_neighborFinset G ⟨v, hvU⟩ _).mpr ⟨fun h => hw_ne.symm (congrArg Subtype.val h), heq.symm ▸ he1.1⟩
    · intro e1 h1 e2 h2 heq
      have h1a := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
      have h2a := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
      have h1c : e1.card = 2 := hL2_2 e1 (hGrem_sub h1a.1)
      have h2c : e2.card = 2 := hL2_2 e2 (hGrem_sub h2a.1)
      have hp1 : 0 < (e1.erase v).card := by rw [Finset.card_erase_of_mem h1a.2, h1c]; decide
      have hp2 : 0 < (e2.erase v).card := by rw [Finset.card_erase_of_mem h2a.2, h2c]; decide
      have hweq : (Finset.card_pos.mp hp1).choose = (Finset.card_pos.mp hp2).choose := congrArg Subtype.val heq
      have he1 : ({v, (Finset.card_pos.mp hp1).choose} : Finset (Fin 13)) = e1 := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨h1a.2, Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp (Finset.card_pos.mp hp1).choose_spec).2⟩)
        (by rw [Finset.card_pair (Finset.mem_erase.mp (Finset.card_pos.mp hp1).choose_spec).1.symm, h1c])
      have he2 : ({v, (Finset.card_pos.mp hp2).choose} : Finset (Fin 13)) = e2 := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨h2a.2, Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp (Finset.card_pos.mp hp2).choose_spec).2⟩)
        (by rw [Finset.card_pair (Finset.mem_erase.mp (Finset.card_pos.mp hp2).choose_spec).1.symm, h2c])
      rw [← he1, ← he2, hweq]
    · intro y hy
      obtain ⟨hne, hmem⟩ := (SimpleGraph.mem_neighborFinset G ⟨v, hvU⟩ y).mp hy
      have hne' : v ≠ y.1 := fun h => hne (Subtype.ext h)
      have he_in : ({v, y.1} : Finset (Fin 13)) ∈ N_U := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hmem, Finset.mem_insert_self _ _⟩,
         Finset.insert_subset_iff.mpr ⟨hvU, Finset.singleton_subset_iff.mpr y.2⟩⟩
      refine ⟨{v, y.1}, he_in, ?_⟩
      apply Subtype.ext; dsimp only
      have h1 := (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_insert_self v {y.1}), Finset.card_pair hne']; decide : 0 < (({v, y.1} : Finset (Fin 13)).erase v).card)).choose_spec
      have h2 := Finset.mem_erase.mp h1
      exact Finset.mem_singleton.mp ((Finset.mem_insert.mp h2.2).resolve_left h2.1)
  -- Bound N_S.card + (c.1 + 1 - rem) + bonus <= (S c).card!
  -- Every e ∈ N_S hits S c in a unique vertex u ∈ S c (distinct across N_S);
  -- every block X ∈ L3 through v with (X ∩ S c).Nonempty covers >= 1 vertex of S c (disjoint across blocks and disjoint from N_S-endpoints)!
  let Sc_from_NS : Finset (Fin 13) := N_S.biUnion fun e => e ∩ S c
  let Hits : Finset L3 := L3.attach.filter fun X => v ∈ X.1 ∧ (X.1 ∩ S c).Nonempty
  let Sc_from_L3 : Finset (Fin 13) := Hits.biUnion fun X => X.1 ∩ S c
  have hNS_card_eq : Sc_from_NS.card = N_S.card := by
    have hpw : (N_S : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e ∩ S c) := by
      intro e1 h1 e2 h2 hne; change Disjoint (e1 ∩ S c) (e2 ∩ S c)
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hwv : w ≠ v := fun h => hvnotSc (h ▸ (Finset.mem_inter.mp hw1).2)
      have hv1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have h2c : 2 ≤ (e1 ∩ e2).card := (Finset.card_pair hwv).symm ▸ Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw1).1, (Finset.mem_inter.mp hw2).1⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hv1, hv2⟩)⟩)
      have := hlin e1 (hL2_sub (hGrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1))
        e2 (hL2_sub (hGrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1)) hne
      omega
    rw [Finset.card_biUnion hpw]
    calc ∑ e ∈ N_S, (e ∩ S c).card = ∑ _e ∈ N_S, 1 := Finset.sum_congr rfl fun e he => by
          have he1 := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
          have he2 : e.card = 2 := hL2_2 e (hGrem_sub he1.1)
          have hnotU := (Finset.mem_filter.mp he).2
          obtain ⟨w, hwe, hwnotU⟩ := Finset.not_subset.mp hnotU
          have hwSc : w ∈ S c := by by_contra h; exact hwnotU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, h⟩)
          have hwv : w ≠ v := fun h => hvnotSc (h ▸ hwSc)
          have heq : e = {v, w} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨he1.2, Finset.singleton_subset_iff.mpr hwe⟩) (by rw [Finset.card_pair hwv.symm, he2])).symm
          have hi : e ∩ S c = {w} := by
            ext z; rw [heq]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hz, hzS⟩ => hz.resolve_left (fun h => hvnotSc (h ▸ hzS)), fun h => ⟨Or.inr h, h ▸ hwSc⟩⟩
          rw [hi, Finset.card_singleton]
      _ = N_S.card := by simp
  have hL3_card_ge : Hits.card ≤ Sc_from_L3.card := by
    have hpw : (Hits : Set L3).PairwiseDisjoint (fun X => X.1 ∩ S c) := by
      intro X1 h1 X2 h2 hne; change Disjoint (X1.1 ∩ S c) (X2.1 ∩ S c)
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hwv : w ≠ v := fun h => hvnotSc (h ▸ (Finset.mem_inter.mp hw1).2)
      have hv1 := (Finset.mem_filter.mp h1).2.1; have hv2 := (Finset.mem_filter.mp h2).2.1
      have h2c : 2 ≤ (X1.1 ∩ X2.1).card := (Finset.card_pair hwv).symm ▸ Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw1).1, (Finset.mem_inter.mp hw2).1⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hv1, hv2⟩)⟩)
      have := hlin X1.1 (hL3_sub X1.2) X2.1 (hL3_sub X2.2) (fun h => hne (Subtype.ext h))
      omega
    rw [Finset.card_biUnion hpw]
    calc Hits.card = ∑ _X ∈ Hits, 1 := by simp
      _ ≤ ∑ X ∈ Hits, (X.1 ∩ S c).card := Finset.sum_le_sum fun X hX => Finset.card_pos.mpr (Finset.mem_filter.mp hX).2.2
  have hdisj_NS_L3 : Disjoint Sc_from_NS Sc_from_L3 := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨e, he, hwe⟩ := Finset.mem_biUnion.mp hw1
    obtain ⟨X, hX, hwX⟩ := Finset.mem_biUnion.mp hw2
    have hwv : w ≠ v := fun h => hvnotSc (h ▸ (Finset.mem_inter.mp hwe).2)
    have heL := hL2_sub (hGrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)
    have he2 := hL2_2 _ (hGrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)
    have hXL := hL3_sub X.2; have hX3 := hL3_ge3 X.1 X.2
    have hne : e ≠ X.1 := fun h => by rw [h] at he2; omega
    have h2c : 2 ≤ (e ∩ X.1).card := (Finset.card_pair hwv).symm ▸ Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwe).1, (Finset.mem_inter.mp hwX).1⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2, (Finset.mem_filter.mp hX).2.1⟩)⟩)
    have := hlin e heL X.1 hXL hne; omega
  have hSc_ge : N_S.card + Hits.card ≤ (S c).card := by
    have hsub : Sc_from_NS ∪ Sc_from_L3 ⊆ S c := Finset.union_subset
      (fun w hw => by obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hw; exact (Finset.mem_inter.mp h).2)
      (fun w hw => by obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hw; exact (Finset.mem_inter.mp h).2)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_NS_L3, hNS_card_eq] at h1; omega
  -- Split Hits into c3 X < c (card = c.1 + 1 - rem!) and c < c3 X (card >= bonus)!
  let Hits_lt := Hits.filter fun X => c3 X < c
  let Hits_gt := Hits.filter fun X => c < c3 X
  have hHits_disj : Disjoint Hits_lt Hits_gt := by
    rw [Finset.disjoint_left]; intro X h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hHits_ge : Hits_lt.card + Hits_gt.card ≤ Hits.card := by
    rw [← Finset.card_union_of_disjoint hHits_disj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hgt_ge : bonus ≤ Hits_gt.card := by
    refine hbonus.trans (Finset.card_le_card fun X hX => ?_)
    have hX' := Finset.mem_filter.mp hX
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hX'.2.2.1, hX'.2.2.2⟩, hX'.2.1⟩
  have hlt_eq : Hits_lt.card = c.1 + 1 - rem := by
    let LeC := Finset.univ.filter fun j : Fin 6 => j ≤ c
    let InC := LeC.filter fun j => v ∈ S j
    let OutC := LeC.filter fun j => v ∉ S j
    have hLeC_c : LeC.card = c.1 + 1 := by
      have heq : LeC = (Finset.range (c.1 + 1)).attach.image fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; have := c.2; omega⟩ := by
        ext j; simp only [LeC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Fin.le_def]
        exact ⟨fun hj => ⟨⟨j.1, Finset.mem_range.mpr (by omega)⟩, rfl⟩, fun ⟨k, hk⟩ => by rw [← hk]; dsimp only; have := Finset.mem_range.mp k.2; omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)), Finset.card_attach, Finset.card_range]
    have hOut_eq : OutC.card = rem := by congr 1; ext j; simp [OutC, LeC, Finset.mem_filter]
    have hcomp : InC.card + OutC.card = LeC.card := Finset.card_filter_add_card_filter_not _
    have hbij : Hits_lt.card = InC.card := by
      refine Finset.card_bij (fun X _ => c3 X) ?_ ?_ ?_
      · intro X hX
        have hX' := Finset.mem_filter.mp hX
        have hlt : c3 X < c := hX'.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hlt⟩,
          Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, (Finset.mem_filter.mp hX'.1).2.1⟩⟩
      · intro X1 h1 X2 h2 heq
        by_contra hne
        exact hc3 X1 X2 hne ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1,
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1⟩⟩ heq
      · intro j hj
        have hj' := Finset.mem_filter.mp hj
        have hjle : j ≤ c := (Finset.mem_filter.mp hj'.1).2
        have hjne : j ≠ c := fun h => hvnotSc (h ▸ hj'.2)
        have hjlt : j < c := lt_of_le_of_ne hjle hjne
        obtain ⟨X, hXf, hvX⟩ := Finset.mem_biUnion.mp hj'.2
        have hXc : c3 X = j := (Finset.mem_filter.mp hXf).2
        have hmeet : (X.1 ∩ S c).Nonempty := hinter X c (hXc.symm ▸ hjne.symm)
          (by have := hs_mono (c3 X) c (hXc ▸ hjle); omega)
        exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hvX, hmeet⟩, hXc ▸ hjlt⟩, hXc⟩
    omega
  omega

/-- Generic step lemma: given residual edges `G_rem` and color `c`, a matching `M ⊆ G_rem` inside `U_c`
updates `u_slack` cleanly (unchanged on `S c` and matched vertices; drops by `1` on missed `U_c` vertices). -/
private lemma step_deg_update
    {G_rem M : Finset (Finset (Fin 13))}
    (hG2 : ∀ e ∈ G_rem, e.card = 2)
    (hMG : M ⊆ G_rem)
    (hMdisj : ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2)
    (v : Fin 13) :
    ((G_rem \ M).filter fun e => v ∈ e).card =
      (G_rem.filter fun e => v ∈ e).card - (if ∃ e ∈ M, v ∈ e then 1 else 0) := by
  have hM_le1 : (M.filter fun e => v ∈ e).card = if ∃ e ∈ M, v ∈ e then 1 else 0 := by
    by_cases h : ∃ e ∈ M, v ∈ e
    · rw [if_pos h]
      obtain ⟨e0, he0M, hve0⟩ := h
      have heq : M.filter (fun e => v ∈ e) = {e0} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨heM, hve⟩ => ?_, fun heq => heq ▸ ⟨he0M, hve0⟩⟩
        by_contra hne; exact Finset.disjoint_left.mp (hMdisj e heM e0 he0M hne) hve hve0
      rw [heq, Finset.card_singleton]
    · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e heM hve; exact h ⟨e, heM, hve⟩
  have hsub : M.filter (fun e => v ∈ e) ⊆ G_rem.filter (fun e => v ∈ e) := Finset.filter_subset_filter _ hMG
  have hfeq : (G_rem \ M).filter (fun e => v ∈ e) = (G_rem.filter fun e => v ∈ e) \ (M.filter fun e => v ∈ e) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [hfeq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hM_le1]

set_option maxHeartbeats 800000 in
/-- One uniform Two-Tier Tutte matching step on `G_rem[U_c]`. -/
lemma step_uniform_two_tier
    {L2 : Finset (Finset (Fin 13))}
    (hG2 : ∀ e ∈ L2, e.card = 2)
    (G_rem : Finset (Finset (Fin 13)))
    (hGsub : G_rem ⊆ L2)
    (S_c : Finset (Fin 13)) (hSc_ge3 : 3 ≤ S_c.card)
    (T_must T_risk : Finset (Fin 13))
    (hTm_sub : T_must ⊆ T_risk) (hTr_sub : T_risk ⊆ Finset.univ \ S_c)
    (Dm Dr : ℕ)
    (hTm_card : T_must.card ≤ c0Val (13 - S_c.card) Dm)
    (hTm_deg : ∀ v ∈ T_must, ∀ hvU : v ∈ Finset.univ \ S_c,
      Dm ≤ (({ Adj := fun x y : ↑(Finset.univ \ S_c) => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G_rem,
               symm := ⟨fun _ _ ⟨hn, he⟩ => ⟨hn.symm, by rw [Finset.pair_comm]; exact he⟩⟩,
               loopless := ⟨fun _ ⟨hn, _⟩ => hn rfl⟩ } : SimpleGraph ↑(Finset.univ \ S_c)).neighborFinset ⟨v, hvU⟩).card)
    (hTr_deg : ∀ v ∈ T_risk, ∀ hvU : v ∈ Finset.univ \ S_c,
      Dr ≤ (({ Adj := fun x y : ↑(Finset.univ \ S_c) => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G_rem,
               symm := ⟨fun _ _ ⟨hn, he⟩ => ⟨hn.symm, by rw [Finset.pair_comm]; exact he⟩⟩,
               loopless := ⟨fun _ ⟨hn, _⟩ => hn rfl⟩ } : SimpleGraph ↑(Finset.univ \ S_c)).neighborFinset ⟨v, hvU⟩).card) :
    ∃ M : Finset (Finset (Fin 13)),
      M ⊆ G_rem ∧ (∀ e ∈ M, e ⊆ Finset.univ \ S_c) ∧
      (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2) ∧
      (∀ v ∈ T_must, ∃ e ∈ M, v ∈ e) ∧
      (T_risk.filter fun v => ¬ ∃ e ∈ M, v ∈ e).card ≤ dVal (13 - S_c.card) Dr := by
  set U := Finset.univ \ S_c
  have hUcard : Fintype.card U = 13 - S_c.card := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hUle10 : Fintype.card U ≤ 10 := by omega
  let G : SimpleGraph U := {
    Adj := fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G_rem
    symm := ⟨fun _ _ ⟨hn, he⟩ => ⟨hn.symm, by rw [Finset.pair_comm]; exact he⟩⟩
    loopless := ⟨fun _ ⟨hn, _⟩ => hn rfl⟩
  }
  let TmU : Finset U := Finset.univ.filter fun x => x.1 ∈ T_must
  let TrU : Finset U := Finset.univ.filter fun x => x.1 ∈ T_risk
  have hTmU_card : TmU.card = T_must.card :=
    Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hTr_sub (hTm_sub hv)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
  have hTrU_card : TrU.card = T_risk.card :=
    Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hTr_sub hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
  have hmust : ∃ fm : U → Option U, IsMatchFn G fm ∧ (TmU.filter fun v => (fm v).isNone).card = 0 := by
    obtain ⟨fm, hfm, h0⟩ := tutte_uniform_d G TmU Dm 0
      (fun x hx => (hTm_deg x.1 (Finset.mem_filter.mp hx).2 x.2).trans_eq
        (congrArg Finset.card (Finset.ext fun y => by
          simp only [G, SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨hn, he⟩ => ⟨fun h => hn (Subtype.ext (congrArg Subtype.val h)), he⟩,
                 fun ⟨hn, he⟩ => ⟨fun h => hn (Subtype.ext (congrArg Subtype.val h)), he⟩⟩)))
      (fun s r hT hV => by
        rw [hTmU_card] at hT; rw [hUcard] at hV
        have := c0Val_arith (h := 13 - S_c.card) (D := Dm) (by omega) (hT.trans hTm_card) hV
        omega)
    exact ⟨fm, hfm, by omega⟩
  have hrisk : ∃ fr : U → Option U, IsMatchFn G fr ∧ (TrU.filter fun v => (fr v).isNone).card ≤ dVal (13 - S_c.card) Dr :=
    tutte_uniform_d G TrU Dr (dVal (13 - S_c.card) Dr)
      (fun x hx => (hTr_deg x.1 (Finset.mem_filter.mp hx).2 x.2).trans_eq
        (congrArg Finset.card (Finset.ext fun y => by
          simp only [G, SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨hn, he⟩ => ⟨fun h => hn (Subtype.ext (congrArg Subtype.val h)), he⟩,
                 fun ⟨hn, he⟩ => ⟨fun h => hn (Subtype.ext (congrArg Subtype.val h)), he⟩⟩)))
      (fun s r hT hV => by
        rw [hUcard] at hV
        have hT' : r * oddMin Dr s ≤ 13 - S_c.card := hT.trans (by rw [← hUcard]; exact Finset.card_le_univ _)
        exact dVal_arith (h := 13 - S_c.card) (D := Dr) (by omega) hT' hV)
  obtain ⟨f, hf, hf0, hfd⟩ := two_tier_tutte (T_must := TmU) (T_risk := TrU)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTm_sub (Finset.mem_filter.mp hx).2⟩) hmust hrisk
  obtain ⟨M, hMG, hMU, hMdisj, hMiff⟩ := matchFn_to_edges (fun e he => hG2 e (hGsub he)) G (fun _ _ h => h.2) f hf
  refine ⟨M, hMG, hMU, hMdisj, ?_, ?_⟩
  · intro v hv
    have hxU : ⟨v, hTr_sub (hTm_sub hv)⟩ ∈ TmU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    have hnotNone : ¬ (f ⟨v, hTr_sub (hTm_sub hv)⟩).isNone := by
      intro hnone
      have hpos : 0 < (TmU.filter fun x => (f x).isNone).card := Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hxU, hnone⟩⟩
      omega
    have hsome : (f ⟨v, hTr_sub (hTm_sub hv)⟩).isSome := by cases h : f _ <;> simp [h] at hnotNone ⊢
    exact (hMiff ⟨v, hTr_sub (hTm_sub hv)⟩).mpr hsome
  · have hbij : (T_risk.filter fun v => ¬ ∃ e ∈ M, v ∈ e).card = (TrU.filter fun x => (f x).isNone).card := by
      refine Finset.card_bij (fun v hv => ⟨v, hTr_sub (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
      · intro v hv
        have hv' := Finset.mem_filter.mp hv
        have hns : ¬ (f ⟨v, hTr_sub hv'.1⟩).isSome := fun hs => hv'.2 ((hMiff _).mpr hs)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.1⟩, by cases h : f _ <;> simp [h] at hns ⊢⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        refine ⟨x.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx'.1).2, fun hex => ?_⟩, Subtype.eta x x.2⟩
        have hs := (hMiff x).mp hex; have hx2 := hx'.2; cases h : f x <;> simp [h] at hs hx2
    rw [hbij]; exact hfd

set_option maxHeartbeats 800000 in
/-- One non-uniform `d = 0` Tutte matching step on `G_rem[U_c]`. -/
lemma step_nonunif_d0
    {L2 : Finset (Finset (Fin 13))}
    (hG2 : ∀ e ∈ L2, e.card = 2)
    (G_rem : Finset (Finset (Fin 13)))
    (hGsub : G_rem ⊆ L2)
    (S_c : Finset (Fin 13))
    (T T_lo : Finset (Fin 13)) (hT_sub : T ⊆ Finset.univ \ S_c)
    (D_lo D_hi : ℕ) (hD : D_lo ≤ D_hi)
    (hdeg_lo : ∀ v ∈ T, ∀ hvU : v ∈ Finset.univ \ S_c,
      D_lo ≤ (({ Adj := fun x y : ↑(Finset.univ \ S_c) => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G_rem,
                 symm := ⟨fun _ _ ⟨hn, he⟩ => ⟨hn.symm, by rw [Finset.pair_comm]; exact he⟩⟩,
                 loopless := ⟨fun _ ⟨hn, _⟩ => hn rfl⟩ } : SimpleGraph ↑(Finset.univ \ S_c)).neighborFinset ⟨v, hvU⟩).card)
    (hdeg_hi : ∀ v ∈ T, v ∉ T_lo → ∀ hvU : v ∈ Finset.univ \ S_c,
      D_hi ≤ (({ Adj := fun x y : ↑(Finset.univ \ S_c) => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G_rem,
                 symm := ⟨fun _ _ ⟨hn, he⟩ => ⟨hn.symm, by rw [Finset.pair_comm]; exact he⟩⟩,
                 loopless := ⟨fun _ ⟨hn, _⟩ => hn rfl⟩ } : SimpleGraph ↑(Finset.univ \ S_c)).neighborFinset ⟨v, hvU⟩).card)
    (harith : ∀ s r_lo r_hi : ℕ, r_lo * oddMin D_lo s ≤ T_lo.card →
      r_lo * oddMin D_lo s + r_hi * oddMin D_hi s ≤ T.card →
      s + r_lo * oddMin D_lo s + r_hi * oddMin D_hi s ≤ 13 - S_c.card → r_lo + r_hi ≤ s) :
    ∃ M : Finset (Finset (Fin 13)),
      M ⊆ G_rem ∧ (∀ e ∈ M, e ⊆ Finset.univ \ S_c) ∧
      (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2) ∧
      (∀ v ∈ T, ∃ e ∈ M, v ∈ e) := by
  set U := Finset.univ \ S_c
  have hUcard : Fintype.card U = 13 - S_c.card := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  let G : SimpleGraph U := {
    Adj := fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G_rem
    symm := ⟨fun _ _ ⟨hn, he⟩ => ⟨hn.symm, by rw [Finset.pair_comm]; exact he⟩⟩
    loopless := ⟨fun _ ⟨hn, _⟩ => hn rfl⟩
  }
  let TU : Finset U := Finset.univ.filter fun x => x.1 ∈ T
  let TloU : Finset U := Finset.univ.filter fun x => x.1 ∈ T_lo
  have hTU_c : TU.card = T.card :=
    Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hT_sub hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
  have hTlo_le : TloU.card ≤ T_lo.card :=
    Finset.card_le_card_of_injOn (fun x => x.1) (fun x hx => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2) (fun _ _ _ _ h => Subtype.ext h)
  obtain ⟨f, hf, h0⟩ := tutte_nonuniform_d0 G TU TloU D_lo D_hi hD
    (fun x hx => (hdeg_lo x.1 (Finset.mem_filter.mp hx).2 x.2).trans_eq
      (congrArg Finset.card (Finset.ext fun y => by
        simp only [G, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨hn, he⟩ => ⟨fun h => hn (Subtype.ext (congrArg Subtype.val h)), he⟩,
               fun ⟨hn, he⟩ => ⟨fun h => hn (Subtype.ext (congrArg Subtype.val h)), he⟩⟩)))
    (fun x hx hxnot => (hdeg_hi x.1 (Finset.mem_filter.mp hx).2 (fun h => hxnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) x.2).trans_eq
      (congrArg Finset.card (Finset.ext fun y => by
        simp only [G, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨hn, he⟩ => ⟨fun h => hn (Subtype.ext (congrArg Subtype.val h)), he⟩,
               fun ⟨hn, he⟩ => ⟨fun h => hn (Subtype.ext (congrArg Subtype.val h)), he⟩⟩)))
    (fun s r_lo r_hi hlo hT hV => harith s r_lo r_hi (hlo.trans hTlo_le) (hTU_c ▸ hT) (hUcard ▸ hV))
  obtain ⟨M, hMG, hMU, hMdisj, hMiff⟩ := matchFn_to_edges (fun e he => hG2 e (hGsub he)) G (fun _ _ h => h.2) f hf
  refine ⟨M, hMG, hMU, hMdisj, fun v hv => ?_⟩
  have hxU : ⟨v, hT_sub hv⟩ ∈ TU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  have hnotNone : ¬ (f ⟨v, hT_sub hv⟩).isNone := by
    intro hnone
    have hpos : 0 < (TU.filter fun x => (f x).isNone).card := Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hxU, hnone⟩⟩
    omega
  have hsome : (f ⟨v, hT_sub hv⟩).isSome := by cases h : f _ <;> simp [h] at hnotNone ⊢
  exact (hMiff ⟨v, hT_sub hv⟩).mpr hsome

/-- Initial unified slack `7 + rem(5, v) - deg_L2(v) >= 2`, and `= 2` implies `d3(v) = 1`. -/
private lemma uslack_init
    {L : Finset (Finset (Fin 13))}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupp : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13)
    {c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6}
    (hc3 : IsProper6 (L.filter fun b => 3 ≤ b.card) c3)
    (v : Fin 13) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let L2 := L.filter fun e => e.card = 2
    let S := colorSupp L3 c3
    let rem5 := (Finset.univ.filter fun j : Fin 6 => j ≤ ⟨5, by decide⟩ ∧ v ∉ S j).card
    let deg0 := (L2.filter fun e => v ∈ e).card
    2 ≤ (7 : ℤ) + (rem5 : ℤ) - (deg0 : ℤ) ∧
    ((7 : ℤ) + (rem5 : ℤ) - (deg0 : ℤ) = 2 → (L3.filter fun b => v ∈ b).card = 1) := by
  intro L3 L2 S rem5 deg0
  have hdeg_eq := E19H4Analytic.deg_L2_add_sum_L3 L hsize hlin hcov v
  change deg0 + ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 1) = 12 at hdeg_eq
  have hrem_comp : rem5 + (Finset.univ.filter fun j : Fin 6 => v ∈ S j).card = 6 := by
    have heq : Finset.univ.filter (fun j : Fin 6 => j ≤ ⟨5, by decide⟩ ∧ v ∉ S j) =
        Finset.univ.filter fun j : Fin 6 => ¬ (v ∈ S j) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
      have hj : j.1 ≤ 5 := Nat.le_of_lt_succ j.2
      exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6))) (p := fun j => v ∈ S j)
    rw [Finset.card_univ, Fintype.card_fin] at htot
    dsimp only [rem5]; rw [heq]; omega
  have hd3_eq : (Finset.univ.filter fun j : Fin 6 => v ∈ S j).card = (L3.filter fun b => v ∈ b).card := by
    symm
    refine Finset.card_bij (fun b hb => c3 ⟨b, (Finset.mem_filter.mp hb).1⟩) ?_ ?_ ?_
    · intro b hb; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨⟨b, (Finset.mem_filter.mp hb).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, (Finset.mem_filter.mp hb).2⟩⟩
    · intro b1 h1 b2 h2 heq; by_contra hne
      exact hc3 ⟨b1, (Finset.mem_filter.mp h1).1⟩ ⟨b2, (Finset.mem_filter.mp h2).1⟩
        (fun h => hne (congrArg Subtype.val h)) ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩⟩ heq
    · intro j hj; obtain ⟨X, hXf, hvX⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hj).2
      exact ⟨X.1, Finset.mem_filter.mpr ⟨X.2, hvX⟩, (Finset.mem_filter.mp hXf).2⟩
  have hsum_ge : ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 1) =
      (L3.filter fun b => v ∈ b).card + ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) := by
    have h1 : (L3.filter fun b => v ∈ b).card = ∑ _b ∈ L3.filter (fun b => v ∈ b), 1 := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2; omega
  have hvU : v ∈ L3.biUnion id := by
    have hUeq : L3.biUnion id = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hsupp, Finset.card_univ, Fintype.card_fin])
    rw [hUeq]; exact Finset.mem_univ v
  have hd3_ge1 : 1 ≤ (L3.filter fun b => v ∈ b).card := by
    obtain ⟨b, hbL3, hvb⟩ := Finset.mem_biUnion.mp hvU
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbL3, hvb⟩⟩
  have hex_ge : (L3.filter fun b => v ∈ b).card ≤ ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) := by
    calc (L3.filter fun b => v ∈ b).card = ∑ _b ∈ L3.filter (fun b => v ∈ b), 1 := by simp
      _ ≤ ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) := Finset.sum_le_sum fun b hb => by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2; omega
  constructor <;> omega

/-- `rem` decrement from color `c` to `c - 1` (for `1 <= c.1`). -/
private lemma rem_step_eq (S : Fin 6 → Finset (Fin 13)) (c : Fin 6) (hc : 1 ≤ c.1) (v : Fin 13) :
    (Finset.univ.filter fun j : Fin 6 => j ≤ c ∧ v ∉ S j).card =
      (Finset.univ.filter fun j : Fin 6 => j ≤ ⟨c.1 - 1, by omega⟩ ∧ v ∉ S j).card +
      (if v ∉ S c then 1 else 0) := by
  let A := Finset.univ.filter fun j : Fin 6 => j ≤ ⟨c.1 - 1, by omega⟩ ∧ v ∉ S j
  have hcnotA : c ∉ A := by simp only [A, Finset.mem_filter, Fin.le_iff_val_le_val]; omega
  by_cases hv : v ∉ S c
  · rw [if_pos hv]
    have heq : (Finset.univ.filter fun j : Fin 6 => j ≤ c ∧ v ∉ S j) = insert c A := by
      ext j; simp only [A, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, Fin.ext_iff]
      constructor
      · rintro ⟨hjc, hvj⟩
        by_cases h : j.1 = c.1
        · exact Or.inl h
        · exact Or.inr ⟨by omega, hvj⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact ⟨by omega, by rw [show j = c from Fin.ext h]; exact hv⟩
        · exact ⟨by omega, h2⟩
    rw [heq, Finset.card_insert_of_notMem hcnotA]
  · rw [if_neg hv, add_zero]
    congr 1; ext j; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
    constructor
    · rintro ⟨hjc, hvj⟩
      have hne : j.1 ≠ c.1 := fun h => hv (by rw [← show j = c from Fin.ext h]; exact hvj)
      exact ⟨by omega, hvj⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

/-- Final `rem` at `c = 0`: `rem(0, v) = if v ∉ S 0 then 1 else 0`. -/
private lemma rem_zero_eq (S : Fin 6 → Finset (Fin 13)) (v : Fin 13) :
    (Finset.univ.filter fun j : Fin 6 => j ≤ ⟨0, by decide⟩ ∧ v ∉ S j).card =
      if v ∉ S ⟨0, by decide⟩ then 1 else 0 := by
  by_cases hv : v ∉ S ⟨0, by decide⟩
  · rw [if_pos hv]
    have heq : (Finset.univ.filter fun j : Fin 6 => j ≤ ⟨0, by decide⟩ ∧ v ∉ S j) = {⟨0, by decide⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      change (j.1 ≤ 0 ∧ v ∉ S j) ↔ j.1 = 0
      exact ⟨fun ⟨h, _⟩ => by omega, fun h => ⟨by omega, by rw [show j = ⟨0, by decide⟩ from Fin.ext h]; exact hv⟩⟩
    rw [heq, Finset.card_singleton]
  · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨h0, hvj⟩
    have hj0 : j = ⟨0, by decide⟩ := Fin.ext (Nat.le_zero.mp (Fin.le_iff_val_le_val.mp h0))
    exact hv (hj0 ▸ hvj)

set_option maxHeartbeats 800000 in
/-- Helper: given 6 edge-disjoint matchings `N : Fin 6 → Finset (Finset (Fin 13))` with `N c ⊆ L2`,
disjoint from `S c`, and residual degree `<= 7` everywhere with `<= 2` vertices of degree `7`,
produce a proper 13-coloring of `L` via `E19H4CorePort.color_of_match_absorb_fournier`. -/
private lemma finish_coloring_of_matchings
    {L : Finset (Finset (Fin 13))}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    {c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6}
    (hc3 : IsProper6 (L.filter fun b => 3 ≤ b.card) c3)
    (N : Fin 6 → Finset (Finset (Fin 13)))
    (hNsub : ∀ c, N c ⊆ L.filter fun e => e.card = 2)
    (hNdisj_S : ∀ c, ∀ e ∈ N c, Disjoint e (colorSupp (L.filter fun b => 3 ≤ b.card) c3 c))
    (hNmatch : ∀ c, ∀ e1 ∈ N c, ∀ e2 ∈ N c, e1 ≠ e2 → Disjoint e1 e2)
    (hdeg7 : ∀ v : Fin 13, (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => v ∈ e).card ≤ 7)
    (hcnt7 : (Finset.univ.filter fun v : Fin 13 =>
      (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => v ∈ e).card = 7).card ≤ 2) :
    ∃ col : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
  have hNL3 : ∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 13)),
      e ∈ N (c3 A) → Disjoint A.1 e := fun A e he => by
    rw [Finset.disjoint_left]; intro v hvA hve
    exact Finset.disjoint_left.mp (hNdisj_S (c3 A) e he) hve
      (Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, hvA⟩)
  have hinc_eq : ∀ v : Fin 13,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N) =
      (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => v ∈ e) := by
    intro v; ext e; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
  refine E19H4CorePort.color_of_match_absorb_fournier L L Finset.Subset.rfl hsize 6 c3 N hc3 hNmatch hNL3
    (fun v => by rw [hinc_eq v]; have := hdeg7 v; omega) ?_
  intro B hBsub hBne
  have hB_le2 : B.card ≤ 2 := by
    refine (Finset.card_le_card (hBsub.trans ?_)).trans hcnt7
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [hinc_eq v] at hv; omega
  obtain ⟨x, hxB⟩ := hBne
  refine ⟨x, hxB, ?_⟩
  have hsub1 : (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {B} := by
    intro e he
    have he' := Finset.mem_filter.mp he
    have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he'.1).1).2
    exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le he'.2.2 (by omega))
  exact (Finset.card_le_card hsub1).trans (by simp)

end E19N13H4H2H1

/- ## Section 6: Final assembly (`OMA.solution`) -/

set_option maxHeartbeats 1600000 in
private theorem extend_six_colors :
    ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    55 ≤ L.card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
    (∀ b ∈ L, b.card ≤ 5) →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13 →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  intro L hsize hlin hcov h55 h11 hle5 hno5 hsupp h6
  open scoped Classical in
  set L3 := L.filter fun b => 3 ≤ b.card
  set L2 := L.filter fun e => e.card = 2
  have hL3_sz : ∀ b ∈ L3, 3 ≤ b.card ∧ b.card ≤ 5 := fun b hb =>
    ⟨(Finset.mem_filter.mp hb).2, hle5 b (Finset.mem_filter.mp hb).1⟩
  have hL2_2 : ∀ e ∈ L2, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  have hcost := E19N13H4H2H1.cost_bound L hsize hlin hcov h55
  obtain ⟨c3, hc3, hs_ge3, hs0, hs_mono, hmc_sum, hinter⟩ :=
    E19N13H4H2H1.exists_sorted_sumSq_max_6col hL3_sz hcost hno5 h6
  -- Helper: run the 6-step sequence for any proper 6-coloring c' sharing the exact same properties!
  -- Wait: for Branch 1 (plain) and Branch 2 ((3,4,6,6,6,6)), we use c3 directly;
  -- for Branch 3 ((3,6,6,6,6,6)), we permute {1..5} so (S 4 ∩ S 1).card <= 3!
  let S := E19N13H4H2H1.colorSupp L3 c3
  let s : Fin 6 → ℕ := fun i => (S i).card
  have hs_le13 : ∀ i : Fin 6, s i ≤ 13 := fun i => (Finset.card_le_univ _).trans (by simp)
  have hmc_6 : 2 + E19N13H4H2H1.minCost (s ⟨1, by decide⟩) + E19N13H4H2H1.minCost (s ⟨2, by decide⟩) +
      E19N13H4H2H1.minCost (s ⟨3, by decide⟩) + E19N13H4H2H1.minCost (s ⟨4, by decide⟩) +
      E19N13H4H2H1.minCost (s ⟨5, by decide⟩) ≤ 23 := by
    rw [Fin.sum_univ_six] at hmc_sum
    have h0 : E19N13H4H2H1.minCost (s ⟨0, by decide⟩) = 2 := by dsimp only [s, S]; rw [hs0]; rfl
    change E19N13H4H2H1.minCost (s ⟨0, by decide⟩) + E19N13H4H2H1.minCost (s ⟨1, by decide⟩) +
      E19N13H4H2H1.minCost (s ⟨2, by decide⟩) + E19N13H4H2H1.minCost (s ⟨3, by decide⟩) +
      E19N13H4H2H1.minCost (s ⟨4, by decide⟩) + E19N13H4H2H1.minCost (s ⟨5, by decide⟩) ≤ 23 at hmc_sum
    omega
  -- Common final step c = 0 (when EVERY v has u_slack(0, v) >= 1, and every v ∈ U 0 gets bonus >= bonus0):
  have hfinish_c0 : ∀ (c' : L3 → Fin 6) (hc' : E19N13H4H2H1.IsProper6 L3 c')
      (hs0' : (E19N13H4H2H1.colorSupp L3 c' ⟨0, by decide⟩).card = 3)
      (hs_mono' : ∀ i j : Fin 6, i ≤ j → (E19N13H4H2H1.colorSupp L3 c' i).card ≤ (E19N13H4H2H1.colorSupp L3 c' j).card)
      (hinter' : ∀ X : L3, ∀ j : Fin 6, j ≠ c' X →
        (E19N13H4H2H1.colorSupp L3 c' (c' X)).card ≤ (E19N13H4H2H1.colorSupp L3 c' j).card + 2 →
        (X.1 ∩ E19N13H4H2H1.colorSupp L3 c' j).Nonempty)
      (M5 M4 M3 M2 M1 : Finset (Finset (Fin 13)))
      (hM5 : M5 ⊆ L2 ∧ (∀ e ∈ M5, e ⊆ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' ⟨5, by decide⟩) ∧ (∀ e1 ∈ M5, ∀ e2 ∈ M5, e1 ≠ e2 → Disjoint e1 e2))
      (hM4 : M4 ⊆ L2 \ M5 ∧ (∀ e ∈ M4, e ⊆ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' ⟨4, by decide⟩) ∧ (∀ e1 ∈ M4, ∀ e2 ∈ M4, e1 ≠ e2 → Disjoint e1 e2))
      (hM3 : M3 ⊆ (L2 \ M5) \ M4 ∧ (∀ e ∈ M3, e ⊆ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' ⟨3, by decide⟩) ∧ (∀ e1 ∈ M3, ∀ e2 ∈ M3, e1 ≠ e2 → Disjoint e1 e2))
      (hM2 : M2 ⊆ ((L2 \ M5) \ M4) \ M3 ∧ (∀ e ∈ M2, e ⊆ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' ⟨2, by decide⟩) ∧ (∀ e1 ∈ M2, ∀ e2 ∈ M2, e1 ≠ e2 → Disjoint e1 e2))
      (hM1 : M1 ⊆ (((L2 \ M5) \ M4) \ M3) \ M2 ∧ (∀ e ∈ M1, e ⊆ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' ⟨1, by decide⟩) ∧ (∀ e1 ∈ M1, ∀ e2 ∈ M1, e1 ≠ e2 → Disjoint e1 e2)),
      let G5 := ((((L2 \ M5) \ M4) \ M3) \ M2) \ M1
      let S' := E19N13H4H2H1.colorSupp L3 c'
      ∀ (BadS0 : Finset (Fin 13)) (hBadS0_sub : BadS0 ⊆ S' ⟨0, by decide⟩)
      (hS0_ok : ∀ v ∈ S' ⟨0, by decide⟩, (G5.filter fun e => v ∈ e).card ≤ if v ∈ BadS0 then 7 else 6)
      (hU0_ok : ∀ v ∈ Finset.univ \ S' ⟨0, by decide⟩, (G5.filter fun e => v ∈ e).card ≤ 7)
      (bonus0 : ℕ)
      (hbonus0 : ∀ v ∈ Finset.univ \ S' ⟨0, by decide⟩,
        bonus0 ≤ (L3.attach.filter fun X => ⟨0, by decide⟩ < c' X ∧ v ∈ X.1 ∧ (X.1 ∩ S' ⟨0, by decide⟩).Nonempty).card)
      (hcap : BadS0.card + E19N13H4H2H1.dVal 10 (4 + bonus0) ≤ 2),
      ∃ col : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
    intro c' hc' hs0' hs_mono' hinter' M5 M4 M3 M2 M1 hM5 hM4 hM3 hM2 hM1 G5 S' BadS0 hBadS0_sub hS0_ok hU0_ok bonus0 hbonus0 hcap
    have hG5_sub : G5 ⊆ L2 := Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)))
    let Tr0 := (Finset.univ \ S' ⟨0, by decide⟩).filter fun v => (G5.filter fun e => v ∈ e).card = 7
    have hstep_1 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G5 hG5_sub (S' ⟨0, by decide⟩) (by dsimp only [S']; rw [hs0'])
      ∅ Tr0 (Finset.empty_subset _) (Finset.filter_subset _ _) 0 (4 + bonus0) (by simp [E19N13H4H2H1.c0Val])
      (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun v hv hvU => by
        have hdeg7 : (G5.filter fun e => v ∈ e).card = 7 := (Finset.mem_filter.mp hv).2
        have hrem1 : (Finset.univ.filter fun j : Fin 6 => j ≤ ⟨0, by decide⟩ ∧ v ∉ S' j).card = 1 := by
          rw [E19N13H4H2H1.rem_zero_eq, if_pos (Finset.mem_sdiff.mp hvU).2]
        have hdb := E19N13H4H2H1.deg_induced_ge_of_uslack hlin (Finset.filter_subset _ _) (fun b hb => (hL3_sz b hb).1)
          (Finset.filter_subset _ _) hL2_2 hc' hs_mono' hinter' G5 hG5_sub ⟨0, by decide⟩ v hvU bonus0 (hbonus0 v hvU)
        dsimp only [S'] at hrem1
        change ((G5.filter fun e => v ∈ e).card : ℤ) - ((E19N13H4H2H1.colorSupp L3 c' ⟨0, by decide⟩).card : ℤ) +
          ((0 + 1 - (Finset.univ.filter fun j : Fin 6 => j ≤ ⟨0, by decide⟩ ∧ v ∉ E19N13H4H2H1.colorSupp L3 c' j).card : ℕ) : ℤ) +
          (bonus0 : ℤ) ≤ _ at hdb
        rw [hdeg7, hs0', hrem1] at hdb
        exact Int.ofNat_le.mp (le_trans (by push_cast; omega) hdb))
    obtain ⟨M0, hM0G, hM0U, hM0disj, _, hM0miss⟩ := hstep_1
    let N : Fin 6 → Finset (Finset (Fin 13)) := fun i =>
      match i.1 with | 0 => M0 | 1 => M1 | 2 => M2 | 3 => M3 | 4 => M4 | _ => M5
    have hbi_eq : L2 \ Finset.univ.biUnion N = G5 \ M0 := by
      ext e; simp only [G5, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.val_zero, Fin.val_succ, N]
      simp only [IsEmpty.exists_iff, or_false]; tauto
    have hdeg_end : ∀ v : Fin 13, ((G5 \ M0).filter fun e => v ∈ e).card =
        (G5.filter fun e => v ∈ e).card - if ∃ e ∈ M0, v ∈ e then 1 else 0 := fun v =>
      E19N13H4H2H1.step_deg_update (fun e he => hL2_2 e (hG5_sub he)) hM0G hM0disj v
    refine E19N13H4H2H1.finish_coloring_of_matchings hsize hc' N ?_ ?_ ?_ ?_ ?_
    · intro c; fin_cases c
      · exact hM0G.trans hG5_sub
      · exact hM1.1.trans (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)))
      · exact hM2.1.trans (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
      · exact hM3.1.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
      · exact hM4.1.trans Finset.sdiff_subset
      · exact hM5.1
    · intro c e he; rw [Finset.disjoint_left]; intro v hve hvS
      fin_cases c
      · exact (Finset.mem_sdiff.mp (hM0U e he hve)).2 hvS
      · exact (Finset.mem_sdiff.mp (hM1.2.1 e he hve)).2 hvS
      · exact (Finset.mem_sdiff.mp (hM2.2.1 e he hve)).2 hvS
      · exact (Finset.mem_sdiff.mp (hM3.2.1 e he hve)).2 hvS
      · exact (Finset.mem_sdiff.mp (hM4.2.1 e he hve)).2 hvS
      · exact (Finset.mem_sdiff.mp (hM5.2.1 e he hve)).2 hvS
    · intro c; fin_cases c
      · exact hM0disj
      · exact hM1.2.2
      · exact hM2.2.2
      · exact hM3.2.2
      · exact hM4.2.2
      · exact hM5.2.2
    · intro v; rw [hbi_eq, hdeg_end v]
      by_cases hvS0 : v ∈ S' ⟨0, by decide⟩
      · have := hS0_ok v hvS0; split_ifs at this ⊢ <;> omega
      · have := hU0_ok v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS0⟩); omega
    · rw [hbi_eq]
      have hsub : (Finset.univ.filter fun v : Fin 13 => ((G5 \ M0).filter fun e => v ∈ e).card = 7) ⊆
          BadS0 ∪ (Tr0.filter fun v => ¬ ∃ e ∈ M0, v ∈ e) := by
        intro v hv
        have hd7 : ((G5 \ M0).filter fun e => v ∈ e).card = 7 := (Finset.mem_filter.mp hv).2
        rw [hdeg_end v] at hd7
        by_cases hvS0 : v ∈ S' ⟨0, by decide⟩
        · have hok := hS0_ok v hvS0
          by_cases hB : v ∈ BadS0
          · exact Finset.mem_union_left _ hB
          · rw [if_neg hB] at hok; omega
        · have hvU0 : v ∈ Finset.univ \ S' ⟨0, by decide⟩ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS0⟩
          have hok := hU0_ok v hvU0
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvU0, ?_⟩, ?_⟩)
          · split_ifs at hd7 <;> omega
          · intro hex; rw [if_pos hex] at hd7; omega
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [hs0'] at hM0miss
      change (Tr0.filter fun v => ¬ ∃ e ∈ M0, v ∈ e).card ≤ E19N13H4H2H1.dVal 10 (4 + bonus0) at hM0miss
      omega
  -- Helper: compute u_slack(c, G_rem, v) = 7 + rem(c, v) - deg(G_rem, v) and update across one step!
  let remF : (L3 → Fin 6) → Fin 6 → Fin 13 → ℕ := fun c' c v =>
    (Finset.univ.filter fun j : Fin 6 => j ≤ c ∧ v ∉ E19N13H4H2H1.colorSupp L3 c' j).card
  let usl : (L3 → Fin 6) → Fin 6 → Finset (Finset (Fin 13)) → Fin 13 → ℤ := fun c' c G_rem v =>
    7 + (remF c' c v : ℤ) - ((G_rem.filter fun e => v ∈ e).card : ℤ)
  have husl_step : ∀ (c' : L3 → Fin 6) (c : Fin 6) (hc : 1 ≤ c.1) (G_rem M : Finset (Finset (Fin 13)))
      (hGsub : G_rem ⊆ L2) (hMG : M ⊆ G_rem) (hMU : ∀ e ∈ M, e ⊆ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' c)
      (hMdisj : ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2) (v : Fin 13),
      usl c' ⟨c.1 - 1, by omega⟩ (G_rem \ M) v =
        usl c' c G_rem v - (if v ∈ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' c ∧ ¬ ∃ e ∈ M, v ∈ e then 1 else 0) := by
    intro c' c hc G_rem M hGsub hMG hMU hMdisj v
    dsimp only [usl, remF]
    have hrem := E19N13H4H2H1.rem_step_eq (E19N13H4H2H1.colorSupp L3 c') c hc v
    have hdeg := E19N13H4H2H1.step_deg_update (fun e he => hL2_2 e (hGsub he)) hMG hMdisj v
    by_cases hvSc : v ∈ E19N13H4H2H1.colorSupp L3 c' c
    · have hnotU : ¬ (v ∈ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' c ∧ ¬ ∃ e ∈ M, v ∈ e) :=
        fun h => (Finset.mem_sdiff.mp h.1).2 hvSc
      have hnom : ¬ ∃ e ∈ M, v ∈ e := fun ⟨e, heM, hve⟩ => (Finset.mem_sdiff.mp (hMU e heM hve)).2 hvSc
      rw [if_neg hnotU]; rw [if_neg hnom] at hdeg; rw [if_neg (by simp [hvSc])] at hrem; omega
    · have hvU : v ∈ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvSc⟩
      rw [if_pos hvSc] at hrem
      by_cases hm : ∃ e ∈ M, v ∈ e
      · have hpos : 1 ≤ (G_rem.filter fun e => v ∈ e).card := by
          obtain ⟨e, heM, hve⟩ := hm; exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨hMG heM, hve⟩⟩
        rw [if_pos hm] at hdeg; rw [if_neg (by simp [hm])]; omega
      · rw [if_neg hm] at hdeg; rw [if_pos ⟨hvU, hm⟩]; omega
  -- Helper: bound induced degree from usl <= t!
  have hdeg_from_usl : ∀ (c' : L3 → Fin 6) (hc' : E19N13H4H2H1.IsProper6 L3 c')
      (hs_mono' : ∀ i j : Fin 6, i ≤ j → (E19N13H4H2H1.colorSupp L3 c' i).card ≤ (E19N13H4H2H1.colorSupp L3 c' j).card)
      (hinter' : ∀ X : L3, ∀ j : Fin 6, j ≠ c' X →
        (E19N13H4H2H1.colorSupp L3 c' (c' X)).card ≤ (E19N13H4H2H1.colorSupp L3 c' j).card + 2 →
        (X.1 ∩ E19N13H4H2H1.colorSupp L3 c' j).Nonempty)
      (G_rem : Finset (Finset (Fin 13))) (hGsub : G_rem ⊆ L2) (c : Fin 6) (v : Fin 13)
      (hvU : v ∈ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' c) (u_ub bonus : ℕ)
      (husl_le : usl c' c G_rem v ≤ (u_ub : ℤ))
      (hbonus : bonus ≤ (L3.attach.filter fun X => c < c' X ∧ v ∈ X.1 ∧ (X.1 ∩ E19N13H4H2H1.colorSupp L3 c' c).Nonempty).card),
      (8 + c.1 + bonus - (E19N13H4H2H1.colorSupp L3 c' c).card - u_ub : ℕ) ≤
        (({ Adj := fun x y : ↑(Finset.univ \ E19N13H4H2H1.colorSupp L3 c' c) => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G_rem,
            symm := ⟨fun _ _ ⟨hn, he⟩ => ⟨hn.symm, by rw [Finset.pair_comm]; exact he⟩⟩,
            loopless := ⟨fun _ ⟨hn, _⟩ => hn rfl⟩ } : SimpleGraph ↑(Finset.univ \ E19N13H4H2H1.colorSupp L3 c' c)).neighborFinset ⟨v, hvU⟩).card := by
    intro c' hc' hs_mono' hinter' G_rem hGsub c v hvU u_ub bonus husl_le hbonus
    have hdb := E19N13H4H2H1.deg_induced_ge_of_uslack hlin (Finset.filter_subset _ _) (fun b hb => (hL3_sz b hb).1)
      (Finset.filter_subset _ _) hL2_2 hc' hs_mono' hinter' G_rem hGsub c v hvU bonus hbonus
    change ((G_rem.filter fun e => v ∈ e).card : ℤ) - ((E19N13H4H2H1.colorSupp L3 c' c).card : ℤ) +
      ((c.1 + 1 - remF c' c v : ℕ) : ℤ) + (bonus : ℤ) ≤ _ at hdb
    have hrem_le : remF c' c v ≤ c.1 + 1 := by
      have hsub : (Finset.univ.filter fun j : Fin 6 => j ≤ c ∧ v ∉ E19N13H4H2H1.colorSupp L3 c' j) ⊆
          Finset.univ.filter fun j : Fin 6 => j ≤ c := fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
      have hcard : (Finset.univ.filter fun j : Fin 6 => j ≤ c).card = c.1 + 1 := by
        have heq : (Finset.univ.filter fun j : Fin 6 => j ≤ c) =
            (Finset.range (c.1 + 1)).attach.image fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; have := c.2; omega⟩ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Fin.le_def]
          exact ⟨fun hj => ⟨⟨j.1, Finset.mem_range.mpr (by omega)⟩, rfl⟩, fun ⟨k, hk⟩ => by rw [← hk]; dsimp only; have := Finset.mem_range.mp k.2; omega⟩
        rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)), Finset.card_attach, Finset.card_range]
      exact (Finset.card_le_card hsub).trans (le_of_eq hcard)
    dsimp only [usl] at husl_le
    by_cases hpos : (E19N13H4H2H1.colorSupp L3 c' c).card + u_ub ≤ 8 + c.1 + bonus
    · exact Int.ofNat_le.mp (le_trans (by omega) hdb)
    · have hz : 8 + c.1 + bonus - (E19N13H4H2H1.colorSupp L3 c' c).card - u_ub = 0 := by omega
      rw [hz]; exact Nat.zero_le _
  -- Split into the 3 cases: (3,4,6,6,6,6), (3,6,6,6,6,6), or plain (58/60)!
  by_cases hSp1 : s ⟨1, by decide⟩ = 4 ∧ s ⟨2, by decide⟩ = 6 ∧ s ⟨3, by decide⟩ = 6 ∧ s ⟨4, by decide⟩ = 6 ∧ s ⟨5, by decide⟩ = 6
  · -- Branch 2: s = (3, 4, 6, 6, 6, 6)!
    obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hSp1
    -- Prove L3.card = 10 and S_tot = 31 -> 4 * (31 - 7) = 96 > 6 * 10 + 30 = 90 -> d_5 = 0!
    have hsum_sz31 : ∑ b ∈ L3, b.card = 31 := by
      let cls : Fin 6 → Finset (Finset (Fin 13)) := fun i => (L3.attach.filter fun X => c3 X = i).image Subtype.val
      have hpw : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint cls := by
        intro i _ j _ hij; change Disjoint (cls i) (cls j)
        rw [Finset.disjoint_left]; intro b h1 h2
        obtain ⟨X1, hX1, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨X2, hX2, hXeq⟩ := Finset.mem_image.mp h2
        have h12 : X1 = X2 := Subtype.ext hXeq.symm
        exact hij ((Finset.mem_filter.mp hX1).2.symm.trans (h12 ▸ (Finset.mem_filter.mp hX2).2))
      have hbi : Finset.univ.biUnion cls = L3 := by
        ext b; simp only [cls, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, Finset.mem_attach]
        exact ⟨fun ⟨_, X, _, h⟩ => h ▸ X.2, fun hb => ⟨c3 ⟨b, hb⟩, ⟨b, hb⟩, rfl, rfl⟩⟩
      have hper : ∀ i : Fin 6, ∑ b ∈ cls i, b.card = s i := fun i => by
        have hpw_i : (cls i : Set (Finset (Fin 13))).PairwiseDisjoint id := by
          intro b1 h1 b2 h2 hne
          obtain ⟨X1, hX1, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨X2, hX2, rfl⟩ := Finset.mem_image.mp h2
          change Disjoint X1.1 X2.1
          rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hemp
          exact hc3 X1 X2 (fun h => hne (congrArg Subtype.val h)) (Finset.nonempty_iff_ne_empty.mpr hemp)
            ((Finset.mem_filter.mp hX1).2.trans (Finset.mem_filter.mp hX2).2.symm)
        have heq : (cls i).biUnion id = S i := by
          ext v; simp only [cls, S, E19N13H4H2H1.colorSupp, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, id]
          exact ⟨fun ⟨_, ⟨X, hX, rfl⟩, hv⟩ => ⟨X, hX, hv⟩, fun ⟨X, hX, hv⟩ => ⟨X.1, ⟨X, hX, rfl⟩, hv⟩⟩
        dsimp only [s]; rw [← heq, Finset.card_biUnion hpw_i]; rfl
      rw [← hbi, Finset.sum_biUnion hpw]
      calc ∑ i : Fin 6, ∑ b ∈ cls i, b.card = ∑ i : Fin 6, s i := Finset.sum_congr rfl fun i _ => hper i
        _ = 31 := by
            rw [Fin.sum_univ_six]
            change (S ⟨0, by decide⟩).card + s ⟨1, by decide⟩ + s ⟨2, by decide⟩ + s ⟨3, by decide⟩ + s ⟨4, by decide⟩ + s ⟨5, by decide⟩ = 31
            rw [hs0, hs1, hs2, hs3, hs4, hs5]
    have hL3_le10 : L3.card ≤ 10 := by
      have : 3 * L3.card ≤ ∑ b ∈ L3, b.card := by
        calc 3 * L3.card = ∑ _b ∈ L3, 3 := by simp [mul_comm]
          _ ≤ ∑ b ∈ L3, b.card := Finset.sum_le_sum fun b hb => (hL3_sz b hb).1
      omega
    -- Step c = 5: T_must = T_risk = {v ∈ U 5 : usl = 2} has card <= 6 = c0Val 7 5 -> d_5 = 0!
    let Tr5 := (Finset.univ \ S ⟨5, by decide⟩).filter fun v => usl c3 ⟨5, by decide⟩ L2 v = 2
    have hTr5_le6 : Tr5.card ≤ 6 := by
      by_contra hgt6
      have hU5c : (Finset.univ \ S ⟨5, by decide⟩).card = 7 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; change 13 - s ⟨5, by decide⟩ = 7; omega
      have hTr5_eq : Tr5 = Finset.univ \ S ⟨5, by decide⟩ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hsum_all : ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = 31 := by
        calc ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card
            = ∑ v : Fin 13, ∑ b ∈ L3, if v ∈ b then 1 else 0 := Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
          _ = ∑ b ∈ L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := Finset.sum_comm
          _ = ∑ b ∈ L3, b.card := Finset.sum_congr rfl fun b _ => by rw [← Finset.card_filter]; congr 1; ext v; simp
          _ = 31 := hsum_sz31
      have hsum_U5 : ∑ v ∈ Finset.univ \ S ⟨5, by decide⟩, (L3.filter fun b => v ∈ b).card = 7 := by
        calc ∑ v ∈ Finset.univ \ S ⟨5, by decide⟩, (L3.filter fun b => v ∈ b).card
            = ∑ _v ∈ Finset.univ \ S ⟨5, by decide⟩, 1 := Finset.sum_congr rfl fun v hv => by
                have hvTr : v ∈ Tr5 := hTr5_eq.symm ▸ hv
                exact (E19N13H4H2H1.uslack_init hsize hlin hcov hsupp hc3 v).2 (Finset.mem_filter.mp hvTr).2
          _ = 7 := by rw [Finset.sum_const, smul_eq_mul, hU5c, mul_one]
      have hsum_S5 : ∑ v ∈ S ⟨5, by decide⟩, (L3.filter fun b => v ∈ b).card = 24 := by
        have hsp := Finset.sum_sdiff (Finset.subset_univ (S ⟨5, by decide⟩)) (f := fun v => (L3.filter fun b => v ∈ b).card)
        rw [hsum_U5, hsum_all] at hsp; omega
      have h4x := E19N13H4H2H1.linear_sum_inter_4x_le (L3 := L3) (fun a ha b hb => hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) (S ⟨5, by decide⟩)
      rw [hsum_S5] at h4x; change 4 * 24 ≤ 6 * L3.card + s ⟨5, by decide⟩ * (s ⟨5, by decide⟩ - 1) at h4x; rw [hs5] at h4x; omega
    have hstep_2 := E19N13H4H2H1.step_uniform_two_tier hL2_2 L2 Finset.Subset.rfl (S ⟨5, by decide⟩) (hs_ge3 _)
      Tr5 Tr5 Finset.Subset.rfl (Finset.filter_subset _ _) 5 5 (by change Tr5.card ≤ E19N13H4H2H1.c0Val (13 - s ⟨5, by decide⟩) 5; rw [hs5]; exact hTr5_le6.trans (by decide))
      (fun v hv hvU => by
        have h := hdeg_from_usl c3 hc3 hs_mono hinter L2 Finset.Subset.rfl ⟨5, by decide⟩ v hvU 2 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
        refine le_trans ?_ h; change _ ≤ 8 + 5 + 0 - s ⟨5, by decide⟩ - 2; omega)
      (fun v hv hvU => by
        have h := hdeg_from_usl c3 hc3 hs_mono hinter L2 Finset.Subset.rfl ⟨5, by decide⟩ v hvU 2 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
        refine le_trans ?_ h; change _ ≤ 8 + 5 + 0 - s ⟨5, by decide⟩ - 2; omega)
    obtain ⟨M5, hM5G, hM5U, hM5d, hM5cov, _⟩ := hstep_2
    set G1 := L2 \ M5
    have hG1_sub : G1 ⊆ L2 := Finset.sdiff_subset
    have husl1_ge2 : ∀ v : Fin 13, 2 ≤ usl c3 ⟨4, by decide⟩ G1 v := fun v => by
      rw [show usl c3 ⟨4, by decide⟩ G1 v = _ from husl_step c3 ⟨5, by decide⟩ (by decide) L2 M5 Finset.Subset.rfl hM5G hM5U hM5d v]
      have h0 : 2 ≤ usl c3 ⟨5, by decide⟩ L2 v := (E19N13H4H2H1.uslack_init hsize hlin hcov hsupp hc3 v).1
      split_ifs with hm
      · by_cases heq2 : usl c3 ⟨5, by decide⟩ L2 v = 2
        · exact (hm.2 (hM5cov v (Finset.mem_filter.mpr ⟨hm.1, heq2⟩))).elim
        · omega
      · omega
    -- Step c = 4: n1 = 0, T_risk = {v ∈ U 4 : usl = 2}, D = 4 -> dVal 7 4 = 1!
    let Tr4 := (Finset.univ \ S ⟨4, by decide⟩).filter fun v => usl c3 ⟨4, by decide⟩ G1 v = 2
    have hstep_3 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G1 hG1_sub (S ⟨4, by decide⟩) (hs_ge3 _)
      ∅ Tr4 (Finset.empty_subset _) (Finset.filter_subset _ _) 5 4 (by simp [E19N13H4H2H1.c0Val])
      (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun v hv hvU => by
        have h := hdeg_from_usl c3 hc3 hs_mono hinter G1 hG1_sub ⟨4, by decide⟩ v hvU 2 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
        refine le_trans ?_ h; change _ ≤ 8 + 4 + 0 - s ⟨4, by decide⟩ - 2; omega)
    obtain ⟨M4, hM4G, hM4U, hM4d, _, hM4miss⟩ := hstep_3
    set G2 := G1 \ M4
    have hG2_sub : G2 ⊆ L2 := Finset.sdiff_subset.trans hG1_sub
    have husl2_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨3, by decide⟩ G2 v := fun v => by
      rw [show usl c3 ⟨3, by decide⟩ G2 v = _ from husl_step c3 ⟨4, by decide⟩ (by decide) G1 M4 hG1_sub hM4G hM4U hM4d v]; have := husl1_ge2 v; split_ifs <;> omega
    have hcnt2_le1 : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨3, by decide⟩ G2 v = 1).card ≤ 1 := by
      have hsub : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨3, by decide⟩ G2 v = 1) ⊆ Tr4.filter fun v => ¬ ∃ e ∈ M4, v ∈ e := fun v hv => by
        have heq := (Finset.mem_filter.mp hv).2
        rw [show usl c3 ⟨3, by decide⟩ G2 v = _ from husl_step c3 ⟨4, by decide⟩ (by decide) G1 M4 hG1_sub hM4G hM4U hM4d v] at heq
        have hge := husl1_ge2 v; split_ifs at heq with hm
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩
        · omega
      exact (Finset.card_le_card hsub).trans (hM4miss.trans (by change E19N13H4H2H1.dVal (13 - s ⟨4, by decide⟩) 4 ≤ 1; rw [hs4]; decide))
    -- Step c = 3: T_must = {v ∈ U 3 : usl = 1} (<= 1 <= 4 = c0Val 7 4), T_risk = {v ∈ U 3 : usl <= 2} (D = 3 -> dVal 7 3 = 1)!
    let Tm3 := (Finset.univ \ S ⟨3, by decide⟩).filter fun v => usl c3 ⟨3, by decide⟩ G2 v = 1
    let Tr3 := (Finset.univ \ S ⟨3, by decide⟩).filter fun v => usl c3 ⟨3, by decide⟩ G2 v ≤ 2
    have hstep_4 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G2 hG2_sub (S ⟨3, by decide⟩) (hs_ge3 _)
      Tm3 Tr3 (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩)
      (Finset.filter_subset _ _) 4 3
      (by have h1 : Tm3.card ≤ 1 := (Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩).trans hcnt2_le1
          change Tm3.card ≤ E19N13H4H2H1.c0Val (13 - s ⟨3, by decide⟩) 4; rw [hs3]; exact h1.trans (by decide))
      (fun v hv hvU => by
        have h := hdeg_from_usl c3 hc3 hs_mono hinter G2 hG2_sub ⟨3, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
        refine le_trans ?_ h; change _ ≤ 8 + 3 + 0 - s ⟨3, by decide⟩ - 1; omega)
      (fun v hv hvU => by
        have h := hdeg_from_usl c3 hc3 hs_mono hinter G2 hG2_sub ⟨3, by decide⟩ v hvU 2 0 (Finset.mem_filter.mp hv).2 (Nat.zero_le _)
        refine le_trans ?_ h; change _ ≤ 8 + 3 + 0 - s ⟨3, by decide⟩ - 2; omega)
    obtain ⟨M3, hM3G, hM3U, hM3d, hM3cov, hM3miss⟩ := hstep_4
    set G3 := G2 \ M3
    have hG3_sub : G3 ⊆ L2 := Finset.sdiff_subset.trans hG2_sub
    have husl3_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨2, by decide⟩ G3 v := fun v => by
      rw [show usl c3 ⟨2, by decide⟩ G3 v = _ from husl_step c3 ⟨3, by decide⟩ (by decide) G2 M3 hG2_sub hM3G hM3U hM3d v]; have h1 := husl2_ge1 v
      split_ifs with hm
      · by_cases heq : usl c3 ⟨3, by decide⟩ G2 v = 1
        · exact (hm.2 (hM3cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
        · omega
      · omega
    have hcnt3_le2 : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨2, by decide⟩ G3 v = 1).card ≤ 2 := by
      have hsub : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨2, by decide⟩ G3 v = 1) ⊆
          (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨3, by decide⟩ G2 v = 1) ∪ (Tr3.filter fun v => ¬ ∃ e ∈ M3, v ∈ e) := fun v hv => by
        have heq := (Finset.mem_filter.mp hv).2
        rw [show usl c3 ⟨2, by decide⟩ G3 v = _ from husl_step c3 ⟨3, by decide⟩ (by decide) G2 M3 hG2_sub hM3G hM3U hM3d v] at heq
        split_ifs at heq with hm
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : E19N13H4H2H1.dVal (13 - s ⟨3, by decide⟩) 3 = 1 := by rw [hs3]; decide
      change (Tr3.filter fun v => ¬ ∃ e ∈ M3, v ∈ e).card ≤ E19N13H4H2H1.dVal (13 - s ⟨3, by decide⟩) 3 at hM3miss
      omega
    -- Step c = 2: T_must = {v ∈ U 2 : usl = 1} (<= 2 <= 3 = c0Val 7 3), T_risk = {v ∈ U 2 : usl <= 2} (D = 2 -> dVal 7 2 = 3)!
    let Tm2 := (Finset.univ \ S ⟨2, by decide⟩).filter fun v => usl c3 ⟨2, by decide⟩ G3 v = 1
    let Tr2 := (Finset.univ \ S ⟨2, by decide⟩).filter fun v => usl c3 ⟨2, by decide⟩ G3 v ≤ 2
    have hstep_5 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G3 hG3_sub (S ⟨2, by decide⟩) (hs_ge3 _)
      Tm2 Tr2 (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩)
      (Finset.filter_subset _ _) 3 2
      (by have h1 : Tm2.card ≤ 2 := (Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩).trans hcnt3_le2
          change Tm2.card ≤ E19N13H4H2H1.c0Val (13 - s ⟨2, by decide⟩) 3; rw [hs2]; exact h1.trans (by decide))
      (fun v hv hvU => by
        have h := hdeg_from_usl c3 hc3 hs_mono hinter G3 hG3_sub ⟨2, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
        refine le_trans ?_ h; change _ ≤ 8 + 2 + 0 - s ⟨2, by decide⟩ - 1; omega)
      (fun v hv hvU => by
        have h := hdeg_from_usl c3 hc3 hs_mono hinter G3 hG3_sub ⟨2, by decide⟩ v hvU 2 0 (Finset.mem_filter.mp hv).2 (Nat.zero_le _)
        refine le_trans ?_ h; change _ ≤ 8 + 2 + 0 - s ⟨2, by decide⟩ - 2; omega)
    obtain ⟨M2, hM2G, hM2U, hM2d, hM2cov, hM2miss⟩ := hstep_5
    set G4 := G3 \ M2
    have hG4_sub : G4 ⊆ L2 := Finset.sdiff_subset.trans hG3_sub
    have husl4_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨1, by decide⟩ G4 v := fun v => by
      rw [show usl c3 ⟨1, by decide⟩ G4 v = _ from husl_step c3 ⟨2, by decide⟩ (by decide) G3 M2 hG3_sub hM2G hM2U hM2d v]; have h1 := husl3_ge1 v
      split_ifs with hm
      · by_cases heq : usl c3 ⟨2, by decide⟩ G3 v = 1
        · exact (hm.2 (hM2cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
        · omega
      · omega
    have hcnt4_le5 : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨1, by decide⟩ G4 v = 1).card ≤ 5 := by
      have hsub : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨1, by decide⟩ G4 v = 1) ⊆
          (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨2, by decide⟩ G3 v = 1) ∪ (Tr2.filter fun v => ¬ ∃ e ∈ M2, v ∈ e) := fun v hv => by
        have heq := (Finset.mem_filter.mp hv).2
        rw [show usl c3 ⟨1, by decide⟩ G4 v = _ from husl_step c3 ⟨2, by decide⟩ (by decide) G3 M2 hG3_sub hM2G hM2U hM2d v] at heq
        split_ifs at heq with hm
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : E19N13H4H2H1.dVal (13 - s ⟨2, by decide⟩) 2 = 3 := by rw [hs2]; decide
      change (Tr2.filter fun v => ¬ ∃ e ∈ M2, v ∈ e).card ≤ E19N13H4H2H1.dVal (13 - s ⟨2, by decide⟩) 2 at hM2miss
      omega
    -- Step c = 1 (h = 9): non-uniform d = 0 with T_lo = Tm1 ∩ S 0 (<= 2, D = 4), rest D = 5 (since s 5 = 6 <= s 1 + 2 = 6)!
    let Tm1 := (Finset.univ \ S ⟨1, by decide⟩).filter fun v => usl c3 ⟨1, by decide⟩ G4 v = 1
    let Tlo1 := Tm1 ∩ S ⟨0, by decide⟩
    have hTlo1_le2 : Tlo1.card ≤ 2 := by
      -- S 0 meets S 1 (by hinter on the unique block of color 0!), so |(S 0 \ S 1)| <= 2!
      obtain ⟨X0, hX0f, _⟩ := Finset.mem_biUnion.mp (Finset.card_pos.mp (by rw [hs0]; decide : 0 < (S ⟨0, by decide⟩).card)).choose_spec
      have hX0c : c3 X0 = ⟨0, by decide⟩ := (Finset.mem_filter.mp hX0f).2
      obtain ⟨p, hp⟩ := hinter X0 ⟨1, by decide⟩ (by rw [hX0c]; decide) (by rw [hX0c]; change (S ⟨0, by decide⟩).card ≤ s ⟨1, by decide⟩ + 2; rw [hs0, hs1]; decide)
      have hpS0 : p ∈ S ⟨0, by decide⟩ := Finset.mem_biUnion.mpr ⟨X0, hX0f, (Finset.mem_inter.mp hp).1⟩
      have hpS1 : p ∈ S ⟨1, by decide⟩ := (Finset.mem_inter.mp hp).2
      have hsub : Tlo1 ⊆ (S ⟨0, by decide⟩).erase p := fun v hv =>
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).1).2 (h ▸ hpS1), (Finset.mem_inter.mp hv).2⟩
      have h1 := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hpS0, hs0] at h1; exact h1
    have hstep_6 := E19N13H4H2H1.step_nonunif_d0 hL2_2 G4 hG4_sub (S ⟨1, by decide⟩)
      Tm1 Tlo1 (Finset.filter_subset _ _) 4 5 (by decide)
      (fun v hv hvU => by
        have h := hdeg_from_usl c3 hc3 hs_mono hinter G4 hG4_sub ⟨1, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
        refine le_trans ?_ h; change _ ≤ 8 + 1 + 0 - s ⟨1, by decide⟩ - 1; omega)
      (fun v hv hvnot hvU => by
        -- v ∉ S 0 and v ∉ S 1, so v lies in some block X of color >= 2 -> s (c3 X) = 6 <= s 1 + 2 -> bonus >= 1!
        have hvnot0 : v ∉ S ⟨0, by decide⟩ := fun h0 => hvnot (Finset.mem_inter.mpr ⟨hv, h0⟩)
        have hvnot1 : v ∉ S ⟨1, by decide⟩ := (Finset.mem_sdiff.mp hvU).2
        have hvU_L3 : v ∈ L3.biUnion id := by
          have hUeq : L3.biUnion id = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hsupp, Finset.card_univ, Fintype.card_fin])
          rw [hUeq]; exact Finset.mem_univ v
        obtain ⟨b, hbL3, hvb⟩ := Finset.mem_biUnion.mp hvU_L3
        let X : L3 := ⟨b, hbL3⟩
        have hXc_gt1 : ⟨1, by decide⟩ < c3 X := by
          have hne0 : c3 X ≠ ⟨0, by decide⟩ := fun h => hvnot0 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvb⟩)
          have hne1 : c3 X ≠ ⟨1, by decide⟩ := fun h => hvnot1 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvb⟩)
          rw [Fin.lt_def]; change 1 < (c3 X).1; have : (c3 X).1 ≠ 0 := fun h => hne0 (Fin.ext h); have : (c3 X).1 ≠ 1 := fun h => hne1 (Fin.ext h); omega
        have hXmeet : (X.1 ∩ S ⟨1, by decide⟩).Nonempty := hinter X ⟨1, by decide⟩ (ne_of_lt hXc_gt1)
          (by have : s (c3 X) ≤ s ⟨5, by decide⟩ := hs_mono (c3 X) ⟨5, by decide⟩ (Fin.le_def.mpr (Nat.le_of_lt_succ (c3 X).2))
              change s (c3 X) ≤ s ⟨1, by decide⟩ + 2; omega)
        have hbon1 : 1 ≤ (L3.attach.filter fun Y => ⟨1, by decide⟩ < c3 Y ∧ v ∈ Y.1 ∧ (Y.1 ∩ S ⟨1, by decide⟩).Nonempty).card :=
          Finset.card_pos.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hXc_gt1, hvb, hXmeet⟩⟩
        have h := hdeg_from_usl c3 hc3 hs_mono hinter G4 hG4_sub ⟨1, by decide⟩ v hvU 1 1 (le_of_eq (Finset.mem_filter.mp hv).2) hbon1
        refine le_trans ?_ h; change _ ≤ 8 + 1 + 1 - s ⟨1, by decide⟩ - 1; omega)
      (fun s0 r_lo r_hi hlo hT hV => by
        have hTm1_le5 : Tm1.card ≤ 5 := (Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩).trans hcnt4_le5
        change s0 + _ + _ ≤ 13 - s ⟨1, by decide⟩ at hV
        exact E19N13H4H2H1.nonunif_h9_arith (hlo.trans hTlo1_le2) (hT.trans hTm1_le5) (by omega))
    obtain ⟨M1, hM1G, hM1U, hM1d, hM1cov⟩ := hstep_6
    -- Finish at c = 0 (all v have usl >= 1, so deg(G5, v) <= 6 on S 0 and <= 7 on U 0)!
    set G5 := G4 \ M1
    have husl5_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨0, by decide⟩ G5 v := fun v => by
      rw [show usl c3 ⟨0, by decide⟩ G5 v = _ from husl_step c3 ⟨1, by decide⟩ (by decide) G4 M1 hG4_sub hM1G hM1U hM1d v]; have h1 := husl4_ge1 v
      split_ifs with hm
      · by_cases heq : usl c3 ⟨1, by decide⟩ G4 v = 1
        · exact (hm.2 (hM1cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
        · omega
      · omega
    refine hfinish_c0 c3 hc3 hs0 hs_mono hinter M5 M4 M3 M2 M1 ⟨hM5G, hM5U, hM5d⟩ ⟨hM4G, hM4U, hM4d⟩ ⟨hM3G, hM3U, hM3d⟩ ⟨hM2G, hM2U, hM2d⟩ ⟨hM1G, hM1U, hM1d⟩
      ∅ (Finset.empty_subset _)
      (fun v hvS0 => by
        have h1 := husl5_ge1 v; dsimp only [usl, remF, G5, G4, G3, G2, G1] at h1
        rw [E19N13H4H2H1.rem_zero_eq] at h1; rw [if_neg (not_not.mpr hvS0)] at h1; simp; omega)
      (fun v hvU0 => by
        have h1 := husl5_ge1 v; dsimp only [usl, remF, G5, G4, G3, G2, G1] at h1
        rw [E19N13H4H2H1.rem_zero_eq] at h1; rw [if_pos (Finset.mem_sdiff.mp hvU0).2] at h1; omega)
      0 (fun _ _ => Nat.zero_le _) (by decide)
  · by_cases hSp2 : s ⟨1, by decide⟩ = 6 ∧ s ⟨2, by decide⟩ = 6 ∧ s ⟨3, by decide⟩ = 6 ∧ s ⟨4, by decide⟩ = 6 ∧ s ⟨5, by decide⟩ = 6
    · -- Branch 3: s = (3, 6, 6, 6, 6, 6)!
      obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hSp2
      have hs15 : ∀ i : Fin 6, 1 ≤ i.1 → (S i).card = 6 := fun i hi => by
        fin_cases i <;> simp at hi <;> assumption
      have hinter0 : ∀ j : Fin 6, 1 ≤ j.1 → (S ⟨0, by decide⟩ ∩ S j).Nonempty := fun j hj => by
        obtain ⟨X0, hX0f, _⟩ := Finset.mem_biUnion.mp (Finset.card_pos.mp (by rw [hs0]; decide : 0 < (S ⟨0, by decide⟩).card)).choose_spec
        have hX0c : c3 X0 = ⟨0, by decide⟩ := (Finset.mem_filter.mp hX0f).2
        obtain ⟨p, hp⟩ := hinter X0 j (by intro heq; rw [heq, hX0c] at hj; simp at hj)
          (by rw [hX0c]; change (S ⟨0, by decide⟩).card ≤ (S j).card + 2; rw [hs0, hs15 j hj]; omega)
        exact ⟨p, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨X0, hX0f, (Finset.mem_inter.mp hp).1⟩, (Finset.mem_inter.mp hp).2⟩⟩
      obtain ⟨hall3, hL3_11, i1, i4, hi1_ge, hi4_ge, hi14_ne, hi14_le3⟩ :=
        E19N13H4H2H1.exists_pair_inter_le_3 hc3 hL3_sz (fun a ha b hb => hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
          hcost hsupp hs0 hs15 hinter0
      -- Permute Fin 6 fixing 0 so i1 ↦ 1 and i4 ↦ 4!
      have hex_perm : ∃ π : Equiv.Perm (Fin 6), π ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧ π ⟨1, by decide⟩ = i1 ∧ π ⟨4, by decide⟩ = i4 := by
        let σ1 : Equiv.Perm (Fin 6) := Equiv.swap ⟨1, by decide⟩ i1
        let j4 := σ1.symm i4
        let σ2 : Equiv.Perm (Fin 6) := Equiv.swap ⟨4, by decide⟩ j4
        refine ⟨σ1 * σ2, ?_, ?_, ?_⟩
        · have hi1_0 : i1 ≠ ⟨0, by decide⟩ := fun h => by rw [h] at hi1_ge; simp at hi1_ge
          have hi4_0 : i4 ≠ ⟨0, by decide⟩ := fun h => by rw [h] at hi4_ge; simp at hi4_ge
          have hj4_0 : j4 ≠ ⟨0, by decide⟩ := fun h => hi4_0 (by
            have h0 : σ1 ⟨0, by decide⟩ = ⟨0, by decide⟩ := Equiv.swap_apply_of_ne_of_ne (by decide) hi1_0.symm
            rw [← h0, ← h]; exact (σ1.apply_symm_apply i4).symm)
          simp only [Equiv.Perm.mul_apply, σ2, σ1]
          rw [Equiv.swap_apply_of_ne_of_ne (by decide) hj4_0.symm, Equiv.swap_apply_of_ne_of_ne (by decide) hi1_0.symm]
        · have hj4_1 : j4 ≠ ⟨1, by decide⟩ := fun h => hi14_ne (by
            have : i4 = σ1 ⟨1, by decide⟩ := by rw [← h]; exact (σ1.apply_symm_apply i4).symm
            rw [this]; exact (Equiv.swap_apply_left _ _).symm)
          simp only [Equiv.Perm.mul_apply, σ2, σ1]
          rw [Equiv.swap_apply_of_ne_of_ne (by decide) hj4_1.symm, Equiv.swap_apply_left]
        · simp only [Equiv.Perm.mul_apply, σ2]; rw [Equiv.swap_apply_left]; exact σ1.apply_symm_apply i4
      obtain ⟨π, hπ0, hπ1, hπ4⟩ := hex_perm
      let c' : L3 → Fin 6 := fun X => π.symm (c3 X)
      have hc' : E19N13H4H2H1.IsProper6 L3 c' := fun X Y hne hmeet heq => hc3 X Y hne hmeet (π.symm.injective heq)
      let S' := E19N13H4H2H1.colorSupp L3 c'
      have hS'_eq : ∀ i : Fin 6, S' i = S (π i) := fun i => by
        ext v; simp only [S', S, E19N13H4H2H1.colorSupp, c', Finset.mem_biUnion, Finset.mem_filter, Finset.mem_attach, true_and]
        exact ⟨fun ⟨X, hX, hv⟩ => ⟨X, by rw [← hX, Equiv.apply_symm_apply], hv⟩,
               fun ⟨X, hX, hv⟩ => ⟨X, by rw [hX, Equiv.symm_apply_apply], hv⟩⟩
      have hs0' : (S' ⟨0, by decide⟩).card = 3 := by rw [hS'_eq, hπ0]; exact hs0
      have hs15' : ∀ i : Fin 6, 1 ≤ i.1 → (S' i).card = 6 := fun i hi => by
        rw [hS'_eq]; refine hs15 (π i) ?_
        have hne0 : π i ≠ ⟨0, by decide⟩ := fun h => by
          have : i = ⟨0, by decide⟩ := π.injective (h.trans hπ0.symm); rw [this] at hi; simp at hi
        have : (π i).1 ≠ 0 := fun h => hne0 (Fin.ext h); omega
      have hs_mono' : ∀ i j : Fin 6, i ≤ j → (S' i).card ≤ (S' j).card := fun i j hij => by
        by_cases hi0 : i.1 = 0
        · rw [show i = ⟨0, by decide⟩ from Fin.ext hi0, hs0']
          by_cases hj0 : j.1 = 0
          · rw [show j = ⟨0, by decide⟩ from Fin.ext hj0, hs0']
          · rw [hs15' j (by omega)]; decide
        · rw [hs15' i (by omega), hs15' j (by have : i.1 ≤ j.1 := hij; omega)]
      have hinter' : ∀ X : L3, ∀ j : Fin 6, j ≠ c' X → (S' (c' X)).card ≤ (S' j).card + 2 → (X.1 ∩ S' j).Nonempty := fun X j hne hle => by
        rw [hS'_eq] at hle ⊢
        have hπc : π (c' X) = c3 X := Equiv.apply_symm_apply π (c3 X)
        rw [hS'_eq, hπc] at hle
        exact hinter X (π j) (fun h => hne (π.injective (h.trans hπc.symm))) hle
      have hU4U1_le4 : ((Finset.univ \ S' ⟨4, by decide⟩) ∩ (Finset.univ \ S' ⟨1, by decide⟩)).card ≤ 4 := by
        have hcompl : (Finset.univ \ S' ⟨4, by decide⟩) ∩ (Finset.univ \ S' ⟨1, by decide⟩) = Finset.univ \ (S' ⟨4, by decide⟩ ∪ S' ⟨1, by decide⟩) := by
          ext v; simp [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
        rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have hu := Finset.card_union_add_card_inter (S' ⟨4, by decide⟩) (S' ⟨1, by decide⟩)
        rw [hs15' ⟨4, by decide⟩ (by decide), hs15' ⟨1, by decide⟩ (by decide)] at hu
        have hi : (S' ⟨4, by decide⟩ ∩ S' ⟨1, by decide⟩).card ≤ 3 := by
          rw [hS'_eq, hS'_eq, hπ4, hπ1, Finset.inter_comm]; exact hi14_le3
        omega
      -- Step c = 5: 4*(33-7) = 104 > 6*11 + 30 = 96 -> |Tr5| <= 6 = c0Val 7 5 -> d_5 = 0!
      let Tr5 := (Finset.univ \ S' ⟨5, by decide⟩).filter fun v => usl c' ⟨5, by decide⟩ L2 v = 2
      have hTr5_le6 : Tr5.card ≤ 6 := by
        by_contra hgt6
        have hU5c : (Finset.univ \ S' ⟨5, by decide⟩).card = 7 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hs15' ⟨5, by decide⟩ (by decide)]
        have hTr5_eq : Tr5 = Finset.univ \ S' ⟨5, by decide⟩ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        have hsum_all : ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = 33 := by
          calc ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card
              = ∑ v : Fin 13, ∑ b ∈ L3, if v ∈ b then 1 else 0 := Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
            _ = ∑ b ∈ L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := Finset.sum_comm
            _ = ∑ b ∈ L3, b.card := Finset.sum_congr rfl fun b _ => by rw [← Finset.card_filter]; congr 1; ext v; simp
            _ = ∑ _b ∈ L3, 3 := Finset.sum_congr rfl fun b hb => hall3 b hb
            _ = 33 := by rw [Finset.sum_const, smul_eq_mul, hL3_11]
        have hsum_U5 : ∑ v ∈ Finset.univ \ S' ⟨5, by decide⟩, (L3.filter fun b => v ∈ b).card = 7 := by
          calc ∑ v ∈ Finset.univ \ S' ⟨5, by decide⟩, (L3.filter fun b => v ∈ b).card
              = ∑ _v ∈ Finset.univ \ S' ⟨5, by decide⟩, 1 := Finset.sum_congr rfl fun v hv => by
                  have hvTr : v ∈ Tr5 := hTr5_eq.symm ▸ hv
                  exact (E19N13H4H2H1.uslack_init hsize hlin hcov hsupp hc' v).2 (Finset.mem_filter.mp hvTr).2
            _ = 7 := by rw [Finset.sum_const, smul_eq_mul, hU5c, mul_one]
        have hsum_S5 : ∑ v ∈ S' ⟨5, by decide⟩, (L3.filter fun b => v ∈ b).card = 26 := by
          have hsp := Finset.sum_sdiff (Finset.subset_univ (S' ⟨5, by decide⟩)) (f := fun v => (L3.filter fun b => v ∈ b).card)
          rw [hsum_U5, hsum_all] at hsp; omega
        have h4x := E19N13H4H2H1.linear_sum_inter_4x_le (L3 := L3) (fun a ha b hb => hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) (S' ⟨5, by decide⟩)
        rw [hsum_S5, hL3_11, hs15' ⟨5, by decide⟩ (by decide)] at h4x; omega
      have hstep_7 := E19N13H4H2H1.step_uniform_two_tier hL2_2 L2 Finset.Subset.rfl (S' ⟨5, by decide⟩) (by rw [hs15' ⟨5, by decide⟩ (by decide)]; decide)
        Tr5 Tr5 Finset.Subset.rfl (Finset.filter_subset _ _) 5 5 (by rw [hs15' ⟨5, by decide⟩ (by decide)]; exact hTr5_le6.trans (by decide))
        (fun v hv hvU => by
          have h := hdeg_from_usl c' hc' hs_mono' hinter' L2 Finset.Subset.rfl ⟨5, by decide⟩ v hvU 2 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨5, by decide⟩).card = 6 from hs15' ⟨5, by decide⟩ (by decide)]; dsimp only; omega)
        (fun v hv hvU => by
          have h := hdeg_from_usl c' hc' hs_mono' hinter' L2 Finset.Subset.rfl ⟨5, by decide⟩ v hvU 2 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨5, by decide⟩).card = 6 from hs15' ⟨5, by decide⟩ (by decide)]; dsimp only; omega)
      obtain ⟨M5, hM5G, hM5U, hM5d, hM5cov, _⟩ := hstep_7
      set G1 := L2 \ M5
      have hG1_sub : G1 ⊆ L2 := Finset.sdiff_subset
      have husl1_ge2 : ∀ v : Fin 13, 2 ≤ usl c' ⟨4, by decide⟩ G1 v := fun v => by
        rw [show usl c' ⟨4, by decide⟩ G1 v = _ from husl_step c' ⟨5, by decide⟩ (by decide) L2 M5 Finset.Subset.rfl hM5G hM5U hM5d v]
        have h0 : 2 ≤ usl c' ⟨5, by decide⟩ L2 v := (E19N13H4H2H1.uslack_init hsize hlin hcov hsupp hc' v).1
        split_ifs with hm
        · by_cases heq2 : usl c' ⟨5, by decide⟩ L2 v = 2
          · exact (hm.2 (hM5cov v (Finset.mem_filter.mpr ⟨hm.1, heq2⟩))).elim
          · omega
        · omega
      -- Step c = 4: T_must = {v ∈ U 4 ∩ U 1 : usl = 2} (<= 4 = c0Val 7 4!), T_risk = {v ∈ U 4 : usl = 2} (D = 4 -> dVal 7 4 = 1)!
      let Tm4 := ((Finset.univ \ S' ⟨4, by decide⟩) ∩ (Finset.univ \ S' ⟨1, by decide⟩)).filter fun v => usl c' ⟨4, by decide⟩ G1 v = 2
      let Tr4 := (Finset.univ \ S' ⟨4, by decide⟩).filter fun v => usl c' ⟨4, by decide⟩ G1 v = 2
      have hstep_8 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G1 hG1_sub (S' ⟨4, by decide⟩) (by rw [hs15' ⟨4, by decide⟩ (by decide)]; decide)
        Tm4 Tr4 (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1, (Finset.mem_filter.mp hv).2⟩)
        (Finset.filter_subset _ _) 4 4
        (by rw [hs15' ⟨4, by decide⟩ (by decide)]; exact ((Finset.card_le_card (Finset.filter_subset _ _)).trans hU4U1_le4).trans (by decide))
        (fun v hv hvU => by
          have h := hdeg_from_usl c' hc' hs_mono' hinter' G1 hG1_sub ⟨4, by decide⟩ v hvU 2 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨4, by decide⟩).card = 6 from hs15' ⟨4, by decide⟩ (by decide)]; dsimp only; omega)
        (fun v hv hvU => by
          have h := hdeg_from_usl c' hc' hs_mono' hinter' G1 hG1_sub ⟨4, by decide⟩ v hvU 2 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨4, by decide⟩).card = 6 from hs15' ⟨4, by decide⟩ (by decide)]; dsimp only; omega)
      obtain ⟨M4, hM4G, hM4U, hM4d, hM4cov, hM4miss⟩ := hstep_8
      set G2 := G1 \ M4
      have hG2_sub : G2 ⊆ L2 := Finset.sdiff_subset.trans hG1_sub
      have husl2_ge1 : ∀ v : Fin 13, 1 ≤ usl c' ⟨3, by decide⟩ G2 v := fun v => by
        rw [show usl c' ⟨3, by decide⟩ G2 v = _ from husl_step c' ⟨4, by decide⟩ (by decide) G1 M4 hG1_sub hM4G hM4U hM4d v]; have := husl1_ge2 v; split_ifs <;> omega
      have hU1_usl2_ge2 : ∀ v ∈ Finset.univ \ S' ⟨1, by decide⟩, 2 ≤ usl c' ⟨3, by decide⟩ G2 v := fun v hvU1 => by
        rw [show usl c' ⟨3, by decide⟩ G2 v = _ from husl_step c' ⟨4, by decide⟩ (by decide) G1 M4 hG1_sub hM4G hM4U hM4d v]; have h1 := husl1_ge2 v
        split_ifs with hm
        · by_cases heq2 : usl c' ⟨4, by decide⟩ G1 v = 2
          · exact (hm.2 (hM4cov v (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hm.1, hvU1⟩, heq2⟩))).elim
          · omega
        · omega
      have hcnt2_le1 : (Finset.univ.filter fun v : Fin 13 => usl c' ⟨3, by decide⟩ G2 v = 1).card ≤ 1 := by
        have hsub : (Finset.univ.filter fun v : Fin 13 => usl c' ⟨3, by decide⟩ G2 v = 1) ⊆ Tr4.filter fun v => ¬ ∃ e ∈ M4, v ∈ e := fun v hv => by
          have heq := (Finset.mem_filter.mp hv).2
          rw [show usl c' ⟨3, by decide⟩ G2 v = _ from husl_step c' ⟨4, by decide⟩ (by decide) G1 M4 hG1_sub hM4G hM4U hM4d v] at heq
          have hge := husl1_ge2 v; split_ifs at heq with hm
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩
          · omega
        rw [hs15' ⟨4, by decide⟩ (by decide)] at hM4miss
        exact (Finset.card_le_card hsub).trans (hM4miss.trans (by decide))
      -- Step c = 3: T_must = {v ∈ U 3 : usl = 1} (<= 1 <= 4), T_risk = {v ∈ U 3 : usl <= 2} (D = 3 -> dVal 7 3 = 1)!
      let Tm3 := (Finset.univ \ S' ⟨3, by decide⟩).filter fun v => usl c' ⟨3, by decide⟩ G2 v = 1
      let Tr3 := (Finset.univ \ S' ⟨3, by decide⟩).filter fun v => usl c' ⟨3, by decide⟩ G2 v ≤ 2
      have hstep_9 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G2 hG2_sub (S' ⟨3, by decide⟩) (by rw [hs15' ⟨3, by decide⟩ (by decide)]; decide)
        Tm3 Tr3 (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩)
        (Finset.filter_subset _ _) 4 3
        (by rw [hs15' ⟨3, by decide⟩ (by decide)]
            have h1 : Tm3.card ≤ 1 := (Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩).trans hcnt2_le1
            exact h1.trans (by decide))
        (fun v hv hvU => by
          have h := hdeg_from_usl c' hc' hs_mono' hinter' G2 hG2_sub ⟨3, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨3, by decide⟩).card = 6 from hs15' ⟨3, by decide⟩ (by decide)]; dsimp only; omega)
        (fun v hv hvU => by
          have h := hdeg_from_usl c' hc' hs_mono' hinter' G2 hG2_sub ⟨3, by decide⟩ v hvU 2 0 (Finset.mem_filter.mp hv).2 (Nat.zero_le _)
          refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨3, by decide⟩).card = 6 from hs15' ⟨3, by decide⟩ (by decide)]; dsimp only; omega)
      obtain ⟨M3, hM3G, hM3U, hM3d, hM3cov, hM3miss⟩ := hstep_9
      set G3 := G2 \ M3
      have hG3_sub : G3 ⊆ L2 := Finset.sdiff_subset.trans hG2_sub
      have husl3_ge1 : ∀ v : Fin 13, 1 ≤ usl c' ⟨2, by decide⟩ G3 v := fun v => by
        rw [show usl c' ⟨2, by decide⟩ G3 v = _ from husl_step c' ⟨3, by decide⟩ (by decide) G2 M3 hG2_sub hM3G hM3U hM3d v]; have h1 := husl2_ge1 v
        split_ifs with hm
        · by_cases heq : usl c' ⟨3, by decide⟩ G2 v = 1
          · exact (hm.2 (hM3cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
          · omega
        · omega
      have hcnt3_le2 : (Finset.univ.filter fun v : Fin 13 => usl c' ⟨2, by decide⟩ G3 v = 1).card ≤ 2 := by
        have hsub : (Finset.univ.filter fun v : Fin 13 => usl c' ⟨2, by decide⟩ G3 v = 1) ⊆
            (Finset.univ.filter fun v : Fin 13 => usl c' ⟨3, by decide⟩ G2 v = 1) ∪ (Tr3.filter fun v => ¬ ∃ e ∈ M3, v ∈ e) := fun v hv => by
          have heq := (Finset.mem_filter.mp hv).2
          rw [show usl c' ⟨2, by decide⟩ G3 v = _ from husl_step c' ⟨3, by decide⟩ (by decide) G2 M3 hG2_sub hM3G hM3U hM3d v] at heq
          split_ifs at heq with hm
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
        rw [hs15' ⟨3, by decide⟩ (by decide)] at hM3miss
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); have : E19N13H4H2H1.dVal (13 - 6) 3 = 1 := by decide
        omega
      have hU1_cnt3_le1 : ((Finset.univ \ S' ⟨1, by decide⟩).filter fun v => usl c' ⟨2, by decide⟩ G3 v = 1).card ≤ 1 := by
        have hsub : ((Finset.univ \ S' ⟨1, by decide⟩).filter fun v => usl c' ⟨2, by decide⟩ G3 v = 1) ⊆ Tr3.filter fun v => ¬ ∃ e ∈ M3, v ∈ e := fun v hv => by
          have hvU1 := (Finset.mem_filter.mp hv).1; have heq := (Finset.mem_filter.mp hv).2
          rw [show usl c' ⟨2, by decide⟩ G3 v = _ from husl_step c' ⟨3, by decide⟩ (by decide) G2 M3 hG2_sub hM3G hM3U hM3d v] at heq
          have hge2 := hU1_usl2_ge2 v hvU1
          split_ifs at heq with hm
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩
          · omega
        rw [hs15' ⟨3, by decide⟩ (by decide)] at hM3miss
        exact (Finset.card_le_card hsub).trans (hM3miss.trans (by decide))
      -- Step c = 2: T_must = {v ∈ U 2 : usl = 1} (<= 2 <= 3 = c0Val 7 3),
      -- T_risk = T_must ∪ ({v ∈ U 2 ∩ U 1 : usl = 2} \ N10), EVERY v ∈ T_risk has D >= 3 -> dVal 7 3 = 1!
      let N10 := (S' ⟨0, by decide⟩).filter fun v => (L3.filter fun b => v ∈ b).card = 1
      let Tm2 := (Finset.univ \ S' ⟨2, by decide⟩).filter fun v => usl c' ⟨2, by decide⟩ G3 v = 1
      let Tr2 := Tm2 ∪ (((Finset.univ \ S' ⟨2, by decide⟩) ∩ (Finset.univ \ S' ⟨1, by decide⟩)).filter fun v => usl c' ⟨2, by decide⟩ G3 v = 2 ∧ v ∉ N10)
      have hstep_10 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G3 hG3_sub (S' ⟨2, by decide⟩) (by rw [hs15' ⟨2, by decide⟩ (by decide)]; decide)
        Tm2 Tr2 Finset.subset_union_left
        (Finset.union_subset (Finset.filter_subset _ _) (fun v hv => (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1))
        3 3
        (by rw [hs15' ⟨2, by decide⟩ (by decide)]
            have h1 : Tm2.card ≤ 2 := (Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩).trans hcnt3_le2
            exact h1.trans (by decide))
        (fun v hv hvU => by
          have h := hdeg_from_usl c' hc' hs_mono' hinter' G3 hG3_sub ⟨2, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨2, by decide⟩).card = 6 from hs15' ⟨2, by decide⟩ (by decide)]; dsimp only; omega)
        (fun v hv hvU => by
          rcases Finset.mem_union.mp hv with hm | hr
          · have h := hdeg_from_usl c' hc' hs_mono' hinter' G3 hG3_sub ⟨2, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hm).2) (Nat.zero_le _)
            refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨2, by decide⟩).card = 6 from hs15' ⟨2, by decide⟩ (by decide)]; dsimp only; omega
          · have hr' := Finset.mem_filter.mp hr
            have hvnot2 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr'.1).1).2
            have hvnot1 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr'.1).2).2
            have hvnotN10 := hr'.2.2
            -- Show v has a block X of color > 2 (since v ∉ S' 1, v ∉ S' 2, and if v ∈ S' 0 then d3 v >= 2 so has a block of color != 0)!
            have hex_gt2 : ∃ X : L3, ⟨2, by decide⟩ < c' X ∧ v ∈ X.1 := by
              have hUeq : L3.biUnion id = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hsupp, Finset.card_univ, Fintype.card_fin])
              by_cases hvS0 : v ∈ S' ⟨0, by decide⟩
              · have hd_ge2 : 2 ≤ (L3.filter fun b => v ∈ b).card := by
                  obtain ⟨X0, _, hvX0⟩ := Finset.mem_biUnion.mp hvS0
                  have hpos : 1 ≤ (L3.filter fun b => v ∈ b).card := Finset.card_pos.mpr ⟨X0.1, Finset.mem_filter.mpr ⟨X0.2, hvX0⟩⟩
                  by_contra hlt; exact hvnotN10 (Finset.mem_filter.mpr ⟨hvS0, by omega⟩)
                obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < (L3.filter fun b => v ∈ b).card)
                let X1 : L3 := ⟨b1, (Finset.mem_filter.mp hb1).1⟩; let X2 : L3 := ⟨b2, (Finset.mem_filter.mp hb2).1⟩
                have hc12 : c' X1 ≠ c' X2 := hc' X1 X2 (fun h => hb12 (congrArg Subtype.val h)) ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb1).2, (Finset.mem_filter.mp hb2).2⟩⟩
                have hgt_of_ne0 : ∀ X : L3, v ∈ X.1 → c' X ≠ ⟨0, by decide⟩ → ⟨2, by decide⟩ < c' X := fun X hvX hne0 => by
                  have hne1 : c' X ≠ ⟨1, by decide⟩ := fun h => hvnot1 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvX⟩)
                  have hne2 : c' X ≠ ⟨2, by decide⟩ := fun h => hvnot2 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvX⟩)
                  rw [Fin.lt_def]; change 2 < (c' X).1; have : (c' X).1 ≠ 0 := fun h => hne0 (Fin.ext h); have : (c' X).1 ≠ 1 := fun h => hne1 (Fin.ext h); have : (c' X).1 ≠ 2 := fun h => hne2 (Fin.ext h); omega
                by_cases h10 : c' X1 = ⟨0, by decide⟩
                · exact ⟨X2, hgt_of_ne0 X2 (Finset.mem_filter.mp hb2).2 (fun h => hc12 (h10.trans h.symm)), (Finset.mem_filter.mp hb2).2⟩
                · exact ⟨X1, hgt_of_ne0 X1 (Finset.mem_filter.mp hb1).2 h10, (Finset.mem_filter.mp hb1).2⟩
              · obtain ⟨b, hbL3, hvb⟩ := Finset.mem_biUnion.mp (hUeq.symm ▸ Finset.mem_univ v)
                let X : L3 := ⟨b, hbL3⟩
                have hne0 : c' X ≠ ⟨0, by decide⟩ := fun h => hvS0 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvb⟩)
                have hne1 : c' X ≠ ⟨1, by decide⟩ := fun h => hvnot1 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvb⟩)
                have hne2 : c' X ≠ ⟨2, by decide⟩ := fun h => hvnot2 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvb⟩)
                refine ⟨X, ?_, hvb⟩
                rw [Fin.lt_def]; change 2 < (c' X).1; have : (c' X).1 ≠ 0 := fun h => hne0 (Fin.ext h); have : (c' X).1 ≠ 1 := fun h => hne1 (Fin.ext h); have : (c' X).1 ≠ 2 := fun h => hne2 (Fin.ext h); omega
            obtain ⟨X, hXgt, hvX⟩ := hex_gt2
            have hXmeet : (X.1 ∩ S' ⟨2, by decide⟩).Nonempty := hinter' X ⟨2, by decide⟩ (ne_of_lt hXgt)
              (by rw [hs15' (c' X) (by have : 2 < (c' X).1 := hXgt; omega), hs15' ⟨2, by decide⟩ (by decide)]; decide)
            have hbon1 : 1 ≤ (L3.attach.filter fun Y => ⟨2, by decide⟩ < c' Y ∧ v ∈ Y.1 ∧ (Y.1 ∩ S' ⟨2, by decide⟩).Nonempty).card :=
              Finset.card_pos.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hXgt, hvX, hXmeet⟩⟩
            have h := hdeg_from_usl c' hc' hs_mono' hinter' G3 hG3_sub ⟨2, by decide⟩ v hvU 2 1 (le_of_eq hr'.2.1) hbon1
            refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨2, by decide⟩).card = 6 from hs15' ⟨2, by decide⟩ (by decide)]; dsimp only; omega)
      obtain ⟨M2, hM2G, hM2U, hM2d, hM2cov, hM2miss⟩ := hstep_10
      set G4 := G3 \ M2
      have hG4_sub : G4 ⊆ L2 := Finset.sdiff_subset.trans hG3_sub
      have husl4_ge1 : ∀ v : Fin 13, 1 ≤ usl c' ⟨1, by decide⟩ G4 v := fun v => by
        rw [show usl c' ⟨1, by decide⟩ G4 v = _ from husl_step c' ⟨2, by decide⟩ (by decide) G3 M2 hG3_sub hM2G hM2U hM2d v]; have h1 := husl3_ge1 v
        split_ifs with hm
        · by_cases heq : usl c' ⟨2, by decide⟩ G3 v = 1
          · exact (hm.2 (hM2cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
          · omega
        · omega
      -- Inside U 1, vertices with usl = 1 outside N10 have card <= 2!
      let Tm1_all := (Finset.univ \ S' ⟨1, by decide⟩).filter fun v => usl c' ⟨1, by decide⟩ G4 v = 1
      have hTm1_noN10_le2 : (Tm1_all \ N10).card ≤ 2 := by
        have hsub : Tm1_all \ N10 ⊆
            ((Finset.univ \ S' ⟨1, by decide⟩).filter fun v => usl c' ⟨2, by decide⟩ G3 v = 1) ∪
            (Tr2.filter fun v => ¬ ∃ e ∈ M2, v ∈ e) := fun v hv => by
          have hvTm := (Finset.mem_sdiff.mp hv).1; have hvnotN := (Finset.mem_sdiff.mp hv).2
          have hvU1 := (Finset.mem_filter.mp hvTm).1; have heq := (Finset.mem_filter.mp hvTm).2
          rw [show usl c' ⟨1, by decide⟩ G4 v = _ from husl_step c' ⟨2, by decide⟩ (by decide) G3 M2 hG3_sub hM2G hM2U hM2d v] at heq
          split_ifs at heq with hm
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hm.1, hvU1⟩, by omega, hvnotN⟩), hm.2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvU1, by omega⟩)
        rw [hs15' ⟨2, by decide⟩ (by decide)] at hM2miss
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); have : E19N13H4H2H1.dVal (13 - 6) 3 = 1 := by decide
        omega
      -- Every v ∈ Tm1_all \ N10 has bonus >= 1 at c = 1 (so D >= 3)!
      have hTm1_deg_hi : ∀ v ∈ Tm1_all, v ∉ N10 → ∀ hvU : v ∈ Finset.univ \ S' ⟨1, by decide⟩,
          3 ≤ (({ Adj := fun x y : ↑(Finset.univ \ S' ⟨1, by decide⟩) => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G4,
                  symm := ⟨fun _ _ ⟨hn, he⟩ => ⟨hn.symm, by rw [Finset.pair_comm]; exact he⟩⟩,
                  loopless := ⟨fun _ ⟨hn, _⟩ => hn rfl⟩ } : SimpleGraph ↑(Finset.univ \ S' ⟨1, by decide⟩)).neighborFinset ⟨v, hvU⟩).card := by
        intro v hv hvnotN hvU
        have hvnot1 := (Finset.mem_sdiff.mp hvU).2
        have hex_gt1 : ∃ X : L3, ⟨1, by decide⟩ < c' X ∧ v ∈ X.1 := by
          have hUeq : L3.biUnion id = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hsupp, Finset.card_univ, Fintype.card_fin])
          by_cases hvS0 : v ∈ S' ⟨0, by decide⟩
          · have hd_ge2 : 2 ≤ (L3.filter fun b => v ∈ b).card := by
              obtain ⟨X0, _, hvX0⟩ := Finset.mem_biUnion.mp hvS0
              have hpos : 1 ≤ (L3.filter fun b => v ∈ b).card := Finset.card_pos.mpr ⟨X0.1, Finset.mem_filter.mpr ⟨X0.2, hvX0⟩⟩
              by_contra hlt; exact hvnotN (Finset.mem_filter.mpr ⟨hvS0, by omega⟩)
            obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < (L3.filter fun b => v ∈ b).card)
            let X1 : L3 := ⟨b1, (Finset.mem_filter.mp hb1).1⟩; let X2 : L3 := ⟨b2, (Finset.mem_filter.mp hb2).1⟩
            have hc12 : c' X1 ≠ c' X2 := hc' X1 X2 (fun h => hb12 (congrArg Subtype.val h)) ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb1).2, (Finset.mem_filter.mp hb2).2⟩⟩
            have hgt_of_ne0 : ∀ X : L3, v ∈ X.1 → c' X ≠ ⟨0, by decide⟩ → ⟨1, by decide⟩ < c' X := fun X hvX hne0 => by
              have hne1 : c' X ≠ ⟨1, by decide⟩ := fun h => hvnot1 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvX⟩)
              rw [Fin.lt_def]; change 1 < (c' X).1; have : (c' X).1 ≠ 0 := fun h => hne0 (Fin.ext h); have : (c' X).1 ≠ 1 := fun h => hne1 (Fin.ext h); omega
            by_cases h10 : c' X1 = ⟨0, by decide⟩
            · exact ⟨X2, hgt_of_ne0 X2 (Finset.mem_filter.mp hb2).2 (fun h => hc12 (h10.trans h.symm)), (Finset.mem_filter.mp hb2).2⟩
            · exact ⟨X1, hgt_of_ne0 X1 (Finset.mem_filter.mp hb1).2 h10, (Finset.mem_filter.mp hb1).2⟩
          · obtain ⟨b, hbL3, hvb⟩ := Finset.mem_biUnion.mp (hUeq.symm ▸ Finset.mem_univ v)
            let X : L3 := ⟨b, hbL3⟩
            have hne0 : c' X ≠ ⟨0, by decide⟩ := fun h => hvS0 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvb⟩)
            have hne1 : c' X ≠ ⟨1, by decide⟩ := fun h => hvnot1 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvb⟩)
            refine ⟨X, ?_, hvb⟩
            rw [Fin.lt_def]; change 1 < (c' X).1; have : (c' X).1 ≠ 0 := fun h => hne0 (Fin.ext h); have : (c' X).1 ≠ 1 := fun h => hne1 (Fin.ext h); omega
        obtain ⟨X, hXgt, hvX⟩ := hex_gt1
        have hXmeet : (X.1 ∩ S' ⟨1, by decide⟩).Nonempty := hinter' X ⟨1, by decide⟩ (ne_of_lt hXgt)
          (by rw [hs15' (c' X) (by have : 1 < (c' X).1 := hXgt; omega), hs15' ⟨1, by decide⟩ (by decide)]; decide)
        have hbon1 : 1 ≤ (L3.attach.filter fun Y => ⟨1, by decide⟩ < c' Y ∧ v ∈ Y.1 ∧ (Y.1 ∩ S' ⟨1, by decide⟩).Nonempty).card :=
          Finset.card_pos.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hXgt, hvX, hXmeet⟩⟩
        have h := hdeg_from_usl c' hc' hs_mono' hinter' G4 hG4_sub ⟨1, by decide⟩ v hvU 1 1 (le_of_eq (Finset.mem_filter.mp hv).2) hbon1
        refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨1, by decide⟩).card = 6 from hs15' ⟨1, by decide⟩ (by decide)]; dsimp only; omega
      -- Also N10.card <= 2 (since S' 0 meets S' 5)!
      have hinter0' : ∀ j : Fin 6, 1 ≤ j.1 → (S' ⟨0, by decide⟩ ∩ S' j).Nonempty := fun j hj => by
        rw [hS'_eq, hS'_eq, hπ0]; refine hinter0 (π j) ?_
        have hne0 : π j ≠ ⟨0, by decide⟩ := fun h => by have := π.injective (h.trans hπ0.symm); rw [this] at hj; simp at hj
        have : (π j).1 ≠ 0 := fun h => hne0 (Fin.ext h); omega
      have hN10_le2 : N10.card ≤ 2 := by
        obtain ⟨p, hp⟩ := hinter0' ⟨5, by decide⟩ (by decide)
        have hpS0 := (Finset.mem_inter.mp hp).1; have hpS5 := (Finset.mem_inter.mp hp).2
        have hpnot : p ∉ N10 := fun h => by
          obtain ⟨X0, hX0f, hp0⟩ := Finset.mem_biUnion.mp hpS0
          obtain ⟨X5, hX5f, hp5⟩ := Finset.mem_biUnion.mp hpS5
          have hne : X0.1 ≠ X5.1 := fun heq => by
            have := (Finset.mem_filter.mp hX0f).2.symm.trans ((congrArg c' (Subtype.ext heq)).trans (Finset.mem_filter.mp hX5f).2)
            exact (by decide : (⟨0, by decide⟩ : Fin 6) ≠ ⟨5, by decide⟩) this
          have h2 : 2 ≤ (L3.filter fun b => p ∈ b).card := (Finset.card_pair hne).symm ▸ Finset.card_le_card
            (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨X0.2, hp0⟩, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨X5.2, hp5⟩)⟩)
          have h1 := (Finset.mem_filter.mp h).2; omega
        have hsub : N10 ⊆ (S' ⟨0, by decide⟩).erase p := fun v hv =>
          Finset.mem_erase.mpr ⟨fun h => hpnot (h ▸ hv), (Finset.mem_filter.mp hv).1⟩
        have h1 := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hpS0, hs0'] at h1; exact h1
      -- Split on N10.card <= 1 (Case A) vs N10.card = 2 (Case B)!
      by_cases hN10_le1 : N10.card ≤ 1
      · -- Case A: cover ALL of Tm1_all (<= 3, <= 1 of D=2, rest D=3) with d = 0, then finish c = 0 with bonus0 = 0!
        have hTm1_le3 : Tm1_all.card ≤ 3 := by
          have h1 := Finset.card_sdiff_add_card_inter Tm1_all N10
          have h2 : (Tm1_all ∩ N10).card ≤ N10.card := Finset.card_le_card Finset.inter_subset_right
          omega
        have hstep_11 := E19N13H4H2H1.step_nonunif_d0 hL2_2 G4 hG4_sub (S' ⟨1, by decide⟩)
          Tm1_all (Tm1_all ∩ N10) (Finset.filter_subset _ _) 2 3 (by decide)
          (fun v hv hvU => by
            have h := hdeg_from_usl c' hc' hs_mono' hinter' G4 hG4_sub ⟨1, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
            refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨1, by decide⟩).card = 6 from hs15' ⟨1, by decide⟩ (by decide)]; dsimp only; omega)
          (fun v hv hvnot hvU => hTm1_deg_hi v hv (fun hN => hvnot (Finset.mem_inter.mpr ⟨hv, hN⟩)) hvU)
          (fun s0 r_lo r_hi hlo hT hV => by
            rw [hs15' ⟨1, by decide⟩ (by decide)] at hV
            have hlo1 : r_lo * E19N13H4H2H1.oddMin 2 s0 ≤ 1 := hlo.trans ((Finset.card_le_card Finset.inter_subset_right).trans hN10_le1)
            exact E19N13H4H2H1.nonunif_h7_arith hlo1 (hT.trans hTm1_le3) hV)
        obtain ⟨M1, hM1G, hM1U, hM1d, hM1cov⟩ := hstep_11
        set G5 := G4 \ M1
        have husl5_ge1 : ∀ v : Fin 13, 1 ≤ usl c' ⟨0, by decide⟩ G5 v := fun v => by
          rw [show usl c' ⟨0, by decide⟩ G5 v = _ from husl_step c' ⟨1, by decide⟩ (by decide) G4 M1 hG4_sub hM1G hM1U hM1d v]; have h1 := husl4_ge1 v
          split_ifs with hm
          · by_cases heq : usl c' ⟨1, by decide⟩ G4 v = 1
            · exact (hm.2 (hM1cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
            · omega
          · omega
        refine hfinish_c0 c' hc' hs0' hs_mono' hinter' M5 M4 M3 M2 M1 ⟨hM5G, hM5U, hM5d⟩ ⟨hM4G, hM4U, hM4d⟩ ⟨hM3G, hM3U, hM3d⟩ ⟨hM2G, hM2U, hM2d⟩ ⟨hM1G, hM1U, hM1d⟩
          ∅ (Finset.empty_subset _)
          (fun v hvS0 => by
            have h1 := husl5_ge1 v; dsimp only [usl, remF, G5, G4, G3, G2, G1] at h1
            rw [E19N13H4H2H1.rem_zero_eq] at h1; rw [if_neg (not_not.mpr hvS0)] at h1; simp; omega)
          (fun v hvU0 => by
            have h1 := husl5_ge1 v; dsimp only [usl, remF, G5, G4, G3, G2, G1] at h1
            rw [E19N13H4H2H1.rem_zero_eq] at h1; rw [if_pos (Finset.mem_sdiff.mp hvU0).2] at h1; omega)
          0 (fun _ _ => Nat.zero_le _) (by decide)
      · -- Case B: N10.card = 2! Exclude one vertex y0 ∈ N10 from Tm1_all, cover the rest with d = 0, then finish c = 0 with bonus0 = 1!
        have hN10_eq2 : N10.card = 2 := by omega
        obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < N10.card)
        let Tm1_B := Tm1_all.erase y0
        let Tlo_B := Tm1_B ∩ (N10.erase y0)
        have hTloB_le1 : Tlo_B.card ≤ 1 := by
          have h1 : Tlo_B.card ≤ (N10.erase y0).card := Finset.card_le_card Finset.inter_subset_right
          rw [Finset.card_erase_of_mem hy0, hN10_eq2] at h1; exact h1
        have hTm1B_le3 : Tm1_B.card ≤ 3 := by
          have h1 := Finset.card_sdiff_add_card_inter Tm1_B (N10.erase y0)
          have hsub : Tm1_B \ (N10.erase y0) ⊆ Tm1_all \ N10 := fun v hv => by
            have hv1 := (Finset.mem_sdiff.mp hv).1; have hv2 := (Finset.mem_sdiff.mp hv).2
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hv1).2, fun hN => hv2 (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv1).1, hN⟩)⟩
          have h2 := (Finset.card_le_card hsub).trans hTm1_noN10_le2
          change (Tm1_B \ (N10.erase y0)).card + Tlo_B.card = Tm1_B.card at h1
          omega
        have hstep_12 := E19N13H4H2H1.step_nonunif_d0 hL2_2 G4 hG4_sub (S' ⟨1, by decide⟩)
          Tm1_B Tlo_B ((Finset.erase_subset y0 _).trans (Finset.filter_subset _ _)) 2 3 (by decide)
          (fun v hv hvU => by
            have h := hdeg_from_usl c' hc' hs_mono' hinter' G4 hG4_sub ⟨1, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2) (Nat.zero_le _)
            refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨1, by decide⟩).card = 6 from hs15' ⟨1, by decide⟩ (by decide)]; dsimp only; omega)
          (fun v hv hvnot hvU => hTm1_deg_hi v (Finset.mem_erase.mp hv).2
            (fun hN => hvnot (Finset.mem_inter.mpr ⟨hv, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, hN⟩⟩)) hvU)
          (fun s0 r_lo r_hi hlo hT hV => by
            rw [hs15' ⟨1, by decide⟩ (by decide)] at hV
            exact E19N13H4H2H1.nonunif_h7_arith (hlo.trans hTloB_le1) (hT.trans hTm1B_le3) hV)
        obtain ⟨M1, hM1G, hM1U, hM1d, hM1cov⟩ := hstep_12
        set G5 := G4 \ M1
        have husl5_ge : ∀ v : Fin 13, (if v = y0 then 0 else 1) ≤ usl c' ⟨0, by decide⟩ G5 v := fun v => by
          rw [show usl c' ⟨0, by decide⟩ G5 v = _ from husl_step c' ⟨1, by decide⟩ (by decide) G4 M1 hG4_sub hM1G hM1U hM1d v]; have h1 := husl4_ge1 v
          by_cases hvy : v = y0
          · rw [if_pos hvy]; split_ifs <;> omega
          · rw [if_neg hvy]; split_ifs with hm
            · by_cases heq : usl c' ⟨1, by decide⟩ G4 v = 1
              · exact (hm.2 (hM1cov v (Finset.mem_erase.mpr ⟨hvy, Finset.mem_filter.mpr ⟨hm.1, heq⟩⟩))).elim
              · omega
            · omega
        have hall_hit := E19N13H4H2H1.caseB_all_U0_hit_S0 hc' hall3 (fun a ha b hb => hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) hs0' hinter0' (by change 2 ≤ N10.card; omega)
        refine hfinish_c0 c' hc' hs0' hs_mono' hinter' M5 M4 M3 M2 M1 ⟨hM5G, hM5U, hM5d⟩ ⟨hM4G, hM4U, hM4d⟩ ⟨hM3G, hM3U, hM3d⟩ ⟨hM2G, hM2U, hM2d⟩ ⟨hM1G, hM1U, hM1d⟩
          {y0} (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hy0).1)
          (fun v hvS0 => by
            have h1 := husl5_ge v; dsimp only [usl, remF, G5, G4, G3, G2, G1] at h1
            rw [E19N13H4H2H1.rem_zero_eq] at h1; rw [if_neg (not_not.mpr hvS0)] at h1
            by_cases hvy : v = y0
            · rw [if_pos hvy, hvy] at h1; simp [hvy]; omega
            · rw [if_neg hvy] at h1; simp [hvy]; omega)
          (fun v hvU0 => by
            have hvy : v ≠ y0 := fun h => (Finset.mem_sdiff.mp hvU0).2 (h ▸ (Finset.mem_filter.mp hy0).1)
            have h1 := husl5_ge v; rw [if_neg hvy] at h1; dsimp only [usl, remF, G5, G4, G3, G2, G1] at h1
            rw [E19N13H4H2H1.rem_zero_eq] at h1; rw [if_pos (Finset.mem_sdiff.mp hvU0).2] at h1; omega)
          1 (fun v hvU0 => by
            obtain ⟨X, hX1, hvX, hXmeet⟩ := hall_hit v hvU0
            exact Finset.card_pos.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Fin.lt_def.mpr (by change 0 < (c' X).1; omega), hvX, hXmeet⟩⟩)
          (by rw [Finset.card_singleton]; decide)
    · -- Branch 1 (58/60 profiles): plain unified u_slack passes c = 5, 4, 3, 2, 1, 0 directly!
      have hpass := E19N13H4H2H1.passPlain_of_bounds
        (show 3 ≤ s ⟨1, by decide⟩ from hs_ge3 ⟨1, by decide⟩)
        (show s ⟨1, by decide⟩ ≤ s ⟨2, by decide⟩ from hs_mono ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
        (show s ⟨2, by decide⟩ ≤ s ⟨3, by decide⟩ from hs_mono ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide))
        (show s ⟨3, by decide⟩ ≤ s ⟨4, by decide⟩ from hs_mono ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide))
        (show s ⟨4, by decide⟩ ≤ s ⟨5, by decide⟩ from hs_mono ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide))
        (hs_le13 ⟨5, by decide⟩) hmc_6 hSp1 hSp2
      simp only [E19N13H4H2H1.passPlain, Bool.and_eq_true, decide_eq_true_eq] at hpass
      obtain ⟨⟨⟨hok4, hok3⟩, hok2⟩, hok1⟩ := hpass
      -- Step c = 5:
      let Tr5 := (Finset.univ \ S ⟨5, by decide⟩).filter fun v => usl c3 ⟨5, by decide⟩ L2 v = 2
      have hstep_13 := E19N13H4H2H1.step_uniform_two_tier hL2_2 L2 Finset.Subset.rfl (S ⟨5, by decide⟩) (hs_ge3 _)
        ∅ Tr5 (Finset.empty_subset _) (Finset.filter_subset _ _) 0 (11 - s ⟨5, by decide⟩) (by simp [E19N13H4H2H1.c0Val])
        (fun _ h => (Finset.notMem_empty _ h).elim)
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter L2 Finset.Subset.rfl ⟨5, by decide⟩ v hvU 2 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 5 + 0 - s ⟨5, by decide⟩ - 2; omega)
      obtain ⟨M5, hM5G, hM5U, hM5d, _, hM5miss⟩ := hstep_13
      set G1 := L2 \ M5
      have hG1_sub : G1 ⊆ L2 := Finset.sdiff_subset
      have husl1_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨4, by decide⟩ G1 v := fun v => by
        rw [show usl c3 ⟨4, by decide⟩ G1 v = _ from husl_step c3 ⟨5, by decide⟩ (by decide) L2 M5 Finset.Subset.rfl hM5G hM5U hM5d v]
        have h0 : 2 ≤ usl c3 ⟨5, by decide⟩ L2 v := (E19N13H4H2H1.uslack_init hsize hlin hcov hsupp hc3 v).1; split_ifs <;> omega
      have hcnt1 : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨4, by decide⟩ G1 v = 1).card ≤ E19N13H4H2H1.dVal (13 - s ⟨5, by decide⟩) (11 - s ⟨5, by decide⟩) := by
        have hsub : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨4, by decide⟩ G1 v = 1) ⊆ Tr5.filter fun v => ¬ ∃ e ∈ M5, v ∈ e := fun v hv => by
          have heq := (Finset.mem_filter.mp hv).2
          rw [show usl c3 ⟨4, by decide⟩ G1 v = _ from husl_step c3 ⟨5, by decide⟩ (by decide) L2 M5 Finset.Subset.rfl hM5G hM5U hM5d v] at heq
          have h0 : 2 ≤ usl c3 ⟨5, by decide⟩ L2 v := (E19N13H4H2H1.uslack_init hsize hlin hcov hsupp hc3 v).1
          split_ifs at heq with hm
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩
          · omega
        exact (Finset.card_le_card hsub).trans hM5miss
      -- Step c = 4:
      let Tm4 := (Finset.univ \ S ⟨4, by decide⟩).filter fun v => usl c3 ⟨4, by decide⟩ G1 v = 1
      let Tr4 := (Finset.univ \ S ⟨4, by decide⟩).filter fun v => usl c3 ⟨4, by decide⟩ G1 v ≤ 2
      have hTm4_le : Tm4.card ≤ E19N13H4H2H1.c0Val (13 - s ⟨4, by decide⟩) (11 - s ⟨4, by decide⟩) := by
        have h1 : Tm4.card ≤ (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨4, by decide⟩ G1 v = 1).card :=
          Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
        have h2 : Tm4.card ≤ 13 - s ⟨4, by decide⟩ := by
          have := Finset.card_le_card (Finset.filter_subset (fun v => usl c3 ⟨4, by decide⟩ G1 v = 1) (Finset.univ \ S ⟨4, by decide⟩))
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at this; exact this
        omega
      have hstep_14 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G1 hG1_sub (S ⟨4, by decide⟩) (hs_ge3 _)
        Tm4 Tr4 (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩)
        (Finset.filter_subset _ _) (11 - s ⟨4, by decide⟩) (10 - s ⟨4, by decide⟩) hTm4_le
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter G1 hG1_sub ⟨4, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 4 + 0 - s ⟨4, by decide⟩ - 1; omega)
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter G1 hG1_sub ⟨4, by decide⟩ v hvU 2 0 (Finset.mem_filter.mp hv).2 (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 4 + 0 - s ⟨4, by decide⟩ - 2; omega)
      obtain ⟨M4, hM4G, hM4U, hM4d, hM4cov, hM4miss⟩ := hstep_14
      set G2 := G1 \ M4
      have hG2_sub : G2 ⊆ L2 := Finset.sdiff_subset.trans hG1_sub
      have husl2_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨3, by decide⟩ G2 v := fun v => by
        rw [show usl c3 ⟨3, by decide⟩ G2 v = _ from husl_step c3 ⟨4, by decide⟩ (by decide) G1 M4 hG1_sub hM4G hM4U hM4d v]; have h1 := husl1_ge1 v
        split_ifs with hm
        · by_cases heq : usl c3 ⟨4, by decide⟩ G1 v = 1
          · exact (hm.2 (hM4cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
          · omega
        · omega
      have hcnt2 : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨3, by decide⟩ G2 v = 1).card ≤
          E19N13H4H2H1.dVal (13 - s ⟨5, by decide⟩) (11 - s ⟨5, by decide⟩) + E19N13H4H2H1.dVal (13 - s ⟨4, by decide⟩) (10 - s ⟨4, by decide⟩) := by
        have hsub : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨3, by decide⟩ G2 v = 1) ⊆
            (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨4, by decide⟩ G1 v = 1) ∪ (Tr4.filter fun v => ¬ ∃ e ∈ M4, v ∈ e) := fun v hv => by
          have heq := (Finset.mem_filter.mp hv).2
          rw [show usl c3 ⟨3, by decide⟩ G2 v = _ from husl_step c3 ⟨4, by decide⟩ (by decide) G1 M4 hG1_sub hM4G hM4U hM4d v] at heq
          split_ifs at heq with hm
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        change (Tr4.filter fun v => ¬ ∃ e ∈ M4, v ∈ e).card ≤ E19N13H4H2H1.dVal (13 - s ⟨4, by decide⟩) (10 - s ⟨4, by decide⟩) at hM4miss
        omega
      -- Step c = 3:
      let Tm3 := (Finset.univ \ S ⟨3, by decide⟩).filter fun v => usl c3 ⟨3, by decide⟩ G2 v = 1
      let Tr3 := (Finset.univ \ S ⟨3, by decide⟩).filter fun v => usl c3 ⟨3, by decide⟩ G2 v ≤ 2
      have hTm3_le : Tm3.card ≤ E19N13H4H2H1.c0Val (13 - s ⟨3, by decide⟩) (10 - s ⟨3, by decide⟩) := by
        have h1 : Tm3.card ≤ (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨3, by decide⟩ G2 v = 1).card :=
          Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
        have h2 : Tm3.card ≤ 13 - s ⟨3, by decide⟩ := by
          have := Finset.card_le_card (Finset.filter_subset (fun v => usl c3 ⟨3, by decide⟩ G2 v = 1) (Finset.univ \ S ⟨3, by decide⟩))
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at this; exact this
        omega
      have hstep_15 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G2 hG2_sub (S ⟨3, by decide⟩) (hs_ge3 _)
        Tm3 Tr3 (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩)
        (Finset.filter_subset _ _) (10 - s ⟨3, by decide⟩) (9 - s ⟨3, by decide⟩) hTm3_le
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter G2 hG2_sub ⟨3, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 3 + 0 - s ⟨3, by decide⟩ - 1; omega)
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter G2 hG2_sub ⟨3, by decide⟩ v hvU 2 0 (Finset.mem_filter.mp hv).2 (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 3 + 0 - s ⟨3, by decide⟩ - 2; omega)
      obtain ⟨M3, hM3G, hM3U, hM3d, hM3cov, hM3miss⟩ := hstep_15
      set G3 := G2 \ M3
      have hG3_sub : G3 ⊆ L2 := Finset.sdiff_subset.trans hG2_sub
      have husl3_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨2, by decide⟩ G3 v := fun v => by
        rw [show usl c3 ⟨2, by decide⟩ G3 v = _ from husl_step c3 ⟨3, by decide⟩ (by decide) G2 M3 hG2_sub hM3G hM3U hM3d v]; have h1 := husl2_ge1 v
        split_ifs with hm
        · by_cases heq : usl c3 ⟨3, by decide⟩ G2 v = 1
          · exact (hm.2 (hM3cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
          · omega
        · omega
      have hcnt3 : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨2, by decide⟩ G3 v = 1).card ≤
          E19N13H4H2H1.dVal (13 - s ⟨5, by decide⟩) (11 - s ⟨5, by decide⟩) +
          E19N13H4H2H1.dVal (13 - s ⟨4, by decide⟩) (10 - s ⟨4, by decide⟩) +
          E19N13H4H2H1.dVal (13 - s ⟨3, by decide⟩) (9 - s ⟨3, by decide⟩) := by
        have hsub : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨2, by decide⟩ G3 v = 1) ⊆
            (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨3, by decide⟩ G2 v = 1) ∪ (Tr3.filter fun v => ¬ ∃ e ∈ M3, v ∈ e) := fun v hv => by
          have heq := (Finset.mem_filter.mp hv).2
          rw [show usl c3 ⟨2, by decide⟩ G3 v = _ from husl_step c3 ⟨3, by decide⟩ (by decide) G2 M3 hG2_sub hM3G hM3U hM3d v] at heq
          split_ifs at heq with hm
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        change (Tr3.filter fun v => ¬ ∃ e ∈ M3, v ∈ e).card ≤ E19N13H4H2H1.dVal (13 - s ⟨3, by decide⟩) (9 - s ⟨3, by decide⟩) at hM3miss
        omega
      -- Step c = 2:
      let Tm2 := (Finset.univ \ S ⟨2, by decide⟩).filter fun v => usl c3 ⟨2, by decide⟩ G3 v = 1
      let Tr2 := (Finset.univ \ S ⟨2, by decide⟩).filter fun v => usl c3 ⟨2, by decide⟩ G3 v ≤ 2
      have hTm2_le : Tm2.card ≤ E19N13H4H2H1.c0Val (13 - s ⟨2, by decide⟩) (9 - s ⟨2, by decide⟩) := by
        have h1 : Tm2.card ≤ (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨2, by decide⟩ G3 v = 1).card :=
          Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
        have h2 : Tm2.card ≤ 13 - s ⟨2, by decide⟩ := by
          have := Finset.card_le_card (Finset.filter_subset (fun v => usl c3 ⟨2, by decide⟩ G3 v = 1) (Finset.univ \ S ⟨2, by decide⟩))
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at this; exact this
        omega
      have hstep_16 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G3 hG3_sub (S ⟨2, by decide⟩) (hs_ge3 _)
        Tm2 Tr2 (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩)
        (Finset.filter_subset _ _) (9 - s ⟨2, by decide⟩) (8 - s ⟨2, by decide⟩) hTm2_le
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter G3 hG3_sub ⟨2, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 2 + 0 - s ⟨2, by decide⟩ - 1; omega)
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter G3 hG3_sub ⟨2, by decide⟩ v hvU 2 0 (Finset.mem_filter.mp hv).2 (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 2 + 0 - s ⟨2, by decide⟩ - 2; omega)
      obtain ⟨M2, hM2G, hM2U, hM2d, hM2cov, hM2miss⟩ := hstep_16
      set G4 := G3 \ M2
      have hG4_sub : G4 ⊆ L2 := Finset.sdiff_subset.trans hG3_sub
      have husl4_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨1, by decide⟩ G4 v := fun v => by
        rw [show usl c3 ⟨1, by decide⟩ G4 v = _ from husl_step c3 ⟨2, by decide⟩ (by decide) G3 M2 hG3_sub hM2G hM2U hM2d v]; have h1 := husl3_ge1 v
        split_ifs with hm
        · by_cases heq : usl c3 ⟨2, by decide⟩ G3 v = 1
          · exact (hm.2 (hM2cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
          · omega
        · omega
      have hcnt4 : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨1, by decide⟩ G4 v = 1).card ≤
          E19N13H4H2H1.dVal (13 - s ⟨5, by decide⟩) (11 - s ⟨5, by decide⟩) +
          E19N13H4H2H1.dVal (13 - s ⟨4, by decide⟩) (10 - s ⟨4, by decide⟩) +
          E19N13H4H2H1.dVal (13 - s ⟨3, by decide⟩) (9 - s ⟨3, by decide⟩) +
          E19N13H4H2H1.dVal (13 - s ⟨2, by decide⟩) (8 - s ⟨2, by decide⟩) := by
        have hsub : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨1, by decide⟩ G4 v = 1) ⊆
            (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨2, by decide⟩ G3 v = 1) ∪ (Tr2.filter fun v => ¬ ∃ e ∈ M2, v ∈ e) := fun v hv => by
          have heq := (Finset.mem_filter.mp hv).2
          rw [show usl c3 ⟨1, by decide⟩ G4 v = _ from husl_step c3 ⟨2, by decide⟩ (by decide) G3 M2 hG3_sub hM2G hM2U hM2d v] at heq
          split_ifs at heq with hm
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        change (Tr2.filter fun v => ¬ ∃ e ∈ M2, v ∈ e).card ≤ E19N13H4H2H1.dVal (13 - s ⟨2, by decide⟩) (8 - s ⟨2, by decide⟩) at hM2miss
        omega
      -- Step c = 1: cover ALL of Tm1 with d = 0!
      let Tm1 := (Finset.univ \ S ⟨1, by decide⟩).filter fun v => usl c3 ⟨1, by decide⟩ G4 v = 1
      have hTm1_le : Tm1.card ≤ E19N13H4H2H1.c0Val (13 - s ⟨1, by decide⟩) (8 - s ⟨1, by decide⟩) := by
        have h1 : Tm1.card ≤ (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨1, by decide⟩ G4 v = 1).card :=
          Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
        have h2 : Tm1.card ≤ 13 - s ⟨1, by decide⟩ := by
          have := Finset.card_le_card (Finset.filter_subset (fun v => usl c3 ⟨1, by decide⟩ G4 v = 1) (Finset.univ \ S ⟨1, by decide⟩))
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at this; exact this
        omega
      have hstep_17 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G4 hG4_sub (S ⟨1, by decide⟩) (hs_ge3 _)
        Tm1 Tm1 Finset.Subset.rfl (Finset.filter_subset _ _) (8 - s ⟨1, by decide⟩) (8 - s ⟨1, by decide⟩) hTm1_le
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter G4 hG4_sub ⟨1, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 1 + 0 - s ⟨1, by decide⟩ - 1; omega)
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter G4 hG4_sub ⟨1, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 1 + 0 - s ⟨1, by decide⟩ - 1; omega)
      obtain ⟨M1, hM1G, hM1U, hM1d, hM1cov, _⟩ := hstep_17
      -- Finish at c = 0!
      set G5 := G4 \ M1
      have husl5_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨0, by decide⟩ G5 v := fun v => by
        rw [show usl c3 ⟨0, by decide⟩ G5 v = _ from husl_step c3 ⟨1, by decide⟩ (by decide) G4 M1 hG4_sub hM1G hM1U hM1d v]; have h1 := husl4_ge1 v
        split_ifs with hm
        · by_cases heq : usl c3 ⟨1, by decide⟩ G4 v = 1
          · exact (hm.2 (hM1cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
          · omega
        · omega
      refine hfinish_c0 c3 hc3 hs0 hs_mono hinter M5 M4 M3 M2 M1 ⟨hM5G, hM5U, hM5d⟩ ⟨hM4G, hM4U, hM4d⟩ ⟨hM3G, hM3U, hM3d⟩ ⟨hM2G, hM2U, hM2d⟩ ⟨hM1G, hM1U, hM1d⟩
        ∅ (Finset.empty_subset _)
        (fun v hvS0 => by
          have h1 := husl5_ge1 v; dsimp only [usl, remF, G5, G4, G3, G2, G1] at h1
          rw [E19N13H4H2H1.rem_zero_eq] at h1; rw [if_neg (not_not.mpr hvS0)] at h1; simp; omega)
        (fun v hvU0 => by
          have h1 := husl5_ge1 v; dsimp only [usl, remF, G5, G4, G3, G2, G1] at h1
          rw [E19N13H4H2H1.rem_zero_eq] at h1; rw [if_pos (Finset.mem_sdiff.mp hvU0).2] at h1; omega)
        0 (fun _ _ => Nat.zero_le _) (by decide)




/-- Without a six-clique there cannot be a seven-clique. The critical-family
argument then yields exactly the six colors needed by the matching extension. -/
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro L minimum linear cover _ total _ high sizes hard support noClique
  apply extend_six_colors L minimum linear cover total high sizes hard support
  by_contra noSix
  obtain ⟨F, hsub, hcard, hpair⟩ :=
    seven_of_not_six L minimum linear cover total high sizes support noSix
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  have hs := Finset.erase_subset a F
  apply noClique
  refine ⟨F.erase a, hs.trans hsub, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem ha, hcard]
  · exact fun b hb c hc hne => hpair b (hs hb) c (hs hc) hne
