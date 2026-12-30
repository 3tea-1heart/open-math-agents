import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R1_H1_R1

/-!
# Balanced-split averaging inequality for bilinear forms

Represents `d = a + b` as a multiset indexed by `(Σ i, Fin (a i)) ⊕ (Σ i, Fin (b i))` of size
`2 * r`, averages `q (f + v) (g + w)` uniformly over all `r`-element subsets `S` of this index set,
and cancels `(2 * r).choose r > 0` to obtain the strict inequality.
-/

-- Step minc-integer-regular-minimum-permanent.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction minc-integer-regular-minimum-permanent.R2.H2.R1.H1.R1
-- Credit: @ordinarybob

open Finset

private lemma card_powersetCard_mem {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℕ) (hr : 0 < r) (k : α) :
    ((Finset.powersetCard r (Finset.univ : Finset α)).filter (fun S => k ∈ S)).card =
      (Fintype.card α - 1).choose (r - 1) := by
  have hbij : ((Finset.powersetCard r (Finset.univ : Finset α)).filter (fun S => k ∈ S)).card =
      (Finset.powersetCard (r - 1) ((Finset.univ : Finset α).erase k)).card := by
    refine Finset.card_bij (fun S _ => S.erase k) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase k (Finset.subset_univ S), ?_⟩
      have hc := Finset.card_erase_add_one hS.2
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hkT : k ∉ T := fun hk => (Finset.mem_erase.mp (hT.1 hk)).1 rfl
      refine ⟨insert k T, ?_, Finset.erase_insert hkT⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert_self, and_true]
      rw [Finset.card_insert_of_notMem hkT, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ]

private lemma card_powersetCard_notMem {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℕ) (k : α) :
    ((Finset.powersetCard r (Finset.univ : Finset α)).filter (fun S => k ∉ S)).card =
      (Fintype.card α - 1).choose r := by
  have heq : (Finset.powersetCard r (Finset.univ : Finset α)).filter (fun S => k ∉ S) =
      Finset.powersetCard r ((Finset.univ : Finset α).erase k) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.subset_erase, and_comm]
  rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ]

private lemma card_powersetCard_mem_notMem_le {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℕ) (hr : 0 < r) (k l : α) :
    ((Finset.powersetCard r (Finset.univ : Finset α)).filter (fun S => k ∈ S ∧ l ∉ S)).card ≤
      (Fintype.card α - 2).choose (r - 1) := by
  by_cases hkl : k = l
  · subst hkl
    have hemp : (Finset.powersetCard r (Finset.univ : Finset α)).filter
        (fun S => k ∈ S ∧ k ∉ S) = ∅ := by
      ext S
      simp
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · have hbij :
        ((Finset.powersetCard r (Finset.univ : Finset α)).filter (fun S => k ∈ S ∧ l ∉ S)).card =
        (Finset.powersetCard (r - 1) (((Finset.univ : Finset α).erase k).erase l)).card := by
      refine Finset.card_bij (fun S _ => S.erase k) ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
        rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          have hx' := Finset.mem_erase.mp hx
          have hxl : x ≠ l := fun h => hS.2.2 (h ▸ hx'.2)
          exact Finset.mem_erase.mpr ⟨hxl, Finset.mem_erase.mpr ⟨hx'.1, Finset.mem_univ x⟩⟩
        · have hc := Finset.card_erase_add_one hS.2.1
          omega
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, heq]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have hkT : k ∉ T := fun hk => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 hk)).2).1 rfl
        have hlT : l ∉ T := fun hl => (Finset.mem_erase.mp (hT.1 hl)).1 rfl
        refine ⟨insert k T, ?_, Finset.erase_insert hkT⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_insert_self, Finset.mem_insert, not_or, true_and]
        refine ⟨?_, Ne.symm hkl, hlT⟩
        rw [Finset.card_insert_of_notMem hkT, hT.2]
        omega
    rw [hbij, Finset.card_powersetCard]
    have hl_mem : l ∈ (Finset.univ : Finset α).erase k :=
      Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩
    rw [Finset.card_erase_of_mem hl_mem, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Nat.sub_sub]

private lemma mul_choose_succ (m k : ℕ) :
    (m + 1) * m.choose k = (m + 1).choose (k + 1) * (k + 1) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (show 1 < k + 2 by omega)]
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have hc1 : (m + 1).choose (k + 1) = m.choose k + m.choose (k + 1) := Nat.choose_succ_succ m k
      have hc2 : (m + 2).choose (k + 2) = (m + 1).choose (k + 1) + (m + 1).choose (k + 2) :=
        Nat.choose_succ_succ (m + 1) (k + 1)
      nlinarith

private lemma choose_identities (r : ℕ) (hr : 0 < r) :
    (2 * r - 1).choose r = (2 * r - 1).choose (r - 1) ∧
    2 * (2 * r - 1).choose (r - 1) = (2 * r).choose r ∧
    2 * (2 * r - 1) * (2 * r - 2).choose (r - 1) = r * (2 * r).choose r := by
  cases r with
  | zero => omega
  | succ r' =>
    have h1 : 2 * (r' + 1) - 1 = 2 * r' + 1 := by omega
    have h2 : 2 * (r' + 1) - 2 = 2 * r' := by omega
    have h3 : 2 * (r' + 1) = (2 * r' + 1) + 1 := by omega
    have hsymm : (2 * r' + 1).choose (r' + 1) = (2 * r' + 1).choose r' := by
      have h := Nat.choose_symm (show r' + 1 ≤ 2 * r' + 1 by omega)
      have heq : 2 * r' + 1 - (r' + 1) = r' := by omega
      rw [heq] at h
      exact h.symm
    have htwo : 2 * (2 * r' + 1).choose r' = (2 * (r' + 1)).choose (r' + 1) := by
      rw [h3, Nat.choose_succ_succ, hsymm]
      omega
    have hpair : 2 * (2 * r' + 1) * (2 * r').choose r' = (r' + 1) * (2 * (r' + 1)).choose (r' + 1) := by
      have hstep := mul_choose_succ (2 * r') r'
      calc 2 * (2 * r' + 1) * (2 * r').choose r'
          = 2 * ((2 * r' + 1) * (2 * r').choose r') := by ring
        _ = 2 * ((2 * r' + 1).choose (r' + 1) * (r' + 1)) := by rw [hstep]
        _ = (r' + 1) * (2 * (2 * r' + 1).choose r') := by rw [hsymm]; ring
        _ = (r' + 1) * (2 * (r' + 1)).choose (r' + 1) := by rw [htwo]
    rw [h1, h2, Nat.add_sub_cancel]
    exact ⟨hsymm, htwo, hpair⟩

theorem OMA.solution : OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R1_H1_R1.H1 := by
  intro n r C f g a b P hr ha hb q d hle hlt
  let IA := Σ i : Fin n, Fin (a i)
  let IB := Σ i : Fin n, Fin (b i)
  let I := IA ⊕ IB
  let lbl : I → Fin n := fun x => match x with | Sum.inl p => p.1 | Sum.inr p => p.1
  have hcardIA : Fintype.card IA = r := by
    simp only [IA, Fintype.card_sigma, Fintype.card_fin]
    exact ha
  have hcardIB : Fintype.card IB = r := by
    simp only [IB, Fintype.card_sigma, Fintype.card_fin]
    exact hb
  have hcardI : Fintype.card I = 2 * r := by
    simp only [I, Fintype.card_sum, hcardIA, hcardIB]
    omega
  let Ω : Finset (Finset I) := Finset.powersetCard r (Finset.univ : Finset I)
  have hΩ_card : Ω.card = (2 * r).choose r := by
    simp only [Ω, Finset.card_powersetCard, Finset.card_univ, hcardI]
  let S₀ : Finset I := Finset.univ.map Function.Embedding.inl
  have hS₀_card : S₀.card = r := by
    simp only [S₀, Finset.card_map, Finset.card_univ, hcardIA]
  have hS₀_mem : S₀ ∈ Ω := by
    simp only [Ω, Finset.mem_powersetCard, Finset.subset_univ, true_and, hS₀_card]
  have hlbl_S₀ : ∀ i : Fin n, (S₀.filter (fun k => lbl k = i)).card = a i := by
    intro i
    have hbij : (Finset.univ : Finset (Fin (a i))).card = (S₀.filter (fun k => lbl k = i)).card := by
      refine Finset.card_bij (fun x _ => (Sum.inl ⟨i, x⟩ : I)) ?_ ?_ ?_
      · intro x _
        simp only [Finset.mem_filter, S₀, Finset.mem_map, Finset.mem_univ, true_and, lbl]
        exact ⟨⟨⟨i, x⟩, rfl⟩, trivial⟩
      · intro x₁ _ x₂ _ h
        injection h with h'
        exact eq_of_heq (Sigma.mk.inj h').2
      · intro k hk
        simp only [Finset.mem_filter, S₀, Finset.mem_map, Finset.mem_univ, true_and] at hk
        rcases hk with ⟨⟨⟨j, x⟩, rfl⟩, hji⟩
        dsimp only [lbl] at hji
        subst hji
        exact ⟨x, Finset.mem_univ x, rfl⟩
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  have hlbl_S₀_compl : ∀ i : Fin n, ((Finset.univ \ S₀).filter (fun k => lbl k = i)).card = b i := by
    intro i
    have hbij : (Finset.univ : Finset (Fin (b i))).card =
        ((Finset.univ \ S₀).filter (fun k => lbl k = i)).card := by
      refine Finset.card_bij (fun x _ => (Sum.inr ⟨i, x⟩ : I)) ?_ ?_ ?_
      · intro x _
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          S₀, Finset.mem_map, lbl]
        refine ⟨?_, trivial⟩
        rintro ⟨_, hp⟩
        cases hp
      · intro x₁ _ x₂ _ h
        injection h with h'
        exact eq_of_heq (Sigma.mk.inj h').2
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          S₀, Finset.mem_map] at hk
        cases k with
        | inl p => exact absurd ⟨p, rfl⟩ hk.1
        | inr p =>
          rcases p with ⟨j, x⟩
          dsimp only [lbl] at hk
          rcases hk with ⟨_, rfl⟩
          exact ⟨x, Finset.mem_univ x, rfl⟩
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  have hlbl_all : ∀ i : Fin n, ((Finset.univ : Finset I).filter (fun k => lbl k = i)).card = d i := by
    intro i
    have hdisj : Disjoint (S₀.filter (fun k => lbl k = i))
        ((Finset.univ \ S₀).filter (fun k => lbl k = i)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := (Finset.mem_filter.mp hk1).1
      have h2 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hk2).1).2
      exact h2 h1
    have hunion : S₀.filter (fun k => lbl k = i) ∪ (Finset.univ \ S₀).filter (fun k => lbl k = i) =
        (Finset.univ : Finset I).filter (fun k => lbl k = i) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hlbl_S₀ i, hlbl_S₀_compl i]
    rfl
  let v : Finset I → Fin n → ℕ := fun S i => (S.filter (fun k => lbl k = i)).card
  let w : Finset I → Fin n → ℕ := fun S i => ((Finset.univ \ S).filter (fun k => lbl k = i)).card
  have hv_sum : ∀ S ∈ Ω, (∑ i : Fin n, v S i) = r := by
    intro S hS
    have hc : S.card = r := (Finset.mem_powersetCard.mp hS).2
    rw [← hc]
    exact (Finset.card_eq_sum_card_fiberwise (f := lbl) (s := S) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hw_sum : ∀ S ∈ Ω, (∑ i : Fin n, w S i) = r := by
    intro S hS
    have hc : S.card = r := (Finset.mem_powersetCard.mp hS).2
    have hcompl : (Finset.univ \ S).card = r := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardI, hc]
      omega
    rw [← hcompl]
    exact (Finset.card_eq_sum_card_fiberwise (f := lbl) (s := Finset.univ \ S) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hvw_add : ∀ S : Finset I, v S + w S = d := by
    intro S
    funext i
    change (S.filter (fun k => lbl k = i)).card +
      ((Finset.univ \ S).filter (fun k => lbl k = i)).card = d i
    have hdisj : Disjoint (S.filter (fun k => lbl k = i))
        ((Finset.univ \ S).filter (fun k => lbl k = i)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hk2).1).2 (Finset.mem_filter.mp hk1).1
    have hunion : S.filter (fun k => lbl k = i) ∪ (Finset.univ \ S).filter (fun k => lbl k = i) =
        (Finset.univ : Finset I).filter (fun k => lbl k = i) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hlbl_all i]
  have hvS₀ : v S₀ = a := funext hlbl_S₀
  have hwS₀ : w S₀ = b := funext hlbl_S₀_compl
  have hstrict_sum : Ω.card * P < ∑ S ∈ Ω, q (f + v S) (g + w S) := by
    have h1 : Ω.card * P = ∑ _S ∈ Ω, P := by simp
    rw [h1]
    refine Finset.sum_lt_sum ?_ ⟨S₀, hS₀_mem, ?_⟩
    · intro S hS
      exact hle (v S) (w S) (hv_sum S hS) (hw_sum S hS) (hvw_add S)
    · rw [hvS₀, hwS₀]
      exact hlt
  have hq_expand : ∀ S : Finset I,
      q (f + v S) (g + w S) = q f g + q f (w S) + q (v S) g + q (v S) (w S) := by
    intro S
    simp only [q, Pi.add_apply]
    have hterm : ∀ i : Fin n,
        (f i + v S i) * (∑ j : Fin n, (g j + w S j) * C i j) =
        f i * (∑ j : Fin n, g j * C i j) + f i * (∑ j : Fin n, w S j * C i j) +
        v S i * (∑ j : Fin n, g j * C i j) + v S i * (∑ j : Fin n, w S j * C i j) := by
      intro i
      have hinner : ∑ j : Fin n, (g j + w S j) * C i j =
          (∑ j : Fin n, g j * C i j) + (∑ j : Fin n, w S j * C i j) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hinner]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
  have hsum_v : ∀ i : Fin n, ∑ S ∈ Ω, v S i = d i * (2 * r - 1).choose (r - 1) := by
    intro i
    have hstep : ∀ S : Finset I,
        v S i = ∑ k ∈ (Finset.univ : Finset I).filter (fun k => lbl k = i),
          if k ∈ S then 1 else 0 := by
      intro S
      simp only [v, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext k
      simp [and_comm]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ (Finset.univ : Finset I).filter (fun k => lbl k = i),
        ∑ S ∈ Ω, (if k ∈ S then 1 else 0) = (2 * r - 1).choose (r - 1) := by
      intro k _
      rw [Finset.sum_boole, Nat.cast_id]
      simpa only [Ω, hcardI] using card_powersetCard_mem r hr k
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hlbl_all i, smul_eq_mul]
  have hsum_w : ∀ j : Fin n, ∑ S ∈ Ω, w S j = d j * (2 * r - 1).choose r := by
    intro j
    have hstep : ∀ S : Finset I,
        w S j = ∑ l ∈ (Finset.univ : Finset I).filter (fun l => lbl l = j),
          if l ∉ S then 1 else 0 := by
      intro S
      simp only [w, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext l
      simp [and_comm]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hinner : ∀ l ∈ (Finset.univ : Finset I).filter (fun l => lbl l = j),
        ∑ S ∈ Ω, (if l ∉ S then 1 else 0) = (2 * r - 1).choose r := by
      intro l _
      rw [Finset.sum_boole, Nat.cast_id]
      simpa only [Ω, hcardI] using card_powersetCard_notMem r l
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hlbl_all j, smul_eq_mul]
  have hsum_vw : ∀ i j : Fin n,
      ∑ S ∈ Ω, v S i * w S j ≤ d i * d j * (2 * r - 2).choose (r - 1) := by
    intro i j
    have hstep : ∀ S : Finset I,
        v S i * w S j =
        ∑ k ∈ (Finset.univ : Finset I).filter (fun k => lbl k = i),
          ∑ l ∈ (Finset.univ : Finset I).filter (fun l => lbl l = j),
            if k ∈ S ∧ l ∉ S then 1 else 0 := by
      intro S
      have hv1 : v S i = ∑ k ∈ (Finset.univ : Finset I).filter (fun k => lbl k = i),
          if k ∈ S then 1 else 0 := by
        simp only [v, Finset.sum_boole, Nat.cast_id]; congr 1; ext k; simp [and_comm]
      have hw1 : w S j = ∑ l ∈ (Finset.univ : Finset I).filter (fun l => lbl l = j),
          if l ∉ S then 1 else 0 := by
        simp only [w, Finset.sum_boole, Nat.cast_id]; congr 1; ext l; simp [and_comm]
      rw [hv1, hw1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hk : k ∈ S <;> by_cases hl : l ∉ S <;> simp [hk, hl]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hswap : ∀ k ∈ (Finset.univ : Finset I).filter (fun k => lbl k = i),
        ∑ S ∈ Ω, ∑ l ∈ (Finset.univ : Finset I).filter (fun l => lbl l = j),
          (if k ∈ S ∧ l ∉ S then 1 else 0) =
        ∑ l ∈ (Finset.univ : Finset I).filter (fun l => lbl l = j),
          ∑ S ∈ Ω, (if k ∈ S ∧ l ∉ S then 1 else 0) :=
      fun k _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hswap]
    calc ∑ k ∈ (Finset.univ : Finset I).filter (fun k => lbl k = i),
          ∑ l ∈ (Finset.univ : Finset I).filter (fun l => lbl l = j),
            ∑ S ∈ Ω, (if k ∈ S ∧ l ∉ S then 1 else 0)
        ≤ ∑ _k ∈ (Finset.univ : Finset I).filter (fun k => lbl k = i),
          ∑ _l ∈ (Finset.univ : Finset I).filter (fun l => lbl l = j),
            (2 * r - 2).choose (r - 1) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          simpa only [Ω, hcardI] using card_powersetCard_mem_notMem_le r hr k l
      _ = d i * d j * (2 * r - 2).choose (r - 1) := by
          simp only [Finset.sum_const, hlbl_all, smul_eq_mul]
          ring
  obtain ⟨hch_symm, hch_two, hch_pair⟩ := choose_identities r hr
  have hsum_qfg : ∑ _S ∈ Ω, q f g = (2 * r).choose r * q f g := by
    rw [Finset.sum_const, hΩ_card, smul_eq_mul]
  have hsum_qfw : ∑ S ∈ Ω, q f (w S) = (2 * r - 1).choose (r - 1) * q f d := by
    simp only [q]
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin n,
        ∑ S ∈ Ω, f i * ∑ j : Fin n, w S j * C i j =
        (2 * r - 1).choose (r - 1) * (f i * ∑ j : Fin n, d j * C i j) := by
      intro i
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h2 : ∀ j : Fin n,
          ∑ S ∈ Ω, w S j * C i j = (2 * r - 1).choose (r - 1) * (d j * C i j) := by
        intro j
        rw [← Finset.sum_mul, hsum_w j, hch_symm]
        ring
      simp_rw [h2, ← Finset.mul_sum]
      ring
    simp_rw [h1, ← Finset.mul_sum]
  have hsum_qvg : ∑ S ∈ Ω, q (v S) g = (2 * r - 1).choose (r - 1) * q d g := by
    simp only [q]
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin n,
        ∑ S ∈ Ω, v S i * ∑ j : Fin n, g j * C i j =
        (2 * r - 1).choose (r - 1) * (d i * ∑ j : Fin n, g j * C i j) := by
      intro i
      rw [← Finset.sum_mul, hsum_v i]
      ring
    simp_rw [h1, ← Finset.mul_sum]
  have hsum_qvw : ∑ S ∈ Ω, q (v S) (w S) ≤ (2 * r - 2).choose (r - 1) * q d d := by
    simp only [q]
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin n,
        ∑ S ∈ Ω, v S i * ∑ j : Fin n, w S j * C i j ≤
        (2 * r - 2).choose (r - 1) * (d i * ∑ j : Fin n, d j * C i j) := by
      intro i
      have hexp : ∀ S : Finset I,
          v S i * ∑ j : Fin n, w S j * C i j = ∑ j : Fin n, (v S i * w S j) * C i j := by
        intro S
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      calc ∑ j : Fin n, ∑ S ∈ Ω, (v S i * w S j) * C i j
          = ∑ j : Fin n, (∑ S ∈ Ω, v S i * w S j) * C i j := by
            refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ j : Fin n, (d i * d j * (2 * r - 2).choose (r - 1)) * C i j := by
            refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right (C i j) (hsum_vw i j)
        _ = (2 * r - 2).choose (r - 1) * (d i * ∑ j : Fin n, d j * C i j) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
    calc ∑ i : Fin n, ∑ S ∈ Ω, v S i * ∑ j : Fin n, w S j * C i j
        ≤ ∑ i : Fin n, (2 * r - 2).choose (r - 1) * (d i * ∑ j : Fin n, d j * C i j) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = (2 * r - 2).choose (r - 1) * ∑ i : Fin n, d i * ∑ j : Fin n, d j * C i j := by
          rw [← Finset.mul_sum]
  have htotal :
      (2 * r).choose r * P <
      (2 * r).choose r * q f g +
      (2 * r - 1).choose (r - 1) * q f d +
      (2 * r - 1).choose (r - 1) * q d g +
      (2 * r - 2).choose (r - 1) * q d d := by
    rw [hΩ_card] at hstrict_sum
    simp_rw [hq_expand, Finset.sum_add_distrib] at hstrict_sum
    rw [hsum_qfg, hsum_qfw, hsum_qvg] at hstrict_sum
    omega
  have hmul_pos : 0 < 2 * (2 * r - 1) := by omega
  have hscaled := Nat.mul_lt_mul_of_pos_left htotal hmul_pos
  have hlhs : 2 * (2 * r - 1) * ((2 * r).choose r * P) =
      (2 * r).choose r * ((2 * r - 1) * (2 * P)) := by ring
  have hrhs :
      2 * (2 * r - 1) *
        ((2 * r).choose r * q f g +
         (2 * r - 1).choose (r - 1) * q f d +
         (2 * r - 1).choose (r - 1) * q d g +
         (2 * r - 2).choose (r - 1) * q d d) =
      (2 * r).choose r * ((2 * r - 1) * (2 * q f g + q f d + q d g) + r * q d d) := by
    calc 2 * (2 * r - 1) *
          ((2 * r).choose r * q f g +
           (2 * r - 1).choose (r - 1) * q f d +
           (2 * r - 1).choose (r - 1) * q d g +
           (2 * r - 2).choose (r - 1) * q d d)
        = (2 * r).choose r * ((2 * r - 1) * (2 * q f g)) +
          (2 * (2 * r - 1).choose (r - 1)) * ((2 * r - 1) * q f d) +
          (2 * (2 * r - 1).choose (r - 1)) * ((2 * r - 1) * q d g) +
          (2 * (2 * r - 1) * (2 * r - 2).choose (r - 1)) * q d d := by ring
      _ = (2 * r).choose r * ((2 * r - 1) * (2 * q f g)) +
          (2 * r).choose r * ((2 * r - 1) * q f d) +
          (2 * r).choose r * ((2 * r - 1) * q d g) +
          (r * (2 * r).choose r) * q d d := by rw [hch_two, hch_pair]
      _ = (2 * r).choose r * ((2 * r - 1) * (2 * q f g + q f d + q d g) + r * q d d) := by ring
  rw [hlhs, hrhs] at hscaled
  exact Nat.lt_of_mul_lt_mul_left hscaled
