import OMAStatements.S_mo_71022_c2

namespace OMA.P_mo_71022_c2

open Finset OMA.S_mo_71022_c2

open MvPowerSeries in
theorem prodX {α : Type} [DecidableEq α] (S : Finset α) :
   (∏ i ∈ S, (X i : MvPowerSeries α ℚ)) = monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, X_def, monomial_mul_monomial, one_mul]

def wds {α : Type} [DecidableEq α] (M : Multiset α) : Finset (List α) := M.lists.toFinset

theorem mem_wds {α : Type} [DecidableEq α] {M : Multiset α} {w : List α} :
    w ∈ wds M ↔ (w : Multiset α) = M := by
  rw [wds, Multiset.mem_toFinset, Multiset.mem_lists_iff, eq_comm]; rfl

theorem words_step {α : Type} [DecidableEq α] (M : Multiset α) (h : M ≠ 0) :
    (wds M).card = ∑ a ∈ M.toFinset, (wds (M.erase a)).card := by
  have : wds M = M.toFinset.biUnion (fun a => (wds (M.erase a)).image (List.cons a)) := by
    ext w
    simp only [mem_wds, mem_biUnion, mem_image, Multiset.mem_toFinset]
    constructor
    · rintro rfl
      cases w with
      | nil => simp at h
      | cons a l => exact ⟨a, by simp, l, by simp, rfl⟩
    · rintro ⟨a, ha, l, hl, rfl⟩
      rw [← Multiset.cons_coe, hl, Multiset.cons_erase ha]
  rw [this, card_biUnion]
  · exact sum_congr rfl fun a _ => card_image_of_injective _ (List.cons_injective)
  · intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    intro w h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨l, _, rfl⟩ := h1
    obtain ⟨l', _, h⟩ := h2
    simp at h
    exact hab h.1.symm

theorem words_card {α : Type} [DecidableEq α] (s : Finset α) : ∀ (n : ℕ) (M : Multiset α), M.card = n → M.toFinset ⊆ s →
    (∏ i ∈ s, (M.count i).factorial) * (wds M).card = M.card.factorial := by
  intro n
  induction n with
  | zero =>
    intro M h _
    rw [Multiset.card_eq_zero] at h
    subst h
    have : wds (0 : Multiset α) = {[]} := by ext w; simp [mem_wds]
    simp [this]
  | succ n ih =>
    intro M h hs
    have h0 : M ≠ 0 := by rintro rfl; simp at h
    rw [words_step M h0, mul_sum]
    have key : ∀ a ∈ M.toFinset, (∏ i ∈ s, (M.count i).factorial) * (wds (M.erase a)).card = M.count a * n.factorial := by
      intro a ha
      have ha' := Multiset.mem_toFinset.1 ha
      have hc : (M.erase a).card = n := by rw [Multiset.card_erase_of_mem ha', h]; rfl
      have := ih (M.erase a) hc ((Multiset.toFinset_subset.2 (Multiset.erase_subset a M)).trans hs)
      rw [hc] at this
      rw [← this, ← mul_assoc]
      congr 1
      rw [← mul_prod_erase s _ (hs ha), ← mul_prod_erase s _ (hs ha), ← mul_assoc]
      congr 1
      · rw [Multiset.count_erase_self, Nat.mul_factorial_pred (Multiset.count_pos.2 ha').ne']
      · exact prod_congr rfl fun i hi => by rw [Multiset.count_erase_of_ne (ne_of_mem_erase hi)]
    rw [sum_congr rfl key, ← sum_mul, Multiset.toFinset_sum_count_eq, h, Nat.factorial_succ]

/-- uniqueness/existence of the first block -/
theorem first_block {α : Type} (w : List α) (hw : w ≠ []) :
    ∃! p : List α × List α, p.1 ≠ [] ∧ w = p.1 ++ p.2 ∧ List.Disjoint p.1 p.2 ∧ Entangled p.1 := by
  classical
  have hex : ∃ n, ∃ u v : List α, u.length = n ∧ u ≠ [] ∧ w = u ++ v ∧ List.Disjoint u v :=
    ⟨_, w, [], rfl, hw, by simp, by simp⟩
  obtain ⟨u, v, hl, hu, hwu, hd⟩ := Nat.find_spec hex
  have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  have aux : ∀ u v u' v' : List α, u ≠ [] → u ++ v = u' ++ v' → List.Disjoint u v → Entangled u' →
      u'.length ≤ u.length := by
    intro u v u' v' hu h hd he
    by_contra hlt
    push Not at hlt
    obtain ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ := List.append_eq_append_iff.1 h
    · refine he ⟨u, z, hu, ?_, rfl, fun x h1 h2 => hd h1 (by simp [h2])⟩
      rintro rfl; simp at hlt
    · simp at hlt
  have hent : Entangled u := by
    rintro ⟨a, b, ha, hb, rfl, hab⟩
    refine hmin a.length ?_ ⟨a, b ++ v, rfl, ha, by simp [hwu], ?_⟩
    · rw [← hl]; have := List.length_pos_iff.2 hb; simp; omega
    · intro x h1 h2
      rcases List.mem_append.1 h2 with h2 | h2
      · exact hab h1 h2
      · exact hd (by simp [h1]) h2
  refine ⟨(u, v), ⟨hu, hwu, hd, hent⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨h1, h2, h3, h4⟩
  simp only at h1 h2 h3 h4
  have e : u ++ v = u' ++ v' := hwu.symm.trans h2
  have := List.append_inj e (le_antisymm (aux _ _ _ _ h1 e.symm h3 hent) (aux _ _ _ _ hu e hd h4))
  rw [this.1, this.2]

noncomputable def eds {α : Type} [DecidableEq α] (M : Multiset α) : Finset (List α) := by
  classical exact (wds M).filter Entangled

theorem mem_eds {α : Type} [DecidableEq α] {M : Multiset α} {w : List α} :
    w ∈ eds M ↔ (w : Multiset α) = M ∧ Entangled w := by
  simp [eds, mem_wds]

theorem num_eq {α : Type} [DecidableEq α] (M : Multiset α) : numEntangled M = (eds M).card := by
  rw [numEntangled, ← Set.ncard_coe_finset]
  congr 1; ext w; simp [mem_eds]

theorem rec_words {α : Type} [DecidableEq α] (M : Multiset α) (S : Finset α) (hS : S ⊆ M.toFinset)
    (hne : S.Nonempty) :
    (wds (M.filter (· ∈ S))).card = ∑ B ∈ S.powerset.erase ∅,
      (eds (M.filter (· ∈ B))).card * (wds (M.filter (· ∈ S \ B))).card := by
  have key : wds (M.filter (· ∈ S)) = (S.powerset.erase ∅).biUnion (fun B =>
      (eds (M.filter (· ∈ B)) ×ˢ wds (M.filter (· ∈ S \ B))).image (fun p => p.1 ++ p.2)) := by
    ext w
    simp only [mem_biUnion, mem_image, mem_product, mem_wds, mem_eds, Prod.exists, mem_erase,
      mem_powerset]
    constructor
    · intro h
      have hw : w ≠ [] := by
        rintro rfl
        obtain ⟨a, ha⟩ := hne
        have : a ∈ M.filter (· ∈ S) := Multiset.mem_filter.2 ⟨Multiset.mem_toFinset.1 (hS ha), ha⟩
        rw [← h] at this; simp at this
      obtain ⟨⟨u, v⟩, ⟨h1, h2, h3, h4⟩, -⟩ := first_block w hw
      simp only at h1 h2 h3 h4
      subst h2
      have hc : ∀ x, u.count x + v.count x = if x ∈ S then M.count x else 0 := by
        intro x
        have := congrArg (Multiset.count x) h
        rw [Multiset.count_filter] at this
        simpa using this
      have hsub : ∀ x, x ∈ u → x ∈ S := by
        intro x hx
        by_contra hxS
        have := hc x
        rw [if_neg hxS] at this
        have := List.count_pos_iff.2 hx
        omega
      refine ⟨u.toFinset, ⟨by simpa using h1, fun x hx => hsub x (by simpa using hx)⟩, u, v, ⟨⟨?_, h4⟩, ?_⟩, rfl⟩
      · ext x
        rw [Multiset.count_filter, Multiset.coe_count]
        have := hc x
        by_cases hx : x ∈ u
        · have h0 : v.count x = 0 := List.count_eq_zero.2 (h3 hx)
          rw [if_pos (hsub x hx)] at this
          simp [hx]; omega
        · simp [hx, List.count_eq_zero.2 hx]
      · ext x
        rw [Multiset.count_filter, Multiset.coe_count]
        have := hc x
        by_cases hx : x ∈ u
        · have h0 : v.count x = 0 := List.count_eq_zero.2 (h3 hx)
          simp [hx, h0]
        · have h0 : u.count x = 0 := List.count_eq_zero.2 hx
          simp only [mem_sdiff, List.mem_toFinset, hx, not_false_eq_true, and_true]
          omega
    · rintro ⟨B, ⟨hB, hBS⟩, u, v, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      rw [← Multiset.coe_add, h1, h3]
      ext x
      simp only [Multiset.count_add, Multiset.count_filter, mem_sdiff]
      by_cases hx : x ∈ B
      · simp [hx, hBS hx]
      · simp [hx]
  have dis : ∀ (B : Finset α) (u v : List α), (u : Multiset α) = M.filter (· ∈ B) → (v : Multiset α) = M.filter (· ∈ S \ B) →
      List.Disjoint u v := by
    intro B u v h1 h2 x hx hy
    have a1 : x ∈ (u : Multiset α) := hx
    have a2 : x ∈ (v : Multiset α) := hy
    rw [h1, Multiset.mem_filter] at a1
    rw [h2, Multiset.mem_filter, mem_sdiff] at a2
    exact a2.2.2 a1.2
  have ne : ∀ (B : Finset α) (u : List α), B ≠ ∅ → B ⊆ S → (u : Multiset α) = M.filter (· ∈ B) → u ≠ [] ∧ u.toFinset = B := by
    intro B u hB hBS h1
    have : u.toFinset = B := by
      ext x
      rw [List.mem_toFinset, ← Multiset.mem_coe, h1, Multiset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Multiset.mem_toFinset.1 (hS (hBS h)), h⟩⟩
    refine ⟨?_, this⟩
    rintro rfl
    exact hB (by simpa using this.symm)
  have uniq : ∀ (B : Finset α) (u v : List α) (B' : Finset α) (u' v' : List α), B ≠ ∅ → B ⊆ S → B' ≠ ∅ → B' ⊆ S →
      (u : Multiset α) = M.filter (· ∈ B) → (v : Multiset α) = M.filter (· ∈ S \ B) →
      (u' : Multiset α) = M.filter (· ∈ B') → (v' : Multiset α) = M.filter (· ∈ S \ B') →
      Entangled u → Entangled u' → u ++ v = u' ++ v' → u = u' ∧ v = v' := by
    intro B u v B' u' v' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 h
    have hu := (ne B u a1 a2 a5).1
    have := (first_block (u ++ v) (by simp [hu])).unique (y₁ := (u, v)) (y₂ := (u', v'))
      ⟨hu, rfl, dis B u v a5 a6, a9⟩ ⟨(ne B' u' a3 a4 a7).1, h, dis B' u' v' a7 a8, a10⟩
    simpa using this
  rw [key, card_biUnion]
  · refine sum_congr rfl fun B hB => ?_
    rw [mem_erase, mem_powerset] at hB
    rw [card_image_of_injOn, card_product]
    rintro ⟨u, v⟩ h1 ⟨u', v'⟩ h2 h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_eds, mem_wds] at h1 h2 h
    have := uniq B u v B u' v' hB.1 hB.2 hB.1 hB.2 h1.1.1 h1.2 h2.1.1 h2.2 h1.1.2 h2.1.2 h
    rw [this.1, this.2]
  · intro B hB B' hB' hBB
    rw [mem_coe, mem_erase, mem_powerset] at hB hB'
    rw [Function.onFun, disjoint_left]
    intro w h1 h2
    simp only [mem_image, mem_product, mem_eds, mem_wds, Prod.exists] at h1 h2
    obtain ⟨u, v, ⟨⟨b1, b2⟩, b3⟩, rfl⟩ := h1
    obtain ⟨u', v', ⟨⟨c1, c2⟩, c3⟩, h⟩ := h2
    have := uniq B u v B' u' v' hB.1 hB.2 hB'.1 hB'.2 b1 b3 c1 c3 b2 c2 h.symm
    apply hBB
    rw [← (ne B u hB.1 hB.2 b1).2, ← (ne B' u' hB'.1 hB'.2 c1).2, this.1]

open MvPowerSeries

noncomputable def ind {α : Type} (S : Finset α) : α →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

theorem ind_apply {α : Type} [DecidableEq α] (S : Finset α) (x : α) :
    ind S x = if x ∈ S then 1 else 0 := by
  simp [ind, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem ind_inj {α : Type} [DecidableEq α] {S T : Finset α} (h : ind S = ind T) : S = T := by
  ext x
  have := DFunLike.congr_fun h x
  rw [ind_apply, ind_apply] at this
  by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> simp_all

theorem ind_empty {α : Type} : ind (∅ : Finset α) = 0 := by simp [ind]

theorem ws_eq {α : Type} [DecidableEq α] (M : Multiset α) :
    wordSeries M = ∑ S ∈ M.toFinset.powerset,
      monomial (ind S) (Nat.multinomial S (fun i => M.count i) : ℚ) := by
  refine sum_congr rfl fun S _ => ?_
  rw [prodX, ← LinearMap.map_smul, smul_eq_mul, mul_one, ind]

theorem coeff_ws {α : Type} [DecidableEq α] (M : Multiset α) (S : Finset α) (hS : S ⊆ M.toFinset) :
    coeff (ind S) (wordSeries M) = (Nat.multinomial S (fun i => M.count i) : ℚ) := by
  rw [ws_eq, map_sum, sum_eq_single S]
  · rw [coeff_monomial, if_pos rfl]
  · intro B _ hB
    rw [coeff_monomial, if_neg fun h => hB (ind_inj h).symm]
  · intro h; exact absurd (mem_powerset.2 hS) h

theorem conv {α : Type} [DecidableEq α] (F G : MvPowerSeries α ℚ) (S : Finset α) :
    coeff (ind S) (F * G) = ∑ B ∈ S.powerset, coeff (ind B) F * coeff (ind (S \ B)) G := by
  rw [coeff_mul]
  symm
  refine sum_bij (fun B _ => (ind B, ind (S \ B))) ?_ ?_ ?_ ?_
  · intro B hB
    rw [mem_powerset] at hB
    rw [HasAntidiagonal.mem_antidiagonal]
    ext x
    have := @hB x
    simp only [Finsupp.add_apply, ind_apply, mem_sdiff]
    by_cases h1 : x ∈ B <;> by_cases h2 : x ∈ S <;> simp_all
  · intro B _ B' _ h
    exact ind_inj (Prod.ext_iff.1 h).1
  · rintro ⟨a, b⟩ h
    rw [HasAntidiagonal.mem_antidiagonal] at h
    have hx : ∀ x, a x + b x = if x ∈ S then 1 else 0 := by
      intro x; rw [← ind_apply, ← h]; rfl
    refine ⟨S.filter (fun x => a x = 1), by simp, ?_⟩
    refine Prod.ext ?_ ?_ <;> ext x <;> have := hx x <;> simp only [ind_apply, mem_sdiff, mem_filter] <;>
      by_cases h2 : x ∈ S <;> simp only [h2, if_true, if_false, true_and, false_and] at this ⊢ <;>
      (try split_ifs) <;> omega
  · intro B _; rfl

theorem ws_const {α : Type} [DecidableEq α] (M : Multiset α) : constantCoeff (wordSeries M) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← ind_empty, coeff_ws M ∅ (by simp)]; simp

theorem inv_rec {α : Type} [DecidableEq α] (M : Multiset α) (S : Finset α) (hS : S ⊆ M.toFinset) :
    ∑ B ∈ S.powerset, coeff (ind B) (wordSeries M)⁻¹ *
      (Nat.multinomial (S \ B) (fun i => M.count i) : ℚ) = if S = ∅ then 1 else 0 := by
  have h : (wordSeries M)⁻¹ * wordSeries M = 1 :=
    MvPowerSeries.inv_mul_cancel _ (by rw [ws_const]; exact one_ne_zero)
  have h2 := congrArg (coeff (ind S)) h
  rw [conv, coeff_one] at h2
  have h5 : ∀ B ∈ S.powerset, coeff (ind B) (wordSeries M)⁻¹ *
      (Nat.multinomial (S \ B) (fun i => M.count i) : ℚ) =
      coeff (ind B) (wordSeries M)⁻¹ * coeff (ind (S \ B)) (wordSeries M) := fun B _ => by
    rw [coeff_ws M (S \ B) (sdiff_subset.trans hS)]
  rw [sum_congr rfl h5, h2]
  by_cases h3 : S = ∅
  · simp [h3, ind_empty]
  · rw [if_neg h3, if_neg]
    intro h4; rw [← ind_empty] at h4; exact h3 (ind_inj h4)

theorem wds_mult {α : Type} [DecidableEq α] (M : Multiset α) (S : Finset α) (hS : S ⊆ M.toFinset) :
    (wds (M.filter (· ∈ S))).card = Nat.multinomial S (fun i => M.count i) := by
  have h := words_card S _ (M.filter (· ∈ S)) rfl (by intro x hx; simp at hx; exact hx.2)
  have h2 := Nat.multinomial_spec S (fun i => M.count i)
  have h3 : (M.filter (· ∈ S)).card = ∑ i ∈ S, M.count i := by
    rw [← Multiset.sum_count_eq_card (s := S) (by intro x hx; simp at hx; exact hx.2)]
    exact sum_congr rfl fun i hi => by rw [Multiset.count_filter, if_pos hi]
  have h4 : ∏ i ∈ S, ((M.filter (· ∈ S)).count i).factorial = ∏ i ∈ S, (M.count i).factorial :=
    prod_congr rfl fun i hi => by rw [Multiset.count_filter, if_pos hi]
  rw [h4, h3, ← h2] at h
  exact Nat.eq_of_mul_eq_mul_left (prod_pos fun i _ => Nat.factorial_pos _) h

theorem part_one {α : Type} [DecidableEq α] (M : Multiset α) (S : Finset α) (hS : S ⊆ M.toFinset)
    (hne : S.Nonempty) :
    (numEntangled (M.filter (· ∈ S)) : ℚ) = - coeff (ind S) (wordSeries M)⁻¹ := by
  induction S using Finset.strongInduction with
  | H S ih =>
    have h1 := inv_rec M S hS
    rw [if_neg hne.ne_empty, ← add_sum_erase _ _ (empty_mem_powerset S)] at h1
    have h0 := inv_rec M ∅ (by simp)
    simp only [powerset_empty, sum_singleton, sdiff_empty, Nat.multinomial_empty, Nat.cast_one,
      mul_one, if_true] at h0
    rw [h0, one_mul, sdiff_empty] at h1
    have h2 := rec_words M S hS hne
    rw [wds_mult M S hS] at h2
    have h2' : (Nat.multinomial S (fun i => M.count i) : ℚ) = ∑ B ∈ S.powerset.erase ∅,
        (numEntangled (M.filter (· ∈ B)) : ℚ) * (Nat.multinomial (S \ B) (fun i => M.count i) : ℚ) := by
      rw [h2, Nat.cast_sum]
      refine sum_congr rfl fun B _ => ?_
      rw [wds_mult M (S \ B) (sdiff_subset.trans hS), num_eq, Nat.cast_mul]
    have hmem : S ∈ S.powerset.erase ∅ := by simp [hne.ne_empty]
    rw [h2', ← sum_add_distrib, ← add_sum_erase _ _ hmem, sum_eq_zero] at h1
    · simp at h1; linarith
    · intro B hB
      simp only [mem_erase, mem_powerset] at hB
      rw [ih B (Finset.ssubset_iff_subset_ne.2 ⟨hB.2.2, hB.1⟩) (hB.2.2.trans hS) (nonempty_iff_ne_empty.2 hB.2.1)]
      ring

noncomputable def US {α : Type} [DecidableEq α] (M : Multiset α) : MvPowerSeries α ℚ :=
  ∑ S ∈ M.toFinset.powerset.erase ∅, monomial (ind S) (Nat.multinomial S (fun i => M.count i) : ℚ)

theorem ws_US {α : Type} [DecidableEq α] (M : Multiset α) : wordSeries M = 1 + US M := by
  rw [ws_eq, US, ← add_sum_erase _ _ (empty_mem_powerset _), ind_empty]; simp

theorem US_pow {α : Type} [DecidableEq α] (M : Multiset α) (k : ℕ) :
    US M ^ k = ∑ p ∈ Fintype.piFinset (fun _ : Fin k => M.toFinset.powerset.erase ∅),
      monomial (∑ j, ind (p j)) (∏ j, (Nat.multinomial (p j) (fun i => M.count i) : ℚ)) := by
  have : US M ^ k = ∏ _j : Fin k, US M := by simp
  rw [this]
  unfold US
  rw [prod_univ_sum]
  exact sum_congr rfl fun p _ => prod_monomial _ _ _

theorem US_pow_zero {α : Type} [DecidableEq α] (M : Multiset α) (k : ℕ) (S : Finset α)
    (hS : S ⊆ M.toFinset) (hk : S.card < k) : coeff (ind S) (US M ^ k) = 0 := by
  rw [US_pow, map_sum]
  refine sum_eq_zero fun p hp => ?_
  rw [coeff_monomial, if_neg]
  intro h
  rw [Fintype.mem_piFinset] at hp
  have h1 : ∀ B : Finset α, B ⊆ M.toFinset → ∑ x ∈ M.toFinset, ind B x = B.card := by
    intro B hB
    simp only [ind_apply]
    rw [sum_ite_mem, inter_eq_right.2 hB]; simp
  have h2 : ∑ x ∈ M.toFinset, (∑ j, ind (p j)) x = ∑ j, (p j).card := by
    simp only [Finsupp.finsetSum_apply]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => h1 _ ?_
    have := hp j; simp only [mem_erase, mem_powerset] at this; exact this.2
  rw [← h, h1 S hS] at h2
  have h3 : ∑ _j : Fin k, 1 ≤ ∑ j, (p j).card := by
    refine sum_le_sum fun j _ => ?_
    have := hp j; simp only [mem_erase, mem_powerset] at this
    exact card_pos.2 (nonempty_iff_ne_empty.2 this.1)
  simp at h3
  omega

theorem US_pow_coeff {α : Type} [DecidableEq α] (M : Multiset α) (k : ℕ) :
    coeff (ind M.toFinset) (US M ^ k) =
      ∑ f : M.toFinset → Fin k with Function.Surjective f,
          ∏ j : Fin k, (Nat.multinomial {i | f i = j} (fun i => M.count (i : α)) : ℚ) := by
  rw [US_pow, map_sum]
  simp only [coeff_monomial]
  rw [← sum_filter]
  symm
  have memimg : ∀ (f : M.toFinset → Fin k) j x,
      x ∈ (univ.filter (fun i => f i = j)).image Subtype.val ↔ ∃ h : x ∈ M.toFinset, f ⟨x, h⟩ = j := by
    intro f j x; simp
  refine sum_nbij (fun f j => (univ.filter (fun i => f i = j)).image Subtype.val) ?_ ?_ ?_ ?_
  · intro f hf
    have hf : Function.Surjective f := (mem_filter.1 hf).2
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun j => ?_, ?_⟩
    · rw [mem_erase, mem_powerset]
      obtain ⟨i, hi⟩ := hf j
      refine ⟨nonempty_iff_ne_empty.1 ⟨i.1, (memimg f j _).2 ⟨i.2, hi⟩⟩, fun x hx => ?_⟩
      exact ((memimg f j x).1 hx).1
    · ext x
      rw [Finsupp.finsetSum_apply, ind_apply]
      simp only [ind_apply, memimg]
      by_cases hx : x ∈ M.toFinset
      · rw [if_pos hx, sum_eq_single (f ⟨x, hx⟩)]
        · rw [if_pos ⟨hx, rfl⟩]
        · intro j _ hj
          rw [if_neg]; rintro ⟨_, h⟩; exact hj h.symm
        · simp
      · rw [if_neg hx, sum_eq_zero]
        intro j _; rw [if_neg]; rintro ⟨h, _⟩; exact hx h
  · intro f _ g _ h
    funext i
    have := (memimg f (f i) i.1).2 ⟨i.2, rfl⟩
    have e := congrFun h (f i)
    simp only at e
    rw [e, memimg] at this
    exact this.2.symm
  · intro p hp
    rw [mem_coe, mem_filter, Fintype.mem_piFinset] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have hc : ∀ x, x ∈ M.toFinset → ∃! j, x ∈ p j := by
      intro x hx
      have := DFunLike.congr_fun hp2 x
      rw [Finsupp.finsetSum_apply, ind_apply, if_pos hx] at this
      simp only [ind_apply] at this
      rw [← card_filter, eq_comm, card_eq_one] at this
      obtain ⟨j, hj⟩ := this
      refine ⟨j, ?_, fun j' h' => ?_⟩
      · have : j ∈ univ.filter (fun j => x ∈ p j) := by rw [hj]; simp
        simpa using this
      · have : j' ∈ univ.filter (fun j => x ∈ p j) := by simpa using h'
        rw [hj] at this; simpa using this
    choose f hf hfu using hc
    have hsub : ∀ j, p j ⊆ M.toFinset := fun j => (mem_powerset.1 (mem_erase.1 (hp1 j)).2)
    refine ⟨fun i => f i.1 i.2, ?_, ?_⟩
    · rw [mem_coe, mem_filter]
      refine ⟨mem_univ _, fun j => ?_⟩
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 (mem_erase.1 (hp1 j)).1
      exact ⟨⟨x, hsub j hx⟩, (hfu x _ j hx).symm⟩
    · funext j
      ext x
      rw [memimg]
      constructor
      · rintro ⟨h, rfl⟩; exact hf x h
      · intro h; exact ⟨hsub j h, (hfu x _ j h).symm⟩
  · intro f _
    refine prod_congr rfl fun j _ => ?_
    congr 1
    unfold Nat.multinomial
    rw [sum_image Subtype.val_injective.injOn, prod_image Subtype.val_injective.injOn]

theorem US_neg {α : Type} [DecidableEq α] (M : Multiset α) (k : ℕ) :
    (-US M) ^ k = C (σ := α) ((-1 : ℚ) ^ k) * US M ^ k := by
  rw [neg_pow]; simp

theorem part_two {α : Type} [DecidableEq α] (M : Multiset α) (hM : M.toFinset ≠ ∅) :
    - coeff (ind M.toFinset) (wordSeries M)⁻¹ =
      ∑ k ∈ Icc 1 M.toFinset.card, (-1 : ℚ) ^ (k + 1) * coeff (ind M.toFinset) (US M ^ k) := by
  set m := M.toFinset.card with hm
  have h : (wordSeries M)⁻¹ * wordSeries M = 1 :=
    MvPowerSeries.inv_mul_cancel _ (by rw [ws_const]; exact one_ne_zero)
  have g := mul_neg_geom_sum (-US M) (m + 1)
  rw [sub_neg_eq_add, ← ws_US] at g
  have e : (wordSeries M)⁻¹ = ∑ k ∈ range (m + 1), (-US M) ^ k + (wordSeries M)⁻¹ * (-US M) ^ (m + 1) := by
    calc (wordSeries M)⁻¹ = (wordSeries M)⁻¹ * (1 - (-US M) ^ (m + 1)) + (wordSeries M)⁻¹ * (-US M) ^ (m + 1) := by ring
      _ = _ := by rw [← g, ← mul_assoc, h, one_mul]
  have z : coeff (ind M.toFinset) ((wordSeries M)⁻¹ * (-US M) ^ (m + 1)) = 0 := by
    rw [conv]
    refine sum_eq_zero fun B _ => ?_
    have := US_pow_zero M (m + 1) (M.toFinset \ B) sdiff_subset
      (Nat.lt_succ_of_le (card_le_card sdiff_subset))
    rw [US_neg, coeff_C_mul, this, mul_zero, mul_zero]
  rw [e, map_add, z, add_zero, map_sum, sum_range_succ', pow_zero]
  have o : coeff (ind M.toFinset) (1 : MvPowerSeries α ℚ) = 0 := by
    rw [coeff_one, if_neg]
    intro h4; rw [← ind_empty] at h4; exact hM (ind_inj h4)
  rw [o, add_zero, ← sum_neg_distrib, range_eq_Ico, sum_Ico_add' (fun k => - coeff (ind M.toFinset) ((-US M) ^ k)) 0 m 1]
  refine sum_congr (by ext; simp) fun k _ => ?_
  rw [US_neg, coeff_C_mul]
  ring

end OMA.P_mo_71022_c2

open Finset MvPowerSeries OMA.S_mo_71022_c2 OMA.P_mo_71022_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_71022_c2.main := by
  intro α _ M hM
  have hne : M.toFinset.Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, Multiset.toFinset_eq_empty]; exact hM
  refine ⟨fun S hS hn => ?_, ?_⟩
  · rw [part_one M S hS hn, map_sub]
    have o : coeff (ind S) (1 : MvPowerSeries α ℚ) = 0 := by
      rw [coeff_one, if_neg]
      intro h4; rw [← ind_empty] at h4; exact hn.ne_empty (ind_inj h4)
    change _ = coeff (ind S) 1 - coeff (ind S) _
    rw [o, zero_sub]
  · have h := part_one M _ subset_rfl hne
    rw [Multiset.filter_eq_self.2 (fun a ha => Multiset.mem_toFinset.2 ha), part_two M hne.ne_empty] at h
    simp only [US_pow_coeff] at h
    exact_mod_cast h
