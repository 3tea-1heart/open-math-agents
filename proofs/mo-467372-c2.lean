import OMAStatements.S_mo_467372_c2

universe u

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_467372_c2
namespace OMA.P_mo_467372_c2

theorem map_coord {n p : ℕ} (α : Fin (n + 1) → Fin (p + 1)) (w : stdSimplex ℝ (Fin (n + 1)))
    (i : Fin (p + 1)) : (stdSimplex.map α w) i = ∑ k, if α k = i then w k else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ α) w i = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

theorem nn {n : ℕ} (w : stdSimplex ℝ (Fin (n + 1))) (k : Fin (n + 1)) : 0 ≤ w k := w.2.1 k
theorem sum1 {n : ℕ} (w : stdSimplex ℝ (Fin (n + 1))) : ∑ k, w k = 1 := w.2.2

/-- couplings along a chain exist -/
theorem exists_raw : ∀ (N p q : ℕ), p + q = N → ∀ (t : Fin (p + 1) → ℝ) (u : Fin (q + 1) → ℝ),
    (∀ i, 0 ≤ t i) → (∀ i, 0 ≤ u i) → ∑ i, t i = ∑ i, u i →
    ∃ (α : Fin (N + 1) → Fin (p + 1)) (β : Fin (N + 1) → Fin (q + 1)) (w : Fin (N + 1) → ℝ),
      Monotone α ∧ Monotone β ∧ (∀ k, 0 ≤ w k) ∧
      (∀ i, ∑ k, (if α k = i then w k else 0) = t i) ∧
      (∀ i, ∑ k, (if β k = i then w k else 0) = u i) := by
  have cm : ∀ {N p : ℕ} (α : Fin (N + 1) → Fin (p + 1)), Monotone α →
      Monotone (Fin.cons 0 α : Fin (N + 2) → Fin (p + 1)) := by
    intro N p α hα a b hab
    induction a using Fin.cases with
    | zero => simp
    | succ a =>
      induction b using Fin.cases with
      | zero => simp at hab
      | succ b => simpa using hα (by simpa using hab)
  have cs : ∀ {N p : ℕ} (α : Fin (N + 1) → Fin (p + 1)), Monotone α →
      Monotone (Fin.cons 0 (fun k => (α k).succ) : Fin (N + 2) → Fin (p + 2)) := by
    intro N p α hα
    exact cm (p := p + 1) _ (fun a b h => Fin.succ_le_succ_iff.2 (hα h))
  intro N
  induction N with
  | zero =>
    intro p q hpq t u ht hu hs
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    refine ⟨id, id, t, monotone_id, monotone_id, ht, ?_, ?_⟩
    · intro i; fin_cases i; simp
    · intro i; fin_cases i; simpa using hs
  | succ N ih =>
    intro p q hpq t u ht hu hs
    have key : (∃ p', p = p' + 1 ∧ t 0 ≤ u 0) ∨ (∃ q', q = q' + 1 ∧ u 0 ≤ t 0) := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · right
        refine ⟨q - 1, by omega, ?_⟩
        have h1 : ∑ i, t i = t 0 := by simp
        rw [← h1, hs]
        exact Finset.single_le_sum (fun i _ => hu i) (Finset.mem_univ _)
      · rcases Nat.eq_zero_or_pos q with rfl | hq
        · left
          refine ⟨p - 1, by omega, ?_⟩
          have h1 : ∑ i, u i = u 0 := by simp
          rw [← h1, ← hs]
          exact Finset.single_le_sum (fun i _ => ht i) (Finset.mem_univ _)
        · rcases le_total (t 0) (u 0) with h | h
          · exact Or.inl ⟨p - 1, by omega, h⟩
          · exact Or.inr ⟨q - 1, by omega, h⟩
    rcases key with ⟨p', rfl, h⟩ | ⟨q', rfl, h⟩
    · obtain ⟨α, β, w, hα, hβ, hw, h1, h2⟩ := ih p' q (by omega) (fun i => t i.succ)
        (Fin.cons (u 0 - t 0) (fun i => u i.succ)) (fun i => ht _)
        (by intro i; induction i using Fin.cases with
            | zero => simpa using h
            | succ i => simpa using hu _)
        (by rw [Fin.sum_univ_succ t, Fin.sum_univ_succ u] at hs
            have := Fin.sum_univ_succ
              (Fin.cons (u 0 - t 0) (fun i => u i.succ) : Fin (q + 1) → ℝ)
            simp only [Fin.cons_zero, Fin.cons_succ] at this
            linarith)
      refine ⟨Fin.cons 0 (fun k => (α k).succ), Fin.cons 0 β, Fin.cons (t 0) w, cs α hα, cm β hβ,
        ?_, ?_, ?_⟩
      · intro k; induction k using Fin.cases with
        | zero => simpa using ht 0
        | succ k => simpa using hw k
      · intro i
        rw [Fin.sum_univ_succ]
        induction i using Fin.cases with
        | zero => simp [Fin.succ_ne_zero]
        | succ i => simpa [(Fin.succ_ne_zero _).symm] using h1 i
      · intro i
        rw [Fin.sum_univ_succ]
        have := h2 i
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [this]
        induction i using Fin.cases with
        | zero => simp
        | succ i => simp [(Fin.succ_ne_zero _).symm]
    · obtain ⟨α, β, w, hα, hβ, hw, h1, h2⟩ := ih p q' (by omega)
        (Fin.cons (t 0 - u 0) (fun i => t i.succ)) (fun i => u i.succ)
        (by intro i; induction i using Fin.cases with
            | zero => simpa using h
            | succ i => simpa using ht _) (fun i => hu _)
        (by rw [Fin.sum_univ_succ] at hs ⊢
            rw [Fin.sum_univ_succ u] at hs
            simp only [Fin.cons_zero, Fin.cons_succ]
            linarith)
      refine ⟨Fin.cons 0 α, Fin.cons 0 (fun k => (β k).succ), Fin.cons (u 0) w, cm α hα, cs β hβ,
        ?_, ?_, ?_⟩
      · intro k; induction k using Fin.cases with
        | zero => simpa using hu 0
        | succ k => simpa using hw k
      · intro i
        rw [Fin.sum_univ_succ]
        have := h1 i
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [this]
        induction i using Fin.cases with
        | zero => simp
        | succ i => simp [(Fin.succ_ne_zero _).symm]
      · intro i
        rw [Fin.sum_univ_succ]
        induction i using Fin.cases with
        | zero => simp [Fin.succ_ne_zero]
        | succ i => simpa [(Fin.succ_ne_zero _).symm] using h2 i

/-- two nested sets: the mass of the intersection is the minimum of the masses -/
theorem inter_mass {n : ℕ} 
    (w : Fin (n + 1) → ℝ) (hw : ∀ k, 0 ≤ w k) (P Q : Fin (n + 1) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hP : ∀ a b, a ≤ b → P b → P a) (hQ : ∀ a b, a ≤ b → Q b → Q a) :
    ∑ k, (if P k ∧ Q k then w k else 0) =
      min (∑ k, if P k then w k else 0) (∑ k, if Q k then w k else 0) := by
  have h : (∀ k, P k → Q k) ∨ (∀ k, Q k → P k) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hc
    rcases le_total a b with h | h
    · exact ha' (hQ _ _ h hb)
    · exact hb' (hP _ _ h ha)
  rcases h with h | h
  · rw [min_eq_left]
    · exact Finset.sum_congr rfl fun k _ => by
        by_cases hk : P k
        · simp [hk, h k hk]
        · simp [hk]
    · refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : P k
      · simp [hk, h k hk]
      · by_cases hk' : Q k <;> simp [hk, hk', hw k]
  · rw [min_eq_right]
    · exact Finset.sum_congr rfl fun k _ => by
        by_cases hk : Q k
        · simp [hk, h k hk]
        · simp [hk]
    · refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : Q k
      · simp [hk, h k hk]
      · by_cases hk' : P k <;> simp [hk, hk', hw k]

theorem push_sum {n p : ℕ} (α : Fin (n + 1) → Fin (p + 1)) (w : Fin (n + 1) → ℝ)
    (t : Fin (p + 1) → ℝ) (h : ∀ i, ∑ k, (if α k = i then w k else 0) = t i)
    (P : Fin (p + 1) → Prop) [DecidablePred P] :
    ∑ k, (if P (α k) then w k else 0) = ∑ i, if P i then t i else 0 := by
  have : ∀ i, (if P i then t i else 0) = ∑ k, if α k = i then (if P (α k) then w k else 0) else 0 := by
    intro i
    rw [← h i]
    by_cases hi : P i
    · rw [if_pos hi]
      exact Finset.sum_congr rfl fun k _ => by
        by_cases hk : α k = i
        · simp [hk, hi]
        · simp [hk]
    · rw [if_neg hi]
      exact (Finset.sum_eq_zero fun k _ => by
        by_cases hk : α k = i
        · simp [hk, hi]
        · simp [hk]).symm
  simp_rw [this]
  rw [Finset.sum_comm]
  simp

theorem mass {n p q : ℕ} (α : Fin (n + 1) → Fin (p + 1)) (β : Fin (n + 1) → Fin (q + 1))
    (hα : Monotone α) (hβ : Monotone β)
    (w : Fin (n + 1) → ℝ) (hw : ∀ k, 0 ≤ w k) (t : Fin (p + 1) → ℝ) (u : Fin (q + 1) → ℝ)
    (ht : ∀ i, ∑ k, (if α k = i then w k else 0) = t i)
    (hu : ∀ i, ∑ k, (if β k = i then w k else 0) = u i) (i : Fin (p + 1)) (j : Fin (q + 1)) :
    ∑ k, (if α k = i ∧ β k = j then w k else 0) =
      min (∑ a, if a ≤ i then t a else 0) (∑ b, if b ≤ j then u b else 0)
      - min (∑ a, if a < i then t a else 0) (∑ b, if b ≤ j then u b else 0)
      - min (∑ a, if a ≤ i then t a else 0) (∑ b, if b < j then u b else 0)
      + min (∑ a, if a < i then t a else 0) (∑ b, if b < j then u b else 0) := by
  rw [← push_sum α w t ht, ← push_sum α w t ht, ← push_sum β w u hu, ← push_sum β w u hu,
    ← inter_mass w hw (fun k => α k ≤ i) (fun k => β k ≤ j),
    ← inter_mass w hw (fun k => α k < i) (fun k => β k ≤ j),
    ← inter_mass w hw (fun k => α k ≤ i) (fun k => β k < j),
    ← inter_mass w hw (fun k => α k < i) (fun k => β k < j),
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> first | (exfalso; omega) | simp
  all_goals first
    | exact fun a b hab h => (hα hab).trans h
    | exact fun a b hab h => (hα hab).trans_lt h
    | exact fun a b hab h => (hβ hab).trans h
    | exact fun a b hab h => (hβ hab).trans_lt h

section
variable {p q : ℕ} {Z : Type*}
  (D : ∀ n : ℕ, (Fin (n + 1) →o Fin (p + 1)) → (Fin (n + 1) →o Fin (q + 1)) →
    stdSimplex ℝ (Fin (n + 1)) → Z)
  (hD : ∀ (n m : ℕ) (f : Fin (n + 1) →o Fin (m + 1)) (α : Fin (m + 1) →o Fin (p + 1))
    (β : Fin (m + 1) →o Fin (q + 1)) (w : stdSimplex ℝ (Fin (n + 1))),
    D n (α.comp f) (β.comp f) w = D m α β (stdSimplex.map f w))
include hD

theorem normal {n k : ℕ} (α : Fin (n + 1) →o Fin (p + 1)) (β : Fin (n + 1) →o Fin (q + 1))
    (w : stdSimplex ℝ (Fin (n + 1)))
    (e₁ : Fin (k + 1) →o Fin (p + 1)) (e₂ : Fin (k + 1) →o Fin (q + 1))
    (v : stdSimplex ℝ (Fin (k + 1)))
    (he : ∀ l l', e₁ l ≤ e₁ l' → e₂ l ≤ e₂ l' → l ≤ l')
    (hv : ∀ l, ∑ i, (if α i = e₁ l ∧ β i = e₂ l then w i else 0) = v l)
    (hs : ∀ i, w i ≠ 0 → ∃ l, α i = e₁ l ∧ β i = e₂ l) :
    D n α β w = D k e₁ e₂ v := by
  classical
  let A : Finset (Fin (n + 1)) := Finset.univ.filter fun i => w i ≠ 0
  have hA : A.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
    have := sum1 w
    rw [Finset.sum_eq_zero (fun i hi => not_not.1 (hc hi))] at this
    exact zero_ne_one this
  obtain ⟨a, ha⟩ : ∃ a, A.card = a + 1 := ⟨A.card - 1, by have := hA.card_pos; omega⟩
  let ε := A.orderEmbOfFin ha
  have hεA : ∀ i, w (ε i) ≠ 0 := fun i => (Finset.mem_filter.1 (A.orderEmbOfFin_mem ha i)).2
  have hεr : ∀ i, w i ≠ 0 → ∃ j, ε j = i := by
    intro i hi
    have : i ∈ Set.range ε := by
      rw [Finset.range_orderEmbOfFin]
      simpa [A] using hi
    exact this
  have hsum : ∀ (P : Fin (n + 1) → Prop) [DecidablePred P],
      ∑ i, (if P (ε i) then w (ε i) else 0) = ∑ i, if P i then w i else 0 := by
    intro P _
    refine Finset.sum_of_injOn ε (ε.injective.injOn) (by simp) ?_ (by simp)
    intro i _ hi
    by_cases h0 : w i = 0
    · simp [h0]
    · obtain ⟨j, rfl⟩ := hεr i h0
      exact absurd ⟨j, by simp, rfl⟩ hi
  let w' : stdSimplex ℝ (Fin (a + 1)) := ⟨fun i => w (ε i), fun i => nn w _, by
    have := hsum (fun _ => True)
    simpa [sum1 w] using this⟩
  have h1 : stdSimplex.map ε.toOrderHom w' = w := by
    ext i
    rw [map_coord]
    change ∑ k, (if ε k = i then w (ε k) else 0) = _
    rw [hsum (fun j => j = i)]
    simp
  choose g hg using fun i => hs (ε i) (hεA i)
  let g' : Fin (a + 1) →o Fin (k + 1) := ⟨g, fun i j hij => he _ _
    (by rw [← (hg i).1, ← (hg j).1]; exact α.monotone (ε.monotone hij))
    (by rw [← (hg i).2, ← (hg j).2]; exact β.monotone (ε.monotone hij))⟩
  have h2 : stdSimplex.map g' w' = v := by
    ext l
    rw [map_coord, ← hv l, ← hsum (fun i => α i = e₁ l ∧ β i = e₂ l)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : g' i = l ↔ (α (ε i) = e₁ l ∧ β (ε i) = e₂ l) := by
      rw [(hg i).1, (hg i).2]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h, h'⟩
        exact le_antisymm (he _ _ h.le h'.le) (he _ _ h.ge h'.ge)
    simp only [this]
    rfl
  rw [← h1, ← h2, ← hD, ← hD]
  congr 1
  · ext i; exact congrArg Fin.val (hg i).1
  · ext i; exact congrArg Fin.val (hg i).2

theorem unique {n m : ℕ} (α : Fin (n + 1) →o Fin (p + 1)) (β : Fin (n + 1) →o Fin (q + 1))
    (w : stdSimplex ℝ (Fin (n + 1)))
    (α' : Fin (m + 1) →o Fin (p + 1)) (β' : Fin (m + 1) →o Fin (q + 1))
    (w' : stdSimplex ℝ (Fin (m + 1)))
    (h1 : stdSimplex.map α w = stdSimplex.map α' w')
    (h2 : stdSimplex.map β w = stdSimplex.map β' w') :
    D n α β w = D m α' β' w' := by
  classical
  have hm : ∀ i j, ∑ k, (if α k = i ∧ β k = j then w k else 0) =
      ∑ k, (if α' k = i ∧ β' k = j then w' k else 0) := by
    intro i j
    rw [mass α β α.monotone β.monotone w (nn w) (stdSimplex.map α w) (stdSimplex.map β w)
      (fun i => (map_coord _ _ i).symm) (fun i => (map_coord _ _ i).symm),
      mass α' β' α'.monotone β'.monotone w' (nn w') (stdSimplex.map α w) (stdSimplex.map β w)
      (fun i => by rw [h1]; exact (map_coord _ _ i).symm)
      (fun i => by rw [h2]; exact (map_coord _ _ i).symm)]
  let R : Finset (Fin (n + 1)) := Finset.univ.filter fun i =>
    w i ≠ 0 ∧ ∀ j < i, w j ≠ 0 → ¬ (α j = α i ∧ β j = β i)
  have hrep : ∀ i, w i ≠ 0 → ∃ r ∈ R, α i = α r ∧ β i = β r := by
    intro i hi
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases h : i ∈ R
      · exact ⟨i, h, rfl, rfl⟩
      · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall,
          not_not] at h
        obtain ⟨j, hj, hj0, e⟩ := h hi
        obtain ⟨r, hr, e'⟩ := ih j hj hj0
        exact ⟨r, hr, e.1.symm.trans e'.1, e.2.symm.trans e'.2⟩
  have hR : R.Nonempty := by
    by_contra hc
    have : ∀ i, w i = 0 := by
      intro i
      by_contra hi
      obtain ⟨r, hr, _⟩ := hrep i hi
      exact hc ⟨r, hr⟩
    have h := sum1 w
    rw [Finset.sum_eq_zero (fun i _ => this i)] at h
    exact zero_ne_one h
  obtain ⟨a, ha⟩ : ∃ a, R.card = a + 1 := ⟨R.card - 1, by have := hR.card_pos; omega⟩
  let ε := R.orderEmbOfFin ha
  have hεR : ∀ i, w (ε i) ≠ 0 ∧ ∀ j < ε i, w j ≠ 0 → ¬ (α j = α (ε i) ∧ β j = β (ε i)) :=
    fun i => (Finset.mem_filter.1 (R.orderEmbOfFin_mem ha i)).2
  have hεr : ∀ r ∈ R, ∃ j, ε j = r := by
    intro i hi
    have : i ∈ Set.range ε := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    exact this
  have he : ∀ l l', α (ε l) ≤ α (ε l') → β (ε l) ≤ β (ε l') → l ≤ l' := by
    intro l l' h h'
    by_contra hc
    have hlt : ε l' < ε l := ε.strictMono (not_le.1 hc)
    exact (hεR l).2 _ hlt (hεR l').1
      ⟨le_antisymm (α.monotone hlt.le) h, le_antisymm (β.monotone hlt.le) h'⟩
  have hs : ∀ i, w i ≠ 0 → ∃ l, α i = α (ε l) ∧ β i = β (ε l) := by
    intro i hi
    obtain ⟨r, hr, e⟩ := hrep i hi
    obtain ⟨l, rfl⟩ := hεr r hr
    exact ⟨l, e⟩
  let v : stdSimplex ℝ (Fin (a + 1)) :=
    ⟨fun l => ∑ i, (if α i = α (ε l) ∧ β i = β (ε l) then w i else 0),
      fun l => Finset.sum_nonneg fun i _ => by split_ifs; exacts [nn w i, le_rfl], by
      rw [Finset.sum_comm, ← sum1 w]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h0 : w i = 0
      · simp [h0]
      · obtain ⟨l, hl⟩ := hs i h0
        rw [Finset.sum_eq_single l]
        · rw [if_pos hl]
        · intro l' _ hne
          rw [if_neg]
          rintro ⟨h, h'⟩
          rw [hl.1] at h
          rw [hl.2] at h'
          exact hne (le_antisymm (he _ _ h.ge h'.ge) (he _ _ h.le h'.le))
        · simp⟩
  rw [normal D hD α β w (α.comp ε.toOrderHom) (β.comp ε.toOrderHom) v he (fun l => rfl) hs]
  symm
  refine normal D hD α' β' w' (α.comp ε.toOrderHom) (β.comp ε.toOrderHom) v he
    (fun l => (hm _ _).symm) ?_
  intro i hi
  have hpos : ∑ k, (if α k = α' i ∧ β k = β' i then w k else 0) ≠ 0 := by
    rw [hm]
    refine (lt_of_lt_of_le (lt_of_le_of_ne (nn w' i) hi.symm) ?_).ne'
    refine le_trans (by simp) (Finset.single_le_sum
      (f := fun k => if α' k = α' i ∧ β' k = β' i then w' k else 0)
      (fun k _ => by split_ifs; exacts [nn w' k, le_rfl]) (Finset.mem_univ i))
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  have hk' : α k = α' i ∧ β k = β' i := by
    by_contra hc
    exact hk (if_neg hc)
  rw [if_pos hk'] at hk
  obtain ⟨l, hl⟩ := hs k hk
  exact ⟨l, hk'.1.symm.trans hl.1, hk'.2.symm.trans hl.2⟩
end

theorem exists_simplex (p q : ℕ) (t : stdSimplex ℝ (Fin (p + 1))) (u : stdSimplex ℝ (Fin (q + 1))) :
    ∃ (α : Fin (p + q + 1) →o Fin (p + 1)) (β : Fin (p + q + 1) →o Fin (q + 1))
      (w : stdSimplex ℝ (Fin (p + q + 1))), stdSimplex.map α w = t ∧ stdSimplex.map β w = u := by
  obtain ⟨α, β, w, hα, hβ, hw, h1, h2⟩ := exists_raw (p + q) p q rfl t u (nn t) (nn u)
    (by rw [sum1, sum1])
  refine ⟨⟨α, hα⟩, ⟨β, hβ⟩, ⟨w, hw, ?_⟩, ?_, ?_⟩
  · have := push_sum α w t h1 (fun _ => True)
    simpa [sum1 t] using this
  · ext i; rw [map_coord]; exact h1 i
  · ext i; rw [map_coord]; exact h2 i

noncomputable abbrev ιg (T : BiSpace.{u}) (j : SimplexCategory × SimplexCategory) :
    hProd j (T.obj (op j)) ⟶ gen T :=
  Sigma.ι (fun j : SimplexCategory × SimplexCategory => hProd j (T.obj (op j))) j

noncomputable abbrev ιr (T : BiSpace.{u}) (a : Arrow (SimplexCategory × SimplexCategory)) :
    hProd a.left (T.obj (op a.right)) ⟶ rel T :=
  Sigma.ι (fun a : Arrow (SimplexCategory × SimplexCategory) =>
    hProd a.left (T.obj (op a.right))) a

theorem ι_d₀ (T : BiSpace.{u}) (a) {Y : BiSpace.{u}} (k : gen T ⟶ Y) :
    ιr T a ≫ d₀ T ≫ k = hProdMap a.hom (𝟙 _) ≫ ιg T a.right ≫ k := by
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ k) (Sigma.ι_desc _ _)

theorem ι_d₁ (T : BiSpace.{u}) (a) {Y : BiSpace.{u}} (k : gen T ⟶ Y) :
    ιr T a ≫ d₁ T ≫ k = hProdMap (𝟙 _) (T.map a.hom.op) ≫ ιg T a.left ≫ k := by
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ k) (Sigma.ι_desc _ _)

theorem ι_aug (T : BiSpace.{u}) (j) : ιg T j ≫ aug T = ev T j := Sigma.ι_desc _ _

theorem part1 (T : BiSpace.{u}) :
    ∃ w : d₀ T ≫ aug T = d₁ T ≫ aug T, Nonempty (IsColimit (Cofork.ofπ (aug T) w)) := by
  have w : d₀ T ≫ aug T = d₁ T ≫ aug T := by
    refine Sigma.hom_ext _ _ fun a => ?_
    refine (ι_d₀ T a _).trans (Eq.trans ?_ (ι_d₁ T a _).symm)
    rw [ι_aug, ι_aug]
    ext b y
    refine (congrArg (fun m => m y.2) (T.map_comp a.hom.op (Quiver.Hom.op y.1.down))).trans ?_
    exact congrArg (fun m => T.map (Quiver.Hom.op m) (T.map a.hom.op y.2))
      (Category.comp_id y.1.down).symm
  refine ⟨w, ⟨?_⟩⟩
  let κ : ∀ {Y : BiSpace.{u}} (_ : gen T ⟶ Y) (j), hProd j (T.obj (op j)) ⟶ Y := fun k j =>
    ιg T j ≫ k
  have hκ : ∀ {Y : BiSpace.{u}} (k : gen T ⟶ Y), d₀ T ≫ k = d₁ T ≫ k →
      ∀ {b j} (f : b ⟶ j) (x : T.obj (op j)),
        (κ k j).app (op b) (ULift.up f, x) = (κ k b).app (op b) (ULift.up (𝟙 b), T.map f.op x) := by
    intro Y k hk b j f x
    have h1 : ιr T (Arrow.mk f) ≫ d₀ T ≫ k = ιr T (Arrow.mk f) ≫ d₁ T ≫ k :=
      congrArg (fun m => ιr T (Arrow.mk f) ≫ m) hk
    rw [ι_d₀, ι_d₁] at h1
    have h2 := congrArg (fun m => m.app (op b) (ULift.up (𝟙 b), x)) h1
    have e : (ULift.up f : (h.{u} j).obj (op b)) = ULift.up (𝟙 b ≫ f) := by rw [Category.id_comp]
    refine (congrArg (fun z => (κ k j).app (op b) (z, x)) e).trans (h2.trans ?_)
    exact congrArg (fun z => (κ k b).app (op b) (z, T.map f.op x))
      (congrArg ULift.up (Category.id_comp (𝟙 b)))
  let dsc : ∀ {Y : BiSpace.{u}} (k : gen T ⟶ Y), d₀ T ≫ k = d₁ T ≫ k → (T ⟶ Y) := fun {Y} k hk =>
    { app := fun b => TopCat.ofHom ⟨fun x => (κ k b.unop).app b (ULift.up (𝟙 _), x),
        ((κ k b.unop).app b).hom.continuous.comp (by fun_prop)⟩
      naturality := by
        intro b c f
        ext x
        have h1 := hκ k hk f.unop x
        refine h1.symm.trans ?_
        have h2 := congrArg (fun m => m (ULift.up (𝟙 _), x)) ((κ k b.unop).naturality f)
        refine Eq.trans ?_ h2
        exact congrArg (fun z => (κ k b.unop).app c (z, x))
          (congrArg ULift.up (Category.comp_id f.unop).symm) }
  refine Cofork.IsColimit.mk' _ fun s => ⟨dsc s.π s.condition, ?_, ?_⟩
  · refine Sigma.hom_ext _ _ fun j => ?_
    change ιg T j ≫ aug T ≫ dsc s.π s.condition = κ s.π j
    rw [← Category.assoc, ι_aug]
    ext b y
    exact (hκ s.π s.condition y.1.down y.2).symm
  · intro m hm
    ext b x
    have h1 := congrArg (fun m : gen T ⟶ s.pt => (κ m b.unop).app b (ULift.up (𝟙 _), x)) hm
    refine Eq.trans ?_ h1
    have h3 : κ (aug T ≫ m) b.unop = ev T b.unop ≫ m := by
      change ιg T b.unop ≫ aug T ≫ m = _
      rw [← Category.assoc, ι_aug]
    refine Eq.trans ?_ (congrArg (fun m => m.app b (ULift.up (𝟙 _), x)) h3).symm
    exact congrArg (m.app b) (congrArg (fun m => m x) (T.map_id b)).symm

/-- a monotone map as an arrow of the simplex category -/
def mk {n : ℕ} {p : SimplexCategory} (α : Fin (n + 1) →o Fin (p.len + 1)) :
    SimplexCategory.mk n ⟶ p := SimplexCategory.Hom.mk α

/-- the class of `(T(α, β)(x), w)` in the realisation of the diagonal -/
def D (T : BiSpace.{u}) (p q : SimplexCategory) (x : T.obj (op (p, q))) (n : ℕ)
    (α : Fin (n + 1) →o Fin (p.len + 1)) (β : Fin (n + 1) →o Fin (q.len + 1))
    (w : stdSimplex ℝ (Fin (n + 1))) : Quot (RealRel (diagonal T)) :=
  Quot.mk _ ⟨SimplexCategory.mk n, T.map (Quiver.Hom.op (Prod.mkHom (mk α) (mk β))) x, w⟩

theorem D_comp (T : BiSpace.{u}) (p q : SimplexCategory) (x : T.obj (op (p, q))) (n m : ℕ)
    (f : Fin (n + 1) →o Fin (m + 1)) (α : Fin (m + 1) →o Fin (p.len + 1))
    (β : Fin (m + 1) →o Fin (q.len + 1)) (w : stdSimplex ℝ (Fin (n + 1))) :
    D T p q x n (α.comp f) (β.comp f) w = D T p q x m α β (stdSimplex.map f w) := by
  refine Quot.sound ⟨mk (p := SimplexCategory.mk m) f, ?_, rfl⟩
  exact congrArg (fun m => m x) (T.map_comp (Quiver.Hom.op (Prod.mkHom (mk α) (mk β)))
    (Quiver.Hom.op (Prod.mkHom (mk (p := SimplexCategory.mk m) f)
      (mk (p := SimplexCategory.mk m) f))))

/-- the inverse map on `T_{pq} × Δ^q × Δ^p` -/
theorem exists_Ψ (T : BiSpace.{u}) (p q : SimplexCategory) :
    ∃ Ψ : T.obj (op (p, q)) × (stdSimplex ℝ (Fin (q.len + 1)) × stdSimplex ℝ (Fin (p.len + 1))) →
        Quot (RealRel (diagonal T)), Continuous Ψ ∧
      ∀ x n (α : Fin (n + 1) →o Fin (p.len + 1)) (β : Fin (n + 1) →o Fin (q.len + 1)) w,
        Ψ (x, stdSimplex.map β w, stdSimplex.map α w) = D T p q x n α β w := by
  choose α β w h1 h2 using fun z : stdSimplex ℝ (Fin (q.len + 1)) × stdSimplex ℝ (Fin (p.len + 1)) =>
    exists_simplex p.len q.len z.2 z.1
  let Ψ : T.obj (op (p, q)) × (stdSimplex ℝ (Fin (q.len + 1)) × stdSimplex ℝ (Fin (p.len + 1))) →
        Quot (RealRel (diagonal T)) := fun z => D T p q z.1 _ (α z.2) (β z.2) (w z.2)
  have hΨ : ∀ x n (α : Fin (n + 1) →o Fin (p.len + 1)) (β : Fin (n + 1) →o Fin (q.len + 1)) w,
        Ψ (x, stdSimplex.map β w, stdSimplex.map α w) = D T p q x n α β w := by
    intro x n α' β' w'
    exact unique (D T p q x) (D_comp T p q x) _ _ _ _ _ _ (h1 _) (h2 _)
  refine ⟨Ψ, ?_, hΨ⟩
  let Γ := (Fin (p.len + q.len + 1) →o Fin (p.len + 1)) × (Fin (p.len + q.len + 1) →o Fin (q.len + 1))
  have fin : ∀ a b : ℕ, Finite (Fin a →o Fin b) := fun a b => DFunLike.finite _
  have : Finite Γ := inferInstanceAs (Finite (_ × _))
  let e : Γ → T.obj (op (p, q)) × stdSimplex ℝ (Fin (p.len + q.len + 1)) →
      T.obj (op (p, q)) × (stdSimplex ℝ (Fin (q.len + 1)) × stdSimplex ℝ (Fin (p.len + 1))) :=
    fun γ => Prod.map id fun w => (stdSimplex.map γ.2 w, stdSimplex.map γ.1 w)
  have he : ∀ γ, IsClosedMap (e γ) := by
    intro γ
    have c : Continuous fun w : stdSimplex ℝ (Fin (p.len + q.len + 1)) =>
        (stdSimplex.map γ.2 w, stdSimplex.map γ.1 w) :=
      (stdSimplex.continuous_map _).prodMk (stdSimplex.continuous_map _)
    exact (isProperMap_id.prodMap c.isProperMap).isClosedMap
  have hc : ∀ γ, Continuous (Ψ ∘ e γ) := by
    intro γ
    have : Ψ ∘ e γ = fun z => D T p q z.1 _ γ.1 γ.2 z.2 := funext fun z => hΨ _ _ _ _ _
    rw [this]
    refine continuous_quot_mk.comp (continuous_sigmaMk.comp ?_)
    exact ((T.map _).hom.continuous.comp continuous_fst).prodMk continuous_snd
  rw [continuous_iff_isClosed]
  intro C hC
  have : Ψ ⁻¹' C = ⋃ γ, e γ '' ((Ψ ∘ e γ) ⁻¹' C) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage, Function.comp_apply]
    constructor
    · intro hz
      have h : e (α z.2, β z.2) (z.1, w z.2) = z := Prod.ext rfl (Prod.ext (h2 _) (h1 _))
      exact ⟨(α z.2, β z.2), (z.1, w z.2), by rwa [h], h⟩
    · rintro ⟨γ, y, hy, rfl⟩
      exact hy
  rw [this]
  exact isClosed_iUnion_of_finite fun γ => he γ _ (hC.preimage (hc γ))

theorem rows_iso (T : BiSpace.{u}) :
    Nonempty (real.obj (diagonal T) ≅ real.obj (rows T ⋙ real)) := by
  choose Ψ hΨc hΨ using exists_Ψ T
  have wF : ∀ {p q q' : SimplexCategory} (g : q ⟶ q') (x : T.obj (op (p, q'))) u t,
      Ψ p q (T.map (Quiver.Hom.op (Prod.mkHom (𝟙 p) g)) x, u, t) =
        Ψ p q' (x, stdSimplex.map g u, t) := by
    intro p q q' g x u t
    obtain ⟨α, β, w, rfl, rfl⟩ := exists_simplex p.len q.len t u
    rw [hΨ, stdSimplex.map_comp_apply]
    refine Eq.trans ?_ (hΨ p q' x _ α (g.toOrderHom.comp β) w).symm
    refine congrArg (fun z => Quot.mk (RealRel (diagonal T)) ⟨_, z, w⟩) ?_
    refine (congrArg (fun m => m x) (T.map_comp (Quiver.Hom.op (Prod.mkHom (𝟙 p) g))
      (Quiver.Hom.op (Prod.mkHom (mk α) (mk β))))).symm.trans ?_
    exact congrArg (fun m => T.map (Quiver.Hom.op m) x)
      (Prod.ext (Category.comp_id (mk α)) rfl)
  have wG : ∀ {p p' q : SimplexCategory} (f : p ⟶ p') (x : T.obj (op (p', q))) u t,
      Ψ p q (T.map (Quiver.Hom.op (Prod.mkHom f (𝟙 q))) x, u, t) =
        Ψ p' q (x, u, stdSimplex.map f t) := by
    intro p p' q f x u t
    obtain ⟨α, β, w, rfl, rfl⟩ := exists_simplex p.len q.len t u
    rw [hΨ, stdSimplex.map_comp_apply]
    refine Eq.trans ?_ (hΨ p' q x _ (f.toOrderHom.comp α) β w).symm
    refine congrArg (fun z => Quot.mk (RealRel (diagonal T)) ⟨_, z, w⟩) ?_
    refine (congrArg (fun m => m x) (T.map_comp (Quiver.Hom.op (Prod.mkHom f (𝟙 q)))
      (Quiver.Hom.op (Prod.mkHom (mk α) (mk β))))).symm.trans ?_
    exact congrArg (fun m => T.map (Quiver.Hom.op m) x)
      (Prod.ext rfl (Category.comp_id (mk β)))
  -- the inverse map
  let F : ∀ p : SimplexCategory, Quot (RealRel ((rows T).obj (op p))) →
      C(stdSimplex ℝ (Fin (p.len + 1)), Quot (RealRel (diagonal T))) := fun p =>
    Quot.lift (fun y => ⟨fun t => Ψ p y.1 (y.2.1, y.2.2, t), (hΨc p y.1).comp (by fun_prop)⟩) (by
      rintro y z ⟨g, hx, hu⟩
      ext t
      exact (congrArg (fun a => Ψ p y.1 (a, y.2.2, t)) hx).trans ((wF g z.2.1 y.2.2 t).trans
        (congrArg (fun b => Ψ p z.1 (z.2.1, b, t)) hu.symm)))
  have hF : ∀ p, Continuous (F p) := by
    intro p
    refine continuous_quot_lift _ (continuous_sigma fun q => ?_)
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (hΨc p q).comp (by fun_prop : Continuous fun a : (T.obj (op (p, q)) ×
      stdSimplex ℝ (Fin (q.len + 1))) × stdSimplex ℝ (Fin (p.len + 1)) => (a.1.1, a.1.2, a.2))
  let G : Quot (RealRel (rows T ⋙ real)) → Quot (RealRel (diagonal T)) :=
    Quot.lift (fun y => F y.1 y.2.1 y.2.2) (by
      rintro y z ⟨f, hz, ht⟩
      refine (congrArg (fun a => F y.1 a y.2.2) hz).trans
        (Eq.trans ?_ (congrArg (fun b => F z.1 z.2.1 b) ht.symm))
      generalize z.2.1 = z'
      induction z' using Quot.ind with
      | mk v => exact wG f v.2.1 v.2.2 y.2.2)
  have hG : Continuous G := by
    refine continuous_quot_lift _ (continuous_sigma fun p => ?_)
    exact ContinuousMap.continuous_uncurry_of_continuous ⟨F p, hF p⟩
  -- the direct map
  let ι : ∀ (p q : SimplexCategory) (_ : T.obj (op (p, q))) (_ : stdSimplex ℝ (Fin (q.len + 1)))
      (_ : stdSimplex ℝ (Fin (p.len + 1))), Quot (RealRel (rows T ⋙ real)) :=
    fun p q x u t => Quot.mk _ ⟨p, Quot.mk _ ⟨q, x, u⟩, t⟩
  have ι₁ : ∀ {p p' q : SimplexCategory} (f : p ⟶ p') (x : T.obj (op (p', q))) u t,
      ι p q (T.map (Quiver.Hom.op (Prod.mkHom f (𝟙 q))) x) u t = ι p' q x u (stdSimplex.map f t) :=
    fun f x u t => Quot.sound ⟨f, rfl, rfl⟩
  have ι₂ : ∀ {p q q' : SimplexCategory} (g : q ⟶ q') (x : T.obj (op (p, q'))) u t,
      ι p q (T.map (Quiver.Hom.op (Prod.mkHom (𝟙 p) g)) x) u t = ι p q' x (stdSimplex.map g u) t :=
    fun {p q q'} g x u t => congrArg (fun z => Quot.mk (RealRel (rows T ⋙ real)) ⟨p, z, t⟩)
      (Quot.sound ⟨g, rfl, rfl⟩)
  have ι₃ : ∀ {n p q : SimplexCategory} (f : n ⟶ p) (g : n ⟶ q) (x : T.obj (op (p, q))) w,
      ι n n (T.map (Quiver.Hom.op (Prod.mkHom f g)) x) w w =
        ι p q x (stdSimplex.map g w) (stdSimplex.map f w) := by
    intro n p q f g x w
    rw [← ι₁, ← ι₂]
    refine congrArg (fun z => ι n n z w w) ?_
    refine Eq.trans ?_ (congrArg (fun m => m x) (T.map_comp (Quiver.Hom.op (Prod.mkHom f (𝟙 q)))
        (Quiver.Hom.op (Prod.mkHom (𝟙 n) g))))
    exact congrArg (fun m => T.map (Quiver.Hom.op m) x)
        (Prod.ext (Category.id_comp f).symm (Category.comp_id g).symm)
  let Φ : Quot (RealRel (diagonal T)) → Quot (RealRel (rows T ⋙ real)) :=
    Quot.lift (fun y => ι y.1 y.1 y.2.1 y.2.2 y.2.2) (by
      rintro y z ⟨f, hx, ht⟩
      exact (congrArg (fun a => ι y.1 y.1 a y.2.2 y.2.2) hx).trans ((ι₃ f f z.2.1 y.2.2).trans
        (congrArg (fun b => ι z.1 z.1 z.2.1 b b) ht.symm)))
  have hΦ : Continuous Φ := by
    refine continuous_quot_lift _ (continuous_sigma fun p => ?_)
    refine continuous_quot_mk.comp (continuous_sigmaMk.comp ?_)
    have h1 : Continuous fun a : T.obj (op (p, p)) × stdSimplex ℝ (Fin (p.len + 1)) =>
        Quot.mk (RealRel ((rows T).obj (op p))) ⟨p, a⟩ :=
      continuous_quot_mk.comp (continuous_sigmaMk (σ := fun q : SimplexCategory =>
        ((rows T).obj (op p)).obj (op q) × stdSimplex ℝ (Fin (q.len + 1))))
    exact h1.prodMk continuous_snd
  refine ⟨TopCat.isoOfHomeo ⟨⟨Φ, G, ?_, ?_⟩, hΦ, hG⟩⟩
  · intro y
    induction y using Quot.ind with
    | mk y =>
    obtain ⟨n, x, t⟩ := y
    change Ψ n n (x, t, t) = _
    have h := hΨ n n x n.len OrderHom.id OrderHom.id t
    have e : stdSimplex.map (OrderHom.id : Fin (n.len + 1) →o Fin (n.len + 1)) t = t :=
      stdSimplex.map_id_apply t
    rw [e] at h
    rw [h]
    exact congrArg (fun z => Quot.mk (RealRel (diagonal T)) ⟨n, z, t⟩)
      (congrArg (fun m => m x) (T.map_id (op (n, n))))
  · intro y
    induction y using Quot.ind with
    | mk y =>
    obtain ⟨p, z, t⟩ := y
    induction z using Quot.ind with
    | mk y =>
    obtain ⟨q, x, u⟩ := y
    obtain ⟨α, β, w, rfl, rfl⟩ := exists_simplex p.len q.len t u
    refine (congrArg Φ (hΨ p q x _ α β w)).trans ?_
    exact ι₃ (mk α) (mk β) x w

end OMA.P_mo_467372_c2

theorem OMA.solution : type_of% @OMA.S_mo_467372_c2.main := by
  intro T
  exact ⟨OMA.P_mo_467372_c2.part1 T, OMA.P_mo_467372_c2.rows_iso T,
    OMA.P_mo_467372_c2.rows_iso
      ((CategoryTheory.Prod.swap SimplexCategory SimplexCategory).op ⋙ T)⟩
