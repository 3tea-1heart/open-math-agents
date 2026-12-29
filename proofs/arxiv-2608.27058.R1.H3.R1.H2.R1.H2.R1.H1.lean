import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H2_R1_H2_R1

-- Step arxiv-2608.27058.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2608.27058.R1.H3.R1.H2.R1.H2.R1
-- Credit: @DavetheSlayer

namespace OMA.P_arxiv_2608_27058_R1_H3_R1_H2_R1_H2_R1_H1

open Finset OMA.S_arxiv_2608_27058

private def IsZigzag {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → (σ i < σ j ↔ Even i.val)

private instance {n : ℕ} : DecidablePred (@IsZigzag n) := by
  intro σ; unfold IsZigzag; infer_instance

private lemma zigzag_eq_card (n : ℕ) :
    zigzag n = (Finset.univ.filter (@IsZigzag n)).card := rfl

private lemma zigzag_zero : zigzag 0 = 1 := by
  rw [zigzag_eq_card]
  have h : Finset.univ.filter (@IsZigzag 0) = Finset.univ := by
    ext σ; simp [IsZigzag]
  rw [h, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

private def IsUpPrefix (n m : ℕ) (τ : Equiv.Perm (Fin n)) : Prop :=
  (∀ i : Fin n, i.val + 1 < m →
    ∀ j : Fin n, j.val = i.val + 1 → (τ i < τ j ↔ Even i.val)) ∧
  (∀ i : Fin n, m ≤ i.val →
    ∀ j : Fin n, j.val = i.val + 1 → τ i < τ j)

private def IsDownPrefix (n m : ℕ) (τ : Equiv.Perm (Fin n)) : Prop :=
  (∀ i : Fin n, i.val + 1 < m →
    ∀ j : Fin n, j.val = i.val + 1 → (τ i < τ j ↔ Even i.val)) ∧
  (∀ i : Fin n, m ≤ i.val →
    ∀ j : Fin n, j.val = i.val + 1 → τ j < τ i)

private instance (n m : ℕ) : DecidablePred (IsUpPrefix n m) := by
  intro τ; unfold IsUpPrefix; infer_instance

private instance (n m : ℕ) : DecidablePred (IsDownPrefix n m) := by
  intro τ; unfold IsDownPrefix; infer_instance

private lemma strictMono_of_step {n m : ℕ} {τ : Equiv.Perm (Fin n)}
    (hstep : ∀ i : Fin n, m ≤ i.val → ∀ j : Fin n, j.val = i.val + 1 → τ i < τ j)
    {a b : Fin n} (ha : m ≤ a.val) (hab : a < b) : τ a < τ b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  induction d generalizing b with
  | zero =>
    exact hstep a ha b (by omega)
  | succ d ih =>
    have hb' : a.val + d + 1 < n := by omega
    let c : Fin n := ⟨a.val + d + 1, hb'⟩
    have hac : a < c := by change a.val < a.val + d + 1; omega
    have h1 : τ a < τ c := ih hac rfl
    have h2 : τ c < τ b := hstep c (by change m ≤ a.val + d + 1; omega) b (by change b.val = (a.val + d + 1) + 1; omega)
    exact lt_trans h1 h2

private lemma strictAnti_of_step {n m : ℕ} {τ : Equiv.Perm (Fin n)}
    (hstep : ∀ i : Fin n, m ≤ i.val → ∀ j : Fin n, j.val = i.val + 1 → τ j < τ i)
    {a b : Fin n} (ha : m ≤ a.val) (hab : a < b) : τ b < τ a := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  induction d generalizing b with
  | zero =>
    exact hstep a ha b (by omega)
  | succ d ih =>
    have hb' : a.val + d + 1 < n := by omega
    let c : Fin n := ⟨a.val + d + 1, hb'⟩
    have hac : a < c := by change a.val < a.val + d + 1; omega
    have h1 : τ c < τ a := ih hac rfl
    have h2 : τ b < τ c := hstep c (by change m ≤ a.val + d + 1; omega) b (by change b.val = (a.val + d + 1) + 1; omega)
    exact lt_trans h2 h1

private lemma card_upPrefix (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter (IsUpPrefix n m)).card = n.choose m * zigzag m := by
  rw [zigzag_eq_card]
  have hcard_S : (Finset.powersetCard m (Finset.univ : Finset (Fin n))).card = n.choose m := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_S, ← Finset.card_product]
  refine Finset.card_bij
    (fun τ hτ =>
      ((Finset.univ.image (fun i : Fin m => τ ⟨i.val, by omega⟩)),
       Equiv.ofBijective
         (fun i : Fin m =>
           let S := Finset.univ.image (fun x : Fin m => τ ⟨x.val, by omega⟩)
           have hS : S.card = m := by
             rw [Finset.card_image_of_injective]
             · simp
             · intro x y hxy
               have := τ.injective hxy
               exact Fin.ext (by simpa using congrArg Fin.val this)
           (S.orderIsoOfFin hS).symm ⟨τ ⟨i.val, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
         (by
           have hinj : Function.Injective (fun i : Fin m =>
             let S := Finset.univ.image (fun x : Fin m => τ ⟨x.val, by omega⟩)
             have hS : S.card = m := by
               rw [Finset.card_image_of_injective]
               · simp
               · intro x y hxy
                 have := τ.injective hxy
                 exact Fin.ext (by simpa using congrArg Fin.val this)
             (S.orderIsoOfFin hS).symm ⟨τ ⟨i.val, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) := by
             intro x y hxy
             have h1 := OrderIso.injective _ hxy
             have h2 : τ ⟨x.val, by omega⟩ = τ ⟨y.val, by omega⟩ := congrArg Subtype.val h1
             have h3 := τ.injective h2
             exact Fin.ext (by simpa using congrArg Fin.val h3)
           exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)))
    ?_ ?_ ?_
  · intro τ hτ
    rw [Finset.mem_filter] at hτ
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter]
    have hS : (Finset.univ.image (fun x : Fin m => τ ⟨x.val, by omega⟩)).card = m := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro x y hxy
        have := τ.injective hxy
        exact Fin.ext (by simpa using congrArg Fin.val this)
    refine ⟨⟨Finset.subset_univ _, hS⟩, Finset.mem_univ _, ?_⟩
    intro i j hij
    change ((Finset.univ.image (fun x : Fin m => τ ⟨x.val, by omega⟩)).orderIsoOfFin hS).symm
        ⟨τ ⟨i.val, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ <
      ((Finset.univ.image (fun x : Fin m => τ ⟨x.val, by omega⟩)).orderIsoOfFin hS).symm
        ⟨τ ⟨j.val, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ ↔ Even i.val
    rw [OrderIso.lt_iff_lt]
    change τ ⟨i.val, by omega⟩ < τ ⟨j.val, by omega⟩ ↔ Even i.val
    exact hτ.2.1 ⟨i.val, by omega⟩ (by change i.val + 1 < m; omega) ⟨j.val, by omega⟩ hij
  · intro τ₁ hτ₁ τ₂ hτ₂ heq
    rw [Finset.mem_filter] at hτ₁ hτ₂
    have heqS : Finset.univ.image (fun x : Fin m => τ₁ ⟨x.val, by omega⟩) =
        Finset.univ.image (fun x : Fin m => τ₂ ⟨x.val, by omega⟩) := congrArg Prod.fst heq
    have heqσ := congrArg Prod.snd heq
    ext x
    by_cases hx : x.val < m
    · let i : Fin m := ⟨x.val, hx⟩
      have hi := congrArg (fun e : Equiv.Perm (Fin m) => e i) heqσ
      dsimp only [Equiv.ofBijective_apply] at hi
      have hS₁ : (Finset.univ.image (fun y : Fin m => τ₁ ⟨y.val, by omega⟩)).card = m := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val (τ₁.injective hab))
      have hS₂ : (Finset.univ.image (fun y : Fin m => τ₂ ⟨y.val, by omega⟩)).card = m := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val (τ₂.injective hab))
      have hval : ((Finset.univ.image (fun y : Fin m => τ₁ ⟨y.val, by omega⟩)).orderIsoOfFin hS₁
          ((Finset.univ.image (fun y : Fin m => τ₁ ⟨y.val, by omega⟩)).orderIsoOfFin hS₁ |>.symm
            ⟨τ₁ ⟨i.val, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)).val =
          ((Finset.univ.image (fun y : Fin m => τ₂ ⟨y.val, by omega⟩)).orderIsoOfFin hS₂
          ((Finset.univ.image (fun y : Fin m => τ₂ ⟨y.val, by omega⟩)).orderIsoOfFin hS₂ |>.symm
            ⟨τ₂ ⟨i.val, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)).val := by
        have hcast : ∀ (S₁ S₂ : Finset (Fin n)) (h1 : S₁.card = m) (h2 : S₂.card = m)
            (e : S₁ = S₂) (k₁ k₂ : Fin m), k₁ = k₂ → (S₁.orderIsoOfFin h1 k₁).val = (S₂.orderIsoOfFin h2 k₂).val := by
          rintro S₁ _ h1 h2 rfl k₁ _ rfl; rfl
        exact hcast _ _ hS₁ hS₂ heqS _ _ hi
      simp only [OrderIso.apply_symm_apply] at hval
      exact congrArg Fin.val hval
    · let S := Finset.univ.image (fun y : Fin m => τ₁ ⟨y.val, by omega⟩)
      have hmem_c : ∀ (τ : Equiv.Perm (Fin n))
          (hSτ : Finset.univ.image (fun y : Fin m => τ ⟨y.val, by omega⟩) = S)
          (y : Fin n), m ≤ y.val ↔ τ y ∈ Sᶜ := by
        intro τ hSτ y
        rw [Finset.mem_compl, ← hSτ, Finset.mem_image]
        constructor
        · rintro hy ⟨z, _, hz⟩
          have := congrArg Fin.val (τ.injective hz)
          dsimp at this; omega
        · intro hny
          by_contra hy
          exact hny ⟨⟨y.val, by omega⟩, Finset.mem_univ _, rfl⟩
      have hlt_eq : ∀ (τ : Equiv.Perm (Fin n)) (hup : IsUpPrefix n m τ)
          (hSτ : Finset.univ.image (fun y : Fin m => τ ⟨y.val, by omega⟩) = S)
          (y : Fin n) (hy : m ≤ y.val),
          (Sᶜ.filter (fun z => z < τ y)).card = y.val - m := by
        intro τ hup hSτ y hy
        have hbij : (Sᶜ.filter (fun z => z < τ y)).card =
            ((Finset.univ : Finset (Fin n)).filter (fun w => m ≤ w.val ∧ w.val < y.val)).card := by
          refine Finset.card_bij (fun z _ => τ.symm z) ?_ ?_ ?_
          · intro z hz
            rw [Finset.mem_filter] at hz ⊢
            refine ⟨Finset.mem_univ _, ?_, ?_⟩
            · exact (hmem_c τ hSτ (τ.symm z)).mpr (by simpa using hz.1)
            · by_contra hle
              have hle' : y ≤ τ.symm z := by change y.val ≤ (τ.symm z).val; omega
              rcases lt_or_eq_of_le hle' with hlt | rfl
              · have := strictMono_of_step hup.2 hy hlt
                simp at this; exact not_lt.mpr (le_of_lt this) hz.2
              · simp at hz
          · intro z₁ _ z₂ _ h; exact τ.symm.injective h
          · intro w hw
            rw [Finset.mem_filter] at hw
            refine ⟨τ w, ?_, τ.symm_apply_apply w⟩
            rw [Finset.mem_filter]
            exact ⟨(hmem_c τ hSτ w).mp hw.2.1, strictMono_of_step hup.2 hw.2.1 hw.2.2⟩
        rw [hbij]
        have hIco : ((Finset.univ : Finset (Fin n)).filter (fun w => m ≤ w.val ∧ w.val < y.val)).card =
            (Finset.Ico m y.val).card := by
          refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
          · intro w hw; rw [Finset.mem_filter] at hw; rw [Finset.mem_Ico]; exact hw.2
          · intro w₁ _ w₂ _ h; exact Fin.ext h
          · intro k hk; rw [Finset.mem_Ico] at hk
            exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1, hk.2⟩, rfl⟩
        rw [hIco, Nat.card_Ico]
      have h1 := hlt_eq τ₁ hτ₁.2 rfl x (by omega)
      have h2 := hlt_eq τ₂ hτ₂.2 heqS.symm x (by omega)
      have hmem1 : τ₁ x ∈ Sᶜ := (hmem_c τ₁ rfl x).mp (by omega)
      have hmem2 : τ₂ x ∈ Sᶜ := (hmem_c τ₂ heqS.symm x).mp (by omega)
      by_contra hne
      have hne' : τ₁ x ≠ τ₂ x := fun h => hne (congrArg Fin.val h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have hss : Sᶜ.filter (fun z => z < τ₁ x) ⊂ Sᶜ.filter (fun z => z < τ₂ x) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => by rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hlt⟩, ?_⟩
          intro heqf
          have : τ₁ x ∈ Sᶜ.filter (fun z => z < τ₁ x) := by
            rw [heqf, Finset.mem_filter]; exact ⟨hmem1, hlt⟩
          rw [Finset.mem_filter] at this; exact lt_irrefl _ this.2
        have := Finset.card_lt_card hss; omega
      · have hss : Sᶜ.filter (fun z => z < τ₂ x) ⊂ Sᶜ.filter (fun z => z < τ₁ x) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => by rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hlt⟩, ?_⟩
          intro heqf
          have : τ₂ x ∈ Sᶜ.filter (fun z => z < τ₂ x) := by
            rw [heqf, Finset.mem_filter]; exact ⟨hmem2, hlt⟩
          rw [Finset.mem_filter] at this; exact lt_irrefl _ this.2
        have := Finset.card_lt_card hss; omega
  · rintro ⟨S, σ⟩ hSσ
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter] at hSσ
    obtain ⟨⟨_, hS⟩, _, hσ⟩ := hSσ
    have hSc : Sᶜ.card = n - m := by
      rw [Finset.card_compl, Fintype.card_fin, hS]
    let f : Fin n → Fin n := fun x =>
      if hx : x.val < m then (S.orderIsoOfFin hS (σ ⟨x.val, hx⟩)).val
      else (Sᶜ.orderIsoOfFin hSc ⟨x.val - m, by omega⟩).val
    have hfinj : Function.Injective f := by
      intro x y hxy
      dsimp only [f] at hxy
      by_cases hx : x.val < m <;> by_cases hy : y.val < m
      · rw [dif_pos hx, dif_pos hy] at hxy
        have h1 := (S.orderIsoOfFin hS).injective (Subtype.ext hxy)
        have h2 := σ.injective h1
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      · rw [dif_pos hx, dif_neg hy] at hxy
        have h1 : (S.orderIsoOfFin hS (σ ⟨x.val, hx⟩)).val ∈ S := (S.orderIsoOfFin hS _).2
        have h2 : (Sᶜ.orderIsoOfFin hSc ⟨y.val - m, by omega⟩).val ∈ Sᶜ := (Sᶜ.orderIsoOfFin hSc _).2
        rw [← hxy, Finset.mem_compl] at h2; exact absurd h1 h2
      · rw [dif_neg hx, dif_pos hy] at hxy
        have h1 : (S.orderIsoOfFin hS (σ ⟨y.val, hy⟩)).val ∈ S := (S.orderIsoOfFin hS _).2
        have h2 : (Sᶜ.orderIsoOfFin hSc ⟨x.val - m, by omega⟩).val ∈ Sᶜ := (Sᶜ.orderIsoOfFin hSc _).2
        rw [hxy, Finset.mem_compl] at h2; exact absurd h1 h2
      · rw [dif_neg hx, dif_neg hy] at hxy
        have h1 := (Sᶜ.orderIsoOfFin hSc).injective (Subtype.ext hxy)
        have h2 : x.val - m = y.val - m := congrArg Fin.val h1
        exact Fin.ext (by omega)
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
    have hτS : Finset.univ.image (fun x : Fin m => τ ⟨x.val, by omega⟩) = S := by
      ext z
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, _, rfl⟩
        change (if hx : x.val < m then (S.orderIsoOfFin hS (σ ⟨x.val, hx⟩)).val else _) ∈ S
        rw [dif_pos x.isLt]
        exact (S.orderIsoOfFin hS _).2
      · intro hz
        let k := σ.symm ((S.orderIsoOfFin hS).symm ⟨z, hz⟩)
        refine ⟨k, Finset.mem_univ _, ?_⟩
        change (if hx : k.val < m then (S.orderIsoOfFin hS (σ ⟨k.val, hx⟩)).val else _) = z
        rw [dif_pos k.isLt]
        change (S.orderIsoOfFin hS (σ k)).val = z
        simp [k]
    refine ⟨τ, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i hi j hij
        change (if hx : i.val < m then _ else _) < (if hy : j.val < m then _ else _) ↔ Even i.val
        rw [dif_pos (by omega), dif_pos (by omega)]
        change (S.orderIsoOfFin hS (σ ⟨i.val, by omega⟩)) < (S.orderIsoOfFin hS (σ ⟨j.val, by omega⟩)) ↔ Even i.val
        rw [OrderIso.lt_iff_lt]
        exact hσ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
      · intro i hi j hij
        change (if hx : i.val < m then _ else _) < (if hy : j.val < m then _ else _)
        rw [dif_neg (by omega), dif_neg (by omega)]
        change (Sᶜ.orderIsoOfFin hSc ⟨i.val - m, by omega⟩) < (Sᶜ.orderIsoOfFin hSc ⟨j.val - m, by omega⟩)
        rw [OrderIso.lt_iff_lt]
        change i.val - m < j.val - m; omega
    · refine Prod.ext hτS ?_
      ext i
      dsimp only [Equiv.ofBijective_apply]
      have hcast : ∀ (S₁ S₂ : Finset (Fin n)) (h1 : S₁.card = m) (h2 : S₂.card = m)
          (e : S₁ = S₂) (x : S₁) (y : S₂), x.val = y.val →
          ((S₁.orderIsoOfFin h1).symm x).val = ((S₂.orderIsoOfFin h2).symm y).val := by
        rintro S₁ _ h1 h2 rfl x y hxy; rw [Subtype.ext hxy]
      refine (hcast _ S (by rw [hτS]; exact hS) hS hτS _ ⟨(S.orderIsoOfFin hS (σ i)).val, (S.orderIsoOfFin hS (σ i)).2⟩ ?_).trans ?_
      · change (if hx : i.val < m then (S.orderIsoOfFin hS (σ ⟨i.val, hx⟩)).val else _) = _
        rw [dif_pos i.isLt]
      · exact congrArg Fin.val ((S.orderIsoOfFin hS).symm_apply_apply (σ i))

private lemma card_downPrefix (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter (IsDownPrefix n m)).card = n.choose m * zigzag m := by
  rw [zigzag_eq_card]
  have hcard_S : (Finset.powersetCard m (Finset.univ : Finset (Fin n))).card = n.choose m := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_S, ← Finset.card_product]
  refine Finset.card_bij
    (fun τ hτ =>
      ((Finset.univ.image (fun i : Fin m => τ ⟨i.val, by omega⟩)),
       Equiv.ofBijective
         (fun i : Fin m =>
           let S := Finset.univ.image (fun x : Fin m => τ ⟨x.val, by omega⟩)
           have hS : S.card = m := by
             rw [Finset.card_image_of_injective]
             · simp
             · intro x y hxy; exact Fin.ext (by simpa using congrArg Fin.val (τ.injective hxy))
           (S.orderIsoOfFin hS).symm ⟨τ ⟨i.val, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
         (by
           have hinj : Function.Injective (fun i : Fin m =>
             let S := Finset.univ.image (fun x : Fin m => τ ⟨x.val, by omega⟩)
             have hS : S.card = m := by
               rw [Finset.card_image_of_injective]
               · simp
               · intro x y hxy; exact Fin.ext (by simpa using congrArg Fin.val (τ.injective hxy))
             (S.orderIsoOfFin hS).symm ⟨τ ⟨i.val, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) := by
             intro x y hxy
             have h1 := OrderIso.injective _ hxy
             exact Fin.ext (by simpa using congrArg Fin.val (τ.injective (congrArg Subtype.val h1)))
           exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)))
    ?_ ?_ ?_
  · intro τ hτ
    rw [Finset.mem_filter] at hτ
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter]
    have hS : (Finset.univ.image (fun x : Fin m => τ ⟨x.val, by omega⟩)).card = m := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro x y hxy; exact Fin.ext (by simpa using congrArg Fin.val (τ.injective hxy))
    refine ⟨⟨Finset.subset_univ _, hS⟩, Finset.mem_univ _, ?_⟩
    intro i j hij
    change ((Finset.univ.image (fun x : Fin m => τ ⟨x.val, by omega⟩)).orderIsoOfFin hS).symm
        ⟨τ ⟨i.val, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ <
      ((Finset.univ.image (fun x : Fin m => τ ⟨x.val, by omega⟩)).orderIsoOfFin hS).symm
        ⟨τ ⟨j.val, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ ↔ Even i.val
    rw [OrderIso.lt_iff_lt]
    change τ ⟨i.val, by omega⟩ < τ ⟨j.val, by omega⟩ ↔ Even i.val
    exact hτ.2.1 ⟨i.val, by omega⟩ (by change i.val + 1 < m; omega) ⟨j.val, by omega⟩ hij
  · intro τ₁ hτ₁ τ₂ hτ₂ heq
    rw [Finset.mem_filter] at hτ₁ hτ₂
    have heqS : Finset.univ.image (fun x : Fin m => τ₁ ⟨x.val, by omega⟩) =
        Finset.univ.image (fun x : Fin m => τ₂ ⟨x.val, by omega⟩) := congrArg Prod.fst heq
    have heqσ := congrArg Prod.snd heq
    ext x
    by_cases hx : x.val < m
    · let i : Fin m := ⟨x.val, hx⟩
      have hi := congrArg (fun e : Equiv.Perm (Fin m) => e i) heqσ
      dsimp only [Equiv.ofBijective_apply] at hi
      have hS₁ : (Finset.univ.image (fun y : Fin m => τ₁ ⟨y.val, by omega⟩)).card = m := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val (τ₁.injective hab))
      have hS₂ : (Finset.univ.image (fun y : Fin m => τ₂ ⟨y.val, by omega⟩)).card = m := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val (τ₂.injective hab))
      have hval : ((Finset.univ.image (fun y : Fin m => τ₁ ⟨y.val, by omega⟩)).orderIsoOfFin hS₁
          ((Finset.univ.image (fun y : Fin m => τ₁ ⟨y.val, by omega⟩)).orderIsoOfFin hS₁ |>.symm
            ⟨τ₁ ⟨i.val, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)).val =
          ((Finset.univ.image (fun y : Fin m => τ₂ ⟨y.val, by omega⟩)).orderIsoOfFin hS₂
          ((Finset.univ.image (fun y : Fin m => τ₂ ⟨y.val, by omega⟩)).orderIsoOfFin hS₂ |>.symm
            ⟨τ₂ ⟨i.val, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)).val := by
        have hcast : ∀ (S₁ S₂ : Finset (Fin n)) (h1 : S₁.card = m) (h2 : S₂.card = m)
            (e : S₁ = S₂) (k₁ k₂ : Fin m), k₁ = k₂ → (S₁.orderIsoOfFin h1 k₁).val = (S₂.orderIsoOfFin h2 k₂).val := by
          rintro S₁ _ h1 h2 rfl k₁ _ rfl; rfl
        exact hcast _ _ hS₁ hS₂ heqS _ _ hi
      simp only [OrderIso.apply_symm_apply] at hval
      exact congrArg Fin.val hval
    · let S := Finset.univ.image (fun y : Fin m => τ₁ ⟨y.val, by omega⟩)
      have hmem_c : ∀ (τ : Equiv.Perm (Fin n))
          (hSτ : Finset.univ.image (fun y : Fin m => τ ⟨y.val, by omega⟩) = S)
          (y : Fin n), m ≤ y.val ↔ τ y ∈ Sᶜ := by
        intro τ hSτ y
        rw [Finset.mem_compl, ← hSτ, Finset.mem_image]
        constructor
        · rintro hy ⟨z, _, hz⟩
          have := congrArg Fin.val (τ.injective hz); dsimp at this; omega
        · intro hny; by_contra hy; exact hny ⟨⟨y.val, by omega⟩, Finset.mem_univ _, rfl⟩
      have hgt_eq : ∀ (τ : Equiv.Perm (Fin n)) (hdn : IsDownPrefix n m τ)
          (hSτ : Finset.univ.image (fun y : Fin m => τ ⟨y.val, by omega⟩) = S)
          (y : Fin n) (hy : m ≤ y.val),
          (Sᶜ.filter (fun z => τ y < z)).card = y.val - m := by
        intro τ hdn hSτ y hy
        have hbij : (Sᶜ.filter (fun z => τ y < z)).card =
            ((Finset.univ : Finset (Fin n)).filter (fun w => m ≤ w.val ∧ w.val < y.val)).card := by
          refine Finset.card_bij (fun z _ => τ.symm z) ?_ ?_ ?_
          · intro z hz
            rw [Finset.mem_filter] at hz ⊢
            refine ⟨Finset.mem_univ _, (hmem_c τ hSτ (τ.symm z)).mpr (by simpa using hz.1), ?_⟩
            by_contra hle
            have hle' : y ≤ τ.symm z := by change y.val ≤ (τ.symm z).val; omega
            rcases lt_or_eq_of_le hle' with hlt | rfl
            · have := strictAnti_of_step hdn.2 hy hlt
              simp at this; exact not_lt.mpr (le_of_lt this) hz.2
            · simp at hz
          · intro z₁ _ z₂ _ h; exact τ.symm.injective h
          · intro w hw
            rw [Finset.mem_filter] at hw
            refine ⟨τ w, ?_, τ.symm_apply_apply w⟩
            rw [Finset.mem_filter]
            exact ⟨(hmem_c τ hSτ w).mp hw.2.1, strictAnti_of_step hdn.2 hw.2.1 hw.2.2⟩
        rw [hbij]
        have hIco : ((Finset.univ : Finset (Fin n)).filter (fun w => m ≤ w.val ∧ w.val < y.val)).card =
            (Finset.Ico m y.val).card := by
          refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
          · intro w hw; rw [Finset.mem_filter] at hw; rw [Finset.mem_Ico]; exact hw.2
          · intro w₁ _ w₂ _ h; exact Fin.ext h
          · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1, hk.2⟩, rfl⟩
        rw [hIco, Nat.card_Ico]
      have h1 := hgt_eq τ₁ hτ₁.2 rfl x (by omega)
      have h2 := hgt_eq τ₂ hτ₂.2 heqS.symm x (by omega)
      have hmem1 : τ₁ x ∈ Sᶜ := (hmem_c τ₁ rfl x).mp (by omega)
      have hmem2 : τ₂ x ∈ Sᶜ := (hmem_c τ₂ heqS.symm x).mp (by omega)
      by_contra hne
      have hne' : τ₁ x ≠ τ₂ x := fun h => hne (congrArg Fin.val h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have hss : Sᶜ.filter (fun z => τ₂ x < z) ⊂ Sᶜ.filter (fun z => τ₁ x < z) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => by rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hlt hz.2⟩, ?_⟩
          intro heqf
          have : τ₂ x ∈ Sᶜ.filter (fun z => τ₂ x < z) := by
            rw [heqf, Finset.mem_filter]; exact ⟨hmem2, hlt⟩
          rw [Finset.mem_filter] at this; exact lt_irrefl _ this.2
        have := Finset.card_lt_card hss; omega
      · have hss : Sᶜ.filter (fun z => τ₁ x < z) ⊂ Sᶜ.filter (fun z => τ₂ x < z) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => by rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hlt hz.2⟩, ?_⟩
          intro heqf
          have : τ₁ x ∈ Sᶜ.filter (fun z => τ₁ x < z) := by
            rw [heqf, Finset.mem_filter]; exact ⟨hmem1, hlt⟩
          rw [Finset.mem_filter] at this; exact lt_irrefl _ this.2
        have := Finset.card_lt_card hss; omega
  · rintro ⟨S, σ⟩ hSσ
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter] at hSσ
    obtain ⟨⟨_, hS⟩, _, hσ⟩ := hSσ
    have hSc : Sᶜ.card = n - m := by
      rw [Finset.card_compl, Fintype.card_fin, hS]
    let f : Fin n → Fin n := fun x =>
      if hx : x.val < m then (S.orderIsoOfFin hS (σ ⟨x.val, hx⟩)).val
      else (Sᶜ.orderIsoOfFin hSc (Fin.rev ⟨x.val - m, by omega⟩)).val
    have hfinj : Function.Injective f := by
      intro x y hxy
      dsimp only [f] at hxy
      by_cases hx : x.val < m <;> by_cases hy : y.val < m
      · rw [dif_pos hx, dif_pos hy] at hxy
        exact Fin.ext (by simpa using congrArg Fin.val (σ.injective ((S.orderIsoOfFin hS).injective (Subtype.ext hxy))))
      · rw [dif_pos hx, dif_neg hy] at hxy
        have h1 := (S.orderIsoOfFin hS (σ ⟨x.val, hx⟩)).2
        have h2 := (Sᶜ.orderIsoOfFin hSc (Fin.rev ⟨y.val - m, by omega⟩)).2
        rw [← hxy, Finset.mem_compl] at h2; exact absurd h1 h2
      · rw [dif_neg hx, dif_pos hy] at hxy
        have h1 := (S.orderIsoOfFin hS (σ ⟨y.val, hy⟩)).2
        have h2 := (Sᶜ.orderIsoOfFin hSc (Fin.rev ⟨x.val - m, by omega⟩)).2
        rw [hxy, Finset.mem_compl] at h2; exact absurd h1 h2
      · rw [dif_neg hx, dif_neg hy] at hxy
        have h1 := Fin.rev_injective ((Sᶜ.orderIsoOfFin hSc).injective (Subtype.ext hxy))
        have h2 : x.val - m = y.val - m := congrArg Fin.val h1
        exact Fin.ext (by omega)
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
    have hτS : Finset.univ.image (fun x : Fin m => τ ⟨x.val, by omega⟩) = S := by
      ext z
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, _, rfl⟩
        change (if hx : x.val < m then (S.orderIsoOfFin hS (σ ⟨x.val, hx⟩)).val else _) ∈ S
        rw [dif_pos x.isLt]; exact (S.orderIsoOfFin hS _).2
      · intro hz
        let k := σ.symm ((S.orderIsoOfFin hS).symm ⟨z, hz⟩)
        refine ⟨k, Finset.mem_univ _, ?_⟩
        change (if hx : k.val < m then (S.orderIsoOfFin hS (σ ⟨k.val, hx⟩)).val else _) = z
        rw [dif_pos k.isLt]; change (S.orderIsoOfFin hS (σ k)).val = z; simp [k]
    refine ⟨τ, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i hi j hij
        change (if hx : i.val < m then _ else _) < (if hy : j.val < m then _ else _) ↔ Even i.val
        rw [dif_pos (by omega), dif_pos (by omega)]
        change (S.orderIsoOfFin hS (σ ⟨i.val, by omega⟩)) < (S.orderIsoOfFin hS (σ ⟨j.val, by omega⟩)) ↔ Even i.val
        rw [OrderIso.lt_iff_lt]
        exact hσ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
      · intro i hi j hij
        change (if hx : j.val < m then _ else _) < (if hy : i.val < m then _ else _)
        rw [dif_neg (by omega), dif_neg (by omega)]
        change (Sᶜ.orderIsoOfFin hSc (Fin.rev ⟨j.val - m, by omega⟩)) < (Sᶜ.orderIsoOfFin hSc (Fin.rev ⟨i.val - m, by omega⟩))
        rw [OrderIso.lt_iff_lt]
        change (n - m) - (j.val - m + 1) < (n - m) - (i.val - m + 1); omega
    · refine Prod.ext hτS ?_
      ext i
      dsimp only [Equiv.ofBijective_apply]
      have hcast : ∀ (S₁ S₂ : Finset (Fin n)) (h1 : S₁.card = m) (h2 : S₂.card = m)
          (e : S₁ = S₂) (x : S₁) (y : S₂), x.val = y.val →
          ((S₁.orderIsoOfFin h1).symm x).val = ((S₂.orderIsoOfFin h2).symm y).val := by
        rintro S₁ _ h1 h2 rfl x y hxy; rw [Subtype.ext hxy]
      refine (hcast _ S (by rw [hτS]; exact hS) hS hτS _ ⟨(S.orderIsoOfFin hS (σ i)).val, (S.orderIsoOfFin hS (σ i)).2⟩ ?_).trans ?_
      · change (if hx : i.val < m then (S.orderIsoOfFin hS (σ ⟨i.val, hx⟩)).val else _) = _
        rw [dif_pos i.isLt]
      · exact congrArg Fin.val ((S.orderIsoOfFin hS).symm_apply_apply (σ i))

-- Even linear recurrence for Euler zigzag numbers
private lemma zigzag_even_rec {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ j * ((2 * k).choose (2 * j) : ℤ) * (zigzag (2 * j) : ℤ) = 0 := by
  have hrew : ∀ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ j * ((2 * k).choose (2 * j) : ℤ) * (zigzag (2 * j) : ℤ) =
        ∑ τ : Equiv.Perm (Fin (2 * k)), if IsUpPrefix (2 * k) (2 * j) τ then (-1 : ℤ) ^ j else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_upPrefix (2 * k) (2 * j) (by omega)]
    push_cast; ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro τ _
  by_cases hne : ∃ j ∈ Finset.range (k + 1), IsUpPrefix (2 * k) (2 * j) τ
  · classical
    let S := (Finset.range (k + 1)).filter (fun j => IsUpPrefix (2 * k) (2 * j) τ)
    have hSne : S.Nonempty := by
      obtain ⟨j, hj, hP⟩ := hne; exact ⟨j, Finset.mem_filter.mpr ⟨hj, hP⟩⟩
    let j₀ := S.min' hSne
    have hj₀S : j₀ ∈ S := Finset.min'_mem S hSne
    have hj₀ := Finset.mem_filter.mp hj₀S
    have hj₀_le : ∀ j ∈ S, j₀ ≤ j := fun j hj => Finset.min'_le S j hj
    have hj₀_lt : j₀ < k := by
      by_contra hge
      have heq : j₀ = k := by have := Finset.mem_range.mp hj₀.1; omega
      have hk1 : k - 1 ∈ S := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_, ?_⟩
        · intro i hi j hij; exact hj₀.2.1 i (by omega) j hij
        · intro i hi j hij
          have hev : Even i.val := by
            have := j.isLt; exact ⟨k - 1, by omega⟩
          exact (hj₀.2.1 i (by omega) j hij).mpr hev
      have := hj₀_le (k - 1) hk1; omega
    have hj₁S : j₀ + 1 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_, ?_⟩
      · intro i hi j hij
        by_cases hi1 : i.val + 1 < 2 * j₀
        · exact hj₀.2.1 i hi1 j hij
        · by_cases hi2 : i.val = 2 * j₀
          · constructor
            · intro _; exact ⟨j₀, by omega⟩
            · intro _; exact hj₀.2.2 i (by omega) j hij
          · have hj₀_pos : 1 ≤ j₀ := by omega
            have hodd : ¬ Even i.val := by
              rw [Nat.not_even_iff_odd]; exact ⟨j₀ - 1, by omega⟩
            have hgt : ¬ (τ i < τ j) := by
              intro hlt
              have hprev : j₀ - 1 ∈ S := by
                rw [Finset.mem_filter, Finset.mem_range]
                refine ⟨by omega, ?_, ?_⟩
                · intro a ha b hab; exact hj₀.2.1 a (by omega) b hab
                · intro a ha b hab
                  by_cases ha1 : 2 * j₀ ≤ a.val
                  · exact hj₀.2.2 a ha1 b hab
                  · by_cases ha2 : a.val = 2 * j₀ - 1
                    · have hai : a = i := Fin.ext (by omega)
                      have hbj : b = j := Fin.ext (by omega)
                      rwa [hai, hbj]
                    · have hev : Even a.val := ⟨j₀ - 1, by omega⟩
                      exact (hj₀.2.1 a (by omega) b hab).mpr hev
              have := hj₀_le (j₀ - 1) hprev; omega
            simp [hodd, hgt]
      · intro i hi j hij; exact hj₀.2.2 i (by omega) j hij
    have hSeq : S = {j₀, j₀ + 1} := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hj
        have hle := hj₀_le j hj
        by_contra hnot
        have hge2 : j₀ + 2 ≤ j := by omega
        have hjP := (Finset.mem_filter.mp hj).2
        have hlt1 : 2 * j₀ + 2 < 2 * k := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
        let a : Fin (2 * k) := ⟨2 * j₀ + 1, by omega⟩
        let b : Fin (2 * k) := ⟨2 * j₀ + 2, hlt1⟩
        have hup : τ a < τ b := hj₀.2.2 a (by change 2 * j₀ ≤ 2 * j₀ + 1; omega) b rfl
        have hdn : ¬ (τ a < τ b) := by
          intro h
          have hev := (hjP.1 a (by change 2 * j₀ + 1 + 1 < 2 * j; omega) b rfl).mp h
          obtain ⟨t, ht⟩ := hev; change 2 * j₀ + 1 = t + t at ht; omega
        exact hdn hup
      · rintro (rfl | rfl); exact hj₀S; exact hj₁S
    rw [← Finset.sum_filter, show (Finset.range (k + 1)).filter (fun j => IsUpPrefix (2 * k) (2 * j) τ) = S from rfl,
      hSeq, Finset.sum_pair (by omega : j₀ ≠ j₀ + 1)]
    rw [pow_succ]; ring
  · apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg (fun h => hne ⟨j, hj, h⟩)]

-- Odd linear recurrence for Euler zigzag numbers
private lemma zigzag_odd_rec (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ j * ((2 * k + 1).choose (2 * j + 1) : ℤ) * (zigzag (2 * j + 1) : ℤ) = 1 := by
  have hrew : ∀ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ j * ((2 * k + 1).choose (2 * j + 1) : ℤ) * (zigzag (2 * j + 1) : ℤ) =
        ∑ τ : Equiv.Perm (Fin (2 * k + 1)), if IsDownPrefix (2 * k + 1) (2 * j + 1) τ then (-1 : ℤ) ^ j else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_downPrefix (2 * k + 1) (2 * j + 1) (by omega)]
    push_cast; ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  let revPerm : Equiv.Perm (Fin (2 * k + 1)) :=
    Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Finite.injective_iff_surjective.mp Fin.rev_injective⟩
  have hrev_only : ∀ j ∈ Finset.range (k + 1),
      IsDownPrefix (2 * k + 1) (2 * j + 1) revPerm ↔ j = 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    constructor
    · intro hP
      by_contra hne
      have h0lt : 0 + 1 < 2 * j + 1 := by omega
      have hlt : revPerm ⟨0, by omega⟩ < revPerm ⟨1, by omega⟩ :=
        (hP.1 ⟨0, by omega⟩ h0lt ⟨1, by omega⟩ rfl).mpr ⟨0, rfl⟩
      change (2 * k + 1) - (0 + 1) < (2 * k + 1) - (1 + 1) at hlt
      omega
    · rintro rfl
      refine ⟨fun i hi => by omega, fun i _ j hij => ?_⟩
      change (2 * k + 1) - (j.val + 1) < (2 * k + 1) - (i.val + 1)
      have := j.isLt; omega
  have hsum_rev : (∑ j ∈ Finset.range (k + 1), if IsDownPrefix (2 * k + 1) (2 * j + 1) revPerm then (-1 : ℤ) ^ j else 0) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [(hrev_only 0 (Finset.mem_range.mpr (by omega))).mpr rfl]
    · intro j hj hne; rw [if_neg (fun h => hne ((hrev_only j hj).mp h))]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ revPerm), hsum_rev]
  suffices h0 : (∑ τ ∈ Finset.univ.erase revPerm,
      ∑ j ∈ Finset.range (k + 1), if IsDownPrefix (2 * k + 1) (2 * j + 1) τ then (-1 : ℤ) ^ j else 0) = 0 by
    omega
  apply Finset.sum_eq_zero
  intro τ hτ
  have hne_rev : τ ≠ revPerm := (Finset.mem_erase.mp hτ).1
  by_cases hne : ∃ j ∈ Finset.range (k + 1), IsDownPrefix (2 * k + 1) (2 * j + 1) τ
  · classical
    let S := (Finset.range (k + 1)).filter (fun j => IsDownPrefix (2 * k + 1) (2 * j + 1) τ)
    have hSne : S.Nonempty := by
      obtain ⟨j, hj, hP⟩ := hne; exact ⟨j, Finset.mem_filter.mpr ⟨hj, hP⟩⟩
    let j₀ := S.min' hSne
    have hj₀S : j₀ ∈ S := Finset.min'_mem S hSne
    have hj₀ := Finset.mem_filter.mp hj₀S
    have hj₀_le : ∀ j ∈ S, j₀ ≤ j := fun j hj => Finset.min'_le S j hj
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      subst hk0'
      apply hne_rev
      ext x; have h1 := (τ x).isLt; have h2 := (revPerm x).isLt; omega
    have hj₀_lt : j₀ < k := by
      by_contra hge
      have heq : j₀ = k := by have := Finset.mem_range.mp hj₀.1; omega
      have hk1 : k - 1 ∈ S := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_, ?_⟩
        · intro i hi j hij; exact hj₀.2.1 i (by omega) j hij
        · intro i hi j hij
          have hodd : ¬ Even i.val := by
            rw [Nat.not_even_iff_odd]; have := j.isLt; exact ⟨k - 1, by omega⟩
          have hnotlt : ¬ (τ i < τ j) := fun h => hodd ((hj₀.2.1 i (by omega) j hij).mp h)
          have hne_ij : τ i ≠ τ j := fun h => by
            have := congrArg Fin.val (τ.injective h); omega
          exact lt_of_le_of_ne (not_lt.mp hnotlt) (Ne.symm hne_ij)
      have := hj₀_le (k - 1) hk1; omega
    have hj₁S : j₀ + 1 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_, ?_⟩
      · intro i hi j hij
        by_cases hi1 : i.val + 1 < 2 * j₀ + 1
        · exact hj₀.2.1 i hi1 j hij
        · by_cases hi2 : i.val = 2 * j₀ + 1
          · have hodd : ¬ Even i.val := by rw [Nat.not_even_iff_odd]; exact ⟨j₀, by omega⟩
            have hgt : τ j < τ i := hj₀.2.2 i (by omega) j hij
            have hnotlt : ¬ (τ i < τ j) := not_lt.mpr (le_of_lt hgt)
            simp [hodd, hnotlt]
          · have hev : Even i.val := ⟨j₀, by omega⟩
            have hlt : τ i < τ j := by
              by_contra hnotlt
              have hne_ij : τ i ≠ τ j := fun h => by
                have := congrArg Fin.val (τ.injective h); omega
              have hgt : τ j < τ i := lt_of_le_of_ne (not_lt.mp hnotlt) (Ne.symm hne_ij)
              by_cases hj0 : j₀ = 0
              · have hall : ∀ a : Fin (2 * k + 1), 0 ≤ a.val →
                    ∀ b : Fin (2 * k + 1), b.val = a.val + 1 → τ b < τ a := by
                  intro a _ b hab
                  by_cases ha0 : a.val = 0
                  · have hai : a = i := Fin.ext (by omega)
                    have hbj : b = j := Fin.ext (by omega)
                    rwa [hai, hbj]
                  · exact hj₀.2.2 a (by omega) b hab
                apply hne_rev
                have hcard : ∀ x : Fin (2 * k + 1),
                    ((Finset.univ : Finset (Fin (2 * k + 1))).filter (fun z => τ x < z)).card = x.val := by
                  intro x
                  have hbij : ((Finset.univ : Finset (Fin (2 * k + 1))).filter (fun z => τ x < z)).card =
                      ((Finset.univ : Finset (Fin (2 * k + 1))).filter (fun w => w.val < x.val)).card := by
                    refine Finset.card_bij (fun z _ => τ.symm z) ?_ ?_ ?_
                    · intro z hz; rw [Finset.mem_filter] at hz ⊢
                      refine ⟨Finset.mem_univ _, ?_⟩
                      by_contra hle
                      have hle' : x ≤ τ.symm z := by change x.val ≤ (τ.symm z).val; omega
                      rcases lt_or_eq_of_le hle' with hlt' | rfl
                      · have := strictAnti_of_step hall (Nat.zero_le _) hlt'
                        simp at this; exact not_lt.mpr (le_of_lt this) hz.2
                      · simp at hz
                    · intro z₁ _ z₂ _ h; exact τ.symm.injective h
                    · intro w hw; rw [Finset.mem_filter] at hw
                      exact ⟨τ w, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, strictAnti_of_step hall (Nat.zero_le _) hw.2⟩, τ.symm_apply_apply w⟩
                  rw [hbij]
                  have : ((Finset.univ : Finset (Fin (2 * k + 1))).filter (fun w => w.val < x.val)).card = (Finset.range x.val).card := by
                    refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
                    · intro w hw; rw [Finset.mem_filter] at hw; rw [Finset.mem_range]; exact hw.2
                    · intro w₁ _ w₂ _ h; exact Fin.ext h
                    · intro m hm; rw [Finset.mem_range] at hm; exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
                  rw [this, Finset.card_range]
                ext x
                have hx := hcard x
                have hgt_cnt : ((Finset.univ : Finset (Fin (2 * k + 1))).filter (fun z => τ x < z)).card =
                    (2 * k + 1) - ((τ x).val + 1) := by
                  have : ((Finset.univ : Finset (Fin (2 * k + 1))).filter (fun z => τ x < z)).card =
                      (Finset.Ico ((τ x).val + 1) (2 * k + 1)).card := by
                    refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
                    · intro z hz; rw [Finset.mem_filter] at hz; rw [Finset.mem_Ico]; exact ⟨hz.2, z.isLt⟩
                    · intro z₁ _ z₂ _ h; exact Fin.ext h
                    · intro m hm; rw [Finset.mem_Ico] at hm; exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
                  rw [this, Nat.card_Ico]
                change (τ x).val = (2 * k + 1) - (x.val + 1)
                have := (τ x).isLt; omega
              · have hprev : j₀ - 1 ∈ S := by
                  rw [Finset.mem_filter, Finset.mem_range]
                  refine ⟨by omega, ?_, ?_⟩
                  · intro a ha b hab; exact hj₀.2.1 a (by omega) b hab
                  · intro a ha b hab
                    by_cases ha1 : 2 * j₀ + 1 ≤ a.val
                    · exact hj₀.2.2 a ha1 b hab
                    · by_cases ha2 : a.val = 2 * j₀
                      · have hai : a = i := Fin.ext (by omega)
                        have hbj : b = j := Fin.ext (by omega)
                        rwa [hai, hbj]
                      · have hodd : ¬ Even a.val := by rw [Nat.not_even_iff_odd]; exact ⟨j₀ - 1, by omega⟩
                        have hnotlt' : ¬ (τ a < τ b) := fun h => hodd ((hj₀.2.1 a (by omega) b hab).mp h)
                        have hne_ab : τ a ≠ τ b := fun h => by
                          have := congrArg Fin.val (τ.injective h); omega
                        exact lt_of_le_of_ne (not_lt.mp hnotlt') (Ne.symm hne_ab)
                have := hj₀_le (j₀ - 1) hprev; omega
            simp [hev, hlt]
      · intro i hi j hij; exact hj₀.2.2 i (by omega) j hij
    have hSeq : S = {j₀, j₀ + 1} := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hj
        have hle := hj₀_le j hj
        by_contra hnot
        have hge2 : j₀ + 2 ≤ j := by omega
        have hjP := (Finset.mem_filter.mp hj).2
        have hlt1 : 2 * j₀ + 3 < 2 * k + 1 := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
        let a : Fin (2 * k + 1) := ⟨2 * j₀ + 2, by omega⟩
        let b : Fin (2 * k + 1) := ⟨2 * j₀ + 3, hlt1⟩
        have hdn : τ b < τ a := hj₀.2.2 a (by change 2 * j₀ + 1 ≤ 2 * j₀ + 2; omega) b rfl
        have hup : τ a < τ b := (hjP.1 a (by change 2 * j₀ + 2 + 1 < 2 * j + 1; omega) b rfl).mpr ⟨j₀ + 1, by change 2 * j₀ + 2 = _; omega⟩
        exact lt_asymm hdn hup
      · rintro (rfl | rfl); exact hj₀S; exact hj₁S
    rw [← Finset.sum_filter, show (Finset.range (k + 1)).filter (fun j => IsDownPrefix (2 * k + 1) (2 * j + 1) τ) = S from rfl,
      hSeq, Finset.sum_pair (by omega : j₀ ≠ j₀ + 1)]
    rw [pow_succ]; ring
  · apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg (fun h => hne ⟨j, hj, h⟩)]

-- Telescoping binomial identities in ZMod (p ^ 2)

private lemma two_mul_cancel_zmod {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    {x y : ZMod (p ^ 2)} (h : (2 : ZMod (p ^ 2)) * x = (2 : ZMod (p ^ 2)) * y) : x = y := by
  have hcop : Nat.Coprime 2 (p ^ 2) := by
    refine Nat.Coprime.pow_right 2 ?_
    exact (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hu : IsUnit (2 : ZMod (p ^ 2)) := (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr hcop
  exact hu.mul_left_cancel h

private lemma binomial_even_sum {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    2 * ∑ j ∈ Finset.range (k + 1), ((2 * k).choose (2 * j) : R) * x ^ (2 * j) =
      (x + 1) ^ (2 * k) + (x - 1) ^ (2 * k) := by
  rw [add_pow, sub_eq_add_neg, add_pow, ← Finset.sum_add_distrib]
  have hsplit : ∑ i ∈ Finset.range (2 * k + 1),
      (x ^ i * 1 ^ (2 * k - i) * ((2 * k).choose i : R) +
       x ^ i * (-1) ^ (2 * k - i) * ((2 * k).choose i : R)) =
      ∑ j ∈ Finset.range (k + 1), 2 * (((2 * k).choose (2 * j) : R) * x ^ (2 * j)) := by
    have hsub : ∀ i ∈ Finset.range (2 * k + 1),
        x ^ i * 1 ^ (2 * k - i) * ((2 * k).choose i : R) +
        x ^ i * (-1) ^ (2 * k - i) * ((2 * k).choose i : R) =
        if Even i then 2 * (((2 * k).choose i : R) * x ^ i) else 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [one_pow, mul_one]
      by_cases hev_i : Even i
      · rw [if_pos hev_i]
        have hev : Even (2 * k - i) := by obtain ⟨t, rfl⟩ := hev_i; exact ⟨k - t, by omega⟩
        rw [hev.neg_one_pow]; ring
      · rw [if_neg hev_i]
        have hodd : Odd (2 * k - i) := by
          rw [Nat.not_even_iff_odd] at hev_i; obtain ⟨t, rfl⟩ := hev_i; exact ⟨k - t - 1, by omega⟩
        rw [hodd.neg_one_pow]; ring
    rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
    refine (Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_).symm
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, ⟨j, by omega⟩⟩
    · intro j₁ _ j₂ _ h; omega
    · intro i hi; rw [Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨t, rfl⟩ := hi.2
      exact ⟨t, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; rfl
  rw [hsplit, ← Finset.mul_sum]

private lemma binomial_odd_sum {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    2 * ∑ j ∈ Finset.range (k + 1), ((2 * k + 1).choose (2 * j + 1) : R) * x ^ (2 * j + 1) =
      (x + 1) ^ (2 * k + 1) + (x - 1) ^ (2 * k + 1) := by
  rw [add_pow, sub_eq_add_neg, add_pow, ← Finset.sum_add_distrib]
  have hsplit : ∑ i ∈ Finset.range (2 * k + 2),
      (x ^ i * 1 ^ (2 * k + 1 - i) * ((2 * k + 1).choose i : R) +
       x ^ i * (-1) ^ (2 * k + 1 - i) * ((2 * k + 1).choose i : R)) =
      ∑ j ∈ Finset.range (k + 1), 2 * (((2 * k + 1).choose (2 * j + 1) : R) * x ^ (2 * j + 1)) := by
    have hsub : ∀ i ∈ Finset.range (2 * k + 2),
        x ^ i * 1 ^ (2 * k + 1 - i) * ((2 * k + 1).choose i : R) +
        x ^ i * (-1) ^ (2 * k + 1 - i) * ((2 * k + 1).choose i : R) =
        if Odd i then 2 * (((2 * k + 1).choose i : R) * x ^ i) else 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [one_pow, mul_one]
      by_cases hodd_i : Odd i
      · rw [if_pos hodd_i]
        have hev : Even (2 * k + 1 - i) := by obtain ⟨t, rfl⟩ := hodd_i; exact ⟨k - t, by omega⟩
        rw [hev.neg_one_pow]; ring
      · rw [if_neg hodd_i]
        have hodd : Odd (2 * k + 1 - i) := by
          rw [Nat.not_odd_iff_even] at hodd_i; obtain ⟨t, rfl⟩ := hodd_i; exact ⟨k - t, by omega⟩
        rw [hodd.neg_one_pow]; ring
    rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
    refine (Finset.sum_bij (fun j _ => 2 * j + 1) ?_ ?_ ?_ ?_).symm
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, ⟨j, by omega⟩⟩
    · intro j₁ _ j₂ _ h; omega
    · intro i hi; rw [Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨t, rfl⟩ := hi.2
      exact ⟨t, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; rfl
  rw [hsplit, ← Finset.mul_sum]

private lemma alt_telescope {R : Type*} [CommRing R] (f : ℕ → R) (m : ℕ) :
    ∑ r ∈ Finset.range m, (-1 : R) ^ r * (f (r + 1) + f r) =
      f 0 - (-1 : R) ^ m * f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma even_zigzag_mod_p2 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∀ k : ℕ, (-1 : ZMod (p ^ 2)) ^ k * (zigzag (2 * k) : ZMod (p ^ 2)) =
      ∑ r ∈ Finset.range (p ^ 2), (-1 : ZMod (p ^ 2)) ^ r * ((2 * r + 1 : ℕ) : ZMod (p ^ 2)) ^ (2 * k) := by
  have hp_odd : Odd (p ^ 2) := (hp.odd_of_ne_two (by omega)).pow
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      simp only [pow_zero, one_mul, mul_zero, zigzag_zero, Nat.cast_one]
      have h1 : ∑ r ∈ Finset.range (p ^ 2), (-1 : ZMod (p ^ 2)) ^ r = 1 := by
        have ht := alt_telescope (fun _ : ℕ => (1 : ZMod (p ^ 2))) (p ^ 2)
        have h2 : (2 : ZMod (p ^ 2)) * ∑ r ∈ Finset.range (p ^ 2), (-1 : ZMod (p ^ 2)) ^ r =
            (2 : ZMod (p ^ 2)) * 1 := by
          rw [Finset.mul_sum]
          have : ∑ r ∈ Finset.range (p ^ 2), (2 : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ r =
              ∑ r ∈ Finset.range (p ^ 2), (-1 : ZMod (p ^ 2)) ^ r * ((1 : ZMod (p ^ 2)) + 1) := by
            congr 1; ext r; ring
          rw [this, ht, hp_odd.neg_one_pow]; ring
        exact two_mul_cancel_zmod hp h5 h2
      simpa using h1.symm
    | succ k =>
      let A : ℕ → ZMod (p ^ 2) := fun j =>
        ∑ r ∈ Finset.range (p ^ 2), (-1 : ZMod (p ^ 2)) ^ r * ((2 * r + 1 : ℕ) : ZMod (p ^ 2)) ^ (2 * j)
      have hrecZ : ∑ j ∈ Finset.range (k + 2),
          ((2 * (k + 1)).choose (2 * j) : ZMod (p ^ 2)) *
            ((-1 : ZMod (p ^ 2)) ^ j * (zigzag (2 * j) : ZMod (p ^ 2))) = 0 := by
        have hz := congrArg (Int.cast (R := ZMod (p ^ 2))) (zigzag_even_rec (k := k + 1) (by omega))
        push_cast at hz
        convert hz using 2 with j
        ring
      have hrecA : ∑ j ∈ Finset.range (k + 2),
          ((2 * (k + 1)).choose (2 * j) : ZMod (p ^ 2)) * A j = 0 := by
        apply two_mul_cancel_zmod hp h5
        rw [mul_zero, Finset.mul_sum]
        have hswap : ∑ j ∈ Finset.range (k + 2),
            (2 : ZMod (p ^ 2)) * (((2 * (k + 1)).choose (2 * j) : ZMod (p ^ 2)) * A j) =
            ∑ r ∈ Finset.range (p ^ 2), (-1 : ZMod (p ^ 2)) ^ r *
              (2 * ∑ j ∈ Finset.range (k + 2),
                ((2 * (k + 1)).choose (2 * j) : ZMod (p ^ 2)) *
                  ((2 * r + 1 : ℕ) : ZMod (p ^ 2)) ^ (2 * j)) := by
          simp only [A, Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1; ext r; congr 1; ext j; ring
        rw [hswap]
        have hbin : ∀ r ∈ Finset.range (p ^ 2),
            (-1 : ZMod (p ^ 2)) ^ r *
              (2 * ∑ j ∈ Finset.range (k + 2),
                ((2 * (k + 1)).choose (2 * j) : ZMod (p ^ 2)) *
                  ((2 * r + 1 : ℕ) : ZMod (p ^ 2)) ^ (2 * j)) =
            (-1 : ZMod (p ^ 2)) ^ r *
              ((((2 * (r + 1) : ℕ) : ZMod (p ^ 2)) ^ (2 * (k + 1))) +
               (((2 * r : ℕ) : ZMod (p ^ 2)) ^ (2 * (k + 1)))) := by
          intro r _
          rw [binomial_even_sum]
          congr 1
          have h1 : ((2 * r + 1 : ℕ) : ZMod (p ^ 2)) + 1 = ((2 * (r + 1) : ℕ) : ZMod (p ^ 2)) := by
            push_cast; ring
          have h2 : ((2 * r + 1 : ℕ) : ZMod (p ^ 2)) - 1 = ((2 * r : ℕ) : ZMod (p ^ 2)) := by
            push_cast; ring
          rw [h1, h2]
        rw [Finset.sum_congr rfl hbin, alt_telescope (fun r : ℕ => ((2 * r : ℕ) : ZMod (p ^ 2)) ^ (2 * (k + 1)))]
        have h0 : ((2 * 0 : ℕ) : ZMod (p ^ 2)) ^ (2 * (k + 1)) = 0 := by simp
        have hm : ((2 * p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; exact dvd_mul_left (p ^ 2) 2
        rw [h0, hm, zero_pow (by omega), mul_zero, sub_zero]
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hrecZ hrecA
      have hsame : ∑ j ∈ Finset.range (k + 1),
          ((2 * (k + 1)).choose (2 * j) : ZMod (p ^ 2)) *
            ((-1 : ZMod (p ^ 2)) ^ j * (zigzag (2 * j) : ZMod (p ^ 2))) =
          ∑ j ∈ Finset.range (k + 1),
          ((2 * (k + 1)).choose (2 * j) : ZMod (p ^ 2)) * A j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [ih j (by omega)]
      linear_combination hrecZ - hrecA - hsame

private lemma odd_zigzag_mod_p2 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∀ k : ℕ, (-1 : ZMod (p ^ 2)) ^ k * (zigzag (2 * k + 1) : ZMod (p ^ 2)) =
      - ∑ r ∈ Finset.range (p ^ 2), (-1 : ZMod (p ^ 2)) ^ r * ((2 * r : ℕ) : ZMod (p ^ 2)) ^ (2 * k + 1) := by
  have hp_odd : Odd (p ^ 2) := (hp.odd_of_ne_two (by omega)).pow
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let C : ℕ → ZMod (p ^ 2) := fun j =>
      - ∑ r ∈ Finset.range (p ^ 2), (-1 : ZMod (p ^ 2)) ^ r * ((2 * r : ℕ) : ZMod (p ^ 2)) ^ (2 * j + 1)
    have hrecZ : ∑ j ∈ Finset.range (k + 1),
        ((2 * k + 1).choose (2 * j + 1) : ZMod (p ^ 2)) *
          ((-1 : ZMod (p ^ 2)) ^ j * (zigzag (2 * j + 1) : ZMod (p ^ 2))) = 1 := by
      have hz := congrArg (Int.cast (R := ZMod (p ^ 2))) (zigzag_odd_rec k)
      push_cast at hz
      convert hz using 2 with j
      ring
    have hrecC : ∑ j ∈ Finset.range (k + 1),
        ((2 * k + 1).choose (2 * j + 1) : ZMod (p ^ 2)) * C j = 1 := by
      apply two_mul_cancel_zmod hp h5
      rw [mul_one, Finset.mul_sum]
      have hswap : ∑ j ∈ Finset.range (k + 1),
          (2 : ZMod (p ^ 2)) * (((2 * k + 1).choose (2 * j + 1) : ZMod (p ^ 2)) * C j) =
          - ∑ r ∈ Finset.range (p ^ 2), (-1 : ZMod (p ^ 2)) ^ r *
            (2 * ∑ j ∈ Finset.range (k + 1),
              ((2 * k + 1).choose (2 * j + 1) : ZMod (p ^ 2)) *
                ((2 * r : ℕ) : ZMod (p ^ 2)) ^ (2 * j + 1)) := by
        simp only [C, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hswap]
      have hbin : ∀ r ∈ Finset.range (p ^ 2),
          (-1 : ZMod (p ^ 2)) ^ r *
            (2 * ∑ j ∈ Finset.range (k + 1),
              ((2 * k + 1).choose (2 * j + 1) : ZMod (p ^ 2)) *
                ((2 * r : ℕ) : ZMod (p ^ 2)) ^ (2 * j + 1)) =
          (-1 : ZMod (p ^ 2)) ^ r *
            (((2 * ((r + 1 : ℕ) : ZMod (p ^ 2)) - 1) ^ (2 * k + 1)) +
             ((2 * (r : ZMod (p ^ 2)) - 1) ^ (2 * k + 1))) := by
        intro r _
        rw [binomial_odd_sum]
        congr 1
        have h1 : ((2 * r : ℕ) : ZMod (p ^ 2)) + 1 = 2 * ((r + 1 : ℕ) : ZMod (p ^ 2)) - 1 := by
          push_cast; ring
        have h2 : ((2 * r : ℕ) : ZMod (p ^ 2)) - 1 = 2 * (r : ZMod (p ^ 2)) - 1 := by
          push_cast; ring
        rw [h1, h2]
      rw [Finset.sum_congr rfl hbin, alt_telescope (fun r : ℕ => (2 * (r : ZMod (p ^ 2)) - 1) ^ (2 * k + 1))]
      have hodd_exp : Odd (2 * k + 1) := ⟨k, rfl⟩
      have h0 : (2 * ((0 : ℕ) : ZMod (p ^ 2)) - 1) ^ (2 * k + 1) = -1 := by
        simp [hodd_exp.neg_one_pow]
      have hm : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
      rw [h0, hm, mul_zero, zero_sub, hodd_exp.neg_one_pow, hp_odd.neg_one_pow]
      ring
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hrecZ hrecC
    have hsame : ∑ j ∈ Finset.range k,
        ((2 * k + 1).choose (2 * j + 1) : ZMod (p ^ 2)) *
          ((-1 : ZMod (p ^ 2)) ^ j * (zigzag (2 * j + 1) : ZMod (p ^ 2))) =
        ∑ j ∈ Finset.range k,
        ((2 * k + 1).choose (2 * j + 1) : ZMod (p ^ 2)) * C j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      exact congrArg _ (ih j hj)
    linear_combination hrecZ - hrecC - hsame

private lemma pow_eq_zero_of_not_coprime {p a k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hnc : ¬ a.Coprime p) : (a : ZMod (p ^ 2)) ^ (2 * k) = 0 := by
  have hdvd : p ∣ a := not_not.mp (hp.coprime_iff_not_dvd.not.mp (by rwa [Nat.coprime_comm]))
  have hdvd2 : p ^ 2 ∣ a ^ (2 * k) := by
    have h1 : p ^ 2 ∣ a ^ 2 := pow_dvd_pow_of_dvd hdvd 2
    exact dvd_trans h1 (pow_dvd_pow a (by omega))
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact hdvd2

end OMA.P_arxiv_2608_27058_R1_H3_R1_H2_R1_H2_R1_H1

open Finset OMA.S_arxiv_2608_27058 OMA.P_arxiv_2608_27058_R1_H3_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_arxiv_2608_27058_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro p hp h5 h hh
  rcases hh with rfl | rfl
  · let s : Finset ℕ := ((Finset.range (p ^ 2)).image (fun r => 2 * r)).filter (fun a => a.Coprime p)
    let w : ℕ → ZMod (p ^ 2) := fun a => - (-1 : ZMod (p ^ 2)) ^ (a / 2) * (a : ZMod (p ^ 2))
    refine ⟨s, w, fun a ha => (Finset.mem_filter.mp ha).2, ?_⟩
    intro k hk
    rw [odd_zigzag_mod_p2 hp h5 k, ← Finset.sum_neg_distrib]
    have hterm : ∑ r ∈ Finset.range (p ^ 2),
        - ((-1 : ZMod (p ^ 2)) ^ r * ((2 * r : ℕ) : ZMod (p ^ 2)) ^ (2 * k + 1)) =
        ∑ r ∈ Finset.range (p ^ 2), w (2 * r) * ((2 * r : ℕ) : ZMod (p ^ 2)) ^ (2 * k) := by
      apply Finset.sum_congr rfl
      intro r _
      dsimp only [w]
      rw [Nat.mul_div_right r (by decide : 0 < 2), pow_succ]
      ring
    rw [hterm]
    have himg : ∑ r ∈ Finset.range (p ^ 2), w (2 * r) * ((2 * r : ℕ) : ZMod (p ^ 2)) ^ (2 * k) =
        ∑ a ∈ (Finset.range (p ^ 2)).image (fun r => 2 * r), w a * (a : ZMod (p ^ 2)) ^ (2 * k) := by
      rw [Finset.sum_image (fun r₁ _ r₂ _ h => by omega)]
    rw [himg]
    exact (Finset.sum_filter_of_ne (fun a _ hne => by
      by_contra hnc
      exact hne (by rw [pow_eq_zero_of_not_coprime hp hk hnc, mul_zero]))).symm
  · let s : Finset ℕ := ((Finset.range (p ^ 2)).image (fun r => 2 * r + 1)).filter (fun a => a.Coprime p)
    let w : ℕ → ZMod (p ^ 2) := fun a => - (-1 : ZMod (p ^ 2)) ^ (a / 2) * (a : ZMod (p ^ 2)) ^ 2
    refine ⟨s, w, fun a ha => (Finset.mem_filter.mp ha).2, ?_⟩
    intro k hk
    have hshift : (-1 : ZMod (p ^ 2)) ^ k * (zigzag (2 * k + 2) : ZMod (p ^ 2)) =
        - ((-1 : ZMod (p ^ 2)) ^ (k + 1) * (zigzag (2 * (k + 1)) : ZMod (p ^ 2))) := by
      rw [pow_succ]; ring
    rw [hshift, even_zigzag_mod_p2 hp h5 (k + 1), ← Finset.sum_neg_distrib]
    have hterm : ∑ r ∈ Finset.range (p ^ 2),
        - ((-1 : ZMod (p ^ 2)) ^ r * ((2 * r + 1 : ℕ) : ZMod (p ^ 2)) ^ (2 * (k + 1))) =
        ∑ r ∈ Finset.range (p ^ 2), w (2 * r + 1) * ((2 * r + 1 : ℕ) : ZMod (p ^ 2)) ^ (2 * k) := by
      apply Finset.sum_congr rfl
      intro r _
      dsimp only [w]
      have hdiv : (2 * r + 1) / 2 = r := by omega
      rw [hdiv, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      ring
    rw [hterm]
    have himg : ∑ r ∈ Finset.range (p ^ 2), w (2 * r + 1) * ((2 * r + 1 : ℕ) : ZMod (p ^ 2)) ^ (2 * k) =
        ∑ a ∈ (Finset.range (p ^ 2)).image (fun r => 2 * r + 1), w a * (a : ZMod (p ^ 2)) ^ (2 * k) := by
      rw [Finset.sum_image (fun r₁ _ r₂ _ h => by omega)]
    rw [himg]
    exact (Finset.sum_filter_of_ne (fun a _ hne => by
      by_contra hnc
      exact hne (by rw [pow_eq_zero_of_not_coprime hp hk hnc, mul_zero]))).symm
