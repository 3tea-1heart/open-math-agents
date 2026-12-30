import OMAStatements.S_mo_260431_c2
namespace OMA.P_mo_260431_c2
open OMA.S_mo_260431_c2 Filter Topology Finset
/-- An order-connected subset of `Fin n`, or the complement of one, is a cyclic arc. -/
lemma arc {n : ℕ} (hn : 0 < n) (J : Set (Fin n)) (h : J.OrdConnected ∨ Jᶜ.OrdConnected) :
    ∃ s : Fin n, ∃ l : ℕ, ∀ t : Fin n, t ∈ J ↔ ∃ r < l, (s.1 + r) % n = t.1 := by
  classical
  have key : ∀ K : Set (Fin n), K.OrdConnected → K.Nonempty →
      ∃ a b : Fin n, a ≤ b ∧ ∀ t, t ∈ K ↔ a ≤ t ∧ t ≤ b := by
    intro K hK hne
    obtain ⟨a, ha, ha'⟩ := Set.exists_min_image K id (Set.toFinite K) hne
    obtain ⟨b, hb, hb'⟩ := Set.exists_max_image K id (Set.toFinite K) hne
    exact ⟨a, b, ha' b hb, fun t => ⟨fun ht => ⟨ha' t ht, hb' t ht⟩, fun ht => hK.out ha hb ht⟩⟩
  rcases h with h | h
  · rcases J.eq_empty_or_nonempty with he | hne
    · refine ⟨⟨0, hn⟩, 0, fun t => ?_⟩
      simp [he]
    · obtain ⟨a, b, hab, hK⟩ := key J h hne
      refine ⟨a, b.1 - a.1 + 1, fun t => ?_⟩
      rw [hK]
      have hab' : a.1 ≤ b.1 := hab
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : a.1 ≤ t.1 := h1
        have h2' : t.1 ≤ b.1 := h2
        refine ⟨t.1 - a.1, by omega, ?_⟩
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rintro ⟨r, hr, h1⟩
        rw [Nat.mod_eq_of_lt (by omega)] at h1
        constructor
        · show a.1 ≤ t.1
          omega
        · show t.1 ≤ b.1
          omega
  · rcases (Jᶜ).eq_empty_or_nonempty with he | hne
    · refine ⟨⟨0, hn⟩, n, fun t => ?_⟩
      have : t ∈ J := by
        by_contra hc
        have : t ∈ Jᶜ := hc
        rw [he] at this
        exact this
      simp only [this, true_iff]
      exact ⟨t.1, t.2, by simp [Nat.mod_eq_of_lt t.2]⟩
    · obtain ⟨a, b, hab, hK⟩ := key _ h hne
      have hab' : a.1 ≤ b.1 := hab
      refine ⟨⟨(b.1 + 1) % n, Nat.mod_lt _ hn⟩, n - (b.1 - a.1 + 1), fun t => ?_⟩
      have h1 : t ∈ J ↔ ¬ (a.1 ≤ t.1 ∧ t.1 ≤ b.1) := by
        have := hK t
        rw [Set.mem_compl_iff] at this
        have h2 : (a ≤ t ∧ t ≤ b) ↔ (a.1 ≤ t.1 ∧ t.1 ≤ b.1) := Iff.rfl
        rw [← h2, ← this, not_not]
      rw [h1]
      simp only [Nat.mod_add_mod]
      have hb := b.2
      have ht := t.2
      constructor
      · intro h2
        by_cases h3 : t.1 < a.1
        · refine ⟨t.1 + n - b.1 - 1, by omega, ?_⟩
          have : b.1 + 1 + (t.1 + n - b.1 - 1) = t.1 + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
        · refine ⟨t.1 - b.1 - 1, by omega, ?_⟩
          have : b.1 + 1 + (t.1 - b.1 - 1) = t.1 := by omega
          rw [this, Nat.mod_eq_of_lt ht]
      · rintro ⟨r, hr, h2⟩
        by_cases h3 : b.1 + 1 + r < n
        · rw [Nat.mod_eq_of_lt h3] at h2
          omega
        · have : b.1 + 1 + r = (b.1 + 1 + r - n) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2
          omega

/-- Counting unions of `d` arcs. -/
lemma count {d n L : ℕ} (A : Fin d → Fin n → ℕ → Finset (Fin n))
    (hcard : ∀ i s, (A i s L).card = L) (hmono : ∀ i s l, L ≤ l → A i s L ⊆ A i s l)
    (h : ∀ S : Finset (Fin n), ∃ (s : Fin d → Fin n) (l : Fin d → ℕ),
      S = univ.biUnion fun i => A i (s i) (l i)) :
    2 ^ n ≤ (n * L) ^ d + d * n * 2 ^ (n - L) := by
  classical
  let U : Finset (Finset (Fin n)) :=
    (univ : Finset (Fin d → Fin n × Fin L)).image
      (fun f => univ.biUnion fun i => A i (f i).1 (f i).2)
  let V : Finset (Finset (Fin n)) :=
    (univ : Finset (Fin d × Fin n)).biUnion (fun p => Finset.Icc (A p.1 p.2 L) univ)
  have hsub : (univ : Finset (Finset (Fin n))) ⊆ U ∪ V := by
    intro S _
    obtain ⟨s, l, hS⟩ := h S
    rw [Finset.mem_union]
    by_cases hl : ∀ i, l i < L
    · left
      exact Finset.mem_image.2 ⟨fun i => (s i, ⟨l i, hl i⟩), Finset.mem_univ _, hS.symm⟩
    · right
      push Not at hl
      obtain ⟨i, hi⟩ := hl
      refine Finset.mem_biUnion.2 ⟨(i, s i), Finset.mem_univ _, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
      · refine (hmono i (s i) (l i) hi).trans ?_
        rw [hS]
        exact Finset.subset_biUnion_of_mem (fun i => A i (s i) (l i)) (Finset.mem_univ i)
      · exact Finset.subset_univ _
  have h1 := Finset.card_le_card hsub
  have h2 : U.card ≤ (n * L) ^ d := by
    refine Finset.card_image_le.trans ?_
    simp
  have h3 : V.card ≤ d * n * 2 ^ (n - L) := by
    refine Finset.card_biUnion_le.trans ?_
    have : ∀ p ∈ (univ : Finset (Fin d × Fin n)),
        (Finset.Icc (A p.1 p.2 L) univ).card ≤ 2 ^ (n - L) := by
      intro p _
      rw [Finset.card_Icc_finset (Finset.subset_univ _), hcard]
      simp
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
    simp
  have h4 := Finset.card_union_le U V
  have h5 : (univ : Finset (Finset (Fin n))).card = 2 ^ n := by simp
  omega

/-- The counting inequality for a shattered set. -/
lemma upper {d : ℕ} (P : Finset (Fin d → ℝ)) (hP : Shatters (C d) P) (hn : 0 < P.card)
    (L : ℕ) (hL : L ≤ P.card) :
    2 ^ P.card ≤ (P.card * L) ^ d + d * P.card * 2 ^ (P.card - L) := by
  classical
  obtain ⟨n, hPn⟩ : ∃ n, n = P.card := ⟨_, rfl⟩
  rw [← hPn] at hn hL ⊢
  let pt : Fin n → (Fin d → ℝ) := fun t => (P.equivFinOfCardEq hPn.symm).symm t
  have hpt : Function.Injective pt :=
    Subtype.val_injective.comp (P.equivFinOfCardEq hPn.symm).symm.injective
  have hptP : ∀ t, pt t ∈ P := fun t => ((P.equivFinOfCardEq hPn.symm).symm t).2
  have hcube : ∀ t i, pt t i ∈ Set.Icc (0 : ℝ) 1 := by
    intro t i
    obtain ⟨B, ⟨I, hI, rfl⟩, hB⟩ := hP P subset_rfl
    have : pt t ∈ Set.univ.pi I ∩ (P : Set (Fin d → ℝ)) := by
      rw [hB]
      exact hptP t
    exact (hI i).1 (this.1 i (Set.mem_univ i))
  let σ : Fin d → Equiv.Perm (Fin n) := fun i => Tuple.sort (fun t => pt t i)
  have hσ : ∀ i, Monotone (fun t => pt (σ i t) i) := fun i => Tuple.monotone_sort (fun t => pt t i)
  let A : Fin d → Fin n → ℕ → Finset (Fin n) := fun i s l =>
    (Finset.range l).image (fun r => σ i ⟨(s.1 + r) % n, Nat.mod_lt _ hn⟩)
  refine count A ?_ ?_ ?_
  · intro i s
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro r hr r' hr' hrr
    have hr1 : r < L := Finset.mem_range.1 hr
    have hr2 : r' < L := Finset.mem_range.1 hr'
    have h1 := Fin.mk.inj_iff.1 ((σ i).injective hrr)
    have h2 : r ≡ r' [MOD n] := Nat.ModEq.add_left_cancel' s.1 h1
    exact Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega)
  · intro i s l hl
    exact Finset.image_subset_image (Finset.range_mono hl)
  · intro S
    obtain ⟨B, ⟨I, hI, rfl⟩, hB⟩ := hP {x | ∃ t, t ∉ S ∧ pt t = x} (by
      rintro x ⟨t, _, rfl⟩
      exact hptP t)
    have hS : ∀ t, t ∈ S ↔ ∃ i, pt t i ∉ I i := by
      intro t
      have h1 : pt t ∈ Set.univ.pi I ∩ (P : Set (Fin d → ℝ)) ↔ t ∉ S := by
        rw [hB]
        constructor
        · rintro ⟨u, hu, hut⟩
          rwa [← hpt hut]
        · intro ht
          exact ⟨t, ht, rfl⟩
      have h2 : pt t ∈ Set.univ.pi I ∩ (P : Set (Fin d → ℝ)) ↔ ∀ i, pt t i ∈ I i := by
        constructor
        · intro h i
          exact h.1 i (Set.mem_univ i)
        · intro h
          exact ⟨fun i _ => h i, hptP t⟩
      rw [h2] at h1
      by_contra hc
      rw [← not_forall, h1] at hc
      tauto
    have hJ : ∀ i, ∃ s : Fin n, ∃ l : ℕ, ∀ t : Fin n,
        pt (σ i t) i ∉ I i ↔ ∃ r < l, (s.1 + r) % n = t.1 := by
      intro i
      refine arc hn {t | pt (σ i t) i ∉ I i} ?_
      rcases (hI i).2 with h | h
      · right
        have := h.preimage_mono (hσ i)
        convert this using 1
        ext t
        simp
      · left
        have := h.preimage_mono (hσ i)
        convert this using 1
        ext t
        have := hcube (σ i t) i
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_sdiff, this, true_and]
    choose s l hsl using hJ
    refine ⟨s, l, ?_⟩
    ext t
    rw [hS, Finset.mem_biUnion]
    refine exists_congr fun i => ?_
    have h1 := hsl i ((σ i).symm t)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    simp only [Finset.mem_univ, true_and, A, Finset.mem_image, Finset.mem_range]
    refine exists_congr fun r => and_congr_right fun _ => ?_
    rw [← Equiv.eq_symm_apply, Fin.ext_iff]
/-- A random-like coding function gives a shattered set. -/
lemma lower {d g k : ℕ} (φ : Fin d → Fin g → Finset (Fin k))
    (h : ∀ s : Fin g → Finset (Fin k), ∃ ι : Fin g → Fin d, Function.Injective ι ∧
      ∀ G, φ (ι G) G = s G) :
    ∃ P : Finset (Fin d → ℝ), Shatters (C d) P ∧ P.card = g * k := by
  classical
  let code : Fin g → ℝ := fun G => ((G.1 : ℝ) + 1) / (g + 1)
  have hc0 : ∀ G, 0 < code G := fun G => by positivity
  have hc1 : ∀ G, code G ≤ 1 := fun G => by
    have : (G.1 : ℝ) + 1 ≤ g := by exact_mod_cast G.2
    exact (div_le_one (by positivity)).2 (by linarith)
  have hci : Function.Injective code := by
    intro G G' hG
    have h1 : ((G.1 : ℝ) + 1) = G'.1 + 1 := by
      have h2 : (0 : ℝ) < g + 1 := by positivity
      exact (div_left_inj' h2.ne').1 hG
    have h3 : (G.1 : ℝ) = G'.1 := by linarith
    exact Fin.ext (by exact_mod_cast h3)
  let pt : Fin g × Fin k → (Fin d → ℝ) := fun p i => if p.2 ∈ φ i p.1 then code p.1 else 0
  have key : ∀ s : Fin g → Finset (Fin k), ∃ B ∈ C d, ∀ p, pt p ∈ B ↔ p.2 ∉ s p.1 := by
    intro s
    obtain ⟨ι, hι, hs⟩ := h s
    refine ⟨Set.univ.pi fun i => Set.Icc 0 1 \ {y | ∃ G, ι G = i ∧ y = code G},
      ⟨_, fun i => ⟨Set.sdiff_subset, Or.inr ?_⟩, rfl⟩, fun p => ?_⟩
    · suffices hsub : (Set.Icc (0 : ℝ) 1 \ (Set.Icc 0 1 \ {y | ∃ G, ι G = i ∧ y = code G})).Subsingleton by
        rcases hsub.eq_empty_or_singleton with he | ⟨a, ha⟩
        · rw [he]
          exact Set.ordConnected_empty
        · rw [ha]
          exact Set.ordConnected_singleton
      rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
      have hx2 : ∃ G, ι G = i ∧ x = code G := by
        by_contra hc
        exact hx' ⟨hx, hc⟩
      have hy2 : ∃ G, ι G = i ∧ y = code G := by
        by_contra hc
        exact hy' ⟨hy, hc⟩
      obtain ⟨G, hG, rfl⟩ := hx2
      obtain ⟨G', hG', rfl⟩ := hy2
      rw [hι (hG.trans hG'.symm)]
    · constructor
      · intro hp hmem
        have h1 := (hp (ι p.1) (Set.mem_univ _)).2
        apply h1
        refine ⟨p.1, rfl, ?_⟩
        simp only [pt]
        rw [hs, if_pos hmem]
      · intro hp i _
        refine ⟨?_, ?_⟩
        · simp only [pt]
          split_ifs
          · exact ⟨(hc0 _).le, hc1 _⟩
          · exact ⟨le_rfl, zero_le_one⟩
        · rintro ⟨G, rfl, hG⟩
          simp only [pt] at hG
          split_ifs at hG with h1
          · have := hci hG
            subst this
            rw [hs] at h1
            exact hp h1
          · exact (hc0 G).ne hG
  have hinj : Function.Injective pt := by
    intro p q hpq
    by_contra hne
    obtain ⟨B, _, hB⟩ := key (fun G => univ.filter fun j => (G, j) = p)
    have h1 := hB p
    have h2 := hB q
    rw [hpq] at h1
    have h3 := h1.symm.trans h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.eta] at h3
    simp only [not_true_eq_false, false_iff, not_not] at h3
    exact hne h3.symm
  refine ⟨univ.image pt, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨B, hBC, hB⟩ := key (fun G => univ.filter fun j => pt (G, j) ∉ Q)
    refine ⟨B, hBC, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx')
      have := (hB p).1 hx
      simpa using this
    · intro hx
      have hx' := hQ hx
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx')
      exact ⟨(hB p).2 (by simpa using hx), hx'⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simp
/-- The number of functions that avoid prescribed values on a set `W`. -/
lemma avoid {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X] [Nonempty X]
    (W : Finset J) (c : J → X) :
    (((univ : Finset (J → X)).filter fun φ => ∀ w ∈ W, φ w ≠ c w).card : ℝ) =
      (1 - 1 / (Fintype.card X : ℝ)) ^ W.card * (Fintype.card X : ℝ) ^ Fintype.card J := by
  have hK : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have h1 : ((univ : Finset (J → X)).filter fun φ => ∀ w ∈ W, φ w ≠ c w) =
      Fintype.piFinset fun w => if w ∈ W then univ.erase (c w) else univ := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun w => ?_
    by_cases hw : w ∈ W <;> simp [hw]
  rw [h1, Fintype.card_piFinset]
  push_cast
  have h2 : ∀ w, ((if w ∈ W then univ.erase (c w) else univ : Finset X).card : ℝ) =
      (if w ∈ W then (1 - 1 / (Fintype.card X : ℝ)) else 1) * Fintype.card X := by
    intro w
    by_cases hw : w ∈ W
    · simp only [hw, if_true]
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Nat.cast_sub Fintype.card_pos]
      field_simp
      simp
    · simp [hw]
  rw [Finset.prod_congr rfl fun w _ => h2 w, Finset.prod_mul_distrib]
  simp

/-- Union bound and the marriage theorem. -/
lemma random {d g : ℕ} {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (hgd : g ≤ d)
    (hy : ((g : ℝ) * Fintype.card X * d) * (1 - 1 / (Fintype.card X : ℝ)) ^ (d - g) < 1 / 2) :
    ∃ φ : Fin d → Fin g → X, ∀ s : Fin g → X, ∃ ι : Fin g → Fin d, Function.Injective ι ∧
      ∀ G, φ (ι G) G = s G := by
  classical
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  have hK : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hK1 : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hq0 : 0 ≤ 1 - 1 / (Fintype.card X : ℝ) := by
    rw [sub_nonneg, div_le_one hK]
    exact hK1
  have hq1 : 1 - 1 / (Fintype.card X : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (Fintype.card X : ℝ) := by positivity
    linarith
  set q : ℝ := 1 - 1 / (Fintype.card X : ℝ) with hq
  set y : ℝ := ((g : ℝ) * Fintype.card X * d) * q ^ (d - g) with hydef
  have hy0 : 0 ≤ y := by positivity
  -- the bad functions for one triple
  let Wd : (a : ℕ) → ((Fin a → Fin g) × (Fin a → X) × (Fin a → Fin d)) → Finset (Fin d × Fin g) :=
    fun a T => (univ.image T.2.2)ᶜ ×ˢ univ.image T.1
  let bad : (a : ℕ) → ((Fin a → Fin g) × (Fin a → X) × (Fin a → Fin d)) →
      Finset (Fin d × Fin g → X) := fun a T =>
    if Function.Injective T.1 then
      univ.filter fun φ => ∀ w ∈ Wd a T, φ w ≠ Function.extend T.1 T.2.1 (fun _ => x0) w.2
    else ∅
  have hbad : ∀ a ∈ Finset.Icc 1 g, ∀ T, ((bad a T).card : ℝ) ≤
      (q ^ (d - g)) ^ a * (Fintype.card X : ℝ) ^ Fintype.card (Fin d × Fin g) := by
    intro a ha T
    have hag := (Finset.mem_Icc.1 ha).2
    by_cases hT : Function.Injective T.1
    · simp only [bad, if_pos hT]
      rw [avoid]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← pow_mul]
      refine pow_le_pow_of_le_one hq0 hq1 ?_
      simp only [Wd]
      rw [Finset.card_product, Finset.card_image_of_injective _ hT, Finset.card_compl]
      have h1 : (univ.image T.2.2).card ≤ a := by
        refine Finset.card_image_le.trans ?_
        simp
      simp only [Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (by omega)
    · simp only [bad, if_neg hT, Finset.card_empty, Nat.cast_zero]
      positivity
  let Bad : Finset (Fin d × Fin g → X) := (Finset.Icc 1 g).biUnion fun a => univ.biUnion (bad a)
  have hBad : (Bad.card : ℝ) < (Fintype.card X : ℝ) ^ Fintype.card (Fin d × Fin g) := by
    have h1 : (Bad.card : ℝ) ≤ ∑ a ∈ Finset.Icc 1 g, ∑ T, ((bad a T).card : ℝ) := by
      have : Bad.card ≤ ∑ a ∈ Finset.Icc 1 g, ∑ T, (bad a T).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => Finset.card_biUnion_le)
      exact_mod_cast this
    have h2 : ∀ a ∈ Finset.Icc 1 g, ∑ T, ((bad a T).card : ℝ) ≤
        y ^ a * (Fintype.card X : ℝ) ^ Fintype.card (Fin d × Fin g) := by
      intro a ha
      refine (Finset.sum_le_card_nsmul _ _ _ fun T _ => hbad a ha T).trans ?_
      rw [nsmul_eq_mul, hydef]
      apply le_of_eq
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      push_cast
      ring
    have h3 : ∑ a ∈ Finset.Icc 1 g, y ^ a < 1 := by
      have h4 : ∑ a ∈ Finset.Icc 1 g, y ^ a = y * ∑ a ∈ Finset.range g, y ^ a := by
        rw [Finset.mul_sum, Finset.range_eq_Ico, ← Finset.sum_Ico_add_right_sub_eq (c := 1)]
        apply Finset.sum_congr
        · ext a
          simp only [Finset.mem_Icc, Finset.mem_Ico]
          omega
        · intro a ha
          have : 1 ≤ a := by
            simp only [Finset.mem_Ico] at ha
            omega
          rw [← pow_succ']
          congr 1
          omega
      have h5 : (1 - y) * ∑ a ∈ Finset.range g, y ^ a = 1 - y ^ g := mul_neg_geom_sum y g
      have h6 : 0 ≤ y ^ g := by positivity
      have h7 : 0 ≤ ∑ a ∈ Finset.range g, y ^ a := Finset.sum_nonneg fun a _ => by positivity
      rw [h4]
      nlinarith
    calc (Bad.card : ℝ) ≤ ∑ a ∈ Finset.Icc 1 g,
          y ^ a * (Fintype.card X : ℝ) ^ Fintype.card (Fin d × Fin g) :=
          h1.trans (Finset.sum_le_sum h2)
      _ = (∑ a ∈ Finset.Icc 1 g, y ^ a) * (Fintype.card X : ℝ) ^ Fintype.card (Fin d × Fin g) := by
          rw [Finset.sum_mul]
      _ < 1 * (Fintype.card X : ℝ) ^ Fintype.card (Fin d × Fin g) :=
          mul_lt_mul_of_pos_right h3 (by positivity)
      _ = _ := one_mul _
  obtain ⟨φ, hφ⟩ : ∃ φ, φ ∉ Bad := by
    by_contra hc
    push Not at hc
    have h1 : Bad = univ := Finset.eq_univ_iff_forall.2 hc
    rw [h1, Finset.card_univ, Fintype.card_fun] at hBad
    push_cast at hBad
    exact lt_irrefl _ hBad
  refine ⟨fun i G => φ (i, G), fun s => ?_⟩
  have hall := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun G : Fin g => univ.filter fun i : Fin d => φ (i, G) = s G)).1 ?_
  · obtain ⟨ι, h1, h2⟩ := hall
    exact ⟨ι, h1, fun G => (Finset.mem_filter.1 (h2 G)).2⟩
  · intro A
    by_contra hlt
    push Not at hlt
    apply hφ
    have hA : 1 ≤ A.card := by omega
    have hAg : A.card ≤ g := by
      have := Finset.card_le_univ A
      simpa using this
    obtain ⟨B, hB1, hB2⟩ := Finset.exists_superset_card_eq hlt.le (by simpa using hAg.trans hgd)
    let α : Fin A.card → Fin g := fun t => (A.equivFin.symm t : Fin g)
    let β : Fin A.card → Fin d := fun t => ((B.equivFinOfCardEq hB2).symm t : Fin d)
    have hα : Function.Injective α := Subtype.val_injective.comp A.equivFin.symm.injective
    refine Finset.mem_biUnion.2 ⟨A.card, Finset.mem_Icc.2 ⟨hA, hAg⟩,
      Finset.mem_biUnion.2 ⟨(α, fun t => s (α t), β), Finset.mem_univ _, ?_⟩⟩
    simp only [bad, if_pos hα]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨i, G⟩ hw
    obtain ⟨hi, hG⟩ := Finset.mem_product.1 hw
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hG
    rw [hα.extend_apply]
    intro heq
    apply (Finset.mem_compl.1 hi)
    have hiB : i ∈ B := by
      apply hB1
      exact Finset.mem_biUnion.2 ⟨α t, (A.equivFin.symm t).2,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩⟩
    refine Finset.mem_image.2 ⟨B.equivFinOfCardEq hB2 ⟨i, hiB⟩, Finset.mem_univ _, ?_⟩
    simp [β]
lemma shatters_sub {X : Type} {H : Set (Set X)} {P P' : Finset X} (h : Shatters H P)
    (hs : P' ⊆ P) : Shatters H P' := by
  intro Q hQ
  obtain ⟨B, hB, hBQ⟩ := h Q (hQ.trans (Finset.coe_subset.2 hs))
  refine ⟨B, hB, ?_⟩
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    rw [← hBQ]
    exact ⟨h1, hs h2⟩
  · intro hx
    refine ⟨?_, hQ hx⟩
    rw [← hBQ] at hx
    exact hx.1

lemma bounded (d : ℕ) : ∃ M : ℕ, ∀ P : Finset (Fin d → ℝ), Shatters (C d) P → P.card ≤ M := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt (2 * d) (by norm_num : (1 : ℝ) < 2)
  have h2 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have hd : (0 : ℝ) < 1 / (4 * (d + 1)) := by positivity
  obtain ⟨M, hM1, hM2, hM3⟩ := ((h1.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)).and
    ((h2.eventually_lt_const hd).and (eventually_ge_atTop 1))).exists
  refine ⟨M, fun P hP => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨P', hP', hc⟩ := Finset.exists_subset_card_eq hlt.le
  have h3 := upper P' (shatters_sub hP hP') (by omega) P'.card le_rfl
  rw [hc] at h3
  have h4 : (2 : ℝ) ^ M ≤ (M * M) ^ d + d * M := by
    have : 2 ^ M ≤ (M * M) ^ d + d * M := by simpa using h3
    exact_mod_cast this
  have h5 : (0 : ℝ) < 2 ^ M := by positivity
  rw [div_lt_iff₀ h5] at hM1 hM2
  have h6 : ((M : ℝ) * M) ^ d = (M : ℝ) ^ (2 * d) := by
    rw [pow_mul, sq]
  rw [h6] at h4
  have h7 : (d : ℝ) * M ≤ 1 / 4 * 2 ^ M := by
    rw [pow_one] at hM2
    have h8 : (0 : ℝ) < 4 * (d + 1) := by positivity
    rw [one_div_mul_eq_div, lt_div_iff₀ h8] at hM2
    have : (0 : ℝ) ≤ M := by positivity
    nlinarith
  linarith

lemma log_tendsto : Tendsto (fun d : ℕ => Real.logb 2 (d : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

lemma two_rpow_logb {d : ℕ} (hd : 1 ≤ d) (a : ℝ) :
    (2 : ℝ) ^ (Real.logb 2 (d : ℝ) * a) = (d : ℝ) ^ a := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) this]

lemma asym_upper {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : ∀ᶠ d : ℕ in atTop,
    ∀ P : Finset (Fin d → ℝ), Shatters (C d) P →
      (P.card : ℝ) ≤ (1 + ε) * (d * Real.logb 2 d) := by
  have hb : (0 : ℝ) < Real.log 2 * (ε / 2) := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have e1 := log_tendsto.eventually ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 _ hb).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 21))
  filter_upwards [e1, log_tendsto.eventually_ge_atTop 1, eventually_ge_atTop 7,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 / ε)] with d hd1 hu hd7 hde
  intro P hP
  by_contra hlt
  push Not at hlt
  have hdpos : (0 : ℝ) < d := by
    have : 0 < d := by omega
    exact_mod_cast this
  have hd7' : (7 : ℝ) ≤ d := by exact_mod_cast hd7
  set u : ℝ := Real.logb 2 (d : ℝ) with hudef
  have h2u : (2 : ℝ) ^ u = d := Real.rpow_logb (by norm_num) (by norm_num) hdpos
  have hud : u ≤ d := by
    have h2 : u + 1 ≤ (2 : ℝ) ^ u := by
      have := one_add_mul_self_le_rpow_one_add (by norm_num : (-1 : ℝ) ≤ 1) hu
      norm_num at this
      linarith
    linarith
  obtain ⟨n, hn⟩ : ∃ n, n = ⌈(1 + ε) * (d * u)⌉₊ := ⟨_, rfl⟩
  have hdu : (7 : ℝ) ≤ d * u := by nlinarith
  have hn1 : (1 + ε) * (d * u) ≤ n := by
    rw [hn]
    exact Nat.le_ceil _
  have hn2 : (n : ℝ) ≤ 3 * (d * u) := by
    have : (n : ℝ) < (1 + ε) * (d * u) + 1 := by
      rw [hn]
      exact Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hnP : n ≤ P.card := by
    rw [hn]
    exact Nat.ceil_le.2 hlt.le
  have hn7 : 7 * u ≤ n := by nlinarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hnpos' : 0 < n := by exact_mod_cast hnpos
  obtain ⟨P', hP', hc⟩ := Finset.exists_subset_card_eq hnP
  obtain ⟨L, hL⟩ : ∃ L, L = ⌈Real.logb 2 (2 * d * n)⌉₊ := ⟨_, rfl⟩
  have hL1 : 2 * (d : ℝ) * n ≤ 2 ^ L := by
    have h3 : Real.logb 2 (2 * d * n) ≤ L := by
      rw [hL]
      exact Nat.le_ceil _
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)] at h3
    rwa [Real.rpow_natCast] at h3
  have hL2 : (L : ℝ) ≤ 7 * u := by
    have h3 : Real.logb 2 (2 * d * n) ≤ 3 + 3 * u := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
      have h4 : (2 : ℝ) ^ (3 + 3 * u) = 8 * (d : ℝ) ^ 3 := by
        rw [Real.rpow_add (by norm_num), mul_comm 3 u, Real.rpow_mul (by norm_num), h2u]
        norm_num
      rw [h4]
      have h5 : (n : ℝ) ≤ 3 * (d * d) := by nlinarith
      have h6 : 2 * (d : ℝ) * n ≤ 2 * d * (3 * (d * d)) := by gcongr
      have h7 : (0 : ℝ) < d ^ 3 := by positivity
      nlinarith
    have h4 : (L : ℝ) < Real.logb 2 (2 * d * n) + 1 := by
      rw [hL]
      refine Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) ?_)
      have : (1 : ℝ) ≤ n := by exact_mod_cast hnpos'
      nlinarith
    linarith
  have hLn : L ≤ n := by
    have : (L : ℝ) ≤ n := hL2.trans hn7
    exact_mod_cast this
  have h3 := upper P' (shatters_sub hP hP') (by omega) L (by omega)
  rw [hc] at h3
  have h4 : (2 : ℝ) ^ n ≤ (n * L) ^ d + d * n * 2 ^ (n - L) := by exact_mod_cast h3
  have h5 : 2 * ((d : ℝ) * n * 2 ^ (n - L)) ≤ 2 ^ n := by
    calc 2 * ((d : ℝ) * n * 2 ^ (n - L)) = (2 * d * n) * 2 ^ (n - L) := by ring
      _ ≤ 2 ^ L * 2 ^ (n - L) := by gcongr
      _ = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hLn]
  have h6 : (n : ℝ) * L ≤ 2 ^ (u * (1 + ε / 2)) := by
    have h7 : 21 * u ^ 2 ≤ (2 : ℝ) ^ (u * (ε / 2)) := by
      have h8 : (2 : ℝ) ^ (u * (ε / 2)) = Real.exp (Real.log 2 * (ε / 2) * u) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        ring_nf
      rw [h8]
      have h9 := Real.exp_pos (Real.log 2 * (ε / 2) * u)
      have h10 : -(Real.log 2 * (ε / 2)) * u = -(Real.log 2 * (ε / 2) * u) := by ring
      rw [h10, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ h9, Real.rpow_two] at hd1
      linarith
    calc (n : ℝ) * L ≤ (3 * (d * u)) * (7 * u) := by gcongr
      _ = d * (21 * u ^ 2) := by ring
      _ ≤ d * 2 ^ (u * (ε / 2)) := by gcongr
      _ = 2 ^ (u * (1 + ε / 2)) := by
        rw [mul_add, mul_one, Real.rpow_add (by norm_num), h2u]
  have h7 : (2 : ℝ) ^ (n : ℝ) ≤ 2 ^ (1 + u * (1 + ε / 2) * d) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num) (u * (1 + ε / 2)), Real.rpow_natCast,
      Real.rpow_natCast, Real.rpow_one]
    have h8 : ((n : ℝ) * L) ^ d ≤ ((2 : ℝ) ^ (u * (1 + ε / 2))) ^ d := by gcongr
    linarith
  rw [Real.rpow_le_rpow_left_iff (by norm_num)] at h7
  rw [div_lt_iff₀ h0] at hde
  have h8 : (2 : ℝ) < d * u * ε := by nlinarith [mul_pos hdpos h0]
  nlinarith

lemma asym_lower {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : ∀ᶠ d : ℕ in atTop,
    ∃ P : Finset (Fin d → ℝ), Shatters (C d) P ∧
      (1 - 4 * ε) * (d * Real.logb 2 d) ≤ (P.card : ℝ) := by
  have e0 : Tendsto (fun d : ℕ => (d : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop h0).comp tendsto_natCast_atTop_atTop
  have e1 := e0.eventually ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / ε) _ h0).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [e1, log_tendsto.eventually_ge_atTop (1 / ε), eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / ε)] with d hd1 hu hd hde
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  set u : ℝ := Real.logb 2 (d : ℝ) with hudef
  have h2u : (2 : ℝ) ^ u = d := Real.rpow_logb (by norm_num) (by norm_num) hdpos
  have hupos : 0 < u := lt_of_lt_of_le (by positivity) hu
  rw [div_le_iff₀ h0] at hu hde
  obtain ⟨g, hg⟩ : ∃ g, g = ⌊(1 - ε) * d⌋₊ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊(1 - ε) * u⌋₊ := ⟨_, rfl⟩
  have hε1 : 0 < 1 - ε := by linarith
  have hg1 : (g : ℝ) ≤ (1 - ε) * d := by
    rw [hg]
    exact Nat.floor_le (by positivity)
  have hg2 : (1 - ε) * d < g + 1 := by
    rw [hg]
    exact Nat.lt_floor_add_one _
  have hk1 : (k : ℝ) ≤ (1 - ε) * u := by
    rw [hk]
    exact Nat.floor_le (by positivity)
  have hk2 : (1 - ε) * u < k + 1 := by
    rw [hk]
    exact Nat.lt_floor_add_one _
  have hgd' : (g : ℝ) ≤ d := by nlinarith
  have hgd : g ≤ d := by exact_mod_cast hgd'
  have hK : ((2 : ℝ) ^ k) ≤ (d : ℝ) ^ (1 - ε) := by
    rw [← two_rpow_logb hd, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [← hudef]
    linarith
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hKd : ((2 : ℝ) ^ k) ≤ d := by
    refine hK.trans ?_
    calc (d : ℝ) ^ (1 - ε) ≤ (d : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hd1' (by linarith)
      _ = d := Real.rpow_one _
  have hKpos : (0 : ℝ) < 2 ^ k := by positivity
  have hdε : (0 : ℝ) < (d : ℝ) ^ ε := by positivity
  have hsplit : (d : ℝ) ^ (1 - ε) * (d : ℝ) ^ ε = d := by
    rw [← Real.rpow_add hdpos]
    simp
  have hexp : ε * (d : ℝ) ^ ε ≤ ((d - g : ℕ) : ℝ) * (1 / 2 ^ k) := by
    rw [mul_one_div, le_div_iff₀ hKpos, Nat.cast_sub hgd]
    have : ε * (d : ℝ) ^ ε * 2 ^ k ≤ ε * (d : ℝ) ^ ε * (d : ℝ) ^ (1 - ε) := by gcongr
    have h3 : ε * (d : ℝ) ^ ε * (d : ℝ) ^ (1 - ε) = ε * d := by
      rw [mul_assoc, mul_comm ((d : ℝ) ^ ε), hsplit]
    linarith
  have hq0 : 0 ≤ 1 - 1 / (2 : ℝ) ^ k := by
    rw [sub_nonneg, div_le_one hKpos]
    exact one_le_pow₀ (by norm_num)
  have hq : (1 - 1 / (2 : ℝ) ^ k) ^ (d - g) ≤ Real.exp (-ε * (d : ℝ) ^ ε) := by
    calc (1 - 1 / (2 : ℝ) ^ k) ^ (d - g) ≤ (Real.exp (-(1 / (2 : ℝ) ^ k))) ^ (d - g) := by
          have := Real.one_sub_le_exp_neg (1 / (2 : ℝ) ^ k)
          gcongr
      _ = Real.exp (((d - g : ℕ) : ℝ) * (-(1 / (2 : ℝ) ^ k))) := by rw [Real.exp_nat_mul]
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          linarith
  have hd3 : ((d : ℝ) ^ ε) ^ (3 / ε) = d * d * d := by
    rw [← Real.rpow_mul hdpos.le, mul_div_cancel₀ _ h0.ne']
    norm_num
    ring
  have hy : ((g : ℝ) * Fintype.card (Finset (Fin k)) * d) *
      (1 - 1 / (Fintype.card (Finset (Fin k)) : ℝ)) ^ (d - g) < 1 / 2 := by
    have hcard : (Fintype.card (Finset (Fin k)) : ℝ) = 2 ^ k := by simp
    rw [hcard]
    refine lt_of_le_of_lt ?_ hd1
    rw [hd3]
    have h3 : 0 ≤ (1 - 1 / (2 : ℝ) ^ k) ^ (d - g) := by positivity
    gcongr
  obtain ⟨φ, hφ⟩ := random hgd hy
  obtain ⟨P, hP, hPc⟩ := lower φ hφ
  refine ⟨P, hP, ?_⟩
  rw [hPc]
  push_cast
  have h3 : (1 - 2 * ε) * d ≤ g := by nlinarith
  have h4 : (1 - 2 * ε) * u ≤ k := by nlinarith
  have h5 : 0 ≤ 1 - 2 * ε := by linarith
  calc (1 - 4 * ε) * (d * u) ≤ ((1 - 2 * ε) * d) * ((1 - 2 * ε) * u) := by
        have : 0 ≤ ε ^ 2 * (d * u) := by positivity
        nlinarith
    _ ≤ g * k := by gcongr

end OMA.P_mo_260431_c2

open OMA.S_mo_260431_c2 OMA.P_mo_260431_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_260431_c2.main := by
  have hex : ∀ d, ∃ n, IsVCDim (C d) n := by
    intro d
    obtain ⟨M, hM⟩ := bounded d
    let S : Set ℕ := {m | ∃ P : Finset (Fin d → ℝ), Shatters (C d) P ∧ P.card = m}
    have hS : BddAbove S := ⟨M, by
      rintro m ⟨P, hP, rfl⟩
      exact hM P hP⟩
    have hne : S.Nonempty := by
      refine ⟨0, ∅, ?_, rfl⟩
      intro Q hQ
      refine ⟨Set.univ.pi fun _ => ∅, ⟨_, fun _ => ⟨Set.empty_subset _, Or.inl Set.ordConnected_empty⟩, rfl⟩, ?_⟩
      have : Q = ∅ := by simpa using hQ
      simp [this]
    exact ⟨sSup S, Nat.sSup_mem hne hS, fun P hP => le_csSup hS ⟨P, hP, rfl⟩⟩
  choose v hv using hex
  refine ⟨v, hv, tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · have h0 : 0 < min ((1 - a) / 8) (1 / 2) := lt_min (by linarith) (by norm_num)
    have h1 : min ((1 - a) / 8) (1 / 2) ≤ (1 - a) / 8 := min_le_left _ _
    filter_upwards [asym_lower h0 (min_le_right _ _), log_tendsto.eventually_ge_atTop 1,
      eventually_ge_atTop 1] with d hd hu hd1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    obtain ⟨P, hP, hc⟩ := hd
    have h2 : (P.card : ℝ) ≤ v d := by exact_mod_cast (hv d).2 P hP
    have h3 : 0 < (d : ℝ) * Real.logb 2 d := by positivity
    rw [lt_div_iff₀ h3]
    nlinarith
  · have h0 : 0 < min ((a - 1) / 2) 1 := lt_min (by linarith) (by norm_num)
    have h1 : min ((a - 1) / 2) 1 ≤ (a - 1) / 2 := min_le_left _ _
    filter_upwards [asym_upper h0 (min_le_right _ _), log_tendsto.eventually_ge_atTop 1,
      eventually_ge_atTop 1] with d hd hu hd1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    obtain ⟨P, hP, hc⟩ := (hv d).1
    have h2 := hd P hP
    rw [hc] at h2
    have h3 : 0 < (d : ℝ) * Real.logb 2 d := by positivity
    rw [div_lt_iff₀ h3]
    nlinarith
