import OMAStatements.S_mo_275827
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Order.Zorn
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Encodable.Basic

open Set Cardinal OMA.S_mo_275827

lemma OMA.reap_branches (A : Set ℕ) (hA : A.Infinite) :
    ∃ B : Set ℕ → Set ℕ, (∀ x, (B x).Infinite ∧ B x ⊆ A) ∧
      Pairwise (fun x y => (B x ∩ B y).Finite) := by
  classical
  let e := hA.natEmbedding A
  let L (x : Set ℕ) (n : ℕ) : List Bool := List.ofFn (fun i : Fin n => decide (i.val ∈ x))
  have hlen (x : Set ℕ) (n : ℕ) : (L x n).length = n := by simp [L]
  let f (x : Set ℕ) (n : ℕ) : ℕ := (e (Encodable.encode (L x n))).val
  have he {x y : Set ℕ} {m n : ℕ} (h : f x m = f y n) : L x m = L y n :=
    Encodable.encode_injective (e.injective (Subtype.ext h))
  have hn {x y : Set ℕ} {m n : ℕ} (h : L x m = L y n) : m = n := by
    simpa only [hlen] using congrArg List.length h
  refine ⟨fun x => range (f x), fun x => ⟨infinite_range_of_injective (fun _ _ h => hn (he h)), ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (e _).property
  · intro x y hxy
    have hk : ∃ k : ℕ, ¬ (k ∈ x ↔ k ∈ y) := by
      by_contra! h
      exact hxy (Set.ext h)
    obtain ⟨k, hk⟩ := hk
    apply ((finite_Iic k).image (f x)).subset
    rintro z ⟨⟨m, hm⟩, ⟨n, hn'⟩⟩
    have hl := he (hm.trans hn'.symm)
    obtain rfl := hn hl
    refine ⟨m, ?_, hm⟩
    change m ≤ k
    by_contra! ht
    have hh := congrArg (fun l : List Bool => l[k]?) hl
    apply hk
    simpa [L, ht] using hh

lemma OMA.reap_union_bound {ι α : Type} (k : Cardinal) (hk : aleph0 ≤ k) (hi : mk ι ≤ k)
    (s : ι → Set α) (hs : ∀ i, mk ↥(s i) ≤ k) : mk ↥(⋃ i, s i) ≤ k := by
  refine mk_iUnion_le_sum_mk.trans ?_
  calc
    sum (fun i => mk ↥(s i)) ≤ sum (fun _ : ι => k) := sum_le_sum _ _ hs
    _ = mk ι * k := by simpa only [lift_id] using (sum_const ι k)
    _ ≤ k := mul_le_of_le hk hi le_rfl

lemma OMA.reap_pick {ι α : Type} (T : ι → Set α) (hT : ∀ i, mk ι < mk ↥(T i)) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ T i := by
  classical
  let R : ι → ι → Prop := WellOrderingRel
  have wf : WellFounded R := IsWellFounded.wf
  have avail (i : ι) (g : ∀ j : ι, R j i → α) :
      ∃ a, a ∈ T i ∧ a ∉ range (fun j : {j // R j i} => g j.1 j.2) := by
    let G := range (fun j : {j // R j i} => g j.1 j.2)
    have hG : mk ↥G ≤ mk ι := mk_range_le.trans (mk_subtype_le _)
    obtain ⟨a, ha⟩ := sdiff_nonempty_of_mk_lt_mk (hG.trans_lt (hT i))
    exact ⟨a, ha.1, ha.2⟩
  let f : ι → α := wf.fix (fun i g => (avail i g).choose)
  have hf (i : ι) : f i ∈ T i ∧ ∀ j, R j i → f i ≠ f j := by
    have hh := (avail i (fun j _ => f j)).choose_spec
    have eqn : f i = (avail i (fun j _ => f j)).choose := wf.fix_eq _ _
    refine ⟨eqn ▸ hh.1, fun j hji hij => hh.2 ?_⟩
    exact ⟨⟨j, hji⟩, hij.symm.trans eqn⟩
  refine ⟨f, ?_, fun i => (hf i).1⟩
  intro i j hij
  rcases @trichotomous ι R _ i j with h | h | h
  · exact False.elim ((hf j).2 i h hij.symm)
  · exact h
  · exact False.elim ((hf i).2 j h hij)

structure OMA.ReapPartial {ι : Type} (A : ι → Set ℕ) (P : Set (ι × Set ℕ)) : Prop where
  good : ∀ p ∈ P, p.2.Infinite ∧ p.2 ⊆ A p.1
  apart : P.Pairwise (fun p q => p.1 ≠ q.1 ∧ (p.2 ∩ q.2).Finite)
  residual : ∀ p ∈ P, ∀ j, (¬ ∃ b, (j, b) ∈ P) → (p.2 ∩ A j).Finite

lemma OMA.reap_maxpartial {ι : Type} (A : ι → Set ℕ) :
    ∃ P : Set (ι × Set ℕ), Maximal (OMA.ReapPartial A) P := by
  apply zorn_subset {P | OMA.ReapPartial A P}
  intro c hc hchain
  refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun _ h => subset_sUnion_of_mem h⟩
  · intro p hp
    obtain ⟨S, hS, hpS⟩ := mem_sUnion.mp hp
    exact (hc hS).good p hpS
  · intro p hp q hq hpq
    obtain ⟨S, hS, hpS⟩ := mem_sUnion.mp hp
    obtain ⟨T, hT, hqT⟩ := mem_sUnion.mp hq
    rcases hchain.total hS hT with h | h
    · exact (hc hT).apart (h hpS) hqT hpq
    · exact (hc hS).apart hpS (h hqT) hpq
  · intro p hp j hj
    obtain ⟨S, hS, hpS⟩ := mem_sUnion.mp hp
    exact (hc hS).residual p hpS j (fun ⟨b, hb⟩ => hj ⟨b, mem_sUnion_of_mem hb hS⟩)

lemma OMA.reap_adr {ι : Type} (A : ι → Set ℕ) (hA : ∀ i, (A i).Infinite)
    (hc : mk ι < mk (Set ℕ)) :
    ∃ B : ι → Set ℕ, (∀ i, (B i).Infinite ∧ B i ⊆ A i) ∧
      Pairwise (fun i j => (B i ∩ B j).Finite) := by
  classical
  obtain ⟨P, hm⟩ := OMA.reap_maxpartial A
  have hp := hm.1
  have ht : ∀ i, ∃ b, (i, b) ∈ P := by
    by_contra! hn
    obtain ⟨i, hi⟩ := hn
    let J := {j : ι // ¬ ∃ b, (j, b) ∈ P}
    let k := max aleph0 (mk ι)
    have hk : aleph0 ≤ k := le_max_left _ _
    have hι : mk ι ≤ k := le_max_right _ _
    have hk' : k < mk (Set ℕ) := by
      apply max_lt_iff.mpr ⟨?_, hc⟩
      rw [mk_set, mk_nat]
      exact cantor _
    obtain ⟨D, hD, hDD⟩ := OMA.reap_branches (A i) (hA i)
    let T (j : J) : Set (Set ℕ) := {x | (D x ∩ A j.1).Infinite}
    let I := {j : J // k < mk ↥(T j)}
    let Small := {j : J // mk ↥(T j) ≤ k}
    let W : Set (Set ℕ) := ⋃ j : Small, T j.1
    have hW : mk ↥W ≤ k := OMA.reap_union_bound k hk
      ((mk_subtype_le _).trans ((mk_subtype_le _).trans hι)) _ (fun j => j.2)
    have hlarge (j : I) : mk I < mk ↥(T j.1 \ W) := by
      refine ((mk_subtype_le _).trans ((mk_subtype_le _).trans hι)).trans_lt ?_
      by_contra! h
      exact (not_le_of_gt j.2) ((le_mk_sdiff_add_mk (T j.1) W).trans (add_le_of_le hk h hW))
    obtain ⟨f, hf, hmem⟩ := OMA.reap_pick (fun j : I => T j.1 \ W) hlarge
    let g (j : I) : ι × Set ℕ := (j.1.1, D (f j) ∩ A j.1.1)
    let Q := range g
    have hsmall (j : I) (l : J) (hl : mk ↥(T l) ≤ k) : (D (f j) ∩ A l.1).Finite := by
      by_contra h
      exact (hmem j).2 (mem_iUnion.mpr ⟨⟨l, hl⟩, h⟩)
    have hpair (p q : ι × Set ℕ) (hp' : p ∈ P) (hq : q ∈ Q) :
        p.1 ≠ q.1 ∧ (p.2 ∩ q.2).Finite := by
      obtain ⟨j, rfl⟩ := hq
      refine ⟨?_, (hp.residual p hp' j.1.1 j.1.2).subset ?_⟩
      · intro h
        change p.1 = j.1.1 at h
        apply j.1.2
        refine ⟨p.2, ?_⟩
        rw [← h]
        exact hp'
      · intro x hx
        exact ⟨hx.1, hx.2.2⟩
    have hPQ : OMA.ReapPartial A (P ∪ Q) := by
      constructor
      · intro p h
        rcases h with h | ⟨j, rfl⟩
        · exact hp.good p h
        · exact ⟨(hmem j).1, inter_subset_right⟩
      · intro p h₁ q h₂ hne
        rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
        · exact hp.apart h₁ h₂ hne
        · exact hpair p q h₁ h₂
        · exact ⟨(hpair q p h₂ h₁).1.symm, by simpa only [inter_comm] using (hpair q p h₂ h₁).2⟩
        · obtain ⟨j, rfl⟩ := h₁
          obtain ⟨l, rfl⟩ := h₂
          have hne' : j ≠ l := fun h => hne (congrArg g h)
          refine ⟨fun h => hne' (Subtype.ext (Subtype.ext h)), ?_⟩
          exact (hDD (fun h => hne' (hf h))).subset (fun _ hx => ⟨hx.1.1, hx.2.1⟩)
      · intro p hp' j hj
        have hj' : ¬ ∃ b, (j, b) ∈ P := fun ⟨b, hb⟩ => hj ⟨b, Or.inl hb⟩
        rcases hp' with hp' | ⟨l, rfl⟩
        · exact hp.residual p hp' j hj'
        · have hs : mk ↥(T (⟨j, hj'⟩ : J)) ≤ k := by
            by_contra! h
            let j' : I := ⟨⟨j, hj'⟩, h⟩
            exact hj ⟨(g j').2, Or.inr ⟨j', rfl⟩⟩
          exact (hsmall l ⟨j, hj'⟩ hs).subset (fun _ hx => ⟨hx.1.1, hx.2⟩)
    let i' : J := ⟨i, fun ⟨b, hb⟩ => hi b hb⟩
    have hTi : T i' = Set.univ := eq_univ_of_forall (fun x => (hD x).1.mono (subset_inter Subset.rfl (hD x).2))
    have hi' : k < mk ↥(T i') := by
      rw [hTi, mk_univ]
      exact hk'
    let j : I := ⟨i', hi'⟩
    exact hi (g j).2 (hm.2 hPQ subset_union_left (Or.inr ⟨j, rfl⟩))
  choose B hB using ht
  exact ⟨B, fun i => hp.good _ (hB i),
    fun i j hij => (hp.apart (hB i) (hB j) (fun he => hij (congrArg Prod.fst he))).2⟩

lemma OMA.reap_ad_exists : ∃ F : Set (Set ℕ), IsReaping F ∧ F.Pairwise (fun a b => (a ∩ b).Finite) := by
  classical
  obtain ⟨D, hD, hDD⟩ := OMA.reap_branches Set.univ infinite_univ
  let B (d : Set ℕ) := if (D d ∩ d).Infinite then D d ∩ d else D d \ d
  have hB (d) : (B d).Infinite ∧ B d ⊆ D d ∧ ((B d \ d).Finite ∨ (B d ∩ d).Finite) := by
    unfold B
    split
    · rename_i h
      refine ⟨h, inter_subset_left, Or.inl ?_⟩
      exact finite_empty.subset (fun _ hx => False.elim (hx.2 hx.1.2))
    · rename_i h
      refine ⟨?_, sdiff_subset, Or.inr ?_⟩
      · intro hfin
        exact (hD d).1 ((hfin.union (not_infinite.mp h)).subset (by
          intro x hx
          by_cases hd : x ∈ d
          · exact Or.inr ⟨hx, hd⟩
          · exact Or.inl ⟨hx, hd⟩))
      · exact finite_empty.subset (fun _ hx => False.elim (hx.1.2 hx.2))
  refine ⟨range B, ⟨?_, fun d => ⟨B d, mem_range_self d, (hB d).2.2⟩⟩, ?_⟩
  · rintro _ ⟨d, rfl⟩
    exact (hB d).1
  · rintro _ ⟨d, rfl⟩ _ ⟨e, rfl⟩ hne
    exact (hDD (fun h => hne (congrArg B h))).subset (inter_subset_inter (hB d).2.1 (hB e).2.1)

theorem OMA.solution : type_of% @OMA.S_mo_275827.main := by
  classical
  let S : Set Cardinal := {k | ∃ F : Set (Set ℕ), IsReaping F ∧ mk ↥F = k}
  obtain ⟨G, hG, hGad⟩ := OMA.reap_ad_exists
  have wf : WellFounded ((· < ·) : Cardinal → Cardinal → Prop) := IsWellFounded.wf
  obtain ⟨k, ⟨F, hF, rfl⟩, hmin⟩ := wf.has_min S ⟨mk ↥G, G, hG, rfl⟩
  have hleast (H : Set (Set ℕ)) (hH : IsReaping H) : mk ↥F ≤ mk ↥H :=
    le_of_not_gt (hmin _ ⟨H, hH, rfl⟩)
  by_cases hsmall : mk ↥F < mk (Set ℕ)
  · obtain ⟨B, hB, hBB⟩ := OMA.reap_adr (fun i : F => i.val) (fun i => hF.1 _ i.2) hsmall
    refine ⟨range B, ⟨?_, ?_⟩, ?_, fun H hH => mk_range_le.trans (hleast H hH)⟩
    · rintro _ ⟨i, rfl⟩
      exact (hB i).1
    · intro d
      obtain ⟨a, ha, h⟩ := hF.2 d
      let i : F := ⟨a, ha⟩
      refine ⟨B i, mem_range_self i, ?_⟩
      rcases h with h | h
      · exact Or.inl (h.subset (sdiff_subset_sdiff_left (hB i).2))
      · exact Or.inr (h.subset (inter_subset_inter_left _ (hB i).2))
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      exact hBB (fun h => hne (congrArg B h))
  · exact ⟨G, hG, hGad, fun H hH => (mk_set_le G).trans ((le_of_not_gt hsmall).trans (hleast H hH))⟩
