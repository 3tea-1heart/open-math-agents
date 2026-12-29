import OMAReductions.R_wp_rota_s_basis_conjecture_R1

/-!
Reserve one basis for a final matching. The other rows give independent
columns, each spanning a hyperplane. A column can take exactly those
entries of the reserved basis outside its hyperplane.

A smallest deficient set of r columns sees exactly r - 1 entries.
Deleting any of its columns still leaves all these entries available,
and the remaining columns can be matched onto them. The repair problem
only concerns sets of this form. It allows unrestricted changes to the
availability of entries for larger sets of columns.
-/

namespace OMA.R_wp_rota_s_basis_conjecture_R1_H2_R1

open Finset
open scoped Classical

variable {m : ℕ}

/-- The rectangular packing problem with one fewer row than the rank. -/
def H1 : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ M : Matroid ℕ, M.eRank = ↑(m + 1 : ℕ) →
    ∀ B : Fin m → Set ℕ, (∀ i, M.IsBase (B i)) → Pairwise (Function.onFun Disjoint B) →
      ∃ A : Fin m → Fin (m + 1) → ℕ, (∀ i, Set.range (A i) = B i) ∧
        ∀ j, M.Indep (Set.range fun i => A i j)

/-- Repair one smallest obstruction, retaining all successful tests of
at most its size. For every deleted column the matching uses the same pool. -/
def H2 : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ M : Matroid ℕ, M.eRank = ↑(m + 1 : ℕ) →
    ∀ B : Fin m → Set ℕ, (∀ i, M.IsBase (B i)) → Pairwise (Function.onFun Disjoint B) →
    ∀ b : Finset ℕ, M.IsBase (↑b) → (∀ i, Disjoint (↑b : Set ℕ) (B i)) →
    let rect := fun A : Fin m → Fin (m + 1) → ℕ =>
      (∀ i, Set.range (A i) = B i) ∧ ∀ j, M.Indep (Set.range fun i => A i j)
    let pool := fun (A : Fin m → Fin (m + 1) → ℕ) (j : Fin (m + 1)) =>
      b.filter fun x => x ∉ M.closure (Set.range fun i => A i j)
    let enough := fun (A : Fin m → Fin (m + 1) → ℕ) (T : Finset (Fin (m + 1))) =>
      T.card ≤ (T.biUnion (pool A)).card
    ∀ A : Fin m → Fin (m + 1) → ℕ, rect A →
    ∀ S : Finset (Fin (m + 1)), 2 ≤ S.card →
      (∀ T, T.card < S.card → enough A T) →
      (S.biUnion (pool A)).card + 1 = S.card →
      (∀ j ∈ S, ∃ f : ↥(S.erase j) → ℕ, Function.Injective f ∧
        (∀ i, f i ∈ pool A i.val) ∧
        Set.range f = ↑(S.biUnion (pool A))) →
      ∃ A' : Fin m → Fin (m + 1) → ℕ, rect A' ∧ enough A' S ∧
        ∀ T, T.card ≤ S.card → enough A T → enough A' T

lemma column_size {M : Matroid ℕ} {B : Fin m → Set ℕ} {A : Fin m → Fin (m + 1) → ℕ}
    (hd : Pairwise (Function.onFun Disjoint B))
    (ha : (∀ i, Set.range (A i) = B i) ∧ ∀ j, M.Indep (Set.range fun i => A i j))
    (j : Fin (m + 1)) : (Set.range fun i => A i j).encard = m := by
  have hinj : Function.Injective (fun i => A i j) := by
    intro i k h
    change A i j = A k j at h
    by_contra hne
    have hi : A i j ∈ B i := by rw [← ha.1 i]; exact Set.mem_range_self j
    have hk : A k j ∈ B k := by rw [← ha.1 k]; exact Set.mem_range_self j
    exact Set.disjoint_left.mp (hd hne) hi (h.symm ▸ hk)
  rw [← (Set.finite_range _).cast_ncard_eq, Set.ncard_range_of_injective hinj]
  simp

lemma choices_nonempty {M : Matroid ℕ} {B : Fin m → Set ℕ} {A : Fin m → Fin (m + 1) → ℕ}
    {b : Finset ℕ} (hr : M.eRank = ↑(m + 1 : ℕ)) (hb : M.IsBase (↑b))
    (hd : Pairwise (Function.onFun Disjoint B))
    (ha : (∀ i, Set.range (A i) = B i) ∧ ∀ j, M.Indep (Set.range fun i => A i j))
    (j : Fin (m + 1)) : (b.filter fun x => x ∉ M.closure (Set.range fun i => A i j)).Nonempty := by
  classical
  by_contra he
  have hsub : (↑b : Set ℕ) ⊆ M.closure (Set.range fun i => A i j) := by
    intro x hx
    by_contra h
    exact he ⟨x, mem_filter.mpr ⟨hx, h⟩⟩
  have h := M.eRk_mono hsub
  rw [hb.eRk_eq_eRank, hr, M.eRk_closure_eq] at h
  have h' := h.trans (M.eRk_le_encard _)
  rw [column_size hd ha j] at h'
  exact (Nat.not_succ_le_self m) (by exact_mod_cast h')

lemma full_image {α : Type} [Fintype α] {U : Finset ℕ} {f : α → ℕ}
    (hf : Function.Injective f) (hsub : ∀ i, f i ∈ U)
    (hcard : U.card ≤ Fintype.card α) : Set.range f = ↑U := by
  have he : univ.image f = U := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact hsub i
    · rwa [card_image_of_injective _ hf, card_univ]
  rw [← he, coe_image, coe_univ, Set.image_univ]

/-- Every one-column deletion of a minimum obstruction saturates its neighborhood. -/
lemma deletion {ι : Type} [DecidableEq ι] (t : ι → Finset ℕ) (S : Finset ι)
    (hbad : (S.biUnion t).card < S.card)
    (hmin : ∀ T : Finset ι, T.card < S.card → T.card ≤ (T.biUnion t).card)
    (j : ι) (hj : j ∈ S) :
    ∃ f : ↥(S.erase j) → ℕ, Function.Injective f ∧
      (∀ i, f i ∈ t i.val) ∧ Set.range f = ↑(S.biUnion t) := by
  have hh : ∀ U : Finset ↥(S.erase j), U.card ≤ (U.biUnion fun i => t i.val).card := by
    intro U
    have hu := card_le_univ U
    rw [Fintype.card_coe, card_erase_of_mem hj] at hu
    have hi : (U.image Subtype.val).card = U.card :=
      card_image_of_injective _ Subtype.val_injective
    have hl := hmin (U.image Subtype.val) (by omega)
    rw [hi] at hl
    refine hl.trans (card_le_card ?_)
    intro x hx
    obtain ⟨a, ha, hax⟩ := mem_biUnion.mp hx
    obtain ⟨i, hi', rfl⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨i, hi', hax⟩
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp hh
  refine ⟨f, hf, hm, full_image hf (fun i => ?_) ?_⟩
  · exact mem_biUnion.mpr ⟨i.val, (mem_erase.mp i.property).2, hm i⟩
  · rw [Fintype.card_coe, card_erase_of_mem hj]
    omega

/-- Clear failures in order of increasing size. At a fixed size, minimize
the number of failed tests among rectangles passing all earlier tests. -/
lemma clear_levels (h : H2) (hm : 2 ≤ m) {M : Matroid ℕ}
    (hr : M.eRank = ↑(m + 1 : ℕ)) {B : Fin m → Set ℕ} (hb : ∀ i, M.IsBase (B i))
    (hd : Pairwise (Function.onFun Disjoint B)) {b : Finset ℕ}
    (hbase : M.IsBase (↑b)) (hdis : ∀ i, Disjoint (↑b : Set ℕ) (B i))
    (hstart : ∃ A : Fin m → Fin (m + 1) → ℕ, (∀ i, Set.range (A i) = B i) ∧
      ∀ j, M.Indep (Set.range fun i => A i j)) (r : ℕ) :
    let rect := fun A : Fin m → Fin (m + 1) → ℕ =>
      (∀ i, Set.range (A i) = B i) ∧ ∀ j, M.Indep (Set.range fun i => A i j)
    let pool := fun (A : Fin m → Fin (m + 1) → ℕ) (j : Fin (m + 1)) =>
      b.filter fun x => x ∉ M.closure (Set.range fun i => A i j)
    let enough := fun (A : Fin m → Fin (m + 1) → ℕ) (T : Finset (Fin (m + 1))) =>
      T.card ≤ (T.biUnion (pool A)).card
    ∃ A, rect A ∧ ∀ T : Finset (Fin (m + 1)), T.card ≤ r → enough A T := by
  classical
  intro rect pool enough
  induction r with
  | zero =>
    obtain ⟨A, ha⟩ := hstart
    exact ⟨A, ha, fun _ ht => ht.trans (Nat.zero_le _)⟩
  | succ r ih =>
    let good := fun A => rect A ∧
      ∀ T : Finset (Fin (m + 1)), T.card ≤ r → enough A T
    let bad := fun A => univ.filter fun T : Finset (Fin (m + 1)) =>
      T.card = r + 1 ∧ ¬ enough A T
    have hex : ∃ k : ℕ, ∃ A, good A ∧ (bad A).card = k := by
      obtain ⟨A, ha⟩ := ih
      exact ⟨_, A, ha, rfl⟩
    obtain ⟨A, ha, hk⟩ := Nat.find_spec hex
    refine ⟨A, ha.1, ?_⟩
    intro S hs
    by_contra hfail
    have heq : S.card = r + 1 := by
      by_contra hne
      exact hfail (ha.2 S (by omega))
    have hsmall : ∀ T : Finset (Fin (m + 1)), T.card < S.card → enough A T :=
      fun T ht => ha.2 T (by omega)
    let t := pool A
    have hlt : (S.biUnion t).card < S.card := lt_of_not_ge hfail
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < S.card by omega)
    have hpos : 0 < (S.biUnion t).card := by
      obtain ⟨x, hx⟩ := choices_nonempty hr hbase hd ha.1 j
      exact card_pos.mpr ⟨x, mem_biUnion.mpr ⟨j, hj, hx⟩⟩
    have htight : (S.biUnion t).card + 1 = S.card := by
      have he := card_erase_of_mem hj
      have hu : (S.erase j).card ≤ (S.biUnion t).card :=
        (hsmall (S.erase j) (by omega)).trans
          (card_le_card (biUnion_subset_biUnion_of_subset_left t (erase_subset _ _)))
      omega
    obtain ⟨A', ha', hs', hkeep⟩ := h m hm M hr B hb hd b hbase hdis A ha.1 S
      (by omega) hsmall htight (deletion t S hlt hsmall)
    have hg : good A' := ⟨ha', fun T ht => hkeep T (by omega) (ha.2 T ht)⟩
    have hsub : bad A' ⊆ bad A := by
      intro T ht
      obtain ⟨hu, he, hf⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨hu, he, fun hT => hf (hkeep T (by omega) hT)⟩
    have hss : bad A' ⊂ bad A := by
      refine (ssubset_iff_of_subset hsub).mpr ⟨S, mem_filter.mpr ⟨mem_univ _, heq, hfail⟩, ?_⟩
      exact fun hs'bad => (mem_filter.mp hs'bad).2.2 hs'
    have hl := card_lt_card hss
    rw [hk] at hl
    exact (Nat.not_le_of_lt hl) (Nat.find_min' hex ⟨A', hg, rfl⟩)

lemma finish_column {M : Matroid ℕ} {B : Fin m → Set ℕ} {A : Fin m → Fin (m + 1) → ℕ}
    {b : Finset ℕ} (hr : M.eRank = ↑(m + 1 : ℕ)) (hb : M.IsBase (↑b))
    (hd : Pairwise (Function.onFun Disjoint B))
    (ha : (∀ i, Set.range (A i) = B i) ∧ ∀ j, M.Indep (Set.range fun i => A i j))
    (j : Fin (m + 1)) {x : ℕ} (hx : x ∈ b.filter fun y => y ∉ M.closure (Set.range fun i => A i j)) :
    M.IsBase (insert x (Set.range fun i => A i j)) := by
  classical
  obtain ⟨hx', hcl⟩ := mem_filter.mp hx
  have hne : x ∉ Set.range (fun i => A i j) := fun hh =>
    hcl (M.subset_closure _ (ha.2 j).subset_ground hh)
  have hi := ((ha.2 j).insert_indep_iff_of_notMem hne).mpr ⟨hb.subset_ground hx', hcl⟩
  obtain ⟨D, hD, hs⟩ := hi.exists_isBase_superset
  have hc := hD.encard_eq_eRank.trans hr
  have he : insert x (Set.range fun i => A i j) = D := by
    apply Set.eq_of_subset_of_ncard_le hs _ (Set.finite_of_encard_eq_coe hc)
    rw [Set.ncard_def, Set.ncard_def, hc, Set.encard_insert_of_notMem hne, column_size hd ha j]
    simp
  rwa [he]

theorem main : H1 → H2 → OMA.R_wp_rota_s_basis_conjecture_R1.H2 := by
  classical
  intro pack repair M n hn hr C hc hd
  cases n with
  | zero => omega
  | succ m =>
    have hm : 2 ≤ m := by omega
    let B : Fin m → Set ℕ := fun i => C i.succ
    have hb : ∀ i, M.IsBase (B i) := fun i => hc i.succ
    have hpair : Pairwise (Function.onFun Disjoint B) :=
      fun i k hne => hd (show i.succ ≠ k.succ from fun he => hne (Fin.succ_injective _ he))
    have hf := Set.finite_of_encard_eq_coe ((hc 0).encard_eq_eRank.trans hr)
    let b := hf.toFinset
    have he : (↑b : Set ℕ) = C 0 := hf.coe_toFinset
    have hbase : M.IsBase (↑b) := he.symm ▸ hc 0
    have hdis : ∀ i, Disjoint (↑b : Set ℕ) (B i) := by
      intro i
      rw [he]
      exact hd (Fin.succ_ne_zero i).symm
    obtain ⟨A, ha, hall⟩ := clear_levels repair hm hr hb hpair hbase hdis
      (pack m hm M hr B hb hpair) (m + 1)
    obtain ⟨f, hinj, hmem⟩ :=
      (all_card_le_biUnion_card_iff_existsInjective' (fun j : Fin (m + 1) =>
        b.filter fun x => x ∉ M.closure (Set.range fun i => A i j))).mp
        (fun T => hall T (by simpa using card_le_univ T))
    have hfrow : Set.range f = C 0 := by
      rw [← he]
      refine full_image hinj (fun i => (mem_filter.mp (hmem i)).1) ?_
      have hbc := hbase.encard_eq_eRank.trans hr
      rw [Set.encard_coe_eq_coe_finsetCard] at hbc
      rw [Fintype.card_fin]
      exact le_of_eq (by exact_mod_cast hbc)
    let D : Fin (m + 1) → Fin (m + 1) → ℕ := Fin.cons f A
    have hzero : D 0 = f := Fin.cons_zero _ _
    have hsucc : ∀ i : Fin m, D i.succ = A i := fun i => Fin.cons_succ _ _ i
    refine ⟨D, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [hzero, hfrow]
      | succ i => rw [hsucc]; exact ha.1 i
    · intro j
      have heq : (Set.range fun i => D i j) = insert (f j) (Set.range fun i => A i j) := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩
          cases i using Fin.cases with
          | zero => exact Or.inl (congrFun hzero j)
          | succ i => exact Or.inr ⟨i, (congrFun (hsucc i) j).symm⟩
        · rintro (rfl | ⟨i, rfl⟩)
          · exact ⟨0, congrFun hzero j⟩
          · exact ⟨i.succ, congrFun (hsucc i) j⟩
      rw [heq]
      exact finish_column hr hbase hpair ha j (hmem j)

end OMA.R_wp_rota_s_basis_conjecture_R1_H2_R1
