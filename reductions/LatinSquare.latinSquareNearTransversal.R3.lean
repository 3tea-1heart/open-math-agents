import FormalConjectures.Paper.LatinSquare

-- Reduction LatinSquare.latinSquareNearTransversal.R3
-- Credit: @czm111111
-- Source: D. E. Woolbright, An n × n Latin square has a transversal with
-- at least n − √n distinct elements, J. Combin. Theory A 24 (1978), 235–237.

/-!
# Two expansion bounds for near transversals

Write k for the maximum size of a partial transversal and d = n - k.
A support is a k-element set of columns carrying a partial transversal.

* With the columns fixed, enlarge a palette of k admissible symbols by s
  symbols. At least d(s+1) rows can now be left free, each by its own
  partial transversal on these columns. This version of Woolbright's
  argument gives d² ≤ k by taking the full palette.
* With the columns allowed to change, any prescribed outside column can
  replace at least d different columns of a support. The proof uses all
  free rows in the new column and keeps the set of symbols fixed.

H1 is a set-theoretic bound on the number of supports. On the complements,
each (d-1)-element subset in the shadow has at least d+1 extensions.
H2 asks to find an exposed row in which an outside column supplies a
symbol outside the palette, under the quantitative constraints above.
-/

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R3

open Finset

variable {n : ℕ} {L : LatinSquare n} {C W : Finset (Fin n)} {f : Fin n → Fin n}

/-- Put a fresh value at j. This works both for a previously unused column
and for exchanging one cell of a matching. -/
private lemma inj_change (hf : Set.InjOn f C) {j x : Fin n} (hx : x ∉ C.image f)
    {g : Fin n → Fin n} (hnew : g j = x) (hsame : ∀ i, i ≠ j → g i = f i)
    {D : Finset (Fin n)} (hD : D ⊆ insert j C) : Set.InjOn g D := by
  intro a ha b hb hab
  have ha' := mem_insert.mp (hD ha)
  have hb' := mem_insert.mp (hD hb)
  by_cases aj : a = j
  · by_cases bj : b = j
    · exact aj.trans bj.symm
    rw [aj, hnew, hsame b bj] at hab
    exact (hx (mem_image.mpr ⟨_, hb'.resolve_left bj, hab.symm⟩)).elim
  rw [hsame a aj] at hab
  by_cases bj : b = j
  · rw [bj, hnew] at hab
    exact (hx (mem_image.mpr ⟨_, ha'.resolve_left aj, hab⟩)).elim
  rw [hsame b bj] at hab
  exact hf (ha'.resolve_left aj) (hb'.resolve_left bj) hab

/-- A fresh row and symbol in a fresh column enlarge the partial transversal. -/
private lemma enlarge (hf : Set.InjOn f C)
    (hs : Set.InjOn (fun j => L.mat (f j) j) C)
    {r j : Fin n} (hj : j ∉ C) (hr : r ∉ C.image f)
    (hz : L.mat r j ∉ C.image fun i => L.mat (f i) i) :
    ∃ D : Finset (Fin n), D.card = C.card + 1 ∧
      ∃ g : Fin n → Fin n, Set.InjOn g D ∧ Set.InjOn (fun i => L.mat (g i) i) D := by
  let g := Function.update f j r
  have hgj : g j = r := Function.update_self _ _ _
  have hg (i) (hi : i ≠ j) : g i = f i := Function.update_of_ne hi _ _
  refine ⟨insert j C, card_insert_of_notMem hj, g, inj_change hf hr hgj hg Subset.rfl,
    inj_change hs hz (j := j) ?_ ?_ Subset.rfl⟩
  · exact congrArg (fun a => L.mat a j) hgj
  · exact fun i hi => congrArg (fun a => L.mat a i) (hg i hi)

/-- For a fixed column set and palette, each exposed row has its own witness.
In addition, each witness agrees with the starting matching at every
column whose original row lies outside the growing set A. -/
private lemma grow
    (hf : Set.InjOn f C) (hs : Set.InjOn (fun j => L.mat (f j) j) C)
    (hmax : ∀ D : Finset (Fin n), ∀ g : Fin n → Fin n,
      Set.InjOn g D → Set.InjOn (fun j => L.mat (g j) j) D → D.card ≤ C.card)
    (S : Finset (Fin n)) (hS : Disjoint S (C.image fun j => L.mat (f j) j)) :
    ∃ A : Finset (Fin n), (n - C.card) * (S.card + 1) ≤ A.card ∧
      (C.image f)ᶜ ⊆ A ∧
      ∀ a ∈ A, ∃ g : Fin n → Fin n, Set.InjOn g C ∧
        Set.InjOn (fun j => L.mat (g j) j) C ∧
        (C.image fun j => L.mat (g j) j) ⊆ (C.image fun j => L.mat (f j) j) ∪ S ∧
        a ∉ C.image g ∧ ∀ j ∈ C, f j ∉ A → g j = f j := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨(C.image f)ᶜ, ?_, Subset.rfl, fun a ha =>
        ⟨f, hf, hs, subset_union_left, mem_compl.mp ha, fun _ _ _ => rfl⟩⟩
      simp [card_compl, card_image_of_injOn hf]
  | @insert z S hz ih =>
      rw [disjoint_insert_left] at hS
      obtain ⟨A, hcard, hfree, witness⟩ := ih hS.2
      -- In each exposed row take the unique column of the fresh symbol.
      have ex (a : Fin n) := (Finite.surjective_of_injective (L.row_injective a)) z
      choose q hq using ex
      have inj : Function.Injective q := by
        intro a b hab
        apply L.col_injective (q b)
        change L.mat a (q b) = L.mat b (q b)
        exact (congrArg (L.mat a) hab.symm).trans ((hq a).trans (hq b).symm)
      have fresh : z ∉ (C.image fun j => L.mat (f j) j) ∪ S :=
        fun h => (mem_union.mp h).elim hS.1 hz
      have inside : A.image q ⊆ C := by
        intro j hj
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
        obtain ⟨g, hg, ht, hsub, hmiss, _⟩ := witness a ha
        by_contra ho
        have hn : L.mat a (q a) ∉ C.image fun i => L.mat (g i) i := by
          rw [hq]
          exact fun h => fresh (hsub h)
        obtain ⟨D, hD, u, hu, hv⟩ := enlarge hg ht ho hmiss hn
        exact (Nat.not_succ_le_self _) (hD ▸ hmax D u hu hv)
      let B := (A.image q).image f
      have hB : B ⊆ C.image f := image_mono f inside
      refine ⟨A ∪ B, ?_, hfree.trans subset_union_left, ?_⟩
      · have dis : Disjoint (C.image f)ᶜ B :=
          disjoint_left.mpr fun _ hu hv => mem_compl.mp hu (hB hv)
        have sizeB : B.card = A.card := by
          rw [show B = (A.image q).image f from rfl, card_image_of_injOn
            (hf.mono (show (↑(A.image q) : Set (Fin n)) ⊆ ↑C from inside)),
            card_image_of_injective _ inj]
        have sz := card_le_card (union_subset_union hfree (Subset.refl B))
        rw [card_union_of_disjoint dis, card_compl, Fintype.card_fin,
          card_image_of_injOn hf, sizeB] at sz
        rw [card_insert_of_notMem hz, Nat.mul_succ]
        omega
      · intro a ha
        by_cases old : a ∈ A
        · obtain ⟨g, hg, ht, hsub, hmiss, fix⟩ := witness a old
          exact ⟨g, hg, ht, hsub.trans (union_subset_union (Subset.refl _) (subset_insert _ _)),
            hmiss, fun j hj h => fix j hj (fun h' => h (mem_union_left _ h'))⟩
        obtain ⟨j, hj, rfl⟩ := mem_image.mp ((mem_union.mp ha).resolve_left old : a ∈ B)
        have hjC := inside hj
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
        obtain ⟨g, hg, ht, hsub, hmiss, fix⟩ := witness r hr
        have fixed := fix _ hjC old
        let u := Function.update g (q r) r
        have ux : u (q r) = r := Function.update_self _ _ _
        have same (i) (hi : i ≠ q r) : u i = g i := Function.update_of_ne hi _ _
        refine ⟨u, inj_change hg hmiss ux same (subset_insert _ _), inj_change ht
          (show z ∉ C.image (fun j => L.mat (g j) j) from fun h => fresh (hsub h))
          (j := q r) ?_ ?_ (subset_insert _ _), ?_, ?_, ?_⟩
        · rw [ux, hq]
        · intro i hi
          rw [same i hi]
        · intro w hw
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
          by_cases he : i = q r
          · rw [he, ux, hq]
            exact mem_union_right _ (mem_insert_self _ _)
          · rw [same i he]
            exact union_subset_union (Subset.refl _) (subset_insert _ _)
              (hsub (mem_image_of_mem _ hi))
        · intro hw
          obtain ⟨i, hi, he⟩ := mem_image.mp hw
          by_cases heq : i = q r
          · rw [heq, ux] at he
            exact hmiss (mem_image.mpr ⟨_, hjC, fixed.trans he.symm⟩)
          · rw [same i heq] at he
            exact heq (hg hi hjC (he.trans fixed.symm))
        · intro i hi h
          have ne : i ≠ q r := by
            rintro rfl
            exact h (mem_union_right _ (mem_image_of_mem f hj))
          exact (same i ne).trans (fix i hi (fun h' => h (mem_union_left _ h')))

/-- A palette with s spare symbols yields at least (s+1)d different free rows.
The matchings exposing the rows may differ, but they use the same columns. -/
lemma palette_bound (hf : Set.InjOn f C) (hs : Set.InjOn (fun j => L.mat (f j) j) C)
    (hmax : ∀ D : Finset (Fin n), ∀ g : Fin n → Fin n,
      Set.InjOn g D → Set.InjOn (fun j => L.mat (g j) j) D → D.card ≤ C.card)
    (hw : (C.image fun j => L.mat (f j) j) ⊆ W) :
    (n - C.card) * (W.card - C.card + 1) ≤
      {r : Fin n | ∃ g : Fin n → Fin n, Set.InjOn g C ∧
        Set.InjOn (fun j => L.mat (g j) j) C ∧
        (C.image fun j => L.mat (g j) j) ⊆ W ∧ r ∉ C.image g}.ncard := by
  classical
  let P := C.image fun j => L.mat (f j) j
  obtain ⟨A, hA, _, expose⟩ := grow hf hs hmax (W \ P) sdiff_disjoint
  rw [card_sdiff_of_subset hw, card_image_of_injOn hs] at hA
  refine hA.trans ?_
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro a ha
  obtain ⟨g, hg, ht, hsub, hmiss, _⟩ := expose a ha
  exact ⟨g, hg, ht, hsub.trans (union_subset hw sdiff_subset), hmiss⟩

/-- In particular the deficit d satisfies d² ≤ k for a maximum partial
transversal of length k. Take the palette of all n symbols. -/
lemma square_bound (hf : Set.InjOn f C) (hs : Set.InjOn (fun j => L.mat (f j) j) C)
    (hmax : ∀ D : Finset (Fin n), ∀ g : Fin n → Fin n,
      Set.InjOn g D → Set.InjOn (fun j => L.mat (g j) j) D → D.card ≤ C.card) :
    (n - C.card) * (n - C.card) ≤ C.card := by
  obtain ⟨A, hA, _, _⟩ := grow hf hs hmax (C.image fun j => L.mat (f j) j)ᶜ
    disjoint_compl_left
  rw [card_compl, Fintype.card_fin, card_image_of_injOn hs, Nat.mul_succ] at hA
  have ha := card_le_univ A
  rw [Fintype.card_fin] at ha
  omega

private lemma near (hf : Set.InjOn f C) (hs : Set.InjOn (fun j => L.mat (f j) j) C)
    (h : n - 1 ≤ C.card) : ∃ ρ σ, IsNearTransversal L ρ σ := by
  let j : Fin (n - 1) ↪ ↥C := (Fin.castLEEmb h).trans C.equivFin.symm.toEmbedding
  let u : Fin (n - 1) ↪ Fin n := j.trans (Function.Embedding.subtype _)
  have hu (i) : u i ∈ C := (j i).property
  exact ⟨fun i => f (u i), u, fun a b eq => u.injective (hf (hu a) (hu b) eq),
    u.injective, fun a b eq => u.injective (hs (hu a) (hu b) eq)⟩

private lemma longest (L : LatinSquare n) :
    ∃ (C : Finset (Fin n)) (f : Fin n → Fin n), Set.InjOn f C ∧
      Set.InjOn (fun j => L.mat (f j) j) C ∧
      ∀ D : Finset (Fin n), ∀ g : Fin n → Fin n,
        Set.InjOn g D → Set.InjOn (fun j => L.mat (g j) j) D → D.card ≤ C.card := by
  classical
  let good (D : Finset (Fin n)) := ∃ g : Fin n → Fin n, Set.InjOn g D ∧
      Set.InjOn (fun j => L.mat (g j) j) D
  have he : good ∅ := ⟨id, by simp, by simp⟩
  obtain ⟨C, hC, best⟩ := exists_max_image (univ.filter good) card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  obtain ⟨f, hf, hs⟩ := (mem_filter.mp hC).2
  exact ⟨C, f, hf, hs, fun D g hg ht =>
    best D (mem_filter.mpr ⟨mem_univ _, g, hg, ht⟩)⟩

/-- Insert a free row in a new column and erase the old occurrence of
its symbol. Only the row and column supports change. -/
private lemma exchange (hf : Set.InjOn f C) (hs : Set.InjOn (fun j => L.mat (f j) j) C)
    {j r i : Fin n} (hr : r ∉ C.image f) (hi : i ∈ C)
    (eq : L.mat r j = L.mat (f i) i) :
    ∃ g : Fin n → Fin n, Set.InjOn g (↑(insert j (C.erase i) : Finset (Fin n))) ∧
      Set.InjOn (fun c => L.mat (g c) c) (↑(insert j (C.erase i) : Finset (Fin n))) := by
  let g := Function.update f j r
  have hgj : g j = r := Function.update_self _ _ _
  have hg (c) (hc : c ≠ j) : g c = f c := Function.update_of_ne hc _ _
  have sub : (↑(C.erase i) : Set (Fin n)) ⊆ C := erase_subset _ _
  have fresh : L.mat r j ∉ (C.erase i).image (fun c => L.mat (f c) c) := by
    intro h
    obtain ⟨c, hc, he⟩ := mem_image.mp h
    exact (mem_erase.mp hc).1 (hs (sub hc) hi (he.trans eq))
  have free : r ∉ (C.erase i).image f := fun h => hr (image_mono f (erase_subset _ _) h)
  exact ⟨g, inj_change (hf.mono sub) free hgj hg Subset.rfl,
    inj_change (hs.mono sub) fresh (j := j) (g := fun c => L.mat (g c) c)
      (congrArg (fun a => L.mat a j) hgj)
      (fun c hc => congrArg (fun a => L.mat a c) (hg c hc)) Subset.rfl⟩

private lemma branches (hf : Set.InjOn f C) (hs : Set.InjOn (fun j => L.mat (f j) j) C)
    (hmax : ∀ D : Finset (Fin n), ∀ g : Fin n → Fin n,
      Set.InjOn g D → Set.InjOn (fun j => L.mat (g j) j) D → D.card ≤ C.card)
    {F : Finset (Finset (Fin n))}
    (hall : ∀ D : Finset (Fin n), D.card = C.card → ∀ g : Fin n → Fin n,
      Set.InjOn g D → Set.InjOn (fun j => L.mat (g j) j) D → D ∈ F)
    {j : Fin n} (hj : j ∉ C) :
    n - C.card ≤ (C.filter fun i => insert j (C.erase i) ∈ F).card := by
  classical
  let R := (C.image f)ᶜ
  have hit (r : Fin n) : ∃ i, r ∈ R → i ∈ C ∧ L.mat r j = L.mat (f i) i := by
    by_cases hr : r ∈ R
    · have hz : L.mat r j ∈ C.image (fun c => L.mat (f c) c) := by
        by_contra no
        obtain ⟨D, hD, g, hg, ht⟩ := enlarge hf hs hj (mem_compl.mp hr) no
        exact (Nat.not_succ_le_self _) (hD ▸ hmax D g hg ht)
      obtain ⟨i, hi, eq⟩ := mem_image.mp hz
      exact ⟨i, fun _ => ⟨hi, eq.symm⟩⟩
    · exact ⟨j, fun h => (hr h).elim⟩
  choose p hp using hit
  have inj : Set.InjOn p R := by
    intro r hr s hs' he
    apply L.col_injective j
    change L.mat r j = L.mat s j
    rw [(hp r hr).2, (hp s hs').2, he]
  have sz : (R.image p).card = n - C.card := by
    rw [card_image_of_injOn inj, show R = (C.image f)ᶜ from rfl, card_compl, Fintype.card_fin,
      card_image_of_injOn hf]
  rw [← sz]
  apply card_le_card
  intro i hi
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hi
  obtain ⟨hc, eq⟩ := hp r hr
  obtain ⟨g, hg, ht⟩ := exchange hf hs (mem_compl.mp hr) hc eq
  refine mem_filter.mpr ⟨hc, hall _ ?_ g hg ht⟩
  rw [card_insert_of_notMem (fun h => hj (mem_of_mem_erase h)), card_erase_add_one hc]

/-- A nonempty family of k-sets, with at least d choices of what to
exchange for each prescribed outside element, has at least this size. -/
def H1 : Prop :=
  ∀ (n k d : ℕ), k + d = n → 2 ≤ d →
    ∀ F : Finset (Finset (Fin n)), F.Nonempty →
    (∀ C ∈ F, C.card = k) →
    (∀ C ∈ F, ∀ j ∉ C, d ≤ (C.filter fun i => insert j (C.erase i) ∈ F).card) →
    Nat.choose (2*d) d ≤ F.card

/-- A palette obstruction for a family of supported column sets.
The row r and outside column j only need to work for one palette W. -/
def H2 : Prop :=
  ∀ (n k d : ℕ), k + d = n → 2 ≤ d → d*d ≤ k → ∀ L : LatinSquare n,
    let good := fun (C : Finset (Fin n)) (g : Fin n → Fin n) =>
      Set.InjOn g C ∧ Set.InjOn (fun j => L.mat (g j) j) C
    let exposed := fun (C W : Finset (Fin n)) =>
      {r : Fin n | ∃ g : Fin n → Fin n, good C g ∧
        (C.image fun j => L.mat (g j) j) ⊆ W ∧ r ∉ C.image g}
    ∀ F : Finset (Finset (Fin n)),
      (∀ C, C ∈ F ↔ C.card = k ∧ ∃ g, good C g) →
      Nat.choose (2*d) d ≤ F.card →
      (∀ C ∈ F, ∀ W : Finset (Fin n), (∃ g, good C g ∧
        (C.image fun j => L.mat (g j) j) ⊆ W) →
        d * (W.card - k + 1) ≤ (exposed C W).ncard) →
      ∃ C ∈ F, ∃ W : Finset (Fin n), ∃ r ∈ exposed C W, ∃ j ∉ C, L.mat r j ∉ W

theorem main : H1 → H2 → type_of% @LatinSquare.latinSquareNearTransversal := by
  classical
  intro count find n L
  obtain ⟨T, f, hf, hs, hmax⟩ := longest L
  by_cases ok : n - 1 ≤ T.card
  · exact near hf hs ok
  let d := n - T.card
  have hd : 2 ≤ d := by dsimp [d]; omega
  have he : T.card + d = n := by dsimp [d]; omega
  let good (C : Finset (Fin n)) (g : Fin n → Fin n) :=
    Set.InjOn g C ∧ Set.InjOn (fun j => L.mat (g j) j) C
  let F := univ.filter fun C : Finset (Fin n) => C.card = T.card ∧ ∃ g, good C g
  have allF (C : Finset (Fin n)) : C ∈ F ↔ C.card = T.card ∧ ∃ g, good C g := by
    simp [F]
  have best (C : Finset (Fin n)) (hc : C ∈ F) (D : Finset (Fin n)) (g : Fin n → Fin n) (hg : Set.InjOn g D)
      (ht : Set.InjOn (fun j => L.mat (g j) j) D) : D.card ≤ C.card := by
    rw [((allF _).mp hc).1]
    exact hmax D g hg ht
  have many : Nat.choose (2*d) d ≤ F.card := by
    apply count n T.card d he hd F ⟨T, (allF _).mpr ⟨rfl, f, hf, hs⟩⟩
      (fun C hc => ((allF C).mp hc).1)
    intro C hc j hj
    obtain ⟨eq, g, hg, ht⟩ := (allF C).mp hc
    change n - T.card ≤ _
    rw [← eq]
    apply branches hg ht (best C hc) _ hj
    exact fun D hD u hu hv => (allF _).mpr ⟨hD.trans eq, u, hu, hv⟩
  have key := find n T.card d he hd (square_bound hf hs hmax) L F allF many
  have spread (C : Finset (Fin n)) (hc : C ∈ F) (W : Finset (Fin n))
      (hx : ∃ g, good C g ∧ (C.image fun j => L.mat (g j) j) ⊆ W) :
      d * (W.card - T.card + 1) ≤
        {r : Fin n | ∃ g : Fin n → Fin n, good C g ∧
          (C.image fun j => L.mat (g j) j) ⊆ W ∧ r ∉ C.image g}.ncard := by
    obtain ⟨g, ⟨hg, ht⟩, hw⟩ := hx
    have p := palette_bound hg ht (best C hc) hw
    rw [((allF C).mp hc).1] at p
    simpa only [good, and_assoc] using p
  obtain ⟨C, hc, W, r, ⟨g, ⟨hg, ht⟩, hw, hr⟩, j, hj, hz⟩ := key spread
  obtain ⟨D, hD, u, hu, hv⟩ := enlarge hg ht hj hr (fun h => hz (hw h))
  exact ((Nat.not_succ_le_self _) (hD ▸ best C hc D u hu hv)).elim

end OMA.R_LatinSquare_latinSquareNearTransversal_R3
