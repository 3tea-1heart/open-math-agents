import OMAReductions.R_wp_big_line_big_clique_conjecture_R1

/-!
# Growing visibility cliques by matching blocked pairs

The base case uses empty convex pentagons. For the induction step, a generic
linear projection cuts the set into consecutive slabs. Each slab of the
previous threshold size supplies a clique, and no point outside the slab
can block an internal segment. Thus the cliques occupy a positive fraction
of the set and even their convex hulls are pairwise disjoint.

The remaining obstruction is a matching condition on disjoint cliques.
If it fails for a pair A, B, a deficient subset X of A sees every point
of B outside its blocked neighborhood. These points together with X
give a strictly larger clique.
-/

namespace OMA.R_wp_big_line_big_clique_conjecture_R1_H2_R1

open OMA.S_wp_big_line_big_clique_conjecture
open scoped Classical

/-- A set with bounded line sizes contains an empty convex pentagon
once it is sufficiently large. -/
def H1 : Prop :=
  ∀ ℓ : ℕ, 4 ≤ ℓ → ∃ n : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), n ≤ S.card →
    (¬ ∃ L ⊆ S, L.card = ℓ ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) →
    ∃ C ⊆ S, C.card = 5 ∧
      (∀ x ∈ C, x ∉ convexHull ℝ (↑(C.erase x) : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ x ∈ S, x ∈ convexHull ℝ (↑C : Set (EuclideanSpace ℝ (Fin 2))) → x ∈ C)

/-- In a large set with bounded line sizes and a positive density of
separated visible t-cliques, some two disjoint visible t-cliques have
no perfect matching by blocked segments. The pair can be chosen freely. -/
def H2 : Prop :=
  let P := EuclideanSpace ℝ (Fin 2)
  let clique (S : Finset P) (t : ℕ) (C : Finset P) :=
    C ⊆ S ∧ C.card = t ∧ ∀ p ∈ C, ∀ q ∈ C, p ≠ q → Visible S p q
  ∀ t ℓ m : ℕ, 5 ≤ t → 4 ≤ ℓ → 0 < m → ∃ N : ℕ, ∀ S : Finset P, N ≤ S.card →
    (¬ ∃ L ⊆ S, L.card = ℓ ∧ Collinear ℝ (L : Set P)) →
    (∃ F : Finset (Finset P), S.card / m ≤ F.card ∧ (∀ C ∈ F, clique S t C) ∧
      ∀ A ∈ F, ∀ B ∈ F, A ≠ B →
        Disjoint (convexHull ℝ (A : Set P)) (convexHull ℝ (B : Set P))) →
    ∃ A B : Finset P, clique S t A ∧ clique S t B ∧ Disjoint A B ∧
      ¬ ∃ f : A → P, Function.Injective f ∧
        ∀ a : A, f a ∈ B ∧ ∃ r ∈ S, r ∈ openSegment ℝ a.val (f a)

section Proof

private abbrev P := EuclideanSpace ℝ (Fin 2)

private def short (ℓ : ℕ) (S : Finset P) :=
  ¬ ∃ L ⊆ S, L.card = ℓ ∧ Collinear ℝ (L : Set P)

private def complete (S : Finset P) (t : ℕ) (C : Finset P) :=
  C ⊆ S ∧ C.card = t ∧ ∀ p ∈ C, ∀ q ∈ C, p ≠ q → Visible S p q

private lemma grow {S A B : Finset P} {t : ℕ}
    (ha : complete S t A) (hb : complete S t B) (hd : Disjoint A B)
    (hn : ¬ ∃ f : A → P, Function.Injective f ∧
      ∀ a : A, f a ∈ B ∧ ∃ r ∈ S, r ∈ openSegment ℝ a.val (f a)) :
    ∃ C, complete S (t+1) C := by
  let bad (a : A) := B.filter fun b => ∃ r ∈ S, r ∈ openSegment ℝ a.val b
  have fail : ¬ ∀ X : Finset A, X.card ≤ (X.biUnion bad).card := by
    intro h
    obtain ⟨f, hi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' bad).mp h
    exact hn ⟨f, hi, fun a => Finset.mem_filter.mp (hf a)⟩
  obtain ⟨X, hx⟩ := not_forall.mp fail
  let U := X.image Subtype.val
  let V := B \ X.biUnion bad
  have hu : U ⊆ A := Finset.image_subset_iff.mpr fun a _ => a.property
  have hv : V ⊆ B := Finset.sdiff_subset
  have hsub : X.biUnion bad ⊆ B := by
    intro b h
    obtain ⟨a, _, hab⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp hab).1
  have cross : ∀ a ∈ U, ∀ b ∈ V, Visible S a b := by
    intro a h b h' r hr hmem
    obtain ⟨x, hX, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_sdiff.mp h').2 (Finset.mem_biUnion.mpr
      ⟨x, hX, Finset.mem_filter.mpr ⟨hv h', r, hr, hmem⟩⟩)
  have large : t+1 ≤ (U ∪ V).card := by
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left hu (Finset.disjoint_of_subset_right hv hd))]
    have hU : U.card = X.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hV : V.card = t - (X.biUnion bad).card := by
      rw [show V = B \ X.biUnion bad from rfl, Finset.card_sdiff_of_subset hsub, hb.2.1]
    omega
  obtain ⟨C, hc, hsize⟩ := Finset.exists_subset_card_eq large
  refine ⟨C, hc.trans (Finset.union_subset (hu.trans ha.1) (hv.trans hb.1)), hsize, ?_⟩
  intro p hp q hq hpq
  rcases Finset.mem_union.mp (hc hp) with a | a <;>
    rcases Finset.mem_union.mp (hc hq) with b | b
  · exact ha.2.2 p (hu a) q (hu b) hpq
  · exact cross p a q b
  · intro r hr hmem
    exact cross q b p a r hr ((openSegment_symm ℝ p q) ▸ hmem)
  · exact hb.2.2 p (hv a) q (hv b) hpq

private lemma projection (S : Finset P) :
    ∃ f : P →ₗ[ℝ] ℝ, Set.InjOn f (S : Set P) := by
  let slope (u : P × P) := (u.2 0 - u.1 0) / (u.1 1 - u.2 1)
  obtain ⟨c, hc⟩ := ((S ×ˢ S).image slope).exists_notMem
  refine ⟨(EuclideanSpace.proj 0).toLinearMap + c • (EuclideanSpace.proj 1).toLinearMap, ?_⟩
  intro x hx y hy he
  change x 0 + c * x 1 = y 0 + c * y 1 at he
  by_cases h : x 1 = y 1
  · rw [h] at he
    ext i
    fin_cases i
    · exact add_right_cancel he
    · exact h
  · exfalso
    apply hc
    refine Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, ?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith)

private lemma initial (m : ℕ) (S : Finset P) (f : P →ₗ[ℝ] ℝ)
    (hi : Set.InjOn f (S : Set P)) (hs : m ≤ S.card) :
    ∃ T ⊆ S, T.card = m ∧ ∀ x ∈ T, ∀ y ∈ S \ T, f x < f y := by
  induction m generalizing S with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx, hmin⟩ := S.exists_min_image f (Finset.card_pos.mp (by omega))
    obtain ⟨U, hu, hsize, hlt⟩ := ih (S.erase x)
      (hi.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
      (by rw [Finset.card_erase_of_mem hx]; omega)
    have hxu : x ∉ U := fun h => Finset.notMem_erase x S (hu h)
    refine ⟨insert x U, Finset.insert_subset hx (hu.trans (Finset.erase_subset _ _)),
      by rw [Finset.card_insert_of_notMem hxu, hsize], ?_⟩
    intro a ha b hb
    obtain ⟨hbs, hbn⟩ := Finset.mem_sdiff.mp hb
    have hbx : b ≠ x := fun e => hbn (Finset.mem_insert.mpr (.inl e))
    rcases Finset.mem_insert.mp ha with rfl | hau
    · exact lt_of_le_of_ne (hmin b hbs) (fun e => hbx (hi hbs hx e.symm))
    · exact hlt a hau b (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbx,hbs⟩,
        fun h => hbn (Finset.mem_insert.mpr (.inr h))⟩)

private lemma lift_clique {S T C : Finset P} {t : ℕ} (h : complete T t C)
    (hs : T ⊆ S) (hi : ∀ x ∈ S, x ∈ convexHull ℝ (T : Set P) → x ∈ T) :
    complete S t C := by
  refine ⟨h.1.trans hs, h.2.1, ?_⟩
  intro p hp q hq hpq r hr hmem
  exact h.2.2 p hp q hq hpq r (hi r hr
    (segment_subset_convexHull (s := (T : Set P)) (h.1 hp) (h.1 hq)
      (openSegment_subset_segment ℝ p q hmem))) hmem

private lemma restrict_short {S T : Finset P} {ℓ : ℕ} (h : short ℓ S) (ht : T ⊆ S) :
    short ℓ T := by
  rintro ⟨L, hl, he, hc⟩
  exact h ⟨L, hl.trans ht, he, hc⟩

/-- Each full block of m points contributes a clique. Strict separation
persists after convexification on both sides of every cut. -/
private lemma pack {ℓ m t : ℕ} (ht : 0 < t)
    (step : ∀ U : Finset P, m ≤ U.card → short ℓ U → ∃ C, complete U t C)
    (n : ℕ) (S : Finset P) (hs : short ℓ S) (hn : n*m ≤ S.card) :
    ∃ F : Finset (Finset P), F.card = n ∧ (∀ C ∈ F, complete S t C) ∧
      ∀ A ∈ F, ∀ B ∈ F, A ≠ B →
        Disjoint (convexHull ℝ (A : Set P)) (convexHull ℝ (B : Set P)) := by
  induction n generalizing S with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hn
    obtain ⟨f, hi⟩ := projection S
    obtain ⟨T, hT, hsize, hlt⟩ := initial m S f hi (by omega)
    let R := S \ T
    have hR : R ⊆ S := Finset.sdiff_subset
    have sep : ∀ x ∈ convexHull ℝ (T : Set P), ∀ y ∈ convexHull ℝ (R : Set P),
        f x < f y := by
      intro x hx y hy
      apply convexHull_min _ (convex_halfSpace_gt f.isLinear (f x)) hy
      intro b hb
      exact convexHull_min (fun a ha => hlt a ha b hb) (convex_halfSpace_lt f.isLinear (f b)) hx
    have left : ∀ x ∈ S, x ∈ convexHull ℝ (T : Set P) → x ∈ T := by
      intro x hx hx'
      by_contra he
      exact (lt_irrefl (f x)) (sep x hx' x
        (subset_convexHull ℝ (R : Set P) (Finset.mem_sdiff.mpr ⟨hx,he⟩)))
    have right : ∀ x ∈ S, x ∈ convexHull ℝ (R : Set P) → x ∈ R := by
      intro x hx hx'
      exact Finset.mem_sdiff.mpr ⟨hx, fun h =>
        (lt_irrefl (f x)) (sep x (subset_convexHull ℝ (T : Set P) h) x hx')⟩
    obtain ⟨C, hc⟩ := step T hsize.ge (restrict_short hs hT)
    have rem : n*m ≤ R.card := by
      dsimp only [R]
      rw [Finset.card_sdiff_of_subset hT, hsize]
      omega
    obtain ⟨F, hF, hf, hd⟩ := ih R (restrict_short hs hR) rem
    have hcf : C ∉ F := by
      intro hh
      obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < C.card by rw [hc.2.1]; exact ht)
      exact (Finset.mem_sdiff.mp ((hf C hh).1 ha)).2 (hc.1 ha)
    have disj (B : Finset P) (hb : B ∈ F) :
        Disjoint (convexHull ℝ (C : Set P)) (convexHull ℝ (B : Set P)) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact (lt_irrefl (f x)) (sep x (convexHull_mono (Finset.coe_subset.mpr hc.1) hx)
        x (convexHull_mono (Finset.coe_subset.mpr (hf B hb).1) hy))
    refine ⟨insert C F, by rw [Finset.card_insert_of_notMem hcf, hF], ?_, ?_⟩
    · intro B hb
      rcases Finset.mem_insert.mp hb with rfl | h
      · exact lift_clique hc hT left
      · exact lift_clique (hf B h) hR right
    · intro A ha B hb hne
      rcases Finset.mem_insert.mp ha with rfl | hA <;>
        rcases Finset.mem_insert.mp hb with rfl | hB
      · exact (hne rfl).elim
      · exact disj B hB
      · exact (disj A hA).symm
      · exact hd A hA B hB hne

private lemma threshold (h1 : H1) (h2 : H2) {ℓ : ℕ} (hl : 4 ≤ ℓ)
    (k : ℕ) (hk : 5 ≤ k) :
    ∃ m : ℕ, 0 < m ∧ ∀ S : Finset P, m ≤ S.card → short ℓ S → ∃ C, complete S k C := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨n, pent⟩ := h1 ℓ hl
    refine ⟨n+1, by omega, ?_⟩
    intro S hs hshort
    obtain ⟨C, hc, hsize, he, hempty⟩ := pent S (by omega) hshort
    refine ⟨C, hc, hsize, ?_⟩
    intro p hp q hq hpq r hr hmem
    have hrc := hempty r hr (segment_subset_convexHull (s := (C : Set P)) hp hq
      (openSegment_subset_segment ℝ p q hmem))
    have hpr : p ≠ r := by
      rintro rfl
      exact hpq (left_mem_openSegment_iff.mp hmem)
    have hqr : q ≠ r := by
      rintro rfl
      exact hpq (right_mem_openSegment_iff.mp hmem)
    apply he r hrc
    exact segment_subset_convexHull (s := (↑(C.erase r) : Set P))
      (Finset.mem_erase.mpr ⟨hpr,hp⟩) (Finset.mem_erase.mpr ⟨hqr,hq⟩)
      (openSegment_subset_segment ℝ p q hmem)
  | succ t ht ih =>
    obtain ⟨m, hm, step⟩ := ih
    obtain ⟨N, pair⟩ := h2 t ℓ m ht hl hm
    refine ⟨N+1, by omega, ?_⟩
    intro S hs hshort
    obtain ⟨F, hcard, hcl, hd⟩ := pack (by omega : 0 < t) step
      (S.card / m) S hshort (Nat.div_mul_le_self _ _)
    obtain ⟨A, B, ha, hb, hab, hfail⟩ :=
      pair S (by omega) hshort ⟨F, hcard.ge, hcl, hd⟩
    exact grow ha hb hab hfail

theorem main : H1 → H2 → OMA.R_wp_big_line_big_clique_conjecture_R1.H2 := by
  intro h1 h2 k ℓ hk hl
  obtain ⟨m, _, step⟩ := threshold h1 h2 hl k (by omega)
  refine ⟨m, ?_⟩
  intro S hs
  by_cases h : short ℓ S
  · exact Or.inr (step S hs h)
  · exact Or.inl (not_not.mp h)

end Proof
end OMA.R_wp_big_line_big_clique_conjecture_R1_H2_R1
