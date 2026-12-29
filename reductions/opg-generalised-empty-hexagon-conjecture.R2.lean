import OMAStatements.S_opg_generalised_empty_hexagon_conjecture

/-!
# Translation Normalization and Gerken–Nicolás (`ℓ = 3`) vs. Open (`ℓ ≥ 4`) Split for the Generalised Empty Hexagon Conjecture

Unconditionally proves that translations `x ↦ v + x` in `ℝ²` preserve both collinearity and
empty hexagons (`IsEmptyHexagon`), normalizing every nonempty finite planar point set `P` so that
`0 ∈ P`. Splits Wood's generalised empty hexagon conjecture into:
- `H1`: `ℓ = 3` (the Gerken–Nicolás Empty Hexagon Theorem for general-position point sets);
- `H2`: `4 ≤ ℓ` (the open generalised empty hexagon conjecture).
-/

open OMA.S_opg_generalised_empty_hexagon_conjecture

namespace OMA.R_opg_generalised_empty_hexagon_conjecture_R2

open Classical

private lemma collinear_translate {v : EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : Collinear ℝ s) :
    Collinear ℝ ((fun x => v + x) '' s) := by
  by_cases hne : s.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    rw [collinear_iff_of_mem hp₀] at hs
    obtain ⟨w, hw⟩ := hs
    have hp0' : v + p₀ ∈ (fun x => v + x) '' s := ⟨p₀, hp₀, rfl⟩
    rw [collinear_iff_of_mem hp0']
    refine ⟨w, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨r, hr⟩ := hw p hp
    refine ⟨r, ?_⟩
    simp only [vadd_eq_add] at hr ⊢
    rw [hr]
    abel
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]
    exact collinear_empty ℝ _

private lemma mem_convexHull_translate_iff (v : EuclideanSpace ℝ (Fin 2))
    (s : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    v + x ∈ convexHull ℝ ((fun y => v + y) '' s) ↔ x ∈ convexHull ℝ s := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) v
  have himg : (fun y => v + y) '' s = (e.toAffineMap : _ → _) '' s := rfl
  rw [himg, ← e.toAffineMap.image_convexHull s]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hEq : y = x := by
      change v + y = v + x at hyx
      exact add_left_cancel hyx
    exact hEq ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

private lemma isEmptyHexagon_translate (v : EuclideanSpace ℝ (Fin 2))
    {P S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hhex : IsEmptyHexagon (P.image (fun x => (-v) + x)) S) :
    IsEmptyHexagon P (S.image (fun x => v + x)) := by
  rcases hhex with ⟨hSP, hcard, hconv, hempty⟩
  have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin 2) => v + x) := add_right_injective v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
    rcases Finset.mem_image.mp (hSP hxS) with ⟨p, hpP, hpx⟩
    have hEq : v + x = p := by rw [← hpx]; abel
    rwa [hEq]
  · rw [Finset.card_image_of_injective _ hinj, hcard]
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
    have herase : ((S.image (fun z => v + z)).erase (v + x) : Set (EuclideanSpace ℝ (Fin 2))) =
        (fun z => v + z) '' ((S.erase x : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext z
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_image, Set.mem_image]
      constructor
      · rintro ⟨hzne, w, hwS, rfl⟩
        exact ⟨w, ⟨fun h => hzne (congrArg (v + ·) h), hwS⟩, rfl⟩
      · rintro ⟨w, ⟨hwne, hwS⟩, rfl⟩
        exact ⟨fun h => hwne (hinj h), w, hwS, rfl⟩
    rw [herase, mem_convexHull_translate_iff]
    exact hconv x hxS
  · intro p hpP hpnot
    have hp' : (-v) + p ∈ P.image (fun x => (-v) + x) := Finset.mem_image_of_mem _ hpP
    have hp'not : (-v) + p ∉ S := by
      intro hmem
      apply hpnot
      refine Finset.mem_image.mpr ⟨(-v) + p, hmem, ?_⟩
      abel
    have hnot := hempty ((-v) + p) hp' hp'not
    have hpeq : p = v + ((-v) + p) := by abel
    rw [hpeq, Finset.coe_image, mem_convexHull_translate_iff]
    exact hnot

/-- Gerken–Nicolás Empty Hexagon Theorem (`ℓ = 3`) for origin-containing planar point sets. -/
def H1 : Prop :=
  ∃ f : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), f ≤ P.card →
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ P →
    (∃ L ⊆ P, L.card = 3 ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      ∃ S, IsEmptyHexagon P S

/-- Wood's generalised empty hexagon conjecture (`4 ≤ ℓ`) for origin-containing planar point sets. -/
def H2 : Prop :=
  ∀ ℓ : ℕ, 4 ≤ ℓ → ∃ f : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), f ≤ P.card →
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ P →
    (∃ L ⊆ P, L.card = ℓ ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      ∃ S, IsEmptyHexagon P S

theorem main : H1 → H2 → type_of% @OMA.S_opg_generalised_empty_hexagon_conjecture.main := by
  intro h1 h2 ℓ hℓ
  have hnorm : ∃ f : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), f ≤ P.card →
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ P →
      (∃ L ⊆ P, L.card = ℓ ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) ∨
        ∃ S, IsEmptyHexagon P S := by
    by_cases h3 : ℓ = 3
    · subst h3; exact h1
    · exact h2 ℓ (by omega)
  obtain ⟨f, hf⟩ := hnorm
  refine ⟨max 1 f, fun P hPcard => ?_⟩
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀⟩ := hPne
  let P' : Finset (EuclideanSpace ℝ (Fin 2)) := P.image (fun x => (-p₀) + x)
  have hcardP' : P'.card = P.card := Finset.card_image_of_injective _ (add_right_injective (-p₀))
  have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P' :=
    Finset.mem_image.mpr ⟨p₀, hp₀, neg_add_cancel p₀⟩
  have hfP' : f ≤ P'.card := by rw [hcardP']; exact le_trans (le_max_right 1 f) hPcard
  rcases hf P' hfP' h0mem with ⟨L, hLP', hLcard, hLcol⟩ | ⟨S, hShex⟩
  · left
    let L' : Finset (EuclideanSpace ℝ (Fin 2)) := L.image (fun x => p₀ + x)
    refine ⟨L', ?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxL, rfl⟩
      rcases Finset.mem_image.mp (hLP' hxL) with ⟨p, hpP, hpx⟩
      have hEq : p₀ + x = p := by rw [← hpx]; abel
      rwa [hEq]
    · rw [Finset.card_image_of_injective _ (add_right_injective p₀), hLcard]
    · rw [Finset.coe_image]
      exact collinear_translate hLcol
  · right
    exact ⟨S.image (fun x => p₀ + x), isEmptyHexagon_translate p₀ hShex⟩

end OMA.R_opg_generalised_empty_hexagon_conjecture_R2
