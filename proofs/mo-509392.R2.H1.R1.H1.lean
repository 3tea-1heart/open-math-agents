import OMAReductions.R_mo_509392_R2_H1_R1

-- Step mo-509392.R2.H1.R1.H1: hypothesis H1 of reduction mo-509392.R2.H1.R1
-- Credit: @ebastos

namespace OMA.P_mo_509392_R2_H1_R1_H1

open OMA.S_mo_509392 Finset

private def cellToZ (p : Cell) : ℤ × ℤ := ((p.1 : ℤ), (p.2 : ℤ))

private lemma cellToZ_injective : Function.Injective cellToZ := by
  intro p q h
  simp only [cellToZ, Prod.mk.injEq, Int.ofNat_inj] at h
  exact Prod.ext h.1 h.2

private lemma adjacent_symm {p q : Cell} (h : adjacent p q) : adjacent q p := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

private def stepS (S : Finset Cell) (a b : Cell) : Prop :=
  a ∈ S ∧ b ∈ S ∧ adjacent a b

private lemma stepS_symm {S : Finset Cell} {a b : Cell} (h : stepS S a b) : stepS S b a :=
  ⟨h.2.1, h.1, adjacent_symm h.2.2⟩

private def reach (S : Finset Cell) (a b : Cell) : Prop :=
  Relation.ReflTransGen (stepS S) a b

private lemma reach_symm {S : Finset Cell} {a b : Cell} (h : reach S a b) : reach S b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (stepS_symm hab) ih

private noncomputable def comp (S : Finset Cell) (x : Cell) : Finset Cell :=
  @Finset.filter Cell (fun y => reach S x y) (fun _ => Classical.propDecidable _) S

private lemma mem_comp {S : Finset Cell} {x y : Cell} :
    y ∈ comp S x ↔ y ∈ S ∧ reach S x y := by
  simp [comp]

private lemma comp_subset {S : Finset Cell} (x : Cell) : comp S x ⊆ S := by
  intro y hy
  exact (mem_comp.mp hy).1

private lemma self_mem_comp {S : Finset Cell} {x : Cell} (hx : x ∈ S) : x ∈ comp S x :=
  mem_comp.mpr ⟨hx, Relation.ReflTransGen.refl⟩

private lemma comp_eq_of_mem {S : Finset Cell} {x y : Cell} (hy : y ∈ comp S x) :
    comp S y = comp S x := by
  have hxy : reach S x y := (mem_comp.mp hy).2
  ext z
  simp only [mem_comp]
  constructor
  · rintro ⟨hz, hyz⟩
    exact ⟨hz, hxy.trans hyz⟩
  · rintro ⟨hz, hxz⟩
    exact ⟨hz, (reach_symm hxy).trans hxz⟩

private lemma comp_disjoint {S : Finset Cell} {C₁ C₂ : Finset Cell}
    (h1 : C₁ ∈ S.image (comp S)) (h2 : C₂ ∈ S.image (comp S)) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨y, _, rfl⟩
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  apply hne
  rw [← comp_eq_of_mem hz1, comp_eq_of_mem hz2]

private lemma comp_connected {S : Finset Cell} {x a b : Cell}
    (ha : a ∈ comp S x) (hb : b ∈ comp S x) :
    Relation.ReflTransGen (stepS (comp S x)) a b := by
  have hax : reach S x a := (mem_comp.mp ha).2
  have hbx : reach S x b := (mem_comp.mp hb).2
  have hab : reach S a b := (reach_symm hax).trans hbx
  suffices ∀ {u v : Cell}, reach S u v → u ∈ comp S x →
      Relation.ReflTransGen (stepS (comp S x)) u v from this hab ha
  intro u v huv hu
  induction huv with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d huc hcd ih =>
    have hc : c ∈ comp S x := mem_comp.mpr ⟨hcd.1, (mem_comp.mp hu).2.trans huc⟩
    have hd : d ∈ comp S x := mem_comp.mpr ⟨hcd.2.1, (mem_comp.mp hc).2.tail hcd⟩
    exact ih.tail ⟨hc, hd, hcd.2.2⟩

private lemma biUnion_comp (S : Finset Cell) :
    (S.image (comp S)).biUnion id = S := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
  constructor
  · rintro ⟨_, ⟨x, _, rfl⟩, hy⟩
    exact comp_subset x hy
  · intro hy
    exact ⟨comp S y, ⟨y, hy, rfl⟩, self_mem_comp hy⟩

private lemma card_filter_dir_sum (S : Finset Cell) (f : ℤ × ℤ → ℤ × ℤ)
    (hf : ∀ p q : Cell, f (cellToZ p) = cellToZ q → adjacent p q) :
    ∑ C ∈ S.image (comp S),
      ((C.image cellToZ).filter (fun z => f z ∉ C.image cellToZ)).card =
    ((S.image cellToZ).filter (fun z => f z ∉ S.image cellToZ)).card := by
  let F := S.image (comp S)
  have hfilt_eq : ∀ C ∈ F,
      (C.image cellToZ).filter (fun z => f z ∉ C.image cellToZ) =
      (C.image cellToZ).filter (fun z => f z ∉ S.image cellToZ) := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hz, hnot⟩
      refine ⟨hz, fun hS => hnot ?_⟩
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hS with ⟨q, hqS, hfq⟩
      have hadj : adjacent p q := hf p q hfq.symm
      have hp' := mem_comp.mp hp
      have hqC : q ∈ comp S x := mem_comp.mpr ⟨hqS, hp'.2.tail ⟨hp'.1, hqS, hadj⟩⟩
      rw [← hfq]
      exact Finset.mem_image_of_mem cellToZ hqC
    · rintro ⟨hz, hnot⟩
      refine ⟨hz, fun hC' => hnot ?_⟩
      rcases Finset.mem_image.mp hC' with ⟨q, hq, hfq⟩
      exact Finset.mem_image.mpr ⟨q, comp_subset x hq, hfq⟩
  have hsum_eq :
      ∑ C ∈ F, ((C.image cellToZ).filter (fun z => f z ∉ C.image cellToZ)).card =
      ∑ C ∈ F, ((C.image cellToZ).filter (fun z => f z ∉ S.image cellToZ)).card :=
    Finset.sum_congr rfl fun C hC => congrArg Finset.card (hfilt_eq C hC)
  rw [hsum_eq, ← Finset.card_biUnion]
  · congr 1
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨C, hC, ⟨p, hp, rfl⟩, hnot⟩
      rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
      exact ⟨⟨p, comp_subset x hp, rfl⟩, hnot⟩
    · rintro ⟨⟨p, hp, rfl⟩, hnot⟩
      exact ⟨comp S p, Finset.mem_image_of_mem (comp S) hp,
        ⟨p, self_mem_comp hp, rfl⟩, hnot⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := (Finset.mem_filter.mp hz1).1
    have h2 := (Finset.mem_filter.mp hz2).1
    rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨q, hq, hqp⟩
    have hpeq : p = q := cellToZ_injective hqp.symm
    subst hpeq
    exact Finset.disjoint_left.mp (comp_disjoint hC₁ hC₂ hne) hp hq

private lemma card_le_perim_sq (C : Finset Cell) :
    let X := C.image (fun p : Cell => ((p.1 : ℤ), (p.2 : ℤ)))
    let P :=
      (X.filter fun p => (p.1 - 1, p.2) ∉ X).card +
      (X.filter fun p => (p.1 + 1, p.2) ∉ X).card +
      ((X.filter fun p => (p.1, p.2 - 1) ∉ X).card +
       (X.filter fun p => (p.1, p.2 + 1) ∉ X).card)
    C.card ≤ P ^ 2 := by
  dsimp only
  let X := C.image cellToZ
  have hXC : X.card = C.card := Finset.card_image_of_injective C cellToZ_injective
  have hsub_prod : X ⊆ (X.image Prod.fst) ×ˢ (X.image Prod.snd) := by
    intro z hz
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hz,
      Finset.mem_image_of_mem Prod.snd hz⟩
  have hprod_le : X.card ≤ (X.image Prod.fst).card * (X.image Prod.snd).card := by
    calc X.card ≤ ((X.image Prod.fst) ×ˢ (X.image Prod.snd)).card := Finset.card_le_card hsub_prod
      _ = (X.image Prod.fst).card * (X.image Prod.snd).card := Finset.card_product _ _
  have hfst_le : (X.image Prod.fst).card ≤ (X.filter fun p => (p.1, p.2 + 1) ∉ X).card := by
    have hsub : X.image Prod.fst ⊆ (X.filter fun p => (p.1, p.2 + 1) ∉ X).image Prod.fst := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨z, hz, rfl⟩
      let Y := (X.filter fun p => p.1 = z.1).image Prod.snd
      have hYne : Y.Nonempty := ⟨z.2, Finset.mem_image_of_mem Prod.snd
        (Finset.mem_filter.mpr ⟨hz, rfl⟩)⟩
      let b := Y.max' hYne
      have hbY : b ∈ Y := Finset.max'_mem Y hYne
      rcases Finset.mem_image.mp hbY with ⟨w, hw, hwb⟩
      have hw' := Finset.mem_filter.mp hw
      have hw_eq : w = (z.1, b) := Prod.ext hw'.2 hwb
      have habX : (z.1, b) ∈ X := hw_eq ▸ hw'.1
      have hab1 : (z.1, b + 1) ∉ X := by
        intro hmem
        have hb1Y : b + 1 ∈ Y := Finset.mem_image.mpr
          ⟨(z.1, b + 1), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
        have hle := Finset.le_max' Y (b + 1) hb1Y
        omega
      exact Finset.mem_image.mpr ⟨(z.1, b), Finset.mem_filter.mpr ⟨habX, hab1⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hsnd_le : (X.image Prod.snd).card ≤ (X.filter fun p => (p.1 + 1, p.2) ∉ X).card := by
    have hsub : X.image Prod.snd ⊆ (X.filter fun p => (p.1 + 1, p.2) ∉ X).image Prod.snd := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨z, hz, rfl⟩
      let Y := (X.filter fun p => p.2 = z.2).image Prod.fst
      have hYne : Y.Nonempty := ⟨z.1, Finset.mem_image_of_mem Prod.fst
        (Finset.mem_filter.mpr ⟨hz, rfl⟩)⟩
      let a := Y.max' hYne
      have haY : a ∈ Y := Finset.max'_mem Y hYne
      rcases Finset.mem_image.mp haY with ⟨w, hw, hwa⟩
      have hw' := Finset.mem_filter.mp hw
      have hw_eq : w = (a, z.2) := Prod.ext hwa hw'.2
      have habX : (a, z.2) ∈ X := hw_eq ▸ hw'.1
      have hab1 : (a + 1, z.2) ∉ X := by
        intro hmem
        have ha1Y : a + 1 ∈ Y := Finset.mem_image.mpr
          ⟨(a + 1, z.2), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
        have hle := Finset.le_max' Y (a + 1) ha1Y
        omega
      exact Finset.mem_image.mpr ⟨(a, z.2), Finset.mem_filter.mpr ⟨habX, hab1⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  let P :=
    (X.filter fun p => (p.1 - 1, p.2) ∉ X).card +
    (X.filter fun p => (p.1 + 1, p.2) ∉ X).card +
    ((X.filter fun p => (p.1, p.2 - 1) ∉ X).card +
     (X.filter fun p => (p.1, p.2 + 1) ∉ X).card)
  have h1 : (X.image Prod.fst).card ≤ P := by omega
  have h2 : (X.image Prod.snd).card ≤ P := by omega
  calc C.card = X.card := hXC.symm
    _ ≤ (X.image Prod.fst).card * (X.image Prod.snd).card := hprod_le
    _ ≤ P * P := Nat.mul_le_mul h1 h2
    _ = P ^ 2 := (sq P).symm

end OMA.P_mo_509392_R2_H1_R1_H1

open OMA.S_mo_509392 OMA.P_mo_509392_R2_H1_R1_H1 Finset in
theorem OMA.solution : OMA.R_mo_509392_R2_H1_R1.H1 := by
  unfold OMA.R_mo_509392_R2_H1_R1.H1
  dsimp only
  intro n m hm S hSne hS
  let F := S.image (comp S)
  refine ⟨F, hSne.image (comp S), ?_, ?_, ?_⟩
  · have hcard : (F.biUnion id).card = ∑ C ∈ F, C.card :=
      Finset.card_biUnion (fun C₁ h1 C₂ h2 hne => comp_disjoint h1 h2 hne)
    rw [biUnion_comp S] at hcard
    exact hcard.symm
  · have hL := card_filter_dir_sum S (fun z => (z.1 - 1, z.2)) (by
      intro p q h; simp only [cellToZ, Prod.mk.injEq] at h; exact Or.inr ⟨by omega, Or.inr (by omega)⟩)
    have hR := card_filter_dir_sum S (fun z => (z.1 + 1, z.2)) (by
      intro p q h; simp only [cellToZ, Prod.mk.injEq] at h; exact Or.inr ⟨by omega, Or.inl (by omega)⟩)
    have hD := card_filter_dir_sum S (fun z => (z.1, z.2 - 1)) (by
      intro p q h; simp only [cellToZ, Prod.mk.injEq] at h; exact Or.inl ⟨by omega, Or.inr (by omega)⟩)
    have hU := card_filter_dir_sum S (fun z => (z.1, z.2 + 1)) (by
      intro p q h; simp only [cellToZ, Prod.mk.injEq] at h; exact Or.inl ⟨by omega, Or.inl (by omega)⟩)
    simp only [Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hL hR) (congrArg₂ (· + ·) hD hU)
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨x, hxS, rfl⟩
    refine ⟨comp_subset x, ⟨⟨x, self_mem_comp hxS⟩, ?_, ?_⟩, card_le_perim_sq (comp S x)⟩
    · intro p hp
      have hpS : p ∈ S := comp_subset x hp
      obtain ⟨hon, hne, hmS⟩ := hS p hpS
      refine ⟨hon, hne, ?_⟩
      have hadj : adjacent p (m p) := by
        rcases (hm p hon).2.2 with heq | hadj
        · exact absurd heq hne
        · exact hadj
      exact mem_comp.mpr ⟨hmS, (mem_comp.mp hp).2.tail ⟨hpS, hmS, hadj⟩⟩
    · intro a ha b hb
      exact comp_connected ha hb
