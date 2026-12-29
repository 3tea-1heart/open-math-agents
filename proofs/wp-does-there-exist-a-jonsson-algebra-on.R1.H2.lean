import OMAReductions.R_wp_does_there_exist_a_jonsson_algebra_on_R1
import Mathlib

namespace OMA.P_wp_does_there_exist_a_jonsson_algebra_on_R1_H2

open Cardinal Ordinal

private def HasJonsson (κ : Cardinal.{0}) : Prop :=
  ∃ d : Finset κ.ord.ToType → κ.ord.ToType,
    ∀ B : Set κ.ord.ToType, Cardinal.mk B = κ →
      ∀ y : κ.ord.ToType, ∃ t : Finset κ.ord.ToType,
        (t : Set κ.ord.ToType) ⊆ B ∧ d t = y

private lemma hasJonsson_aleph0 : HasJonsson (aleph (0 : Ordinal.{0})) := by
  classical
  have h0 : aleph (0 : Ordinal.{0}) = ℵ₀ := Cardinal.aleph_zero
  let X := (aleph (0 : Ordinal.{0})).ord.ToType
  have hX : Cardinal.mk X = Cardinal.mk ℕ := by
    rw [mk_ord_toType, h0, Cardinal.mk_nat]
  obtain ⟨e⟩ := Cardinal.eq.mp hX
  refine ⟨fun t => e.symm t.card, ?_⟩
  intro B hB y
  have hinf : B.Infinite := by
    have hinf_type : Infinite B := Cardinal.infinite_iff.mpr (by rw [hB, h0])
    exact Set.infinite_coe_iff.mp hinf_type
  obtain ⟨t, htB, htcard⟩ := hinf.exists_subset_card_eq (e y)
  refine ⟨t, htB, ?_⟩
  simp [htcard]

private lemma mk_Iio_ord_lt {κ : Cardinal.{0}} (x : κ.ord.ToType) :
    Cardinal.mk (Set.Iio x) < κ := by
  have hX : Cardinal.mk κ.ord.ToType = κ := mk_ord_toType κ
  have hord : (Cardinal.mk κ.ord.ToType).ord = typeLT κ.ord.ToType :=
    (congrArg Cardinal.ord hX).trans (Ordinal.type_toType κ.ord).symm
  exact (Cardinal.mk_Iio_lt x hord).trans_le hX.le

private lemma mk_Iic_le_of_succ {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ)
    (x : (Order.succ κ).ord.ToType) :
    Cardinal.mk (Set.Iic x) ≤ κ := by
  have hκ' : ℵ₀ ≤ Order.succ κ := hκ.trans (Order.le_succ κ)
  have hsub : Set.Iic x ⊆ Set.Iio x ∪ {x} := by
    intro z hz
    rcases lt_or_eq_of_le (Set.mem_Iic.mp hz) with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr rfl
  have hlt1 : Cardinal.mk (Set.Iio x) < Order.succ κ := mk_Iio_ord_lt x
  have hlt2 : Cardinal.mk ({x} : Set (Order.succ κ).ord.ToType) < Order.succ κ := by
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans_le hκ'
  have hlt : Cardinal.mk (Set.Iic x) < Order.succ κ :=
    (Cardinal.mk_le_mk_of_subset hsub).trans_lt
      ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ' hlt1 hlt2))
  exact Order.lt_succ_iff.mp hlt

private lemma exists_strict_upper_bound_of_succ {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ)
    (C : Set (Order.succ κ).ord.ToType) (hC : Cardinal.mk C ≤ κ) :
    ∃ b : (Order.succ κ).ord.ToType, ∀ x ∈ C, x < b := by
  by_contra h
  simp only [not_exists, not_forall, not_lt] at h
  let X' := (Order.succ κ).ord.ToType
  have hcov : (Set.univ : Set X') ⊆ ⋃ x : C, Set.Iic x.1 := by
    intro y _
    obtain ⟨x, hxC, hyx⟩ := h y
    exact Set.mem_iUnion.mpr ⟨⟨x, hxC⟩, hyx⟩
  have h1 : Order.succ κ ≤ Cardinal.mk (⋃ x : C, Set.Iic x.1) := by
    calc Order.succ κ = Cardinal.mk X' := (mk_ord_toType (Order.succ κ)).symm
      _ = Cardinal.mk (Set.univ : Set X') := (Cardinal.mk_univ (α := X')).symm
      _ ≤ Cardinal.mk (⋃ x : C, Set.Iic x.1) := Cardinal.mk_le_mk_of_subset hcov
  have h2 : Cardinal.mk (⋃ x : C, Set.Iic x.1) ≤ Cardinal.sum (fun x : C => Cardinal.mk (Set.Iic x.1)) :=
    Cardinal.mk_iUnion_le_sum_mk
  have h3 : Cardinal.sum (fun x : C => Cardinal.mk (Set.Iic x.1)) ≤ Cardinal.mk C * κ := by
    calc Cardinal.sum (fun x : C => Cardinal.mk (Set.Iic x.1))
        ≤ Cardinal.sum (fun _ : C => κ) := Cardinal.sum_le_sum _ _ (fun x => mk_Iic_le_of_succ hκ x.1)
      _ = Cardinal.mk C * κ := by simp [Cardinal.sum_const]
  have h4 : Cardinal.mk C * κ ≤ κ := by
    calc Cardinal.mk C * κ ≤ κ * κ := by gcongr
      _ = κ := Cardinal.mul_eq_self hκ
  exact (Order.lt_succ κ).not_ge (h1.trans (h2.trans (h3.trans h4)))

private lemma exists_Iio_card_eq {κ : Cardinal.{0}} :
    ∃ b : (Order.succ κ).ord.ToType, Cardinal.mk (Set.Iio b) = κ := by
  have hlt : κ.ord < (Order.succ κ).ord := Cardinal.ord_lt_ord.mpr (Order.lt_succ κ)
  let f : Set.Iio κ.ord ≃o κ.ord.ToType := Ordinal.ToType.mk
  let g : Set.Iio (Order.succ κ).ord ≃o (Order.succ κ).ord.ToType := Ordinal.ToType.mk
  let b : (Order.succ κ).ord.ToType := g ⟨κ.ord, hlt⟩
  refine ⟨b, ?_⟩
  let e : κ.ord.ToType ≃ Set.Iio b :=
    { toFun := fun a =>
        let h1 : (f.symm a).1 < (Order.succ κ).ord := (Set.mem_Iio.mp (f.symm a).2).trans hlt
        ⟨g ⟨(f.symm a).1, Set.mem_Iio.mpr h1⟩,
          g.lt_iff_lt.mpr (show (⟨(f.symm a).1, Set.mem_Iio.mpr h1⟩ : Set.Iio (Order.succ κ).ord) < ⟨κ.ord, hlt⟩ from
            Set.mem_Iio.mp (f.symm a).2)⟩
      invFun := fun x =>
        f ⟨(g.symm x.1).1, by
          have hx : x.1 < g ⟨κ.ord, hlt⟩ := x.2
          have hx' : g.symm x.1 < ⟨κ.ord, hlt⟩ := by
            simpa using g.symm.lt_iff_lt.mpr hx
          exact Set.mem_Iio.mpr hx'⟩
      left_inv := fun a => by
        dsimp only
        have h1 : (g.symm (g ⟨(f.symm a).1, Set.mem_Iio.mpr ((Set.mem_Iio.mp (f.symm a).2).trans hlt)⟩)).1 = (f.symm a).1 :=
          congrArg Subtype.val (g.symm_apply_apply _)
        exact (congrArg f (Subtype.ext h1)).trans (f.apply_symm_apply a)
      right_inv := fun x => by
        apply Subtype.ext
        dsimp only
        rw [f.symm_apply_apply]
        exact g.apply_symm_apply x.1 }
  rw [← Cardinal.mk_congr e, mk_ord_toType κ]

private lemma hasJonsson_succ {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (h : HasJonsson κ) :
    HasJonsson (Order.succ κ) := by
  classical
  rcases h with ⟨f, hf⟩
  let X := κ.ord.ToType
  let X' := (Order.succ κ).ord.ToType
  have hXne : Nonempty X := Cardinal.nonempty_ord_toType (Cardinal.aleph0_pos.trans_le hκ).ne'
  have hX'ne : Nonempty X' :=
    Cardinal.nonempty_ord_toType (Cardinal.aleph0_pos.trans_le (hκ.trans (Order.le_succ κ))).ne'
  let evalAt (m : X') (s : Finset X') : X' :=
    if hm : Cardinal.mk (Set.Iio m) = κ then
      let e_m : Set.Iio m ≃ X :=
        Classical.choice (Cardinal.eq.mp (hm.trans (mk_ord_toType κ).symm))
      let s' : Finset X :=
        s.attach.image (fun x => if hx : x.1 < m then e_m ⟨x.1, hx⟩ else Classical.choice hXne)
      (e_m.symm (f s')).1
    else m
  let g (t : Finset X') : X' :=
    if ht : t.Nonempty then evalAt (t.max' ht) (t.erase (t.max' ht))
    else Classical.choice hX'ne
  refine ⟨g, ?_⟩
  intro B hB y
  have hleB : κ ≤ Cardinal.mk B := by
    rw [hB]
    exact Order.le_succ κ
  obtain ⟨C, hCB, hCcard⟩ := Cardinal.le_mk_iff_exists_subset.mp hleB
  obtain ⟨b₀, hb₀⟩ := exists_strict_upper_bound_of_succ hκ C hCcard.le
  obtain ⟨b₁, hb₁⟩ := exists_Iio_card_eq (κ := κ)
  let b : X' := max (max b₀ b₁) y
  have hnot_sub : ¬ (B ⊆ Set.Iic b) := by
    intro hsub
    have h1 : Order.succ κ ≤ κ := by
      calc Order.succ κ = Cardinal.mk B := hB.symm
        _ ≤ Cardinal.mk (Set.Iic b) := Cardinal.mk_le_mk_of_subset hsub
        _ ≤ κ := mk_Iic_le_of_succ hκ b
    exact (Order.lt_succ κ).not_ge h1
  obtain ⟨m, hmB, hmb⟩ := Set.not_subset.mp hnot_sub
  have hbm : b < m := not_le.mp hmb
  have hb₀m : b₀ < m := (le_max_left b₀ b₁).trans_lt ((le_max_left _ y).trans_lt hbm)
  have hb₁m : b₁ < m := (le_max_right b₀ b₁).trans_lt ((le_max_left _ y).trans_lt hbm)
  have hym : y < m := (le_max_right _ y).trans_lt hbm
  have hm_card : Cardinal.mk (Set.Iio m) = κ := by
    apply le_antisymm
    · exact Order.lt_succ_iff.mp (mk_Iio_ord_lt m)
    · exact hb₁.symm.trans_le (Cardinal.mk_le_mk_of_subset (fun z hz => hz.trans hb₁m))
  let e_m : Set.Iio m ≃ X :=
    Classical.choice (Cardinal.eq.mp (hm_card.trans (mk_ord_toType κ).symm))
  let S : Set (Set.Iio m) := {x : Set.Iio m | x.1 ∈ B}
  let A : Set X := e_m '' S
  have hAcard : Cardinal.mk A = κ := by
    rw [Cardinal.mk_image_eq e_m.injective]
    let eS : S ≃ (B ∩ Set.Iio m : Set X') :=
      { toFun := fun u => ⟨u.1.1, u.2, u.1.2⟩
        invFun := fun v => ⟨⟨v.1, v.2.2⟩, v.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Cardinal.mk_congr eS]
    apply le_antisymm
    · exact (Cardinal.mk_le_mk_of_subset Set.inter_subset_right).trans_eq hm_card
    · exact hCcard.symm.trans_le
        (Cardinal.mk_le_mk_of_subset (fun x hxC => ⟨hCB hxC, (hb₀ x hxC).trans hb₀m⟩))
  obtain ⟨s', hs'A, hfs'⟩ := hf A hAcard (e_m ⟨y, hym⟩)
  let s : Finset X' := s'.image (fun x => (e_m.symm x).1)
  have hs_lt : ∀ a ∈ s, a < m := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact (e_m.symm x).2
  have hs_B : ∀ a ∈ s, a ∈ B := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨u, huB, rfl⟩ := hs'A hx
    rw [e_m.symm_apply_apply]
    exact huB
  let t : Finset X' := insert m s
  have htB : (t : Set X') ⊆ B := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact hmB
    · exact hs_B a has
  have htne : t.Nonempty := Finset.insert_nonempty m s
  have hmax : t.max' htne = m := by
    apply le_antisymm
    · refine Finset.max'_le t htne m ?_
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | has
      · exact le_rfl
      · exact (hs_lt a has).le
    · exact Finset.le_max' t m (Finset.mem_insert_self m s)
  have hm_not_s : m ∉ s := fun hms => (lt_irrefl m) (hs_lt m hms)
  have herase : t.erase m = s := Finset.erase_insert hm_not_s
  have himg : s.attach.image
      (fun x => if hx : x.1 < m then e_m ⟨x.1, hx⟩ else Classical.choice hXne) = s' := by
    ext x
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, has, rfl⟩
      have ha : a < m := hs_lt a has
      rw [dif_pos ha]
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp has
      have heq : (⟨(e_m.symm x₀).1, ha⟩ : Set.Iio m) = e_m.symm x₀ := Subtype.ext rfl
      rw [heq, e_m.apply_symm_apply]
      exact hx₀
    · intro hx
      refine ⟨(e_m.symm x).1, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
      have ha : (e_m.symm x).1 < m := (e_m.symm x).2
      rw [dif_pos ha]
      have heq : (⟨(e_m.symm x).1, ha⟩ : Set.Iio m) = e_m.symm x := Subtype.ext rfl
      rw [heq, e_m.apply_symm_apply]
  refine ⟨t, htB, ?_⟩
  dsimp only [g]
  rw [dif_pos htne, hmax, herase]
  dsimp only [evalAt]
  rw [dif_pos hm_card]
  change (e_m.symm (f (s.attach.image
    (fun x => if hx : x.1 < m then e_m ⟨x.1, hx⟩ else Classical.choice hXne)))).1 = y
  rw [himg, hfs']
  simp

private lemma hasJonsson_aleph_nat (k : ℕ) : HasJonsson (aleph (k : Ordinal.{0})) := by
  induction k with
  | zero =>
    simpa using hasJonsson_aleph0
  | succ k ih =>
    have hsucc : aleph ((k + 1 : ℕ) : Ordinal.{0}) = Order.succ (aleph (k : Ordinal.{0})) := by
      rw [Nat.cast_succ, ← Cardinal.succ_aleph]
    rw [hsucc]
    exact hasJonsson_succ (Cardinal.aleph0_le_aleph _) ih

end OMA.P_wp_does_there_exist_a_jonsson_algebra_on_R1_H2

theorem OMA.solution : OMA.R_wp_does_there_exist_a_jonsson_algebra_on_R1.H2 :=
  fun n => OMA.P_wp_does_there_exist_a_jonsson_algebra_on_R1_H2.hasJonsson_aleph_nat (n + 2)
