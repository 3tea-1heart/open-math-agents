import OMAReductions.R_mo_479178_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_479178_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.R_mo_479178_R1_H2_R1_H2_R1_H2_R1

private def Conditions (G : Type) [Group G] [Fintype G] (x : G) : Prop :=
  10 < Fintype.card G ∧ (OMA.S_mo_479178.nonRealClasses G).ncard = 2 ∧
  orderOf x = 4 ∧ ¬ IsConj x x⁻¹ ∧ Abelianization.of x = 1 ∧
  x ^ 2 ∉ Subgroup.center G ∧ Even ({y : G | IsConj y x} : Set G).ncard

private def Counts (G : Type) [Group G] (x : G) : Prop :=
  ({g : G | IsConj (g * x * g⁻¹ * x) x} : Set G).ncard =
  ({g : G | IsConj (g * x * g⁻¹ * x) x⁻¹} : Set G).ncard

private def HasOddNormal (G : Type) [Group G] : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Odd (Nat.card N)


private lemma invConj {G : Type} [Group G] {a b : G} (h : IsConj a b) :
    IsConj a⁻¹ b⁻¹ := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨g, by simpa only [conj_inv] using congrArg Inv.inv hg⟩

private lemma nonreal_of_conj {G : Type} [Group G] {a b : G}
    (h : IsConj a b) (hb : ¬ IsConj b b⁻¹) : ¬ IsConj a a⁻¹ := by
  intro ha
  exact hb (h.symm.trans (ha.trans (invConj h)))

private lemma conjugate_of_same_image {G : Type} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] (hodd : Odd (Nat.card N))
    {x y : G} (hx : x ^ 4 = 1) (hy : y ^ 4 = 1)
    (hxy : QuotientGroup.mk' N x = QuotientGroup.mk' N y) : IsConj x y := by
  classical
  let q := QuotientGroup.mk' N
  change q x = q y at hxy
  let σ : Equiv.Perm N :=
    { toFun := fun a => ⟨y * (a : G) * x⁻¹, (QuotientGroup.eq_one_iff _).mp (by
        change q (y * (a : G) * x⁻¹) = 1
        have ha : q a = 1 := (QuotientGroup.eq_one_iff _).mpr a.property
        simp [map_mul, ha, map_inv, hxy])⟩
      invFun := fun a => ⟨y⁻¹ * (a : G) * x, (QuotientGroup.eq_one_iff _).mp (by
        change q (y⁻¹ * (a : G) * x) = 1
        have ha : q a = 1 := (QuotientGroup.eq_one_iff _).mpr a.property
        simp [map_mul, ha, map_inv, hxy])⟩
      left_inv := by intro a; apply Subtype.ext; dsimp; group
      right_inv := by intro a; apply Subtype.ext; dsimp; group }
  have hpow (n : ℕ) (a : N) : (((σ ^ n) a : N) : G) = y ^ n * (a : G) * (x ^ n)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      change y * ((σ ^ n) a : G) * x⁻¹ = y ^ (n + 1) * (a : G) * (x ^ (n + 1))⁻¹
      rw [ih, pow_succ', pow_succ', mul_inv_rev]
      group
  have hσ : σ ^ 2 ^ 2 = 1 := by
    ext a
    change (((σ ^ 4) a : N) : G) = (a : G)
    rw [hpow, hx, hy]
    simp
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype N := Fintype.ofFinite N
  have hn : ¬ 2 ∣ Fintype.card N := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.not_even_iff_odd.mpr hodd ∘ (even_iff_two_dvd.mpr)
  obtain ⟨a, ha⟩ := Equiv.Perm.exists_fixed_point_of_prime hn hσ
  have hfix : y * (a : G) * x⁻¹ = a := congrArg Subtype.val ha
  exact isConj_iff.mpr ⟨a, by
    calc
      (a : G) * x * (a : G)⁻¹ = (y * (a : G) * x⁻¹) * x * (a : G)⁻¹ := by rw [hfix]
      _ = y := by group⟩

private lemma ncard_preimage_quotient {G : Type} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] (S : Set (G ⧸ N)) :
    ((QuotientGroup.mk' N) ⁻¹' S).ncard = S.ncard * Nat.card N := by
  classical
  let q := QuotientGroup.mk' N
  let r : G ⧸ N → G := fun b => (QuotientGroup.mk'_surjective N b).choose
  have hr (b : G ⧸ N) : q (r b) = b := (QuotientGroup.mk'_surjective N b).choose_spec
  let e : (q ⁻¹' S : Set G) ≃ S × N :=
    { toFun := fun g => (⟨q g, g.property⟩, ⟨(r (q g))⁻¹ * g,
        (QuotientGroup.eq_one_iff _).mp (by
          change q ((r (q g))⁻¹ * g) = 1
          simp [hr])⟩)
      invFun := fun a => ⟨r a.1 * a.2, by
        change q (r a.1 * a.2) ∈ S
        have ha : q a.2 = 1 := (QuotientGroup.eq_one_iff _).mpr a.2.property
        simpa [map_mul, hr, ha] using a.1.property⟩
      left_inv := by
        intro g
        apply Subtype.ext
        change r (q g) * ((r (q g))⁻¹ * g) = (g : G)
        group
      right_inv := by
        intro a
        have ha : q a.2 = 1 := (QuotientGroup.eq_one_iff _).mpr a.2.property
        have hqa : q (r a.1 * a.2) = a.1 := by simp [map_mul, hr, ha]
        apply Prod.ext <;> apply Subtype.ext
        · exact hqa
        · change (r (q (r a.1 * a.2)))⁻¹ * (r a.1 * a.2) = (a.2 : G)
          rw [hqa]
          group }
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)


private lemma nonReal_eq_pair {G : Type} [Group G] {x : G}
    (hc : (OMA.S_mo_479178.nonRealClasses G).ncard = 2)
    (hx : ¬ IsConj x x⁻¹) :
    OMA.S_mo_479178.nonRealClasses G =
      ({ConjClasses.mk x, ConjClasses.mk x⁻¹} : Set (ConjClasses G)) := by
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro c h
    rcases (show c = ConjClasses.mk x ∨ c = ConjClasses.mk x⁻¹ by simpa using h) with rfl | rfl
    · exact ⟨x, rfl, hx⟩
    · exact ⟨x⁻¹, rfl, by simpa using (fun h : IsConj x⁻¹ x => hx h.symm)⟩
  · rw [hc, Set.ncard_pair (fun h => hx (ConjClasses.mk_eq_mk_iff_isConj.mp h))]
  · exact Set.finite_of_ncard_ne_zero (by rw [hc]; decide)

private lemma image_nonReal_eq_pair {G Q : Type} [Group G] [Group Q]
    (q : G →* Q) (hq : Function.Surjective q) {x : G}
    (hclasses : (OMA.S_mo_479178.nonRealClasses G).ncard = 2)
    (hx : ¬ IsConj x x⁻¹) (hqx : ¬ IsConj (q x) (q x)⁻¹) :
    (OMA.S_mo_479178.nonRealClasses Q).ncard = 2 := by
  have hqclasses : OMA.S_mo_479178.nonRealClasses Q =
      ({ConjClasses.mk (q x), ConjClasses.mk (q x)⁻¹} : Set (ConjClasses Q)) := by
    ext c
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨b, rfl, hb⟩
      obtain ⟨a, rfl⟩ := hq b
      have ha : ¬ IsConj a a⁻¹ := fun h => hb (by simpa using q.map_isConj h)
      have hm : ConjClasses.mk a ∈ OMA.S_mo_479178.nonRealClasses G := ⟨a, rfl, ha⟩
      rw [nonReal_eq_pair hclasses hx] at hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with hm | hm
      · exact Or.inl (ConjClasses.mk_eq_mk_iff_isConj.mpr
          (q.map_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp hm)))
      · exact Or.inr (ConjClasses.mk_eq_mk_iff_isConj.mpr
          (by simpa using q.map_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp hm)))
    · rintro (rfl | rfl)
      · exact ⟨q x, rfl, hqx⟩
      · exact ⟨(q x)⁻¹, rfl, by simpa using (fun h : IsConj (q x)⁻¹ (q x) => hqx h.symm)⟩
  rw [hqclasses, Set.ncard_pair (fun h => hqx (ConjClasses.mk_eq_mk_iff_isConj.mp h))]

private lemma conjugacy_preimage {G Q : Type} [Group G] [Group Q]
    (q : G →* Q) {x y : G}
    (hclasses : (OMA.S_mo_479178.nonRealClasses G).ncard = 2)
    (hx : ¬ IsConj x x⁻¹) (hqx : ¬ IsConj (q x) (q x)⁻¹) :
    IsConj (q y) (q x) ↔ IsConj y x := by
  constructor
  · intro hy
    have hn : ¬ IsConj y y⁻¹ := fun h =>
      nonreal_of_conj hy hqx (by simpa using q.map_isConj h)
    have hm : ConjClasses.mk y ∈ OMA.S_mo_479178.nonRealClasses G := ⟨y, rfl, hn⟩
    rw [nonReal_eq_pair hclasses hx] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with hm | hm
    · exact ConjClasses.mk_eq_mk_iff_isConj.mp hm
    · exact (hqx (hy.symm.trans
        (by simpa using q.map_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp hm)))).elim
  · exact q.map_isConj

private lemma central_square_counts {G : Type} [Group G] {x : G}
    (h4 : x ^ 4 = 1) (hx : ¬ IsConj x x⁻¹) (hc : x ^ 2 ∈ Subgroup.center G) :
    Counts G x := by
  have hreal (g : G) : IsConj (g * x * g⁻¹ * x) (g * x * g⁻¹ * x)⁻¹ := by
    have hi : x⁻¹ = x * x ^ 2 := by
      apply mul_left_cancel (a := x)
      rw [mul_inv_cancel, ← mul_assoc, ← pow_two, ← pow_add]
      exact h4.symm
    have hcancel : x ^ 2 * x ^ 2 = 1 := by rw [← pow_add]; exact h4
    have hl (a : G) : x ^ 2 * a = a * x ^ 2 :=
      (Subgroup.mem_center_iff.mp hc a).symm
    have hinv : (g * x * g⁻¹ * x)⁻¹ = x * (g * x * g⁻¹) := by
      rw [mul_inv_rev, conj_inv]
      conv_lhs => rw [hi]
      calc
        x * x ^ 2 * (g * (x * x ^ 2) * g⁻¹) =
            x * (x ^ 2 * g) * x * (x ^ 2 * g⁻¹) := by group
        _ = x * (g * x ^ 2) * x * (g⁻¹ * x ^ 2) := by rw [hl g, hl g⁻¹]
        _ = x * g * (x ^ 2 * x) * g⁻¹ * x ^ 2 := by group
        _ = x * g * (x * x ^ 2) * g⁻¹ * x ^ 2 := by rw [hl x]
        _ = x * g * x * (x ^ 2 * g⁻¹) * x ^ 2 := by group
        _ = x * g * x * (g⁻¹ * x ^ 2) * x ^ 2 := by rw [hl g⁻¹]
        _ = x * (g * x * g⁻¹) * (x ^ 2 * x ^ 2) := by group
        _ = x * (g * x * g⁻¹) := by rw [hcancel, mul_one]
    exact isConj_iff.mpr ⟨x, by rw [hinv]; group⟩
  have hs : {g : G | IsConj (g * x * g⁻¹ * x) x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun g h => nonreal_of_conj h hx (hreal g))
  have ht : {g : G | IsConj (g * x * g⁻¹ * x) x⁻¹} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro g h
    exact nonreal_of_conj h (by simpa using (fun h : IsConj x⁻¹ x => hx h.symm)) (hreal g)
  rw [Counts, hs, ht]

private lemma small_square_central {G : Type} [Group G] [Fintype G] {x : G}
    (hsize : Fintype.card G ≤ 10) (hx : orderOf x = 4) : x ^ 2 ∈ Subgroup.center G := by
  classical
  let S := Subgroup.zpowers x
  have hs : Nat.card S = 4 := by simpa [S, Nat.card_eq_fintype_card, Fintype.card_zpowers] using hx
  have hi := S.index_mul_card
  rw [hs, Nat.card_eq_fintype_card] at hi
  have hsn : S.Normal := by
    have hor : S.index = 1 ∨ S.index = 2 := by
      have := S.index_ne_zero_of_finite
      omega
    rcases hor with h | h
    · rw [Subgroup.index_eq_one.mp h]
      infer_instance
    · exact Subgroup.normal_of_index_eq_two h
  apply Subgroup.mem_center_iff.mpr
  intro g
  have hg : g * x * g⁻¹ ∈ Subgroup.zpowers x :=
    hsn.conj_mem x (Subgroup.mem_zpowers x) g
  obtain ⟨i, hi, he⟩ := (Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hg))
  rw [Finset.mem_range] at hi
  rw [hx] at hi
  have hc : g * x ^ 2 * g⁻¹ = (g * x * g⁻¹) ^ 2 := by simp only [pow_two]; group
  have h4 : x ^ 4 = 1 := hx ▸ pow_orderOf_eq_one x
  have hsquare : x ^ 2 ≠ 1 := fun h => by
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hx] at hd
    omega
  have ht : (g * x * g⁻¹) ^ 2 ≠ 1 := by
    rw [← hc]
    intro h
    apply hsquare
    calc
      x ^ 2 = g⁻¹ * (g * x ^ 2 * g⁻¹) * g := by group
      _ = 1 := by simp [h]
  have hmain : (g * x * g⁻¹) ^ 2 = x ^ 2 := by
    interval_cases i
    · exact (ht (by rw [← he]; simp)).elim
    · rw [← he, pow_one]
    · exact (ht (by rw [← he, ← pow_mul]; exact h4)).elim
    · rw [← he, ← pow_mul]
      change x ^ (4 + 2) = x ^ 2
      rw [pow_add, h4, one_mul]
  calc
    g * x ^ 2 = (g * x ^ 2 * g⁻¹) * g := by group
    _ = x ^ 2 * g := by rw [hc, hmain]

private lemma lift_counts {G : Type} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] (hodd : Odd (Nat.card N))
    (hN : N ≠ ⊥) {x : G} (hx : Conditions G x)
    (ih : ∀ (Q : Type) [Group Q] [Fintype Q], Fintype.card Q < Fintype.card G →
      ∀ y : Q, Conditions Q y → Counts Q y) : Counts G x := by
  classical
  obtain ⟨_, hc, h4, hnr, hab, _, heven⟩ := hx
  let Q := G ⧸ N
  let q : G →* Q := QuotientGroup.mk' N
  letI : Fintype Q := Fintype.ofFinite Q
  have hqsur : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hx4 : x ^ 4 = 1 := h4 ▸ pow_orderOf_eq_one x
  have hq4 : (q x) ^ 4 = 1 := by rw [← map_pow, hx4, map_one]
  have hqnr : ¬ IsConj (q x) (q x)⁻¹ := by
    intro h
    obtain ⟨b, hb⟩ := isConj_iff.mp h
    obtain ⟨g, rfl⟩ := hqsur b
    let y := g * x * g⁻¹
    have hy : y ^ 4 = 1 := by
      have h := (isConj_iff.mpr ⟨g, rfl⟩ : IsConj x y).pow 4
      rw [hx4] at h
      exact isConj_one_right.mp h
    have hxy : q y = q x⁻¹ := by simpa [y] using hb
    have hi4 : (x⁻¹) ^ 4 = 1 := by rw [inv_pow, hx4, inv_one]
    exact hnr ((isConj_iff.mpr ⟨g, rfl⟩ : IsConj x y).trans
      (conjugate_of_same_image N hodd hy hi4 hxy))
  have hqorder : orderOf (q x) = 4 := by
    have hd : orderOf (q x) ∣ 4 := orderOf_dvd_of_pow_eq_one hq4
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
    by_contra hn
    have hd2 : orderOf (q x) ∣ 2 := by
      generalize orderOf (q x) = k at *
      interval_cases k <;> simp_all
    have hp : (q x) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd2
    have hi : q x = (q x)⁻¹ := by
      apply mul_left_cancel (a := q x)
      rw [← pow_two, hp, mul_inv_cancel]
    exact hqnr (hi ▸ IsConj.refl (q x))
  have hni : ¬ IsConj x⁻¹ (x⁻¹)⁻¹ := by
    simpa using (fun h : IsConj x⁻¹ x => hnr h.symm)
  have hnqi : ¬ IsConj (q x⁻¹) (q x⁻¹)⁻¹ := by
    rw [map_inv, inv_inv]
    exact fun h => hqnr h.symm
  have hpC : q ⁻¹' {y : Q | IsConj y (q x)} = {y : G | IsConj y x} := by
    ext y
    exact conjugacy_preimage q hc hnr hqnr
  have hqeven : Even ({y : Q | IsConj y (q x)} : Set Q).ncard := by
    rw [← hpC, ncard_preimage_quotient] at heven
    exact (Nat.even_mul.mp heven).resolve_right (Nat.not_even_iff_odd.mpr hodd)
  have hqcounts : Counts Q (q x) := by
    by_cases hs : Fintype.card Q ≤ 10
    · exact central_square_counts hq4 hqnr (small_square_central hs hqorder)
    by_cases hsq : (q x) ^ 2 ∈ Subgroup.center Q
    · exact central_square_counts hq4 hqnr hsq
    have hcard := N.card_eq_card_quotient_mul_card_subgroup
    have hlt : Fintype.card Q < Fintype.card G := by
      rw [← Nat.card_eq_fintype_card (α := G), hcard, Nat.card_eq_fintype_card (α := Q)]
      have hne : Nat.card N ≠ 1 := fun he => hN (Subgroup.card_eq_one.mp he)
      have hpos : 0 < Nat.card N := Nat.card_pos
      exact lt_mul_of_one_lt_right Fintype.card_pos (by omega)
    have hqabi : Abelianization.of (q x) = 1 := by
      simpa using congrArg (Abelianization.map q) hab
    exact ih Q hlt (q x)
      ⟨by omega, image_nonReal_eq_pair q hqsur hc hnr hqnr, hqorder, hqnr, hqabi, hsq, hqeven⟩
  have hpre (a : G) (ha : ¬ IsConj a a⁻¹) (hqa : ¬ IsConj (q a) (q a)⁻¹) :
      ({g : G | IsConj (g * x * g⁻¹ * x) a} : Set G).ncard =
        ({g : Q | IsConj (g * q x * g⁻¹ * q x) (q a)} : Set Q).ncard * Nat.card N := by
    have hset : q ⁻¹' {g : Q | IsConj (g * q x * g⁻¹ * q x) (q a)} =
        {g : G | IsConj (g * x * g⁻¹ * x) a} := by
      ext g
      change IsConj (q g * q x * (q g)⁻¹ * q x) (q a) ↔ _
      rw [← map_inv, ← map_mul, ← map_mul, ← map_mul]
      exact conjugacy_preimage q hc ha hqa
    rw [← hset]
    exact ncard_preimage_quotient N _
  rw [Counts, hpre x hnr hqnr, hpre x⁻¹ hni hnqi, map_inv]
  exact congrArg (· * Nat.card N) hqcounts

end OMA.P_mo_479178_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_479178_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n ih G _ _ hn x hx ho
  obtain ⟨N, hnormal, hne, hodd⟩ := ho
  letI : N.Normal := hnormal
  subst n
  exact OMA.P_mo_479178_R1_H2_R1_H2_R1_H2_R1_H1.lift_counts N hodd hne hx ih
