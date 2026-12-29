import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3_H2_R1

-- Step opg-subgroup-formed-by-elements-of-order-dividing-n.R3.H2.R1.H1: hypothesis H1 of reduction opg-subgroup-formed-by-elements-of-order-dividing-n.R3.H2.R1
-- Credit: @ordinarybob
-- Proof of Frobenius theorem (n divides |{x : G | x^n = 1}| for n | |G|) via David Speyer's
-- Burnside counting method.

namespace FrobeniusCount

open Finset

private structure CardSubset (H : Type*) (d : ℕ) where
  val : Finset H
  card_eq : val.card = d

private lemma CardSubset.ext {H : Type*} {d : ℕ} {a b : CardSubset H d} (h : a.val = b.val) :
    a = b := by
  cases a
  cases b
  cases h
  rfl

private def cardSubsetEquiv (H : Type*) (d : ℕ) :
    CardSubset H d ≃ { s : Finset H // s.card = d } where
  toFun s := ⟨s.val, s.card_eq⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private local instance instFintypeCardSubset {H : Type*} [Fintype H] {d : ℕ} :
    Fintype (CardSubset H d) :=
  Fintype.ofEquiv _ (cardSubsetEquiv H d).symm

private local instance instDecidableEqCardSubset {H : Type*} [DecidableEq H] {d : ℕ} :
    DecidableEq (CardSubset H d) :=
  (cardSubsetEquiv H d).decidableEq

private local instance instMulActionCardSubset {H : Type*} [Group H] [DecidableEq H] {d : ℕ} :
    MulAction H (CardSubset H d) where
  smul h s := ⟨s.val.image (h * ·), by
    rw [Finset.card_image_of_injective _ (mul_right_injective h)]
    exact s.card_eq⟩
  one_smul s := by
    apply CardSubset.ext
    change s.val.image ((1 : H) * ·) = s.val
    ext x
    simp
  mul_smul a b s := by
    apply CardSubset.ext
    change s.val.image ((a * b) * ·) = (s.val.image (b * ·)).image (a * ·)
    rw [Finset.image_image]
    congr 1
    funext y
    exact mul_assoc a b y

private lemma card_fixedBy_cardSubset {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (d : ℕ) (h : H) :
    Fintype.card (MulAction.fixedBy (CardSubset H d) h) =
      if orderOf h ∣ d then (Fintype.card H / orderOf h).choose (d / orderOf h) else 0 := by
  classical
  let K : Subgroup H := Subgroup.zpowers h
  let Q := MulAction.orbitRel.Quotient K H
  let q : H → Q := Quotient.mk (MulAction.orbitRel K H)
  have hK_card : Fintype.card K = orderOf h := Fintype.card_zpowers
  have hk_pos : 0 < orderOf h := orderOf_pos h
  have hq_smul : ∀ (a : K) (x : H), q ((a : H) * x) = q x := by
    intro a x
    exact Quotient.sound ⟨a, rfl⟩
  have hq_h : ∀ x : H, q (h * x) = q x := fun x =>
    hq_smul ⟨h, Subgroup.mem_zpowers h⟩ x
  have hq_fiber : ∀ c : Q, (Finset.univ.filter (fun x : H => q x = c)).card = orderOf h := by
    intro c
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep c
    rw [← hK_card]
    symm
    refine Finset.card_bij (fun (a : K) _ => (a : H) * x₀) ?_ ?_ ?_
    · intro a _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hq_smul a x₀
    · intro a _ b _ hab
      exact Subtype.ext (mul_right_cancel hab)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨a, ha⟩ := Quotient.exact hy
      exact ⟨a, Finset.mem_univ a, ha⟩
  have hQ_mul : Fintype.card Q * orderOf h = Fintype.card H := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := q) (s := (Finset.univ : Finset H)) (t := (Finset.univ : Finset Q))
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, hq_fiber, Finset.sum_const, smul_eq_mul] at hsum
    exact hsum.symm
  have hQ_card : Fintype.card Q = Fintype.card H / orderOf h :=
    Nat.eq_div_of_mul_eq_left hk_pos.ne' hQ_mul
  let pull : Finset Q → Finset H := fun t => Finset.univ.filter (fun x : H => q x ∈ t)
  have hpull_card : ∀ t : Finset Q, (pull t).card = t.card * orderOf h := by
    intro t
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := q) (s := pull t) (t := t)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [hsum]
    have hfib : ∀ c ∈ t, (Finset.filter (fun x => q x = c) (pull t)).card = orderOf h := by
      intro c hc
      rw [← hq_fiber c]
      congr 1
      ext x
      simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h1; exact h1.2
      · intro h1; exact ⟨h1 ▸ hc, h1⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hpull_fixed : ∀ t : Finset Q, (pull t).image (h * ·) = pull t := by
    intro t
    ext y
    simp only [Finset.mem_image, pull, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [hq_h]
    · intro hy
      refine ⟨h⁻¹ * y, ?_, mul_inv_cancel_left h y⟩
      have hq_inv : q (h⁻¹ * y) = q y := by
        simpa [mul_inv_cancel_left] using (hq_h (h⁻¹ * y)).symm
      rwa [hq_inv]
  have hfixed_iff : ∀ s : Finset H, s.image (h * ·) = s →
      ∀ x y : H, q x = q y → (x ∈ s ↔ y ∈ s) := by
    intro s hs
    have hstep : ∀ x : H, x ∈ s ↔ h * x ∈ s := by
      intro x
      constructor
      · intro hx
        rw [← hs]
        exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      · intro hx
        rw [← hs] at hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
        rwa [mul_right_injective h hyx] at hy
    have hstep_inv : ∀ x : H, x ∈ s ↔ h⁻¹ * x ∈ s := by
      intro x
      simpa [mul_inv_cancel_left] using (hstep (h⁻¹ * x)).symm
    have hpow : ∀ n : ℕ, ∀ x : H, x ∈ s ↔ h ^ n * x ∈ s := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ', mul_assoc, ← hstep, ih]
    have hzpow : ∀ m : ℤ, ∀ x : H, x ∈ s ↔ h ^ m * x ∈ s := by
      intro m
      induction m using Int.induction_on with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        have hadd : h ^ ((n : ℤ) + 1) = h * h ^ (n : ℤ) := by
          rw [add_comm, zpow_add, zpow_one]
        rw [hadd, mul_assoc, ← hstep, ih]
      | pred n ih =>
        intro x
        have hsub : h ^ (- (n : ℤ) - 1) = h⁻¹ * h ^ (- (n : ℤ)) := by
          rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by ring, zpow_add, zpow_neg_one]
        rw [hsub, mul_assoc, ← hstep_inv, ih]
    intro x y hxy
    obtain ⟨⟨a, ha⟩, rfl⟩ := Quotient.exact hxy
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    exact (hzpow m y).symm
  have hpull_image : ∀ s : Finset H, s.image (h * ·) = s → pull (s.image q) = s := by
    intro s hs
    ext x
    simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact (hfixed_iff s hs y x hyx).mp hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hpull_inj : Function.Injective pull := by
    intro t₁ t₂ h12
    ext c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    have hx := Finset.ext_iff.mp h12 x
    simpa only [pull, Finset.mem_filter, Finset.mem_univ, true_and] using hx
  split_ifs with hdvd
  · let P := (Finset.univ : Finset Q).powersetCard (d / orderOf h)
    have hcard_P : Fintype.card P = (Fintype.card Q).choose (d / orderOf h) := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
    rw [← hQ_card, ← hcard_P]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun s =>
          ⟨s.1.val.image q, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩
        invFun := fun t =>
          ⟨⟨pull t.1, by
            rw [hpull_card, (Finset.mem_powersetCard.mp t.2).2, Nat.div_mul_cancel hdvd]⟩,
            by
              rw [MulAction.mem_fixedBy]
              apply CardSubset.ext
              exact hpull_fixed t.1⟩
        left_inv := fun s => by
          apply Subtype.ext
          apply CardSubset.ext
          have hs : s.1.val.image (h * ·) = s.1.val := by
            have hf := MulAction.mem_fixedBy.mp s.2
            exact congrArg CardSubset.val hf
          exact hpull_image s.1.val hs
        right_inv := fun t => by
          apply Subtype.ext
          apply hpull_inj
          exact hpull_image (pull t.1) (hpull_fixed t.1) }
    have hs : s.1.val.image (h * ·) = s.1.val := congrArg CardSubset.val (MulAction.mem_fixedBy.mp s.2)
    have hEq : (s.1.val.image q).card * orderOf h = d := by
      rw [← hpull_card, hpull_image s.1.val hs, s.1.card_eq]
    exact Nat.eq_div_of_mul_eq_left hk_pos.ne' hEq
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun s => ?_⟩
    have hs : s.1.val.image (h * ·) = s.1.val :=
      congrArg CardSubset.val (MulAction.mem_fixedBy.mp s.2)
    have hEq : (s.1.val.image q).card * orderOf h = d := by
      rw [← hpull_card, hpull_image s.1.val hs, s.1.card_eq]
    exact hdvd ⟨(s.1.val.image q).card, by linarith⟩

private lemma burnside_powersetCard (H : Type*) [Group H] [Fintype H] [DecidableEq H] (d : ℕ) :
    Fintype.card H ∣
      ∑ h : H, if orderOf h ∣ d then (Fintype.card H / orderOf h).choose (d / orderOf h) else 0 := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H (CardSubset H d)
  refine ⟨Fintype.card (MulAction.orbitRel.Quotient H (CardSubset H d)), ?_⟩
  rw [mul_comm, ← hburn]
  refine Finset.sum_congr rfl fun h _ => ?_
  exact (card_fixedBy_cardSubset d h).symm

private lemma cyclic_totient_choose_dvd {M d : ℕ} (hM : 0 < M) (hdM : d ∣ M) :
    M ∣ ∑ j ∈ d.divisors, j.totient * (M / j).choose (d / j) := by
  classical
  have : NeZero M := ⟨hM.ne'⟩
  let H := Multiplicative (ZMod M)
  have hcardH : Fintype.card H = M := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have : IsCyclic H :=
    ⟨⟨Multiplicative.ofAdd (1 : ZMod M), fun x => ⟨((Multiplicative.toAdd x).val : ℤ), by
      change Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℤ) • (1 : ZMod M)) = x
      simp only [zsmul_eq_mul, Int.cast_natCast, mul_one, ZMod.natCast_zmod_val]
      rfl⟩⟩⟩
  have hburn := burnside_powersetCard H d
  rw [hcardH] at hburn
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hdM
    exact hM.ne' hdM
  have hsum_eq :
      (∑ h : H, if orderOf h ∣ d then (M / orderOf h).choose (d / orderOf h) else 0) =
        ∑ j ∈ d.divisors, j.totient * (M / j).choose (d / j) := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun h : H => orderOf h) (t := d.divisors)
      (fun h hh => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hh).2, hd0⟩)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_dvd_d : j ∣ d := (Nat.mem_divisors.mp hj).1
    have hj_dvd_H : j ∣ Fintype.card H := by
      rw [hcardH]
      exact hj_dvd_d.trans hdM
    have hfilt_eq :
        Finset.filter (fun h : H => orderOf h = j) (Finset.filter (fun h : H => orderOf h ∣ d) Finset.univ) =
          Finset.filter (fun h : H => orderOf h = j) Finset.univ := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h1 => h1.2, fun h1 => ⟨h1 ▸ hj_dvd_d, h1⟩⟩
    rw [hfilt_eq]
    have hconst : ∀ h ∈ Finset.filter (fun h : H => orderOf h = j) Finset.univ,
        (M / orderOf h).choose (d / orderOf h) = (M / j).choose (d / j) := by
      intro h hh
      rw [(Finset.mem_filter.mp hh).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    exact IsCyclic.card_orderOf_eq_totient hj_dvd_H
  rwa [hsum_eq] at hburn

private lemma exists_int_coeff_upto {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (hmn : m ∣ N) :
    ∀ B : ℕ, ∃ c : ℕ → ℤ, ∀ k ∈ m.divisors, m / k ≤ B →
      ∑ d ∈ m.divisors.filter (k ∣ ·), c d * ((N / k).choose (d / k) : ℤ) = (N / m : ℤ) := by
  intro B
  induction B with
  | zero =>
    refine ⟨fun _ => 0, fun k hk hle => ?_⟩
    have hkm : k ∣ m := (Nat.mem_divisors.mp hk).1
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkm hm
    have hk_le : k ≤ m := Nat.le_of_dvd hm hkm
    have h1 : 1 ≤ m / k := Nat.div_pos hk_le hk_pos
    omega
  | succ B ih =>
    obtain ⟨c, hc⟩ := ih
    by_cases hB : B + 1 ∣ m
    · let k₀ := m / (B + 1)
      have hk₀_mul : k₀ * (B + 1) = m := Nat.div_mul_cancel hB
      have hk₀_dvd_m : k₀ ∣ m := ⟨B + 1, hk₀_mul.symm⟩
      have hk₀_pos : 0 < k₀ := Nat.pos_of_dvd_of_pos hk₀_dvd_m hm
      have hk₀_mem : k₀ ∈ m.divisors := Nat.mem_divisors.mpr ⟨hk₀_dvd_m, hm.ne'⟩
      have hmk₀ : m / k₀ = B + 1 := by
        rw [← hk₀_mul, Nat.mul_div_cancel_left (B + 1) hk₀_pos]
      have hk₀_dvd_N : k₀ ∣ N := hk₀_dvd_m.trans hmn
      have hNk₀_pos : 0 < N / k₀ := Nat.div_pos (Nat.le_of_dvd hN hk₀_dvd_N) hk₀_pos
      let D := (m.divisors.filter (k₀ ∣ ·)).erase k₀
      let S : ℤ := ∑ d ∈ D, c d * ((N / k₀).choose (d / k₀) : ℤ)
      let J := (m / k₀).divisors.erase 1
      have hdouble_dvd :
          ((N / k₀ : ℕ) : ℤ) ∣
            ∑ d ∈ D, ∑ j ∈ (d / k₀).divisors,
              c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ) := by
        refine Finset.dvd_sum fun d hd => ?_
        have hd_filt : d ∈ m.divisors.filter (k₀ ∣ ·) := Finset.mem_of_mem_erase hd
        have hd_dvd_m : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd_filt).1).1
        have hk₀_dvd_d : k₀ ∣ d := (Finset.mem_filter.mp hd_filt).2
        have hd'_dvd_Nk₀ : d / k₀ ∣ N / k₀ := by
          have hd_dvd_N : d ∣ N := hd_dvd_m.trans hmn
          have hmul : k₀ * (d / k₀) ∣ k₀ * (N / k₀) := by
            rwa [Nat.mul_div_cancel' hk₀_dvd_d, Nat.mul_div_cancel' hk₀_dvd_N]
          exact (mul_dvd_mul_iff_left hk₀_pos.ne').mp hmul
        have hcyc : ((N / k₀ : ℕ) : ℤ) ∣
            ∑ j ∈ (d / k₀).divisors, (j.totient : ℤ) * (((N / k₀) / j).choose ((d / k₀) / j) : ℤ) := by
          have hnat := cyclic_totient_choose_dvd hNk₀_pos hd'_dvd_Nk₀
          exact_mod_cast hnat
        have hmul_dvd := dvd_mul_of_dvd_right hcyc (c d)
        rw [Finset.mul_sum] at hmul_dvd
        have hsum_rew :
            (∑ j ∈ (d / k₀).divisors,
                c d * ((j.totient : ℤ) * (((N / k₀) / j).choose ((d / k₀) / j) : ℤ))) =
              ∑ j ∈ (d / k₀).divisors,
                c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_assoc]
        rwa [← hsum_rew]
      have hsplit :
          (∑ d ∈ D, ∑ j ∈ (d / k₀).divisors,
              c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ)) =
            S + ∑ d ∈ D, ∑ j ∈ (d / k₀).divisors.erase 1,
              c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_filt : d ∈ m.divisors.filter (k₀ ∣ ·) := Finset.mem_of_mem_erase hd
        have hd_dvd_m : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd_filt).1).1
        have hk₀_dvd_d : k₀ ∣ d := (Finset.mem_filter.mp hd_filt).2
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_m hm
        have hd'_ne0 : d / k₀ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hd_pos hk₀_dvd_d) hk₀_pos).ne'
        have h1_mem : 1 ∈ (d / k₀).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hd'_ne0⟩
        rw [← Finset.add_sum_erase _ _ h1_mem]
        simp
      have hT_eq :
          (∑ d ∈ D, ∑ j ∈ (d / k₀).divisors.erase 1,
              c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ)) =
            ((N / k₀ : ℕ) : ℤ) - (N / m : ℤ) := by
        have hrewrite :
            (∑ d ∈ D, ∑ j ∈ (d / k₀).divisors.erase 1,
                c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ)) =
              ∑ d ∈ D, ∑ j ∈ J,
                if k₀ * j ∣ d then
                  c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ)
                else 0 := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd_filt : d ∈ m.divisors.filter (k₀ ∣ ·) := Finset.mem_of_mem_erase hd
          have hd_dvd_m : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd_filt).1).1
          have hk₀_dvd_d : k₀ ∣ d := (Finset.mem_filter.mp hd_filt).2
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_m hm
          have hd'_ne0 : d / k₀ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hd_pos hk₀_dvd_d) hk₀_pos).ne'
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j
          simp only [J, Finset.mem_filter, Finset.mem_erase, Nat.mem_divisors]
          constructor
          · rintro ⟨hj1, hjd, _⟩
            have hjd_mul : k₀ * j ∣ d := by
              rw [← Nat.mul_div_cancel' hk₀_dvd_d]
              exact mul_dvd_mul_left k₀ hjd
            have hjm : j ∣ m / k₀ := by
              have hmul : k₀ * j ∣ k₀ * (m / k₀) := by
                rw [Nat.mul_div_cancel' hk₀_dvd_m]
                exact hjd_mul.trans hd_dvd_m
              exact (mul_dvd_mul_iff_left hk₀_pos.ne').mp hmul
            exact ⟨⟨hj1, hjm, by rw [hmk₀]; exact Nat.succ_ne_zero B⟩, hjd_mul⟩
          · rintro ⟨⟨hj1, _, _⟩, hkj_dvd_d⟩
            have hjd : j ∣ d / k₀ := by
              have hmul : k₀ * j ∣ k₀ * (d / k₀) := by
                rwa [Nat.mul_div_cancel' hk₀_dvd_d]
              exact (mul_dvd_mul_iff_left hk₀_pos.ne').mp hmul
            exact ⟨hj1, hjd, hd'_ne0⟩
        rw [hrewrite, Finset.sum_comm]
        have hinner : ∀ j ∈ J,
            (∑ d ∈ D, if k₀ * j ∣ d then
                c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ) else 0) =
              (j.totient : ℤ) * (N / m : ℤ) := by
          intro j hj
          have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
          have hj_dvd_mk₀ : j ∣ m / k₀ := (Nat.mem_divisors.mp (Finset.mem_erase.mp hj).2).1
          have hj_pos : 0 < j := Nat.pos_of_dvd_of_pos hj_dvd_mk₀ (by rw [hmk₀]; exact Nat.succ_pos B)
          have hkj_dvd_m : k₀ * j ∣ m := by
            rw [← Nat.mul_div_cancel' hk₀_dvd_m]
            exact mul_dvd_mul_left k₀ hj_dvd_mk₀
          have hkj_mem : k₀ * j ∈ m.divisors := Nat.mem_divisors.mpr ⟨hkj_dvd_m, hm.ne'⟩
          have hkj_le : m / (k₀ * j) ≤ B := by
            rw [← Nat.div_div_eq_div_mul, hmk₀]
            have hlt : (B + 1) / j < B + 1 := Nat.div_lt_self (Nat.succ_pos B) (by omega)
            omega
          rw [← Finset.sum_filter]
          have hD_filt : D.filter (k₀ * j ∣ ·) = m.divisors.filter (k₀ * j ∣ ·) := by
            ext d
            simp only [D, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hd_m, _⟩, hkj_d⟩
              exact ⟨hd_m, hkj_d⟩
            · rintro ⟨hd_m, hkj_d⟩
              have hk₀_d : k₀ ∣ d := (dvd_mul_right k₀ j).trans hkj_d
              have hd_ne : d ≠ k₀ := by
                intro heq
                rw [heq] at hkj_d
                have : j ∣ 1 := (mul_dvd_mul_iff_left hk₀_pos.ne').mp (by simpa using hkj_d)
                exact hj1 (Nat.dvd_one.mp this)
              exact ⟨⟨hd_ne, hd_m, hk₀_d⟩, hkj_d⟩
          rw [hD_filt]
          have hpull_tot :
              (∑ d ∈ m.divisors.filter (k₀ * j ∣ ·),
                  c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ)) =
                (j.totient : ℤ) *
                  ∑ d ∈ m.divisors.filter (k₀ * j ∣ ·),
                    c d * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
          rw [hpull_tot, hc (k₀ * j) hkj_mem hkj_le]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
        have h1_mem_mk₀ : 1 ∈ (m / k₀).divisors :=
          Nat.mem_divisors.mpr ⟨one_dvd _, by rw [hmk₀]; exact Nat.succ_ne_zero B⟩
        have htot_nat : 1 + ∑ j ∈ J, j.totient = m / k₀ := by
          have hst := Nat.sum_totient (m / k₀)
          rw [← Finset.add_sum_erase _ _ h1_mem_mk₀] at hst
          simpa [J, Nat.totient_one] using hst
        have htot_int : (∑ j ∈ J, (j.totient : ℤ)) = ((m / k₀ : ℕ) : ℤ) - 1 := by
          have hcast : (1 : ℤ) + ∑ j ∈ J, (j.totient : ℤ) = ((m / k₀ : ℕ) : ℤ) := by
            exact_mod_cast htot_nat
          linarith
        have hprod_nat : (m / k₀) * (N / m) = N / k₀ := by
          apply Nat.eq_of_mul_eq_mul_left hk₀_pos
          calc
            k₀ * ((m / k₀) * (N / m)) = (k₀ * (m / k₀)) * (N / m) := by ring
            _ = m * (N / m) := by rw [Nat.mul_div_cancel' hk₀_dvd_m]
            _ = N := Nat.mul_div_cancel' hmn
            _ = k₀ * (N / k₀) := (Nat.mul_div_cancel' hk₀_dvd_N).symm
        have hprod_int : ((m / k₀ : ℕ) : ℤ) * (N / m : ℤ) = ((N / k₀ : ℕ) : ℤ) := by
          exact_mod_cast hprod_nat
        rw [htot_int]
        linarith
      rw [hsplit, hT_eq] at hdouble_dvd
      have hdvd_diff : ((N / k₀ : ℕ) : ℤ) ∣ (N / m : ℤ) - S := by
        have hsub := dvd_sub (dvd_refl ((N / k₀ : ℕ) : ℤ)) hdouble_dvd
        have heq : ((N / k₀ : ℕ) : ℤ) - (S + (((N / k₀ : ℕ) : ℤ) - (N / m : ℤ))) = (N / m : ℤ) - S := by
          ring
        rwa [heq] at hsub
      obtain ⟨v, hv⟩ := hdvd_diff
      let c' : ℕ → ℤ := fun d => if d = k₀ then v else c d
      refine ⟨c', fun k hk hle => ?_⟩
      by_cases hleB : m / k ≤ B
      · have hk_dvd_m : k ∣ m := (Nat.mem_divisors.mp hk).1
        have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk_dvd_m hm
        have hk₀_not_mem : ∀ d ∈ m.divisors.filter (k ∣ ·), d ≠ k₀ := by
          intro d hd heq
          subst heq
          have hk_dvd_k₀ : k ∣ k₀ := (Finset.mem_filter.mp hd).2
          have hk_le_k₀ : k ≤ k₀ := Nat.le_of_dvd hk₀_pos hk_dvd_k₀
          have hdiv_le : m / k₀ ≤ m / k := Nat.div_le_div_left hk_le_k₀ hk_pos
          omega
        have hsame :
            (∑ d ∈ m.divisors.filter (k ∣ ·), c' d * ((N / k).choose (d / k) : ℤ)) =
              ∑ d ∈ m.divisors.filter (k ∣ ·), c d * ((N / k).choose (d / k) : ℤ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          simp [c', hk₀_not_mem d hd]
        rw [hsame]
        exact hc k hk hleB
      · have hmk_eq : m / k = B + 1 := by omega
        have hk_dvd_m : k ∣ m := (Nat.mem_divisors.mp hk).1
        have hk_eq : k = k₀ := by
          have h1 : k * (B + 1) = m := by rw [← hmk_eq, Nat.mul_div_cancel' hk_dvd_m]
          have h2 : k * (B + 1) = k₀ * (B + 1) := h1.trans hk₀_mul.symm
          exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos B) h2
        subst hk_eq
        have hk₀_in_filt : k₀ ∈ m.divisors.filter (k₀ ∣ ·) :=
          Finset.mem_filter.mpr ⟨hk₀_mem, dvd_refl k₀⟩
        rw [← Finset.add_sum_erase _ _ hk₀_in_filt]
        have hhead : c' k₀ * ((N / k₀).choose (k₀ / k₀) : ℤ) = (N / m : ℤ) - S := by
          simp only [c', if_true, Nat.div_self hk₀_pos, Nat.choose_one_right]
          linarith
        have htail :
            (∑ d ∈ D, c' d * ((N / k₀).choose (d / k₀) : ℤ)) = S := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hne : d ≠ k₀ := (Finset.mem_erase.mp hd).1
          simp [c', hne]
        change c' k₀ * ((N / k₀).choose (k₀ / k₀) : ℤ) +
          (∑ d ∈ D, c' d * ((N / k₀).choose (d / k₀) : ℤ)) = (N / m : ℤ)
        rw [hhead, htail]
        ring
    · refine ⟨c, fun k hk hle => ?_⟩
      have hlt : m / k ≤ B := by
        by_contra hnot
        have hmk : m / k = B + 1 := by omega
        have hkm : k ∣ m := (Nat.mem_divisors.mp hk).1
        exact hB ⟨k, by rw [← hmk, Nat.div_mul_cancel hkm]⟩
      exact hc k hk hlt

private lemma frobenius_dvd {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (n : ℕ) (hn : 0 < n) (hd : n ∣ Fintype.card G) :
    n ∣ (Finset.univ.filter (fun g : G => g ^ n = 1)).card := by
  let N := Fintype.card G
  have hN : 0 < N := Fintype.card_pos
  obtain ⟨c, hc⟩ := exists_int_coeff_upto hN hn hd n
  have hc' : ∀ k ∈ n.divisors,
      ∑ d ∈ n.divisors.filter (k ∣ ·), c d * ((N / k).choose (d / k) : ℤ) = (N / n : ℤ) :=
    fun k hk => hc k hk (Nat.div_le_self n k)
  have hN_dvd_double :
      (N : ℤ) ∣
        ∑ d ∈ n.divisors, ∑ g : G,
          if orderOf g ∣ d then c d * ((N / orderOf g).choose (d / orderOf g) : ℤ) else 0 := by
    refine Finset.dvd_sum fun d _ => ?_
    have hburn_int : (N : ℤ) ∣
        ∑ g : G, if orderOf g ∣ d then ((N / orderOf g).choose (d / orderOf g) : ℤ) else 0 := by
      have hnat := burnside_powersetCard G d
      have hcast : (N : ℤ) ∣
          ((∑ g : G, if orderOf g ∣ d then (N / orderOf g).choose (d / orderOf g) else 0 : ℕ) : ℤ) :=
        Int.ofNat_dvd.mpr hnat
      simpa [Nat.cast_sum] using hcast
    have hmul := dvd_mul_of_dvd_right hburn_int (c d)
    rw [Finset.mul_sum] at hmul
    have hsum_rew :
        (∑ g : G, c d * (if orderOf g ∣ d then ((N / orderOf g).choose (d / orderOf g) : ℤ) else 0)) =
          ∑ g : G, if orderOf g ∣ d then c d * ((N / orderOf g).choose (d / orderOf g) : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> simp
    rwa [← hsum_rew]
  rw [Finset.sum_comm] at hN_dvd_double
  have hinner_eq : ∀ g : G,
      (∑ d ∈ n.divisors,
          if orderOf g ∣ d then c d * ((N / orderOf g).choose (d / orderOf g) : ℤ) else 0) =
        if g ^ n = 1 then (N / n : ℤ) else 0 := by
    intro g
    rw [← Finset.sum_filter]
    by_cases hgn : g ^ n = 1
    · rw [if_pos hgn]
      have hord : orderOf g ∣ n := orderOf_dvd_iff_pow_eq_one.mpr hgn
      exact hc' (orderOf g) (Nat.mem_divisors.mpr ⟨hord, hn.ne'⟩)
    · rw [if_neg hgn]
      have hnot : ¬ orderOf g ∣ n := fun h => hgn (orderOf_dvd_iff_pow_eq_one.mp h)
      refine Finset.sum_eq_zero fun d hd => ?_
      exfalso
      have hd_dvd_n : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hord_dvd_d : orderOf g ∣ d := (Finset.mem_filter.mp hd).2
      exact hnot (hord_dvd_d.trans hd_dvd_n)
  rw [Finset.sum_congr rfl fun g _ => hinner_eq g] at hN_dvd_double
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hN_dvd_double
  have hnat_dvd : N ∣ (Finset.univ.filter (fun g : G => g ^ n = 1)).card * (N / n) := by
    have hcast : (N : ℤ) ∣ (((Finset.univ.filter (fun g : G => g ^ n = 1)).card * (N / n) : ℕ) : ℤ) := by
      simpa [Nat.cast_mul] using hN_dvd_double
    exact Int.ofNat_dvd.mp hcast
  have hNn_pos : 0 < N / n := Nat.div_pos (Nat.le_of_dvd hN hd) hn
  have hdN : n ∣ N := hd
  have hnat_dvd' : n * (N / n) ∣ (Finset.univ.filter (fun g : G => g ^ n = 1)).card * (N / n) := by
    rwa [Nat.mul_div_cancel' hdN]
  exact (mul_dvd_mul_iff_right hNn_pos.ne').mp hnat_dvd'

end FrobeniusCount

theorem OMA.solution : OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3_H2_R1.H1 := by
  intro G _ _ n hn hd
  classical
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hd
  have hdvd := FrobeniusCount.frobenius_dvd (G := G) n hn hd
  have hpos : 0 < (Finset.univ.filter (fun g : G => g ^ n = 1)).card :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_pow n⟩⟩
  have hle : n ≤ (Finset.univ.filter (fun g : G => g ^ n = 1)).card :=
    Nat.le_of_dvd hpos hdvd
  rw [← Set.ncard_coe_finset] at hle
  have hset : ((Finset.univ.filter (fun g : G => g ^ n = 1) : Finset G) : Set G) =
      {x : G | x ^ n = 1} := by
    ext x
    simp
  rwa [hset] at hle
