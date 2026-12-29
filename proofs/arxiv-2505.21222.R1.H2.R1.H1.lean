import OMAReductions.R_arxiv_2505_21222_R1_H2_R1
import Mathlib

-- Step arxiv-2505.21222.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2505.21222.R1.H2.R1
-- Credit: @ordinarybob

namespace OMA.Proof_arxiv_2505_21222_R1_H2_R1_H1

open OMA.S_arxiv_2505_21222

/-! ### Helper utilities -/

private lemma nat_factorization_eq {n q k : ℕ} (hq : q.Prime) (hn : n ≠ 0)
    (hd : q ^ k ∣ n) (hnd : ¬ q ^ (k + 1) ∣ n) :
    n.factorization q = k := by
  apply le_antisymm
  · by_contra hgt
    have hge : k + 1 ≤ n.factorization q := by omega
    exact hnd ((hq.pow_dvd_iff_le_factorization hn).mpr hge)
  · exact (hq.pow_dvd_iff_le_factorization hn).mp hd

private def sylowCast {G : Type*} [Group G] {q1 q2 : ℕ} (h : q1 = q2) (Q : Sylow q1 G) :
    Sylow q2 G := h ▸ Q

private lemma sylowCast_toSubgroup {G : Type*} [Group G] {q1 q2 : ℕ} (h : q1 = q2)
    (Q : Sylow q1 G) : (sylowCast h Q).toSubgroup = Q.toSubgroup := by
  subst h; rfl

private lemma orderOf_subtype {G : Type*} [Group G] {H : Subgroup G} (x : H) :
    orderOf x = orderOf x.val :=
  (orderOf_injective H.subtype Subtype.val_injective x).symm

private lemma natCard_int_units : Nat.card ℤˣ = 2 := by
  let e : ℤˣ ≃ Bool :=
    { toFun := fun u => decide (u = 1)
      invFun := fun b => if b then 1 else -1
      left_inv := fun u => by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
      right_inv := fun b => by cases b <;> decide }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma subgroup_eq_of_le_of_natCard_ge {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hge : Nat.card K ≤ Nat.card H) : H = K := by
  have : Fintype G := Fintype.ofFinite G
  classical
  let f : H → K := fun x => ⟨x.val, hle x.2⟩
  have hinj : Function.Injective f := fun ⟨a, _⟩ ⟨b, _⟩ h =>
    Subtype.ext (by simpa [f] using congrArg Subtype.val h)
  have hle' : Fintype.card H ≤ Fintype.card K := Fintype.card_le_of_injective f hinj
  have hge' : Fintype.card K ≤ Fintype.card H := by
    simpa only [Nat.card_eq_fintype_card] using hge
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, le_antisymm hle' hge'⟩
  ext x
  refine ⟨fun hx => hle hx, fun hx => ?_⟩
  obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 ⟨x, hx⟩
  have : y = x := congrArg Subtype.val hyx
  rwa [← this]

private lemma subgroup_eq_top_of_natCard_eq {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (heq : Nat.card H = Nat.card G) : H = ⊤ := by
  apply subgroup_eq_of_le_of_natCard_ge le_top
  rw [Nat.card_congr Subgroup.topEquiv.toEquiv, heq]

private lemma subgroup_eq_bot_of_natCard_eq_one {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (h1 : Nat.card H = 1) : H = ⊥ := by
  have hsub : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1).1
  ext x
  simp only [Subgroup.mem_bot]
  exact ⟨fun hx => congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 1),
    fun hx => hx ▸ H.one_mem⟩

private lemma natCard_subgroupOf_of_le {G : Type*} [Group G]
    {H N : Subgroup G} (hle : H ≤ N) :
    Nat.card (H.subgroupOf N) = Nat.card H := by
  let e : H.subgroupOf N ≃ H :=
    { toFun := fun x => ⟨x.val.val, x.2⟩
      invFun := fun x => ⟨⟨x.val, hle x.2⟩, x.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  exact Nat.card_congr e

private lemma mem_conjInter_iff {G : Type*} [Group G] (H : Subgroup G) (g y : G) :
    y ∈ conjugateIntersection H g ↔ y ∈ H ∧ g * y * g⁻¹ ∈ H := by
  simp only [conjugateIntersection, Subgroup.mem_inf, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  constructor
  · rintro ⟨hy, ⟨h, hh, rfl⟩⟩
    refine ⟨hy, ?_⟩
    simpa [mul_assoc] using hh
  · rintro ⟨hy, hgy⟩
    refine ⟨hy, ⟨g * y * g⁻¹, hgy, ?_⟩⟩
    group

private lemma mem_normalizer_iff_conj_eq {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    g ∈ Subgroup.normalizer (H : Set G) ↔ H.map (MulAut.conj g⁻¹).toMonoidHom = H := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro hg
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact (hg (g⁻¹ * h * g)).mpr (by simpa [mul_assoc] using hh)
    · intro hx
      refine ⟨g * x * g⁻¹, (hg x).mp hx, ?_⟩
      group
  · intro heq x
    constructor
    · intro hx
      have hx' : x ∈ H.map (MulAut.conj g⁻¹).toMonoidHom := heq.symm ▸ hx
      rcases Subgroup.mem_map.mp hx' with ⟨h, hh, hEq⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hEq
      have : g * x * g⁻¹ = h := by rw [← hEq]; group
      rwa [this]
    · intro hgx
      have hmem : g⁻¹ * (g * x * g⁻¹) * g ∈ H.map (MulAut.conj g⁻¹).toMonoidHom :=
        Subgroup.mem_map.mpr ⟨g * x * g⁻¹, hgx, by simp⟩
      rw [heq] at hmem
      have : g⁻¹ * (g * x * g⁻¹) * g = x := by group
      rwa [this] at hmem

private lemma conjInter_eq_self_iff {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (g : G) :
    conjugateIntersection H g = H ↔ g ∈ Subgroup.normalizer (H : Set G) := by
  rw [mem_normalizer_iff_conj_eq]
  constructor
  · intro h
    have hle : H ≤ H.map (MulAut.conj g⁻¹).toMonoidHom := inf_eq_left.mp h
    have hcard : Nat.card H = Nat.card (H.map (MulAut.conj g⁻¹).toMonoidHom) :=
      Nat.card_congr (Subgroup.equivMapOfInjective H _ (MulAut.conj g⁻¹).injective).toEquiv
    exact (subgroup_eq_of_le_of_natCard_ge hle hcard.ge).symm
  · intro heq
    rw [conjugateIntersection, heq, inf_idem]

private lemma conjInter_mul_left_normalizer {G : Type*} [Group G]
    (H : Subgroup G) (a x : G) (ha : a ∈ Subgroup.normalizer (H : Set G)) :
    conjugateIntersection H (a * x) = conjugateIntersection H x := by
  ext y
  rw [mem_conjInter_iff, mem_conjInter_iff]
  have ha' : ∀ n, n ∈ H ↔ a * n * a⁻¹ ∈ H := Subgroup.mem_normalizer_iff.mp ha
  have hmul : (a * x) * y * (a * x)⁻¹ = a * (x * y * x⁻¹) * a⁻¹ := by group
  rw [hmul, ← ha' (x * y * x⁻¹)]

private lemma exists_not_mem_two_proper {G : Type*} [Group G]
    (A B : Subgroup G) (hA : A ≠ ⊤) (hB : B ≠ ⊤) :
    ∃ x : G, x ∉ A ∧ x ∉ B := by
  by_cases hAB : A ≤ B
  · obtain ⟨x, hx⟩ : ∃ x : G, x ∉ B := by
      by_contra h
      push Not at h
      exact hB (eq_top_iff.mpr fun x _ => h x)
    exact ⟨x, fun hxA => hx (hAB hxA), hx⟩
  · by_cases hBA : B ≤ A
    · obtain ⟨x, hx⟩ : ∃ x : G, x ∉ A := by
        by_contra h
        push Not at h
        exact hA (eq_top_iff.mpr fun x _ => h x)
      exact ⟨x, hx, fun hxB => hx (hBA hxB)⟩
    · obtain ⟨a, haA, haB⟩ : ∃ a, a ∈ A ∧ a ∉ B := SetLike.not_le_iff_exists.mp hAB
      obtain ⟨b, hbB, hbA⟩ : ∃ b, b ∈ B ∧ b ∉ A := SetLike.not_le_iff_exists.mp hBA
      refine ⟨a * b, fun h => hbA ?_, fun h => haB ?_⟩
      · have := A.mul_mem (A.inv_mem haA) h
        simpa [mul_assoc] using this
      · have := B.mul_mem h (B.inv_mem hbB)
        simpa [mul_assoc] using this

/-! ### Sylow utilities -/

private lemma card_sylow_dvd_index' {G : Type*} [Group G] [Finite G]
    {q : ℕ} [Fact q.Prime] (Q : Sylow q G) :
    Nat.card (Sylow q G) ∣ Q.toSubgroup.index := by
  rw [Q.card_eq_index_normalizer]
  exact Subgroup.index_dvd_of_le Subgroup.le_normalizer

private lemma sylow_subsingleton_of_normal {G : Type*} [Group G] [Finite G]
    {q : ℕ} [Fact q.Prime] (Q : Sylow q G) (hN : Q.toSubgroup.Normal) :
    Subsingleton (Sylow q G) := by
  refine ⟨fun R₁ R₂ => ?_⟩
  have h1 : ∀ R : Sylow q G, R = Q := fun R => by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G Q R
    apply Sylow.ext
    ext x
    change x ∈ Q.toSubgroup.map (MulAut.conj g).toMonoidHom ↔ x ∈ Q.toSubgroup
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hN.conj_mem y hy g
    · intro hx
      refine ⟨g⁻¹ * x * g, by simpa using hN.conj_mem x hx g⁻¹, by group⟩
  rw [h1 R₁, h1 R₂]

private lemma subsingleton_sylow_of_unique_div {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hq : q.Prime)
    (hdiv : ∀ d : ℕ, d ∣ Nat.card G / q ^ (Nat.card G).factorization q → d % q = 1 → d = 1) :
    Subsingleton (Sylow q G) := by
  have : Fact q.Prime := ⟨hq⟩
  have h1 : Nat.card (Sylow q G) ≡ 1 [MOD q] := card_sylow_modEq_one q G
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
  have hdvd : Nat.card (Sylow q G) ∣ Q.toSubgroup.index := card_sylow_dvd_index' Q
  have hidx : Q.toSubgroup.index = Nat.card G / q ^ (Nat.card G).factorization q := by
    have hmul := Subgroup.card_mul_index Q.toSubgroup
    rw [Q.card_eq_multiplicity] at hmul
    have hpos : 0 < q ^ (Nat.card G).factorization q := pow_pos hq.pos _
    have hdiv' := congrArg (· / q ^ (Nat.card G).factorization q) hmul
    rw [Nat.mul_div_cancel_left _ hpos] at hdiv'
    exact hdiv'
  rw [hidx] at hdvd
  have hmod : Nat.card (Sylow q G) % q = 1 := by
    change Nat.card (Sylow q G) % q = 1 % q at h1
    rw [Nat.mod_eq_of_lt hq.one_lt] at h1
    exact h1
  have hcard1 : Nat.card (Sylow q G) = 1 := hdiv _ hdvd hmod
  exact (Nat.card_eq_one_iff_unique.mp hcard1).1

private lemma sylow_le_normal_of_coprime_index {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hq : q.Prime) (N : Subgroup G) [N.Normal]
    (hcop : Nat.Coprime q N.index) (Q : Sylow q G) :
    Q.toSubgroup ≤ N := by
  have : Fact q.Prime := ⟨hq⟩
  intro x hx
  let π := QuotientGroup.mk' N
  have hordQ : orderOf x ∣ Nat.card Q.toSubgroup := by
    rw [← orderOf_subtype (⟨x, hx⟩ : Q.toSubgroup)]
    exact orderOf_dvd_natCard (⟨x, hx⟩ : Q.toSubgroup)
  have hpow : ∃ k, orderOf x = q ^ k := by
    rw [Q.card_eq_multiplicity] at hordQ
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hq).mp hordQ
    exact ⟨k, hk⟩
  have hordπ : orderOf (π x) ∣ orderOf x := orderOf_map_dvd π x
  have hordN : orderOf (π x) ∣ Nat.card (G ⧸ N) := orderOf_dvd_natCard (π x)
  have hcardQ : Nat.card (G ⧸ N) = N.index := (Subgroup.index_eq_card N).symm
  rw [hcardQ] at hordN
  obtain ⟨k, hk⟩ := hpow
  rw [hk] at hordπ
  have hcopk : Nat.Coprime (q ^ k) N.index := hcop.pow_left k
  have hd1 : orderOf (π x) ∣ Nat.gcd (q ^ k) N.index := Nat.dvd_gcd hordπ hordN
  rw [hcopk.gcd_eq_one, Nat.dvd_one] at hd1
  have hpi1 : π x = 1 := orderOf_eq_one_iff.mp hd1
  exact (QuotientGroup.eq_one_iff x).mp hpi1

private lemma normal_sylow_of_normal_subgroup {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hq : q.Prime) (N : Subgroup G) [N.Normal]
    (hcop : Nat.Coprime q N.index)
    (huniq : Subsingleton (Sylow q N)) (Q : Sylow q G) :
    Q.toSubgroup.Normal := by
  have : Fact q.Prime := ⟨hq⟩
  have hle : ∀ R : Sylow q G, R.toSubgroup ≤ N := sylow_le_normal_of_coprime_index hq N hcop
  have hNpos : 0 < Nat.card N := Nat.card_pos
  have hGmul : Nat.card N * N.index = Nat.card G := Subgroup.card_mul_index N
  have hfac : (Nat.card G).factorization q = (Nat.card N).factorization q := by
    rw [← hGmul, Nat.factorization_mul hNpos.ne'
      (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite).ne', Finsupp.add_apply]
    have h0 : N.index.factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd => by
        have := Nat.dvd_gcd (dvd_refl q) hd
        rw [hcop.gcd_eq_one] at this
        exact hq.not_dvd_one this
    omega
  let toN : ∀ R : Sylow q G, Sylow q N := fun R =>
    { toSubgroup := R.toSubgroup.subgroupOf N
      isPGroup' := IsPGroup.of_card (by
        rw [natCard_subgroupOf_of_le (hle R), R.card_eq_multiplicity, hfac])
      is_maximal' := fun {K} hK hRK => by
        obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hK
        have hKN : Nat.card K ∣ Nat.card N := Subgroup.card_subgroup_dvd_card K
        rw [hm] at hKN
        have hm_le : m ≤ (Nat.card N).factorization q :=
          (hq.pow_dvd_iff_le_factorization hNpos.ne').mp hKN
        have hcardR : Nat.card (R.toSubgroup.subgroupOf N) = q ^ (Nat.card N).factorization q := by
          rw [natCard_subgroupOf_of_le (hle R), R.card_eq_multiplicity, hfac]
        have hge : Nat.card K ≤ Nat.card (R.toSubgroup.subgroupOf N) := by
          rw [hm, hcardR]
          exact Nat.pow_le_pow_right hq.pos hm_le
        exact (subgroup_eq_of_le_of_natCard_ge hRK hge).symm }
  have hsubG : Subsingleton (Sylow q G) := ⟨fun R₁ R₂ => by
    have heq : (toN R₁).toSubgroup = (toN R₂).toSubgroup :=
      congrArg Sylow.toSubgroup (Subsingleton.elim _ _)
    apply Sylow.ext
    ext x
    constructor
    · intro hx
      have hxN : x ∈ N := hle R₁ hx
      have h1 : (⟨x, hxN⟩ : N) ∈ (toN R₁).toSubgroup := hx
      rw [heq] at h1
      exact h1
    · intro hx
      have hxN : x ∈ N := hle R₂ hx
      have h1 : (⟨x, hxN⟩ : N) ∈ (toN R₂).toSubgroup := hx
      rw [← heq] at h1
      exact h1⟩
  exact Q.normal_of_subsingleton

private lemma pullback_normal_of_quotient_sylow {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hq : q.Prime) (N : Subgroup G) [N.Normal]
    (huniq : Subsingleton (Sylow q (G ⧸ N))) :
    ∃ K : Subgroup G, K.Normal ∧
      Nat.card K = Nat.card N * q ^ (Nat.card (G ⧸ N)).factorization q := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q (G ⧸ N)))
  have hQN : Q.toSubgroup.Normal := Q.normal_of_subsingleton
  let π := QuotientGroup.mk' N
  let K := Q.toSubgroup.comap π
  have hKN : K.Normal := Subgroup.Normal.comap hQN π
  refine ⟨K, hKN, ?_⟩
  have hNK : N ≤ K := by
    intro x hx
    change π x ∈ Q.toSubgroup
    have : π x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [this]
    exact Q.toSubgroup.one_mem
  let f : K →* Q.toSubgroup :=
    { toFun := fun x => ⟨π x.val, x.2⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun a b => Subtype.ext (map_mul π a.val b.val) }
  have hsurj : Function.Surjective f := by
    intro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hkerf : Nat.card f.ker = Nat.card N := by
    let e : f.ker ≃ N :=
      { toFun := fun x => ⟨x.val.val, (QuotientGroup.eq_one_iff x.val.val).mp
          (Subtype.ext_iff.mp (MonoidHom.mem_ker.mp x.2))⟩
        invFun := fun x => ⟨⟨x.val, hNK x.2⟩,
          MonoidHom.mem_ker.mpr (Subtype.ext ((QuotientGroup.eq_one_iff x.val).mpr x.2))⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact Nat.card_congr e
  have hcard : Nat.card K = Nat.card f.ker * Nat.card Q.toSubgroup := by
    have hmul := Subgroup.card_mul_index f.ker
    have hqeq : f.ker.index = Nat.card Q.toSubgroup := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv
    rw [hqeq] at hmul
    exact hmul.symm
  rw [hcard, hkerf, Q.card_eq_multiplicity]

/-! ### Order 30 has a normal Sylow 5-subgroup or a normal Sylow 3-subgroup -/

private lemma order_30_sylow3_or_sylow5 {K : Type*} [Group K] [Finite K]
    (hK : Nat.card K = 30) :
    Subsingleton (Sylow 5 K) ∨ Subsingleton (Sylow 3 K) := by
  have : Fintype K := Fintype.ofFinite K
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  classical
  have hfac5 : (30 : ℕ).factorization 5 = 1 :=
    nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  have hfac3 : (30 : ℕ).factorization 3 = 1 :=
    nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  by_contra h
  rw [not_or] at h
  obtain ⟨h5not, h3not⟩ := h
  have h5_ne1 : Nat.card (Sylow 5 K) ≠ 1 := fun h1 => h5not (Nat.card_eq_one_iff_unique.mp h1).1
  have h3_ne1 : Nat.card (Sylow 3 K) ≠ 1 := fun h1 => h3not (Nat.card_eq_one_iff_unique.mp h1).1
  obtain ⟨P5⟩ := (inferInstance : Nonempty (Sylow 5 K))
  obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 K))
  have hc5 : ∀ Q : Sylow 5 K, Nat.card Q.toSubgroup = 5 := fun Q => by
    rw [Q.card_eq_multiplicity, hK, hfac5, pow_one]
  have hc3 : ∀ Q : Sylow 3 K, Nat.card Q.toSubgroup = 3 := fun Q => by
    rw [Q.card_eq_multiplicity, hK, hfac3, pow_one]
  have h5dvd : Nat.card (Sylow 5 K) ∣ 6 := by
    have hd := card_sylow_dvd_index' P5
    have hi : P5.toSubgroup.index = 6 := by
      have hm := Subgroup.card_mul_index P5.toSubgroup
      rw [hc5 P5, hK] at hm; omega
    rwa [hi] at hd
  have h5mod : Nat.card (Sylow 5 K) % 5 = 1 := by
    have hm := card_sylow_modEq_one 5 K
    change Nat.card (Sylow 5 K) % 5 = 1 % 5 at hm
    omega
  have hn5 : Nat.card (Sylow 5 K) = 6 := by
    have hle : Nat.card (Sylow 5 K) ≤ 6 := Nat.le_of_dvd (by decide) h5dvd
    omega
  have h3dvd : Nat.card (Sylow 3 K) ∣ 10 := by
    have hd := card_sylow_dvd_index' P3
    have hi : P3.toSubgroup.index = 10 := by
      have hm := Subgroup.card_mul_index P3.toSubgroup
      rw [hc3 P3, hK] at hm; omega
    rwa [hi] at hd
  have h3mod : Nat.card (Sylow 3 K) % 3 = 1 := by
    have hm := card_sylow_modEq_one 3 K
    change Nat.card (Sylow 3 K) % 3 = 1 % 3 at hm
    omega
  have hn3 : Nat.card (Sylow 3 K) = 10 := by
    have hle : Nat.card (Sylow 3 K) ≤ 10 := Nat.le_of_dvd (by decide) h3dvd
    have hchk : ∀ d ≤ 10, d ∣ 10 → d % 3 = 1 → d ≠ 1 → d = 10 := by decide
    exact hchk _ hle h3dvd h3mod h3_ne1
  let S5 : Finset K := Finset.univ.filter fun x => orderOf x = 5
  let S3 : Finset K := Finset.univ.filter fun x => orderOf x = 3
  have hdisj : Disjoint S5 S3 := by
    rw [Finset.disjoint_left]
    intro x hx5 hx3
    simp only [S5, S3, Finset.mem_filter, Finset.mem_univ, true_and] at hx5 hx3
    omega
  have count_prime_sylow : ∀ (q : ℕ) [Fact q.Prime],
      (∀ Q : Sylow q K, Nat.card Q.toSubgroup = q) →
      Nat.card (Sylow q K) * (q - 1) ≤ (Finset.univ.filter fun x : K => orderOf x = q).card := by
    intro q hq hcardQ
    let f : Sylow q K → Finset K := fun Q =>
      Finset.univ.filter fun x : K => x ∈ Q.toSubgroup ∧ x ≠ 1
    have hpw : ∀ Q₁ ∈ (Finset.univ : Finset (Sylow q K)),
        ∀ Q₂ ∈ (Finset.univ : Finset (Sylow q K)), Q₁ ≠ Q₂ → Disjoint (f Q₁) (f Q₂) := by
      intro Q₁ _ Q₂ _ hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      have hle : Subgroup.zpowers x ≤ Q₁.toSubgroup ⊓ Q₂.toSubgroup :=
        le_inf (Subgroup.zpowers_le.mpr hx1.1) (Subgroup.zpowers_le.mpr hx2.1)
      have hcard_inf : Nat.card (Q₁.toSubgroup ⊓ Q₂.toSubgroup : Subgroup K) ∣ q :=
        dvd_trans (Subgroup.card_dvd_of_le inf_le_left) (dvd_of_eq (hcardQ Q₁))
      have hgt1 : 1 < Nat.card (Q₁.toSubgroup ⊓ Q₂.toSubgroup : Subgroup K) := by
        have hzx : 1 < Nat.card (Subgroup.zpowers x) := by
          rw [Nat.card_zpowers]
          have hpos : 0 < orderOf x := orderOf_pos x
          have hne1 : orderOf x ≠ 1 := fun h1 => hx1.2 (orderOf_eq_one_iff.mp h1)
          omega
        exact lt_of_lt_of_le hzx (Subgroup.card_le_of_le hle)
      have heq_q : Nat.card (Q₁.toSubgroup ⊓ Q₂.toSubgroup : Subgroup K) = q := by
        rcases (Nat.dvd_prime hq.out).mp hcard_inf with h1 | hq'
        · omega
        · exact hq'
      have h1eq : Q₁.toSubgroup ⊓ Q₂.toSubgroup = Q₁.toSubgroup :=
        subgroup_eq_of_le_of_natCard_ge inf_le_left (by rw [heq_q, hcardQ Q₁])
      have h2eq : Q₁.toSubgroup ⊓ Q₂.toSubgroup = Q₂.toSubgroup :=
        subgroup_eq_of_le_of_natCard_ge inf_le_right (by rw [heq_q, hcardQ Q₂])
      exact hne (Sylow.ext (h1eq.symm.trans h2eq))
    have hsub : (Finset.univ : Finset (Sylow q K)).biUnion f ⊆
        Finset.univ.filter (fun x : K => orderOf x = q) := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f, Finset.mem_filter] at hx ⊢
      obtain ⟨Q, hxQ, hx1⟩ := hx
      have hdvd : orderOf x ∣ q := by
        have h1 : orderOf (⟨x, hxQ⟩ : Q.toSubgroup) ∣ Nat.card Q.toSubgroup :=
          orderOf_dvd_natCard (⟨x, hxQ⟩ : Q.toSubgroup)
        rw [orderOf_subtype, hcardQ Q] at h1
        exact h1
      rcases (Nat.dvd_prime hq.out).mp hdvd with h1 | hq'
      · exact False.elim (hx1 (orderOf_eq_one_iff.mp h1))
      · exact hq'
    have hcard_f : ∀ Q : Sylow q K, (f Q).card = q - 1 := by
      intro Q
      have h1 : (Finset.univ.filter fun x : K => x ∈ Q.toSubgroup).card = q := by
        have heq := hcardQ Q
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at heq
        exact heq
      have h2 : f Q = (Finset.univ.filter fun x : K => x ∈ Q.toSubgroup).erase 1 := by
        ext x; simp [f, and_comm]
      rw [h2, Finset.card_erase_of_mem (by simp [Q.toSubgroup.one_mem]), h1]
    calc Nat.card (Sylow q K) * (q - 1)
        = (Finset.univ : Finset (Sylow q K)).card * (q - 1) := by
          rw [Nat.card_eq_fintype_card, Finset.card_univ]
      _ = ∑ Q : Sylow q K, (f Q).card := by simp [hcard_f]
      _ = ((Finset.univ : Finset (Sylow q K)).biUnion f).card :=
          (Finset.card_biUnion hpw).symm
      _ ≤ (Finset.univ.filter fun x : K => orderOf x = q).card := Finset.card_le_card hsub
  have h5card : 6 * 4 ≤ S5.card := by
    have := count_prime_sylow 5 hc5
    rwa [hn5] at this
  have h3card : 10 * 2 ≤ S3.card := by
    have := count_prime_sylow 3 hc3
    rwa [hn3] at this
  have htot : S5.card + S3.card ≤ 30 := by
    have hle : (S5 ∪ S3).card ≤ (Finset.univ : Finset K).card := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, ← Nat.card_eq_fintype_card, hK] at hle
    exact hle
  omega

/-! ### Sign of involution on a Finset (for |G| = 90 and Fin 5) -/

private lemma sign_of_involution_on_finset {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (m : ℕ) (S : Finset α) (σ : Equiv.Perm α),
      S.card = m →
      σ * σ = 1 →
      (∀ x ∈ S, σ x ∈ S ∧ σ x ≠ x) →
      (∀ x, x ∉ S → σ x = x) →
      Even m ∧ Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (m / 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S σ hcard hsq hmem hout
    have hinv : ∀ x, σ (σ x) = x := fun x => congrArg (fun f : Equiv.Perm α => f x) hsq
    by_cases hS : S = ∅
    · subst hS
      have hσ1 : σ = 1 := by
        apply Equiv.ext
        intro x
        simpa using hout x (Finset.notMem_empty x)
      subst hσ1
      simp only [Finset.card_empty] at hcard
      subst hcard
      exact ⟨⟨0, rfl⟩, by simp⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hba : σ a ∈ S ∧ σ a ≠ a := hmem a ha
      let b := σ a
      have hb : b ∈ S := hba.1
      have hab : b ≠ a := hba.2
      have hσb : σ b = a := hinv a
      let S' : Finset α := (S.erase a).erase b
      let σ' : Equiv.Perm α := Equiv.swap a b * σ
      have hcard' : S'.card = m - 2 := by
        have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab, hb⟩
        rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hcard]
        omega
      have hm2 : 2 ≤ m := by
        have hsub : ({a, b} : Finset α) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair hab.symm, hcard] at h2
        exact h2
      have hσ'a : σ' a = a := by simp [σ', b]
      have hσ'b : σ' b = b := by simp [σ', hσb]
      have hσ'other : ∀ x, x ≠ a → x ≠ b → σ' x = σ x := by
        intro x hxa hxb
        have h1 : σ x ≠ a := fun h => hxb (by rw [← hinv x, h])
        have h2 : σ x ≠ b := fun h => hxa (σ.injective h)
        simp [σ', Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hsq' : σ' * σ' = 1 := by
        ext x
        by_cases hxa : x = a
        · subst hxa; simp [hσ'a]
        · by_cases hxb : x = b
          · subst hxb; simp [hσ'b]
          · have h1 : σ x ≠ a := fun h => hxb (by rw [← hinv x, h])
            have h2 : σ x ≠ b := fun h => hxa (σ.injective h)
            simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
            rw [hσ'other x hxa hxb, hσ'other (σ x) h1 h2, hinv x]
      have hmem' : ∀ x ∈ S', σ' x ∈ S' ∧ σ' x ≠ x := by
        intro x hx
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hx' := Finset.mem_erase.mp (Finset.mem_erase.mp hx).2
        have hxa : x ≠ a := hx'.1
        have hxS : x ∈ S := hx'.2
        rw [hσ'other x hxa hxb]
        refine ⟨Finset.mem_erase.mpr ⟨fun h => hxa (σ.injective h),
          Finset.mem_erase.mpr ⟨fun h => hxb (by rw [← hinv x, h]), (hmem x hxS).1⟩⟩, (hmem x hxS).2⟩
      have hout' : ∀ x, x ∉ S' → σ' x = x := by
        intro x hx
        by_cases hxa : x = a
        · subst hxa; exact hσ'a
        · by_cases hxb : x = b
          · subst hxb; exact hσ'b
          · have hxS : x ∉ S := fun hS => hx (Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hS⟩⟩)
            rw [hσ'other x hxa hxb]
            exact hout x hxS
      have hlt : m - 2 < m := by omega
      obtain ⟨heven', hsign'⟩ := ih (m - 2) hlt S' σ' hcard' hsq' hmem' hout'
      have heven : Even m := by
        obtain ⟨k, hk⟩ := heven'
        exact ⟨k + 1, by omega⟩
      have hsign_eq : Equiv.Perm.sign σ' = -Equiv.Perm.sign σ := by
        rw [show σ' = Equiv.swap a b * σ from rfl, map_mul, Equiv.Perm.sign_swap hab.symm]
        simp
      have hdiv : m / 2 = (m - 2) / 2 + 1 := by omega
      refine ⟨heven, ?_⟩
      rw [hdiv, pow_succ]
      have hneg : Equiv.Perm.sign σ = -Equiv.Perm.sign σ' := by
        rw [hsign_eq, neg_neg]
      rw [hneg, hsign', mul_neg_one]

private lemma order_90_sylow3_normal {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 90) (P3 : Sylow 3 G) :
    P3.toSubgroup.Normal := by
  have : Fintype G := Fintype.ofFinite G
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  classical
  have h2dvd : 2 ∣ Fintype.card G := by rw [← Nat.card_eq_fintype_card, hG]; decide
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 2 h2dvd
  let φ : G →* Equiv.Perm G := MulAction.toPermHom G G
  let χ : G →* ℤˣ := Equiv.Perm.sign.comp φ
  have htsq : φ t * φ t = 1 := by
    rw [← map_mul]
    have ht2 : t * t = 1 := by
      have := pow_orderOf_eq_one t
      rw [ht, sq] at this
      exact this
    rw [ht2, map_one]
  have hfpf : ∀ x ∈ (Finset.univ : Finset G), φ t x ∈ (Finset.univ : Finset G) ∧ φ t x ≠ x := by
    intro x _
    refine ⟨Finset.mem_univ _, fun h => ?_⟩
    have htx : t * x = x := h
    have ht1 : t = 1 := by simpa using htx
    rw [ht1, orderOf_one] at ht
    omega
  have hcardU : (Finset.univ : Finset G).card = 90 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hG]
  have hsign := (sign_of_involution_on_finset 90 Finset.univ (φ t) hcardU htsq hfpf
    (fun x hx => False.elim (hx (Finset.mem_univ x)))).2
  have hχt : χ t = -1 := by
    change Equiv.Perm.sign (φ t) = -1
    rw [hsign]
    decide
  have hsurj : Function.Surjective χ := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one χ⟩
    · exact ⟨t, hχt⟩
  let H : Subgroup G := χ.ker
  have : H.Normal := χ.normal_ker
  have hidx : H.index = 2 := by
    rw [Subgroup.index_eq_card]
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective χ hsurj).toEquiv]
    exact natCard_int_units
  have hcardH : Nat.card H = 45 := by
    have hm := Subgroup.card_mul_index H
    rw [hidx, hG] at hm
    omega
  have hfac45 : (45 : ℕ).factorization 3 = 2 :=
    nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  have huniq : Subsingleton (Sylow 3 H) :=
    subsingleton_sylow_of_unique_div (by decide : Nat.Prime 3) (fun d hd hmod => by
      have h45 : Nat.card H / 3 ^ (Nat.card H).factorization 3 = 5 := by
        rw [hcardH, hfac45]; decide
      rw [h45] at hd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with rfl | rfl
      · rfl
      · omega)
  exact normal_sylow_of_normal_subgroup (by decide : Nat.Prime 3) H
    (by rw [hidx]; decide) huniq P3

/-! ### Centralizer of an even involution in Perm (Fin 5) has card < 12 -/

private lemma card_centralizer_even_involution_fin5 (σ : Equiv.Perm (Fin 5))
    (hne : σ ≠ 1) (hsq : σ * σ = 1) (heven : Equiv.Perm.sign σ = 1) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin 5) => τ * σ = σ * τ).card < 12 := by
  let F : Finset (Fin 5) := Finset.univ.filter fun x => σ x = x
  let S : Finset (Fin 5) := Finset.univ.filter fun x => σ x ≠ x
  have hinv : ∀ x, σ (σ x) = x := fun x => congrArg (fun f : Equiv.Perm (Fin 5) => f x) hsq
  have hFScard : F.card + S.card = 5 := by
    have hdisj : Disjoint F S := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [F, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hx2 hx1
    have hun : F ∪ S = Finset.univ := by
      ext x; simp [F, S, em]
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
  have hmemS : ∀ x ∈ S, σ x ∈ S ∧ σ x ≠ x := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨fun h => hx (σ.injective h), hx⟩
  have houtS : ∀ x, x ∉ S → σ x = x := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
    exact hx
  obtain ⟨hSeven, hSsign⟩ := sign_of_involution_on_finset S.card S σ rfl hsq hmemS houtS
  have hSne0 : S.card ≠ 0 := by
    intro h0
    apply hne
    apply Equiv.ext
    intro x
    simpa using houtS x (by rw [Finset.card_eq_zero.mp h0]; simp)
  have hScard4 : S.card = 4 := by
    obtain ⟨k, hk⟩ := hSeven
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · have : S.card = 2 := by omega
      rw [this, heven] at hSsign
      norm_num at hSsign
    · omega
  have hFcard1 : F.card = 1 := by omega
  obtain ⟨x0, hx0_eq⟩ := Finset.card_eq_one.mp hFcard1
  have hfix : ∀ x : Fin 5, σ x = x ↔ x = x0 := by
    intro x
    have : x ∈ F ↔ x = x0 := by rw [hx0_eq, Finset.mem_singleton]
    simpa [F] using this
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, haS⟩ := hSne
  have ha_ne_x0 : a ≠ x0 := fun h => (hmemS a haS).2 ((hfix a).mpr h)
  have hσa_ne_a : σ a ≠ a := (hmemS a haS).2
  have hσa_ne_x0 : σ a ≠ x0 := fun h => hσa_ne_a (by
    have h1 := (hfix (σ a)).mpr h
    rw [hinv a] at h1
    exact h1.symm)
  have hSsub : ({a, σ a} : Finset (Fin 5)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact haS
    · exact (hmemS a haS).1
  have hrem_card : (S \ {a, σ a}).card = 2 := by
    have hadd := Finset.card_sdiff_add_card_eq_card hSsub
    rw [hScard4, Finset.card_pair hσa_ne_a.symm] at hadd
    omega
  obtain ⟨c, hcRem⟩ := Finset.card_pos.mp (by omega : 0 < (S \ {a, σ a}).card)
  have hcS : c ∈ S := (Finset.mem_sdiff.mp hcRem).1
  have hc_not : c ∉ ({a, σ a} : Finset (Fin 5)) := (Finset.mem_sdiff.mp hcRem).2
  have hc_ne_a : c ≠ a := fun h => hc_not (by simp [h])
  have hc_ne_σa : c ≠ σ a := fun h => hc_not (by simp [h])
  have hc_ne_x0 : c ≠ x0 := fun h => (hmemS c hcS).2 ((hfix c).mpr h)
  have hσc_ne_c : σ c ≠ c := (hmemS c hcS).2
  have hσc_ne_a : σ c ≠ a := fun h => hc_ne_σa (by rw [← hinv c, h])
  have hσc_ne_σa : σ c ≠ σ a := fun h => hc_ne_a (σ.injective h)
  have hσc_ne_x0 : σ c ≠ x0 := fun h => hσc_ne_c (by
    have h1 := (hfix (σ c)).mpr h
    rw [hinv c] at h1
    exact h1.symm)
  have hcover : ∀ x : Fin 5, x = x0 ∨ x = a ∨ x = σ a ∨ x = c ∨ x = σ c := by
    intro x
    let T : Finset (Fin 5) := {x0, a, σ a, c, σ c}
    have hT5 : T.card = 5 := by
      simp only [T]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hσc_ne_c.symm]
      · simp [hc_ne_σa.symm, hσc_ne_σa.symm]
      · simp [hσa_ne_a.symm, hc_ne_a.symm, hσc_ne_a.symm]
      · simp [ha_ne_x0.symm, hσa_ne_x0.symm, hc_ne_x0.symm, hσc_ne_x0.symm]
    have hTu : T = Finset.univ := Finset.eq_univ_of_card T (by rw [hT5, Fintype.card_fin])
    have hxT : x ∈ T := by rw [hTu]; exact Finset.mem_univ x
    simpa [T] using hxT
  let Cσ := Finset.univ.filter fun τ : Equiv.Perm (Fin 5) => τ * σ = σ * τ
  let B : Finset (Fin 5 × Fin 5) :=
    S.biUnion fun u => (S.filter fun v => v ≠ u ∧ v ≠ σ u).map
      ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩
  have hcardB : B.card ≤ 8 := by
    have hle := Finset.card_biUnion_le (s := S)
      (t := fun u => (S.filter fun v => v ≠ u ∧ v ≠ σ u).map
        ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩)
    refine le_trans hle ?_
    have hsum : ∀ u ∈ S, ((S.filter fun v => v ≠ u ∧ v ≠ σ u).map
        ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩).card ≤ 2 := by
      intro u hu
      rw [Finset.card_map]
      have hsub : S.filter (fun v => v ≠ u ∧ v ≠ σ u) ⊆ S \ {u, σ u} := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        exact ⟨hv.1, fun h => by rcases h with rfl | rfl; exact hv.2.1 rfl; exact hv.2.2 rfl⟩
      have hpair : ({u, σ u} : Finset (Fin 5)) ⊆ S := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hu
        · exact (hmemS u hu).1
      calc (S.filter fun v => v ≠ u ∧ v ≠ σ u).card
          ≤ (S \ {u, σ u}).card := Finset.card_le_card hsub
        _ = 2 := by
            have hadd := Finset.card_sdiff_add_card_eq_card hpair
            rw [hScard4, Finset.card_pair (hmemS u hu).2.symm] at hadd
            omega
    calc ∑ u ∈ S, ((S.filter fun v => v ≠ u ∧ v ≠ σ u).map
            ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩).card
        ≤ ∑ _u ∈ S, 2 := Finset.sum_le_sum hsum
      _ = S.card * 2 := by simp
      _ = 8 := by rw [hScard4]
  have hmap : ∀ τ ∈ Cσ, (τ a, τ c) ∈ B := by
    intro τ hτ
    have hcomm : ∀ x, τ (σ x) = σ (τ x) := fun x =>
      congrArg (fun f : Equiv.Perm (Fin 5) => f x) (Finset.mem_filter.mp hτ).2
    have hτx0 : τ x0 = x0 := (hfix (τ x0)).mp (by rw [← hcomm, (hfix x0).mpr rfl])
    have hτaS : τ a ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; exact ha_ne_x0 (τ.injective (hτx0.symm ▸ (hfix (τ a)).mp h))
    have hτcS : τ c ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; exact hc_ne_x0 (τ.injective (hτx0.symm ▸ (hfix (τ c)).mp h))
    simp only [B, Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter]
    refine ⟨τ a, hτaS, τ c, ⟨hτcS, fun h => hc_ne_a (τ.injective h), fun h => ?_⟩, rfl⟩
    rw [← hcomm] at h
    exact hc_ne_σa (τ.injective h)
  have hinj : Set.InjOn (fun τ : Equiv.Perm (Fin 5) => (τ a, τ c)) (Cσ : Set (Equiv.Perm (Fin 5))) := by
    intro τ₁ h1 τ₂ h2 heq
    have hc1 : ∀ x, τ₁ (σ x) = σ (τ₁ x) := fun x =>
      congrArg (fun f : Equiv.Perm (Fin 5) => f x) (Finset.mem_filter.mp h1).2
    have hc2 : ∀ x, τ₂ (σ x) = σ (τ₂ x) := fun x =>
      congrArg (fun f : Equiv.Perm (Fin 5) => f x) (Finset.mem_filter.mp h2).2
    have haEq : τ₁ a = τ₂ a := (Prod.mk.inj heq).1
    have hcEq : τ₁ c = τ₂ c := (Prod.mk.inj heq).2
    have hx01 : τ₁ x0 = x0 := (hfix (τ₁ x0)).mp (by rw [← hc1, (hfix x0).mpr rfl])
    have hx02 : τ₂ x0 = x0 := (hfix (τ₂ x0)).mp (by rw [← hc2, (hfix x0).mpr rfl])
    apply Equiv.ext
    intro x
    rcases hcover x with rfl | rfl | rfl | rfl | rfl
    · rw [hx01, hx02]
    · exact haEq
    · rw [hc1, hc2, haEq]
    · exact hcEq
    · rw [hc1, hc2, hcEq]
  have hle : Cσ.card ≤ B.card := Finset.card_le_card_of_injOn (fun τ => (τ a, τ c)) hmap hinj
  change Cσ.card < 12
  omega

/-! ### Order 60 with non-normal Sylow 5-subgroup has TI Sylow 2-subgroups -/

private lemma order_60_no_normal_sub {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 60) (P5 : Sylow 5 G) (h5nn : ¬ P5.toSubgroup.Normal) :
    ∀ N : Subgroup G, N.Normal →
      Nat.card N ≠ 2 ∧ Nat.card N ≠ 3 ∧ Nat.card N ≠ 4 ∧
      Nat.card N ≠ 6 ∧ Nat.card N ≠ 10 ∧ Nat.card N ≠ 15 ∧
      Nat.card N ≠ 20 ∧ Nat.card N ≠ 30 := by
  have hf10_5 : (10 : ℕ).factorization 5 = 1 := nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  have hf15_5 : (15 : ℕ).factorization 5 = 1 := nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  have hf20_5 : (20 : ℕ).factorization 5 = 1 := nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  have hf6_3 : (6 : ℕ).factorization 3 = 1 := nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  have hf30_5 : (30 : ℕ).factorization 5 = 1 := nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  have hf30_3 : (30 : ℕ).factorization 3 = 1 := nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  have hf60_3 : (60 : ℕ).factorization 3 = 1 := nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  have h10_15_20 : ∀ N : Subgroup G, N.Normal →
      (Nat.card N = 10 ∨ Nat.card N = 15 ∨ Nat.card N = 20) → False := by
    intro N hN hcard
    have : N.Normal := hN
    have hidx : N.index = 6 ∨ N.index = 4 ∨ N.index = 3 := by
      have hm := Subgroup.card_mul_index N
      rw [hG] at hm
      rcases hcard with h | h | h <;> rw [h] at hm <;> omega
    have hcop : Nat.Coprime 5 N.index := by
      rcases hidx with h | h | h <;> rw [h] <;> decide
    have huniq : Subsingleton (Sylow 5 N) :=
      subsingleton_sylow_of_unique_div (by decide : Nat.Prime 5) (fun d hd hmod => by
        rcases hcard with h | h | h
        · have : Nat.card N / 5 ^ (Nat.card N).factorization 5 = 2 := by rw [h, hf10_5]; decide
          rw [this] at hd; have := Nat.le_of_dvd (by decide) hd; omega
        · have : Nat.card N / 5 ^ (Nat.card N).factorization 5 = 3 := by rw [h, hf15_5]; decide
          rw [this] at hd; have := Nat.le_of_dvd (by decide) hd; omega
        · have : Nat.card N / 5 ^ (Nat.card N).factorization 5 = 4 := by rw [h, hf20_5]; decide
          rw [this] at hd; have := Nat.le_of_dvd (by decide) hd; omega)
    exact h5nn (normal_sylow_of_normal_subgroup (by decide : Nat.Prime 5) N hcop huniq P5)
  have h3 : ∀ N : Subgroup G, N.Normal → Nat.card N = 3 → False := by
    intro N hN hcard
    have : N.Normal := hN
    have hQ : Nat.card (G ⧸ N) = 20 := by
      have hm := Subgroup.card_mul_index N
      rw [hcard, hG, Subgroup.index_eq_card] at hm; omega
    have huniq : Subsingleton (Sylow 5 (G ⧸ N)) :=
      subsingleton_sylow_of_unique_div (by decide : Nat.Prime 5) (fun d hd hmod => by
        have : Nat.card (G ⧸ N) / 5 ^ (Nat.card (G ⧸ N)).factorization 5 = 4 := by rw [hQ, hf20_5]; decide
        rw [this] at hd; have := Nat.le_of_dvd (by decide) hd; omega)
    obtain ⟨K, hKN, hKcard⟩ := pullback_normal_of_quotient_sylow (by decide : Nat.Prime 5) N huniq
    have hK15 : Nat.card K = 15 := by rw [hKcard, hcard, hQ, hf20_5]; decide
    exact h10_15_20 K hKN (Or.inr (Or.inl hK15))
  have h4 : ∀ N : Subgroup G, N.Normal → Nat.card N = 4 → False := by
    intro N hN hcard
    have : N.Normal := hN
    have hQ : Nat.card (G ⧸ N) = 15 := by
      have hm := Subgroup.card_mul_index N
      rw [hcard, hG, Subgroup.index_eq_card] at hm; omega
    have huniq : Subsingleton (Sylow 5 (G ⧸ N)) :=
      subsingleton_sylow_of_unique_div (by decide : Nat.Prime 5) (fun d hd hmod => by
        have : Nat.card (G ⧸ N) / 5 ^ (Nat.card (G ⧸ N)).factorization 5 = 3 := by rw [hQ, hf15_5]; decide
        rw [this] at hd; have := Nat.le_of_dvd (by decide) hd; omega)
    obtain ⟨K, hKN, hKcard⟩ := pullback_normal_of_quotient_sylow (by decide : Nat.Prime 5) N huniq
    have hK20 : Nat.card K = 20 := by rw [hKcard, hcard, hQ, hf15_5]; decide
    exact h10_15_20 K hKN (Or.inr (Or.inr hK20))
  have h6 : ∀ N : Subgroup G, N.Normal → Nat.card N = 6 → False := by
    intro N hN hcard
    have : N.Normal := hN
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hidx : N.index = 10 := by
      have hm := Subgroup.card_mul_index N; rw [hcard, hG] at hm; omega
    have huniq : Subsingleton (Sylow 3 N) :=
      subsingleton_sylow_of_unique_div (by decide : Nat.Prime 3) (fun d hd hmod => by
        have : Nat.card N / 3 ^ (Nat.card N).factorization 3 = 2 := by rw [hcard, hf6_3]; decide
        rw [this] at hd; have := Nat.le_of_dvd (by decide) hd; omega)
    obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 G))
    have hP3N : P3.toSubgroup.Normal :=
      normal_sylow_of_normal_subgroup (by decide : Nat.Prime 3) N (by rw [hidx]; decide) huniq P3
    have hP3c : Nat.card P3.toSubgroup = 3 := by rw [P3.card_eq_multiplicity, hG, hf60_3, pow_one]
    exact h3 P3.toSubgroup hP3N hP3c
  have h30 : ∀ N : Subgroup G, N.Normal → Nat.card N = 30 → False := by
    intro N hN hcard
    have : N.Normal := hN
    have hidx : N.index = 2 := by
      have hm := Subgroup.card_mul_index N; rw [hcard, hG] at hm; omega
    rcases order_30_sylow3_or_sylow5 hcard with h5u | h3u
    · exact h5nn (normal_sylow_of_normal_subgroup (by decide : Nat.Prime 5) N
        (by rw [hidx]; decide) h5u P5)
    · have : Fact (Nat.Prime 3) := ⟨by decide⟩
      obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 G))
      have hP3N : P3.toSubgroup.Normal :=
        normal_sylow_of_normal_subgroup (by decide : Nat.Prime 3) N (by rw [hidx]; decide) h3u P3
      have hP3c : Nat.card P3.toSubgroup = 3 := by rw [P3.card_eq_multiplicity, hG, hf60_3, pow_one]
      exact h3 P3.toSubgroup hP3N hP3c
  have h2 : ∀ N : Subgroup G, N.Normal → Nat.card N = 2 → False := by
    intro N hN hcard
    have : N.Normal := hN
    have hQ : Nat.card (G ⧸ N) = 30 := by
      have hm := Subgroup.card_mul_index N
      rw [hcard, hG, Subgroup.index_eq_card] at hm; omega
    rcases order_30_sylow3_or_sylow5 hQ with h5u | h3u
    · obtain ⟨K, hKN, hKcard⟩ := pullback_normal_of_quotient_sylow (by decide : Nat.Prime 5) N h5u
      have hK10 : Nat.card K = 10 := by rw [hKcard, hcard, hQ, hf30_5]; decide
      exact h10_15_20 K hKN (Or.inl hK10)
    · obtain ⟨K, hKN, hKcard⟩ := pullback_normal_of_quotient_sylow (by decide : Nat.Prime 3) N h3u
      have hK6 : Nat.card K = 6 := by rw [hKcard, hcard, hQ, hf30_3]; decide
      exact h6 K hKN hK6
  intro N hN
  exact ⟨h2 N hN, h3 N hN, h4 N hN, h6 N hN,
    fun h => h10_15_20 N hN (Or.inl h),
    fun h => h10_15_20 N hN (Or.inr (Or.inl h)),
    fun h => h10_15_20 N hN (Or.inr (Or.inr h)),
    h30 N hN⟩

private lemma abelian_of_card_four {K : Type*} [Group K] [Finite K]
    (hK : Nat.card K = 4) : ∀ x y : K, x * y = y * x := by
  by_cases hcyc : ∃ g : K, orderOf g = 4
  · obtain ⟨g, hg⟩ := hcyc
    have htop : Subgroup.zpowers g = ⊤ :=
      subgroup_eq_top_of_natCard_eq _ (by rw [Nat.card_zpowers, hg, hK])
    intro x y
    obtain ⟨kx, hkx⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top x)
    obtain ⟨ky, hky⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top y)
    rw [← hkx, ← hky, ← zpow_add, add_comm, zpow_add]
  · push Not at hcyc
    have hsq : ∀ x : K, x * x = 1 := by
      intro x
      have hd : orderOf x ∣ 4 := hK ▸ orderOf_dvd_natCard x
      have hne4 : orderOf x ≠ 4 := hcyc x
      have h12 : orderOf x = 1 ∨ orderOf x = 2 := by
        obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp
          (show orderOf x ∣ 2 ^ 2 from hd)
        interval_cases k <;> omega
      rcases h12 with h1 | h2
      · rw [orderOf_eq_one_iff.mp h1, mul_one]
      · have := pow_orderOf_eq_one x; rw [h2, sq] at this; exact this
    have hinv : ∀ x : K, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (hsq x)
    intro x y
    calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv x, hinv y]

private lemma order_60_sylow2_ti_of_nonnormal_5 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 60) (P5 : Sylow 5 G) (h5nn : ¬ P5.toSubgroup.Normal)
    (P2 : Sylow 2 G) (g : G) (hg : g ∉ Subgroup.normalizer (P2.toSubgroup : Set G)) :
    conjugateIntersection P2.toSubgroup g = ⊥ := by
  have : Fintype G := Fintype.ofFinite G
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  classical
  have hf60_2 : (60 : ℕ).factorization 2 = 2 := nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  have hf60_3 : (60 : ℕ).factorization 3 = 1 := nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  have hf6_3 : (6 : ℕ).factorization 3 = 1 := nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  by_contra hne
  obtain ⟨z, hz_mem, hz1⟩ : ∃ z, z ∈ conjugateIntersection P2.toSubgroup g ∧ z ≠ 1 := by
    by_contra h
    push Not at h
    apply hne
    ext x
    simp only [Subgroup.mem_bot]
    exact ⟨fun hx => h x hx, fun hx => hx ▸ (conjugateIntersection P2.toSubgroup g).one_mem⟩
  have hP2c : Nat.card P2.toSubgroup = 4 := by
    rw [P2.card_eq_multiplicity, hG, hf60_2]; decide
  let Q : Subgroup G := P2.toSubgroup.map (MulAut.conj g⁻¹).toMonoidHom
  have hQc : Nat.card Q = 4 := by
    rw [← hP2c]
    exact (Nat.card_congr (Subgroup.equivMapOfInjective P2.toSubgroup _ (MulAut.conj g⁻¹).injective).toEquiv).symm
  have hQne : Q ≠ P2.toSubgroup := fun h => hg ((mem_normalizer_iff_conj_eq P2.toSubgroup g).mpr h)
  have hP2_ab : ∀ x ∈ P2.toSubgroup, ∀ y ∈ P2.toSubgroup, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (abelian_of_card_four hP2c ⟨x, hx⟩ ⟨y, hy⟩)
  have hQ_ab : ∀ x ∈ Q, ∀ y ∈ Q, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (abelian_of_card_four hQc ⟨x, hx⟩ ⟨y, hy⟩)
  have hzP2 : z ∈ P2.toSubgroup := hz_mem.1
  have hzQ : z ∈ Q := hz_mem.2
  let H : Subgroup G := Subgroup.centralizer ({z} : Set G)
  have hP2H : P2.toSubgroup ≤ H := fun x hx =>
    Subgroup.mem_centralizer_iff.mpr fun w hw => by
      rw [Set.mem_singleton_iff.mp hw]
      exact (hP2_ab x hx z hzP2).symm
  have hQH : Q ≤ H := fun x hx =>
    Subgroup.mem_centralizer_iff.mpr fun w hw => by
      rw [Set.mem_singleton_iff.mp hw]
      exact (hQ_ab x hx z hzQ).symm
  have hzH : z ∈ H := hP2H hzP2
  have hordz : orderOf z = 2 := by
    have hd : orderOf z ∣ 4 := by
      have h1 : orderOf (⟨z, hzP2⟩ : P2.toSubgroup) ∣ Nat.card P2.toSubgroup :=
        orderOf_dvd_natCard (⟨z, hzP2⟩ : P2.toSubgroup)
      rw [orderOf_subtype, hP2c] at h1
      exact h1
    have h4 : orderOf z ≠ 4 := by
      intro h4
      have hzp : Subgroup.zpowers z = P2.toSubgroup :=
        subgroup_eq_of_le_of_natCard_ge (Subgroup.zpowers_le.mpr hzP2)
          (by rw [Nat.card_zpowers, h4, hP2c])
      have hzpQ : Subgroup.zpowers z = Q :=
        subgroup_eq_of_le_of_natCard_ge (Subgroup.zpowers_le.mpr hzQ)
          (by rw [Nat.card_zpowers, h4, hQc])
      exact hQne (hzpQ.symm.trans hzp)
    have h1 : orderOf z ≠ 1 := fun h1 => hz1 (orderOf_eq_one_iff.mp h1)
    rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp (show orderOf z ∣ 2 ^ 2 from hd) with ⟨k, hk, hkeq⟩
    interval_cases k <;> omega
  have h4H : 4 ∣ Nat.card H := by
    rw [← hP2c]; exact Subgroup.card_dvd_of_le hP2H
  have hH60 : Nat.card H ∣ 60 := by
    rw [← hG]; exact Subgroup.card_subgroup_dvd_card H
  have hHgt4 : 4 < Nat.card H := by
    by_contra hle
    have hH4 : Nat.card H = 4 := le_antisymm (not_lt.mp hle) (Nat.le_of_dvd Nat.card_pos h4H)
    have h1 := subgroup_eq_of_le_of_natCard_ge hP2H (by rw [hH4, hP2c])
    have h2 := subgroup_eq_of_le_of_natCard_ge hQH (by rw [hH4, hQc])
    exact hQne (h2.trans h1.symm)
  have hHcases : Nat.card H = 12 ∨ Nat.card H = 20 ∨ Nat.card H = 60 := by
    obtain ⟨m, hm⟩ := h4H
    have hm15 : m ∣ 15 := by
      obtain ⟨r, hr⟩ := hH60
      rw [hm] at hr
      exact ⟨r, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by linarith)⟩
    have hm_gt1 : 1 < m := by omega
    have hm_le : m ≤ 15 := Nat.le_of_dvd (by decide) hm15
    have hm_cases : m = 3 ∨ m = 5 ∨ m = 15 := by
      have : ∀ k ≤ 15, 1 < k → k ∣ 15 → k = 3 ∨ k = 5 ∨ k = 15 := by decide
      exact this m hm_le hm_gt1 hm15
    rcases hm_cases with rfl | rfl | rfl <;> omega
  have hno := order_60_no_normal_sub hG P5 h5nn
  rcases hHcases with hH12 | hH20 | hH60eq
  · have hidxH : H.index = 5 := by
      have hm := Subgroup.card_mul_index H; rw [hH12, hG] at hm; omega
    let ψ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
    let N : Subgroup G := ψ.ker
    have : N.Normal := ψ.normal_ker
    have hNH : N ≤ H := by
      intro x hx
      have h1 : ψ x (QuotientGroup.mk (1 : G) : G ⧸ H) = QuotientGroup.mk (1 : G) := by
        rw [MonoidHom.mem_ker.mp hx]; rfl
      change (QuotientGroup.mk (x * 1) : G ⧸ H) = QuotientGroup.mk (1 : G) at h1
      rw [mul_one, QuotientGroup.eq] at h1
      simpa using h1
    have hNdvd : Nat.card N ∣ 12 := by
      rw [← hH12]; exact Subgroup.card_dvd_of_le hNH
    have hN12_false : Nat.card N ≠ 12 := by
      intro hN12
      have hNH_eq : N = H := subgroup_eq_of_le_of_natCard_ge hNH (by rw [hN12, hH12])
      let zN : N := ⟨z, hNH_eq ▸ hzH⟩
      let Z : Subgroup N := Subgroup.zpowers zN
      have hZnorm : Z.Normal := ⟨fun w hw g => by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
        have hzcomm : g.val * z = z * g.val := by
          have hgH : g.val ∈ H := hNH g.2
          exact (Subgroup.mem_centralizer_iff.mp hgH z (Set.mem_singleton z)).symm
        have hzg : g * zN = zN * g := Subtype.ext hzcomm
        have hzk : g * zN ^ k * g⁻¹ = zN ^ k := by
          have : g * zN ^ k = zN ^ k * g := Commute.zpow_right hzg k
          rw [this, mul_inv_cancel_right]
        rw [hzk]
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩
      have : Z.Normal := hZnorm
      have hZcard : Nat.card Z = 2 := by
        rw [Nat.card_zpowers, orderOf_subtype, hordz]
      have hNZ6 : Nat.card (N ⧸ Z) = 6 := by
        have hm := Subgroup.card_mul_index Z
        rw [hZcard, hN12, Subgroup.index_eq_card] at hm; omega
      have huniqQ : Subsingleton (Sylow 3 (N ⧸ Z)) :=
        subsingleton_sylow_of_unique_div (by decide : Nat.Prime 3) (fun d hd hmod => by
          have : Nat.card (N ⧸ Z) / 3 ^ (Nat.card (N ⧸ Z)).factorization 3 = 2 := by rw [hNZ6, hf6_3]; decide
          rw [this] at hd; have := Nat.le_of_dvd (by decide) hd; omega)
      obtain ⟨M, hMN, hMcard⟩ := pullback_normal_of_quotient_sylow (by decide : Nat.Prime 3) Z huniqQ
      have hM6 : Nat.card M = 6 := by rw [hMcard, hZcard, hNZ6, hf6_3]; decide
      have hMidx : M.index = 2 := by
        have hm := Subgroup.card_mul_index M; rw [hM6, hN12] at hm; omega
      have huniqM : Subsingleton (Sylow 3 M) :=
        subsingleton_sylow_of_unique_div (by decide : Nat.Prime 3) (fun d hd hmod => by
          have : Nat.card M / 3 ^ (Nat.card M).factorization 3 = 2 := by rw [hM6, hf6_3]; decide
          rw [this] at hd; have := Nat.le_of_dvd (by decide) hd; omega)
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      have huniqN : Subsingleton (Sylow 3 N) := by
        obtain ⟨R0⟩ := (inferInstance : Nonempty (Sylow 3 N))
        have hR0N : R0.toSubgroup.Normal :=
          normal_sylow_of_normal_subgroup (by decide : Nat.Prime 3) M (by rw [hMidx]; decide) huniqM R0
        exact sylow_subsingleton_of_normal R0 hR0N
      obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 G))
      have hNidx : N.index = 5 := by
        have hm := Subgroup.card_mul_index N; rw [hN12, hG] at hm; omega
      have hP3N : P3.toSubgroup.Normal :=
        normal_sylow_of_normal_subgroup (by decide : Nat.Prime 3) N (by rw [hNidx]; decide) huniqN P3
      have hP3c : Nat.card P3.toSubgroup = 3 := by rw [P3.card_eq_multiplicity, hG, hf60_3, pow_one]
      exact (hno P3.toSubgroup hP3N).2.1 hP3c
    have hN1 : Nat.card N = 1 := by
      have hNle : Nat.card N ≤ 12 := Nat.le_of_dvd (by decide) hNdvd
      have hNpos : 0 < Nat.card N := Nat.card_pos
      have hNbad := hno N inferInstance
      have hcases : ∀ k ≤ 12, 0 < k → k ∣ 12 → k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 12 := by decide
      rcases hcases (Nat.card N) hNle hNpos hNdvd with h | h | h | h | h | h
      · exact h
      · exact False.elim (hNbad.1 h)
      · exact False.elim (hNbad.2.1 h)
      · exact False.elim (hNbad.2.2.1 h)
      · exact False.elim (hNbad.2.2.2.1 h)
      · exact False.elim (hN12_false h)
    have hψinj : Function.Injective ψ := by
      rw [← MonoidHom.ker_eq_bot_iff]
      exact subgroup_eq_bot_of_natCard_eq_one N hN1
    have hGH5 : Fintype.card (G ⧸ H) = 5 := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidxH]
    let e : (G ⧸ H) ≃ Fin 5 := Fintype.equivFinOfCardEq hGH5
    let ψ5 : G →* Equiv.Perm (Fin 5) :=
      { toFun := fun g => Equiv.permCongr e (ψ g)
        map_one' := by
          apply Equiv.ext; intro x
          simp [Equiv.permCongr_apply, map_one]
        map_mul' := fun a b => by
          apply Equiv.ext; intro x
          simp [Equiv.permCongr_apply, map_mul] }
    have hψ5inj : Function.Injective ψ5 := fun a b h =>
      hψinj ((Equiv.permCongr e).injective h)
    have heven : Equiv.Perm.sign (ψ5 z) = 1 := by
      let χ : G →* ℤˣ := Equiv.Perm.sign.comp ψ5
      by_contra hne1
      have hχz : χ z = -1 := by
        rcases Int.units_eq_one_or (χ z) with h1 | hm1
        · exact False.elim (hne1 h1)
        · exact hm1
      have hsurj : Function.Surjective χ := fun u => by
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, map_one χ⟩
        · exact ⟨z, hχz⟩
      have hidxK : χ.ker.index = 2 := by
        rw [Subgroup.index_eq_card]
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective χ hsurj).toEquiv]
        exact natCard_int_units
      have hcardK : Nat.card χ.ker = 30 := by
        have hm := Subgroup.card_mul_index χ.ker; rw [hidxK, hG] at hm; omega
      exact (hno χ.ker χ.normal_ker).2.2.2.2.2.2.2 hcardK
    have hσne1 : ψ5 z ≠ 1 := fun h => hz1 (hψ5inj (h.trans (map_one ψ5).symm))
    have hσsq : ψ5 z * ψ5 z = 1 := by
      rw [← map_mul]
      have hz2 : z * z = 1 := by
        have := pow_orderOf_eq_one z; rw [hordz, sq] at this; exact this
      rw [hz2, map_one]
    let Cσ := Finset.univ.filter fun τ : Equiv.Perm (Fin 5) => τ * ψ5 z = ψ5 z * τ
    have hlt12 : Cσ.card < 12 := card_centralizer_even_involution_fin5 (ψ5 z) hσne1 hσsq heven
    have hHle : (Finset.univ : Finset H).card ≤ Cσ.card := by
      refine Finset.card_le_card_of_injOn (fun x : H => ψ5 x.val) (fun x _ => ?_)
        (fun x _ y _ h => Subtype.ext (hψ5inj h))
      simp only [Cσ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← map_mul, ← map_mul]
      have hx := Subgroup.mem_centralizer_iff.mp x.2 z (Set.mem_singleton z)
      rw [hx]
    have hHfin : (Finset.univ : Finset H).card = 12 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hH12]
    omega
  · have hidxH : H.index = 3 := by
      have hm := Subgroup.card_mul_index H; rw [hH20, hG] at hm; omega
    let ψ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
    let N : Subgroup G := ψ.ker
    have : N.Normal := ψ.normal_ker
    have hNH : N ≤ H := by
      intro x hx
      have h1 : ψ x (QuotientGroup.mk (1 : G) : G ⧸ H) = QuotientGroup.mk (1 : G) := by
        rw [MonoidHom.mem_ker.mp hx]; rfl
      change (QuotientGroup.mk (x * 1) : G ⧸ H) = QuotientGroup.mk (1 : G) at h1
      rw [mul_one, QuotientGroup.eq] at h1
      simpa using h1
    have hidx6 : N.index ∣ 6 := by
      have h1 : N.index ∣ Nat.card (Equiv.Perm (G ⧸ H)) := by
        rw [Subgroup.index_eq_card]
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv]
        exact Subgroup.card_subgroup_dvd_card ψ.range
      have hperm : Nat.card (Equiv.Perm (G ⧸ H)) = 6 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
          ← Subgroup.index_eq_card, hidxH]
        decide
      rwa [hperm] at h1
    have hNmul : Nat.card N * N.index = 60 := by
      rw [← hG]; exact Subgroup.card_mul_index N
    have hNdvd20 : Nat.card N ∣ 20 := by rw [← hH20]; exact Subgroup.card_dvd_of_le hNH
    have hN10_20 : Nat.card N = 10 ∨ Nat.card N = 20 := by
      have hle6 : N.index ≤ 6 := Nat.le_of_dvd (by decide) hidx6
      have hpos : 0 < N.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      rcases (show N.index = 1 ∨ N.index = 2 ∨ N.index = 3 ∨ N.index = 4 ∨
          N.index = 5 ∨ N.index = 6 by omega) with h | h | h | h | h | h
      · rw [h] at hNmul; have : Nat.card N = 60 := by omega
        rw [this] at hNdvd20; exact absurd hNdvd20 (by decide)
      · rw [h] at hNmul; have : Nat.card N = 30 := by omega
        rw [this] at hNdvd20; exact absurd hNdvd20 (by decide)
      · rw [h] at hNmul; exact Or.inr (by omega)
      · rw [h] at hNmul; have : Nat.card N = 15 := by omega
        rw [this] at hNdvd20; exact absurd hNdvd20 (by decide)
      · rw [h] at hNmul; have : Nat.card N = 12 := by omega
        rw [this] at hNdvd20; exact absurd hNdvd20 (by decide)
      · rw [h] at hNmul; exact Or.inl (by omega)
    rcases hN10_20 with h10 | h20
    · exact (hno N inferInstance).2.2.2.2.1 h10
    · exact (hno N inferInstance).2.2.2.2.2.2.1 h20
  · have hHtop : H = ⊤ := subgroup_eq_top_of_natCard_eq H (by rw [hH60eq, hG])
    let Z : Subgroup G := Subgroup.zpowers z
    have hZnorm : Z.Normal := ⟨fun w hw g => by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      have hgH : g ∈ H := by rw [hHtop]; trivial
      have hgz : g * z = z * g := (Subgroup.mem_centralizer_iff.mp hgH z (Set.mem_singleton z)).symm
      have hgk : g * z ^ k * g⁻¹ = z ^ k := by
        rw [Commute.zpow_right hgz k, mul_inv_cancel_right]
      rw [hgk]
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩
    have hZc : Nat.card Z = 2 := by rw [Nat.card_zpowers, hordz]
    exact (hno Z hZnorm).1 hZc

/-! ### Order 12 with normal Sylow 3-subgroup has no pair of trivially intersecting Sylow 2-subgroups -/

private lemma order_12_normal3_no_disjoint_sylow2 {H : Type*} [Group H] [Finite H]
    (hH : Nat.card H = 12) (P3 : Subgroup H) [P3.Normal] (hP3c : Nat.card P3 = 3)
    (P2 : Sylow 2 H) (y : H) :
    conjugateIntersection P2.toSubgroup y ≠ ⊥ := by
  have : Fintype H := Fintype.ofFinite H
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  classical
  have hf12_2 : (12 : ℕ).factorization 2 = 2 := nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  let T := {u : P3 // u ≠ 1}
  have hTcard : Nat.card T = 2 := by
    have hP3f : Fintype.card P3 = 3 := by rw [← Nat.card_eq_fintype_card, hP3c]
    have hfilt : (Finset.univ.filter fun u : P3 => u ≠ 1).card = 2 := by
      have : (Finset.univ.filter fun u : P3 => u ≠ 1) = Finset.univ.erase 1 := by
        ext u; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, hP3f]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hfilt
  let act : H →* Equiv.Perm T :=
    { toFun := fun g =>
        { toFun := fun ⟨⟨u, hu⟩, hne⟩ =>
            ⟨⟨g * u * g⁻¹, Subgroup.Normal.conj_mem ‹P3.Normal› u hu g⟩, fun h => hne (Subtype.ext (by
              have h1 : g * u * g⁻¹ = 1 := congrArg Subtype.val h
              have := congrArg (fun x => g⁻¹ * x * g) h1
              simpa [mul_assoc] using this))⟩
          invFun := fun ⟨⟨u, hu⟩, hne⟩ =>
            ⟨⟨g⁻¹ * u * g, by simpa using Subgroup.Normal.conj_mem ‹P3.Normal› u hu g⁻¹⟩, fun h => hne (Subtype.ext (by
              have h1 : g⁻¹ * u * g = 1 := congrArg Subtype.val h
              have := congrArg (fun x => g * x * g⁻¹) h1
              simpa [mul_assoc] using this))⟩
          left_inv := fun ⟨⟨u, _⟩, _⟩ => Subtype.ext (Subtype.ext (by group))
          right_inv := fun ⟨⟨u, _⟩, _⟩ => Subtype.ext (Subtype.ext (by group)) }
      map_one' := by
        apply Equiv.ext
        rintro ⟨⟨u, _⟩, _⟩
        apply Subtype.ext; apply Subtype.ext; simp
      map_mul' := fun a b => by
        apply Equiv.ext
        rintro ⟨⟨u, _⟩, _⟩
        apply Subtype.ext; apply Subtype.ext
        change (a * b) * u * (a * b)⁻¹ = a * (b * u * b⁻¹) * a⁻¹
        group }
  let C : Subgroup H := act.ker
  have : C.Normal := act.normal_ker
  have hCcomm : ∀ c ∈ C, ∀ u ∈ P3, c * u = u * c := by
    intro c hc u hu
    by_cases hu1 : u = 1
    · subst hu1; simp
    · have h1 := congrArg (fun f : Equiv.Perm T => (f ⟨⟨u, hu⟩, fun h => hu1 (congrArg Subtype.val h)⟩).val.val)
        (MonoidHom.mem_ker.mp hc)
      change c * u * c⁻¹ = u at h1
      calc c * u = (c * u * c⁻¹) * c := by group
        _ = u * c := by rw [h1]
  have hCidx : C.index ∣ 2 := by
    have h1 : C.index ∣ Nat.card (Equiv.Perm T) := by
      rw [Subgroup.index_eq_card]
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange act).toEquiv]
      exact Subgroup.card_subgroup_dvd_card act.range
    have hperm : Nat.card (Equiv.Perm T) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hTcard]
      decide
    rwa [hperm] at h1
  have hCcases : Nat.card C = 12 ∨ Nat.card C = 6 := by
    have hm := Subgroup.card_mul_index C
    rw [hH] at hm
    have hle : C.index ≤ 2 := Nat.le_of_dvd (by decide) hCidx
    have hpos : 0 < C.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    rcases (show C.index = 1 ∨ C.index = 2 by omega) with h1 | h2
    · rw [h1] at hm; left; omega
    · rw [h2] at hm; right; omega
  have hP2c : Nat.card P2.toSubgroup = 4 := by rw [P2.card_eq_multiplicity, hH, hf12_2]; decide
  rcases hCcases with hC12 | hC6
  · have hCtop : C = ⊤ := subgroup_eq_top_of_natCard_eq C (by rw [hC12, hH])
    have hP3N : P3 ≤ Subgroup.normalizer (P2.toSubgroup : Set H) := by
      intro u hu
      rw [Subgroup.mem_normalizer_iff]
      intro x
      have hxC : x ∈ C := by rw [hCtop]; trivial
      have hcomm := (hCcomm x hxC u hu).symm
      have : u * x * u⁻¹ = x := by rw [hcomm, mul_inv_cancel_right]
      rw [this]
    have hP2N : P2.toSubgroup ≤ Subgroup.normalizer (P2.toSubgroup : Set H) := Subgroup.le_normalizer
    have h4 : 4 ∣ Nat.card (Subgroup.normalizer (P2.toSubgroup : Set H)) := by
      rw [← hP2c]; exact Subgroup.card_dvd_of_le hP2N
    have h3 : 3 ∣ Nat.card (Subgroup.normalizer (P2.toSubgroup : Set H)) := by
      rw [← hP3c]; exact Subgroup.card_dvd_of_le hP3N
    have h12 : 12 ∣ Nat.card (Subgroup.normalizer (P2.toSubgroup : Set H)) :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4 h3
    have hNtop : Subgroup.normalizer (P2.toSubgroup : Set H) = ⊤ :=
      subgroup_eq_top_of_natCard_eq _ (le_antisymm
        (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _))
        (by rw [hH]; exact Nat.le_of_dvd Nat.card_pos h12))
    have hyeq : conjugateIntersection P2.toSubgroup y = P2.toSubgroup :=
      (conjInter_eq_self_iff P2.toSubgroup y).mpr (by rw [hNtop]; trivial)
    intro hbot
    rw [hyeq] at hbot
    have : Nat.card P2.toSubgroup = 1 := by rw [hbot]; simp
    omega
  · have hP3C : P3 ≤ C := by
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      have hcyc : IsCyclic P3 := isCyclic_of_prime_card (p := 3) hP3c
      obtain ⟨gen, hgen⟩ := hcyc.exists_generator
      intro u hu
      rw [MonoidHom.mem_ker]
      apply Equiv.ext
      rintro ⟨⟨v, hv⟩, _⟩
      apply Subtype.ext; apply Subtype.ext
      change u * v * u⁻¹ = v
      obtain ⟨ku, hku⟩ := Subgroup.mem_zpowers_iff.mp (hgen ⟨u, hu⟩)
      obtain ⟨kv, hkv⟩ := Subgroup.mem_zpowers_iff.mp (hgen ⟨v, hv⟩)
      have hcomm : (⟨u, hu⟩ : P3) * ⟨v, hv⟩ = ⟨v, hv⟩ * ⟨u, hu⟩ := by
        rw [← hku, ← hkv, ← zpow_add, add_comm, zpow_add]
      have hcomm' : u * v = v * u := congrArg Subtype.val hcomm
      rw [hcomm', mul_inv_cancel_right]
    have h2C : 2 ∣ Fintype.card C := by rw [← Nat.card_eq_fintype_card, hC6]; decide
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 2 h2C
    have hCab : ∀ a b : C, a * b = b * a := by
      let K : Subgroup C := Subgroup.zpowers t
      let P3C : Subgroup C := P3.subgroupOf C
      have hKc : Nat.card K = 2 := by rw [Nat.card_zpowers, ht]
      have hP3Cc : Nat.card P3C = 3 := by rw [natCard_subgroupOf_of_le hP3C, hP3c]
      have hKinter : K ⊓ P3C = ⊥ := by
        have hd1 : Nat.card (K ⊓ P3C : Subgroup C) ∣ 2 := by
          rw [← hKc]; exact Subgroup.card_dvd_of_le inf_le_left
        have hd2 : Nat.card (K ⊓ P3C : Subgroup C) ∣ 3 := by
          rw [← hP3Cc]; exact Subgroup.card_dvd_of_le inf_le_right
        exact subgroup_eq_bot_of_natCard_eq_one _ (Nat.dvd_one.mp (Nat.dvd_gcd hd1 hd2))
      have hprod : ∀ x : C, ∃ a ∈ K, ∃ b ∈ P3C, x = a * b := by
        let f : K × P3C → C := fun p => p.1.val * p.2.val
        have hinj : Function.Injective f := by
          intro ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩ heq
          have h1 : a2⁻¹ * a1 = b2 * b1⁻¹ := by
            have : a1 * b1 = a2 * b2 := heq
            calc a2⁻¹ * a1 = a2⁻¹ * (a1 * b1) * b1⁻¹ := by group
              _ = a2⁻¹ * (a2 * b2) * b1⁻¹ := by rw [this]
              _ = b2 * b1⁻¹ := by group
          have hmem : a2⁻¹ * a1 ∈ K ⊓ P3C :=
            ⟨K.mul_mem (K.inv_mem ha2) ha1, h1 ▸ P3C.mul_mem hb2 (P3C.inv_mem hb1)⟩
          rw [hKinter, Subgroup.mem_bot] at hmem
          have haeq : a1 = a2 := (eq_of_inv_mul_eq_one hmem).symm
          have hbeq : b1 = b2 := by
            rw [hmem] at h1
            exact (eq_of_mul_inv_eq_one h1.symm).symm
          exact Prod.ext (Subtype.ext haeq) (Subtype.ext hbeq)
        have hcardeq : Fintype.card (K × P3C) = Fintype.card C := by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, hKc, hP3Cc, hC6]
        have hsurj : Function.Surjective f :=
          ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcardeq⟩).2
        intro x
        obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩ := hsurj x
        exact ⟨a, ha, b, hb, rfl⟩
      have hP3C_comm : ∀ x : C, ∀ b ∈ P3C, x * b = b * x := fun x b hb =>
        Subtype.ext (hCcomm x.val x.2 b.val hb)
      have hK_comm : ∀ a1 ∈ K, ∀ a2 ∈ K, a1 * a2 = a2 * a1 := by
        intro a1 ha1 a2 ha2
        obtain ⟨k1, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha1
        obtain ⟨k2, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha2
        rw [← zpow_add, add_comm, zpow_add]
      intro x y
      obtain ⟨a1, ha1, b1, hb1, rfl⟩ := hprod x
      obtain ⟨a2, ha2, b2, hb2, rfl⟩ := hprod y
      calc (a1 * b1) * (a2 * b2) = a1 * (b1 * a2) * b2 := by group
        _ = a1 * (a2 * b1) * b2 := by rw [hP3C_comm a2 b1 hb1]
        _ = (a1 * a2) * (b1 * b2) := by group
        _ = (a2 * a1) * (b2 * b1) := by rw [hK_comm a1 ha1 a2 ha2, hP3C_comm b1 b2 hb2]
        _ = a2 * (a1 * b2) * b1 := by group
        _ = a2 * (b2 * a1) * b1 := by rw [hP3C_comm a1 b2 hb2]
        _ = (a2 * b2) * (a1 * b1) := by group
    have ht_uniq : ∀ x : C, orderOf x = 2 → x = t := by
      intro x hx
      by_contra hne
      let L : Subgroup C := Subgroup.zpowers t ⊔ Subgroup.zpowers x
      have hsub_t : Subgroup.zpowers t ≤ L := le_sup_left
      have hsub_x : Subgroup.zpowers x ≤ L := le_sup_right
      have h2L : 2 ∣ Nat.card L := by
        have := Subgroup.card_dvd_of_le hsub_t
        rwa [Nat.card_zpowers, ht] at this
      have hLgt2 : 2 < Nat.card L := by
        by_contra hle
        have hL2 : Nat.card L = 2 := le_antisymm (not_lt.mp hle) (Nat.le_of_dvd Nat.card_pos h2L)
        have h1 : Subgroup.zpowers t = L :=
          subgroup_eq_of_le_of_natCard_ge hsub_t (by rw [hL2, Nat.card_zpowers, ht])
        have hx_in : x ∈ Subgroup.zpowers t := h1 ▸ hsub_x (Subgroup.mem_zpowers x)
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx_in
        have ht2 : t ^ (2 : ℤ) = 1 := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, ← ht, pow_orderOf_eq_one]
        have hmod : t ^ k = t ^ (k % 2) := by
          have hdiv : 2 * (k / 2) + k % 2 = k := by omega
          conv_lhs => rw [← hdiv]
          rw [zpow_add, zpow_mul, ht2, one_zpow, one_mul]
        rw [hmod] at hk
        have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases hcases with h0 | h1'
        · rw [h0, zpow_zero] at hk
          rw [← hk, orderOf_one] at hx; omega
        · rw [h1', zpow_one] at hk
          exact hne hk.symm
      have hLle4 : Nat.card L ≤ 4 := by
        let S4 : Finset C := {1, t, x, t * x}
        have hLsub : ∀ w : L, w.val ∈ S4 := by
          intro ⟨w, hw⟩
          have ht2 : t * t = 1 := by have := pow_orderOf_eq_one t; rw [ht, sq] at this; exact this
          have hx2 : x * x = 1 := by have := pow_orderOf_eq_one x; rw [hx, sq] at this; exact this
          have htx : x * t = t * x := hCab x t
          let M : Subgroup C :=
            { carrier := (S4 : Set C)
              mul_mem' := fun {a b} ha hb => by
                simp only [S4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                  Set.mem_singleton_iff] at ha hb ⊢
                rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
                · left; simp
                · right; left; simp
                · right; right; left; simp
                · right; right; right; simp
                · right; left; simp
                · left; exact ht2
                · right; right; right; rfl
                · right; right; left; rw [← mul_assoc, ht2, one_mul]
                · right; right; left; simp
                · right; right; right; exact htx
                · left; exact hx2
                · right; left; rw [← mul_assoc, htx, mul_assoc, hx2, mul_one]
                · right; right; right; simp
                · right; right; left; rw [mul_assoc, htx, ← mul_assoc, ht2, one_mul]
                · right; left; rw [mul_assoc, hx2, mul_one]
                · left; rw [mul_assoc, ← mul_assoc x t x, htx, mul_assoc, hx2, mul_one, ht2]
              one_mem' := by simp [S4]
              inv_mem' := fun {a} ha => by
                simp only [S4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                  Set.mem_singleton_iff] at ha ⊢
                rcases ha with rfl | rfl | rfl | rfl
                · left; simp
                · right; left; exact inv_eq_of_mul_eq_one_right ht2
                · right; right; left; exact inv_eq_of_mul_eq_one_right hx2
                · right; right; right
                  exact inv_eq_of_mul_eq_one_right (by rw [mul_assoc, ← mul_assoc x t x, htx, mul_assoc, hx2, mul_one, ht2]) }
          have hLM : L ≤ M := sup_le (Subgroup.zpowers_le.mpr (by simp [M, S4]))
            (Subgroup.zpowers_le.mpr (by simp [M, S4]))
          exact hLM hw
        have hinj : Function.Injective (fun w : L => (⟨w.val, hLsub w⟩ : S4)) :=
          fun ⟨a, _⟩ ⟨b, _⟩ h => Subtype.ext (by simpa using congrArg Subtype.val h)
        calc Nat.card L ≤ Nat.card S4 := Nat.card_le_card_of_injective _ hinj
          _ = S4.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
          _ ≤ 4 := by
            simp only [S4]
            exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
              (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
                (le_trans (Finset.card_insert_le _ _) (by simp)))))
      have hLdvd : Nat.card L ∣ 6 := by rw [← hC6]; exact Subgroup.card_subgroup_dvd_card L
      have hL4 : Nat.card L = 4 := by obtain ⟨r, hr⟩ := h2L; omega
      rw [hL4] at hLdvd
      exact absurd hLdvd (by decide)
    have ht_cent : ∀ g : H, g * t.val * g⁻¹ = t.val := by
      intro g
      have hgC : g * t.val * g⁻¹ ∈ C := Subgroup.Normal.conj_mem ‹C.Normal› t.val t.2 g
      let t' : C := ⟨g * t.val * g⁻¹, hgC⟩
      have hord' : orderOf t' = 2 := by
        rw [orderOf_subtype]
        have hconj : orderOf (g * t.val * g⁻¹) = orderOf t.val := by
          have := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective t.val
          simpa [MulAut.conj_apply] using this
        rw [hconj, ← orderOf_subtype t, ht]
      exact congrArg Subtype.val (ht_uniq t' hord')
    have ht_ne1 : t.val ≠ 1 := fun h => by
      have : t = 1 := Subtype.ext h
      rw [this, orderOf_one] at ht; omega
    have hZ_pg : IsPGroup 2 (Subgroup.zpowers t.val) :=
      IsPGroup.of_card (by rw [Nat.card_zpowers, ← orderOf_subtype t, ht]; exact (pow_one 2).symm)
    obtain ⟨Q, hQle⟩ := hZ_pg.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H Q P2
    have ht_in_P2 : t.val ∈ P2.toSubgroup := by
      have h1 : t.val ∈ Q.toSubgroup := hQle (Subgroup.mem_zpowers t.val)
      have h2 : g * t.val * g⁻¹ ∈ (g • Q).toSubgroup := by
        change g * t.val * g⁻¹ ∈ Q.toSubgroup.map (MulAut.conj g).toMonoidHom
        exact Subgroup.mem_map.mpr ⟨t.val, h1, by simp [MulAut.conj_apply]⟩
      rw [hg, ht_cent g] at h2
      exact h2
    have ht_in_conj : t.val ∈ conjugateIntersection P2.toSubgroup y := by
      rw [mem_conjInter_iff]
      exact ⟨ht_in_P2, by rw [ht_cent y]; exact ht_in_P2⟩
    intro hbot
    rw [hbot, Subgroup.mem_bot] at ht_in_conj
    exact ht_ne1 ht_in_conj

/-! ### The {2, 3} simultaneous minimal intersection solver (for |G| = 60 with P5 ◁ G, and |G| = 84) -/

private lemma solve_two_three {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 60 ∨ Nat.card G = 84)
    (P2 : Sylow 2 G) (P3 : Sylow 3 G)
    (h2nn : ¬ P2.toSubgroup.Normal) (h3nn : ¬ P3.toSubgroup.Normal) :
    ∃ x : G,
      (∀ g : G, ¬ conjugateIntersection P2.toSubgroup g < conjugateIntersection P2.toSubgroup x) ∧
      (∀ g : G, ¬ conjugateIntersection P3.toSubgroup g < conjugateIntersection P3.toSubgroup x) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hf60_2 : (60 : ℕ).factorization 2 = 2 := nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  have hf60_3 : (60 : ℕ).factorization 3 = 1 := nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  have hf84_2 : (84 : ℕ).factorization 2 = 2 := nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  have hf84_3 : (84 : ℕ).factorization 3 = 1 := nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  have hf12_2 : (12 : ℕ).factorization 2 = 2 := nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
  have hP2c : Nat.card P2.toSubgroup = 4 := by
    rw [P2.card_eq_multiplicity]; rcases hG with h | h
    · rw [h, hf60_2]; decide
    · rw [h, hf84_2]; decide
  have hP3c : Nat.card P3.toSubgroup = 3 := by
    rw [P3.card_eq_multiplicity]; rcases hG with h | h
    · rw [h, hf60_3, pow_one]
    · rw [h, hf84_3, pow_one]
  have hN2ne : Subgroup.normalizer (P2.toSubgroup : Set G) ≠ ⊤ :=
    fun h => h2nn (Subgroup.normalizer_eq_top_iff.mp h)
  have hN3ne : Subgroup.normalizer (P3.toSubgroup : Set G) ≠ ⊤ :=
    fun h => h3nn (Subgroup.normalizer_eq_top_iff.mp h)
  have h3bot : ∀ g : G, g ∉ Subgroup.normalizer (P3.toSubgroup : Set G) →
      conjugateIntersection P3.toSubgroup g = ⊥ := by
    intro g hg
    have hlt : conjugateIntersection P3.toSubgroup g < P3.toSubgroup :=
      lt_of_le_of_ne inf_le_left fun h => hg ((conjInter_eq_self_iff P3.toSubgroup g).mp h)
    have hdvd : Nat.card (conjugateIntersection P3.toSubgroup g) ∣ 3 :=
      dvd_trans (Subgroup.card_dvd_of_le inf_le_left) (dvd_of_eq hP3c)
    have hne3 : Nat.card (conjugateIntersection P3.toSubgroup g) ≠ 3 := fun h3 =>
      hlt.ne (subgroup_eq_of_le_of_natCard_ge inf_le_left (by rw [h3, hP3c]))
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
    · exact subgroup_eq_bot_of_natCard_eq_one _ h1
    · exact False.elim (hne3 h3)
  by_cases hbot2 : ∃ y : G, conjugateIntersection P2.toSubgroup y = ⊥
  · by_cases hgood : ∃ x : G, conjugateIntersection P2.toSubgroup x = ⊥ ∧
        x ∉ Subgroup.normalizer (P3.toSubgroup : Set G)
    · obtain ⟨x, hx2, hx3⟩ := hgood
      refine ⟨x, fun g hlt => ?_, fun g hlt => ?_⟩
      · rw [hx2] at hlt; exact not_lt_bot hlt
      · rw [h3bot x hx3] at hlt; exact not_lt_bot hlt
    · push Not at hgood
      obtain ⟨y, hy⟩ := hbot2
      have hyN3 : y ∈ Subgroup.normalizer (P3.toSubgroup : Set G) := hgood y hy
      have hN2leN3 : Subgroup.normalizer (P2.toSubgroup : Set G) ≤
          Subgroup.normalizer (P3.toSubgroup : Set G) := by
        intro v hv
        have hvy : conjugateIntersection P2.toSubgroup (v * y) = ⊥ := by
          rw [conjInter_mul_left_normalizer P2.toSubgroup v y hv, hy]
        have hvyN3 := hgood (v * y) hvy
        have := (Subgroup.normalizer (P3.toSubgroup : Set G)).mul_mem hvyN3
          ((Subgroup.normalizer (P3.toSubgroup : Set G)).inv_mem hyN3)
        simpa [mul_assoc] using this
      have h4N3 : 4 ∣ Nat.card (Subgroup.normalizer (P3.toSubgroup : Set G)) := by
        rw [← hP2c]
        exact Subgroup.card_dvd_of_le (le_trans Subgroup.le_normalizer hN2leN3)
      have h3N3 : 3 ∣ Nat.card (Subgroup.normalizer (P3.toSubgroup : Set G)) :=
        dvd_trans (dvd_of_eq hP3c.symm) (Subgroup.card_dvd_of_le Subgroup.le_normalizer)
      have h12N3 : 12 ∣ Nat.card (Subgroup.normalizer (P3.toSubgroup : Set G)) :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4N3 h3N3
      have hN3lt : Nat.card (Subgroup.normalizer (P3.toSubgroup : Set G)) < Nat.card G := by
        by_contra hge
        have heq : Nat.card (Subgroup.normalizer (P3.toSubgroup : Set G)) = Nat.card G :=
          le_antisymm (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)) (not_lt.mp hge)
        exact hN3ne (subgroup_eq_top_of_natCard_eq _ heq)
      have hN3dvd : Nat.card (Subgroup.normalizer (P3.toSubgroup : Set G)) ∣ Nat.card G :=
        Subgroup.card_subgroup_dvd_card _
      rcases hG with h60 | h84
      · have hN3_12 : Nat.card (Subgroup.normalizer (P3.toSubgroup : Set G)) = 12 := by
          obtain ⟨k, hk⟩ := h12N3
          rw [h60] at hN3lt hN3dvd
          have hk5 : k ∣ 5 := by
            obtain ⟨r, hr⟩ := hN3dvd
            rw [hk] at hr
            exact ⟨r, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12) (by linarith)⟩
          rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hk5 with rfl | rfl <;> omega
        have hn3_eq : Nat.card (Sylow 3 G) = (Subgroup.normalizer (P3.toSubgroup : Set G)).index :=
          P3.card_eq_index_normalizer
        have hidx5 : (Subgroup.normalizer (P3.toSubgroup : Set G)).index = 5 := by
          have hm := Subgroup.card_mul_index (Subgroup.normalizer (P3.toSubgroup : Set G))
          rw [hN3_12, h60] at hm; omega
        have hmod := card_sylow_modEq_one 3 G
        rw [hn3_eq, hidx5] at hmod
        change 5 % 3 = 1 % 3 at hmod
        omega
      · have hN3_12 : Nat.card (Subgroup.normalizer (P3.toSubgroup : Set G)) = 12 := by
          obtain ⟨k, hk⟩ := h12N3
          rw [h84] at hN3lt hN3dvd
          have hk7 : k ∣ 7 := by
            obtain ⟨r, hr⟩ := hN3dvd
            rw [hk] at hr
            exact ⟨r, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12) (by linarith)⟩
          rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hk7 with rfl | rfl <;> omega
        let H := Subgroup.normalizer (P3.toSubgroup : Set G)
        have hP3H : P3.toSubgroup ≤ H := Subgroup.le_normalizer
        have hP2H : P2.toSubgroup ≤ H := le_trans Subgroup.le_normalizer hN2leN3
        let P3H : Subgroup H := P3.toSubgroup.subgroupOf H
        have : P3H.Normal := ⟨fun ⟨u, hu⟩ hu3 ⟨g, hg⟩ => by
          change g * u * g⁻¹ ∈ P3.toSubgroup
          exact (Subgroup.mem_normalizer_iff.mp hg u).mp hu3⟩
        have hP3Hc : Nat.card P3H = 3 := by rw [natCard_subgroupOf_of_le hP3H, hP3c]
        let P2H_sub : Subgroup H := P2.toSubgroup.subgroupOf H
        have hP2Hc : Nat.card P2H_sub = 4 := by rw [natCard_subgroupOf_of_le hP2H, hP2c]
        let P2H : Sylow 2 H :=
          { toSubgroup := P2H_sub
            isPGroup' := IsPGroup.of_card (by rw [hP2Hc]; exact (show (4 : ℕ) = 2 ^ 2 by decide))
            is_maximal' := fun {K} hK hle => by
              obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hK
              have hKd : Nat.card K ∣ 12 := by rw [← hN3_12]; exact Subgroup.card_subgroup_dvd_card K
              rw [hm] at hKd
              have hmle : m ≤ 2 := by
                have hfac : m ≤ (12 : ℕ).factorization 2 :=
                  ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization (by decide)).mp hKd
                rwa [hf12_2] at hfac
              have hm4 : 2 ^ m ≤ 4 := Nat.pow_le_pow_right (by decide) hmle
              exact (subgroup_eq_of_le_of_natCard_ge hle (by rw [hm, hP2Hc]; exact hm4)).symm }
        have hne := order_12_normal3_no_disjoint_sylow2 hN3_12 P3H hP3Hc P2H ⟨y, hyN3⟩
        exfalso
        apply hne
        ext ⟨z, hzH⟩
        rw [mem_conjInter_iff, Subgroup.mem_bot]
        constructor
        · rintro ⟨hz1, hz2⟩
          have hz_in : z ∈ conjugateIntersection P2.toSubgroup y := by
            rw [mem_conjInter_iff]; exact ⟨hz1, hz2⟩
          rw [hy, Subgroup.mem_bot] at hz_in
          exact Subtype.ext hz_in
        · intro hz1
          have hzval : z = 1 := congrArg Subtype.val hz1
          subst hzval
          exact ⟨P2.toSubgroup.one_mem, by simp⟩
  · push Not at hbot2
    obtain ⟨x, hx2, hx3⟩ := exists_not_mem_two_proper
      (Subgroup.normalizer (P2.toSubgroup : Set G))
      (Subgroup.normalizer (P3.toSubgroup : Set G)) hN2ne hN3ne
    refine ⟨x, fun g hlt => ?_, fun g hlt => ?_⟩
    · have hxlt : conjugateIntersection P2.toSubgroup x < P2.toSubgroup :=
        lt_of_le_of_ne inf_le_left fun h => hx2 ((conjInter_eq_self_iff P2.toSubgroup x).mp h)
      have hx_dvd : Nat.card (conjugateIntersection P2.toSubgroup x) ∣ 4 := by
        rw [← hP2c]; exact Subgroup.card_dvd_of_le inf_le_left
      have hx_ne4 : Nat.card (conjugateIntersection P2.toSubgroup x) ≠ 4 := fun h4 =>
        hxlt.ne (subgroup_eq_of_le_of_natCard_ge inf_le_left (by rw [h4, hP2c]))
      have hx_ne1 : Nat.card (conjugateIntersection P2.toSubgroup x) ≠ 1 := fun h1 =>
        hbot2 x (subgroup_eq_bot_of_natCard_eq_one _ h1)
      have hx_eq2 : Nat.card (conjugateIntersection P2.toSubgroup x) = 2 := by
        rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp
          (show Nat.card (conjugateIntersection P2.toSubgroup x) ∣ 2 ^ 2 from hx_dvd) with ⟨k, hk, hk2⟩
        interval_cases k <;> omega
      have hg_lt2 : Nat.card (conjugateIntersection P2.toSubgroup g) < 2 := by
        have hle := Subgroup.card_le_of_le hlt.le
        have hne' : Nat.card (conjugateIntersection P2.toSubgroup g) ≠
            Nat.card (conjugateIntersection P2.toSubgroup x) := fun heq =>
          hlt.ne (subgroup_eq_of_le_of_natCard_ge hlt.le heq.ge)
        omega
      have hg_eq1 : Nat.card (conjugateIntersection P2.toSubgroup g) = 1 := by
        have := Nat.card_pos (α := conjugateIntersection P2.toSubgroup g); omega
      exact hbot2 g (subgroup_eq_bot_of_natCard_eq_one _ hg_eq1)
    · rw [h3bot x hx3] at hlt
      exact not_lt_bot hlt

/-! ### Elementary arithmetic utilities (kernel-fast, no decide on primeFactors) -/

private lemma prod_primes_dvd {S : Finset ℕ} {m : ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ q ∣ m) : ∏ q ∈ S, q ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha := hS a (Finset.mem_insert_self a s)
    have hs : ∀ q ∈ s, q.Prime ∧ q ∣ m := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes ha.1 (hs q hq).1).mpr fun h => has (h ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd ha.2 (ih hs)

private lemma prime_ge_seven_of_not_235 {q : ℕ} (hq : q.Prime)
    (hnot : q ∉ ({2, 3, 5} : Finset ℕ)) : 7 ≤ q := by
  have hge2 : 2 ≤ q := hq.two_le
  have h2 : q ≠ 2 := fun h => hnot (by simp [h])
  have h3 : q ≠ 3 := fun h => hnot (by simp [h])
  have h5 : q ≠ 5 := fun h => hnot (by simp [h])
  have h4 : q ≠ 4 := fun h => by rw [h] at hq; exact absurd hq (by decide)
  have h6 : q ≠ 6 := fun h => by rw [h] at hq; exact absurd hq (by decide)
  omega

private lemma card_primeFactors_le_three {m : ℕ} (hm0 : 0 < m) (hm100 : m ≤ 100) :
    m.primeFactors.card ≤ 3 := by
  classical
  by_contra hgt
  have hge4 : 4 ≤ m.primeFactors.card := by omega
  let S := m.primeFactors
  have hScard : 4 ≤ S.card := hge4
  have hS : ∀ q ∈ S, q.Prime ∧ q ∣ m := fun q hq =>
    ⟨(Nat.mem_primeFactors.mp hq).1, (Nat.mem_primeFactors.mp hq).2.1⟩
  have hprod_le : ∏ q ∈ S, q ≤ 100 :=
    le_trans (Nat.le_of_dvd hm0 (prod_primes_dvd hS)) hm100
  let S0 : Finset ℕ := S ∩ {2, 3, 5}
  let S1 : Finset ℕ := S \ {2, 3, 5}
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx0).2
  have hun : S0 ∪ S1 = S := by
    ext x; simp only [S0, S1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hcard_sum : S0.card + S1.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hprod_eq : ∏ q ∈ S, q = (∏ q ∈ S0, q) * (∏ q ∈ S1, q) := by
    rw [← hun, Finset.prod_union hdisj]
  have hS0_le3 : S0.card ≤ 3 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by decide)
  have hS1_ge : 7 ^ S1.card ≤ ∏ q ∈ S1, q := by
    calc 7 ^ S1.card = ∏ _q ∈ S1, 7 := by simp
      _ ≤ ∏ q ∈ S1, q := Finset.prod_le_prod' fun q hq =>
          prime_ge_seven_of_not_235 (hS q (Finset.mem_sdiff.mp hq).1).1 (Finset.mem_sdiff.mp hq).2
  have hS0_ge : 2 ^ S0.card ≤ ∏ q ∈ S0, q := by
    calc 2 ^ S0.card = ∏ _q ∈ S0, 2 := by simp
      _ ≤ ∏ q ∈ S0, q := Finset.prod_le_prod' fun q hq =>
          (hS q (Finset.mem_inter.mp hq).1).1.two_le
  by_cases h1 : S1.card = 1
  · have hS0_3 : S0.card = 3 := by omega
    have hS0_eq : S0 = {2, 3, 5} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hS0_3]; decide)
    have hprod0 : ∏ q ∈ S0, q = 30 := by rw [hS0_eq]; decide
    have hprod1 : 7 ≤ ∏ q ∈ S1, q := by rw [h1, pow_one] at hS1_ge; exact hS1_ge
    rw [hprod_eq, hprod0] at hprod_le
    omega
  · by_cases h2 : S1.card = 2
    · have hS0_2 : 2 ≤ S0.card := by omega
      have hprod0 : 4 ≤ ∏ q ∈ S0, q :=
        le_trans (show 2 ^ 2 ≤ 2 ^ S0.card from Nat.pow_le_pow_right (by decide) hS0_2) hS0_ge
      have hprod1 : 49 ≤ ∏ q ∈ S1, q := by rw [h2] at hS1_ge; exact hS1_ge
      have hmul : 4 * 49 ≤ (∏ q ∈ S0, q) * (∏ q ∈ S1, q) := Nat.mul_le_mul hprod0 hprod1
      omega
    · have hS1_3 : 3 ≤ S1.card := by omega
      have hprod1 : 343 ≤ ∏ q ∈ S1, q :=
        le_trans (show 7 ^ 3 ≤ 7 ^ S1.card from Nat.pow_le_pow_right (by decide) hS1_3) hS1_ge
      have hprod0 : 1 ≤ ∏ q ∈ S0, q := Finset.one_le_prod' fun q hq =>
        (hS q (Finset.mem_inter.mp hq).1).1.one_le
      have hmul : 1 * 343 ≤ (∏ q ∈ S0, q) * (∏ q ∈ S1, q) := Nat.mul_le_mul hprod0 hprod1
      omega

private lemma prime_dvd_60 {q : ℕ} (hq : q.Prime) (hd : q ∣ 60) :
    q = 2 ∨ q = 3 ∨ q = 5 := by
  have h : q ∣ 2 * (2 * (3 * 5)) := hd
  rcases hq.dvd_mul.mp h with h2 | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h2)
  · rcases hq.dvd_mul.mp h with h2 | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h2)
    · rcases hq.dvd_mul.mp h with h3 | h5
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5))

private lemma prime_dvd_84 {q : ℕ} (hq : q.Prime) (hd : q ∣ 84) :
    q = 2 ∨ q = 3 ∨ q = 7 := by
  have h : q ∣ 2 * (2 * (3 * 7)) := hd
  rcases hq.dvd_mul.mp h with h2 | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h2)
  · rcases hq.dvd_mul.mp h with h2 | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h2)
    · rcases hq.dvd_mul.mp h with h3 | h7
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h7))

private lemma prime_dvd_90 {q : ℕ} (hq : q.Prime) (hd : q ∣ 90) :
    q = 2 ∨ q = 3 ∨ q = 5 := by
  have h : q ∣ 2 * (3 * (3 * 5)) := hd
  rcases hq.dvd_mul.mp h with h2 | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h2)
  · rcases hq.dvd_mul.mp h with h3 | h
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3))
    · rcases hq.dvd_mul.mp h with h3 | h5
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5))

private lemma arith_three_primes_non_sqfree {m : ℕ} (hm0 : 0 < m) (hm100 : m ≤ 100)
    (h3 : 3 ≤ m.primeFactors.card) (hsq : ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ m) :
    m = 60 ∨ m = 84 ∨ m = 90 := by
  classical
  obtain ⟨q, hqp, hq2⟩ := hsq
  let S := m.primeFactors
  have hScard : 3 ≤ S.card := h3
  have hS : ∀ r ∈ S, r.Prime ∧ r ∣ m := fun r hr =>
    ⟨(Nat.mem_primeFactors.mp hr).1, (Nat.mem_primeFactors.mp hr).2.1⟩
  have hqmem : q ∈ S :=
    Nat.mem_primeFactors.mpr ⟨hqp, dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hq2, hm0.ne'⟩
  have hqmul_dvd : q * ∏ r ∈ S, r ∣ m := by
    have hsplit : ∏ r ∈ S, r = q * ∏ r ∈ S.erase q, r := (Finset.mul_prod_erase S id hqmem).symm
    rw [hsplit, ← mul_assoc, ← sq]
    have hcop : Nat.Coprime (q ^ 2) (∏ r ∈ S.erase q, r) :=
      Nat.Coprime.prod_right fun r hr =>
        ((Nat.coprime_primes hqp (hS r (Finset.mem_erase.mp hr).2).1).mpr
          (Finset.mem_erase.mp hr).1.symm).pow_left 2
    exact hcop.mul_dvd_of_dvd_of_dvd hq2
      (prod_primes_dvd fun r hr => hS r (Finset.mem_erase.mp hr).2)
  have hprod_le50 : ∏ r ∈ S, r ≤ 50 := by
    have h1 : q * ∏ r ∈ S, r ≤ 100 := le_trans (Nat.le_of_dvd hm0 hqmul_dvd) hm100
    have h2 : 2 * ∏ r ∈ S, r ≤ q * ∏ r ∈ S, r := Nat.mul_le_mul_right _ hqp.two_le
    omega
  let S0 : Finset ℕ := S ∩ {2, 3, 5}
  let S1 : Finset ℕ := S \ {2, 3, 5}
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx0).2
  have hun : S0 ∪ S1 = S := by
    ext x; simp only [S0, S1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hcard_sum : S0.card + S1.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hprod_eq : ∏ r ∈ S, r = (∏ r ∈ S0, r) * (∏ r ∈ S1, r) := by
    rw [← hun, Finset.prod_union hdisj]
  have hS0_le3 : S0.card ≤ 3 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by decide)
  have hS1_ge : 7 ^ S1.card ≤ ∏ r ∈ S1, r := by
    calc 7 ^ S1.card = ∏ _r ∈ S1, 7 := by simp
      _ ≤ ∏ r ∈ S1, r := Finset.prod_le_prod' fun r hr =>
          prime_ge_seven_of_not_235 (hS r (Finset.mem_sdiff.mp hr).1).1 (Finset.mem_sdiff.mp hr).2
  by_cases h0 : S1.card = 0
  · have hS0_3 : S0.card = 3 := by omega
    have hS0_eq : S0 = {2, 3, 5} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hS0_3]; decide)
    have hS1_eq : S1 = ∅ := Finset.card_eq_zero.mp h0
    have hSeq : S = {2, 3, 5} := by rw [← hun, hS0_eq, hS1_eq, Finset.union_empty]
    have h30 : 30 ∣ m := by
      have := prod_primes_dvd hS
      rwa [hSeq] at this
    obtain ⟨t, ht⟩ := h30
    have htcases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases htcases with rfl | rfl | rfl
    · rw [mul_one] at ht
      rw [hSeq] at hqmem
      rw [ht] at hq2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
      rcases hqmem with rfl | rfl | rfl <;> exact absurd hq2 (by decide)
    · exact Or.inl ht
    · exact Or.inr (Or.inr ht)
  · by_cases h1 : S1.card = 1
    · obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp h1
      have hrS1 : r ∈ S1 := by rw [hr_eq]; simp
      have hrp : r.Prime := (hS r (Finset.mem_sdiff.mp hrS1).1).1
      have hr7 : 7 ≤ r := prime_ge_seven_of_not_235 hrp (Finset.mem_sdiff.mp hrS1).2
      have hS0_ge2 : 2 ≤ S0.card := by omega
      have hnot5 : 5 ∉ S0 := by
        intro h5
        have herase_pos : 0 < (S0.erase 5).card := by
          rw [Finset.card_erase_of_mem h5]; omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp herase_pos
        have ha2 : 2 ≤ a := (hS a (Finset.mem_inter.mp (Finset.mem_erase.mp ha).2).1).1.two_le
        have hprod0 : 10 ≤ ∏ x ∈ S0, x := by
          rw [← Finset.mul_prod_erase S0 (fun x => x) h5]
          have hrest : 2 ≤ ∏ x ∈ S0.erase 5, x := by
            rw [← Finset.mul_prod_erase (S0.erase 5) (fun x => x) ha]
            have h1' : 1 ≤ ∏ x ∈ (S0.erase 5).erase a, x := Finset.one_le_prod' fun x hx =>
              (hS x (Finset.mem_inter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).1).1.one_le
            have := Nat.mul_le_mul ha2 h1'
            simpa using this
          have := Nat.mul_le_mul (le_refl 5) hrest
          simpa using this
        have hprod1 : ∏ x ∈ S1, x = r := by rw [hr_eq]; simp
        rw [hprod_eq, hprod1] at hprod_le50
        have := Nat.mul_le_mul hprod0 hr7
        omega
      have hS0_sub : S0 ⊆ {2, 3} := by
        intro x hx
        have hx235 := (Finset.mem_inter.mp hx).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx235 ⊢
        rcases hx235 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hnot5 hx)
      have hS0_eq : S0 = {2, 3} :=
        Finset.eq_of_subset_of_card_le hS0_sub (by rw [show ({2, 3} : Finset ℕ).card = 2 by decide]; exact hS0_ge2)
      have hprod0 : ∏ x ∈ S0, x = 6 := by rw [hS0_eq]; decide
      have hprod1 : ∏ x ∈ S1, x = r := by rw [hr_eq]; simp
      rw [hprod_eq, hprod0, hprod1] at hprod_le50
      have hr8 : r ≠ 8 := fun h => by rw [h] at hrp; exact absurd hrp (by decide)
      have hr_eq7 : r = 7 := by omega
      have hSeq : S = {2, 3, 7} := by
        rw [← hun, hS0_eq, hr_eq, hr_eq7]
        ext x; simp
      have h42 : 42 ∣ m := by
        have := prod_primes_dvd hS
        rwa [hSeq] at this
      obtain ⟨t, ht⟩ := h42
      have htcases : t = 1 ∨ t = 2 := by omega
      rcases htcases with rfl | rfl
      · rw [mul_one] at ht
        rw [hSeq] at hqmem
        rw [ht] at hq2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
        rcases hqmem with rfl | rfl | rfl <;> exact absurd hq2 (by decide)
      · exact Or.inr (Or.inl ht)
    · have hS1_ge2 : 2 ≤ S1.card := by omega
      by_cases h2 : S1.card = 2
      · have hS0_ge1 : 1 ≤ S0.card := by omega
        have hprod0 : 2 ≤ ∏ r ∈ S0, r := by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S0.card)
          rw [← Finset.mul_prod_erase S0 (fun x => x) ha]
          have ha2 := (hS a (Finset.mem_inter.mp ha).1).1.two_le
          have h1' : 1 ≤ ∏ x ∈ S0.erase a, x := Finset.one_le_prod' fun x hx =>
            (hS x (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).1).1.one_le
          have := Nat.mul_le_mul ha2 h1'
          simpa using this
        have hprod1 : 49 ≤ ∏ r ∈ S1, r := by rw [h2] at hS1_ge; exact hS1_ge
        have := Nat.mul_le_mul hprod0 hprod1
        omega
      · have hS1_ge3 : 3 ≤ S1.card := by omega
        have hprod1 : 343 ≤ ∏ r ∈ S1, r :=
          le_trans (show 7 ^ 3 ≤ 7 ^ S1.card from Nat.pow_le_pow_right (by decide) hS1_ge3) hS1_ge
        have hprod0 : 1 ≤ ∏ r ∈ S0, r := Finset.one_le_prod' fun r hr =>
          (hS r (Finset.mem_inter.mp hr).1).1.one_le
        have := Nat.mul_le_mul hprod0 hprod1
        omega

theorem solution_H1 : OMA.R_arxiv_2505_21222_R1_H2_R1.H1 := by
  intro G _ _ n p hn hcard100 hinj hprime P hnn hfac2 hnotTI
  have hGpos : 0 < Nat.card G := Nat.card_pos
  have hp_dvd : ∀ i : Fin n, p i ∣ Nat.card G := by
    intro i
    have : Fact (p i).Prime := ⟨hprime i⟩
    by_contra hndvd
    have h0 : (Nat.card G).factorization (p i) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hndvd
    have hc1 : Nat.card (P i).toSubgroup = 1 := by
      rw [(P i).card_eq_multiplicity, h0, pow_zero]
    have hbot : (P i).toSubgroup = ⊥ := subgroup_eq_bot_of_natCard_eq_one _ hc1
    apply hnn i
    rw [hbot]
    infer_instance
  have hp_mem : ∀ i : Fin n, p i ∈ (Nat.card G).primeFactors := fun i =>
    Nat.mem_primeFactors.mpr ⟨hprime i, hp_dvd i, hGpos.ne'⟩
  have hn_le_pf : n ≤ (Nat.card G).primeFactors.card := by
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n)))
      (t := (Nat.card G).primeFactors) p (fun i _ => hp_mem i) (fun a _ b _ h => hinj h)
    simpa using this
  have hpf_le_3 : (Nat.card G).primeFactors.card ≤ 3 :=
    card_primeFactors_le_three hGpos hcard100
  have hn_le_5 : n ≤ 5 := by omega
  have hnonTI : ∃ i0 : Fin n, ∃ g0 : G,
      g0 ∉ Subgroup.normalizer ((P i0).toSubgroup : Set G) ∧
      conjugateIntersection (P i0).toSubgroup g0 ≠ ⊥ := by
    by_contra hall
    push Not at hall
    exact hnotTI ⟨Or.inl hn_le_5, hall⟩
  obtain ⟨i0, g0, hg0_n, hg0_ne⟩ := hnonTI
  have hsq_p0 : (p i0) ^ 2 ∣ Nat.card G := by
    have : Fact (p i0).Prime := ⟨hprime i0⟩
    have hlt : conjugateIntersection (P i0).toSubgroup g0 < (P i0).toSubgroup :=
      lt_of_le_of_ne inf_le_left fun h => hg0_n ((conjInter_eq_self_iff (P i0).toSubgroup g0).mp h)
    have hgt1 : 1 < Nat.card (conjugateIntersection (P i0).toSubgroup g0) := by
      by_contra hle
      have hc1 : Nat.card (conjugateIntersection (P i0).toSubgroup g0) = 1 :=
        le_antisymm (not_lt.mp hle) Nat.card_pos
      exact hg0_ne (subgroup_eq_bot_of_natCard_eq_one _ hc1)
    have hlt_card : Nat.card (conjugateIntersection (P i0).toSubgroup g0) <
        Nat.card (P i0).toSubgroup := by
      have hle := Subgroup.card_le_of_le hlt.le
      exact lt_of_le_of_ne hle fun heq =>
        hlt.ne (subgroup_eq_of_le_of_natCard_ge hlt.le heq.ge)
    have hP0c := (P i0).card_eq_multiplicity
    have hfac2 : 2 ≤ (Nat.card G).factorization (p i0) := by
      have hd1 : Nat.card (conjugateIntersection (P i0).toSubgroup g0) ∣
          (p i0) ^ (Nat.card G).factorization (p i0) := by
        rw [← hP0c]; exact Subgroup.card_dvd_of_le inf_le_left
      obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow (hprime i0)).mp hd1
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero] at hk_eq; omega
      have hk_lt : k < (Nat.card G).factorization (p i0) := by
        rw [hk_eq, hP0c] at hlt_card
        by_contra hge
        have := Nat.pow_le_pow_right (hprime i0).pos (not_lt.mp hge)
        omega
      omega
    exact dvd_trans (Nat.pow_dvd_pow (p i0) hfac2) (Nat.ordProj_dvd (Nat.card G) (p i0))
  have hpf3 : 3 ≤ (Nat.card G).primeFactors.card := by
    by_contra hlt3
    have hpf2 : (Nat.card G).primeFactors.card = 2 := by omega
    have hn2 : n = 2 := by omega
    let i_0 : Fin n := ⟨0, by omega⟩
    let i_1 : Fin n := ⟨1, by omega⟩
    have hne01 : p i_0 ≠ p i_1 := fun h => by
      have := hinj h; simp [i_0, i_1] at this
    have hpair : ({p i_0, p i_1} : Finset ℕ) = (Nat.card G).primeFactors := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hpf2, Finset.card_pair hne01])
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hp_mem i_0
      · exact hp_mem i_1
    have hprod : Nat.card G = Nat.card (P i_0).toSubgroup * Nat.card (P i_1).toSubgroup := by
      have : Fact (p i_0).Prime := ⟨hprime i_0⟩
      have : Fact (p i_1).Prime := ⟨hprime i_1⟩
      rw [(P i_0).card_eq_multiplicity, (P i_1).card_eq_multiplicity]
      have hfp := Nat.prod_factorization_pow_eq_self hGpos.ne'
      rw [Finsupp.prod, Nat.support_factorization, ← hpair, Finset.prod_pair hne01] at hfp
      exact hfp.symm
    exact hfac2 hn2 (OMA.R_arxiv_2505_21222_R1.normalizer_mul_eq_top_of_card_eq_mul_sylow
      (hprime i_0) (hprime i_1) hne01 (P i_0) (P i_1) hprod)
  have hGcases : Nat.card G = 60 ∨ Nat.card G = 84 ∨ Nat.card G = 90 :=
    arith_three_primes_non_sqfree hGpos hcard100 hpf3 ⟨p i0, hprime i0, hsq_p0⟩
  rcases hGcases with h60 | h84 | h90
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨P5⟩ := (inferInstance : Nonempty (Sylow 5 G))
    by_cases h5N : P5.toSubgroup.Normal
    · have hnot5 : ∀ i : Fin n, p i ≠ 5 := by
        intro i hi
        have hP5i : (P i).toSubgroup.Normal := by
          have : Subsingleton (Sylow 5 G) := sylow_subsingleton_of_normal P5 h5N
          have hnorm := (sylowCast hi (P i)).normal_of_subsingleton
          rwa [sylowCast_toSubgroup] at hnorm
        exact hnn i hP5i
      have h23 : ∀ i : Fin n, p i = 2 ∨ p i = 3 := by
        intro i
        rcases prime_dvd_60 (hprime i) (h60 ▸ hp_dvd i) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hnot5 i h)
      have hn2 : n = 2 := by
        have hle : n ≤ ({2, 3} : Finset ℕ).card := by
          have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n)))
            (t := ({2, 3} : Finset ℕ)) p (fun i _ => by
              rcases h23 i with h | h <;> simp [h]) (fun a _ b _ h => hinj h)
          simpa using this
        have : ({2, 3} : Finset ℕ).card = 2 := by decide
        omega
      let i0' : Fin n := ⟨0, by omega⟩
      let i1' : Fin n := ⟨1, by omega⟩
      have hne01 : p i0' ≠ p i1' := fun h => by have := hinj h; simp [i0', i1'] at this
      have hall_i : ∀ i : Fin n, i = i0' ∨ i = i1' := fun i => by
        rcases i with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h23 i0' with h0_2 | h0_3
      · have h1_3 : p i1' = 3 := by rcases h23 i1' with h | h; omega; exact h
        let P2 : Sylow 2 G := sylowCast h0_2 (P i0')
        let P3 : Sylow 3 G := sylowCast h1_3 (P i1')
        have hP2eq : P2.toSubgroup = (P i0').toSubgroup := sylowCast_toSubgroup h0_2 (P i0')
        have hP3eq : P3.toSubgroup = (P i1').toSubgroup := sylowCast_toSubgroup h1_3 (P i1')
        have h2nn' : ¬ P2.toSubgroup.Normal := by rw [hP2eq]; exact hnn i0'
        have h3nn' : ¬ P3.toSubgroup.Normal := by rw [hP3eq]; exact hnn i1'
        obtain ⟨x, hx2, hx3⟩ := solve_two_three (Or.inl h60) P2 P3 h2nn' h3nn'
        refine ⟨x, fun i g => ?_⟩
        rcases hall_i i with rfl | rfl
        · rw [← hP2eq]; exact hx2 g
        · rw [← hP3eq]; exact hx3 g
      · have h1_2 : p i1' = 2 := by rcases h23 i1' with h | h; exact h; omega
        let P3 : Sylow 3 G := sylowCast h0_3 (P i0')
        let P2 : Sylow 2 G := sylowCast h1_2 (P i1')
        have hP3eq : P3.toSubgroup = (P i0').toSubgroup := sylowCast_toSubgroup h0_3 (P i0')
        have hP2eq : P2.toSubgroup = (P i1').toSubgroup := sylowCast_toSubgroup h1_2 (P i1')
        have h3nn' : ¬ P3.toSubgroup.Normal := by rw [hP3eq]; exact hnn i0'
        have h2nn' : ¬ P2.toSubgroup.Normal := by rw [hP2eq]; exact hnn i1'
        obtain ⟨x, hx2, hx3⟩ := solve_two_three (Or.inl h60) P2 P3 h2nn' h3nn'
        refine ⟨x, fun i g => ?_⟩
        rcases hall_i i with rfl | rfl
        · rw [← hP3eq]; exact hx3 g
        · rw [← hP2eq]; exact hx2 g
    · have hp0_2 : p i0 = 2 := by
        have hsq60 : p i0 ^ 2 ∣ 60 := h60 ▸ hsq_p0
        rcases prime_dvd_60 (hprime i0) (h60 ▸ hp_dvd i0) with h | h | h
        · exact h
        · rw [h] at hsq60; exact absurd hsq60 (by decide)
        · rw [h] at hsq60; exact absurd hsq60 (by decide)
      let P2 : Sylow 2 G := sylowCast hp0_2 (P i0)
      have hP2eq : P2.toSubgroup = (P i0).toSubgroup := sylowCast_toSubgroup hp0_2 (P i0)
      have hg0_n' : g0 ∉ Subgroup.normalizer (P2.toSubgroup : Set G) := by
        rw [hP2eq]; exact hg0_n
      have hg0_ne' : conjugateIntersection P2.toSubgroup g0 ≠ ⊥ := by
        rw [hP2eq]; exact hg0_ne
      exact False.elim (hg0_ne' (order_60_sylow2_ti_of_nonnormal_5 h60 P5 h5N P2 g0 hg0_n'))
  · have hf84_7 : (84 : ℕ).factorization 7 = 1 :=
      nat_factorization_eq (by decide) (by decide) (by decide) (by decide)
    have huniq7 : Subsingleton (Sylow 7 G) :=
      subsingleton_sylow_of_unique_div (by decide : Nat.Prime 7) (fun d hd hmod => by
        have : Nat.card G / 7 ^ (Nat.card G).factorization 7 = 12 := by rw [h84, hf84_7]; decide
        rw [this] at hd
        have hle : d ≤ 12 := Nat.le_of_dvd (by decide) hd
        have hchk : ∀ k ≤ 12, k ∣ 12 → k % 7 = 1 → k = 1 := by decide
        exact hchk d hle hd hmod)
    have hnot7 : ∀ i : Fin n, p i ≠ 7 := by
      intro i hi
      apply hnn i
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      have hnorm := (sylowCast hi (P i)).normal_of_subsingleton
      rwa [sylowCast_toSubgroup] at hnorm
    have h23 : ∀ i : Fin n, p i = 2 ∨ p i = 3 := by
      intro i
      rcases prime_dvd_84 (hprime i) (h84 ▸ hp_dvd i) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hnot7 i h)
    have hn2 : n = 2 := by
      have hle : n ≤ ({2, 3} : Finset ℕ).card := by
        have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n)))
          (t := ({2, 3} : Finset ℕ)) p (fun i _ => by
            rcases h23 i with h | h <;> simp [h]) (fun a _ b _ h => hinj h)
        simpa using this
      have : ({2, 3} : Finset ℕ).card = 2 := by decide
      omega
    let i0' : Fin n := ⟨0, by omega⟩
    let i1' : Fin n := ⟨1, by omega⟩
    have hne01 : p i0' ≠ p i1' := fun h => by have := hinj h; simp [i0', i1'] at this
    have hall_i : ∀ i : Fin n, i = i0' ∨ i = i1' := fun i => by
      rcases i with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h23 i0' with h0_2 | h0_3
    · have h1_3 : p i1' = 3 := by rcases h23 i1' with h | h; omega; exact h
      let P2 : Sylow 2 G := sylowCast h0_2 (P i0')
      let P3 : Sylow 3 G := sylowCast h1_3 (P i1')
      have hP2eq : P2.toSubgroup = (P i0').toSubgroup := sylowCast_toSubgroup h0_2 (P i0')
      have hP3eq : P3.toSubgroup = (P i1').toSubgroup := sylowCast_toSubgroup h1_3 (P i1')
      have h2nn' : ¬ P2.toSubgroup.Normal := by rw [hP2eq]; exact hnn i0'
      have h3nn' : ¬ P3.toSubgroup.Normal := by rw [hP3eq]; exact hnn i1'
      obtain ⟨x, hx2, hx3⟩ := solve_two_three (Or.inr h84) P2 P3 h2nn' h3nn'
      refine ⟨x, fun i g => ?_⟩
      rcases hall_i i with rfl | rfl
      · rw [← hP2eq]; exact hx2 g
      · rw [← hP3eq]; exact hx3 g
    · have h1_2 : p i1' = 2 := by rcases h23 i1' with h | h; exact h; omega
      let P3 : Sylow 3 G := sylowCast h0_3 (P i0')
      let P2 : Sylow 2 G := sylowCast h1_2 (P i1')
      have hP3eq : P3.toSubgroup = (P i0').toSubgroup := sylowCast_toSubgroup h0_3 (P i0')
      have hP2eq : P2.toSubgroup = (P i1').toSubgroup := sylowCast_toSubgroup h1_2 (P i1')
      have h3nn' : ¬ P3.toSubgroup.Normal := by rw [hP3eq]; exact hnn i0'
      have h2nn' : ¬ P2.toSubgroup.Normal := by rw [hP2eq]; exact hnn i1'
      obtain ⟨x, hx2, hx3⟩ := solve_two_three (Or.inr h84) P2 P3 h2nn' h3nn'
      refine ⟨x, fun i g => ?_⟩
      rcases hall_i i with rfl | rfl
      · rw [← hP3eq]; exact hx3 g
      · rw [← hP2eq]; exact hx2 g
  · have hp0_3 : p i0 = 3 := by
      have hsq90 : p i0 ^ 2 ∣ 90 := h90 ▸ hsq_p0
      rcases prime_dvd_90 (hprime i0) (h90 ▸ hp_dvd i0) with h | h | h
      · rw [h] at hsq90; exact absurd hsq90 (by decide)
      · exact h
      · rw [h] at hsq90; exact absurd hsq90 (by decide)
    have h3N : (P i0).toSubgroup.Normal := by
      let P3 : Sylow 3 G := sylowCast hp0_3 (P i0)
      have hN := order_90_sylow3_normal h90 P3
      rwa [sylowCast_toSubgroup] at hN
    exact False.elim (hnn i0 h3N)

end OMA.Proof_arxiv_2505_21222_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2505_21222_R1_H2_R1.H1 :=
  OMA.Proof_arxiv_2505_21222_R1_H2_R1_H1.solution_H1
