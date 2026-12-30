import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1
import Mathlib

/-!
# Centralizer orders in a simple group of order 20160

Let `x` have order 5 and let `N` be the normalizer of its subgroup.

* Centralizer orders 90 and 180 give 56 Sylow 5-subgroups. An element of order 3 that commutes with
  `x` fixes 11, 26 or 41 of them, and this number divides the group order (`no_three`).
* Orders 40 and 80 give a subgroup of index 21 that contains `N` (`exists_index`). For orders 240
  and 480 the group `N` has index 21. The action on 21 cosets is by even permutations. So an
  involution that commutes with `x` has one fixed point, and a Sylow 2-subgroup of the centralizer
  acts freely on 20 points (`no_eight`).
* Order 30 gives an element `z` of order 3 whose subgroup has a normalizer of order 360 (`thirty`).
  An involution of the centralizer commutes with `z` (`H1`) or inverts it (`H2`).

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1

open OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1 (perm_injective not_comm index_ge sylow_data)

open MulAction

section Main

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

omit [IsSimpleGroup G] in
/-- An element of order prime to 4 that fixes a Sylow 5-subgroup `Q` of order 5 centralizes it. -/
theorem le_centralizer_of_fix [Fact (Nat.Prime 5)] (y : G) (hy : (orderOf y).Coprime 4) (Q : Sylow 5 G)
    (hQ : Nat.card Q = 5) (h : y • Q = Q) : (Q : Subgroup G) ≤ centralizer {y} := by
  have hyN : y ∈ normalizer ((Q : Subgroup G) : Set G) := Sylow.smul_eq_iff_mem_normalizer.mp h
  have hcyc : IsCyclic Q := isCyclic_of_prime_card hQ
  let y' : normalizer ((Q : Subgroup G) : Set G) := ⟨y, hyN⟩
  have hy' : orderOf y' = orderOf y := by rw [← Subgroup.orderOf_coe]
  have h1 : orderOf ((Q : Subgroup G).normalizerMonoidHom y') ∣ orderOf y := by
    rw [← hy']; exact orderOf_map_dvd _ _
  have h2 : orderOf ((Q : Subgroup G).normalizerMonoidHom y') ∣ 4 := by
    have := orderOf_dvd_natCard ((Q : Subgroup G).normalizerMonoidHom y')
    rwa [IsCyclic.card_mulAut, show Nat.card (Q : Subgroup G) = 5 from hQ,
      Nat.totient_prime (by norm_num)] at this
  have h3 : (Q : Subgroup G).normalizerMonoidHom y' = 1 :=
    orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hy h1 h2)
  have h4 : y' ∈ (Q : Subgroup G).normalizerMonoidHom.ker := h3
  rw [normalizerMonoidHom_ker, Subgroup.mem_subgroupOf] at h4
  intro q hq
  exact Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp h4 q hq)

omit [IsSimpleGroup G] in
/-- The Sylow 5-subgroups fixed by `y` correspond to those of the centralizer of `y`. -/
theorem card_fix [Fact (Nat.Prime 5)] (y : G) (hy : (orderOf y).Coprime 4)
    (h5 : 5 ∣ Nat.card (centralizer {y})) (hS : ∀ Q : Sylow 5 G, Nat.card Q = 5) :
    Nat.card {Q : Sylow 5 G // y • Q = Q} = Nat.card (Sylow 5 (centralizer {y})) := by
  apply Nat.card_congr
  refine Equiv.ofBijective
    (fun Q => Q.1.subtype (le_centralizer_of_fix y hy Q.1 (hS Q.1) Q.2)) ⟨?_, ?_⟩
  · intro Q R h
    exact Subtype.ext (Sylow.subtype_injective h)
  · intro S
    have hS5 : 5 ∣ Nat.card S := S.dvd_card_of_dvd_card h5
    let K : Subgroup G := (S : Subgroup (centralizer {y})).map (centralizer {y}).subtype
    have hKp : IsPGroup 5 K := S.isPGroup'.map _
    obtain ⟨Q, hQ⟩ := hKp.exists_le_sylow
    have hcK : Nat.card K = Nat.card S :=
      Nat.card_congr (((S : Subgroup (centralizer {y})).equivMapOfInjective _
        (centralizer {y}).subtype_injective).toEquiv.symm)
    have hKQ : K = Q := by
      apply Subgroup.eq_of_le_of_card_ge hQ
      rw [hcK]
      exact (hS Q).le.trans (Nat.le_of_dvd Nat.card_pos hS5)
    have hle : (Q : Subgroup G) ≤ centralizer {y} := by
      rw [← hKQ]; exact Subgroup.map_subtype_le _
    have hfix : y • Q = Q := by
      rw [Sylow.smul_eq_iff_mem_normalizer]
      apply Subgroup.centralizer_le_normalizer
      rw [Subgroup.mem_centralizer_iff]
      intro q hq
      exact Subgroup.mem_centralizer_singleton_iff.mp (hle hq)
    refine ⟨⟨Q, hfix⟩, ?_⟩
    apply Sylow.ext
    change (Q : Subgroup G).subgroupOf (centralizer {y}) = S
    rw [← hKQ]
    exact Subgroup.comap_map_eq_self_of_injective (centralizer {y}).subtype_injective _

/-- The action on a transitive set with more than one point is faithful. -/
theorem faithful [Fact (Nat.Prime 5)] (hX : Nat.card (Sylow 5 G) ≠ 1) (g : G)
    (h : ∀ Q : Sylow 5 G, g • Q = Q) : g = 1 := by
  have hg : g ∈ (MulAction.toPermHom G (Sylow 5 G)).ker := by
    rw [MonoidHom.mem_ker]; ext1 Q; exact h Q
  rcases (inferInstance : (MulAction.toPermHom G (Sylow 5 G)).ker.Normal).eq_bot_or_eq_top
    with hb | ht
  · rw [hb] at hg; exact Subgroup.mem_bot.mp hg
  · exfalso
    apply hX
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun P Q => ?_⟩, inferInstance⟩
    obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq G P Q
    have ha : a ∈ (MulAction.toPermHom G (Sylow 5 G)).ker := ht ▸ Subgroup.mem_top a
    exact (DFunLike.congr_fun (MonoidHom.mem_ker.mp ha) P).symm


theorem setup (hG : Nat.card G = 20160) [Fact (Nat.Prime 5)] (x : G) (hx : orderOf x = 5) :
    ∃ e : ℕ, (e = 2 ∨ e = 4) ∧ Nat.card (Sylow 5 G) % 5 = 1 ∧ 8 ≤ Nat.card (Sylow 5 G) ∧
      Nat.card (centralizer {x}) * e * Nat.card (Sylow 5 G) = 20160 ∧
      (∀ Q : Sylow 5 G, Nat.card Q = 5) ∧
      ∃ P : Sylow 5 G, (P : Subgroup G) = zpowers x ∧ ∀ Q : Sylow 5 G, x • Q = Q → Q = P := by
  have hnc := not_comm hG
  obtain ⟨e, he, he1, hn, hce, hnt⟩ := sylow_data hnc (by norm_num) x hx (by rw [hG]; norm_num)
  have hi := index_ge hG _ hnt
  have hcard := (normalizer (zpowers x : Set G)).card_mul_index
  rw [← hce, hG] at hcard
  have he2 : e = 2 ∨ e = 4 := by
    have : e ≤ 4 := Nat.le_of_dvd (by norm_num) he
    interval_cases e <;> simp_all
  have hfac : (Nat.card G).factorization 5 = 1 := by
    have h1 := (Nat.Prime.dvd_iff_one_le_factorization (p := 5) (by norm_num) Nat.card_pos.ne').mp
      (by rw [hG]; norm_num : 5 ∣ Nat.card G)
    have h3 := mt (Nat.Prime.pow_dvd_iff_le_factorization (p := 5) (k := 2) (by norm_num)
      Nat.card_pos.ne').mpr (by rw [hG]; norm_num : ¬ 5 ^ 2 ∣ Nat.card G)
    omega
  have hS : ∀ Q : Sylow 5 G, Nat.card Q = 5 := by
    intro Q; rw [Q.card_eq_multiplicity, hfac, pow_one]
  have hcx : Nat.card (zpowers x) = 5 := by rw [Nat.card_zpowers, hx]
  let P : Sylow 5 G := Sylow.ofCard (zpowers x) (by rw [hcx, hfac, pow_one])
  have hX : Nat.card (Sylow 5 G) = (normalizer (zpowers x : Set G)).index :=
    P.card_eq_index_normalizer
  rw [← hX] at hn hi hcard
  refine ⟨e, he2, hn, hi, hcard, hS, P, rfl, ?_⟩
  intro Q hQ
  have hpg : IsPGroup 5 (zpowers x) := P.isPGroup'
  have h1 : zpowers x ≤ Q := by
    rw [← hpg.sylow_mem_fixedPoints_iff]
    intro g
    exact (Subgroup.zpowers_le.mpr (show x ∈ stabilizer G Q from hQ)) g.property
  apply Sylow.ext
  exact (Subgroup.eq_of_le_of_card_ge h1 (by rw [hcx]; exact (hS Q).le)).symm

/-- If there are 56 Sylow 5-subgroups, no element of order 3 commutes with an element of order 5. -/
theorem no_three (hG : Nat.card G = 20160) [Fact (Nat.Prime 5)] (x y : G) (hx : orderOf x = 5)
    (hy : orderOf y = 3) (hxy : x * y = y * x) (hS : ∀ Q : Sylow 5 G, Nat.card Q = 5) :
    Nat.card (Sylow 5 G) ≠ 56 := by
  intro h56
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hy5 : 5 ∣ Nat.card (centralizer {y}) := by
    have := orderOf_dvd_natCard (⟨x, Subgroup.mem_centralizer_singleton_iff.mpr hxy⟩ :
      centralizer {y})
    rwa [← Subgroup.orderOf_coe, hx] at this
  have hF := card_fix y (by rw [hy]; norm_num) hy5 hS
  have hF1 : Nat.card {Q : Sylow 5 G // y • Q = Q} % 5 = 1 := by
    rw [hF]; exact card_sylow_modEq_one 5 _
  have hF3 : Nat.card {Q : Sylow 5 G // y • Q = Q} ∣ 20160 := by
    rw [hF, ← hG]
    exact ((default : Sylow 5 (centralizer {y})).card_dvd_index.trans
      (Subgroup.index_dvd_card _)).trans (Subgroup.card_subgroup_dvd_card _)
  have hF2 : Nat.card (Sylow 5 G) % 3 = Nat.card {Q : Sylow 5 G // y • Q = Q} % 3 := by
    have hpg : IsPGroup 3 (zpowers y) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy, pow_one])
    have h1 := hpg.card_modEq_card_fixedPoints (Sylow 5 G)
    rw [show Nat.card {Q : Sylow 5 G // y • Q = Q} =
      Nat.card (fixedPoints (zpowers y) (Sylow 5 G)) from ?_]
    · exact h1
    · apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro Q
      constructor
      · intro h g
        exact (Subgroup.zpowers_le.mpr (show y ∈ stabilizer G Q from h)) g.property
      · intro h; exact h ⟨y, Subgroup.mem_zpowers y⟩
  have hF4 : Nat.card {Q : Sylow 5 G // y • Q = Q} < Nat.card (Sylow 5 G) := by
    refine lt_of_le_of_ne (Nat.card_le_card_of_injective _ Subtype.val_injective) fun h => ?_
    have hsurj := ((Nat.bijective_iff_injective_and_card
      (Subtype.val : {Q : Sylow 5 G // y • Q = Q} → Sylow 5 G)).mpr
      ⟨Subtype.val_injective, h⟩).2
    have h1 := faithful (by omega) y fun Q => by
      obtain ⟨R, rfl⟩ := hsurj Q; exact R.2
    rw [h1, orderOf_one] at hy; omega
  rw [h56] at hF2 hF4
  generalize Nat.card {Q : Sylow 5 G // y • Q = Q} = F at *
  have key : ∀ F : Fin 56, F.1 % 5 = 1 → 56 % 3 = F.1 % 3 → ¬ F.1 ∣ 20160 := by decide +kernel
  exact key ⟨F, hF4⟩ hF1 hF2 hF3


omit [IsSimpleGroup G] in
theorem mem_norm (D : Subgroup G) (g : G) (h : ∀ d ∈ D, g * d * g⁻¹ ∈ D) :
    g ∈ normalizer (D : Set G) := by
  have h1 : D.map (MulAut.conj g).toMonoidHom = D := by
    apply Subgroup.eq_of_le_of_card_ge
    · rintro _ ⟨d, hd, rfl⟩; exact h d hd
    · exact (Nat.card_congr (D.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv).le
  rw [Subgroup.mem_normalizer_iff]
  intro d
  refine ⟨h d, fun hd => ?_⟩
  rw [← h1] at hd
  obtain ⟨d', hd', he⟩ := hd
  have : g * d' * g⁻¹ = g * d * g⁻¹ := he
  rwa [← mul_left_cancel (mul_right_cancel this)]

omit [IsSimpleGroup G] in
/-- On the cosets of a subgroup that contains the normalizer of `⟨x⟩`, the element `x` has only
one fixed point. -/
theorem fix_unique (hS : ∀ Q : Sylow 5 G, Nat.card Q = 5) [Fact (Nat.Prime 5)] (x : G)
    (hx : orderOf x = 5) (H : Subgroup G) (hH : normalizer (zpowers x : Set G) ≤ H) (q : G ⧸ H)
    (hq : x • q = q) : q = ((1 : G) : G ⧸ H) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have h1 : g⁻¹ * x * g ∈ H := by
    have h2 : ((x * g : G) : G ⧸ H) = (g : G ⧸ H) := hq
    have h3 := H.inv_mem (QuotientGroup.eq.mp h2)
    simpa [mul_assoc] using h3
  have hxH : x ∈ H := hH (Subgroup.le_normalizer (Subgroup.mem_zpowers x))
  have syl : ∀ a : H, orderOf a = 5 → ∃ Q : Sylow 5 H, (Q : Subgroup H) = zpowers a := by
    intro a ha
    have hp : IsPGroup 5 (zpowers a) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha, pow_one])
    obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
    refine ⟨Q, (Subgroup.eq_of_le_of_card_ge hQ ?_).symm⟩
    obtain ⟨R, hR⟩ := (Q.isPGroup'.map H.subtype).exists_le_sylow
    have h4 := Subgroup.card_le_of_le hR
    have h5 : Nat.card ((Q : Subgroup H).map H.subtype) = Nat.card Q :=
      (Nat.card_congr ((Q : Subgroup H).equivMapOfInjective _ H.subtype_injective).toEquiv).symm
    rw [h5] at h4
    rw [Nat.card_zpowers, ha]
    exact h4.trans (hS R).le
  obtain ⟨Q, hQ⟩ := syl ⟨x, hxH⟩ (by rw [← Subgroup.orderOf_coe]; exact hx)
  obtain ⟨R, hR⟩ := syl ⟨g⁻¹ * x * g, h1⟩ (by
    rw [← Subgroup.orderOf_coe]
    have : g⁻¹ * x * g = MulAut.conj g⁻¹ x := by simp
    change orderOf (g⁻¹ * x * g) = 5
    rw [this, MulEquiv.orderOf_eq]; exact hx)
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H R Q
  have h6 : h * ⟨g⁻¹ * x * g, h1⟩ * h⁻¹ ∈ (Q : Subgroup H) := by
    rw [← hh]
    exact ⟨⟨g⁻¹ * x * g, h1⟩, by
      change _ ∈ (R : Subgroup H)
      rw [hR]; exact Subgroup.mem_zpowers _, rfl⟩
  rw [hQ] at h6
  obtain ⟨k, hk⟩ := h6
  have h7 : x ^ k = (h * g⁻¹) * x * (h * g⁻¹)⁻¹ := by
    have := congrArg Subtype.val hk
    push_cast at this
    rw [show x ^ k = h * (g⁻¹ * x * g) * (h : G)⁻¹ from this]; group
  have h8 : (h : G) * g⁻¹ ∈ normalizer (zpowers x : Set G) := by
    apply mem_norm
    rintro _ ⟨j, rfl⟩
    refine ⟨k * j, ?_⟩
    change x ^ (k * j) = (h * g⁻¹) * x ^ j * (h * g⁻¹)⁻¹
    rw [zpow_mul, h7, conj_zpow]
  have h9 := H.mul_mem (H.inv_mem h.property) (hH h8)
  rw [inv_mul_cancel_left] at h9
  exact QuotientGroup.eq.mpr (by simpa using H.inv_mem h9)

omit [Finite G] in
/-- A finite nonabelian simple group acts on cosets by even permutations. -/
theorem sign_one (hG : Nat.card G = 20160) {Y : Type*} [Fintype Y] [DecidableEq Y] [MulAction G Y]
    (g : G) : Equiv.Perm.sign (MulAction.toPermHom G Y g) = 1 := by
  let f : G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom G Y)
  have hg : g ∈ f.ker := by
    rcases (inferInstance : f.ker.Normal).eq_bot_or_eq_top with hb | ht
    · exfalso
      have h1 := Nat.card_le_card_of_injective f ((MonoidHom.ker_eq_bot_iff f).mp hb)
      rw [hG, Nat.card_eq_fintype_card, Fintype.card_units_int] at h1
      omega
    · rw [ht]; exact Subgroup.mem_top g
  exact hg

/-- The number of points moved by an even involution is a multiple of 4. -/
theorem four_dvd {Y : Type*} [Fintype Y] [DecidableEq Y] (s : Equiv.Perm Y) (h2 : orderOf s = 2)
    (hs : Equiv.Perm.sign s = 1) : 4 ∣ s.support.card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := Equiv.Perm.cycleType_prime_order (σ := s) (by rw [h2]; norm_num)
  have h3 := Equiv.Perm.sum_cycleType s
  have h4 := Equiv.Perm.sign_of_cycleType s
  rw [hn, h2, Multiset.sum_replicate, smul_eq_mul] at h3
  rw [hn, h2, Multiset.sum_replicate, Multiset.card_replicate, hs, smul_eq_mul] at h4
  have h5 : Even ((n + 1) * 2 + (n + 1)) := by
    by_contra ho
    rw [(Nat.not_even_iff_odd.mp ho).neg_one_pow] at h4
    exact absurd h4 (by decide)
  rw [← h3]
  obtain ⟨k, hk⟩ := h5
  omega

/-- An involution that commutes with `x` moves a multiple of 4 cosets and fixes 1 modulo 5. -/
theorem inv_count (hG : Nat.card G = 20160) (hS : ∀ Q : Sylow 5 G, Nat.card Q = 5)
    [Fact (Nat.Prime 5)] (x : G) (hx : orderOf x = 5) (H : Subgroup G)
    (hH : normalizer (zpowers x : Set G) ≤ H) (hHt : H ≠ ⊤) (w : G) (hw : orderOf w = 2)
    (hc : Commute w x) :
    ∃ m, 4 ∣ m ∧ m ≠ 0 ∧ m + Nat.card {q : G ⧸ H // w • q = q} = H.index ∧
      Nat.card {q : G ⧸ H // w • q = q} % 5 = 1 ∧ w • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
  classical
  have hYf := Fintype.ofFinite (G ⧸ H)
  have hY : Fintype.card (G ⧸ H) = H.index := by rw [← Nat.card_eq_fintype_card]; rfl
  have hinj := perm_injective H hHt
  let o : G ⧸ H := ((1 : G) : G ⧸ H)
  have hxo : x • o = o := by
    have hxH : x ∈ H := hH (Subgroup.le_normalizer (Subgroup.mem_zpowers x))
    change ((x * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    exact QuotientGroup.eq.mpr (by simpa using H.inv_mem hxH)
  have hfix := fix_unique hS x hx H hH
  let s := MulAction.toPermHom G (G ⧸ H) w
  have hs : orderOf s = 2 := by rw [orderOf_injective _ hinj]; exact hw
  have h4 := four_dvd s hs (sign_one hG w)
  have hsupp : s.support.card + Nat.card {q : G ⧸ H // w • q = q} = H.index := by
    have h5 : s.support = Finset.univ.filter (fun q => ¬ w • q = q) := by
      ext q; simp only [Equiv.Perm.mem_support, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Iff.rfl
    rw [h5, Nat.card_eq_fintype_card, Fintype.card_subtype, add_comm,
      Finset.card_filter_add_card_filter_not, Finset.card_univ, hY]
  let actx : MulAction (zpowers x) {q : G ⧸ H // w • q = q} :=
    { smul := fun g q => ⟨(g : G) • q.1, by
        have hcg : Commute w (g : G) := by
          obtain ⟨_, k, rfl⟩ := g; exact hc.zpow_right k
        rw [smul_smul, hcg.eq, ← smul_smul, q.2]⟩
      one_smul := fun q => Subtype.ext (one_smul G q.1)
      mul_smul := fun a b q => Subtype.ext (mul_smul (a : G) (b : G) q.1) }
  have hpg : IsPGroup 5 (zpowers x) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
  have hwo : w • o = o := by
    apply hfix; rw [smul_smul, ← hc.eq, ← smul_smul, hxo]
  have h6 := hpg.card_modEq_card_fixedPoints {q : G ⧸ H // w • q = q}
  have h7 : Nat.card (fixedPoints (zpowers x) {q : G ⧸ H // w • q = q}) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨⟨⟨o, hwo⟩, ?_⟩⟩⟩
    · apply Subtype.ext; apply Subtype.ext
      have ha := congrArg Subtype.val (a.2 ⟨x, Subgroup.mem_zpowers x⟩)
      have hb := congrArg Subtype.val (b.2 ⟨x, Subgroup.mem_zpowers x⟩)
      exact (hfix _ ha).trans (hfix _ hb).symm
    · rintro ⟨_, k, rfl⟩
      exact Subtype.ext (Subgroup.zpow_mem (stabilizer G o) hxo k)
  rw [h7] at h6
  have h8 : Nat.card {q : G ⧸ H // w • q = q} % 5 = 1 := h6
  have h9 : s.support.card ≠ 0 := by
    intro h
    rw [Finset.card_eq_zero, Equiv.Perm.support_eq_empty_iff] at h
    rw [h, orderOf_one] at hs; omega
  exact ⟨_, h4, h9, hsupp, h8, hwo⟩

/-- If there is a subgroup of index 21 that contains the normalizer of `⟨x⟩`, then 8 does not
divide the order of the centralizer of `x`. -/
theorem no_eight (hG : Nat.card G = 20160) (hS : ∀ Q : Sylow 5 G, Nat.card Q = 5)
    [Fact (Nat.Prime 5)] (x : G) (hx : orderOf x = 5) (H : Subgroup G)
    (hH : normalizer (zpowers x : Set G) ≤ H) (h21 : H.index = 21) :
    ¬ 8 ∣ Nat.card (centralizer {x}) := by
  classical
  intro h8
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hYf := Fintype.ofFinite (G ⧸ H)
  have hY : Fintype.card (G ⧸ H) = 21 := by rw [← Nat.card_eq_fintype_card]; exact h21
  have hHt : H ≠ ⊤ := by rintro rfl; rw [Subgroup.index_top] at h21; omega
  let o : G ⧸ H := ((1 : G) : G ⧸ H)
  have hxo : x • o = o := by
    have hxH : x ∈ H := hH (Subgroup.le_normalizer (Subgroup.mem_zpowers x))
    change ((x * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    exact QuotientGroup.eq.mpr (by simpa using H.inv_mem hxH)
  have hfix := fix_unique hS x hx H hH
  -- an involution that commutes with `x` fixes only `o`
  have inv : ∀ w : G, orderOf w = 2 → Commute w x → ∀ q : G ⧸ H, w • q = q → q = o := by
    intro w hw hc q hq
    obtain ⟨m, h1, h2, h3, h4, hwo⟩ := inv_count hG hS x hx H hH hHt w hw hc
    rw [h21] at h3
    have h10 : Nat.card {q : G ⧸ H // w • q = q} = 1 := by omega
    have := (Nat.card_eq_one_iff_unique.mp h10).1
    exact congrArg Subtype.val (this.elim ⟨q, hq⟩ ⟨o, hwo⟩)
  let S : Sylow 2 (centralizer {x}) := default
  have hS8 : 2 ^ 3 ∣ Nat.card S := S.pow_dvd_card_of_pow_dvd_card h8
  have hcS : ∀ u : S, Commute ((u : centralizer {x}) : G) x := fun u =>
    Subgroup.mem_centralizer_singleton_iff.mp (u : centralizer {x}).property
  let K : Subgroup G := (S : Subgroup (centralizer {x})).map (centralizer {x}).subtype
  have hK8 : 8 ∣ Nat.card K := by
    have : Nat.card K = Nat.card S := (Nat.card_congr
      ((S : Subgroup (centralizer {x})).equivMapOfInjective _
        (centralizer {x}).subtype_injective).toEquiv).symm
    rw [this]; exact hS8
  have hKp : IsPGroup 2 K := S.isPGroup'.map _
  have hKc : ∀ u ∈ K, Commute u x := by
    rintro _ ⟨u, hu, rfl⟩; exact hcS ⟨u, hu⟩
  have hKo : ∀ u ∈ K, u • o = o := by
    intro u hu
    apply hfix; rw [smul_smul, ← (hKc u hu).eq, ← smul_smul, hxo]
  have hKf : ∀ u ∈ K, u ≠ 1 → ∀ q : G ⧸ H, u • q = q → q = o := by
    intro u hu hu1 q hq
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hKp) ⟨u, hu⟩
    rw [← Subgroup.orderOf_coe] at hk
    change orderOf u = 2 ^ k at hk
    have hk0 : k ≠ 0 := by
      rintro rfl; rw [pow_zero, orderOf_eq_one_iff] at hk; exact hu1 hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hw : orderOf (u ^ 2 ^ j) = 2 := by
      rw [orderOf_pow_of_dvd (by positivity) (by rw [hk]; exact pow_dvd_pow 2 (Nat.le_succ j)), hk,
        Nat.succ_eq_add_one, pow_succ, Nat.mul_div_cancel_left _ (by positivity)]
    exact inv _ hw ((hKc u hu).pow_left _) q (Subgroup.pow_mem (stabilizer G q) hq _)
  have := Fintype.ofFinite K
  have := Fintype.ofFinite (orbitRel.Quotient K (G ⧸ H))
  have hB := sum_card_fixedBy_eq_card_orbits_mul_card_group K (G ⧸ H)
  have h1 : ∀ g : K, Fintype.card (fixedBy (G ⧸ H) g) = 1 + if g = 1 then 20 else 0 := by
    intro g
    split_ifs with hg
    · subst hg
      rw [← Nat.card_eq_fintype_card, fixedBy_one_eq_univ, Nat.card_univ,
        Nat.card_eq_fintype_card, hY]
    · rw [Fintype.card_eq_one_iff]
      exact ⟨⟨o, hKo g g.2⟩, fun q => Subtype.ext
        (hKf g g.2 (fun h => hg (Subtype.ext h)) q.1 q.2)⟩
  rw [Finset.sum_congr rfl (fun g _ => h1 g), Finset.sum_add_distrib, Finset.sum_ite_eq'] at hB
  simp only [Finset.sum_const, Finset.card_univ, Finset.mem_univ, if_true, smul_eq_mul,
    mul_one] at hB
  rw [← Nat.card_eq_fintype_card (α := K)] at hB
  have h20 : Nat.card K ∣ 20 := by
    rw [← Nat.dvd_add_right (dvd_refl (Nat.card K)), hB]
    exact Dvd.intro_left _ rfl
  exact absurd (hK8.trans h20) (by norm_num)

/-- If the normalizer of `⟨x⟩` has order 160 and the centralizer order is a multiple of 8, there
is a subgroup of index 21 that contains the normalizer. -/
theorem exists_index (hG : Nat.card G = 20160) (hS : ∀ Q : Sylow 5 G, Nat.card Q = 5)
    [Fact (Nat.Prime 5)] (x : G) (hx : orderOf x = 5)
    (hN : Nat.card (normalizer (zpowers x : Set G)) = 160) (s : ℕ) (hs8 : 8 ≤ s)
    (hs : Nat.card (centralizer {x}) = s * 5) (hs2 : ∃ k, s = 2 ^ k) :
    ∃ H : Subgroup G, normalizer (zpowers x : Set G) ≤ H ∧ H.index = 21 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  let N : Subgroup G := normalizer (zpowers x : Set G)
  let C : Subgroup G := centralizer {x}
  have hxC : x ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have hxN : x ∈ N := Subgroup.le_normalizer (Subgroup.mem_zpowers x)
  obtain ⟨k, hk⟩ := hs2
  have hcop : Nat.Coprime s 5 := by
    rw [hk]; exact Nat.Coprime.pow_left k (by norm_num)
  let S : Sylow 2 C := default
  have hSc : Nat.card S = s := by
    apply Nat.dvd_antisymm
    · obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp S.isPGroup'
      have h1 : Nat.card S ∣ s * 5 := hs ▸ Subgroup.card_subgroup_dvd_card (S : Subgroup C)
      refine Nat.Coprime.dvd_of_dvd_mul_right ?_ h1
      rw [show Nat.card S = 2 ^ j from hj]
      exact Nat.Coprime.pow_left j (by norm_num)
    · rw [hk]
      apply S.pow_dvd_card_of_pow_dvd_card
      rw [← hk]; exact ⟨5, hs⟩
  have hSn : (S : Subgroup C).Normal := by
    rw [← Subgroup.normalizer_eq_top_iff]
    apply Subgroup.eq_top_of_card_eq
    apply Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _)
    rw [show Nat.card C = s * 5 from hs]
    have a8 : s ∣ Nat.card (normalizer ((S : Subgroup C) : Set C)) := by
      rw [← hSc]; exact Subgroup.card_dvd_of_le Subgroup.le_normalizer
    have a5 : 5 ∣ Nat.card (normalizer ((S : Subgroup C) : Set C)) := by
      have hmem : (⟨x, hxC⟩ : C) ∈ normalizer ((S : Subgroup C) : Set C) := by
        apply Subgroup.centralizer_le_normalizer
        rw [Subgroup.mem_centralizer_iff]
        intro g _
        exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp g.property)
      have := orderOf_dvd_natCard (⟨_, hmem⟩ : normalizer ((S : Subgroup C) : Set C))
      rwa [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe, hx] at this
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop a8 a5
  let K : Subgroup G := (S : Subgroup C).map C.subtype
  have hKc : Nat.card K = s := by
    rw [← hSc]
    exact (Nat.card_congr ((S : Subgroup C).equivMapOfInjective _ C.subtype_injective).toEquiv).symm
  have hKp : IsPGroup 2 K := S.isPGroup'.map _
  have hKC : K ≤ C := Subgroup.map_subtype_le _
  have hKchar : ∀ u ∈ C, IsPGroup 2 (zpowers u) → u ∈ K := by
    intro u hu hp
    have hp' : IsPGroup 2 (zpowers (⟨u, hu⟩ : C)) := by
      obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp hp
      apply IsPGroup.of_card (n := j)
      rw [Nat.card_zpowers, ← Subgroup.orderOf_coe, ← Nat.card_zpowers]; exact hj
    obtain ⟨Q, hQ⟩ := hp'.exists_le_sylow
    have hQS : S = Q := by
      have h1 : (S : Subgroup C) ≤ Q := IsPGroup.le_sylow_of_normal S.isPGroup' Q
      apply Sylow.ext
      apply Subgroup.eq_of_le_of_card_ge h1
      exact (S.card_eq_multiplicity.trans Q.card_eq_multiplicity.symm).ge
    refine ⟨⟨u, hu⟩, ?_, rfl⟩
    change _ ∈ (S : Subgroup C)
    rw [hQS]; exact hQ (Subgroup.mem_zpowers _)
  have hKN : ∀ n ∈ N, ∀ u ∈ K, n * u * n⁻¹ ∈ K := by
    intro n hn u hu
    apply hKchar
    · have h1 : n⁻¹ * x * n⁻¹⁻¹ ∈ zpowers x :=
        (Subgroup.mem_normalizer_iff.mp (inv_mem hn) x).mp (Subgroup.mem_zpowers x)
      obtain ⟨j, hj⟩ := h1
      have h2 : Commute u (n⁻¹ * x * n⁻¹⁻¹) := by
        rw [← hj]
        exact (show Commute u x from
          Subgroup.mem_centralizer_singleton_iff.mp (hKC hu)).zpow_right j
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      calc n * u * n⁻¹ * x = n * (u * (n⁻¹ * x * n⁻¹⁻¹)) * n⁻¹ := by group
        _ = n * ((n⁻¹ * x * n⁻¹⁻¹) * u) * n⁻¹ := by rw [h2.eq]
        _ = x * (n * u * n⁻¹) := by group
    · obtain ⟨j, hj⟩ := (IsPGroup.iff_orderOf.mp hKp) ⟨u, hu⟩
      rw [← Subgroup.orderOf_coe] at hj
      apply IsPGroup.of_card (n := j)
      rw [Nat.card_zpowers, show n * u * n⁻¹ = MulAut.conj n u from rfl, MulEquiv.orderOf_eq]
      exact hj
  have hKleN : K ≤ N := by
    intro u hu
    apply Subgroup.centralizer_le_normalizer
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨j, rfl⟩
    exact ((show Commute u x from
      Subgroup.mem_centralizer_singleton_iff.mp (hKC hu)).zpow_right j).eq.symm
  -- a Sylow 2-subgroup of the normalizer
  have hKNn : (K.subgroupOf N).Normal := ⟨fun a ha g => hKN g g.2 a ha⟩
  have hKNp : IsPGroup 2 (K.subgroupOf N) := hKp.comap_of_injective _ N.subtype_injective
  let V : Sylow 2 N := default
  have hKV : K.subgroupOf N ≤ V := IsPGroup.le_sylow_of_normal hKNp V
  let U : Subgroup G := (V : Subgroup N).map N.subtype
  have hUc : Nat.card U = 2 ^ 5 := by
    have h1 : Nat.card U = Nat.card V :=
      (Nat.card_congr ((V : Subgroup N).equivMapOfInjective _ N.subtype_injective).toEquiv).symm
    rw [h1]
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp V.isPGroup'
    have h2 : 2 ^ 5 ∣ Nat.card V := V.pow_dvd_card_of_pow_dvd_card (by
      rw [show Nat.card N = 160 from hN]; norm_num)
    have h3 : Nat.card V ∣ 2 ^ 5 * 5 := by
      have := Subgroup.card_subgroup_dvd_card (V : Subgroup N)
      rw [show Nat.card N = 160 from hN] at this
      exact this
    apply Nat.dvd_antisymm _ h2
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ h3
    rw [show Nat.card V = 2 ^ j from hj]
    exact Nat.Coprime.pow_left j (by norm_num)
  have hUN : U ≤ N := Subgroup.map_subtype_le _
  have hKU : K ≤ U := fun u hu => ⟨⟨u, hKleN hu⟩, hKV hu, rfl⟩
  obtain ⟨T, hTc, hUT⟩ := Sylow.exists_subgroup_card_pow_succ (p := 2) (n := 5)
    (by rw [hG]; norm_num) hUc
  obtain ⟨t, htT, htN⟩ : ∃ t ∈ T, t ∉ N := by
    by_contra! h
    have h1 := Subgroup.card_dvd_of_le (show T ≤ N from h)
    rw [hTc, show Nat.card N = 160 from hN] at h1
    revert h1; decide
  have hi2 : (U.subgroupOf T).index = 2 := by
    have h1 := Subgroup.relIndex_mul_relIndex ⊥ U T bot_le hUT
    rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, hUc, hTc] at h1
    change U.relIndex T = 2
    omega
  have hUn : (U.subgroupOf T).Normal := Subgroup.normal_of_index_eq_two hi2
  have hconj : ∀ a ∈ T, ∀ u ∈ U, a * u * a⁻¹ ∈ U := fun a ha u hu =>
    hUn.conj_mem ⟨u, hUT hu⟩ hu ⟨a, ha⟩
  have htt : t * t ∈ U := Subgroup.mul_self_mem_of_index_two hi2 ⟨t, htT⟩
  let D : Subgroup G := K ⊓ K.comap (MulAut.conj t⁻¹).toMonoidHom
  have hD : ∀ d, d ∈ D ↔ d ∈ K ∧ t⁻¹ * d * t⁻¹⁻¹ ∈ K := fun d => Iff.rfl
  have hDb : D ≠ ⊥ := by
    intro hb
    let f : K × K → U := fun a => ⟨a.1 * (t * a.2 * t⁻¹),
      mul_mem (hKU a.1.2) (hconj t htT _ (hKU a.2.2))⟩
    have hf : Function.Injective f := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h1 : (a : G) * (t * b * t⁻¹) = a' * (t * b' * t⁻¹) := congrArg Subtype.val h
      have h2 : (a' : G)⁻¹ * a = t * (b' * (b : G)⁻¹) * t⁻¹ := by
        have : (a : G) = a' * (t * b' * t⁻¹) * (t * b * t⁻¹)⁻¹ := by rw [← h1]; group
        rw [this]; group
      have h3 : (a' : G)⁻¹ * a ∈ D := by
        rw [hD]
        refine ⟨mul_mem (inv_mem a'.2) a.2, ?_⟩
        rw [h2]
        have : t⁻¹ * (t * (b' * (b : G)⁻¹) * t⁻¹) * t⁻¹⁻¹ = b' * (b : G)⁻¹ := by group
        rw [this]
        exact mul_mem b'.2 (inv_mem b.2)
      rw [hb, Subgroup.mem_bot] at h3
      have h4 : (a : G) = a' := (inv_mul_eq_one.mp h3).symm
      have h5 : (b : G) = b' := by
        rw [h4] at h1
        exact mul_left_cancel (mul_right_cancel (mul_left_cancel h1))
      exact Prod.ext (Subtype.ext h4) (Subtype.ext h5)
    have h1 := Nat.card_le_card_of_injective f hf
    rw [Nat.card_prod, hKc, hUc] at h1
    have := Nat.mul_le_mul hs8 hs8
    omega
  have hUD : U ≤ normalizer (D : Set G) := by
    intro u hu
    apply mem_norm
    intro d hd
    rw [hD] at hd ⊢
    refine ⟨hKN u (hUN hu) d hd.1, ?_⟩
    have h1 := hKN _ (hUN (hconj t⁻¹ (inv_mem htT) u hu)) _ hd.2
    have : t⁻¹ * u * t⁻¹⁻¹ * (t⁻¹ * d * t⁻¹⁻¹) * (t⁻¹ * u * t⁻¹⁻¹)⁻¹ =
      t⁻¹ * (u * d * u⁻¹) * t⁻¹⁻¹ := by group
    rwa [this] at h1
  have htD : t ∈ normalizer (D : Set G) := by
    apply mem_norm
    intro d hd
    rw [hD] at hd ⊢
    constructor
    · have h1 := hKN _ (hUN htt) _ hd.2
      have : t * t * (t⁻¹ * d * t⁻¹⁻¹) * (t * t)⁻¹ = t * d * t⁻¹ := by group
      rwa [this] at h1
    · have : t⁻¹ * (t * d * t⁻¹) * t⁻¹⁻¹ = d := by group
      rw [this]; exact hd.1
  have hxD : x ∈ normalizer (D : Set G) := by
    apply Subgroup.centralizer_le_normalizer
    rw [Subgroup.mem_centralizer_iff]
    intro d hd
    exact Subgroup.mem_centralizer_singleton_iff.mp (hKC ((hD d).mp hd).1)
  have hNH : N ≤ normalizer (D : Set G) := by
    have h1 : 2 ^ 5 ∣ Nat.card (N ⊓ normalizer (D : Set G) : Subgroup G) := by
      rw [← hUc]; exact Subgroup.card_dvd_of_le (le_inf hUN hUD)
    have h2 : 5 ∣ Nat.card (N ⊓ normalizer (D : Set G) : Subgroup G) := by
      have := orderOf_dvd_natCard
        (⟨x, hxN, hxD⟩ : (N ⊓ normalizer (D : Set G) : Subgroup G))
      rwa [← Subgroup.orderOf_coe, hx] at this
    have h3 : 2 ^ 5 * 5 ∣ Nat.card (N ⊓ normalizer (D : Set G) : Subgroup G) :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h1 h2
    have h4 : N ⊓ normalizer (D : Set G) = N := by
      apply Subgroup.eq_of_le_of_card_ge inf_le_left
      rw [show Nat.card N = 160 from hN]
      exact Nat.le_of_dvd Nat.card_pos h3
    exact inf_eq_left.mp h4
  refine ⟨normalizer (D : Set G), hNH, ?_⟩
  have hNi : N.index = 126 := by
    have := N.card_mul_index
    rw [show Nat.card N = 160 from hN, hG] at this; omega
  have hHt : normalizer (D : Set G) ≠ ⊤ := by
    intro h
    have hn : D.Normal := Subgroup.normalizer_eq_top_iff.mp h
    rcases hn.eq_bot_or_eq_top with h | h
    · exact hDb h
    · have h1 : D ≤ N := inf_le_left.trans hKleN
      have h2 := Subgroup.card_le_of_le h1
      rw [h, Subgroup.card_top, hG, show Nat.card N = 160 from hN] at h2
      omega
  have h8 := index_ge hG _ hHt
  have hdvd : (normalizer (D : Set G)).index ∣ 126 := hNi ▸ Subgroup.index_dvd_of_le hNH
  have hne : (normalizer (D : Set G)).index ≠ 126 := by
    intro h
    apply htN
    have h1 : N = normalizer (D : Set G) := by
      apply Subgroup.eq_of_le_of_card_ge hNH
      have h2 := (normalizer (D : Set G)).card_mul_index
      have h3 := N.card_mul_index
      rw [h] at h2
      rw [hNi] at h3
      omega
    rw [h1]; exact htD
  have hmod : (normalizer (D : Set G)).index % 5 = 1 := by
    have hpg : IsPGroup 5 (zpowers x) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
    have h1 := hpg.card_modEq_card_fixedPoints (G ⧸ normalizer (D : Set G))
    have hxo : x • ((1 : G) : G ⧸ normalizer (D : Set G)) = ((1 : G) : G ⧸ _) :=
      QuotientGroup.eq.mpr (by simpa using inv_mem hxD)
    have h7 : Nat.card (fixedPoints (zpowers x) (G ⧸ normalizer (D : Set G))) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun a b => ?_⟩, ⟨⟨((1 : G) : G ⧸ _), ?_⟩⟩⟩
      · apply Subtype.ext
        exact (fix_unique hS x hx _ hNH _ (a.2 ⟨x, Subgroup.mem_zpowers x⟩)).trans
          (fix_unique hS x hx _ hNH _ (b.2 ⟨x, Subgroup.mem_zpowers x⟩)).symm
      · rintro ⟨_, k, rfl⟩
        exact Subgroup.zpow_mem (stabilizer G _) hxo k
    rw [h7] at h1
    exact h1
  have key : ∀ i ∈ Nat.divisors 126, 8 ≤ i → i ≠ 126 → i % 5 = 1 → i = 21 := by decide +kernel
  exact key _ (Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩) h8 hne hmod

omit [IsSimpleGroup G] in
/-- The index of a subgroup that contains the normalizer of `⟨x⟩` is 1 modulo 5. -/
theorem index_mod (hS : ∀ Q : Sylow 5 G, Nat.card Q = 5) [Fact (Nat.Prime 5)] (x : G)
    (hx : orderOf x = 5) (H : Subgroup G) (hH : normalizer (zpowers x : Set G) ≤ H) :
    H.index % 5 = 1 := by
  have hpg : IsPGroup 5 (zpowers x) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
  have h1 := hpg.card_modEq_card_fixedPoints (G ⧸ H)
  have hxH : x ∈ H := hH (Subgroup.le_normalizer (Subgroup.mem_zpowers x))
  have hxo : x • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ _) :=
    QuotientGroup.eq.mpr (by simpa using inv_mem hxH)
  have h7 : Nat.card (fixedPoints (zpowers x) (G ⧸ H)) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨⟨((1 : G) : G ⧸ _), ?_⟩⟩⟩
    · apply Subtype.ext
      exact (fix_unique hS x hx _ hH _ (a.2 ⟨x, Subgroup.mem_zpowers x⟩)).trans
        (fix_unique hS x hx _ hH _ (b.2 ⟨x, Subgroup.mem_zpowers x⟩)).symm
    · rintro ⟨_, k, rfl⟩
      exact Subgroup.zpow_mem (stabilizer G _) hxo k
  rw [h7] at h1
  exact h1

/-- If the centralizer of `x` has order 30, an element `z` of order 3 in it generates a subgroup
whose normalizer has order 360 and contains the normalizer of `⟨x⟩`. -/
theorem thirty (hG : Nat.card G = 20160) (hS : ∀ Q : Sylow 5 G, Nat.card Q = 5)
    [Fact (Nat.Prime 5)] (x z w : G) (hx : orderOf x = 5) (hz : orderOf z = 3)
    (hw : orderOf w = 2) (hxz : Commute x z) (hwx : Commute w x)
    (hc : Nat.card (centralizer {x}) = 30) (hn : Nat.card (Sylow 5 G) = 336)
    (hX : Nat.card (Sylow 5 G) = (normalizer (zpowers x : Set G)).index) :
    normalizer (zpowers x : Set G) ≤ normalizer (zpowers z : Set G) ∧
      Nat.card (normalizer (zpowers z : Set G)) = 360 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let C : Subgroup G := centralizer {x}
  have hxC : x ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have hzC : z ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr hxz.symm
  have hx5 : x ^ 5 = 1 := hx ▸ pow_orderOf_eq_one x
  have hz3 : z ^ 3 = 1 := hz ▸ pow_orderOf_eq_one z
  have hchar : ∀ u ∈ C, u ^ 3 = 1 → u ∈ zpowers z := by
    intro u hu hu3
    let a : C := ⟨x * z, mul_mem hxC hzC⟩
    have ha : orderOf a = 15 := by
      rw [← Subgroup.orderOf_coe]
      change orderOf (x * z) = 15
      rw [hxz.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hz]; norm_num), hx, hz]
    have hi : (zpowers a).index = 2 := by
      have := (zpowers a).card_mul_index
      rw [Nat.card_zpowers, ha, show Nat.card C = 30 from hc] at this
      omega
    have h1 := Subgroup.mul_self_mem_of_index_two hi (⟨u, hu⟩ * ⟨u, hu⟩)
    obtain ⟨j, hj⟩ := h1
    have h2 : (x * z) ^ j = u := by
      have : (x * z) ^ j = u * u * (u * u) := congrArg Subtype.val hj
      rw [this]
      calc u * u * (u * u) = u ^ 3 * u := by
            simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = u := by rw [hu3, one_mul]
    refine ⟨j, ?_⟩
    have h3 : u ^ 10 = u := by
      calc u ^ 10 = (u ^ 3) ^ 3 * u := by group
        _ = u := by rw [hu3, one_pow, one_mul]
    have h4 : (x * z) ^ 10 = z := by
      rw [hxz.mul_pow]
      calc x ^ 10 * z ^ 10 = (x ^ 5) ^ 2 * ((z ^ 3) ^ 3 * z) := by group
        _ = z := by rw [hx5, hz3, one_pow, one_pow, one_mul, one_mul]
    change z ^ j = u
    rw [← h3, ← h2]
    conv_lhs => rw [← h4]
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have hle : normalizer (zpowers x : Set G) ≤ normalizer (zpowers z : Set G) := by
    intro g hg
    have hgz : g * z * g⁻¹ ∈ zpowers z := by
      apply hchar
      · have h1 : g⁻¹ * x * g⁻¹⁻¹ ∈ zpowers x :=
          (Subgroup.mem_normalizer_iff.mp (inv_mem hg) x).mp (Subgroup.mem_zpowers x)
        obtain ⟨j, hj⟩ := h1
        have h2 : Commute z (g⁻¹ * x * g⁻¹⁻¹) := by rw [← hj]; exact hxz.symm.zpow_right j
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        calc g * z * g⁻¹ * x = g * (z * (g⁻¹ * x * g⁻¹⁻¹)) * g⁻¹ := by group
          _ = g * ((g⁻¹ * x * g⁻¹⁻¹) * z) * g⁻¹ := by rw [h2.eq]
          _ = x * (g * z * g⁻¹) := by group
      · rw [conj_pow, hz3, mul_one, mul_inv_cancel]
    apply mem_norm
    rintro _ ⟨j, rfl⟩
    change g * z ^ j * g⁻¹ ∈ _
    rw [← conj_zpow]; exact Subgroup.zpow_mem _ hgz j
  refine ⟨hle, ?_⟩
  let H : Subgroup G := normalizer (zpowers z : Set G)
  have hHt : H ≠ ⊤ := by
    intro h
    have hcz : Nat.card (zpowers z) = 3 := by rw [Nat.card_zpowers, hz]
    rcases (Subgroup.normalizer_eq_top_iff.mp h).eq_bot_or_eq_top with h | h
    · rw [h, Subgroup.card_bot] at hcz; omega
    · rw [h, Subgroup.card_top, hG] at hcz; omega
  have h9 : 3 ^ (1 + 1) ∣ Nat.card H :=
    Sylow.prime_pow_dvd_card_normalizer (by rw [hG]; norm_num)
      (by rw [Nat.card_zpowers, hz, pow_one])
  have hmul := H.card_mul_index
  rw [hG] at hmul
  have h8 := index_ge hG H hHt
  have hmod := index_mod hS x hx H hle
  have hdvd : H.index ∣ 336 := by
    rw [← hn, hX]; exact Subgroup.index_dvd_of_le hle
  have h16 : H.index ≠ 16 := by
    intro h
    obtain ⟨m, a1, a2, a3, a4, -⟩ := inv_count hG hS x hx H hle hHt w hw hwx
    rw [h] at a3; omega
  have key : ∀ i ∈ Nat.divisors 336, 8 ≤ i → i % 5 = 1 → i ≠ 16 → i = 56 ∨ i = 21 ∨ i = 336 := by
    decide +kernel
  obtain ⟨j, hj⟩ := h9
  change Nat.card H = 360
  rcases key _ (Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩) h8 hmod h16 with h | h | h <;>
    rw [h] at hmul <;> omega

/-- An element that normalizes a subgroup of order 3 centralizes or inverts it. -/
theorem fix_or_inv (z w : G) (hz : orderOf z = 3) (h : w * z * w⁻¹ ∈ zpowers z) :
    w * z = z * w ∨ w * z * w⁻¹ = z⁻¹ := by
  classical
  have hz3 : z ^ 3 = 1 := hz ▸ pow_orderOf_eq_one z
  obtain ⟨j, hj, hj2⟩ := (mem_zpowers_iff_mem_range_orderOf (x := z)).mp h |> Finset.mem_image.mp
  rw [Finset.mem_range, hz] at hj
  have hj3 : z ^ j = w * z * w⁻¹ := hj2
  interval_cases j
  · exfalso
    rw [pow_zero] at hj3
    have h1 : z = 1 := by
      calc z = w⁻¹ * (w * z * w⁻¹) * w := by group
        _ = 1 := by rw [← hj3]; group
    rw [h1, orderOf_one] at hz; omega
  · left
    rw [pow_one] at hj3
    calc w * z = w * z * w⁻¹ * w := by group
      _ = z * w := by rw [← hj3]
  · right
    rw [← hj3, eq_inv_iff_mul_eq_one, ← pow_succ, hz3]

end Main

/-- **Centralizer order 30, first case.** The involution commutes with the element of order 3. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Nat.card S = 20160 →
    ∀ x z w : S, orderOf x = 5 → orderOf z = 3 → orderOf w = 2 → x * z = z * x → w * x = x * w →
      Nat.card (centralizer {x}) = 30 → Nat.card (normalizer (zpowers z : Set S)) = 360 →
      normalizer (zpowers x : Set S) ≤ normalizer (zpowers z : Set S) → w * z ≠ z * w

/-- **Centralizer order 30, second case.** The involution inverts the element of order 3. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Nat.card S = 20160 →
    ∀ x z w : S, orderOf x = 5 → orderOf z = 3 → orderOf w = 2 → x * z = z * x → w * x = x * w →
      Nat.card (centralizer {x}) = 30 → Nat.card (normalizer (zpowers z : Set S)) = 360 →
      normalizer (zpowers x : Set S) ≤ normalizer (zpowers z : Set S) → w * z * w⁻¹ ≠ z⁻¹

theorem main : H1 → H2 → OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1.H3 := by
  intro h1 h2 S _ _ _ hG x hx hmem
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨e, he, hn, hn8, hcard, hS, P, hP, hfix⟩ := setup hG x hx
  have hX : Nat.card (Sylow 5 S) = (normalizer (zpowers x : Set S)).index := by
    have h : (P : Set S) = (zpowers x : Set S) := congrArg (fun K : Subgroup S => (K : Set S)) hP
    rw [P.card_eq_index_normalizer, h]
  have hNi := (normalizer (zpowers x : Set S)).card_mul_index
  rw [← hX, hG] at hNi
  have hthree : 3 ∣ Nat.card (centralizer {x}) → ∃ y : S, orderOf y = 3 ∧ x * y = y * x := by
    intro h3
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := centralizer {x}) 3 h3
    rw [← Subgroup.orderOf_coe] at hy
    exact ⟨y, hy, (Subgroup.mem_centralizer_singleton_iff.mp y.property).symm⟩
  have h56 : 3 ∣ Nat.card (centralizer {x}) → Nat.card (Sylow 5 S) ≠ 56 := by
    intro h3
    obtain ⟨y, hy, hxy⟩ := hthree h3
    exact no_three hG x y hx hy hxy hS
  have h160 : ∀ s, 8 ≤ s → (∃ k, s = 2 ^ k) → 8 ∣ s → Nat.card (centralizer {x}) = s * 5 →
      Nat.card (Sylow 5 S) ≠ 126 := by
    intro s hs8 hs2 hs hc h126
    rw [h126] at hNi
    obtain ⟨H, hH, h21⟩ := exists_index hG hS x hx (by omega) s hs8 hc hs2
    exact no_eight hG hS x hx H hH h21 (hc ▸ hs.mul_right 5)
  have h21 : Nat.card (Sylow 5 S) = 21 → ¬ 8 ∣ Nat.card (centralizer {x}) := fun h =>
    no_eight hG hS x hx _ le_rfl (hX ▸ h)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h
  · obtain ⟨z, hz, hxz⟩ := hthree (by rw [h]; norm_num)
    obtain ⟨w', hw⟩ := exists_prime_orderOf_dvd_card' (G := centralizer {x}) 2
      (by rw [h]; norm_num)
    rw [← Subgroup.orderOf_coe] at hw
    have hwx : (w' : S) * x = x * w' := Subgroup.mem_centralizer_singleton_iff.mp w'.property
    have h336 : Nat.card (Sylow 5 S) = 336 := by
      rw [h] at hcard; rcases he with rfl | rfl <;> omega
    obtain ⟨hle, h360⟩ := thirty hG hS x z w' hx hz hw hxz hwx h h336 hX
    have hwN : (w' : S) ∈ normalizer (zpowers x : Set S) := by
      apply Subgroup.centralizer_le_normalizer
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨j, rfl⟩
      exact ((show Commute (w' : S) x from hwx).zpow_right j).eq.symm
    rcases fix_or_inv z w' hz ((Subgroup.mem_normalizer_iff.mp (hle hwN) z).mp
      (Subgroup.mem_zpowers z)) with h3 | h3
    · exact h1 S hG x z w' hx hz hw hxz hwx h h360 hle h3
    · exact h2 S hG x z w' hx hz hw hxz hwx h h360 hle h3
  · refine h160 8 (by norm_num) ⟨3, by norm_num⟩ (by norm_num) (by rw [h]) ?_
    rw [h] at hcard; rcases he with rfl | rfl <;> omega
  · refine h160 16 (by norm_num) ⟨4, by norm_num⟩ (by norm_num) (by rw [h]) ?_
    rw [h] at hcard; rcases he with rfl | rfl <;> omega
  · refine h56 (by rw [h]; norm_num) ?_
    rw [h] at hcard; rcases he with rfl | rfl <;> omega
  · refine h56 (by rw [h]; norm_num) ?_
    rw [h] at hcard; rcases he with rfl | rfl <;> omega
  · refine h21 ?_ (by rw [h]; norm_num)
    rw [h] at hcard; rcases he with rfl | rfl <;> omega
  · refine h21 ?_ (by rw [h]; norm_num)
    rw [h] at hcard; rcases he with rfl | rfl <;> omega

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1

namespace Child0

-- Credit: @bigdegenenergy

open Subgroup MulAction

namespace OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1_H1

open OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1 (perm_injective not_comm index_ge sylow_data)
open OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1 hiding H1 H2 main

section Main

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

/-- Sylow data in an arbitrary finite group. -/
theorem sylow_gen {A : Type*} [Group A] [Finite A] {p : ℕ} (hp : p.Prime) (x : A)
    (hx : orderOf x = p) (h2 : ¬ p ^ 2 ∣ Nat.card A) :
    ∃ e n : ℕ, e ∣ p - 1 ∧ n % p = 1 ∧ Nat.card (centralizer {x}) * e * n = Nat.card A ∧
      (e = 1 → ∃ M : Subgroup A, M.Normal ∧ Nat.card M * p = Nat.card A) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcx : Nat.card (zpowers x) = p := by rw [Nat.card_zpowers, hx]
  have hd : p ∣ Nat.card A := hx ▸ orderOf_dvd_natCard x
  have hfac : (Nat.card A).factorization p = 1 := by
    have h1 := (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hd
    have h3 := mt (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h2
    omega
  let P : Sylow p A := Sylow.ofCard (zpowers x) (by rw [hcx, hfac, pow_one])
  have hP : (P : Subgroup A) = zpowers x := rfl
  have hcent : centralizer ((zpowers x : Subgroup A) : Set A) = centralizer {x} := by
    ext g
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_iff]
    constructor
    · intro h; exact (h x (Subgroup.mem_zpowers x)).symm
    · rintro h y ⟨k, rfl⟩
      exact ((show Commute g x from h).zpow_right k).symm
  have hle : centralizer {x} ≤ normalizer (zpowers x : Set A) := by
    rw [← hcent]; exact Subgroup.centralizer_le_normalizer _
  refine ⟨(centralizer {x}).relIndex (normalizer (zpowers x : Set A)),
    (normalizer (zpowers x : Set A)).index, ?_, ?_, ?_, ?_⟩
  · have key := card_dvd_of_injective _
      (QuotientGroup.kerLift_injective (zpowers x).normalizerMonoidHom)
    rw [normalizerMonoidHom_ker, ← index, ← relIndex, hcent, IsCyclic.card_mulAut, hcx,
      Nat.totient_prime hp] at key
    exact key
  · have h1 := card_sylow_modEq_one p A
    rw [P.card_eq_index_normalizer] at h1
    have h3 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    exact (show (normalizer (zpowers x : Set A)).index % p = 1 % p from h1).trans h3
  · have := Subgroup.relIndex_mul_relIndex ⊥ _ _ bot_le hle
    rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at this
    rw [this, Subgroup.card_mul_index]
  · intro h
    have hNC : normalizer ((P : Subgroup A) : Set A) ≤ centralizer ((P : Subgroup A) : Set A) := by
      rw [hP, hcent]; exact Subgroup.relIndex_eq_one.mp h
    have hc := MonoidHom.ker_transferSylow_isComplement' P hNC
    refine ⟨(MonoidHom.transferSylow P hNC).ker, inferInstance, ?_⟩
    have := hc.card_mul_card
    rwa [show Nat.card (P : Subgroup A) = p from hcx] at this


/-- Elements of order 5 have centralizers of the same order. -/
theorem cent_card (hG : Nat.card G = 20160) [Fact (Nat.Prime 5)] (x x' : G) (hx : orderOf x = 5)
    (hx' : orderOf x' = 5) : Nat.card (centralizer {x'}) = Nat.card (centralizer {x}) := by
  obtain ⟨-, -, -, -, -, -, P, hP, -⟩ := setup hG x hx
  obtain ⟨-, -, -, -, -, -, P', hP', -⟩ := setup hG x' hx'
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P P'
  have h1 : g * x * g⁻¹ ∈ zpowers x' := by
    rw [← hP', ← hg]
    exact ⟨x, by change x ∈ (P : Subgroup G); rw [hP]; exact Subgroup.mem_zpowers x, rfl⟩
  have h2 : zpowers (g * x * g⁻¹) = zpowers x' := by
    apply Subgroup.eq_of_le_of_card_ge (by rwa [Subgroup.zpowers_le])
    rw [Nat.card_zpowers, Nat.card_zpowers, hx', show g * x * g⁻¹ = MulAut.conj g x from rfl,
      MulEquiv.orderOf_eq, hx]
  have h3 : centralizer {x'} = (centralizer {x}).map (MulAut.conj g).toMonoidHom := by
    ext u
    rw [Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro hu
      refine ⟨g⁻¹ * u * g, ?_, ?_⟩
      · obtain ⟨j, hj⟩ := h1
        have h4 : Commute u (g * x * g⁻¹) := by
          rw [← hj]; exact (show Commute u x' from hu).zpow_right j
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        calc g⁻¹ * u * g * x = g⁻¹ * (u * (g * x * g⁻¹)) * g := by group
          _ = g⁻¹ * ((g * x * g⁻¹) * u) * g := by rw [h4.eq]
          _ = x * (g⁻¹ * u * g) := by group
      · change g * (g⁻¹ * u * g) * g⁻¹ = u
        group
    · rintro ⟨v, hv, rfl⟩
      have hv' : Commute v x := Subgroup.mem_centralizer_singleton_iff.mp hv
      have h5 : x' ∈ zpowers (g * x * g⁻¹) := by rw [h2]; exact Subgroup.mem_zpowers x'
      obtain ⟨j, hj⟩ := h5
      have h6 : Commute (g * v * g⁻¹) (g * x * g⁻¹) := by
        change g * v * g⁻¹ * (g * x * g⁻¹) = g * x * g⁻¹ * (g * v * g⁻¹)
        calc g * v * g⁻¹ * (g * x * g⁻¹) = g * (v * x) * g⁻¹ := by group
          _ = g * (x * v) * g⁻¹ := by rw [hv'.eq]
          _ = g * x * g⁻¹ * (g * v * g⁻¹) := by group
      have h7 := h6.zpow_right j
      change Commute (g * v * g⁻¹) x'
      rw [← hj]; exact h7
  rw [h3]
  exact (Nat.card_congr ((centralizer {x}).equivMapOfInjective _
    (MulAut.conj g).injective).toEquiv).symm

omit [IsSimpleGroup G] in
/-- An element of order 5 that normalizes a subgroup of order 9 centralizes it. -/
theorem nine [Fact (Nat.Prime 5)] (x : G) (hx : orderOf x = 5) (R : Subgroup G)
    (hR : Nat.card R = 9) (hn : x ∈ normalizer (R : Set G)) : 9 ∣ Nat.card (centralizer {x}) := by
  let act : MulAction (zpowers x) R :=
    { smul := fun g r => ⟨(g : G) * r * (g : G)⁻¹, (Subgroup.mem_normalizer_iff.mp
        ((Subgroup.zpowers_le.mpr hn) g.2) r).mp r.2⟩
      one_smul := fun r => Subtype.ext (by
        change ((1 : zpowers x) : G) * r * ((1 : zpowers x) : G)⁻¹ = r; simp)
      mul_smul := fun a b r => Subtype.ext (by
        change ((a * b : zpowers x) : G) * r * ((a * b : zpowers x) : G)⁻¹ =
          a * (b * r * (b : G)⁻¹) * (a : G)⁻¹
        push_cast; group) }
  have hpg : IsPGroup 5 (zpowers x) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
  have h1 := hpg.card_modEq_card_fixedPoints R
  rw [hR] at h1
  let F : Subgroup G := R ⊓ centralizer {x}
  have h2 : Nat.card (fixedPoints (zpowers x) R) ≤ Nat.card F := by
    apply Nat.card_le_card_of_injective (fun r : fixedPoints (zpowers x) R =>
      (⟨r.1.1, r.1.2, Subgroup.mem_centralizer_singleton_iff.mpr (by
        have h3 : x * r.1.1 * x⁻¹ = r.1.1 :=
          congrArg Subtype.val (r.2 ⟨x, Subgroup.mem_zpowers x⟩)
        exact (mul_inv_eq_iff_eq_mul.mp h3).symm)⟩ : F))
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun f : F => (f : G)) h))
  have h4 : Nat.card F ∣ 9 := hR ▸ Subgroup.card_dvd_of_le inf_le_left
  have h5 : 9 % 5 = Nat.card (fixedPoints (zpowers x) R) % 5 := h1
  have h6 : Nat.card F = 9 := by
    have h7 : Nat.card F ≤ 9 := Nat.le_of_dvd (by norm_num) h4
    have h8 : 4 ≤ Nat.card F := by omega
    interval_cases hF : Nat.card F <;> omega
  rw [← h6]
  exact Subgroup.card_dvd_of_le inf_le_right

/-- No subgroup of order 180 contains the centralizer of `x` if that centralizer has order 30. -/
theorem no_180 (hG : Nat.card G = 20160) [Fact (Nat.Prime 5)] (x : G) (hx : orderOf x = 5)
    (hc : Nat.card (centralizer {x}) = 30) (A : Subgroup G) (hA : Nat.card A = 180)
    (hxA : x ∈ A) (hcA : 30 ∣ Nat.card (centralizer {(⟨x, hxA⟩ : A)})) : False := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨e, n, he, hn, hen, hM⟩ := sylow_gen (p := 5) (by norm_num) (⟨x, hxA⟩ : A)
    (by rw [← Subgroup.orderOf_coe]; exact hx) (by rw [hA]; norm_num)
  obtain ⟨j, hj⟩ := hcA
  rw [hj, hA] at hen
  have hjen : j * e * n = 6 := by
    have : 30 * j * e * n = 30 * (j * e * n) := by ring
    omega
  have he1 : e = 1 := by
    have hn6 : n ∣ 6 := ⟨j * e, by rw [← hjen]; ring⟩
    have he6 : e ∣ 6 := ⟨j * n, by rw [← hjen]; ring⟩
    have hn' : n ≤ 6 := Nat.le_of_dvd (by norm_num) hn6
    have he' : e ≤ 4 := Nat.le_of_dvd (by norm_num) he
    have hj6 : j ≤ 6 := Nat.le_of_dvd (by norm_num) ⟨e * n, by rw [← hjen]; ring⟩
    have hj' : j * 30 ∣ 30 := by
      have h1 : Nat.card (centralizer {(⟨x, hxA⟩ : A)}) ∣ Nat.card (centralizer {x}) := by
        apply Subgroup.card_dvd_of_injective
          (((A.subtype).comp (centralizer {(⟨x, hxA⟩ : A)}).subtype).codRestrict
            (centralizer {x}) (fun u => Subgroup.mem_centralizer_singleton_iff.mpr
              (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp u.2))))
        intro a b h
        exact Subtype.ext (Subtype.ext (congrArg (fun f : centralizer {x} => (f : G)) h))
      rw [hj, hc] at h1
      rwa [mul_comm]
    have hj1 : j = 1 := by
      have := Nat.le_of_dvd (by norm_num) hj'
      have : j ≠ 0 := by rintro rfl; simp at hjen
      omega
    subst hj1
    interval_cases n <;> omega
  obtain ⟨M, hMn, hMc⟩ := hM he1
  have hM36 : Nat.card M = 36 := by omega
  let R : Sylow 3 M := default
  have hR9 : Nat.card R = 9 := by
    rw [R.card_eq_multiplicity, hM36, show (36 : ℕ) = 3 ^ 2 * 4 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization_pow (by norm_num)]
    have : (4 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    simp [this]
  have hfr := Sylow.normalizer_sup_eq_top R
  let R' : Subgroup A := (R : Subgroup M).map M.subtype
  have h5 : 5 ∣ Nat.card (normalizer (R' : Set A)) := by
    have h1 : M.index = 5 := by
      have := M.card_mul_index
      rw [hA, hM36] at this; omega
    have h4 : M.relIndex (normalizer (R' : Set A) ⊔ M) = M.relIndex (normalizer (R' : Set A)) :=
      Subgroup.relIndex_sup_right _ _
    rw [show normalizer (R' : Set A) ⊔ M = ⊤ from hfr, Subgroup.relIndex_top_right, h1] at h4
    rw [h4]; exact Subgroup.relIndex_dvd_card _ _
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (R' : Set A)) 5 h5
  rw [← Subgroup.orderOf_coe] at hy
  have hR'9 : Nat.card R' = 9 := by
    rw [← hR9]
    exact (Nat.card_congr ((R : Subgroup M).equivMapOfInjective _ M.subtype_injective).toEquiv).symm
  have h7 := nine (y : A) hy R' hR'9 y.2
  have h8 : Nat.card (centralizer {(y : A)}) ∣ Nat.card (centralizer {((y : A) : G)}) := by
    apply Subgroup.card_dvd_of_injective
      (((A.subtype).comp (centralizer {(y : A)}).subtype).codRestrict
        (centralizer {((y : A) : G)}) (fun u => Subgroup.mem_centralizer_singleton_iff.mpr
          (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp u.2))))
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun f : centralizer {((y : A) : G)} => (f : G)) h))
  have h9 := h7.trans h8
  rw [cent_card hG x _ hx (by rw [Subgroup.orderOf_coe]; exact hy), hc] at h9
  revert h9; decide

/-- Case one: an involution commutes with `x` and with `z`. -/
theorem case_one (hG : Nat.card G = 20160) (x z w : G) (hx : orderOf x = 5) (hz : orderOf z = 3)
    (hw : orderOf w = 2) (hxz : x * z = z * x) (hwx : w * x = x * w)
    (hc : Nat.card (centralizer {x}) = 30)
    (h360 : Nat.card (normalizer (zpowers z : Set G)) = 360)
    (hle : normalizer (zpowers x : Set G) ≤ normalizer (zpowers z : Set G)) (hwz : w * z = z * w) :
    False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨e0, he0, hn, hn8, hcard, hS, P, hP, hfix⟩ := setup hG x hx
  have hXN : Nat.card (Sylow 5 G) = (normalizer (zpowers x : Set G)).index := by
    have h : (P : Set G) = (zpowers x : Set G) := congrArg (fun K : Subgroup G => (K : Set G)) hP
    rw [P.card_eq_index_normalizer, h]
  have h336 : Nat.card (Sylow 5 G) = 336 := by
    rw [hc] at hcard; rcases he0 with rfl | rfl <;> omega
  let N : Subgroup G := normalizer (zpowers x : Set G)
  let H : Subgroup G := normalizer (zpowers z : Set G)
  have hx5 : x ^ 5 = 1 := hx ▸ pow_orderOf_eq_one x
  have hz3 : z ^ 3 = 1 := hz ▸ pow_orderOf_eq_one z
  have hw2 : w * w = 1 := by rw [← pow_two, ← hw, pow_orderOf_eq_one]
  have cxz : Commute x z := hxz
  have cwx : Commute w x := hwx
  have cwz : Commute w z := hwz
  have hxN : x ∈ N := Subgroup.le_normalizer (Subgroup.mem_zpowers x)
  have hxH : x ∈ H := hle hxN
  -- the centralizer of `x`
  let C : Subgroup G := centralizer {x}
  have memC : ∀ u, u ∈ C ↔ u * x = x * u := fun u => Subgroup.mem_centralizer_singleton_iff
  have hxC : x ∈ C := (memC x).mpr rfl
  have hzC : z ∈ C := (memC z).mpr hxz.symm
  have hwC : w ∈ C := (memC w).mpr hwx
  let a : C := ⟨x * z, mul_mem hxC hzC⟩
  have ha : orderOf a = 15 := by
    rw [← Subgroup.orderOf_coe]
    change orderOf (x * z) = 15
    rw [cxz.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hz]; norm_num), hx, hz]
  have hai : (zpowers a).index = 2 := by
    have := (zpowers a).card_mul_index
    rw [Nat.card_zpowers, ha, show Nat.card C = 30 from hc] at this
    omega
  have hxz15 : (x * z) ^ 15 = 1 := by
    have h1 : orderOf (x * z) = 15 := by rw [← ha, ← Subgroup.orderOf_coe]
    rw [← h1, pow_orderOf_eq_one]
  have hwa : (⟨w, hwC⟩ : C) ∉ zpowers a := by
    rintro ⟨j, hj⟩
    have h1 : (x * z) ^ j = w := congrArg Subtype.val hj
    have h2 : w ^ 15 = 1 := by
      rw [← h1, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxz15, one_zpow]
    have h3 : orderOf w ∣ 15 := orderOf_dvd_of_pow_eq_one h2
    rw [hw] at h3; omega
  have descC : ∀ u ∈ C, ∃ j : ℤ, u = (x * z) ^ j ∨ u = (x * z) ^ j * w := by
    intro u hu
    by_cases h : (⟨u, hu⟩ : C) ∈ zpowers a
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, Or.inl (congrArg Subtype.val hj).symm⟩
    · have h1 : (⟨u, hu⟩ : C) * ⟨w, hwC⟩ ∈ zpowers a :=
        (Subgroup.mul_mem_iff_of_index_two hai).mpr ⟨fun h' => absurd h' h, fun h' => absurd h' hwa⟩
      obtain ⟨j, hj⟩ := h1
      have h2 : (x * z) ^ j = u * w := congrArg Subtype.val hj
      refine ⟨j, Or.inr ?_⟩
      rw [h2, mul_assoc, hw2, mul_one]
  have cw : ∀ u ∈ C, Commute u w := by
    intro u hu
    have h1 : ∀ j : ℤ, Commute ((x * z) ^ j) w := fun j =>
      ((cwx.mul_right cwz).zpow_right j).symm
    obtain ⟨j, h | h⟩ := descC u hu
    · rw [h]; exact h1 j
    · rw [h]; exact (h1 j).mul_left (Commute.refl w)
  have cz : ∀ u ∈ C, Commute u z := by
    intro u hu
    have h1 : ∀ j : ℤ, Commute ((x * z) ^ j) z := fun j => (cxz.mul_left (Commute.refl z)).zpow_left j
    obtain ⟨j, h | h⟩ := descC u hu
    · rw [h]; exact h1 j
    · rw [h]; exact (h1 j).mul_left cwz
  have inv_unique : ∀ u ∈ C, u * u = 1 → u ≠ 1 → u = w := by
    intro u hu hu2 hu1
    have key : ∀ j : ℤ, (x * z) ^ j * (x * z) ^ j = 1 → (x * z) ^ j = 1 := by
      intro j hj
      have h2 : ((x * z) ^ j) ^ 15 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxz15, one_zpow]
      have h3 : ((x * z) ^ j) ^ 2 = 1 := by rw [pow_two]; exact hj
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by norm_num : Nat.Coprime 15 2)
        (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h3))
    obtain ⟨j, h | h⟩ := descC u hu
    · exact absurd (h.trans (key j (h ▸ hu2))) hu1
    · have h1 : Commute ((x * z) ^ j) w := ((cwx.mul_right cwz).zpow_right j).symm
      have h2 : (x * z) ^ j * (x * z) ^ j = 1 := by
        calc (x * z) ^ j * (x * z) ^ j = ((x * z) ^ j * (x * z) ^ j) * (w * w) := by
              rw [hw2, mul_one]
          _ = ((x * z) ^ j * w) * ((x * z) ^ j * w) := h1.mul_mul_mul_comm _ _
          _ = 1 := by rw [← h]; exact hu2
      rw [h, key j h2, one_mul]
  have three_unique : ∀ u ∈ C, u ^ 3 = 1 → u ∈ zpowers z := by
    intro u hu hu3
    have h10 : (x * z) ^ 10 = z := by
      rw [cxz.mul_pow]
      calc x ^ 10 * z ^ 10 = (x ^ 5) ^ 2 * ((z ^ 3) ^ 3 * z) := by group
        _ = z := by rw [hx5, hz3, one_pow, one_pow, one_mul, one_mul]
    have hu10 : u ^ 10 = u := by
      calc u ^ 10 = (u ^ 3) ^ 3 * u := by group
        _ = u := by rw [hu3, one_pow, one_mul]
    have hw10 : w ^ 10 = 1 := by
      calc w ^ 10 = (w * w) ^ 5 := by rw [← pow_two, ← pow_mul]
        _ = 1 := by rw [hw2, one_pow]
    have h1 : ∀ j : ℤ, ((x * z) ^ j) ^ 10 = z ^ j := by
      intro j
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h10]
    obtain ⟨j, h | h⟩ := descC u hu
    · exact ⟨j, by change z ^ j = u; rw [← h1 j, ← h, hu10]⟩
    · refine ⟨j, ?_⟩
      have h2 : Commute ((x * z) ^ j) w := ((cwx.mul_right cwz).zpow_right j).symm
      change z ^ j = u
      rw [← hu10, h, h2.mul_pow, hw10, mul_one, h1 j]
  -- the six Sylow 5-subgroups in `H`
  let O := orbit H P
  have hNc : Nat.card N = 60 := by
    have := N.card_mul_index
    rw [← hXN, h336, hG] at this; omega
  have hstab : ∀ g : G, g • P = P ↔ g ∈ N := by
    intro g
    have h : (P : Set G) = (zpowers x : Set G) := congrArg (fun K : Subgroup G => (K : Set G)) hP
    rw [Sylow.smul_eq_iff_mem_normalizer, h]
  have hO : Nat.card O = 6 := by
    have h1 := (stabilizer H P).card_mul_index
    have h2 : Nat.card (stabilizer H P) = 60 := by
      rw [← hNc]
      apply Nat.card_congr
      exact
        { toFun := fun g => ⟨g.1.1, (hstab _).mp g.2⟩
          invFun := fun g => ⟨⟨g.1, hle g.2⟩, (hstab _).mpr g.2⟩
          left_inv := fun g => rfl
          right_inv := fun g => rfl }
    rw [h2, show Nat.card H = 360 from h360] at h1
    have h3 : (stabilizer H P).index = Nat.card O :=
      (Nat.card_congr (orbitEquivQuotientStabilizer H P)).symm
    omega
  have hxP : x • P = P := (hstab x).mpr hxN
  let xH : H := ⟨x, hxH⟩
  let o : O := ⟨P, mem_orbit_self P⟩
  have hxo : ∀ q : O, xH • q = q → q = o := fun q hq =>
    Subtype.ext (hfix q.1 (congrArg Subtype.val hq))
  -- elements that commute with `x` and have order prime to 5 act trivially
  have trivO : ∀ u : H, (u : G) ∈ C → (∃ n : ℕ, Nat.Coprime n 5 ∧ (u : G) ^ n = 1) →
      ∀ q : O, u • q = q := by
    rintro u hu ⟨n, hn5, hun⟩ q
    have cux : Commute (u : G) x := (memC _).mp hu
    have huP : (u : G) • P = P := by
      apply hfix; rw [smul_smul, ← cux.eq, ← smul_smul, hxP]
    by_cases hq : q = o
    · rw [hq]; exact Subtype.ext huP
    have hreach : ∃ i : ℕ, xH ^ i • q = u • q := by
      let f : Option (Fin 5) → O := fun i => i.elim o (fun i => xH ^ i.1 • q)
      have hpw : ∀ d : ℕ, 0 < d → d < 5 → xH ^ d • q ≠ q := by
        intro d h0 h5 h
        apply hq; apply hxo
        have h1 : xH ^ d ∈ stabilizer H q := h
        have hx5' : xH ^ 5 = 1 := Subtype.ext hx5
        have h2 : ∃ k, xH = (xH ^ d) ^ k := by
          interval_cases d
          · exact ⟨1, by simp⟩
          · exact ⟨3, by rw [← pow_mul, show 2 * 3 = 5 + 1 by norm_num, pow_add, hx5']; simp⟩
          · exact ⟨2, by rw [← pow_mul, show 3 * 2 = 5 + 1 by norm_num, pow_add, hx5']; simp⟩
          · exact ⟨4, by rw [← pow_mul, show 4 * 4 = 5 * 3 + 1 by norm_num, pow_add, pow_mul, hx5']; simp⟩
        obtain ⟨k, hk⟩ := h2
        have h3 : xH ∈ stabilizer H q := by
          have := Subgroup.pow_mem _ h1 k
          rwa [← hk] at this
        exact h3
      have hxoo : ∀ i : ℕ, xH ^ i • o = o := fun i =>
        Subgroup.pow_mem (stabilizer H o) (show xH ∈ stabilizer H o from Subtype.ext hxP) i
      have hlt : ∀ i j : Fin 5, i < j → xH ^ i.1 • q ≠ xH ^ j.1 • q := by
        intro i j hij h
        have h2 : j.1 = i.1 + (j.1 - i.1) := by have := Fin.lt_def.mp hij; omega
        rw [h2, pow_add, mul_smul] at h
        exact hpw (j.1 - i.1) (by have := Fin.lt_def.mp hij; omega) (by omega)
          (smul_left_cancel _ h).symm
      have hf : Function.Injective f := by
        rintro (_ | i) (_ | j) h
        · rfl
        · exfalso; apply hq
          have h1 : o = xH ^ j.1 • q := h
          rw [← hxoo j.1] at h1; exact (smul_left_cancel _ h1).symm
        · exfalso; apply hq
          have h1 : xH ^ i.1 • q = o := h
          rw [← hxoo i.1] at h1; exact smul_left_cancel _ h1
        · have h1 : xH ^ i.1 • q = xH ^ j.1 • q := h
          rcases lt_trichotomy i j with h2 | h2 | h2
          · exact absurd h1 (hlt i j h2)
          · rw [h2]
          · exact absurd h1.symm (hlt j i h2)
      have hb := (Nat.bijective_iff_injective_and_card f).mpr ⟨hf, by
        rw [hO, Nat.card_eq_fintype_card]; rfl⟩
      obtain ⟨i, hi⟩ := hb.2 (u • q)
      cases i with
      | none =>
        exfalso; apply hq
        have h1 : o = u • q := hi
        have h2 : u • o = o := Subtype.ext huP
        rw [← h2] at h1; exact (smul_left_cancel _ h1).symm
      | some i => exact ⟨i.1, hi⟩
    obtain ⟨i, hi⟩ := hreach
    have cu : Commute u xH := Subtype.ext cux
    have h1 : ∀ k : ℕ, u ^ k • q = (xH ^ i) ^ k • q := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_smul, ih, ← mul_smul, ((cu.pow_right i).pow_right k).eq, mul_smul, ← hi,
          ← mul_smul, ← pow_succ]
    have h2 : (xH ^ i) ^ n ∈ stabilizer H q := by
      change (xH ^ i) ^ n • q = q
      rw [← h1, show u ^ n = 1 from Subtype.ext hun, one_smul]
    have h3 : (xH ^ i) ^ 5 ∈ stabilizer H q := by
      rw [← pow_mul, mul_comm, pow_mul, show xH ^ 5 = 1 from Subtype.ext hx5, one_pow]
      exact one_mem _
    have h4 : (xH ^ i) ^ (Nat.gcd n 5) ∈ stabilizer H q := by
      rw [← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul]
      exact mul_mem (Subgroup.zpow_mem _ (by rw [zpow_natCast]; exact h2) _)
        (Subgroup.zpow_mem _ (by rw [zpow_natCast]; exact h3) _)
    rw [hn5, pow_one] at h4
    rw [← hi]; exact h4
  -- elements that act trivially commute with `x`
  let ker : Subgroup H := (MulAction.toPermHom H O).ker
  have memker : ∀ u : H, u ∈ ker ↔ ∀ q : O, u • q = q := by
    intro u
    rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff]; exact Iff.rfl
  have hxker : ∀ k : ℤ, xH ^ k ∈ ker → x ^ k = 1 := by
    intro k hk
    by_contra hne
    have hord : orderOf (x ^ k) = 5 := by
      have h1 : orderOf (x ^ k) ∣ 5 := orderOf_dvd_of_pow_eq_one (by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx5, one_zpow])
      rcases (Nat.dvd_prime (by norm_num)).mp h1 with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) hne
      · exact h
    have h2 : zpowers (x ^ k) = zpowers x := by
      apply Subgroup.eq_of_le_of_card_ge
      · rw [Subgroup.zpowers_le]; exact ⟨k, rfl⟩
      · rw [Nat.card_zpowers, Nat.card_zpowers, hord, hx]
    obtain ⟨j, hj⟩ : x ∈ zpowers (x ^ k) := h2 ▸ Subgroup.mem_zpowers x
    have h3 : xH ∈ ker := by
      have h4 : xH = (xH ^ k) ^ j := Subtype.ext hj.symm
      rw [h4]; exact Subgroup.zpow_mem _ hk j
    have h5 : ∀ q : O, q = o := fun q => hxo q ((memker xH).mp h3 q)
    have : Nat.card O = 1 := Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b => (h5 a).trans (h5 b).symm⟩, ⟨o⟩⟩
    omega
  have kerC : ∀ u : H, u ∈ ker → (u : G) ∈ C := by
    intro u hu
    have h1 : (u : G) ∈ N := (hstab _).mp (congrArg Subtype.val ((memker u).mp hu o))
    have h2 : (u : G) * x * (u : G)⁻¹ ∈ zpowers x :=
      (Subgroup.mem_normalizer_iff.mp h1 x).mp (Subgroup.mem_zpowers x)
    obtain ⟨k, hk⟩ := h2
    have hk' : x ^ k = u * x * (u : G)⁻¹ := hk
    have h3 : xH ^ (k - 1) ∈ ker := by
      have h4 : xH ^ (k - 1) = u * (xH * u⁻¹ * xH⁻¹) := by
        apply Subtype.ext
        change x ^ (k - 1) = u * (x * (u : G)⁻¹ * x⁻¹)
        rw [zpow_sub_one, hk']; group
      rw [h4]
      exact mul_mem hu ((inferInstance : ker.Normal).conj_mem _ (inv_mem hu) xH)
    have h5 := hxker _ h3
    rw [zpow_sub_one, hk'] at h5
    rw [memC]
    have h6 := mul_inv_eq_one.mp h5
    exact mul_inv_eq_iff_eq_mul.mp h6
  -- `w` is central in `H`
  have hwH : w ∈ H := hle (Subgroup.centralizer_le_normalizer _ (by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨j, rfl⟩
    exact (cwx.zpow_right j).eq.symm))
  have hzH : z ∈ H := Subgroup.le_normalizer (Subgroup.mem_zpowers z)
  have hw1 : w ≠ 1 := by rintro rfl; rw [orderOf_one] at hw; omega
  have hHw : H ≤ centralizer {w} := by
    intro h hh
    have h1 : (⟨w, hwH⟩ : H) ∈ ker := (memker _).mpr
      (trivO ⟨w, hwH⟩ hwC ⟨2, by norm_num, by rw [pow_two]; exact hw2⟩)
    have h2 := kerC _ ((inferInstance : ker.Normal).conj_mem _ h1 ⟨h, hh⟩)
    have h3 : h * w * h⁻¹ = w := by
      apply inv_unique _ h2
      · calc h * w * h⁻¹ * (h * w * h⁻¹) = h * (w * w) * h⁻¹ := by group
          _ = 1 := by rw [hw2]; group
      · intro h4
        apply hw1
        have h4' : h * w * h⁻¹ = 1 := h4
        calc w = h⁻¹ * (h * w * h⁻¹) * h := by group
          _ = 1 := by rw [h4']; group
    exact Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h3)
  -- index-2 subgroups of `H` do not contain the centralizer of `x`
  have no2 : ∀ A : Subgroup H, C.subgroupOf H ≤ A → A.index ≠ 2 := by
    intro A hCA hA2
    let A' : Subgroup G := A.map H.subtype
    have hA' : Nat.card A' = 180 := by
      have h1 : Nat.card A' = Nat.card A :=
        (Nat.card_congr (A.equivMapOfInjective _ H.subtype_injective).toEquiv).symm
      have h2 := A.card_mul_index
      rw [hA2, show Nat.card H = 360 from h360] at h2
      omega
    have hCH : ∀ u ∈ C, u ∈ H := fun u hu => by
      apply hle
      apply Subgroup.centralizer_le_normalizer
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨j, rfl⟩
      exact ((show Commute u x from (memC u).mp hu).zpow_right j).eq.symm
    have hCA' : ∀ u ∈ C, u ∈ A' := fun u hu => ⟨⟨u, hCH u hu⟩, hCA hu, rfl⟩
    refine no_180 hG x hx hc A' hA' (hCA' x hxC) ?_
    rw [← hc]
    apply Subgroup.card_dvd_of_injective
      ({ toFun := fun u => ⟨⟨u, hCA' u u.2⟩, Subgroup.mem_centralizer_singleton_iff.mpr
          (Subtype.ext ((memC u).mp u.2))⟩
         map_one' := rfl
         map_mul' := fun _ _ => rfl } : C →* centralizer {(⟨x, hCA' x hxC⟩ : A')})
    intro a b h
    exact Subtype.ext (congrArg (fun f : centralizer {(⟨x, hCA' x hxC⟩ : A')} => ((f : A') : G)) h)
  -- `z` is central in `H`
  have hzc : ∀ h ∈ H, Commute h z := by
    let A : Subgroup H := (centralizer {z}).subgroupOf H
    have hCA : C.subgroupOf H ≤ A := fun u hu =>
      Subgroup.mem_centralizer_singleton_iff.mpr (cz u hu)
    by_cases hA : A = ⊤
    · intro h hh
      have : (⟨h, hh⟩ : H) ∈ A := hA ▸ Subgroup.mem_top _
      exact Subgroup.mem_centralizer_singleton_iff.mp this
    · exfalso
      apply no2 A hCA
      rw [Subgroup.index_eq_two_iff]
      obtain ⟨t, ht⟩ : ∃ t : H, t ∉ A := by
        by_contra! h; exact hA (eq_top_iff.mpr fun u _ => h u)
      have dich : ∀ u : H, u ∈ A ∨ (u : G) * z * (u : G)⁻¹ = z⁻¹ := by
        intro u
        rcases fix_or_inv z u hz ((Subgroup.mem_normalizer_iff.mp u.2 z).mp
          (Subgroup.mem_zpowers z)) with h | h
        · exact Or.inl (Subgroup.mem_centralizer_singleton_iff.mpr h)
        · exact Or.inr h
      have hzz : z⁻¹ ≠ z := by
        intro h
        have h1 : z ^ 2 = 1 := by rw [pow_two]; nth_rewrite 1 [← h]; exact inv_mul_cancel z
        have := orderOf_dvd_of_pow_eq_one h1
        rw [hz] at this; omega
      have htt := (dich t).resolve_left ht
      refine ⟨t, fun u => ?_⟩
      have memA : ∀ v : H, v ∈ A ↔ (v : G) * z * (v : G)⁻¹ = z := fun v =>
        Subgroup.mem_centralizer_singleton_iff.trans mul_inv_eq_iff_eq_mul.symm
      have hmul : ((u * t : H) : G) * z * ((u * t : H) : G)⁻¹ = ((u : G) * z * (u : G)⁻¹)⁻¹ := by
        calc ((u * t : H) : G) * z * ((u * t : H) : G)⁻¹
            = u * (t * z * (t : G)⁻¹) * (u : G)⁻¹ := by push_cast; group
          _ = _ := by rw [htt]; group
      rcases dich u with h | h
      · right
        refine ⟨h, fun h' => hzz ?_⟩
        rw [memA] at h h'
        rw [hmul, h] at h'; exact h'
      · left
        refine ⟨?_, fun h' => hzz ?_⟩
        · rw [memA, hmul, h, inv_inv]
        · rw [memA, h] at h'; exact h'
  -- the centralizer of `w` is `H`
  have hHt : H ≠ ⊤ := by
    intro h
    have h1 : Nat.card H = 360 := h360
    rw [h, Subgroup.card_top, hG] at h1; omega
  have hwt : centralizer {w} ≠ ⊤ := by
    intro h
    have h1 : w ∈ center G := by
      rw [Subgroup.mem_center_iff]; intro g
      exact Subgroup.mem_centralizer_singleton_iff.mp (h ▸ Subgroup.mem_top g)
    rcases (inferInstance : (center G).Normal).eq_bot_or_eq_top with hb | ht
    · rw [hb] at h1; exact hw1 (Subgroup.mem_bot.mp h1)
    · exact not_comm hG ⟨⟨fun a b => (Subgroup.mem_center_iff.mp (ht ▸ Subgroup.mem_top b) a)⟩⟩
  have hHi : H.index = 56 := by
    have := H.card_mul_index
    rw [show Nat.card H = 360 from h360, hG] at this; omega
  have hwi : (centralizer {w}).index = 56 := by
    have h1 := index_ge hG _ hwt
    have h2 := index_mod hS x hx _ (hle.trans hHw)
    have h3 : (centralizer {w}).index ∣ 56 := hHi ▸ Subgroup.index_dvd_of_le hHw
    have key : ∀ i ∈ Nat.divisors 56, 8 ≤ i → i % 5 = 1 → i = 56 := by decide +kernel
    exact key _ (Nat.mem_divisors.mpr ⟨h3, by norm_num⟩) h1 h2
  have hwEq : H = centralizer {w} := by
    apply Subgroup.eq_of_le_of_card_ge hHw
    have h1 := (centralizer {w}).card_mul_index
    rw [hwi, hG] at h1
    rw [show Nat.card H = 360 from h360]; omega
  have memH : ∀ h : G, h ∈ H ↔ h * w = w * h := fun h => by
    rw [hwEq]; exact Subgroup.mem_centralizer_singleton_iff
  -- another conjugate of `w` in `H`
  obtain ⟨m, a1, a2, a3, a4, a5⟩ := inv_count hG hS x hx H hle hHt w hw cwx
  rw [hHi] at a3
  obtain ⟨g, hgH, hgw⟩ : ∃ g : G, g ∉ H ∧ g⁻¹ * w * g ∈ H := by
    have h1 : 1 < Nat.card {q : G ⧸ H // w • q = q} := by
      by_contra h
      have : Nat.card {q : G ⧸ H // w • q = q} = 1 := by omega
      omega
    have h2 := Finite.one_lt_card_iff_nontrivial.mp h1
    obtain ⟨q, hq⟩ := exists_ne (⟨((1 : G) : G ⧸ H), a5⟩ : {q : G ⧸ H // w • q = q})
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective q.1
    refine ⟨g, ?_, ?_⟩
    · intro h
      apply hq; apply Subtype.ext
      rw [← hg]; exact QuotientGroup.eq.mpr (by simpa using inv_mem h)
    · have h3 : ((w * g : G) : G ⧸ H) = (g : G ⧸ H) := by
        have := q.2; rw [← hg] at this; exact this
      have h4 := H.inv_mem (QuotientGroup.eq.mp h3)
      simpa [mul_assoc] using h4
  have conj_comm : ∀ u v : G, Commute (g⁻¹ * u * g) (g⁻¹ * v * g) → Commute u v := by
    intro u v h
    calc u * v = g * ((g⁻¹ * u * g) * (g⁻¹ * v * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * v * g) * (g⁻¹ * u * g)) * g⁻¹ := by rw [h.eq]
      _ = v * u := by group
  have hw'z : Commute (g⁻¹ * w * g) z := hzc _ hgw
  have hgzH : g * z * g⁻¹ ∈ H := by
    rw [memH]
    have h1 : Commute (g⁻¹ * w * g) (g⁻¹ * (g * z * g⁻¹) * g) := by
      have : g⁻¹ * (g * z * g⁻¹) * g = z := by group
      rw [this]; exact hw'z
    exact (conj_comm _ _ h1).symm
  have hz'H : g⁻¹ * z * g ∈ H := by
    rw [memH]
    have h1 := hzc _ hgzH
    have h2 : Commute z (g⁻¹ * z * g) := by
      calc z * (g⁻¹ * z * g) = g⁻¹ * ((g * z * g⁻¹) * z) * g := by group
        _ = g⁻¹ * (z * (g * z * g⁻¹)) * g := by rw [h1.eq]
        _ = g⁻¹ * z * g * z := by group
    have h3 : g⁻¹ * z * g ∈ H := by
      apply Subgroup.centralizer_le_normalizer
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨j, rfl⟩
      exact h2.zpow_left j
    exact (memH _).mp h3
  let w' : H := ⟨g⁻¹ * w * g, hgw⟩
  let z' : H := ⟨g⁻¹ * z * g, hz'H⟩
  have hw'2 : w' * w' = 1 := Subtype.ext (by
    change g⁻¹ * w * g * (g⁻¹ * w * g) = 1
    calc g⁻¹ * w * g * (g⁻¹ * w * g) = g⁻¹ * (w * w) * g := by group
      _ = 1 := by rw [hw2]; group)
  have hz'3 : z' ^ 3 = 1 := Subtype.ext (by
    change (g⁻¹ * z * g) ^ 3 = 1
    calc (g⁻¹ * z * g) ^ 3 = g⁻¹ * z ^ 3 * g := by
          simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := by rw [hz3]; group)
  have cwz' : Commute w' z' := Subtype.ext (by
    change g⁻¹ * w * g * (g⁻¹ * z * g) = g⁻¹ * z * g * (g⁻¹ * w * g)
    calc g⁻¹ * w * g * (g⁻¹ * z * g) = g⁻¹ * (w * z) * g := by group
      _ = g⁻¹ * (z * w) * g := by rw [hwz]
      _ = _ := by group)
  have hw'ne : (w' : G) ≠ w := by
    intro h
    apply hgH; rw [memH]
    have h1 : g⁻¹ * w * g = w := h
    calc g * w = g * (g⁻¹ * w * g) := by rw [h1]
      _ = w * g := by group
  have hw'1 : (w' : G) ≠ 1 := by
    intro h
    apply hw1
    have h1 : g⁻¹ * w * g = 1 := h
    calc w = g * (g⁻¹ * w * g) * g⁻¹ := by group
      _ = 1 := by rw [h1]; group
  -- `z'` has no fixed point
  have hz'f : ∀ q : O, z' • q ≠ q := by
    rintro ⟨q, h, rfl⟩ hq
    have h1 : (z' : G) • (h : G) • P = (h : G) • P := congrArg Subtype.val hq
    have h2 : ((h : G)⁻¹ * z' * h) • P = P := by
      rw [mul_smul, mul_smul, h1, inv_smul_smul]
    have h3 : ((h : G)⁻¹ * z' * h) ^ 3 = 1 := by
      have h4 : ((z' : G)) ^ 3 = 1 := congrArg Subtype.val hz'3
      calc ((h : G)⁻¹ * z' * h) ^ 3 = (h : G)⁻¹ * (z' : G) ^ 3 * h := by
            simp only [pow_succ, pow_zero, one_mul]; group
        _ = 1 := by rw [h4]; group
    have h5 : ((h : G)⁻¹ * z' * h) ∈ C := by
      have h6 : (P : Subgroup G) ≤ centralizer {(h : G)⁻¹ * z' * h} := by
        apply le_centralizer_of_fix _ _ P (hS P) h2
        exact Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one h3) (by norm_num)
      have h7 : x ∈ (P : Subgroup G) := hP ▸ Subgroup.mem_zpowers x
      exact (memC _).mpr (Subgroup.mem_centralizer_singleton_iff.mp (h6 h7)).symm
    obtain ⟨j, hj⟩ := three_unique _ h5 h3
    have hj' : z ^ j = (h : G)⁻¹ * z' * h := hj
    have h8 : (z' : G) = z ^ j := by
      calc (z' : G) = h * ((h : G)⁻¹ * z' * h) * (h : G)⁻¹ := by group
        _ = h * z ^ j * (h : G)⁻¹ := by rw [hj']
        _ = z ^ j := by rw [((hzc h h.2).zpow_right j).eq]; group
    have h9 : g⁻¹ * z * g = z ^ j := h8
    apply hgH
    have h10 : g⁻¹ ∈ H := by
      apply mem_norm
      rintro _ ⟨i, rfl⟩
      change g⁻¹ * z ^ i * g⁻¹⁻¹ ∈ _
      rw [← conj_zpow, inv_inv, h9, ← zpow_mul]; exact ⟨j * i, rfl⟩
    exact (inv_mem_iff.mp h10)
  -- `w'` has no fixed point
  have hOf := Fintype.ofFinite O
  have hO' : Fintype.card O = 6 := by rw [← Nat.card_eq_fintype_card]; exact hO
  have hw'f : ∀ q : O, w' • q ≠ q := by
    intro q hq
    have hc1 : ∀ r : O, w' • r = r → w' • z' • r = z' • r := by
      intro r hr; rw [← mul_smul, cwz'.eq, mul_smul, hr]
    have hall : ∀ r : O, w' • r = r := by
      by_contra! h
      obtain ⟨r, hr⟩ := h
      -- the two orbits of `z'` cover the six points
      have hzz : ∀ s : O, z' • z' • z' • s = s := by
        intro s; rw [← mul_smul, ← mul_smul, ← pow_two, ← pow_succ, hz'3, one_smul]
      have hz2 : ∀ s : O, z' • z' • s ≠ s := by
        intro s h1
        apply hz'f s
        have h2 := hzz s
        rw [h1] at h2; exact h2
      have hr1 : w' • z' • r ≠ z' • r := by
        intro h1
        apply hr
        have := hc1 _ (hc1 _ h1)
        rwa [hzz] at this
      have hr2 : w' • z' • z' • r ≠ z' • z' • r := by
        intro h1
        apply hr
        have := hc1 _ h1
        rwa [hzz] at this
      have hq1 := hc1 _ hq
      have hq2 := hc1 _ hq1
      have hne : ∀ s t : O, w' • s = s → w' • t ≠ t → s ≠ t := by
        rintro s t h1 h2 rfl; exact h2 h1
      have hcard6 : ({q, z' • q, z' • z' • q, r, z' • r, z' • z' • r} : Finset O).card = 6 := by
        have e1 : ∀ s : O, s ≠ z' • s := fun s h => hz'f s h.symm
        have e2 : ∀ s : O, s ≠ z' • z' • s := fun s h => hz2 s h.symm
        have e3 : ∀ s : O, z' • s ≠ z' • z' • s := fun s h => hz'f _ h.symm
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using e3 r
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e1 r, e2 r⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne _ _ hq2 hr, hne _ _ hq2 hr1, hne _ _ hq2 hr2⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨e3 q, hne _ _ hq1 hr, hne _ _ hq1 hr1, hne _ _ hq1 hr2⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨e1 q, e2 q, hne _ _ hq hr, hne _ _ hq hr1, hne _ _ hq hr2⟩
      have huniv := Finset.eq_univ_of_card _ (hcard6.trans hO'.symm)
      have hmem : w' • r ∈ ({q, z' • q, z' • z' • q, r, z' • r, z' • z' • r} : Finset O) := by
        rw [huniv]; exact Finset.mem_univ _
      have hww : w' • w' • r = r := by rw [← mul_smul, hw'2, one_smul]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h1 | h1 | h1 | h1 | h1
      · rw [h1, hq] at hww; exact hne _ _ hq hr hww
      · rw [h1, hq1] at hww; exact hne _ _ hq1 hr hww
      · rw [h1, hq2] at hww; exact hne _ _ hq2 hr hww
      · exact hr h1
      · rw [h1, ← mul_smul, cwz'.eq, mul_smul, h1] at hww
        exact hz2 r hww
      · rw [h1, ← mul_smul, cwz'.eq, mul_smul, ← mul_smul w' z', cwz'.eq, mul_smul, h1, hzz] at hww
        exact hz'f r hww
    have h1 := kerC w' ((memker w').mpr hall)
    exact hw'ne (inv_unique _ h1 (congrArg Subtype.val hw'2) hw'1)
  -- the sign of the action on six points
  let f : H →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom H O)
  have hfw : f w' ≠ 1 := by
    intro h
    have h1 : orderOf (MulAction.toPermHom H O w') = 2 := by
      apply orderOf_eq_prime
      · rw [← map_pow, pow_two, hw'2, map_one]
      · intro h2
        exact hw'f o (by have := DFunLike.congr_fun h2 o; exact this)
    have h2 := four_dvd _ h1 h
    have h3 : (MulAction.toPermHom H O w').support = Finset.univ := by
      ext q
      simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
      exact hw'f q
    rw [h3, Finset.card_univ, hO'] at h2
    omega
  apply no2 f.ker
  · intro u hu
    have hsq : ∀ v : H, ∀ n : ℕ, Odd n → v ^ n = 1 → f v = 1 := by
      intro v n hn hv
      have h1 : f v ^ n = 1 := by rw [← map_pow, hv, map_one]
      rcases Int.units_eq_one_or (f v) with h2 | h2
      · exact h2
      · rw [h2, hn.neg_one_pow] at h1; exact absurd h1 (by decide)
    have hf1 : f ⟨x * z, mul_mem hxH hzH⟩ = 1 :=
      hsq _ 15 (by decide) (Subtype.ext hxz15)
    have hf2 : f ⟨w, hwH⟩ = 1 := by
      have h1 : (⟨w, hwH⟩ : H) ∈ ker := (memker _).mpr
        (trivO ⟨w, hwH⟩ hwC ⟨2, by norm_num, by rw [pow_two]; exact hw2⟩)
      change Equiv.Perm.sign (MulAction.toPermHom H O ⟨w, hwH⟩) = 1
      rw [MonoidHom.mem_ker.mp h1, map_one]
    rw [MonoidHom.mem_ker]
    obtain ⟨j, h | h⟩ := descC u hu
    · have : u = (⟨x * z, mul_mem hxH hzH⟩ : H) ^ j := Subtype.ext h
      rw [this, map_zpow, hf1, one_zpow]
    · have : u = (⟨x * z, mul_mem hxH hzH⟩ : H) ^ j * ⟨w, hwH⟩ := Subtype.ext h
      rw [this, map_mul, map_zpow, hf1, one_zpow, hf2, one_mul]
  · rw [Subgroup.index_ker]
    have h1 : f.range = ⊤ := by
      rw [MonoidHom.range_eq_top]
      intro u
      rcases Int.units_eq_one_or u with h | h
      · exact ⟨1, by rw [h, map_one]⟩
      · exact ⟨w', by rw [h]; exact (Int.units_eq_one_or _).resolve_left hfw⟩
    rw [h1, Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_units_int]

end Main

end OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1_H1

theorem result : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1.H1 := by
  intro S _ _ _ hG x z w hx hz hw hxz hwx hc h360 hle hwz
  exact OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1_H1.case_one hG x z w hx hz hw hxz hwx hc h360 hle hwz

end Child0

namespace Child1

-- Credit: @bigdegenenergy

open Subgroup MulAction

namespace OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1_H2

open OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1 (perm_injective not_comm index_ge sylow_data)
open OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1 hiding H1 H2 main

section Main

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

/-- Sylow data in an arbitrary finite group. -/
theorem sylow_gen {A : Type*} [Group A] [Finite A] {p : ℕ} (hp : p.Prime) (x : A)
    (hx : orderOf x = p) (h2 : ¬ p ^ 2 ∣ Nat.card A) :
    ∃ e n : ℕ, e ∣ p - 1 ∧ n % p = 1 ∧ Nat.card (centralizer {x}) * e * n = Nat.card A ∧
      (e = 1 → ∃ M : Subgroup A, M.Normal ∧ Nat.card M * p = Nat.card A) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcx : Nat.card (zpowers x) = p := by rw [Nat.card_zpowers, hx]
  have hd : p ∣ Nat.card A := hx ▸ orderOf_dvd_natCard x
  have hfac : (Nat.card A).factorization p = 1 := by
    have h1 := (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hd
    have h3 := mt (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h2
    omega
  let P : Sylow p A := Sylow.ofCard (zpowers x) (by rw [hcx, hfac, pow_one])
  have hP : (P : Subgroup A) = zpowers x := rfl
  have hcent : centralizer ((zpowers x : Subgroup A) : Set A) = centralizer {x} := by
    ext g
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_iff]
    constructor
    · intro h; exact (h x (Subgroup.mem_zpowers x)).symm
    · rintro h y ⟨k, rfl⟩
      exact ((show Commute g x from h).zpow_right k).symm
  have hle : centralizer {x} ≤ normalizer (zpowers x : Set A) := by
    rw [← hcent]; exact Subgroup.centralizer_le_normalizer _
  refine ⟨(centralizer {x}).relIndex (normalizer (zpowers x : Set A)),
    (normalizer (zpowers x : Set A)).index, ?_, ?_, ?_, ?_⟩
  · have key := card_dvd_of_injective _
      (QuotientGroup.kerLift_injective (zpowers x).normalizerMonoidHom)
    rw [normalizerMonoidHom_ker, ← index, ← relIndex, hcent, IsCyclic.card_mulAut, hcx,
      Nat.totient_prime hp] at key
    exact key
  · have h1 := card_sylow_modEq_one p A
    rw [P.card_eq_index_normalizer] at h1
    have h3 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    exact (show (normalizer (zpowers x : Set A)).index % p = 1 % p from h1).trans h3
  · have := Subgroup.relIndex_mul_relIndex ⊥ _ _ bot_le hle
    rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at this
    rw [this, Subgroup.card_mul_index]
  · intro h
    have hNC : normalizer ((P : Subgroup A) : Set A) ≤ centralizer ((P : Subgroup A) : Set A) := by
      rw [hP, hcent]; exact Subgroup.relIndex_eq_one.mp h
    have hc := MonoidHom.ker_transferSylow_isComplement' P hNC
    refine ⟨(MonoidHom.transferSylow P hNC).ker, inferInstance, ?_⟩
    have := hc.card_mul_card
    rwa [show Nat.card (P : Subgroup A) = p from hcx] at this


/-- Elements of order 5 have centralizers of the same order. -/
theorem cent_card (hG : Nat.card G = 20160) [Fact (Nat.Prime 5)] (x x' : G) (hx : orderOf x = 5)
    (hx' : orderOf x' = 5) : Nat.card (centralizer {x'}) = Nat.card (centralizer {x}) := by
  obtain ⟨-, -, -, -, -, -, P, hP, -⟩ := setup hG x hx
  obtain ⟨-, -, -, -, -, -, P', hP', -⟩ := setup hG x' hx'
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P P'
  have h1 : g * x * g⁻¹ ∈ zpowers x' := by
    rw [← hP', ← hg]
    exact ⟨x, by change x ∈ (P : Subgroup G); rw [hP]; exact Subgroup.mem_zpowers x, rfl⟩
  have h2 : zpowers (g * x * g⁻¹) = zpowers x' := by
    apply Subgroup.eq_of_le_of_card_ge (by rwa [Subgroup.zpowers_le])
    rw [Nat.card_zpowers, Nat.card_zpowers, hx', show g * x * g⁻¹ = MulAut.conj g x from rfl,
      MulEquiv.orderOf_eq, hx]
  have h3 : centralizer {x'} = (centralizer {x}).map (MulAut.conj g).toMonoidHom := by
    ext u
    rw [Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro hu
      refine ⟨g⁻¹ * u * g, ?_, ?_⟩
      · obtain ⟨j, hj⟩ := h1
        have h4 : Commute u (g * x * g⁻¹) := by
          rw [← hj]; exact (show Commute u x' from hu).zpow_right j
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        calc g⁻¹ * u * g * x = g⁻¹ * (u * (g * x * g⁻¹)) * g := by group
          _ = g⁻¹ * ((g * x * g⁻¹) * u) * g := by rw [h4.eq]
          _ = x * (g⁻¹ * u * g) := by group
      · change g * (g⁻¹ * u * g) * g⁻¹ = u
        group
    · rintro ⟨v, hv, rfl⟩
      have hv' : Commute v x := Subgroup.mem_centralizer_singleton_iff.mp hv
      have h5 : x' ∈ zpowers (g * x * g⁻¹) := by rw [h2]; exact Subgroup.mem_zpowers x'
      obtain ⟨j, hj⟩ := h5
      have h6 : Commute (g * v * g⁻¹) (g * x * g⁻¹) := by
        change g * v * g⁻¹ * (g * x * g⁻¹) = g * x * g⁻¹ * (g * v * g⁻¹)
        calc g * v * g⁻¹ * (g * x * g⁻¹) = g * (v * x) * g⁻¹ := by group
          _ = g * (x * v) * g⁻¹ := by rw [hv'.eq]
          _ = g * x * g⁻¹ * (g * v * g⁻¹) := by group
      have h7 := h6.zpow_right j
      change Commute (g * v * g⁻¹) x'
      rw [← hj]; exact h7
  rw [h3]
  exact (Nat.card_congr ((centralizer {x}).equivMapOfInjective _
    (MulAut.conj g).injective).toEquiv).symm

omit [IsSimpleGroup G] in
/-- An element of order 5 that normalizes a subgroup of order 9 centralizes it. -/
theorem nine [Fact (Nat.Prime 5)] (x : G) (hx : orderOf x = 5) (R : Subgroup G)
    (hR : Nat.card R = 9) (hn : x ∈ normalizer (R : Set G)) : 9 ∣ Nat.card (centralizer {x}) := by
  let act : MulAction (zpowers x) R :=
    { smul := fun g r => ⟨(g : G) * r * (g : G)⁻¹, (Subgroup.mem_normalizer_iff.mp
        ((Subgroup.zpowers_le.mpr hn) g.2) r).mp r.2⟩
      one_smul := fun r => Subtype.ext (by
        change ((1 : zpowers x) : G) * r * ((1 : zpowers x) : G)⁻¹ = r; simp)
      mul_smul := fun a b r => Subtype.ext (by
        change ((a * b : zpowers x) : G) * r * ((a * b : zpowers x) : G)⁻¹ =
          a * (b * r * (b : G)⁻¹) * (a : G)⁻¹
        push_cast; group) }
  have hpg : IsPGroup 5 (zpowers x) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
  have h1 := hpg.card_modEq_card_fixedPoints R
  rw [hR] at h1
  let F : Subgroup G := R ⊓ centralizer {x}
  have h2 : Nat.card (fixedPoints (zpowers x) R) ≤ Nat.card F := by
    apply Nat.card_le_card_of_injective (fun r : fixedPoints (zpowers x) R =>
      (⟨r.1.1, r.1.2, Subgroup.mem_centralizer_singleton_iff.mpr (by
        have h3 : x * r.1.1 * x⁻¹ = r.1.1 :=
          congrArg Subtype.val (r.2 ⟨x, Subgroup.mem_zpowers x⟩)
        exact (mul_inv_eq_iff_eq_mul.mp h3).symm)⟩ : F))
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun f : F => (f : G)) h))
  have h4 : Nat.card F ∣ 9 := hR ▸ Subgroup.card_dvd_of_le inf_le_left
  have h5 : 9 % 5 = Nat.card (fixedPoints (zpowers x) R) % 5 := h1
  have h6 : Nat.card F = 9 := by
    have h7 : Nat.card F ≤ 9 := Nat.le_of_dvd (by norm_num) h4
    have h8 : 4 ≤ Nat.card F := by omega
    interval_cases hF : Nat.card F <;> omega
  rw [← h6]
  exact Subgroup.card_dvd_of_le inf_le_right

/-- No subgroup of order 180 contains the centralizer of `x` if that centralizer has order 30. -/
theorem no_180 (hG : Nat.card G = 20160) [Fact (Nat.Prime 5)] (x : G) (hx : orderOf x = 5)
    (hc : Nat.card (centralizer {x}) = 30) (A : Subgroup G) (hA : Nat.card A = 180)
    (hxA : x ∈ A) (hcA : 30 ∣ Nat.card (centralizer {(⟨x, hxA⟩ : A)})) : False := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨e, n, he, hn, hen, hM⟩ := sylow_gen (p := 5) (by norm_num) (⟨x, hxA⟩ : A)
    (by rw [← Subgroup.orderOf_coe]; exact hx) (by rw [hA]; norm_num)
  obtain ⟨j, hj⟩ := hcA
  rw [hj, hA] at hen
  have hjen : j * e * n = 6 := by
    have : 30 * j * e * n = 30 * (j * e * n) := by ring
    omega
  have he1 : e = 1 := by
    have hn6 : n ∣ 6 := ⟨j * e, by rw [← hjen]; ring⟩
    have he6 : e ∣ 6 := ⟨j * n, by rw [← hjen]; ring⟩
    have hn' : n ≤ 6 := Nat.le_of_dvd (by norm_num) hn6
    have he' : e ≤ 4 := Nat.le_of_dvd (by norm_num) he
    have hj6 : j ≤ 6 := Nat.le_of_dvd (by norm_num) ⟨e * n, by rw [← hjen]; ring⟩
    have hj' : j * 30 ∣ 30 := by
      have h1 : Nat.card (centralizer {(⟨x, hxA⟩ : A)}) ∣ Nat.card (centralizer {x}) := by
        apply Subgroup.card_dvd_of_injective
          (((A.subtype).comp (centralizer {(⟨x, hxA⟩ : A)}).subtype).codRestrict
            (centralizer {x}) (fun u => Subgroup.mem_centralizer_singleton_iff.mpr
              (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp u.2))))
        intro a b h
        exact Subtype.ext (Subtype.ext (congrArg (fun f : centralizer {x} => (f : G)) h))
      rw [hj, hc] at h1
      rwa [mul_comm]
    have hj1 : j = 1 := by
      have := Nat.le_of_dvd (by norm_num) hj'
      have : j ≠ 0 := by rintro rfl; simp at hjen
      omega
    subst hj1
    interval_cases n <;> omega
  obtain ⟨M, hMn, hMc⟩ := hM he1
  have hM36 : Nat.card M = 36 := by omega
  let R : Sylow 3 M := default
  have hR9 : Nat.card R = 9 := by
    rw [R.card_eq_multiplicity, hM36, show (36 : ℕ) = 3 ^ 2 * 4 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization_pow (by norm_num)]
    have : (4 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    simp [this]
  have hfr := Sylow.normalizer_sup_eq_top R
  let R' : Subgroup A := (R : Subgroup M).map M.subtype
  have h5 : 5 ∣ Nat.card (normalizer (R' : Set A)) := by
    have h1 : M.index = 5 := by
      have := M.card_mul_index
      rw [hA, hM36] at this; omega
    have h4 : M.relIndex (normalizer (R' : Set A) ⊔ M) = M.relIndex (normalizer (R' : Set A)) :=
      Subgroup.relIndex_sup_right _ _
    rw [show normalizer (R' : Set A) ⊔ M = ⊤ from hfr, Subgroup.relIndex_top_right, h1] at h4
    rw [h4]; exact Subgroup.relIndex_dvd_card _ _
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (R' : Set A)) 5 h5
  rw [← Subgroup.orderOf_coe] at hy
  have hR'9 : Nat.card R' = 9 := by
    rw [← hR9]
    exact (Nat.card_congr ((R : Subgroup M).equivMapOfInjective _ M.subtype_injective).toEquiv).symm
  have h7 := nine (y : A) hy R' hR'9 y.2
  have h8 : Nat.card (centralizer {(y : A)}) ∣ Nat.card (centralizer {((y : A) : G)}) := by
    apply Subgroup.card_dvd_of_injective
      (((A.subtype).comp (centralizer {(y : A)}).subtype).codRestrict
        (centralizer {((y : A) : G)}) (fun u => Subgroup.mem_centralizer_singleton_iff.mpr
          (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp u.2))))
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun f : centralizer {((y : A) : G)} => (f : G)) h))
  have h9 := h7.trans h8
  rw [cent_card hG x _ hx (by rw [Subgroup.orderOf_coe]; exact hy), hc] at h9
  revert h9; decide

/-- An element of the centralizer of `x` of order prime to 5 is moved into that centralizer by
every element of `H`. -/
theorem conj_cent (hG : Nat.card G = 20160) (x : G) (hx : orderOf x = 5) (H : Subgroup G)
    (hle : normalizer (zpowers x : Set G) ≤ H) (h360 : Nat.card H = 360)
    (hc : Nat.card (centralizer {x}) = 30) (u h : G) (hu : u ∈ centralizer {x})
    (n : ℕ) (hn5 : Nat.Coprime n 5) (hun : u ^ n = 1) (hh : h ∈ H) :
    h * u * h⁻¹ ∈ centralizer {x} := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨e0, he0, hn, hn8, hcard, hS, P, hP, hfix⟩ := setup hG x hx
  have hXN : Nat.card (Sylow 5 G) = (normalizer (zpowers x : Set G)).index := by
    have h : (P : Set G) = (zpowers x : Set G) := congrArg (fun K : Subgroup G => (K : Set G)) hP
    rw [P.card_eq_index_normalizer, h]
  have h336 : Nat.card (Sylow 5 G) = 336 := by
    rw [hc] at hcard; rcases he0 with rfl | rfl <;> omega
  let N : Subgroup G := normalizer (zpowers x : Set G)
  have hx5 : x ^ 5 = 1 := hx ▸ pow_orderOf_eq_one x
  have hxN : x ∈ N := Subgroup.le_normalizer (Subgroup.mem_zpowers x)
  have hxH : x ∈ H := hle hxN
  let C : Subgroup G := centralizer {x}
  have memC : ∀ u, u ∈ C ↔ u * x = x * u := fun u => Subgroup.mem_centralizer_singleton_iff
  -- the six Sylow 5-subgroups in `H`
  let O := orbit H P
  have hNc : Nat.card N = 60 := by
    have := N.card_mul_index
    rw [← hXN, h336, hG] at this; omega
  have hstab : ∀ g : G, g • P = P ↔ g ∈ N := by
    intro g
    have h : (P : Set G) = (zpowers x : Set G) := congrArg (fun K : Subgroup G => (K : Set G)) hP
    rw [Sylow.smul_eq_iff_mem_normalizer, h]
  have hO : Nat.card O = 6 := by
    have h1 := (stabilizer H P).card_mul_index
    have h2 : Nat.card (stabilizer H P) = 60 := by
      rw [← hNc]
      apply Nat.card_congr
      exact
        { toFun := fun g => ⟨g.1.1, (hstab _).mp g.2⟩
          invFun := fun g => ⟨⟨g.1, hle g.2⟩, (hstab _).mpr g.2⟩
          left_inv := fun g => rfl
          right_inv := fun g => rfl }
    rw [h2, show Nat.card H = 360 from h360] at h1
    have h3 : (stabilizer H P).index = Nat.card O :=
      (Nat.card_congr (orbitEquivQuotientStabilizer H P)).symm
    omega
  have hxP : x • P = P := (hstab x).mpr hxN
  let xH : H := ⟨x, hxH⟩
  let o : O := ⟨P, mem_orbit_self P⟩
  have hxo : ∀ q : O, xH • q = q → q = o := fun q hq =>
    Subtype.ext (hfix q.1 (congrArg Subtype.val hq))
  -- elements that commute with `x` and have order prime to 5 act trivially
  have trivO : ∀ u : H, (u : G) ∈ C → (∃ n : ℕ, Nat.Coprime n 5 ∧ (u : G) ^ n = 1) →
      ∀ q : O, u • q = q := by
    rintro u hu ⟨n, hn5, hun⟩ q
    have cux : Commute (u : G) x := (memC _).mp hu
    have huP : (u : G) • P = P := by
      apply hfix; rw [smul_smul, ← cux.eq, ← smul_smul, hxP]
    by_cases hq : q = o
    · rw [hq]; exact Subtype.ext huP
    have hreach : ∃ i : ℕ, xH ^ i • q = u • q := by
      let f : Option (Fin 5) → O := fun i => i.elim o (fun i => xH ^ i.1 • q)
      have hpw : ∀ d : ℕ, 0 < d → d < 5 → xH ^ d • q ≠ q := by
        intro d h0 h5 h
        apply hq; apply hxo
        have h1 : xH ^ d ∈ stabilizer H q := h
        have hx5' : xH ^ 5 = 1 := Subtype.ext hx5
        have h2 : ∃ k, xH = (xH ^ d) ^ k := by
          interval_cases d
          · exact ⟨1, by simp⟩
          · exact ⟨3, by rw [← pow_mul, show 2 * 3 = 5 + 1 by norm_num, pow_add, hx5']; simp⟩
          · exact ⟨2, by rw [← pow_mul, show 3 * 2 = 5 + 1 by norm_num, pow_add, hx5']; simp⟩
          · exact ⟨4, by rw [← pow_mul, show 4 * 4 = 5 * 3 + 1 by norm_num, pow_add, pow_mul, hx5']; simp⟩
        obtain ⟨k, hk⟩ := h2
        have h3 : xH ∈ stabilizer H q := by
          have := Subgroup.pow_mem _ h1 k
          rwa [← hk] at this
        exact h3
      have hxoo : ∀ i : ℕ, xH ^ i • o = o := fun i =>
        Subgroup.pow_mem (stabilizer H o) (show xH ∈ stabilizer H o from Subtype.ext hxP) i
      have hlt : ∀ i j : Fin 5, i < j → xH ^ i.1 • q ≠ xH ^ j.1 • q := by
        intro i j hij h
        have h2 : j.1 = i.1 + (j.1 - i.1) := by have := Fin.lt_def.mp hij; omega
        rw [h2, pow_add, mul_smul] at h
        exact hpw (j.1 - i.1) (by have := Fin.lt_def.mp hij; omega) (by omega)
          (smul_left_cancel _ h).symm
      have hf : Function.Injective f := by
        rintro (_ | i) (_ | j) h
        · rfl
        · exfalso; apply hq
          have h1 : o = xH ^ j.1 • q := h
          rw [← hxoo j.1] at h1; exact (smul_left_cancel _ h1).symm
        · exfalso; apply hq
          have h1 : xH ^ i.1 • q = o := h
          rw [← hxoo i.1] at h1; exact smul_left_cancel _ h1
        · have h1 : xH ^ i.1 • q = xH ^ j.1 • q := h
          rcases lt_trichotomy i j with h2 | h2 | h2
          · exact absurd h1 (hlt i j h2)
          · rw [h2]
          · exact absurd h1.symm (hlt j i h2)
      have hb := (Nat.bijective_iff_injective_and_card f).mpr ⟨hf, by
        rw [hO, Nat.card_eq_fintype_card]; rfl⟩
      obtain ⟨i, hi⟩ := hb.2 (u • q)
      cases i with
      | none =>
        exfalso; apply hq
        have h1 : o = u • q := hi
        have h2 : u • o = o := Subtype.ext huP
        rw [← h2] at h1; exact (smul_left_cancel _ h1).symm
      | some i => exact ⟨i.1, hi⟩
    obtain ⟨i, hi⟩ := hreach
    have cu : Commute u xH := Subtype.ext cux
    have h1 : ∀ k : ℕ, u ^ k • q = (xH ^ i) ^ k • q := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_smul, ih, ← mul_smul, ((cu.pow_right i).pow_right k).eq, mul_smul, ← hi,
          ← mul_smul, ← pow_succ]
    have h2 : (xH ^ i) ^ n ∈ stabilizer H q := by
      change (xH ^ i) ^ n • q = q
      rw [← h1, show u ^ n = 1 from Subtype.ext hun, one_smul]
    have h3 : (xH ^ i) ^ 5 ∈ stabilizer H q := by
      rw [← pow_mul, mul_comm, pow_mul, show xH ^ 5 = 1 from Subtype.ext hx5, one_pow]
      exact one_mem _
    have h4 : (xH ^ i) ^ (Nat.gcd n 5) ∈ stabilizer H q := by
      rw [← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul]
      exact mul_mem (Subgroup.zpow_mem _ (by rw [zpow_natCast]; exact h2) _)
        (Subgroup.zpow_mem _ (by rw [zpow_natCast]; exact h3) _)
    rw [hn5, pow_one] at h4
    rw [← hi]; exact h4
  -- elements that act trivially commute with `x`
  let ker : Subgroup H := (MulAction.toPermHom H O).ker
  have memker : ∀ u : H, u ∈ ker ↔ ∀ q : O, u • q = q := by
    intro u
    rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff]; exact Iff.rfl
  have hxker : ∀ k : ℤ, xH ^ k ∈ ker → x ^ k = 1 := by
    intro k hk
    by_contra hne
    have hord : orderOf (x ^ k) = 5 := by
      have h1 : orderOf (x ^ k) ∣ 5 := orderOf_dvd_of_pow_eq_one (by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx5, one_zpow])
      rcases (Nat.dvd_prime (by norm_num)).mp h1 with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) hne
      · exact h
    have h2 : zpowers (x ^ k) = zpowers x := by
      apply Subgroup.eq_of_le_of_card_ge
      · rw [Subgroup.zpowers_le]; exact ⟨k, rfl⟩
      · rw [Nat.card_zpowers, Nat.card_zpowers, hord, hx]
    obtain ⟨j, hj⟩ : x ∈ zpowers (x ^ k) := h2 ▸ Subgroup.mem_zpowers x
    have h3 : xH ∈ ker := by
      have h4 : xH = (xH ^ k) ^ j := Subtype.ext hj.symm
      rw [h4]; exact Subgroup.zpow_mem _ hk j
    have h5 : ∀ q : O, q = o := fun q => hxo q ((memker xH).mp h3 q)
    have : Nat.card O = 1 := Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b => (h5 a).trans (h5 b).symm⟩, ⟨o⟩⟩
    omega
  have kerC : ∀ u : H, u ∈ ker → (u : G) ∈ C := by
    intro u hu
    have h1 : (u : G) ∈ N := (hstab _).mp (congrArg Subtype.val ((memker u).mp hu o))
    have h2 : (u : G) * x * (u : G)⁻¹ ∈ zpowers x :=
      (Subgroup.mem_normalizer_iff.mp h1 x).mp (Subgroup.mem_zpowers x)
    obtain ⟨k, hk⟩ := h2
    have hk' : x ^ k = u * x * (u : G)⁻¹ := hk
    have h3 : xH ^ (k - 1) ∈ ker := by
      have h4 : xH ^ (k - 1) = u * (xH * u⁻¹ * xH⁻¹) := by
        apply Subtype.ext
        change x ^ (k - 1) = u * (x * (u : G)⁻¹ * x⁻¹)
        rw [zpow_sub_one, hk']; group
      rw [h4]
      exact mul_mem hu ((inferInstance : ker.Normal).conj_mem _ (inv_mem hu) xH)
    have h5 := hxker _ h3
    rw [zpow_sub_one, hk'] at h5
    rw [memC]
    have h6 := mul_inv_eq_one.mp h5
    exact mul_inv_eq_iff_eq_mul.mp h6
  have huH : u ∈ H := hle (Subgroup.centralizer_le_normalizer _ (by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨j, rfl⟩
    exact ((show Commute u x from (memC u).mp hu).zpow_right j).eq.symm))
  have h1 : (⟨u, huH⟩ : H) ∈ ker := (memker _).mpr (trivO ⟨u, huH⟩ hu ⟨n, hn5, hun⟩)
  exact kerC _ ((inferInstance : ker.Normal).conj_mem _ h1 ⟨h, hh⟩)

omit [IsSimpleGroup G] in
/-- Two independent commuting elements of prime order `p` give a subgroup of order `p ^ 2`. -/
theorem sq_dvd {p : ℕ} (hp : p.Prime) (a b : G) (ha : orderOf a = p) (hb : orderOf b = p)
    (hab : Commute a b) (hn : a ∉ zpowers b) (A : Subgroup G) (haA : a ∈ A) (hbA : b ∈ A) :
    p * p ∣ Nat.card A := by
  have hcomm : ∀ (m : zpowers a) (n : zpowers b), Commute ((zpowers a).subtype m)
      ((zpowers b).subtype n) := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    exact hab.zpow_zpow i j
  let f : zpowers a × zpowers b →* G := MonoidHom.noncommCoprod _ _ hcomm
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨m, n⟩ h
    have h1 : (m : G) * n = 1 := h
    have h2 : (m : G) = (n : G)⁻¹ := eq_inv_of_mul_eq_one_left h1
    have hm : (m : G) = 1 := by
      by_contra hne
      have : Fact p.Prime := ⟨hp⟩
      have h3 : Nat.card (zpowers a) = p := by rw [Nat.card_zpowers, ha]
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_prime_card h3
        (g := m) (g' := ⟨a, Subgroup.mem_zpowers a⟩) (fun h => hne (congrArg Subtype.val h)))
      apply hn
      have h4 : (m : G) ^ k = a := congrArg Subtype.val hk
      rw [← h4, h2]
      exact Subgroup.zpow_mem _ (inv_mem n.2) k
    have hn1 : (n : G) = 1 := by rw [hm, one_mul] at h1; exact h1
    exact Prod.ext (Subtype.ext hm) (Subtype.ext hn1)
  have hfA : ∀ q, f q ∈ A := by
    rintro ⟨m, n⟩
    exact mul_mem ((Subgroup.zpowers_le.mpr haA) m.2) ((Subgroup.zpowers_le.mpr hbA) n.2)
  have h1 := Subgroup.card_dvd_of_injective (f.codRestrict A hfA)
    (fun a b h => hf (congrArg Subtype.val h))
  rwa [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers, ha, hb] at h1

omit [Finite G] [IsSimpleGroup G] in
theorem cent_inf (A : Subgroup G) (a : G) (ha : a ∈ A) :
    Nat.card (centralizer {(⟨a, ha⟩ : A)}) = Nat.card (A ⊓ centralizer {a} : Subgroup G) := by
  apply Nat.card_congr
  exact
    { toFun := fun u => ⟨u.1.1, u.1.2, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp u.2))⟩
      invFun := fun u => ⟨⟨u.1, u.2.1⟩, Subgroup.mem_centralizer_singleton_iff.mpr
        (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp u.2.2))⟩
      left_inv := fun u => rfl
      right_inv := fun u => rfl }

/-- In a group of order 20 all elements of order 5 lie in one subgroup. -/
theorem five_twenty {A : Type*} [Group A] [Finite A] (hA : Nat.card A = 20) (a b : A)
    (ha : orderOf a = 5) (hb : orderOf b = 5) : b ∈ zpowers a := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h5 : ∀ Q : Sylow 5 A, Nat.card Q = 5 := by
    intro Q
    rw [Q.card_eq_multiplicity, hA, show (20 : ℕ) = 5 ^ 1 * 4 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization_pow (by norm_num)]
    have : (4 : ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    simp [this]
  have syl : ∀ c : A, orderOf c = 5 → ∃ Q : Sylow 5 A, (Q : Subgroup A) = zpowers c := by
    intro c hc
    have hp : IsPGroup 5 (zpowers c) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hc, pow_one])
    obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
    exact ⟨Q, (Subgroup.eq_of_le_of_card_ge hQ (by
      rw [Nat.card_zpowers, hc]; exact (h5 Q).le)).symm⟩
  obtain ⟨P, hP⟩ := syl a ha
  obtain ⟨Q, hQ⟩ := syl b hb
  have h1 : Nat.card (Sylow 5 A) = 1 := by
    have h2 : Nat.card (Sylow 5 A) % 5 = 1 := card_sylow_modEq_one 5 A
    have h3 := P.card_dvd_index
    have h4 := (P : Subgroup A).card_mul_index
    rw [show Nat.card (P : Subgroup A) = 5 from h5 P, hA] at h4
    have h6 : (P : Subgroup A).index = 4 := by omega
    rw [h6] at h3
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  have h2 := (Nat.card_eq_one_iff_unique.mp h1).1.elim P Q
  rw [← hP, h2, hQ]; exact Subgroup.mem_zpowers b

theorem comm3 (z u : G) (hz : orderOf z = 3) (hu : u ^ 3 = 1)
    (h : u ∈ normalizer (zpowers z : Set G)) : Commute u z := by
  rcases fix_or_inv z u hz ((Subgroup.mem_normalizer_iff.mp h z).mp
    (Subgroup.mem_zpowers z)) with h1 | h1
  · exact h1
  · exfalso
    have h2 : u * z⁻¹ * u⁻¹ = z := by
      have : u * z⁻¹ * u⁻¹ = (u * z * u⁻¹)⁻¹ := by group
      rw [this, h1, inv_inv]
    have h3 : z = z⁻¹ := by
      calc z = u ^ 3 * z * (u ^ 3)⁻¹ := by rw [hu]; group
        _ = u * (u * (u * z * u⁻¹) * u⁻¹) * u⁻¹ := by
            simp only [pow_succ, pow_zero, one_mul]; group
        _ = z⁻¹ := by rw [h1, h2, h1]
    have h4 : z ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [h3]; exact mul_inv_cancel z
    have := orderOf_dvd_of_pow_eq_one h4
    rw [hz] at this; omega

theorem mem_of_sq {p : ℕ} (hp : p.Prime) (a b : G) (ha : a ^ p = 1) (hb : orderOf b = p)
    (hab : Commute a b) (A : Subgroup G) (haA : a ∈ A) (hbA : b ∈ A)
    (hd : ¬ p * p ∣ Nat.card A) : a ∈ zpowers b := by
  by_contra hn
  have h1 : a ≠ 1 := by rintro rfl; exact hn (one_mem _)
  have : Fact p.Prime := ⟨hp⟩
  exact hd (sq_dvd hp a b (orderOf_eq_prime ha h1) hb hab hn A haA hbA)

def Tri (x z w : G) : Prop := orderOf x = 5 ∧ orderOf z = 3 ∧ orderOf w = 2 ∧ Commute x z ∧
  Commute w x ∧ w * z * w⁻¹ = z⁻¹

theorem ord_conj (g u : G) : orderOf (g * u * g⁻¹) = orderOf u :=
  orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective u

theorem com_conj (g u v : G) (h : Commute u v) : Commute (g * u * g⁻¹) (g * v * g⁻¹) :=
  h.map (MulAut.conj g)

theorem tri_conj (x z w g : G) (h : Tri x z w) :
    Tri (g * x * g⁻¹) (g * z * g⁻¹) (g * w * g⁻¹) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by rw [ord_conj, h1], by rw [ord_conj, h2], by rw [ord_conj, h3], com_conj _ _ _ h4,
    com_conj _ _ _ h5, ?_⟩
  calc g * w * g⁻¹ * (g * z * g⁻¹) * (g * w * g⁻¹)⁻¹ = g * (w * z * w⁻¹) * g⁻¹ := by group
    _ = (g * z * g⁻¹)⁻¹ := by rw [h6]; group

theorem norm_of_comm (c z : G) (h : Commute c z) : c ∈ normalizer (zpowers z : Set G) :=
  Subgroup.centralizer_le_normalizer _ (by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨j, rfl⟩
    exact (h.zpow_right j).eq.symm)

theorem five_norm (hG : Nat.card G = 20160)
    (h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30) (x z : G)
    (hx : orderOf x = 5) (hz : orderOf z = 3) (hxz : Commute x z) :
    normalizer (zpowers x : Set G) ≤ normalizer (zpowers z : Set G) ∧
      Nat.card (normalizer (zpowers z : Set G)) = 360 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨e0, he0, hn, hn8, hcard, hS, P, hP, hfix⟩ := setup hG x hx
  have hXN : Nat.card (Sylow 5 G) = (normalizer (zpowers x : Set G)).index := by
    have h : (P : Set G) = (zpowers x : Set G) := congrArg (fun K : Subgroup G => (K : Set G)) hP
    rw [P.card_eq_index_normalizer, h]
  have h336 : Nat.card (Sylow 5 G) = 336 := by
    rw [h30 x hx] at hcard; rcases he0 with rfl | rfl <;> omega
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := centralizer {x}) 2
    (by rw [h30 x hx]; norm_num)
  exact thirty hG hS x z w hx hz (by rw [Subgroup.orderOf_coe]; exact hw) hxz
    (Subgroup.mem_centralizer_singleton_iff.mp w.2) (h30 x hx) h336 hXN

theorem comm5 (hG : Nat.card G = 20160)
    (h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30) (x z s : G)
    (hx : orderOf x = 5) (hz : orderOf z = 3) (hs : s ^ 3 = 1) (hxz : Commute x z)
    (hxs : Commute x s) : s ∈ zpowers z := by
  have h1 := (five_norm hG h30 x z hx hz hxz).1 (norm_of_comm s x hxs.symm)
  exact mem_of_sq (by norm_num) s z hs hz (comm3 z s hz hs h1) (centralizer {x})
    (Subgroup.mem_centralizer_singleton_iff.mpr hxs.symm.eq)
    (Subgroup.mem_centralizer_singleton_iff.mpr hxz.symm.eq) (by rw [h30 x hx]; norm_num)

theorem decomp (hG : Nat.card G = 20160)
    (h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30) (x z w c : G)
    (h : Tri x z w) (hc : Commute c z) : ∃ i : ℕ, Commute (z ^ i * c) w := by
  obtain ⟨hx, hz, hw, hxz, hwx, hwz⟩ := h
  have hz3 : z ^ 3 = 1 := hz ▸ pow_orderOf_eq_one z
  have hw2 : w ^ 2 = 1 := hw ▸ pow_orderOf_eq_one w
  have hww : w * w = 1 := by rw [← pow_two]; exact hw2
  obtain ⟨hle, h360⟩ := five_norm hG h30 x z hx hz hxz
  have ht := conj_cent hG x hx _ hle h360 (h30 x hx) w c
    (Subgroup.mem_centralizer_singleton_iff.mpr hwx.eq) 2 (by norm_num) hw2 (norm_of_comm c z hc)
  obtain ⟨t, htd⟩ : ∃ t, t = c * w * c⁻¹ := ⟨_, rfl⟩
  rw [← htd] at ht
  have htt : t * t = 1 := by
    rw [htd]; calc c * w * c⁻¹ * (c * w * c⁻¹) = c * (w * w) * c⁻¹ := by group
      _ = 1 := by rw [hww]; group
  have htx : Commute t x := Subgroup.mem_centralizer_singleton_iff.mp ht
  have hsw : SemiconjBy w z z⁻¹ := by
    change w * z = z⁻¹ * w
    rw [← hwz]; group
  have hst : SemiconjBy t z z⁻¹ := by
    rw [htd]
    exact (SemiconjBy.mul_left (show SemiconjBy c z⁻¹ z⁻¹ from hc.inv_right) hsw).mul_left
      (show SemiconjBy c⁻¹ z z from hc.inv_left)
  obtain ⟨q, hqd⟩ : ∃ q, q = t * w := ⟨_, rfl⟩
  have hqz : Commute q z := by
    have h1 : SemiconjBy t z⁻¹ z := by have := hst.inv_right; rwa [inv_inv] at this
    rw [hqd]; exact h1.mul_left hsw
  have hqx : Commute q x := by rw [hqd]; exact htx.mul_left hwx
  have hwq : w * q * w⁻¹ = q⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [hqd]
    calc t * w * (w * (t * w) * w⁻¹) = t * (w * w) * t := by group
      _ = 1 := by rw [hww, mul_one, htt]
  have hwqn : ∀ n : ℕ, w * q ^ n * w⁻¹ = (q ^ n)⁻¹ := by
    intro n; rw [← conj_pow, hwq, inv_pow]
  have hqC : ∀ n : ℕ, q ^ n ∈ centralizer {x} := fun n =>
    Subgroup.mem_centralizer_singleton_iff.mpr (hqx.pow_left n).eq
  have hq30 : q ^ 30 = 1 := by
    have h1 : (⟨q, by simpa using hqC 1⟩ : centralizer {x}) ^ 30 = 1 := by
      rw [← h30 x hx]; exact pow_card_eq_one'
    exact congrArg Subtype.val h1
  have hq15 : q ^ 15 = 1 := by
    have h1 : (q ^ 15) ^ 2 = 1 := by rw [← pow_mul]; exact hq30
    have h2 : Commute (q ^ 15) w := by
      have h3 := hwqn 15
      have h4 : (q ^ 15)⁻¹ = q ^ 15 := by
        rw [inv_eq_iff_mul_eq_one, ← pow_two]; exact h1
      rw [h4] at h3
      exact (mul_inv_eq_iff_eq_mul.mp h3).symm
    have h5 := mem_of_sq (by norm_num) (q ^ 15) w h1 hw h2 (centralizer {x}) (hqC 15)
      (Subgroup.mem_centralizer_singleton_iff.mpr hwx.eq) (by rw [h30 x hx]; norm_num)
    obtain ⟨j, hj⟩ := (mem_powers_iff_mem_zpowers).mpr h5
    have hj' : w ^ j = q ^ 15 := hj
    rcases Nat.even_or_odd' j with ⟨k, hk | hk⟩
    · rw [← hj', hk, pow_mul, hw2, one_pow]
    · exfalso
      have h6 : w = q ^ 15 := by rw [← hj', hk, pow_add, pow_mul, hw2, one_pow, one_mul, pow_one]
      have h7 : Commute w z := by rw [h6]; exact hqz.pow_left 15
      have h8 : z = z⁻¹ := by
        rw [← hwz, h7.eq]; group
      have h9 : z ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [h8]; exact mul_inv_cancel z
      have := orderOf_dvd_of_pow_eq_one h9
      rw [hz] at this; omega
  have hq3 : q ^ 3 = 1 := by
    have h1 := mem_of_sq (by norm_num) (q ^ 6) x (by rw [← pow_mul]; exact hq30) hx
      (hqx.pow_left 6) (centralizer {x}) (hqC 6) (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
      (by rw [h30 x hx]; norm_num)
    obtain ⟨j, hj⟩ := h1
    have hj' : x ^ j = q ^ 6 := hj
    have h2 : Commute w (q ^ 6) := by rw [← hj']; exact hwx.zpow_right j
    have h3 := hwqn 6
    rw [h2.eq, mul_inv_cancel_right] at h3
    have h4 : q ^ 12 = 1 := by
      have : q ^ 12 = q ^ 6 * q ^ 6 := by rw [← pow_add]
      rw [this]; nth_rewrite 2 [h3]; exact mul_inv_cancel _
    have h5 : q ^ 15 = q ^ 12 * q ^ 3 := by rw [← pow_add]
    rw [hq15, h4, one_mul] at h5; exact h5.symm
  obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers).mpr
    (comm5 hG h30 x z q hx hz hq3 hxz hqx.symm)
  have hi' : z ^ i = q := hi
  refine ⟨i, ?_⟩
  have ha : c * w = t * c := by rw [htd]; group
  have hb : t = z ^ i * w := by rw [hi', hqd, mul_assoc, hww, mul_one]
  have hcc : w * z ^ i = (z ^ i)⁻¹ * w := by
    have := (hsw.pow_right i).eq; rwa [inv_pow] at this
  have hd : z ^ i * z ^ i = (z ^ i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, ← pow_add, show i + i + i = 3 * i by ring, pow_mul, hz3, one_pow]
  calc z ^ i * c * w = z ^ i * (c * w) := mul_assoc _ _ _
    _ = (z ^ i * z ^ i) * w * c := by rw [ha, hb]; simp only [mul_assoc]
    _ = w * z ^ i * c := by rw [hd, hcc]
    _ = w * (z ^ i * c) := mul_assoc _ _ _

noncomputable def cz (z : G) (q : G ⧸ normalizer (zpowers z : Set G)) : G :=
  q.out * z * q.out⁻¹

theorem fix_mem (H : Subgroup G) (u : G) (p : G ⧸ H) : u • p = p ↔ p.out⁻¹ * u * p.out ∈ H := by
  constructor
  · intro h
    have h2 : u • ((p.out : G) : G ⧸ H) = ((p.out : G) : G ⧸ H) := by
      rw [QuotientGroup.out_eq']; exact h
    have h3 := H.inv_mem (QuotientGroup.eq.mp (show ((u * p.out : G) : G ⧸ H) = _ from h2))
    simpa [mul_assoc] using h3
  · intro h
    have h2 : ((u * p.out : G) : G ⧸ H) = ((p.out : G) : G ⧸ H) :=
      QuotientGroup.eq.mpr (by simpa [mul_assoc] using H.inv_mem h)
    have h3 : u • ((p.out : G) : G ⧸ H) = ((p.out : G) : G ⧸ H) := h2
    rwa [QuotientGroup.out_eq'] at h3

theorem fix_com (z : G) (hz : orderOf z = 3) (u : G) (hu : u ^ 3 = 1)
    (p : G ⧸ normalizer (zpowers z : Set G)) : u • p = p ↔ Commute u (cz z p) := by
  rw [fix_mem]
  constructor
  · intro h
    have h1 := comm3 z _ hz (by
      have := conj_pow (i := 3) (a := p.out⁻¹) (b := u)
      rw [inv_inv] at this; rw [this, hu]; group) h
    have h2 := com_conj p.out _ _ h1
    have h3 : p.out * (p.out⁻¹ * u * p.out) * p.out⁻¹ = u := by group
    rwa [h3] at h2
  · intro h
    apply norm_of_comm
    have h2 := com_conj p.out⁻¹ _ _ h
    have h3 : p.out⁻¹ * (cz z p) * p.out⁻¹⁻¹ = z := by unfold cz; group
    rw [h3, inv_inv] at h2; exact h2

theorem cz_eq (z : G) (p q : G ⧸ normalizer (zpowers z : Set G))
    (h : cz z p ∈ zpowers (cz z q)) : p = q := by
  obtain ⟨j, hj⟩ := h
  have hj' : (q.out * z * q.out⁻¹) ^ j = p.out * z * p.out⁻¹ := hj
  rw [conj_zpow] at hj'
  have h1 : q.out⁻¹ * p.out ∈ normalizer (zpowers z : Set G) := by
    apply mem_norm
    rintro _ ⟨k, rfl⟩
    have h2 : q.out⁻¹ * p.out * z * (q.out⁻¹ * p.out)⁻¹ = z ^ j := by
      calc _ = q.out⁻¹ * (p.out * z * p.out⁻¹) * q.out := by group
        _ = z ^ j := by rw [← hj']; group
    change q.out⁻¹ * p.out * z ^ k * (q.out⁻¹ * p.out)⁻¹ ∈ _
    rw [← conj_zpow, h2]
    exact Subgroup.zpow_mem _ (Subgroup.zpow_mem _ (Subgroup.mem_zpowers z) j) k
  have h3 := QuotientGroup.eq.mpr h1
  rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h3
  exact h3.symm

theorem cz_ord (z : G) (hz : orderOf z = 3) (q : G ⧸ normalizer (zpowers z : Set G)) :
    orderOf (cz z q) = 3 := (ord_conj _ _).trans hz

theorem cz_three (z : G) (hz : orderOf z = 3) (q : G ⧸ normalizer (zpowers z : Set G)) :
    cz z q ^ 3 = 1 := by
  have h := pow_orderOf_eq_one (cz z q)
  rwa [cz_ord z hz q] at h

theorem fixcard (y : G) {Y : Type*} [MulAction G Y] :
    Nat.card (fixedPoints (zpowers y) Y) = Nat.card {p : Y // y • p = p} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  constructor
  · intro h; exact h ⟨y, Subgroup.mem_zpowers y⟩
  · rintro h ⟨_, k, rfl⟩
    exact Subgroup.zpow_mem (stabilizer G p) (show y ∈ stabilizer G p from h) k

theorem fifty_six (hG : Nat.card G = 20160)
    (h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30) (x z w : G)
    (h : Tri x z w) : Nat.card (G ⧸ normalizer (zpowers z : Set G)) = 56 := by
  have h1 := (normalizer (zpowers z : Set G)).card_mul_index
  rw [(five_norm hG h30 x z h.1 h.2.1 h.2.2.2.1).2, hG] at h1
  change (normalizer (zpowers z : Set G)).index = 56
  omega

theorem eleven (hG : Nat.card G = 20160)
    (h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30) (x z w : G)
    (h : Tri x z w) (q : G ⧸ normalizer (zpowers z : Set G)) :
    11 ≤ Nat.card {p : G ⧸ normalizer (zpowers z : Set G) // cz z q • p = p} := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hz := h.2.1
  have h56 := fifty_six hG h30 x z w h
  have hT := tri_conj x z w q.out h
  have hy := cz_ord z hz q
  obtain ⟨x', hxd⟩ : ∃ x', x' = q.out * x * q.out⁻¹ := ⟨_, rfl⟩
  have hx' : orderOf x' = 5 := by rw [hxd]; exact hT.1
  have hc : Commute (cz z q) x' := by rw [hxd]; exact hT.2.2.2.1.symm
  have h3 : IsPGroup 3 (zpowers (cz z q)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy, pow_one])
  have h4 : Nat.card (G ⧸ normalizer (zpowers z : Set G)) ≡
      Nat.card {p : G ⧸ normalizer (zpowers z : Set G) // cz z q • p = p} [MOD 3] := by
    rw [← fixcard]; exact h3.card_modEq_card_fixedPoints _
  rw [h56] at h4
  let actx : MulAction (zpowers x') {p : G ⧸ normalizer (zpowers z : Set G) // cz z q • p = p} :=
    { smul := fun g p => ⟨(g : G) • p.1, by
        have hcg : Commute (cz z q) (g : G) := by
          obtain ⟨_, k, rfl⟩ := g; exact hc.zpow_right k
        rw [smul_smul, hcg.eq, ← smul_smul, p.2]⟩
      one_smul := fun p => Subtype.ext (one_smul G p.1)
      mul_smul := fun a b p => Subtype.ext (mul_smul (a : G) (b : G) p.1) }
  have hpg : IsPGroup 5 (zpowers x') :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx', pow_one])
  have h6 := hpg.card_modEq_card_fixedPoints
    {p : G ⧸ normalizer (zpowers z : Set G) // cz z q • p = p}
  have hzq : cz z q • q = q := (fix_com z hz _ (cz_three z hz q) q).mpr (Commute.refl _)
  have hxq : x' • q = q := by
    rw [fix_mem, hxd]
    have h7 : q.out⁻¹ * (q.out * x * q.out⁻¹) * q.out = x := by group
    rw [h7]; exact norm_of_comm x z h.2.2.2.1
  have huniq : ∀ p, x' • p = p → p = q := by
    intro p hp
    have h7 := (fix_mem _ x' p).mp hp
    have h8 : Commute (p.out⁻¹ * x' * p.out) z := by
      have h9 : (p.out⁻¹ * x' * p.out) ^ 5 = 1 := by
        have := conj_pow (i := 5) (a := p.out⁻¹) (b := x')
        rw [inv_inv] at this
        rw [this, ← hx', pow_orderOf_eq_one]; group
      rcases fix_or_inv z _ hz ((Subgroup.mem_normalizer_iff.mp h7 z).mp
        (Subgroup.mem_zpowers z)) with h1 | h1
      · exact h1
      · obtain ⟨u, hu⟩ : ∃ u, u = p.out⁻¹ * x' * p.out := ⟨_, rfl⟩
        rw [← hu] at h1 h9 ⊢
        have h2 : SemiconjBy u z z⁻¹ := by change u * z = z⁻¹ * u; rw [← h1]; group
        have h2' : SemiconjBy u z⁻¹ z := by have := h2.inv_right; rwa [inv_inv] at this
        have h5 : Commute (u * u) z := h2'.mul_left h2
        have h6 : u = (u * u) ^ 3 := by
          calc u = u ^ 5 * u := by rw [h9, one_mul]
            _ = (u * u) ^ 3 := by rw [← pow_two, ← pow_mul, ← pow_succ]
        rw [h6]; exact h5.pow_left 3
    have h9 := com_conj p.out _ _ h8
    have h10 : p.out * (p.out⁻¹ * x' * p.out) * p.out⁻¹ = x' := by group
    rw [h10] at h9
    exact cz_eq z p q (comm5 hG h30 x' (cz z q) (cz z p) hx' hy (cz_three z hz p) hc.symm h9)
  have h7 : Nat.card (fixedPoints (zpowers x')
      {p : G ⧸ normalizer (zpowers z : Set G) // cz z q • p = p}) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨⟨⟨q, hzq⟩, ?_⟩⟩⟩
    · apply Subtype.ext; apply Subtype.ext
      have ha := congrArg Subtype.val (a.2 ⟨x', Subgroup.mem_zpowers x'⟩)
      have hb := congrArg Subtype.val (b.2 ⟨x', Subgroup.mem_zpowers x'⟩)
      exact (huniq _ ha).trans (huniq _ hb).symm
    · rintro ⟨_, k, rfl⟩
      exact Subtype.ext (Subgroup.zpow_mem (stabilizer G q) hxq k)
  rw [h7] at h6
  unfold Nat.ModEq at h4 h6
  omega

theorem pcard (hG : Nat.card G = 20160) (Q : Subgroup G) (hQ : IsPGroup 3 Q) :
    Nat.card Q ∣ 9 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hQ
  have h1 : 3 ^ n ∣ 20160 := by rw [← hn, ← hG]; exact Q.card_subgroup_dvd_card
  have h2 : n ≤ 2 := by
    by_contra! h
    have := (Nat.pow_dvd_pow 3 (show 3 ≤ n from h)).trans h1
    norm_num at this
  rw [hn]; exact Nat.pow_dvd_pow 3 h2

/-- Three different conjugates of `⟨z⟩` do not commute pairwise. -/
theorem no_tri (hG : Nat.card G = 20160)
    (h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30) (x z w : G)
    (h : Tri x z w) (q1 q2 q3 : G ⧸ normalizer (zpowers z : Set G)) (h12 : q1 ≠ q2)
    (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) (c12 : Commute (cz z q1) (cz z q2))
    (c13 : Commute (cz z q1) (cz z q3)) (c23 : Commute (cz z q2) (cz z q3)) : False := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hz := h.2.1
  have h56 := fifty_six hG h30 x z w h
  have hp : ∀ q, IsPGroup 3 (zpowers (cz z q)) := fun q =>
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, cz_ord z hz q, pow_one])
  let R : Subgroup G := zpowers (cz z q1) ⊔ zpowers (cz z q2)
  have hR : IsPGroup 3 R := IsPGroup.to_sup_of_normal_left' (hp q1) (hp q2)
    (by rw [Subgroup.zpowers_le]; exact norm_of_comm _ _ c12.symm)
  have m1 : cz z q1 ∈ R := (le_sup_left : _ ≤ R) (Subgroup.mem_zpowers _)
  have m2 : cz z q2 ∈ R := (le_sup_right : _ ≤ R) (Subgroup.mem_zpowers _)
  have hR9 : Nat.card R = 9 := Nat.dvd_antisymm (pcard hG R hR)
    (sq_dvd (by norm_num) _ _ (cz_ord z hz q1) (cz_ord z hz q2) c12
      (fun h => h12 (cz_eq z _ _ h)) R m1 m2)
  have hfixR : ∀ p, (∀ r : R, r • p = p) ↔ Commute (cz z q1) (cz z p) ∧ Commute (cz z q2) (cz z p) := by
    intro p
    rw [← fix_com z hz _ (cz_three z hz q1), ← fix_com z hz _ (cz_three z hz q2)]
    constructor
    · intro h; exact ⟨h ⟨_, m1⟩, h ⟨_, m2⟩⟩
    · rintro ⟨h1, h2⟩ r
      have h3 : R ≤ stabilizer G p := by
        apply sup_le <;> rw [Subgroup.zpowers_le]
        · exact h1
        · exact h2
      exact h3 r.2
  let F := fixedPoints R (G ⧸ normalizer (zpowers z : Set G))
  have hmod : Nat.card (G ⧸ normalizer (zpowers z : Set G)) ≡ Nat.card F [MOD 3] :=
    hR.card_modEq_card_fixedPoints _
  have hlow : 3 ≤ Nat.card F := by
    let f : Fin 3 → F := ![⟨q1, (hfixR q1).mpr ⟨Commute.refl _, c12.symm⟩⟩,
      ⟨q2, (hfixR q2).mpr ⟨c12, Commute.refl _⟩⟩, ⟨q3, (hfixR q3).mpr ⟨c13, c23⟩⟩]
    have hf : Function.Injective f := by
      intro i j hij
      have := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [f] at this; tauto)
    have := Nat.card_le_card_of_injective f hf
    simpa using this
  have hin : ∀ p : F, cz z p.1 ∈ R := by
    intro p
    obtain ⟨h1, h2⟩ := (hfixR p.1).mp p.2
    have h3 : R ≤ centralizer {cz z p.1} := by
      apply sup_le <;> rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff]
      · exact h1
      · exact h2
    have h4 : IsPGroup 3 (R ⊔ zpowers (cz z p.1) : Subgroup G) :=
      IsPGroup.to_sup_of_normal_left' hR (hp p.1) (by
        rw [Subgroup.zpowers_le]
        apply mem_norm
        intro d hd
        have h5 : d * cz z p.1 = cz z p.1 * d := Subgroup.mem_centralizer_singleton_iff.mp (h3 hd)
        rw [← h5, mul_inv_cancel_right]; exact hd)
    have h5 := Subgroup.eq_of_le_of_card_ge (le_sup_left : R ≤ R ⊔ zpowers (cz z p.1)) (by
      rw [hR9]; exact Nat.le_of_dvd (by norm_num) (pcard hG _ h4))
    rw [h5]
    exact (le_sup_right : _ ≤ R ⊔ zpowers (cz z p.1)) (Subgroup.mem_zpowers _)
  have hne1 : ∀ p, cz z p ≠ 1 := fun p h => by
    have := cz_ord z hz p; rw [h, orderOf_one] at this; omega
  have hinv : ∀ p, cz z p ≠ (cz z p)⁻¹ := fun p h => by
    have h9 : cz z p ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [h]; exact mul_inv_cancel _
    have := orderOf_dvd_of_pow_eq_one h9
    rw [cz_ord z hz p] at this; omega
  let f : Option (F × Bool) → R := fun o => o.elim 1 (fun a =>
    if a.2 then ⟨cz z a.1.1, hin a.1⟩ else ⟨cz z a.1.1, hin a.1⟩⁻¹)
  have hf : Function.Injective f := by
    rintro (_ | ⟨p, b⟩) (_ | ⟨p', b'⟩) hij
    · rfl
    · exfalso
      have h1 := congrArg Subtype.val hij
      cases b' <;> simp [f] at h1 <;> exact hne1 _ (by first | exact h1 | exact h1.symm)
    · exfalso
      have h1 := congrArg Subtype.val hij
      cases b <;> simp [f] at h1 <;> exact hne1 _ (by first | exact h1 | exact h1.symm)
    · have h1 := congrArg Subtype.val hij
      have key : cz z p.1 ∈ zpowers (cz z p'.1) := by
        cases b <;> cases b' <;> simp [f] at h1
        · rw [h1]; exact Subgroup.mem_zpowers _
        · rw [← h1]; exact inv_mem_iff.mp (Subgroup.mem_zpowers _)
        · rw [h1]; exact inv_mem (Subgroup.mem_zpowers _)
        · rw [h1]; exact Subgroup.mem_zpowers _
      have h2 : p = p' := Subtype.ext (cz_eq z _ _ key)
      subst h2
      cases b <;> cases b' <;> simp [f] at h1
      · rfl
      · exact absurd h1.symm (hinv _)
      · exact absurd h1 (hinv _)
      · rfl
  have hup := Nat.card_le_card_of_injective f hf
  rw [Finite.card_option, Nat.card_prod, hR9, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool] at hup
  rw [h56] at hmod
  unfold Nat.ModEq at hmod
  omega

theorem cz_smul (z : G) (hz : orderOf z = 3) (g : G) (p : G ⧸ normalizer (zpowers z : Set G)) :
    cz z (g • p) = g * cz z p * g⁻¹ ∨ cz z (g • p) = (g * cz z p * g⁻¹)⁻¹ := by
  have h1 : ((g * p.out : G) : G ⧸ normalizer (zpowers z : Set G)) = (((g • p).out : G) : _) := by
    rw [QuotientGroup.out_eq']
    have : g • ((p.out : G) : G ⧸ normalizer (zpowers z : Set G)) = g • p := by
      rw [QuotientGroup.out_eq']
    exact this
  have h2 := QuotientGroup.eq.mp h1
  obtain ⟨b, hb⟩ : ∃ b, b = (g • p).out := ⟨_, rfl⟩
  have h4 : cz z (g • p) = (g * p.out) * (((g * p.out)⁻¹ * b) * z * ((g * p.out)⁻¹ * b)⁻¹) *
      (g * p.out)⁻¹ := by unfold cz; rw [← hb]; group
  rw [← hb] at h2
  rcases fix_or_inv z _ hz ((Subgroup.mem_normalizer_iff.mp h2 z).mp
    (Subgroup.mem_zpowers z)) with h3 | h3
  · left; rw [h4, mul_inv_eq_of_eq_mul h3]; unfold cz; group
  · right; rw [h4, h3]; unfold cz; group

/-- The involution attached to one conjugate commutes with every neighbour. -/
theorem inv_comm (hG : Nat.card G = 20160)
    (h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30) (x z w : G)
    (h : Tri x z w) (q p : G ⧸ normalizer (zpowers z : Set G)) (hqp : q ≠ p)
    (hc : Commute (cz z q) (cz z p)) : Commute (q.out * w * q.out⁻¹) (cz z p) := by
  have hz := h.2.1
  have hT := tri_conj x z w q.out h
  obtain ⟨v, hv⟩ : ∃ v, v = q.out * w * q.out⁻¹ := ⟨_, rfl⟩
  have hT' : Tri (q.out * x * q.out⁻¹) (cz z q) v := by rw [hv]; exact hT
  rw [← hv]
  obtain ⟨i, hi⟩ := decomp hG h30 _ _ _ (cz z p) hT' hc.symm
  have hvy := hT'.2.2.2.2.2
  obtain ⟨t, ht⟩ : ∃ t, t = v * cz z p * v⁻¹ := ⟨_, rfl⟩
  have hyi : v * (cz z q ^ i)⁻¹ * v⁻¹ = cz z q ^ i := by
    have h1 : v * (cz z q ^ i)⁻¹ * v⁻¹ = ((v * cz z q * v⁻¹) ^ i)⁻¹ := by
      rw [conj_pow]; group
    rw [h1, hvy, inv_pow, inv_inv]
  have ht2 : t = cz z q ^ i * (cz z q ^ i * cz z p) := by
    calc t = (v * (cz z q ^ i)⁻¹ * v⁻¹) * (v * (cz z q ^ i * cz z p) * v⁻¹) := by rw [ht]; group
      _ = _ := by rw [hyi, hi.symm.eq, mul_inv_cancel_right]
  have hci : Commute (cz z q ^ i) (cz z p) := hc.pow_left i
  have hts : Commute (cz z p) t := by
    rw [ht2]
    exact (hci.symm).mul_right ((hci.symm).mul_right (Commute.refl _))
  have hyt : Commute (cz z q) t := by
    rw [ht2]
    exact ((Commute.refl _).pow_right i).mul_right (((Commute.refl _).pow_right i).mul_right hc)
  have hs3 := cz_three z hz p
  by_contra hne
  rcases eq_or_ne p (v • p) with hp | hp
  · rcases cz_smul z hz v p with h1 | h1
    · rw [← hp, ← ht] at h1
      apply hne
      rw [ht] at h1
      exact (mul_inv_eq_iff_eq_mul.mp h1.symm)
    · rw [← hp, ← ht, ht2] at h1
      apply hqp
      have h2 : cz z q ^ i * cz z q ^ i = cz z p := by
        have h3 : cz z q ^ i * (cz z q ^ i * cz z p) = (cz z p)⁻¹ := by
          nth_rewrite 2 [h1]; rw [inv_inv]
        have h4 : cz z q ^ i * cz z q ^ i = (cz z p)⁻¹ * (cz z p)⁻¹ :=
          eq_mul_inv_of_mul_eq (by rw [mul_assoc]; exact h3)
        rw [h4]
        calc (cz z p)⁻¹ * (cz z p)⁻¹ = (cz z p ^ 3)⁻¹ * cz z p := by
              simp only [pow_succ, pow_zero, one_mul]; group
          _ = cz z p := by rw [hs3, inv_one, one_mul]
      have h5 : cz z p ∈ zpowers (cz z q) := by
        rw [← h2]
        exact mul_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) i)
          (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) i)
      exact (cz_eq z _ _ h5).symm
  · rcases eq_or_ne q (v • p) with hq | hq
    · have h1 : t ∈ zpowers (cz z q) := by
        rcases cz_smul z hz v p with h2 | h2
        · rw [← hq, ← ht] at h2; rw [← h2]; exact Subgroup.mem_zpowers _
        · rw [← hq, ← ht] at h2
          have : t = (cz z q)⁻¹ := by rw [h2, inv_inv]
          rw [this]; exact inv_mem (Subgroup.mem_zpowers _)
      have hyz : cz z q ^ i ∈ zpowers (cz z q) := Subgroup.pow_mem _ (Subgroup.mem_zpowers _) i
      rw [ht2] at h1
      have h5 := (Subgroup.mul_mem_cancel_left _ hyz).mp ((Subgroup.mul_mem_cancel_left _ hyz).mp h1)
      exact hqp (cz_eq z _ _ h5).symm
    · have h1 : ∀ u, Commute u t → Commute u (cz z (v • p)) := by
        intro u hu
        rcases cz_smul z hz v p with h2 | h2
        · rw [h2, ← ht]; exact hu
        · rw [h2, ← ht]; exact hu.inv_right
      exact no_tri hG h30 x z w h q p (v • p) hqp hq hp hc (h1 _ hyt) (h1 _ hts)

/-- Two different neighbours of one conjugate have no second common neighbour. -/
theorem no_square (hG : Nat.card G = 20160)
    (h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30) (x z w : G)
    (h : Tri x z w) (a b b' s : G ⧸ normalizer (zpowers z : Set G)) (hab : a ≠ b) (hab' : a ≠ b')
    (hbb : b ≠ b') (hsa : s ≠ a) (hsb : s ≠ b) (hsb' : s ≠ b')
    (cab : Commute (cz z a) (cz z b)) (cab' : Commute (cz z a) (cz z b'))
    (csb : Commute (cz z s) (cz z b)) (csb' : Commute (cz z s) (cz z b')) : False := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hz := h.2.1
  have cas : ¬ Commute (cz z a) (cz z s) := fun hc =>
    no_tri hG h30 x z w h a b s hab hsa.symm hsb.symm cab hc csb.symm
  have cbb : ¬ Commute (cz z b') (cz z b) := fun hc =>
    no_tri hG h30 x z w h a b b' hab hab' hbb cab cab' hc.symm
  have hTa := tri_conj x z w a.out h
  have hTb := tri_conj x z w b.out h
  have ca := inv_comm hG h30 x z w h b a hab.symm cab.symm
  have cs := inv_comm hG h30 x z w h b s hsb.symm csb.symm
  obtain ⟨v, hv⟩ : ∃ v, v = b.out * w * b.out⁻¹ := ⟨_, rfl⟩
  have hTb' : Tri (b.out * x * b.out⁻¹) (cz z b) v := by rw [hv]; exact hTb
  rw [← hv] at ca cs
  let M : Subgroup G := centralizer {cz z a} ⊓ centralizer {cz z s}
  have memM : ∀ u, Commute u (cz z a) → Commute u (cz z s) → u ∈ M := fun u h1 h2 =>
    ⟨Subgroup.mem_centralizer_singleton_iff.mpr h1.eq,
      Subgroup.mem_centralizer_singleton_iff.mpr h2.eq⟩
  have Mc : ∀ u ∈ M, Commute u (cz z a) ∧ Commute u (cz z s) := fun u hu =>
    ⟨Subgroup.mem_centralizer_singleton_iff.mp hu.1, Subgroup.mem_centralizer_singleton_iff.mp hu.2⟩
  have hbM : cz z b ∈ M := memM _ cab.symm csb.symm
  have hbM' : cz z b' ∈ M := memM _ cab'.symm csb'.symm
  have hvM : v ∈ M := memM _ ca cs
  have h5 : ¬ 5 ∣ Nat.card M := by
    intro hd
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := M) 5 hd
    obtain ⟨h1, h2⟩ := Mc u u.2
    have h3 := comm5 hG h30 u (cz z a) (cz z s) (by rw [Subgroup.orderOf_coe]; exact hu)
      (cz_ord z hz a) (cz_three z hz s) h1 h2
    obtain ⟨k, hk⟩ := h3
    apply cas
    rw [← hk]; exact (Commute.refl _).zpow_right k
  have six : ∀ S : Subgroup G, cz z b ∈ S → v ∈ S → 6 ∣ Nat.card S := by
    intro S h1 h2
    have h3 : 3 ∣ Nat.card S := by
      rw [← cz_ord z hz b]; exact Subgroup.orderOf_dvd_natCard S h1
    have h4 : 2 ∣ Nat.card S := by
      rw [← hTb'.2.2.1]; exact Subgroup.orderOf_dvd_natCard S h2
    omega
  have h6 := six M hbM hvM
  let D : Subgroup G := centralizer {cz z a}
  have hxa := hTa.2.2.2.1
  have hD5 : 5 ∣ Nat.card D := by
    rw [← hTa.1]
    exact Subgroup.orderOf_dvd_natCard D (Subgroup.mem_centralizer_singleton_iff.mpr hxa.eq)
  have hDN : D ≤ normalizer (zpowers (cz z a) : Set G) := fun u hu =>
    norm_of_comm u _ (Subgroup.mem_centralizer_singleton_iff.mp hu)
  have h360 := (five_norm hG h30 _ (cz z a) hTa.1 (cz_ord z hz a) hxa).2
  have hD1 : Nat.card D ∣ 360 := h360 ▸ Subgroup.card_dvd_of_le hDN
  have hD2 : Nat.card D ≠ 360 := by
    intro hD
    have h1 := Subgroup.eq_of_le_of_card_ge hDN (by rw [h360, hD])
    have hi : a.out * w * a.out⁻¹ * cz z a * (a.out * w * a.out⁻¹)⁻¹ = (cz z a)⁻¹ := hTa.2.2.2.2.2
    have h2 : a.out * w * a.out⁻¹ ∈ normalizer (zpowers (cz z a) : Set G) := by
      apply mem_norm
      rintro _ ⟨k, rfl⟩
      change _ * cz z a ^ k * _ ∈ _
      rw [← conj_zpow, hi]
      exact Subgroup.zpow_mem _ (inv_mem (Subgroup.mem_zpowers _)) k
    rw [← h1] at h2
    have h3 : a.out * w * a.out⁻¹ * cz z a = cz z a * (a.out * w * a.out⁻¹) :=
      Subgroup.mem_centralizer_singleton_iff.mp h2
    rw [h3, mul_inv_cancel_right] at hi
    have h9 : cz z a ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [hi]; exact mul_inv_cancel _
    have := orderOf_dvd_of_pow_eq_one h9
    rw [cz_ord z hz a] at this; omega
  have hMD : Nat.card M * 3 ∣ Nat.card D := by
    have hcomm : ∀ (m : M) (n : zpowers (cz z a)), Commute (M.subtype m)
        ((zpowers (cz z a)).subtype n) := by
      rintro ⟨m, hm⟩ ⟨_, j, rfl⟩
      exact (Mc m hm).1.zpow_right j
    let f : M × zpowers (cz z a) →* G := MonoidHom.noncommCoprod _ _ hcomm
    have hf : Function.Injective f := by
      rw [injective_iff_map_eq_one]
      rintro ⟨m, n⟩ h
      have h1 : (m : G) * n = 1 := h
      have h2 : (n : G) = (m : G)⁻¹ := eq_inv_of_mul_eq_one_right h1
      have hn : (n : G) = 1 := by
        by_contra hne
        have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
        have h3 : Nat.card (zpowers (cz z a)) = 3 := by rw [Nat.card_zpowers, cz_ord z hz a]
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_prime_card h3
          (g := n) (g' := ⟨cz z a, Subgroup.mem_zpowers _⟩) (fun h => hne (congrArg Subtype.val h)))
        have h4 : (n : G) ^ k = cz z a := congrArg Subtype.val hk
        apply cas
        rw [← h4, h2]
        exact ((Mc m m.2).2.inv_left).zpow_left k
      have hm : (m : G) = 1 := by rw [hn, mul_one] at h1; exact h1
      exact Prod.ext (Subtype.ext hm) (Subtype.ext hn)
    have hfA : ∀ q, f q ∈ D := by
      rintro ⟨m, n⟩
      exact mul_mem m.2.1 ((Subgroup.zpowers_le.mpr
        (Subgroup.mem_centralizer_singleton_iff.mpr rfl : cz z a ∈ D)) n.2)
    have h1 := Subgroup.card_dvd_of_injective (f.codRestrict D hfA)
      (fun a b h => hf (congrArg Subtype.val h))
    rwa [Nat.card_prod, Nat.card_zpowers, cz_ord z hz a] at h1
  have hM12 : Nat.card M = 6 ∨ Nat.card M = 12 := by
    obtain ⟨m, hm⟩ := h6
    obtain ⟨d, hd⟩ := hMD
    obtain ⟨e, he⟩ := hD1
    rw [hm] at h5 hd
    generalize Nat.card D = D' at *
    have h1 : m * (d * e) = 20 := by
      rw [hd] at he
      have : 6 * m * 3 * d * e = 18 * (m * (d * e)) := by ring
      omega
    have h2 : m ∣ 20 := ⟨_, h1.symm⟩
    have h3 : m ≤ 20 := Nat.le_of_dvd (by norm_num) h2
    rw [hm]
    interval_cases m <;> try omega
    exfalso
    have h4 : d ∣ 5 := ⟨e, by omega⟩
    rcases (Nat.dvd_prime (by norm_num)).mp h4 with h6 | h6 <;> subst h6 <;> omega
  let S : Subgroup G := normalizer (zpowers (cz z b) : Set G) ⊓ M
  have hvS : v ∈ S := ⟨by
    apply mem_norm
    rintro _ ⟨k, rfl⟩
    change v * cz z b ^ k * v⁻¹ ∈ _
    rw [← conj_zpow, hTb'.2.2.2.2.2]
    exact Subgroup.zpow_mem _ (inv_mem (Subgroup.mem_zpowers _)) k, hvM⟩
  have hS6 := six S ⟨Subgroup.le_normalizer (Subgroup.mem_zpowers _), hbM⟩ hvS
  have hSc : Nat.card (S.subgroupOf M) = Nat.card S :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : S ≤ M)).toEquiv
  have hidx := (S.subgroupOf M).card_mul_index
  rw [hSc] at hidx
  have hi12 : (S.subgroupOf M).index = 1 ∨ (S.subgroupOf M).index = 2 := by
    obtain ⟨m, hm⟩ := hS6
    rw [hm] at hidx
    generalize (S.subgroupOf M).index = i at *
    have h1 : 6 * m * i = 6 * (m * i) := by ring
    rw [h1] at hidx
    have h2 : i ∣ 2 := by
      rcases hM12 with h3 | h3 <;> rw [h3] at hidx
      · exact ⟨2 * m, by have : i * (2 * m) = 2 * (m * i) := by ring
                         omega⟩
      · exact ⟨m, by rw [mul_comm]; omega⟩
    exact (Nat.dvd_prime Nat.prime_two).mp h2
  have hfin : (⟨cz z b', hbM'⟩ : M) ∈ S.subgroupOf M := by
    rcases hi12 with h1 | h1
    · rw [Subgroup.index_eq_one.mp h1]; exact Subgroup.mem_top _
    · obtain ⟨u, hu⟩ : ∃ u : M, u = ⟨cz z b', hbM'⟩ := ⟨_, rfl⟩
      rw [← hu]
      have h2 := Subgroup.mul_self_mem_of_index_two h1 u
      have h3 : u ^ 3 = 1 := by rw [hu]; exact Subtype.ext (cz_three z hz b')
      have h4 : u = (u * u) * (u * u) := by
        calc u = u ^ 3 * u := by rw [h3, one_mul]
          _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [h4]; exact mul_mem h2 h2
  have h7 : cz z b' ∈ S := Subgroup.mem_subgroupOf.mp hfin
  exact cbb (comm3 _ _ (cz_ord z hz b) (cz_three z hz b') h7.1)

theorem case_two (hG : Nat.card G = 20160) (x z w : G) (hx : orderOf x = 5) (hz : orderOf z = 3)
    (hw : orderOf w = 2) (hxz : x * z = z * x) (hwx : w * x = x * w)
    (hc : Nat.card (centralizer {x}) = 30) (hwz : w * z * w⁻¹ = z⁻¹) : False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30 := fun x' hx' =>
    (cent_card hG x x' hx hx').trans hc
  have h : Tri x z w := ⟨hx, hz, hw, hxz, hwx, hwz⟩
  have h56 := fifty_six hG h30 x z w h
  have hel := eleven hG h30 x z w h
  have hYf := Fintype.ofFinite (G ⧸ normalizer (zpowers z : Set G))
  let A : G ⧸ normalizer (zpowers z : Set G) → Finset (G ⧸ normalizer (zpowers z : Set G)) :=
    fun q => (Finset.univ.filter (fun p => cz z q • p = p)).erase q
  have hA : ∀ q, 10 ≤ (A q).card := by
    intro q
    have h1 := hel q
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    have h2 := Finset.pred_card_le_card_erase (s := Finset.univ.filter (fun p => cz z q • p = p))
      (a := q)
    change 10 ≤ ((Finset.univ.filter (fun p => cz z q • p = p)).erase q).card
    omega
  have memA : ∀ q p, p ∈ A q → p ≠ q ∧ Commute (cz z q) (cz z p) := by
    intro q p hp
    have h1 := Finset.mem_erase.mp hp
    exact ⟨h1.1, (fix_com z hz _ (cz_three z hz q) p).mp (Finset.mem_filter.mp h1.2).2⟩
  let a : G ⧸ normalizer (zpowers z : Set G) := ((1 : G) : _)
  have hdis : ∀ b ∈ A a, ∀ b' ∈ A a, b ≠ b' → Disjoint ((A b).erase a) ((A b').erase a) := by
    intro b hb b' hb' hbb
    rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨h1, h2⟩ := memA a b hb
    obtain ⟨h3, h4⟩ := memA a b' hb'
    have h5 := Finset.mem_erase.mp hs
    have h6 := Finset.mem_erase.mp hs'
    obtain ⟨h7, h8⟩ := memA b s h5.2
    obtain ⟨h9, h10⟩ := memA b' s h6.2
    exact no_square hG h30 x z w h a b b' s h1.symm h3.symm hbb h5.1 h7 h9 h2 h4 h8.symm h10.symm
  have hcard := Finset.card_biUnion hdis
  have hsum : (A a).card • 9 ≤ ∑ b ∈ A a, ((A b).erase a).card := by
    apply Finset.card_nsmul_le_sum
    intro b _
    have h1 := hA b
    have h2 := Finset.pred_card_le_card_erase (s := A b) (a := a)
    omega
  have hle : ((A a).biUnion fun b => (A b).erase a).card ≤ 56 := by
    rw [← h56, Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
  rw [smul_eq_mul] at hsum
  have h1 := hA a
  omega

end Main

end OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1_H2

theorem result : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1.H2 := by
  intro S _ _ _ hG x z w hx hz hw hxz hwx hc h360 hle hwz
  exact OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1_H2.case_two hG x z w hx hz hw hxz hwx hc hwz

end Child1

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1.H3 :=
  OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1.main Child0.result Child1.result
