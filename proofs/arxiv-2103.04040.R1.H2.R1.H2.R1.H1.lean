import OMAReductions.R_arxiv_2103_04040_R1_H2_R1_H2_R1

namespace Arxiv2103Solv

open Subgroup
open scoped Classical

variable {G : Type} [Group G] [Finite G]

lemma card_lt {H K : Subgroup G} (h : H < K) : Nat.card H < Nat.card K :=
  lt_of_le_of_ne (card_le_of_le h.le) fun e => h.ne (eq_of_le_of_card_ge h.le e.ge)

omit [Finite G] in
lemma rel_eq (F K : Subgroup G) [F.Normal] :
    F.relIndex K = Nat.card (K.map (QuotientGroup.mk' F)) := by
  rw [← relIndex_ker, QuotientGroup.ker_mk']

lemma compl_normal {p : ℕ} (hp : p.Prime)
    (M : Subgroup G) [M.Normal] (K_M : Subgroup M) [K_M.Normal]
    (hKcard : ¬ p ∣ Nat.card K_M) (r : ℕ) (hKidx : K_M.index = p ^ r) :
    (K_M.map M.subtype).Normal := by
  have hchar : ∀ m : M, m ∈ K_M ↔ m ^ Nat.card K_M = 1 := by
    intro m
    constructor
    · intro hm
      have := Fintype.ofFinite K_M
      have hpow : (⟨m, hm⟩ : K_M) ^ Nat.card K_M = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      exact congrArg Subtype.val hpow
    · intro hpow
      let q : M ⧸ K_M := QuotientGroup.mk' K_M m
      have hq1 : q ^ Nat.card K_M = 1 := by
        rw [← map_pow, hpow, map_one]
      have hq2 : q ^ (p ^ r) = 1 := by
        have := Fintype.ofFinite (M ⧸ K_M)
        have hqcard : Nat.card (M ⧸ K_M) = p ^ r := hKidx
        rw [← hqcard, Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      have hcop : Nat.Coprime (p ^ r) (Nat.card K_M) :=
        (hp.coprime_iff_not_dvd.mpr hKcard).pow_left r
      have hord1 : orderOf q ∣ p ^ r := orderOf_dvd_of_pow_eq_one hq2
      have hord2 : orderOf q ∣ Nat.card K_M := orderOf_dvd_of_pow_eq_one hq1
      have hord : orderOf q = 1 := Nat.eq_one_of_dvd_coprimes hcop hord1 hord2
      have hqone : q = 1 := orderOf_eq_one_iff.mp hord
      exact (QuotientGroup.eq_one_iff m).mp hqone
  refine ⟨fun x hx h => ?_⟩
  rcases hx with ⟨m, hmK, rfl⟩
  have hmM : h * m.1 * h⁻¹ ∈ M := Subgroup.Normal.conj_mem ‹M.Normal› m.1 m.2 h
  refine ⟨⟨h * m.1 * h⁻¹, hmM⟩, ?_, rfl⟩
  rw [SetLike.mem_coe, hchar]
  ext
  simp only [Subgroup.coe_pow, OneMemClass.coe_one]
  rw [conj_pow]
  have hm1 : m.1 ^ Nat.card K_M = 1 := congrArg Subtype.val ((hchar m).mp (SetLike.mem_coe.mp hmK))
  rw [hm1, mul_one, mul_inv_cancel]

lemma hh {p : ℕ} [hp : Fact p.Prime] [Group.IsSolvable G] (P : Sylow p G)
    (hN : ∀ N : Subgroup G, N.Normal → ¬ p ∣ Nat.card N → N = ⊥) :
    centralizer ((P : Subgroup G).normalCore : Set G) ≤ (P : Subgroup G).normalCore := by
  set F := (P : Subgroup G).normalCore with hF
  have hFp : IsPGroup p F := P.isPGroup'.to_le (normalCore_le _)
  have hmax : ∀ N : Subgroup G, N.Normal → IsPGroup p N → N ≤ F := by
    intro N hNn hNp
    exact normal_le_normalCore.mpr (hNp.le_sylow_of_normal P)
  suffices ∀ n, ∀ M : Subgroup G, Nat.card M = n → M.Normal →
      M ≤ centralizer (F : Set G) → M ≤ F from this _ _ rfl inferInstance le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M hn hMn hMC
  subst hn
  by_contra hMF
  have hM0 : M ≠ ⊥ := fun h => hMF (h ▸ bot_le)
  have hDlt := Group.IsSolvable.commutator_lt_of_ne_bot hM0
  have hD : ⁅M, M⁆ ≤ F := ih _ (card_lt hDlt) _ rfl inferInstance (hDlt.le.trans hMC)
  let π := QuotientGroup.mk' F
  let R := M.map π
  have hRc : IsMulCommutative R := by
    rw [← commutator_self_eq_bot_iff]
    change ⁅M.map π, M.map π⁆ = ⊥
    rw [← map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hD
  have hR0 : R ≠ ⊥ := by
    intro h; apply hMF
    change M.map π = ⊥ at h
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (n := Nat.card R) (fun h => hR0 (eq_bot_of_card_eq R h))
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨S⟩ : Nonempty (Sylow q R) := inferInstance
  have : (S : Subgroup R).Characteristic := S.characteristic_of_normal inferInstance
  let T := (S : Subgroup R).map R.subtype
  have hTn : T.Normal := inferInstance
  let E := M ⊓ T.comap π
  have hEn : E.Normal := inferInstance
  have hTq : IsPGroup q T := S.isPGroup'.map _
  have hET : E.map π = T := by
    apply le_antisymm
    · rw [map_le_iff_le_comap]; exact inf_le_right
    · intro t ht
      obtain ⟨m, hm, rfl⟩ := (map_subtype_le _ ht : t ∈ R)
      exact ⟨m, ⟨hm, ht⟩, rfl⟩
  have hEF : ¬ E ≤ F := by
    intro h
    have h1 : E.map π = ⊥ := by rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']; exact h
    rw [hET] at h1
    have h2 := S.ne_bot_of_dvd_card hqd
    exact h2 ((map_eq_bot_iff_of_injective _ R.subtype_injective).mp h1)
  have hEi : F.relIndex E = Nat.card T := by rw [rel_eq, hET]
  by_cases hqp : q = p
  · subst hqp
    apply hEF (hmax E hEn ?_)
    have hk : IsPGroup q π.ker := by rw [QuotientGroup.ker_mk']; exact hFp
    exact (hTq.comap_of_ker_isPGroup π hk).to_inf_right
  · let Z : Subgroup E := F.subgroupOf E
    have hZp : IsPGroup p Z := hFp.comap_subtype
    have hZi : ¬ p ∣ Z.index := by
      change ¬ p ∣ F.relIndex E
      rw [hEi]
      obtain ⟨k, hk⟩ := hTq.exists_card_eq
      rw [hk]
      exact fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp (hp.out.dvd_of_dvd_pow h)).symm
    let Q : Sylow p E := hZp.toSylow hZi
    have : Q.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have : Finite (Sylow p E) := Q.finite_of_finiteIndex
    have hQnc : normalizer (Q : Subgroup E) ≤ centralizer (Q : Set E) := by
      intro x _
      rw [mem_centralizer_iff]
      intro z hz
      have hzF : z.1 ∈ F := hz
      have hxC : x.1 ∈ centralizer (F : Set G) := hMC x.2.1
      ext
      exact mem_centralizer_iff.mp hxC z.1 hzF
    let K : Subgroup E := (MonoidHom.transferSylow Q hQnc).ker
    have : K.Normal := MonoidHom.normal_ker _
    have hKc : ¬ p ∣ Nat.card K := MonoidHom.not_dvd_card_ker_transferSylow Q hQnc
    have hKcompl : K.IsComplement' (Q : Subgroup E) :=
      MonoidHom.ker_transferSylow_isComplement' Q hQnc
    obtain ⟨r, hr⟩ := Q.isPGroup'.exists_card_eq
    have hKi : K.index = p ^ r := by rw [← hKcompl.card_right]; exact hr
    have hKn := compl_normal hp.out E K hKc r hKi
    have hb := hN _ hKn (by rwa [card_map_of_injective E.subtype_injective])
    have hK1 : Nat.card K = 1 := by
      rw [← card_map_of_injective E.subtype_injective, hb, card_bot]
    have hE : Nat.card E = p ^ r := by
      rw [← K.card_mul_index, hK1, hKi, one_mul]
    exact hEF (hmax E hEn (IsPGroup.of_card hE))

lemma gen3 {p : ℕ} [hp : Fact p.Prime] (H : Subgroup G) (hHp : IsPGroup p H)
    (hH : ∀ Δ : Finset G, Δ.card ≤ 2 → closure (Δ : Set G) ≠ H) :
    ∃ k, 3 ≤ k ∧ Nat.card H = p ^ k := by
  obtain ⟨k, hk⟩ := hHp.exists_card_eq
  change Nat.card H = p ^ k at hk
  have h0 : H ≠ ⊥ := by
    intro h
    exact hH ∅ (by simp) (by simpa using h.symm)
  obtain ⟨x, hx, hx1⟩ : ∃ x ∈ H, x ≠ 1 := by
    by_contra h
    push Not at h
    exact h0 ((Subgroup.eq_bot_iff_forall H).mpr h)
  have hA : closure ({x} : Set G) ≤ H := (closure_le H).mpr (by simpa using hx)
  have hAne : closure ({x} : Set G) ≠ H := by simpa using hH {x} (by simp)
  obtain ⟨y, hy, hyA⟩ : ∃ y ∈ H, y ∉ closure ({x} : Set G) := by
    by_contra h
    push Not at h
    exact hAne (le_antisymm hA h)
  have hB : closure ({x, y} : Set G) ≤ H :=
    (closure_le H).mpr (by intro z hz; rcases hz with rfl | rfl <;> assumption)
  have hBne : closure ({x, y} : Set G) ≠ H := by simpa using hH {x, y} (Finset.card_le_two)
  have hAB : closure ({x} : Set G) ≤ closure ({x, y} : Set G) := closure_mono (by simp)
  have hABne : closure ({x} : Set G) ≠ closure ({x, y} : Set G) := by
    intro h
    apply hyA
    rw [h]
    exact subset_closure (by simp)
  have hA0 : (⊥ : Subgroup G) ≠ closure ({x} : Set G) := by
    intro h
    apply hx1
    have : x ∈ closure ({x} : Set G) := subset_closure (by simp)
    rw [← h] at this
    simpa using this
  have grow : ∀ K L : Subgroup G, K ≤ L → K ≠ L → L ≤ H → p * Nat.card K ≤ Nat.card L := by
    intro K L hKL hne hL
    obtain ⟨a, ha⟩ := (hHp.to_le (hKL.trans hL)).exists_card_eq
    obtain ⟨b, hb⟩ := (hHp.to_le hL).exists_card_eq
    have hlt := card_lt (lt_of_le_of_ne hKL hne)
    change Nat.card K = p ^ a at ha
    change Nat.card L = p ^ b at hb
    rw [ha, hb] at hlt ⊢
    have hab : a < b := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hlt
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp.out.pos hab
  have g1 := grow ⊥ _ bot_le hA0 hA
  have g2 := grow _ _ hAB hABne hB
  have g3 := grow _ _ hB hBne le_rfl
  rw [card_bot] at g1
  have m2 : p * p ≤ Nat.card (closure ({x, y} : Set G)) :=
    (Nat.mul_le_mul_left p (by simpa using g1)).trans g2
  have m3 : p * (p * p) ≤ Nat.card H := (Nat.mul_le_mul_left p m2).trans g3
  refine ⟨k, ?_, hk⟩
  by_contra h
  have hle : p ^ k ≤ p ^ 2 := Nat.pow_le_pow_right hp.out.pos (by omega)
  have : 2 * (p * p) ≤ p * (p * p) := Nat.mul_le_mul_right _ hp.out.two_le
  have hpos : 0 < p * p := Nat.mul_pos hp.out.pos hp.out.pos
  rw [hk] at m3
  rw [sq] at hle
  omega


omit [Finite G] in
lemma img_ord {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : q ≠ p)
    (F : Subgroup G) [F.Normal] (hF : IsPGroup p F) {g : G} (hg : orderOf g = q) :
    orderOf (QuotientGroup.mk' F g) = q := by
  apply orderOf_eq_prime
  · rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one]
  · intro h
    have hgF : g ∈ F := (QuotientGroup.eq_one_iff g).mp h
    have h1 : g ≠ 1 := by rintro rfl; rw [orderOf_one] at hg; exact hq.out.one_lt.ne hg
    have := hF.dvd_orderOf (g := ⟨g, hgF⟩) (fun e => h1 (congrArg Subtype.val e))
    rw [Subgroup.orderOf_mk, hg] at this
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp this).symm

lemma zpow_symm {A : Type} [Group A] [Finite A] {q : ℕ} [hq : Fact q.Prime] {a b : A}
    (ha : orderOf a = q) (hb : b ∈ zpowers a) (hb1 : b ≠ 1) : zpowers b = zpowers a := by
  have hle : zpowers b ≤ zpowers a := zpowers_le.mpr hb
  apply eq_of_le_of_card_ge hle
  have hd := card_dvd_of_le hle
  rw [Nat.card_zpowers, Nat.card_zpowers, ha] at hd ⊢
  rcases (Nat.dvd_prime hq.out).mp hd with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) hb1
  · rw [h]

omit [Finite G] in
lemma comm_zpow {x g h : G} (hx : x * g = g * x) (hh : h ∈ zpowers g) : x * h = h * x := by
  have : zpowers g ≤ centralizer ({x} : Set G) := zpowers_le.mpr (by
    rw [mem_centralizer_iff]; intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact hx)
  exact mem_centralizer_iff.mp (this hh) x rfl

omit [Finite G] in
lemma fix_ne {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : q ≠ p)
    (F : Subgroup G) [F.Normal] (hF : IsPGroup p F) (hC : centralizer (F : Set G) ≤ F)
    {g : G} (hg : orderOf g = q) : F ⊓ centralizer ({g} : Set G) ≠ F := by
  intro h
  have hgC : g ∈ centralizer (F : Set G) := by
    rw [mem_centralizer_iff]
    intro x hx
    have : x ∈ F ⊓ centralizer ({g} : Set G) := h.symm ▸ hx
    exact (mem_centralizer_iff.mp this.2 g rfl).symm
  have := img_ord hpq F hF hg
  rw [(QuotientGroup.mk'_apply F g), (QuotientGroup.eq_one_iff g).mpr (hC hgC), orderOf_one] at this
  exact hq.out.one_lt.ne this

lemma cover {A : Type} [Group A] [Finite A] (K : Subgroup A) (hK : K ≠ ⊤) :
    ∃ x : A, ∀ a : A, a⁻¹ * x * a ∉ K := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite (A ⧸ K)
  let Ks : Finset A := (Finset.univ.filter (· ∈ K)).erase 1
  have hKs : Ks.card = Nat.card K - 1 := by
    rw [Finset.card_erase_of_mem (by simp), Nat.card_eq_fintype_card, Fintype.card_subtype]
  let U : Finset A := (Finset.univ : Finset (A ⧸ K)).biUnion
    (fun c => Ks.image (fun k => c.out * k * c.out⁻¹))
  have hU : U.card ≤ K.index * (Nat.card K - 1) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ c : A ⧸ K, (Ks.image (fun k => c.out * k * c.out⁻¹)).card
        ≤ ∑ _c : A ⧸ K, Ks.card := Finset.sum_le_sum fun c _ => Finset.card_image_le
      _ = K.index * (Nat.card K - 1) := by
        rw [Finset.sum_const, smul_eq_mul, hKs, Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl
  have hi : 2 ≤ K.index := by
    have h0 : K.index ≠ 0 := index_ne_zero_of_finite
    have h1 : K.index ≠ 1 := fun h => hK (index_eq_one.mp h)
    omega
  have hA := K.card_mul_index
  have hKp := Nat.card_pos (α := K)
  have hlt : (insert 1 U).card < (Finset.univ : Finset A).card := by
    have := Finset.card_insert_le (1 : A) U
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← hA]
    have e : K.index * (Nat.card K - 1) + K.index = Nat.card K * K.index := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hKp, mul_comm]
    omega
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨x, fun a ha => hx ?_⟩
  rw [Finset.mem_insert] at hx ⊢
  push Not at hx
  refine Or.inr ?_
  let c : A ⧸ K := a
  have hc : a⁻¹ * c.out ∈ K := QuotientGroup.eq.mp (QuotientGroup.out_eq' c).symm
  have hk : c.out⁻¹ * x * c.out ∈ K := by
    have := K.mul_mem (K.mul_mem (K.inv_mem hc) ha) hc
    convert this using 1; group
  refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_image.mpr ⟨c.out⁻¹ * x * c.out, ?_, ?_⟩⟩
  · refine Finset.mem_erase.mpr ⟨?_, by simpa using hk⟩
    intro e
    apply hx.1
    have : x = c.out * (c.out⁻¹ * x * c.out) * c.out⁻¹ := by group
    rw [this, e]; group
  · group

lemma unique_case {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : q ≠ p)
    (F : Subgroup G) [F.Normal] (hF : IsPGroup p F) (hC : centralizer (F : Set G) ≤ F)
    {g : G} (hg : orderOf g = q)
    (hu : ∀ h : G, orderOf h = q → QuotientGroup.mk' F h ∈ zpowers (QuotientGroup.mk' F g)) :
    ∃ x ∈ F, ∀ h : G, orderOf h = q → x * h ≠ h * x := by
  let π := QuotientGroup.mk' F
  let K0 := F ⊓ centralizer ({g} : Set G)
  let K : Subgroup F := K0.subgroupOf F
  have hK : K ≠ ⊤ := by
    intro e
    apply fix_ne hpq F hF hC hg
    exact le_antisymm inf_le_left (fun x hx => by
      have : (⟨x, hx⟩ : F) ∈ K := e ▸ mem_top _
      exact this)
  obtain ⟨x, hx⟩ := cover K hK
  refine ⟨x, x.2, fun h hh hxh => ?_⟩
  let H : Subgroup G := (zpowers (π g)).comap π
  have hgH : g ∈ H := mem_zpowers (π g)
  have hhH : h ∈ H := hu h hh
  have hFH : F ≤ H := fun f hf => by
    change π f ∈ zpowers (π g)
    rw [show π f = 1 from (QuotientGroup.eq_one_iff f).mpr hf]; exact one_mem _
  have hHc : Nat.card H = Nat.card F * q := by
    have h1 := (F.subgroupOf H).card_mul_index
    have h2 : Nat.card (F.subgroupOf H) = Nat.card F :=
      Nat.card_congr (subgroupOfEquivOfLe hFH).toEquiv
    have h3 : (F.subgroupOf H).index = q := by
      change F.relIndex H = q
      rw [rel_eq, map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective F), Nat.card_zpowers]
      exact img_ord hpq F hF hg
    rw [← h1, h2, h3]
  have mkS : ∀ y : H, orderOf y = q → ∃ S : Sylow q H, (S : Subgroup H) = zpowers y := by
    intro y hy
    have hc : Nat.card (zpowers y) = q := by rw [Nat.card_zpowers, hy]
    have hyp : IsPGroup q (zpowers y) := IsPGroup.of_card (n := 1) (by rw [hc, pow_one])
    refine ⟨hyp.toSylow ?_, rfl⟩
    have := (zpowers y).card_mul_index
    rw [hc, hHc, mul_comm (Nat.card F)] at this
    rw [Nat.eq_of_mul_eq_mul_left hq.out.pos this]
    obtain ⟨k, hk⟩ := hF.exists_card_eq
    rw [hk]
    exact fun d => hpq ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp (hq.out.dvd_of_dvd_pow d))
  obtain ⟨S1, hS1⟩ := mkS ⟨g, hgH⟩ (by rw [Subgroup.orderOf_mk, hg])
  obtain ⟨S2, hS2⟩ := mkS ⟨h, hhH⟩ (by rw [Subgroup.orderOf_mk, hh])
  obtain ⟨t, ht⟩ := MulAction.exists_smul_eq H S1 S2
  have hmem : (⟨h, hhH⟩ : H) ∈ ((t • S1 : Sylow q H) : Subgroup H) := by
    rw [ht, hS2]; exact mem_zpowers _
  rw [Sylow.coe_subgroup_smul, hS1, mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨s, hs, hst⟩ := hmem
  have hs' : (s : G) ∈ zpowers g := by
    have := mem_map_of_mem H.subtype hs
    rwa [MonoidHom.map_zpowers] at this
  have hst' : (t : G) * s * (t : G)⁻¹ = h := congrArg Subtype.val hst
  obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.mpr (t.2 : π t ∈ zpowers (π g))
  have hi' : π (g ^ i) = π t := by rw [map_pow]; exact hi
  let f : G := t * (g ^ i)⁻¹
  have hf : f ∈ F := by
    rw [← QuotientGroup.eq_one_iff]
    change π f = 1
    rw [map_mul, map_inv, hi', mul_inv_cancel]
  have hfs : f * s * f⁻¹ = h := by
    rw [← hst']
    have hcs : Commute (g ^ i) (s : G) := by
      obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr hs'
      rw [← hj]; exact (Commute.refl g).pow_pow i j
    calc f * s * f⁻¹ = t * ((g ^ i)⁻¹ * s * g ^ i) * (t : G)⁻¹ := by simp only [f]; group
      _ = t * s * (t : G)⁻¹ := by rw [hcs.inv_left.eq, inv_mul_cancel_right]
  apply hx ⟨f, hf⟩
  change f⁻¹ * x * f ∈ K0
  refine ⟨F.mul_mem (F.mul_mem (F.inv_mem hf) x.2) hf, ?_⟩
  change f⁻¹ * x * f ∈ centralizer ({g} : Set G)
  rw [mem_centralizer_iff]
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  have hys : (f⁻¹ * x * f) * s = s * (f⁻¹ * x * f) := by
    rw [← hfs] at hxh
    calc (f⁻¹ * x * f) * s = f⁻¹ * (x * (f * s * f⁻¹)) * f := by group
      _ = f⁻¹ * ((f * s * f⁻¹) * x) * f := by rw [hxh]
      _ = s * (f⁻¹ * x * f) := by group
  have hso : orderOf (s : G) = q := by
    rw [← hh, ← hfs]
    exact (MulEquiv.orderOf_eq (MulAut.conj f) (s : G)).symm
  have hs1 : (s : G) ≠ 1 := by
    intro e; rw [e, orderOf_one] at hso; exact hq.out.one_lt.ne hso
  have hgs : g ∈ zpowers (s : G) := by rw [zpow_symm hg hs' hs1]; exact mem_zpowers g
  exact (comm_zpow hys hgs).symm


lemma fix_mod {q : ℕ} [hq : Fact q.Prime] (F : Subgroup G) [F.Normal] {g : G}
    (hg : orderOf g = q) :
    Nat.card F ≡ Nat.card (F ⊓ centralizer ({g} : Set G) : Subgroup G) [MOD q] := by
  let φ : zpowers g →* MulAut F := MulAut.conjNormal.comp (zpowers g).subtype
  let _ : MulAction (zpowers g) F := MulAction.compHom F φ
  have hz : IsPGroup q (zpowers g) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
  have h := hz.card_modEq_card_fixedPoints F
  have hiff : ∀ x : F, x ∈ MulAction.fixedPoints (zpowers g) F ↔ (x : G) ∈ centralizer ({g} : Set G) := by
    intro x
    rw [MulAction.mem_fixedPoints, mem_centralizer_iff]
    constructor
    · intro hx y hy
      rw [Set.mem_singleton_iff.mp hy]
      have e : g * x * g⁻¹ = x := congrArg Subtype.val (hx ⟨g, mem_zpowers g⟩)
      exact mul_inv_eq_iff_eq_mul.mp e
    · intro hx t
      apply Subtype.ext
      change (t : G) * x * (t : G)⁻¹ = x
      exact mul_inv_eq_iff_eq_mul.mpr (comm_zpow (hx g rfl).symm t.2).symm
  have e : Nat.card (MulAction.fixedPoints (zpowers g) F) =
      Nat.card (F ⊓ centralizer ({g} : Set G) : Subgroup G) :=
    Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.1.2, (hiff x.1).mp x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, (hiff _).mpr x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rwa [e] at h

lemma eight_comm (F : Subgroup G) (h8 : Nat.card F = 8)
    (hH : ∀ Δ : Finset G, Δ.card ≤ 2 → closure (Δ : Set G) ≠ F) :
    ∀ x ∈ F, ∀ y ∈ F, x * y = y * x := by
  have hsq : ∀ x ∈ F, x * x = 1 := by
    intro x hx
    have hd : orderOf x ∣ 8 := by
      have := orderOf_dvd_natCard (⟨x, hx⟩ : F)
      rwa [Subgroup.orderOf_mk, h8] at this
    by_contra hne
    have h4 : 4 ≤ orderOf x := by
      have : orderOf x ≤ 8 := Nat.le_of_dvd (by norm_num) hd
      interval_cases h : orderOf x
      · exact absurd hd (by decide)
      · exact absurd (by rw [orderOf_eq_one_iff.mp h, one_mul]) hne
      · exact absurd (by rw [← sq, ← h, pow_orderOf_eq_one]) hne
      · exact absurd hd (by decide)
      all_goals omega
    have hA : closure ({x} : Set G) ≤ F := (closure_le F).mpr (by simpa using hx)
    have hAc : Nat.card (closure ({x} : Set G)) = orderOf x := by
      rw [← zpowers_eq_closure, Nat.card_zpowers]
    have hAne : closure ({x} : Set G) ≠ F := by simpa using hH {x} (by simp)
    obtain ⟨y, hy, hyA⟩ : ∃ y ∈ F, y ∉ closure ({x} : Set G) := by
      by_contra h; push Not at h; exact hAne (le_antisymm hA h)
    have hB : closure ({x, y} : Set G) ≤ F :=
      (closure_le F).mpr (by intro z hz; rcases hz with rfl | rfl <;> assumption)
    have hAB : closure ({x} : Set G) < closure ({x, y} : Set G) :=
      lt_of_le_of_ne (closure_mono (by simp)) fun e => hyA (e ▸ subset_closure (by simp))
    apply hH {x, y} (Finset.card_le_two)
    rw [Finset.coe_insert, Finset.coe_singleton]
    apply eq_of_le_of_card_ge hB
    have hd2 := card_dvd_of_le hAB.le
    have hlt := card_lt hAB
    rw [h8]
    rw [hAc] at hd2 hlt
    obtain ⟨m, hm⟩ := hd2
    rw [hm] at hlt ⊢
    have : 2 ≤ m := by
      by_contra hm2
      interval_cases m <;> simp at hlt
    nlinarith
  intro x hx y hy
  have hinv : ∀ z ∈ F, z⁻¹ = z := fun z hz => inv_eq_of_mul_eq_one_right (hsq z hz)
  have := hinv (x * y) (F.mul_mem hx hy)
  rw [mul_inv_rev, hinv x hx, hinv y hy] at this
  exact this.symm

lemma abel_case (F : Subgroup G) [F.Normal] (hF : IsPGroup 2 F) (h8 : Nat.card F = 8)
    (hC : centralizer (F : Set G) ≤ F) (hab : ∀ x ∈ F, ∀ y ∈ F, x * y = y * x)
    (hi : F.index ≤ 12) :
    ∃ x ∈ F, ∀ h : G, orderOf h = 3 → x * h ≠ h * x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (G ⧸ F)
  let π := QuotientGroup.mk' F
  have hpq : (3 : ℕ) ≠ 2 := by decide
  have hfix : ∀ g, orderOf g = 3 → ∀ x ∈ F, ∀ y ∈ F, x ≠ 1 → y ≠ 1 →
      x * g = g * x → y * g = g * y → x = y := by
    intro g hg x hx y hy hx1 hy1 hxg hyg
    let K := F ⊓ centralizer ({g} : Set G)
    have hmod := fix_mod F hg
    have hd : Nat.card K ∣ 8 := h8 ▸ card_dvd_of_le inf_le_left
    have hne : Nat.card K ≠ 8 := fun e => fix_ne hpq F hF hC hg
      (eq_of_le_of_card_ge inf_le_left (by rw [h8]; exact e.ge))
    rw [h8] at hmod
    change 8 ≡ Nat.card K [MOD 3] at hmod
    have hK2 : Nat.card K = 2 := by
      have hle := Nat.le_of_dvd (by norm_num) hd
      unfold Nat.ModEq at hmod
      interval_cases Nat.card K <;> omega
    have hxK : x ∈ K := ⟨hx, mem_centralizer_iff.mpr fun z hz => by
      rw [Set.mem_singleton_iff.mp hz]; exact hxg.symm⟩
    have hyK : y ∈ K := ⟨hy, mem_centralizer_iff.mpr fun z hz => by
      rw [Set.mem_singleton_iff.mp hz]; exact hyg.symm⟩
    have hxo : orderOf x = 2 := by
      have := orderOf_dvd_natCard (⟨x, hxK⟩ : K)
      rw [Subgroup.orderOf_mk, hK2] at this
      exact ((Nat.dvd_prime Nat.prime_two).mp this).resolve_left (fun e => hx1 (orderOf_eq_one_iff.mp e))
    have hzx : zpowers x = K := eq_of_le_of_card_ge (zpowers_le.mpr hxK)
      (by rw [hK2, Nat.card_zpowers, hxo])
    rw [← hzx, mem_zpowers_iff_mem_range_orderOf, hxo] at hyK
    simp [Finset.mem_image, Finset.mem_range] at hyK
    obtain ⟨i, hi, rfl⟩ := hyK
    interval_cases i
    · simp at hy1
    · simp
  by_contra hno
  push Not at hno
  let U : Finset G := (Finset.univ.filter (· ∈ F)).erase 1
  have hU : U.card = 7 := by
    rw [Finset.card_erase_of_mem (by simp)]
    have := h8
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    rw [this]
  have hUm : ∀ x ∈ U, x ≠ 1 ∧ x ∈ F := fun x hx => by simpa [U] using hx
  choose! g hg using fun x (hx : x ∈ U) => hno x (hUm x hx).2
  let pr : G → Finset (G ⧸ F) := fun x => {π (g x), π (g x) ^ 2}
  have hgo : ∀ x ∈ U, orderOf (π (g x)) = 3 := fun x hx => img_ord hpq F hF (hg x hx).1
  have hpr : ∀ x ∈ U, (pr x).card = 2 := by
    intro x hx
    apply Finset.card_pair
    intro e
    have h1 : π (g x) ^ 1 = π (g x) ^ 2 := by rw [pow_one]; exact e
    have h2 := pow_eq_pow_iff_modEq.mp h1
    rw [hgo x hx] at h2
    exact absurd h2 (by decide)
  have hprm : ∀ x ∈ U, ∀ a ∈ pr x, a ∈ zpowers (π (g x)) ∧ a ≠ 1 := by
    intro x hx a ha
    simp only [pr, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · refine ⟨mem_zpowers _, fun e => ?_⟩
      have := hgo x hx; rw [e, orderOf_one] at this; omega
    · refine ⟨pow_mem (mem_zpowers _) _, fun e => ?_⟩
      have := orderOf_dvd_of_pow_eq_one e
      rw [hgo x hx] at this; omega
  have hdisj : (U : Set G).PairwiseDisjoint pr := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro a hax hay
    apply hxy
    obtain ⟨hax1, ha1⟩ := hprm x hx a hax
    obtain ⟨hay1, -⟩ := hprm y hy a hay
    have e1 := zpow_symm (hgo x hx) hax1 ha1
    have e2 := zpow_symm (hgo y hy) hay1 ha1
    have hyx : π (g y) ∈ zpowers (π (g x)) := by rw [← e1, e2]; exact mem_zpowers _
    obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.mpr hyx
    have hi' : π (g x ^ i) = π (g y) := by rw [map_pow]; exact hi
    have hf : g y * (g x ^ i)⁻¹ ∈ F := by
      rw [← QuotientGroup.eq_one_iff]
      change π _ = 1
      rw [map_mul, map_inv, hi', mul_inv_cancel]
    have hxc : x * g y = g y * x := by
      have c1 : Commute x (g x ^ i) := Commute.pow_right (hg x hx).2 i
      have c2 : Commute x (g y * (g x ^ i)⁻¹) := hab x (hUm x hx).2 _ hf
      have := c2.mul_right c1
      rwa [inv_mul_cancel_right] at this
    exact hfix (g y) (hg y hy).1 x (hUm x hx).2 y (hUm y hy).2 (hUm x hx).1 (hUm y hy).1 hxc (hg y hy).2
  have hcard : (U.biUnion pr).card = 14 := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hpr, Finset.sum_const, hU]; rfl
  have hle : (U.biUnion pr).card ≤ F.index := by
    rw [index_eq_card, Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
  omega


lemma base_of {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (F : Subgroup G) (hF : IsPGroup p F)
    (hG : ∀ r, r.Prime → r ∣ Nat.card G → r = p ∨ r = q)
    {x : G} (hx : x ∈ F) (hxq : ∀ h : G, orderOf h = q → x * h ≠ h * x) :
    ∃ Δ : Finset G, Δ.card ≤ 2 ∧ OMA.S_arxiv_2103_04040.IsPBase p Δ := by
  refine ⟨{x}, by simp, ?_, ?_⟩
  · exact hF.to_le ((closure_le F).mpr (by simpa using hx))
  · let C := centralizer (({x} : Finset G) : Set G)
    have hCp : IsPGroup p C := by
      rw [IsPGroup.iff_card]
      refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {r} hr hrd => ?_⟩
      rcases hG r hr (hrd.trans (card_subgroup_dvd_card C)) with h | h
      · exact h
      · subst h
        obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' r hrd
        rw [← Subgroup.orderOf_coe] at hc
        exact absurd (mem_centralizer_iff.mp c.2 x (by simp)) (hxq c hc)
    obtain ⟨k, hk⟩ := hCp.exists_card_eq
    refine ⟨⊥, inferInstance, by simp [hp.out.ne_one], k, ?_⟩
    rw [index_bot, hk]

lemma core {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : q ≠ p)
    (F : Subgroup G) [F.Normal] (hF : IsPGroup p F) (hC : centralizer (F : Set G) ≤ F)
    (hG : ∀ r, r.Prime → r ∣ Nat.card G → r = p ∨ r = q) (hqG : q ∣ Nat.card G)
    (hidx : F.index = q ∨ (F.index = 2 * q ∧ q ≠ 2)) :
    ∃ Δ : Finset G, Δ.card ≤ 2 ∧ OMA.S_arxiv_2103_04040.IsPBase p Δ := by
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' q hqG
  let π := QuotientGroup.mk' F
  have hgo := img_ord hpq F hF hg
  have hcard : Nat.card (G ⧸ F) = F.index := (index_eq_card F).symm
  have hZ : Nat.card (zpowers (π g)) = q := by rw [Nat.card_zpowers, hgo]
  have hZi : (zpowers (π g)).index * q = F.index := by
    rw [← hcard, ← (zpowers (π g)).card_mul_index, hZ, mul_comm]
  have hnd : ¬ q ∣ (zpowers (π g)).index := by
    intro d
    rcases hidx with h | ⟨h, hq2⟩
    · rw [h] at hZi
      have : (zpowers (π g)).index = 1 := Nat.eq_of_mul_eq_mul_right hq.out.pos (by rw [hZi, one_mul])
      rw [this] at d; exact hq.out.not_dvd_one d
    · rw [h] at hZi
      rw [Nat.eq_of_mul_eq_mul_right hq.out.pos hZi] at d
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp d)
  have hZp : IsPGroup q (zpowers (π g)) := IsPGroup.of_card (n := 1) (by rw [hZ, pow_one])
  let S : Sylow q (G ⧸ F) := hZp.toSylow hnd
  have hSn : (zpowers (π g)).Normal := by
    rcases hidx with h | ⟨h, -⟩
    · rw [h] at hZi
      have : (zpowers (π g)).index = 1 := Nat.eq_of_mul_eq_mul_right hq.out.pos (by rw [hZi, one_mul])
      rw [index_eq_one.mp this]; infer_instance
    · rw [h] at hZi
      exact normal_of_index_eq_two (Nat.eq_of_mul_eq_mul_right hq.out.pos hZi)
  have hu : ∀ h : G, orderOf h = q → π h ∈ zpowers (π g) := by
    intro h hh
    have hho := img_ord hpq F hF hh
    have hp' : IsPGroup q (zpowers (π h)) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hho, pow_one])
    obtain ⟨T, hT⟩ := hp'.exists_le_sylow
    have : (S : Subgroup (G ⧸ F)).Normal := hSn
    have := Sylow.unique_of_normal S this
    have e : T = S := Subsingleton.elim _ _
    rw [e] at hT
    exact hT (mem_zpowers _)
  obtain ⟨x, hx, hxq⟩ := unique_case hpq F hF hC hg hu
  exact base_of F hF hG hx hxq

lemma tab2 : ∀ n < 101, 0 < n → 8 ∣ n →
    n ∈ [8, 16, 32, 64, 24, 48, 96, 40, 88, 56, 80, 72] := by decide +kernel

lemma tab3 : ∀ n < 101, 0 < n → 27 ∣ n → n = 27 ∨ n = 81 ∨ n = 54 := by decide +kernel

omit [Group G] [Finite G] in
lemma primes_of {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (h : Nat.card G = p ^ a * q ^ b) :
    ∀ r, r.Prime → r ∣ Nat.card G → r = p ∨ r = q := by
  intro r hr hd
  rw [h] at hd
  rcases (Nat.Prime.dvd_mul hr).mp hd with d | d
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow d))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow d))

end Arxiv2103Solv

open Arxiv2103Solv Subgroup in
theorem OMA.solution : OMA.R_arxiv_2103_04040_R1_H2_R1_H2_R1.H1 := by
  intro G _ _ p hG hp hs hp23 hnil hN _ _ _ hQ
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsSolvable G := hs
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  set F := (P : Subgroup G).normalCore with hFdef
  have hF : IsPGroup p F := P.isPGroup'.to_le (normalCore_le _)
  have hC : centralizer (F : Set G) ≤ F := hh P hN
  have hgen := hQ F hF hC
  obtain ⟨k, hk3, hk⟩ := gen3 F hF hgen
  have h3 : p ^ 3 ∣ Nat.card G := (pow_dvd_pow p hk3).trans (hk ▸ card_subgroup_dvd_card F)
  have hpos := Nat.card_pos (α := G)
  have hmul := F.card_mul_index
  rw [hk] at hmul
  have pg : ∀ a : ℕ, Nat.card G = p ^ a → False := fun a h => hnil ⟨⊥, inferInstance,
    by simp [hp.ne_one], a, by rw [index_bot, h]⟩
  have hk_le : k ≤ 6 := by
    by_contra h
    have : 2 ^ 7 ≤ p ^ k := (Nat.pow_le_pow_right (by norm_num) (by omega : 7 ≤ k)).trans
      (Nat.pow_le_pow_left hp.two_le k)
    have := Nat.le_of_dvd hpos (hk ▸ card_subgroup_dvd_card F)
    omega
  have gen : ∀ q a b : ℕ, ∀ [Fact q.Prime], q ≠ p → 0 < b → Nat.card G = p ^ a * q ^ b →
      (∀ c < 7, 3 ≤ c → c ≤ a → p ^ (a - c) * q ^ b = q ∨ (p ^ (a - c) * q ^ b = 2 * q ∧ q ≠ 2) ∨
        (p = 2 ∧ q = 3 ∧ c = 3 ∧ p ^ (a - c) * q ^ b ≤ 12)) →
      ¬ p ∣ q ^ b →
      ∃ Δ : Finset G, Δ.card ≤ 2 ∧ OMA.S_arxiv_2103_04040.IsPBase p Δ := by
    intro q a b hq hpq hb h htab hnd
    have hka : k ≤ a := by
      have d : p ^ k ∣ p ^ a * q ^ b := by rw [← h, ← hk]; exact card_subgroup_dvd_card F
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
        (((hp.coprime_iff_not_dvd.mpr hnd).pow_left k).dvd_of_dvd_mul_right d)
    have hidx : F.index = p ^ (a - k) * q ^ b := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k)
      rw [hmul, h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hka]
    have hpr := primes_of hp hq.out h
    rcases htab k (by omega) hk3 hka with e | e | ⟨rfl, rfl, rfl, e⟩
    · exact core hpq F hF hC hpr (by rw [h]; exact dvd_mul_of_dvd_right (dvd_pow_self q hb.ne') _)
        (Or.inl (hidx.trans e))
    · exact core hpq F hF hC hpr (by rw [h]; exact dvd_mul_of_dvd_right (dvd_pow_self q hb.ne') _)
        (Or.inr ⟨hidx.trans e.1, e.2⟩)
    · have h8 : Nat.card F = 8 := hk
      obtain ⟨x, hx, hxq⟩ := abel_case F hF h8 hC (eight_comm F h8 hgen) (hidx ▸ e)
      exact base_of F hF hpr hx hxq
  rcases hp23 with rfl | rfl
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    have ht := tab2 _ (Nat.lt_succ_of_le hG) hpos h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h|h|h|h|h|h|h|h|h|h|h|h
    · exact (pg 3 h).elim
    · exact (pg 4 h).elim
    · exact (pg 5 h).elim
    · exact (pg 6 h).elim
    · exact gen 3 3 1 (by decide) (by decide) h (by intro c hc h1 h2; interval_cases c; all_goals decide) (by decide)
    · exact gen 3 4 1 (by decide) (by decide) h (by intro c hc h1 h2; interval_cases c; all_goals decide) (by decide)
    · exact gen 3 5 1 (by decide) (by decide) h (by intro c hc h1 h2; interval_cases c; all_goals decide) (by decide)
    · exact gen 5 3 1 (by decide) (by decide) h (by intro c hc h1 h2; interval_cases c; all_goals decide) (by decide)
    · exact gen 11 3 1 (by decide) (by decide) h (by intro c hc h1 h2; interval_cases c; all_goals decide) (by decide)
    · exact gen 7 3 1 (by decide) (by decide) h (by intro c hc h1 h2; interval_cases c; all_goals decide) (by decide)
    · exact gen 5 4 1 (by decide) (by decide) h (by intro c hc h1 h2; interval_cases c; all_goals decide) (by decide)
    · exact gen 3 3 2 (by decide) (by decide) h (by intro c hc h1 h2; interval_cases c; all_goals decide) (by decide)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rcases tab3 _ (Nat.lt_succ_of_le hG) hpos h3 with h|h|h
    · exact (pg 3 h).elim
    · exact (pg 4 h).elim
    · exact gen 2 3 1 (by decide) (by decide) h (by intro c hc h1 h2; interval_cases c; all_goals decide) (by decide)
