import OMAStatements.S_kourovka_19_82_generalized_fitting_height
import Mathlib

-- Reduction R1 of kourovka-19-82-generalized-fitting-height:
-- 1. H1 handles finite groups with genFittingHeight G <= 2 (proved via Schmidt's theorem).
-- 2. H2 trims any soluble subgroup K with genFittingHeight G <= fittingHeight K down to
--    fittingHeight K' = genFittingHeight G via F_m(K) (proved via F(N) = F(K) /\ N).
-- 3. H3 is the single open step: for finite groups with 3 <= genFittingHeight G, find a
--    soluble subgroup K with genFittingHeight G <= fittingHeight K. This is strictly simpler
--    to target than main because it replaces exact equality with a lower bound and removes
--    the base cases genFittingHeight G <= 2.
-- Credit: @bigdegenenergy

open OMA.S_kourovka_19_82_generalized_fitting_height
open scoped commutatorElement

namespace OMA.R_kourovka_19_82_generalized_fitting_height_R1

/-! Small group-theory helpers -/

theorem isNilpotent_of_injective' {G H : Type*} [Group G] [Group H] [Group.IsNilpotent H]
    (f : G →* H) (hf : Function.Injective f) : Group.IsNilpotent G :=
  Subgroup.isNilpotent_of_ker_le_center f (by rw [f.ker_eq_bot hf]; exact bot_le)

theorem isNilpotent_of_mulEquiv {G H : Type*} [Group G] [Group H] [Group.IsNilpotent G]
    (e : G ≃* H) : Group.IsNilpotent H :=
  isNilpotent_of_injective' e.symm.toMonoidHom e.symm.injective

theorem isNilpotent_of_mul_comm {G : Type*} [Group G] (hcomm : ∀ a b : G, a * b = b * a) :
    Group.IsNilpotent G := by
  refine ⟨1, ?_⟩
  ext x
  simp only [Subgroup.mem_top, iff_true]
  change ∀ y : G, ⁅x, y⁆ ∈ Subgroup.upperCentralSeries G 0
  intro y
  rw [show Subgroup.upperCentralSeries G 0 = ⊥ from rfl, Subgroup.mem_bot, commutatorElement_def]
  calc x * y * x⁻¹ * y⁻¹ = (x * y) * (x⁻¹ * y⁻¹) := by group
    _ = (y * x) * (x⁻¹ * y⁻¹) := by rw [hcomm x y]
    _ = 1 := by group

theorem isNilpotent_of_surjective' {G H : Type*} [Group G] [Group H] [Group.IsNilpotent G]
    (f : G →* H) (hf : Function.Surjective f) : Group.IsNilpotent H := by
  haveI : Group.IsNilpotent (G ⧸ f.ker) := inferInstance
  exact isNilpotent_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf)

theorem isSolvable_of_mulEquiv {G H : Type*} [Group G] [Group H] [Group.IsSolvable G]
    (e : G ≃* H) : Group.IsSolvable H :=
  Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

theorem card_lt_card_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (h : H < K) :
    Nat.card ↥H < Nat.card ↥K := by
  have hle : H ≤ K := h.le
  have hne : H.subgroupOf K ≠ ⊤ := by
    intro ht
    apply h.2
    intro x hx
    have : (⟨x, hx⟩ : ↥K) ∈ H.subgroupOf K := ht ▸ Subgroup.mem_top _
    exact this
  have hidx_gt : 1 < (H.subgroupOf K).index := by
    by_contra hle1
    push Not at hle1
    have hidx0 : (H.subgroupOf K).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have hidx1 : (H.subgroupOf K).index = 1 := by omega
    exact hne (Subgroup.index_eq_one.mp hidx1)
  have hmul : (H.subgroupOf K).index * Nat.card ↥(H.subgroupOf K) = Nat.card ↥K :=
    Subgroup.index_mul_card _
  have heq : Nat.card ↥(H.subgroupOf K) = Nat.card ↥H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  rw [← hmul, heq]
  have hpos : 0 < Nat.card ↥H := Nat.card_pos
  exact lt_mul_of_one_lt_left hpos hidx_gt

theorem normal_sSup' {G : Type} [Group G] (s : Set (Subgroup G))
    (hs : ∀ N ∈ s, N.Normal) : (sSup s).Normal := by
  refine ⟨fun n hn g => ?_⟩
  let φ : G ≃* G := MulAut.conj g
  have hle : sSup s ≤ (sSup s).comap φ.toMonoidHom := by
    refine sSup_le fun N hN => ?_
    intro x hx
    change g * x * g⁻¹ ∈ sSup s
    exact le_sSup hN ((hs N hN).conj_mem x hx g)
  exact hle hn

theorem normal_sup' {G : Type} [Group G] (M N : Subgroup G) [hM : M.Normal] [hN : N.Normal] :
    (M ⊔ N).Normal := by
  rw [← sSup_pair]
  exact normal_sSup' {M, N} fun K hK => by
    rcases hK with rfl | rfl <;> assumption

theorem characteristic_normal' {G : Type} [Group G] {H : Subgroup G}
    (h : H.Characteristic) : H.Normal := by
  haveI := h
  exact Subgroup.normal_of_characteristic H

theorem normal_map_subtype_of_char {G : Type} [Group G] {N : Subgroup G} [hN : N.Normal]
    {K : Subgroup N} (hK : K.Characteristic) : (K.map N.subtype).Normal := by
  haveI := hK
  exact ConjAct.normal_of_characteristic_of_normal

theorem nontrivial_of_ne_bot {G : Type*} [Group G] {H : Subgroup G} (h : H ≠ ⊥) :
    Nontrivial ↥H := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  apply h; ext x; simp only [Subgroup.mem_bot]
  exact ⟨fun hx => congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ↥H) 1),
    fun hx => hx ▸ one_mem H⟩

theorem mem_sSup_map_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (s : Set (Subgroup G)) :
    (sSup s).map e.toMonoidHom = sSup ((fun N : Subgroup G => N.map e.toMonoidHom) '' s) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hle : sSup s ≤ (sSup ((fun N : Subgroup G => N.map e.toMonoidHom) '' s)).comap
        e.toMonoidHom :=
      sSup_le fun N hN y hy => le_sSup (s := (fun N : Subgroup G => N.map e.toMonoidHom) '' s)
        ⟨N, hN, rfl⟩ ⟨y, hy, rfl⟩
    exact hle hx
  · refine sSup_le ?_
    rintro _ ⟨N, hN, rfl⟩
    exact Subgroup.map_mono (le_sSup hN)

theorem mulEquiv_isSimpleGroup {G H : Type*} [Group G] [Group H] [IsSimpleGroup G]
    (e : G ≃* H) : IsSimpleGroup H :=
  e.symm.isSimpleGroup

/-! Fitting subgroup properties -/

theorem fitting_normal (G : Type) [Group G] : (fitting G).Normal :=
  normal_sSup' _ fun _ hN => hN.1

theorem le_fitting (G : Type) [Group G] (N : Subgroup G) [hN : N.Normal]
    (hNil : Group.IsNilpotent N) : N ≤ fitting G :=
  le_sSup ⟨hN, hNil⟩

theorem fitting_map_mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    (fitting G).map e.toMonoidHom = fitting H := by
  have hle : ∀ {A B : Type} [Group A] [Group B] (f : A ≃* B),
      (fitting A).map f.toMonoidHom ≤ fitting B := by
    intro A B _ _ f
    unfold fitting
    rw [mem_sSup_map_mulEquiv f]
    refine sSup_le ?_
    rintro _ ⟨N, ⟨hNn, hNnil⟩, rfl⟩
    haveI := hNn
    haveI := hNnil
    haveI : (N.map f.toMonoidHom).Normal := hNn.map f.toMonoidHom f.surjective
    exact le_fitting B (N.map f.toMonoidHom)
      (isNilpotent_of_mulEquiv (Subgroup.equivMapOfInjective N f.toMonoidHom f.injective))
  refine le_antisymm (hle e) ?_
  calc fitting H
      = ((fitting H).map e.symm.toMonoidHom).map e.toMonoidHom := by
          rw [Subgroup.map_map]; ext x; simp
    _ ≤ (fitting G).map e.toMonoidHom := Subgroup.map_mono (hle e.symm)

theorem fitting_characteristic (G : Type) [Group G] : (fitting G).Characteristic := by
  refine ⟨fun φ => ?_⟩
  have hmap : (fitting G).map φ.toMonoidHom = fitting G := fitting_map_mulEquiv φ
  ext x
  change φ x ∈ fitting G ↔ x ∈ fitting G
  constructor
  · intro hx
    rw [← hmap] at hx
    obtain ⟨y, hy, hye⟩ := hx
    exact φ.injective hye ▸ hy
  · intro hx
    rw [← hmap]
    exact ⟨x, hx, rfl⟩

theorem fitting_eq_top_of_isNilpotent (G : Type) [Group G] [Group.IsNilpotent G] :
    fitting G = ⊤ :=
  top_unique (le_fitting G ⊤ (isNilpotent_of_mulEquiv Subgroup.topEquiv.symm))

/-- Product of two normal nilpotent subgroups of a finite group is nilpotent (Fitting). -/
theorem isNilpotent_sup_of_normal {G : Type} [Group G] [Finite G]
    (M N : Subgroup G) [hM : M.Normal] [hN : N.Normal]
    (hMnil : Group.IsNilpotent M) (hNnil : Group.IsNilpotent N) :
    Group.IsNilpotent ↥(M ⊔ N) := by
  haveI := hMnil
  haveI := hNnil
  have hTFAE := Group.isNilpotent_of_finite_tfae (G := ↥(M ⊔ N))
  refine (hTFAE.out 3 0 rfl rfl).mp ?_
  intro p hp P
  haveI := hp
  let PM : Sylow p ↥M := default
  let PN : Sylow p ↥N := default
  have hchar_sylow : ∀ {A : Type} [Group A] [Finite A] [Group.IsNilpotent A] (P : Sylow p A),
      P.toSubgroup.Characteristic := by
    intro A _ _ _ P
    haveI : P.Normal := inferInstance
    refine ⟨fun φ => ?_⟩
    have hle_map : P.toSubgroup.map φ.toMonoidHom ≤ P.toSubgroup := by
      let q : A →* A ⧸ P.toSubgroup := QuotientGroup.mk' P.toSubgroup
      have hpg : IsPGroup p ((P.toSubgroup.map φ.toMonoidHom).map q) :=
        (P.isPGroup'.map φ.toMonoidHom).map q
      obtain ⟨k, hk⟩ := hpg.exists_card_eq
      have hdvd : Nat.card ↥((P.toSubgroup.map φ.toMonoidHom).map q) ∣ P.toSubgroup.index :=
        Subgroup.card_subgroup_dvd_card _
      have hk0 : k = 0 := by
        by_contra hkpos
        have hpd : p ∣ P.toSubgroup.index := dvd_trans (hk ▸ dvd_pow_self p hkpos) hdvd
        exact P.not_dvd_index hpd
      have hbot : (P.toSubgroup.map φ.toMonoidHom).map q = ⊥ :=
        Subgroup.eq_bot_of_card_eq _ (by rw [hk, hk0, pow_zero])
      intro x hx
      have : q x ∈ (P.toSubgroup.map φ.toMonoidHom).map q := ⟨x, hx, rfl⟩
      rw [hbot, Subgroup.mem_bot] at this
      exact (QuotientGroup.eq_one_iff x).mp this
    have hle_symm : P.toSubgroup.map φ.symm.toMonoidHom ≤ P.toSubgroup := by
      let q : A →* A ⧸ P.toSubgroup := QuotientGroup.mk' P.toSubgroup
      have hpg : IsPGroup p ((P.toSubgroup.map φ.symm.toMonoidHom).map q) :=
        (P.isPGroup'.map φ.symm.toMonoidHom).map q
      obtain ⟨k, hk⟩ := hpg.exists_card_eq
      have hdvd : Nat.card ↥((P.toSubgroup.map φ.symm.toMonoidHom).map q) ∣ P.toSubgroup.index :=
        Subgroup.card_subgroup_dvd_card _
      have hk0 : k = 0 := by
        by_contra hkpos
        exact P.not_dvd_index (dvd_trans (hk ▸ dvd_pow_self p hkpos) hdvd)
      have hbot : (P.toSubgroup.map φ.symm.toMonoidHom).map q = ⊥ :=
        Subgroup.eq_bot_of_card_eq _ (by rw [hk, hk0, pow_zero])
      intro x hx
      have : q x ∈ (P.toSubgroup.map φ.symm.toMonoidHom).map q := ⟨x, hx, rfl⟩
      rw [hbot, Subgroup.mem_bot] at this
      exact (QuotientGroup.eq_one_iff x).mp this
    ext x
    change φ x ∈ P.toSubgroup ↔ x ∈ P.toSubgroup
    exact ⟨fun hx => hle_symm ⟨φ x, hx, by simp⟩, fun hx => hle_map ⟨x, hx, rfl⟩⟩
  have hPM_char : PM.toSubgroup.Characteristic := hchar_sylow PM
  have hPN_char : PN.toSubgroup.Characteristic := hchar_sylow PN
  let PM' : Subgroup G := PM.toSubgroup.map M.subtype
  let PN' : Subgroup G := PN.toSubgroup.map N.subtype
  haveI hPM'_norm : PM'.Normal := normal_map_subtype_of_char hPM_char
  haveI hPN'_norm : PN'.Normal := normal_map_subtype_of_char hPN_char
  let Q' : Subgroup G := PM' ⊔ PN'
  haveI hQ'_norm : Q'.Normal := normal_sup' PM' PN'
  have hQ'_le : Q' ≤ M ⊔ N := sup_le (fun x ⟨y, _, hye⟩ => (le_sup_left : M ≤ M ⊔ N) (hye ▸ y.2))
    (fun x ⟨y, _, hye⟩ => (le_sup_right : N ≤ M ⊔ N) (hye ▸ y.2))
  let Q : Subgroup ↥(M ⊔ N) := Q'.subgroupOf (M ⊔ N)
  haveI hQ_norm : Q.Normal := inferInstance
  have hPM'_pg : IsPGroup p PM' := PM.isPGroup'.map M.subtype
  have hPN'_pg : IsPGroup p PN' := PN.isPGroup'.map N.subtype
  have hQ'_pg : IsPGroup p Q' := by
    obtain ⟨a, ha⟩ := hPM'_pg.exists_card_eq
    obtain ⟨b, hb⟩ := hPN'_pg.exists_card_eq
    have hdvd : Nat.card ↥Q' ∣ Nat.card ↥PM' * Nat.card ↥PN' := by
      let q : ↥Q' →* ↥Q' ⧸ PM'.subgroupOf Q' := QuotientGroup.mk' (PM'.subgroupOf Q')
      have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup (PM'.subgroupOf Q')
      have hsub : Nat.card ↥(PM'.subgroupOf Q') = Nat.card ↥PM' :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : PM' ≤ Q')).toEquiv
      let inc : ↥PN' →* ↥Q' := Subgroup.inclusion (le_sup_right : PN' ≤ Q')
      have hq_surj : Function.Surjective (q.comp inc) := by
        intro y
        induction y using QuotientGroup.induction_on with
        | H x =>
          have hx : x.1 ∈ PM' ⊔ PN' := x.2
          rw [Subgroup.mem_sup_of_normal_left] at hx
          obtain ⟨u, hu, v, hv, huv⟩ := hx
          refine ⟨⟨v, hv⟩, ?_⟩
          show QuotientGroup.mk' (PM'.subgroupOf Q') ⟨v, (le_sup_right : PN' ≤ Q') hv⟩ =
            QuotientGroup.mk' (PM'.subgroupOf Q') x
          rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
          change v⁻¹ * x.1 ∈ PM'
          rw [← huv]
          have hconj := hPM'_norm.conj_mem u hu v⁻¹
          convert hconj using 1
          group
      have hqdvd : Nat.card (↥Q' ⧸ PM'.subgroupOf Q') ∣ Nat.card ↥PN' :=
        Subgroup.card_dvd_of_surjective _ hq_surj
      rw [hcard, hsub, mul_comm]
      exact mul_dvd_mul_left _ hqdvd
    rw [ha, hb, ← pow_add] at hdvd
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
    exact IsPGroup.of_card hk
  have hQ_pg : IsPGroup p Q := by
    have heq : Nat.card ↥Q = Nat.card ↥Q' :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ'_le).toEquiv
    obtain ⟨k, hk⟩ := hQ'_pg.exists_card_eq
    exact IsPGroup.of_card (heq.trans hk)
  have hcop : ¬ p ∣ Nat.card (↥(M ⊔ N) ⧸ Q) := by
    let q : ↥(M ⊔ N) →* ↥(M ⊔ N) ⧸ Q := QuotientGroup.mk' Q
    let A : Subgroup (↥(M ⊔ N) ⧸ Q) := (M.subgroupOf (M ⊔ N)).map q
    let B : Subgroup (↥(M ⊔ N) ⧸ Q) := (N.subgroupOf (M ⊔ N)).map q
    haveI hA_norm : A.Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective Q)
    haveI hB_norm : B.Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective Q)
    have hAB_top : A ⊔ B = ⊤ := by
      rw [← Subgroup.map_sup]
      have hsup : M.subgroupOf (M ⊔ N) ⊔ N.subgroupOf (M ⊔ N) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx : x.1 ∈ M ⊔ N := x.2
        rw [Subgroup.mem_sup_of_normal_left] at hx
        obtain ⟨u, hu, v, hv, huv⟩ := hx
        have hu' : (⟨u, (le_sup_left : M ≤ M ⊔ N) hu⟩ : ↥(M ⊔ N)) ∈ M.subgroupOf (M ⊔ N) := hu
        have hv' : (⟨v, (le_sup_right : N ≤ M ⊔ N) hv⟩ : ↥(M ⊔ N)) ∈ N.subgroupOf (M ⊔ N) := hv
        have hmem : (⟨u, (le_sup_left : M ≤ M ⊔ N) hu⟩ : ↥(M ⊔ N)) *
            ⟨v, (le_sup_right : N ≤ M ⊔ N) hv⟩ ∈
            M.subgroupOf (M ⊔ N) ⊔ N.subgroupOf (M ⊔ N) :=
          mul_mem ((le_sup_left : M.subgroupOf (M ⊔ N) ≤ _) hu')
            ((le_sup_right : N.subgroupOf (M ⊔ N) ≤ _) hv')
        have heq : (⟨u, (le_sup_left : M ≤ M ⊔ N) hu⟩ : ↥(M ⊔ N)) *
            ⟨v, (le_sup_right : N ≤ M ⊔ N) hv⟩ = x := Subtype.ext huv
        rwa [heq] at hmem
      rw [hsup, Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective Q)]
    have hA_ndvd : ¬ p ∣ Nat.card ↥A := by
      let incM : ↥M →* ↥(M ⊔ N) := Subgroup.inclusion (le_sup_left : M ≤ M ⊔ N)
      let f : ↥M →* ↥A := (q.comp incM).codRestrict A (fun m => ⟨incM m, m.2, rfl⟩)
      have hf_surj : Function.Surjective f := by
        rintro ⟨y, x, hx, rfl⟩
        exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
      have hker : PM.toSubgroup ≤ f.ker := by
        intro m hm
        apply Subtype.ext
        change QuotientGroup.mk' Q (incM m) = 1
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact (le_sup_left : PM' ≤ Q') ⟨m, hm, rfl⟩
      let g : ↥M ⧸ PM.toSubgroup →* ↥A := QuotientGroup.lift PM.toSubgroup f hker
      have hg_surj : Function.Surjective g := fun y =>
        let ⟨m, hm⟩ := hf_surj y; ⟨QuotientGroup.mk m, hm⟩
      have hdvd : Nat.card ↥A ∣ PM.toSubgroup.index :=
        Subgroup.card_dvd_of_surjective g hg_surj
      intro hpA
      exact PM.not_dvd_index (dvd_trans hpA hdvd)
    have hB_ndvd : ¬ p ∣ Nat.card ↥B := by
      let incN : ↥N →* ↥(M ⊔ N) := Subgroup.inclusion (le_sup_right : N ≤ M ⊔ N)
      let f : ↥N →* ↥B := (q.comp incN).codRestrict B (fun n => ⟨incN n, n.2, rfl⟩)
      have hf_surj : Function.Surjective f := by
        rintro ⟨y, x, hx, rfl⟩
        exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
      have hker : PN.toSubgroup ≤ f.ker := by
        intro n hn
        apply Subtype.ext
        change QuotientGroup.mk' Q (incN n) = 1
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact (le_sup_right : PN' ≤ Q') ⟨n, hn, rfl⟩
      let g : ↥N ⧸ PN.toSubgroup →* ↥B := QuotientGroup.lift PN.toSubgroup f hker
      have hg_surj : Function.Surjective g := fun y =>
        let ⟨n, hn⟩ := hf_surj y; ⟨QuotientGroup.mk n, hn⟩
      have hdvd : Nat.card ↥B ∣ PN.toSubgroup.index :=
        Subgroup.card_dvd_of_surjective g hg_surj
      intro hpB
      exact PN.not_dvd_index (dvd_trans hpB hdvd)
    have hdvd_tot : Nat.card (↥(M ⊔ N) ⧸ Q) ∣ Nat.card ↥A * Nat.card ↥B := by
      have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup A
      have hq_surj : Function.Surjective ((QuotientGroup.mk' A).comp B.subtype) := by
        intro y
        induction y using QuotientGroup.induction_on with
        | H x =>
          have hx : x ∈ A ⊔ B := hAB_top ▸ Subgroup.mem_top x
          rw [Subgroup.mem_sup_of_normal_left] at hx
          obtain ⟨a, ha, b, hb, hab⟩ := hx
          refine ⟨⟨b, hb⟩, ?_⟩
          show QuotientGroup.mk' A b = QuotientGroup.mk' A x
          rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, ← hab]
          convert hA_norm.conj_mem a ha b⁻¹ using 1
          group
      have hqdvd := Subgroup.card_dvd_of_surjective _ hq_surj
      rw [hcard, mul_comm]
      exact mul_dvd_mul_left _ hqdvd
    intro hptot
    exact (hp.out.dvd_mul.mp (dvd_trans hptot hdvd_tot)).elim hA_ndvd hB_ndvd
  have hP_le_Q : P.toSubgroup ≤ Q := by
    let q : ↥(M ⊔ N) →* ↥(M ⊔ N) ⧸ Q := QuotientGroup.mk' Q
    have hmap_pg : IsPGroup p (P.toSubgroup.map q) := P.isPGroup'.map q
    obtain ⟨k, hk⟩ := hmap_pg.exists_card_eq
    have hdvd : Nat.card ↥(P.toSubgroup.map q) ∣ Nat.card (↥(M ⊔ N) ⧸ Q) :=
      Subgroup.card_subgroup_dvd_card _
    have hk0 : k = 0 := by
      by_contra hkpos
      have : p ∣ Nat.card ↥(P.toSubgroup.map q) := by
        rw [hk]; exact dvd_pow_self p hkpos
      exact hcop (dvd_trans this hdvd)
    have hcard1 : Nat.card ↥(P.toSubgroup.map q) = 1 := by rw [hk, hk0, pow_zero]
    have hbot : P.toSubgroup.map q = ⊥ := Subgroup.eq_bot_of_card_eq _ hcard1
    intro x hx
    have hx1 : q x = 1 := by
      have : q x ∈ P.toSubgroup.map q := ⟨x, hx, rfl⟩
      rwa [hbot, Subgroup.mem_bot] at this
    exact (QuotientGroup.eq_one_iff x).mp hx1
  have hPQ : P.toSubgroup = Q := (P.is_maximal' hQ_pg hP_le_Q).symm
  show P.toSubgroup.Normal
  rw [hPQ]
  exact hQ_norm

/-- Fitting's theorem: for a finite group `G`, `fitting G` is nilpotent. -/
theorem fitting_isNilpotent (G : Type) [Group G] [Finite G] :
    Group.IsNilpotent (fitting G) := by
  classical
  letI : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Set (Subgroup G) := {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}
  suffices h : ∀ (T : Finset (Subgroup G)), (∀ N ∈ T, N ∈ S) →
      (T.sup id).Normal ∧ Group.IsNilpotent ↥(T.sup id) by
    let T : Finset (Subgroup G) := Finset.univ.filter (fun N => N ∈ S)
    have heq : fitting G = T.sup id := by
      unfold fitting
      refine le_antisymm ?_ ?_
      · exact sSup_le fun N hN =>
          Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩)
      · exact Finset.sup_le fun N hN => le_sSup (Finset.mem_filter.mp hN).2
    rw [heq]
    exact (h T (fun N hN => (Finset.mem_filter.mp hN).2)).2
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨by simp [Finset.sup_empty],
      by
        change Group.IsNilpotent ↥(⊥ : Subgroup G)
        exact Group.isNilpotent_of_subsingleton⟩
  | insert N T _ ih =>
    intro hmem
    have hN : N ∈ S := hmem N (Finset.mem_insert_self N T)
    have hT := ih (fun M hM => hmem M (Finset.mem_insert_of_mem hM))
    haveI := hN.1
    haveI := hT.1
    have hsup_eq : (insert N T).sup id = N ⊔ T.sup id := Finset.sup_insert
    refine ⟨?_, ?_⟩
    · rw [hsup_eq]; exact normal_sup' N (T.sup id)
    · rw [hsup_eq]; exact isNilpotent_sup_of_normal N (T.sup id) hN.2 hT.2

/-- For a normal subgroup `N` of a finite group `G`, `fitting N = (fitting G).subgroupOf N`. -/
theorem fitting_of_normal (G : Type) [Group G] [Finite G] (N : Subgroup G) [hN : N.Normal] :
    fitting N = (fitting G).subgroupOf N := by
  refine le_antisymm ?_ ?_
  · intro x hx
    haveI : ((fitting N).map N.subtype).Normal :=
      normal_map_subtype_of_char (fitting_characteristic N)
    haveI := fitting_isNilpotent N
    have hnil : Group.IsNilpotent ↥((fitting N).map N.subtype) :=
      isNilpotent_of_mulEquiv (Subgroup.equivMapOfInjective (fitting N) N.subtype N.subtype_injective)
    have hle : (fitting N).map N.subtype ≤ fitting G := le_fitting G _ hnil
    exact hle ⟨x, hx, rfl⟩
  · haveI : (fitting G).Normal := fitting_normal G
    haveI : ((fitting G).subgroupOf N).Normal := inferInstance
    haveI := fitting_isNilpotent G
    let e : ↥((fitting G).subgroupOf N) →* ↥(fitting G) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have he_inj : Function.Injective e := fun a b hab => by
      have : (e a).1 = (e b).1 := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext this)
    exact le_fitting N _ (isNilpotent_of_injective' e he_inj)

/-! `upperSeries` properties -/

theorem upperSeries_normal (S : ∀ (Q : Type) [Group Q], Subgroup Q)
    (hchar : ∀ (Q : Type) [Group Q], (S Q).Characteristic)
    (G : Type) [Group G] : ∀ i : ℕ, (upperSeries S G i).Normal
  | 0 => inferInstanceAs (⊥ : Subgroup G).Normal
  | i + 1 => by
    change ((S (G ⧸ (upperSeries S G i).normalCore)).comap
      (QuotientGroup.mk' (upperSeries S G i).normalCore)).Normal
    haveI : (S (G ⧸ (upperSeries S G i).normalCore)).Normal :=
      characteristic_normal' (hchar _)
    infer_instance

theorem upperSeries_succ_eq (S : ∀ (Q : Type) [Group Q], Subgroup Q)
    (hmap : ∀ {A B : Type} [Group A] [Group B] (e : A ≃* B), (S A).map e.toMonoidHom = S B)
    (hchar : ∀ (Q : Type) [Group Q], (S Q).Characteristic)
    (G : Type) [Group G] (i : ℕ) :
    haveI : (upperSeries S G i).Normal := upperSeries_normal S hchar G i
    upperSeries S G (i + 1) =
      (S (G ⧸ upperSeries S G i)).comap (QuotientGroup.mk' (upperSeries S G i)) := by
  haveI hN : (upperSeries S G i).Normal := upperSeries_normal S hchar G i
  have hcore : (upperSeries S G i).normalCore = upperSeries S G i :=
    Subgroup.normalCore_eq_self _
  let e := QuotientGroup.quotientMulEquivOfEq hcore
  have hS := hmap e
  ext x
  change QuotientGroup.mk' (upperSeries S G i).normalCore x ∈
      S (G ⧸ (upperSeries S G i).normalCore) ↔
    QuotientGroup.mk' (upperSeries S G i) x ∈ S (G ⧸ upperSeries S G i)
  have he : e (QuotientGroup.mk' (upperSeries S G i).normalCore x) =
      QuotientGroup.mk' (upperSeries S G i) x := rfl
  rw [← he, ← hS]
  exact ⟨fun hx => ⟨_, hx, rfl⟩, fun ⟨y, hy, hye⟩ => e.injective hye ▸ hy⟩

theorem upperSeries_le_succ (S : ∀ (Q : Type) [Group Q], Subgroup Q)
    (hmap : ∀ {A B : Type} [Group A] [Group B] (e : A ≃* B), (S A).map e.toMonoidHom = S B)
    (hchar : ∀ (Q : Type) [Group Q], (S Q).Characteristic)
    (G : Type) [Group G] (i : ℕ) :
    upperSeries S G i ≤ upperSeries S G (i + 1) := by
  haveI := upperSeries_normal S hchar G i
  intro x hx
  rw [upperSeries_succ_eq S hmap hchar G i]
  change QuotientGroup.mk' (upperSeries S G i) x ∈ S _
  rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
  exact one_mem _

theorem upperSeries_mono (S : ∀ (Q : Type) [Group Q], Subgroup Q)
    (hmap : ∀ {A B : Type} [Group A] [Group B] (e : A ≃* B), (S A).map e.toMonoidHom = S B)
    (hchar : ∀ (Q : Type) [Group Q], (S Q).Characteristic)
    (G : Type) [Group G] {i j : ℕ} (hij : i ≤ j) :
    upperSeries S G i ≤ upperSeries S G j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (upperSeries_le_succ S hmap hchar G _)

theorem upperSeries_map_mulEquiv (S : ∀ (Q : Type) [Group Q], Subgroup Q)
    (hmap : ∀ {A B : Type} [Group A] [Group B] (e : A ≃* B), (S A).map e.toMonoidHom = S B)
    (hchar : ∀ (Q : Type) [Group Q], (S Q).Characteristic)
    {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    ∀ i : ℕ, (upperSeries S G i).map e.toMonoidHom = upperSeries S H i
  | 0 => by simp [upperSeries]
  | i + 1 => by
    have ih := upperSeries_map_mulEquiv S hmap hchar e i
    haveI hNG : (upperSeries S G i).Normal := upperSeries_normal S hchar G i
    haveI hNH : (upperSeries S H i).Normal := upperSeries_normal S hchar H i
    let qm : (G ⧸ upperSeries S G i) ≃* (H ⧸ upperSeries S H i) :=
      MulEquiv.ofBijective
        (QuotientGroup.map (upperSeries S G i) (upperSeries S H i) e.toMonoidHom
          (by intro x hx; rw [← ih]; exact ⟨x, hx, rfl⟩))
        ⟨by
          intro a b hab
          induction a using QuotientGroup.induction_on with
          | H x =>
            induction b using QuotientGroup.induction_on with
            | H y =>
              rw [QuotientGroup.eq]
              have hxy : e (x⁻¹ * y) ∈ upperSeries S H i := by
                have := (QuotientGroup.eq (s := upperSeries S H i)).mp hab
                simpa [map_mul, map_inv] using this
              rw [← ih] at hxy
              obtain ⟨z, hz, hze⟩ := hxy
              exact e.injective hze ▸ hz,
         by
          intro y
          induction y using QuotientGroup.induction_on with
          | H h => exact ⟨QuotientGroup.mk (e.symm h), by simp [QuotientGroup.map_mk]⟩⟩
    have hS : (S (G ⧸ upperSeries S G i)).map qm.toMonoidHom = S (H ⧸ upperSeries S H i) :=
      hmap qm
    ext h
    rw [upperSeries_succ_eq S hmap hchar H i]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [upperSeries_succ_eq S hmap hchar G i] at hg
      change QuotientGroup.mk' _ (e g) ∈ S _
      rw [← hS]
      exact ⟨QuotientGroup.mk' _ g, hg, rfl⟩
    · intro hh
      refine ⟨e.symm h, ?_, e.apply_symm_apply h⟩
      rw [upperSeries_succ_eq S hmap hchar G i]
      change QuotientGroup.mk' _ (e.symm h) ∈ S _
      have hmem : qm (QuotientGroup.mk' _ (e.symm h)) ∈
          (S (G ⧸ upperSeries S G i)).map qm.toMonoidHom := by
        rw [hS]
        have heq : qm (QuotientGroup.mk' _ (e.symm h)) = QuotientGroup.mk' _ h := by
          change QuotientGroup.mk' _ (e (e.symm h)) = _
          simp
        rw [heq]; exact hh
      obtain ⟨z, hz, hze⟩ := hmem
      exact qm.injective hze ▸ hz

theorem height_eq_of_mulEquiv (S : ∀ (Q : Type) [Group Q], Subgroup Q)
    (hmap : ∀ {A B : Type} [Group A] [Group B] (e : A ≃* B), (S A).map e.toMonoidHom = S B)
    (hchar : ∀ (Q : Type) [Group Q], (S Q).Characteristic)
    {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    height S G = height S H := by
  unfold height
  congr 1
  ext k
  change upperSeries S G k = ⊤ ↔ upperSeries S H k = ⊤
  rw [← upperSeries_map_mulEquiv S hmap hchar e k]
  constructor
  · intro hk; rw [hk, Subgroup.map_top_of_surjective _ e.surjective]
  · intro hk
    ext g
    simp only [Subgroup.mem_top, iff_true]
    have : e g ∈ (upperSeries S G k).map e.toMonoidHom := hk ▸ Subgroup.mem_top (e g)
    obtain ⟨x, hx, hxe⟩ := this
    exact e.injective hxe ▸ hx

theorem genFitting_map_mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    (genFitting G).map e.toMonoidHom = genFitting H := by
  have hisQS : ∀ {A B : Type} [Group A] [Group B] (f : A ≃* B),
      IsQuasisimple A → IsQuasisimple B := by
    intro A B _ _ f ⟨hperf, hsimp, a, b, hab⟩
    have hc : (Subgroup.center A).map f.toMonoidHom = Subgroup.center B := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change y ∈ Subgroup.center A at hy
        change f y ∈ Subgroup.center B
        rw [Subgroup.mem_center_iff] at hy ⊢
        intro z
        calc z * f y = f (f.symm z * y) := by simp
          _ = f (y * f.symm z) := by rw [hy (f.symm z)]
          _ = f y * z := by simp
      · intro hx
        change x ∈ Subgroup.center B at hx
        refine ⟨f.symm x, ?_, by simp⟩
        change f.symm x ∈ Subgroup.center A
        rw [Subgroup.mem_center_iff] at hx ⊢
        intro z; apply f.injective; simpa using hx (f z)
    let fq : (A ⧸ Subgroup.center A) ≃* (B ⧸ Subgroup.center B) :=
      MulEquiv.ofBijective
        (QuotientGroup.map _ _ f.toMonoidHom (by intro x hx; rw [← hc]; exact ⟨x, hx, rfl⟩))
        ⟨by
          intro x y hxy
          induction x using QuotientGroup.induction_on with
          | H u =>
            induction y using QuotientGroup.induction_on with
            | H v =>
              rw [QuotientGroup.eq]
              have huv : f (u⁻¹ * v) ∈ Subgroup.center B := by
                simpa [map_mul, map_inv] using (QuotientGroup.eq (s := Subgroup.center B)).mp hxy
              rw [← hc] at huv
              obtain ⟨z, hz, hze⟩ := huv
              exact f.injective hze ▸ hz,
         by
          intro y
          induction y using QuotientGroup.induction_on with
          | H u => exact ⟨QuotientGroup.mk (f.symm u), by simp [QuotientGroup.map_mk]⟩⟩
    have hcomm_map : (commutator A).map f.toMonoidHom = commutator B := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        rw [commutator_eq_closure] at hx
        change f x ∈ commutator B
        rw [commutator_eq_closure]
        refine Subgroup.closure_induction
          (p := fun y _ => f y ∈ Subgroup.closure {g : B | ∃ u v : B, ⁅u, v⁆ = g})
          ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨u, v, rfl⟩
          exact Subgroup.subset_closure ⟨f u, f v, by simp [map_commutatorElement]⟩
        · simp
        · intro u v _ _ hu hv; simpa [map_mul] using mul_mem hu hv
        · intro u _ hu; simpa [map_inv] using inv_mem hu
      · intro x hx
        rw [commutator_eq_closure] at hx
        refine Subgroup.closure_induction (p := fun y _ => y ∈ (commutator A).map f.toMonoidHom) ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨u, v, rfl⟩
          refine ⟨⁅f.symm u, f.symm v⁆, ?_, by simp [map_commutatorElement]⟩
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (f.symm u)) (Subgroup.mem_top (f.symm v))
        · exact one_mem _
        · intro u v _ _ hu hv; exact mul_mem hu hv
        · intro u _ hu; exact inv_mem hu
    refine ⟨⟨by rw [← hcomm_map, hperf.commutator_eq_top,
        Subgroup.map_top_of_surjective _ f.surjective]⟩,
      @mulEquiv_isSimpleGroup _ _ _ _ hsimp fq, ⟨fq a, fq b, fun hcomm =>
        hab (fq.injective (by simpa [map_mul] using hcomm))⟩⟩
  have hle : ∀ {A B : Type} [Group A] [Group B] (f : A ≃* B),
      (genFitting A).map f.toMonoidHom ≤ genFitting B := by
    intro A B _ _ f
    unfold genFitting
    rw [Subgroup.map_sup, fitting_map_mulEquiv f, mem_sSup_map_mulEquiv f]
    refine sup_le_sup_left (sSup_le ?_) _
    rintro _ ⟨H, ⟨hsn, hqs⟩, rfl⟩
    exact le_sSup ⟨hsn.map f.surjective, hisQS (Subgroup.equivMapOfInjective H f.toMonoidHom f.injective) hqs⟩
  refine le_antisymm (hle e) ?_
  calc genFitting H
      = ((genFitting H).map e.symm.toMonoidHom).map e.toMonoidHom := by
          rw [Subgroup.map_map]; ext x; simp
    _ ≤ (genFitting G).map e.toMonoidHom := Subgroup.map_mono (hle e.symm)

theorem genFitting_characteristic (G : Type) [Group G] : (genFitting G).Characteristic := by
  refine ⟨fun φ => ?_⟩
  have hmap : (genFitting G).map φ.toMonoidHom = genFitting G := genFitting_map_mulEquiv φ
  ext x
  change φ x ∈ genFitting G ↔ x ∈ genFitting G
  constructor
  · intro hx
    rw [← hmap] at hx
    obtain ⟨y, hy, hye⟩ := hx
    exact φ.injective hye ▸ hy
  · intro hx
    rw [← hmap]
    exact ⟨x, hx, rfl⟩

/-! Non-triviality of `fitting` (soluble) and `genFitting` (general) -/

theorem fitting_ne_bot_of_isSolvable_nontrivial (G : Type) [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] : fitting G ≠ ⊥ := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  have h0 : derivedSeries G 0 ≠ ⊥ := by
    rw [derivedSeries_zero]; exact top_ne_bot
  classical
  have hex_k : ∃ m, derivedSeries G m = ⊥ := ⟨n, hn⟩
  let k := Nat.find hex_k
  have hk_eq : derivedSeries G k = ⊥ := Nat.find_spec hex_k
  have hk_pos : 0 < k := by
    by_contra hk0
    push Not at hk0
    have : k = 0 := Nat.eq_zero_of_le_zero hk0
    rw [this] at hk_eq
    exact h0 hk_eq
  let m := k - 1
  have hm_succ : m + 1 = k := Nat.sub_add_cancel hk_pos
  have hm_ne : derivedSeries G m ≠ ⊥ := Nat.find_min hex_k (by omega)
  haveI hm_norm : (derivedSeries G m).Normal := inferInstance
  have hm_ab : ∀ x y : ↥(derivedSeries G m), x * y = y * x := by
    intro x y
    have hcomm : ⁅x.1, y.1⁆ ∈ derivedSeries G (m + 1) := by
      rw [derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator x.2 y.2
    rw [hm_succ, hk_eq, Subgroup.mem_bot] at hcomm
    apply Subtype.ext
    change x.1 * y.1 = y.1 * x.1
    rw [commutatorElement_def] at hcomm
    calc x.1 * y.1 = (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) * (y.1 * x.1) := by group
      _ = 1 * (y.1 * x.1) := by rw [hcomm]
      _ = y.1 * x.1 := one_mul _
  have hle : derivedSeries G m ≤ fitting G := le_fitting G _ (isNilpotent_of_mul_comm hm_ab)
  intro hbot
  exact hm_ne (le_bot_iff.mp (hbot ▸ hle))

theorem upperSeries_fitting_eq_top_of_eq_succ (K : Type) [Group K] [Finite K] [Group.IsSolvable K]
    (i : ℕ) (heq : upperSeries fitting K i = upperSeries fitting K (i + 1)) :
    upperSeries fitting K i = ⊤ := by
  haveI hN : (upperSeries fitting K i).Normal :=
    upperSeries_normal fitting fitting_characteristic K i
  by_contra hne
  haveI : Nontrivial (K ⧸ upperSeries fitting K i) :=
    QuotientGroup.nontrivial_iff.mpr hne
  have hFne : fitting (K ⧸ upperSeries fitting K i) ≠ ⊥ :=
    fitting_ne_bot_of_isSolvable_nontrivial _
  have hFbot : fitting (K ⧸ upperSeries fitting K i) = ⊥ := by
    ext y
    induction y using QuotientGroup.induction_on with
    | H x =>
      constructor
      · intro hx
        have hx1 : x ∈ upperSeries fitting K (i + 1) := by
          rw [upperSeries_succ_eq fitting fitting_map_mulEquiv fitting_characteristic K i]
          exact hx
        rw [← heq] at hx1
        exact (QuotientGroup.eq_one_iff x).mpr hx1
      · intro hy
        rw [Subgroup.mem_bot] at hy
        rw [hy]; exact one_mem _
  exact hFne hFbot

theorem exists_upperSeries_fitting_eq_top (K : Type) [Group K] [Finite K] [Group.IsSolvable K] :
    ∃ k : ℕ, upperSeries fitting K k = ⊤ := by
  by_contra hnone
  push Not at hnone
  have hstrict : ∀ i : ℕ, Nat.card ↥(upperSeries fitting K i) <
      Nat.card ↥(upperSeries fitting K (i + 1)) := by
    intro i
    have hle := upperSeries_le_succ fitting fitting_map_mulEquiv fitting_characteristic K i
    have hne : upperSeries fitting K i ≠ upperSeries fitting K (i + 1) := fun heq =>
      hnone i (upperSeries_fitting_eq_top_of_eq_succ K i heq)
    exact card_lt_card_of_lt (lt_of_le_of_ne hle hne)
  have hge : ∀ i : ℕ, i < Nat.card ↥(upperSeries fitting K i) := by
    intro i
    induction i with
    | zero => exact Nat.card_pos
    | succ i ih => exact Nat.lt_of_le_of_lt ih (hstrict i)
  have hbd : ∀ i : ℕ, Nat.card ↥(upperSeries fitting K i) ≤ Nat.card K :=
    fun i => Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)
  exact absurd (hge (Nat.card K)) (not_lt.mpr (hbd (Nat.card K)))

theorem fitting_map_le_of_isSubnormal {G : Type} [Group G] [Finite G]
    {K : Subgroup G} (hKsn : K.IsSubnormal) :
    (fitting K).map K.subtype ≤ fitting G := by
  induction hKsn with
  | top =>
    intro x ⟨y, hy, hye⟩
    have := fitting_map_mulEquiv (Subgroup.topEquiv (G := G))
    rw [← this]
    exact ⟨y, hy, hye⟩
  | step K L hKL hLsn hKN ih =>
    haveI : (K.subgroupOf L).Normal := hKN
    let FK_in_L : Subgroup L := (fitting K).map (Subgroup.inclusion hKL)
    haveI : FK_in_L.Normal := by
      let e : ↥K ≃* ↥(K.subgroupOf L) :=
        { toFun := fun x => ⟨⟨x.1, hKL x.2⟩, x.2⟩
          invFun := fun y => ⟨y.1.1, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      have heq : FK_in_L = (fitting (K.subgroupOf L)).map (K.subgroupOf L).subtype := by
        rw [← fitting_map_mulEquiv e, Subgroup.map_map]; rfl
      rw [heq]
      exact normal_map_subtype_of_char (fitting_characteristic _)
    haveI := fitting_isNilpotent K
    have hnil : Group.IsNilpotent FK_in_L :=
      isNilpotent_of_mulEquiv
        (Subgroup.equivMapOfInjective (fitting K) (Subgroup.inclusion hKL) (Subgroup.inclusion_injective hKL))
    have hle_FL : FK_in_L ≤ fitting L := le_fitting L FK_in_L hnil
    intro x ⟨y, hy, hye⟩
    apply ih
    exact ⟨⟨y.1, hKL y.2⟩, hle_FL ⟨y, hy, rfl⟩, hye⟩

theorem genFitting_ne_bot_of_nontrivial (Q : Type) [Group Q] [Finite Q] [Nontrivial Q] :
    genFitting Q ≠ ⊥ := by
  let P : ℕ → Prop := fun n =>
    ∃ H : Subgroup Q, H.IsSubnormal ∧ H ≠ ⊥ ∧ Nat.card ↥H = n
  have hex : ∃ n, P n := ⟨Nat.card Q, ⊤, Subgroup.IsSubnormal.top, top_ne_bot,
    Nat.card_congr Subgroup.topEquiv.toEquiv⟩
  classical
  let m := Nat.find hex
  obtain ⟨S, hSsn, hSne, hScard⟩ := Nat.find_spec hex
  haveI : Nontrivial ↥S := nontrivial_of_ne_bot hSne
  have hSsimp : IsSimpleGroup ↥S := by
    refine ⟨fun N hN => ?_⟩
    by_cases hNbot : N = ⊥
    · exact Or.inl hNbot
    · right
      have hNsn : (N.map S.subtype).IsSubnormal :=
        Subgroup.IsSubnormal.trans' hN.isSubnormal hSsn
      have hNne : N.map S.subtype ≠ ⊥ := by
        intro hbot
        apply hNbot
        ext x
        simp only [Subgroup.mem_bot]
        constructor
        · intro hx
          have : S.subtype x ∈ N.map S.subtype := ⟨x, hx, rfl⟩
          rw [hbot, Subgroup.mem_bot] at this
          exact Subtype.ext this
        · intro hx; rw [hx]; exact one_mem _
      have hge : m ≤ Nat.card ↥(N.map S.subtype) :=
        Nat.find_min' hex ⟨N.map S.subtype, hNsn, hNne, rfl⟩
      have heq_card : Nat.card ↥(N.map S.subtype) = Nat.card ↥N :=
        Nat.card_congr (Subgroup.equivMapOfInjective N S.subtype S.subtype_injective).symm.toEquiv
      have hcard_ge : Nat.card ↥S ≤ Nat.card ↥N := by
        rw [hScard]; exact heq_card ▸ hge
      exact Subgroup.eq_top_of_card_eq N (le_antisymm
        (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card N)) hcard_ge)
  have hSle : S ≤ genFitting Q := by
    by_cases hcomm : ∀ a b : ↥S, a * b = b * a
    · haveI : Group.IsNilpotent ↥S := isNilpotent_of_mul_comm hcomm
      have hFtop : fitting S = ⊤ := fitting_eq_top_of_isNilpotent S
      have hS_le_F : S ≤ fitting Q := by
        intro x hx
        apply fitting_map_le_of_isSubnormal hSsn
        exact ⟨⟨x, hx⟩, hFtop ▸ Subgroup.mem_top _, rfl⟩
      exact hS_le_F.trans le_sup_left
    · push Not at hcomm
      obtain ⟨a, b, hab⟩ := hcomm
      have hZbot : Subgroup.center ↥S = ⊥ := by
        rcases hSsimp.eq_bot_or_eq_top_of_normal _ (inferInstance : (Subgroup.center ↥S).Normal)
          with h | h
        · exact h
        · exfalso
          have ha : a ∈ Subgroup.center ↥S := h ▸ Subgroup.mem_top a
          exact hab (Subgroup.mem_center_iff.mp ha b).symm
      have hCtop : commutator ↥S = ⊤ := by
        rcases hSsimp.eq_bot_or_eq_top_of_normal _ (inferInstance : (commutator ↥S).Normal)
          with h | h
        · exfalso
          have hmem : ⁅a, b⁆ ∈ commutator ↥S :=
            Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
          rw [h, Subgroup.mem_bot, commutatorElement_def] at hmem
          apply hab
          calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
            _ = 1 * (b * a) := by rw [hmem]
            _ = b * a := one_mul _
        · exact h
      let eq : (↥S ⧸ Subgroup.center ↥S) ≃* ↥S :=
        (QuotientGroup.quotientMulEquivOfEq hZbot).trans QuotientGroup.quotientBot
      have hqs : IsQuasisimple ↥S := by
        refine ⟨⟨hCtop⟩, @mulEquiv_isSimpleGroup _ _ _ _ hSsimp eq.symm, eq.symm a, eq.symm b, ?_⟩
        intro he
        apply hab
        apply eq.symm.injective
        simpa [map_mul] using he
      exact (le_sSup (s := {H : Subgroup Q | H.IsSubnormal ∧ IsQuasisimple H}) ⟨hSsn, hqs⟩).trans le_sup_right
  intro hbot
  exact hSne (le_bot_iff.mp (hbot ▸ hSle))

theorem upperSeries_genFitting_eq_top_of_eq_succ (G : Type) [Group G] [Finite G]
    (i : ℕ) (heq : upperSeries genFitting G i = upperSeries genFitting G (i + 1)) :
    upperSeries genFitting G i = ⊤ := by
  haveI hN : (upperSeries genFitting G i).Normal :=
    upperSeries_normal genFitting genFitting_characteristic G i
  by_contra hne
  haveI : Nontrivial (G ⧸ upperSeries genFitting G i) :=
    QuotientGroup.nontrivial_iff.mpr hne
  have hFne : genFitting (G ⧸ upperSeries genFitting G i) ≠ ⊥ :=
    genFitting_ne_bot_of_nontrivial _
  have hFbot : genFitting (G ⧸ upperSeries genFitting G i) = ⊥ := by
    ext y
    induction y using QuotientGroup.induction_on with
    | H x =>
      constructor
      · intro hx
        have hx1 : x ∈ upperSeries genFitting G (i + 1) := by
          rw [upperSeries_succ_eq genFitting genFitting_map_mulEquiv genFitting_characteristic G i]
          exact hx
        rw [← heq] at hx1
        exact (QuotientGroup.eq_one_iff x).mpr hx1
      · intro hy
        rw [Subgroup.mem_bot] at hy
        rw [hy]; exact one_mem _
  exact hFne hFbot

theorem exists_upperSeries_genFitting_eq_top (G : Type) [Group G] [Finite G] :
    ∃ k : ℕ, upperSeries genFitting G k = ⊤ := by
  by_contra hnone
  push Not at hnone
  have hstrict : ∀ i : ℕ, Nat.card ↥(upperSeries genFitting G i) <
      Nat.card ↥(upperSeries genFitting G (i + 1)) := by
    intro i
    have hle := upperSeries_le_succ genFitting genFitting_map_mulEquiv genFitting_characteristic G i
    have hne : upperSeries genFitting G i ≠ upperSeries genFitting G (i + 1) := fun heq =>
      hnone i (upperSeries_genFitting_eq_top_of_eq_succ G i heq)
    exact card_lt_card_of_lt (lt_of_le_of_ne hle hne)
  have hge : ∀ i : ℕ, i < Nat.card ↥(upperSeries genFitting G i) := by
    intro i
    induction i with
    | zero => exact Nat.card_pos
    | succ i ih => exact Nat.lt_of_le_of_lt ih (hstrict i)
  have hbd : ∀ i : ℕ, Nat.card ↥(upperSeries genFitting G i) ≤ Nat.card G :=
    fun i => Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)
  exact absurd (hge (Nat.card G)) (not_lt.mpr (hbd (Nat.card G)))

/-! Step definitions -/

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    genFittingHeight G ≤ 2 →
    ∃ K : Subgroup G, Group.IsSolvable K ∧ genFittingHeight G = fittingHeight K

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (K : Subgroup G),
    Group.IsSolvable K → genFittingHeight G ≤ fittingHeight K →
    ∃ K' : Subgroup G, Group.IsSolvable K' ∧ genFittingHeight G = fittingHeight K'

def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    3 ≤ genFittingHeight G →
    ∃ K : Subgroup G, Group.IsSolvable K ∧ genFittingHeight G ≤ fittingHeight K

/-! Proof of H2 -/

theorem upperSeries_fitting_of_normal_le {K : Type} [Group K] [Finite K]
    (N : Subgroup K) [hN : N.Normal] :
    ∀ i : ℕ, (upperSeries fitting N i).map N.subtype = upperSeries fitting K i ⊓ N
  | 0 => by simp [upperSeries]
  | i + 1 => by
    have ih := upperSeries_fitting_of_normal_le N i
    haveI hNi : (upperSeries fitting N i).Normal :=
      upperSeries_normal fitting fitting_characteristic N i
    haveI hKi : (upperSeries fitting K i).Normal :=
      upperSeries_normal fitting fitting_characteristic K i
    have hsub : (upperSeries fitting N i).map N.subtype ≤ upperSeries fitting K i := by
      rw [ih]; exact inf_le_left
    let A : Subgroup K := upperSeries fitting K i
    let B : Subgroup (K ⧸ A) := N.map (QuotientGroup.mk' A)
    haveI hB_norm : B.Normal := Subgroup.Normal.map hN _ (QuotientGroup.mk'_surjective A)
    let f : ↥N →* ↥B := ((QuotientGroup.mk' A).comp N.subtype).codRestrict B
      (fun n => ⟨n.1, n.2, rfl⟩)
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, Subtype.ext rfl⟩
    have hf_ker : f.ker = upperSeries fitting N i := by
      ext n
      constructor
      · intro hn
        have h1 : QuotientGroup.mk' A n.1 = 1 := congrArg Subtype.val hn
        rw [QuotientGroup.mk'_apply] at h1
        have hmemA : n.1 ∈ A := (QuotientGroup.eq_one_iff n.1).mp h1
        have hmem : n.1 ∈ (upperSeries fitting N i).map N.subtype := by
          rw [ih]; exact ⟨hmemA, n.2⟩
        obtain ⟨m, hm, hme⟩ := hmem
        exact Subtype.ext hme ▸ hm
      · intro hn
        apply Subtype.ext
        change QuotientGroup.mk' A n.1 = 1
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact hsub ⟨n, hn, rfl⟩
    let eq : (↥N ⧸ upperSeries fitting N i) ≃* ↥B :=
      (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
    have hfit_eq : (fitting (↥N ⧸ upperSeries fitting N i)).map eq.toMonoidHom =
        (fitting (K ⧸ A)).subgroupOf B := by
      rw [fitting_map_mulEquiv eq, fitting_of_normal (K ⧸ A) B]
    ext k
    rw [upperSeries_succ_eq fitting fitting_map_mulEquiv fitting_characteristic K i]
    constructor
    · rintro ⟨n, hn, rfl⟩
      rw [upperSeries_succ_eq fitting fitting_map_mulEquiv fitting_characteristic N i] at hn
      refine ⟨?_, n.2⟩
      change QuotientGroup.mk' A n.1 ∈ fitting (K ⧸ A)
      have hmem : eq (QuotientGroup.mk' _ n) ∈
          (fitting (↥N ⧸ upperSeries fitting N i)).map eq.toMonoidHom :=
        ⟨QuotientGroup.mk' _ n, hn, rfl⟩
      rw [hfit_eq] at hmem
      exact hmem
    · rintro ⟨hkF, hkN⟩
      refine ⟨⟨k, hkN⟩, ?_, rfl⟩
      rw [upperSeries_succ_eq fitting fitting_map_mulEquiv fitting_characteristic N i]
      change QuotientGroup.mk' _ ⟨k, hkN⟩ ∈ fitting (↥N ⧸ upperSeries fitting N i)
      have hmem : eq (QuotientGroup.mk' _ ⟨k, hkN⟩) ∈ (fitting (K ⧸ A)).subgroupOf B := hkF
      rw [← hfit_eq] at hmem
      obtain ⟨z, hz, hze⟩ := hmem
      exact eq.injective hze ▸ hz

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_kourovka_19_82_generalized_fitting_height.main := by
  intro h1 h2 h3 G _ _
  by_cases h : genFittingHeight G ≤ 2
  · exact h1 G h
  · obtain ⟨K, hKsol, hKge⟩ := h3 G (by omega)
    exact h2 G K hKsol hKge

end OMA.R_kourovka_19_82_generalized_fitting_height_R1
