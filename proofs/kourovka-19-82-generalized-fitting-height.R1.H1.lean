import OMAReductions.R_kourovka_19_82_generalized_fitting_height_R1
import Mathlib

-- Proof of step kourovka-19-82-generalized-fitting-height.R1.H1:
-- every finite group with genFittingHeight G <= 2 has a soluble subgroup of equal height.
-- Uses a self-contained proof of Schmidt's theorem (every finite non-nilpotent group contains
-- a soluble non-nilpotent subgroup) via maximal-subgroup TI counting.
-- Credit: @bigdegenenergy

open OMA.S_kourovka_19_82_generalized_fitting_height
open OMA.R_kourovka_19_82_generalized_fitting_height_R1
open scoped commutatorElement

private theorem h2_trim : H2 := by
  intro G _ _ K hKsol hle
  let m := genFittingHeight G
  let N : Subgroup K := upperSeries fitting K m
  haveI hN_norm : N.Normal := upperSeries_normal fitting fitting_characteristic K m
  let K' : Subgroup G := N.map K.subtype
  haveI : Group.IsSolvable K := hKsol
  haveI : Group.IsSolvable ↥N := inferInstance
  haveI : Group.IsSolvable ↥K' :=
    isSolvable_of_mulEquiv (Subgroup.equivMapOfInjective N K.subtype K.subtype_injective)
  refine ⟨K', inferInstance, ?_⟩
  have hKm_top : upperSeries fitting N m = ⊤ := by
    have h := upperSeries_fitting_of_normal_le N m
    ext n
    simp only [Subgroup.mem_top, iff_true]
    have : n.1 ∈ (upperSeries fitting N m).map N.subtype := by
      rw [h]; exact ⟨n.2, n.2⟩
    obtain ⟨x, hx, hxe⟩ := this
    exact Subtype.ext hxe ▸ hx
  have hN_lt : ∀ i < m, upperSeries fitting N i ≠ ⊤ := by
    intro i hi htop
    have h := upperSeries_fitting_of_normal_le N i
    rw [htop] at h
    have heq_sub : N ≤ upperSeries fitting K i := by
      intro x hx
      have : x ∈ (⊤ : Subgroup ↥N).map N.subtype := ⟨⟨x, hx⟩, Subgroup.mem_top _, rfl⟩
      rw [h] at this
      exact this.1
    have h1 : upperSeries fitting K (i + 1) ≤ N :=
      upperSeries_mono fitting fitting_map_mulEquiv fitting_characteristic K (by omega : i + 1 ≤ m)
    have h2 : upperSeries fitting K i = upperSeries fitting K (i + 1) :=
      le_antisymm (upperSeries_le_succ fitting fitting_map_mulEquiv fitting_characteristic K i) (h1.trans heq_sub)
    have htopK : upperSeries fitting K i = ⊤ :=
      upperSeries_fitting_eq_top_of_eq_succ K i h2
    have hfh_le : fittingHeight K ≤ i := Nat.sInf_le htopK
    omega
  have hfhN : fittingHeight N = m := by
    unfold fittingHeight height
    refine le_antisymm (Nat.sInf_le hKm_top) ?_
    refine le_csInf ⟨m, hKm_top⟩ ?_
    intro k hk
    by_contra hlt
    push Not at hlt
    exact hN_lt k hlt hk
  have hfh_eq : fittingHeight K' = fittingHeight N :=
    height_eq_of_mulEquiv fitting fitting_map_mulEquiv fitting_characteristic
      (Subgroup.equivMapOfInjective N K.subtype K.subtype_injective).symm
  omega

/-! Proof of H1 (Schmidt's theorem + base cases) -/

theorem exists_solvable_not_nilpotent : ∀ (n : ℕ) (G : Type) [Group G] [Finite G],
    Nat.card G = n → ¬ Group.IsNilpotent G →
    ∃ K : Subgroup G, Group.IsSolvable K ∧ ¬ Group.IsNilpotent K := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard hnotnil
    haveI : Nontrivial G := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hnotnil inferInstance
    by_cases hprop : ∃ H : Subgroup G, H < ⊤ ∧ ¬ Group.IsNilpotent H
    · obtain ⟨H, hHlt, hHnotnil⟩ := hprop
      have hHcard : Nat.card ↥H < n := by
        rw [← hcard]
        calc Nat.card ↥H < Nat.card ↥(⊤ : Subgroup G) := card_lt_card_of_lt hHlt
          _ = Nat.card G := Nat.card_congr Subgroup.topEquiv.toEquiv
      obtain ⟨K', hK'sol, hK'notnil⟩ := ih (Nat.card ↥H) hHcard ↥H rfl hHnotnil
      refine ⟨K'.map H.subtype, ?_, ?_⟩
      · haveI := hK'sol
        exact isSolvable_of_mulEquiv (Subgroup.equivMapOfInjective K' H.subtype H.subtype_injective)
      · intro hnil
        haveI := hnil
        exact hK'notnil
          (isNilpotent_of_mulEquiv (Subgroup.equivMapOfInjective K' H.subtype H.subtype_injective).symm)
    · push Not at hprop
      by_cases hnorm : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤
      · obtain ⟨N, hNn, hNbot, hNtop⟩ := hnorm
        haveI := hNn
        haveI : Group.IsNilpotent N := hprop N (lt_top_iff_ne_top.mpr hNtop)
        haveI : Group.IsSolvable N := inferInstance
        by_cases hQnil : Group.IsNilpotent (G ⧸ N)
        · haveI := hQnil
          haveI : Group.IsSolvable (G ⧸ N) := inferInstance
          haveI : Group.IsSolvable G :=
            (Group.isSolvable_iff_subgroup_quotient N).mpr ⟨inferInstance, inferInstance⟩
          exact ⟨⊤, inferInstance, fun h => hnotnil (isNilpotent_of_mulEquiv Subgroup.topEquiv)⟩
        · have hQcard : Nat.card (G ⧸ N) < n := by
            rw [← hcard, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
            have hNgt : 1 < Nat.card ↥N := by
              haveI : Nontrivial ↥N := nontrivial_of_ne_bot hNbot
              exact Finite.one_lt_card
            exact lt_mul_of_one_lt_right Nat.card_pos hNgt
          obtain ⟨Kbar, hKbarsol, hKbarnotnil⟩ := ih _ hQcard (G ⧸ N) rfl hQnil
          let K : Subgroup G := Kbar.comap (QuotientGroup.mk' N)
          let f : ↥K →* ↥Kbar := ((QuotientGroup.mk' N).comp K.subtype).codRestrict Kbar
            (fun k => k.2)
          have hf_surj : Function.Surjective f := by
            rintro ⟨y, hy⟩
            induction y using QuotientGroup.induction_on with
            | H x => exact ⟨⟨x, hy⟩, Subtype.ext rfl⟩
          haveI : Group.IsSolvable ↥Kbar := hKbarsol
          have hker_sol : Group.IsSolvable f.ker := by
            have hle : f.ker.map K.subtype ≤ N := by
              rintro _ ⟨k, hk, rfl⟩
              exact (QuotientGroup.eq_one_iff k.1).mp (congrArg Subtype.val hk)
            have hinj : Function.Injective
                ((Subgroup.inclusion hle).comp
                  (Subgroup.equivMapOfInjective f.ker K.subtype K.subtype_injective).toMonoidHom) :=
              (Subgroup.inclusion_injective hle).comp
                (Subgroup.equivMapOfInjective f.ker K.subtype K.subtype_injective).injective
            exact Group.isSolvable_of_isSolvable_injective hinj
          haveI : Group.IsSolvable ↥K := by
            haveI := hker_sol
            haveI : Group.IsSolvable (↥K ⧸ f.ker) :=
              isSolvable_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).symm
            exact (Group.isSolvable_iff_subgroup_quotient f.ker).mpr ⟨inferInstance, inferInstance⟩
          refine ⟨K, inferInstance, fun hKnil => hKbarnotnil ?_⟩
          haveI := hKnil
          exact isNilpotent_of_surjective' f hf_surj
      · -- G is a finite non-abelian simple group all of whose proper subgroups are nilpotent.
        push Not at hnorm
        have hsimp : IsSimpleGroup G := ⟨fun N hN => by
          by_cases hbot : N = ⊥
          · exact Or.inl hbot
          · exact Or.inr (hnorm N hN hbot)⟩
        have hnotcyc : ∀ g : G, Subgroup.zpowers g ≠ ⊤ := by
          intro g hg
          exact hnotnil (isNilpotent_of_mul_comm fun a b => by
            obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg ▸ Subgroup.mem_top a)
            obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg ▸ Subgroup.mem_top b)
            rw [← zpow_add, add_comm, zpow_add])
        have hex_max : ∀ H : Subgroup G, H < ⊤ → ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M := by
          intro H hH
          let P : ℕ → Prop := fun k => ∃ M : Subgroup G, M < ⊤ ∧ H ≤ M ∧ Nat.card ↥M = k
          classical
          have hbd : ∀ k, P k → k < n := by
            rintro k ⟨M, hMlt, _, rfl⟩
            rw [← hcard]
            calc Nat.card ↥M < Nat.card ↥(⊤ : Subgroup G) := card_lt_card_of_lt hMlt
              _ = Nat.card G := Nat.card_congr Subgroup.topEquiv.toEquiv
          let s : Finset ℕ := (Finset.range n).filter (fun k => P k)
          have hsne : s.Nonempty :=
            ⟨Nat.card ↥H, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (hbd _ ⟨H, hH, le_rfl, rfl⟩), H, hH, le_rfl, rfl⟩⟩
          obtain ⟨M, hMlt, hHM, hMcard⟩ :=
            (Finset.mem_filter.mp (Finset.max'_mem s hsne)).2
          refine ⟨M, ⟨hMlt.ne, fun L hML => ?_⟩, hHM⟩
          by_contra hLne
          have hLlt : L < ⊤ := lt_top_iff_ne_top.mpr hLne
          have hLmem : Nat.card ↥L ∈ s :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (hbd _ ⟨L, hLlt, hHM.trans hML.le, rfl⟩),
                L, hLlt, hHM.trans hML.le, rfl⟩
          have hle : Nat.card ↥L ≤ s.max' hsne := Finset.le_max' s _ hLmem
          have hlt' : s.max' hsne < Nat.card ↥L := hMcard ▸ card_lt_card_of_lt hML
          omega
        have hmax_card : ∀ M : Subgroup G, IsCoatom M → 2 ≤ Nat.card ↥M := by
          intro M hM
          by_contra hlt
          push Not at hlt
          have h1 : Nat.card ↥M = 1 := by have := Nat.card_pos (α := ↥M); omega
          have hbot : M = ⊥ := Subgroup.eq_bot_of_card_eq M h1
          obtain ⟨g, hg⟩ := exists_ne (1 : G)
          have hz_ne : Subgroup.zpowers g ≠ ⊥ := fun hb =>
            hg (Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_zpowers g))
          exact hnotcyc g (hM.2 _ (lt_of_le_of_ne (hbot ▸ bot_le) (hbot ▸ hz_ne.symm)))
        have hmax_inter : ∀ M N : Subgroup G, IsCoatom M → IsCoatom N → M ≠ N → M ⊓ N = ⊥ := by
          intro M N hM hN hMN
          let Q : ℕ → Prop := fun k => ∃ A B : Subgroup G, IsCoatom A ∧ IsCoatom B ∧ A ≠ B ∧
            Nat.card ↥(A ⊓ B) = k
          classical
          let t : Finset ℕ := (Finset.range (n + 1)).filter (fun k => Q k)
          have ht_mem : ∀ A B : Subgroup G, IsCoatom A → IsCoatom B → A ≠ B →
              Nat.card ↥(A ⊓ B) ∈ t := fun A B hA hB hAB =>
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
              have : Nat.card ↥(A ⊓ B) ≤ Nat.card G :=
                Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)
              omega), A, B, hA, hB, hAB, rfl⟩
          have htne : t.Nonempty := ⟨Nat.card ↥(M ⊓ N), ht_mem M N hM hN hMN⟩
          obtain ⟨M0, N0, hM0, hN0, hM0N0, hdm⟩ :=
            (Finset.mem_filter.mp (Finset.max'_mem t htne)).2
          have hdm1 : t.max' htne = 1 := by
            by_contra hdne1
            have hDne : M0 ⊓ N0 ≠ ⊥ := fun hb => hdne1 (by
              rw [← hdm, hb]; exact Subgroup.card_bot)
            let D : Subgroup G := M0 ⊓ N0
            have hDltM : D < M0 := lt_of_le_of_ne inf_le_left fun heq => by
              have hle : M0 ≤ N0 := heq.symm.trans_le inf_le_right
              exact hN0.1 (hM0.2 N0 (lt_of_le_of_ne hle hM0N0))
            have hDltN : D < N0 := lt_of_le_of_ne inf_le_right fun heq => by
              have hle : N0 ≤ M0 := heq.symm.trans_le inf_le_left
              exact hM0.1 (hN0.2 M0 (lt_of_le_of_ne hle hM0N0.symm))
            have hD_lt_norm : ∀ A : Subgroup G, IsCoatom A → D < A →
                D < A ⊓ Subgroup.normalizer (D : Set G) := by
              intro A hA hDA
              haveI : Group.IsNilpotent ↥A := hprop A (lt_top_iff_ne_top.mpr hA.1)
              have hnc : NormalizerCondition ↥A := Group.normalizerCondition_of_isNilpotent
              have hDsub : D.subgroupOf A < ⊤ := by
                rw [lt_top_iff_ne_top]
                intro ht
                apply hDA.2
                intro x hx
                have hmem : (⟨x, hx⟩ : ↥A) ∈ D.subgroupOf A := ht ▸ Subgroup.mem_top _
                exact hmem
              obtain ⟨x, hxN, hxD⟩ := SetLike.exists_of_lt (hnc (D.subgroupOf A) hDsub)
              have hx_normG : x.1 ∈ Subgroup.normalizer (D : Set G) := by
                intro d
                constructor
                · intro hd
                  exact (hxN ⟨d, hDA.le hd⟩).mp hd
                · intro hd
                  have hd' : x.1⁻¹ * (x.1 * d * x.1⁻¹) * x.1 = d := by group
                  have hxinv_N : x⁻¹ ∈ Subgroup.normalizer (D.subgroupOf A : Set ↥A) :=
                    inv_mem hxN
                  have hconj := (hxinv_N ⟨x.1 * d * x.1⁻¹, hDA.le hd⟩).mp hd
                  have : (x⁻¹ : ↥A).1 * (x.1 * d * x.1⁻¹) * ((x⁻¹ : ↥A).1)⁻¹ = d := by
                    show x.1⁻¹ * (x.1 * d * x.1⁻¹) * (x.1⁻¹)⁻¹ = d; group
                  exact (this ▸ hconj : d ∈ D)
              refine lt_of_le_of_ne (le_inf hDA.le Subgroup.le_normalizer) fun heq => ?_
              have : x.1 ∈ D := heq ▸ ⟨x.2, hx_normG⟩
              exact hxD this
            have hNG_ne_top : Subgroup.normalizer (D : Set G) ≠ ⊤ := by
              intro htop
              have hDn : D.Normal := Subgroup.normalizer_eq_top_iff.mp htop
              rcases hsimp.eq_bot_or_eq_top_of_normal D hDn with h | h
              · exact hDne h
              · exact hM0.1 (top_unique (h ▸ (inf_le_left : D ≤ M0)))
            obtain ⟨L, hL, hNG_le_L⟩ := hex_max _ (lt_top_iff_ne_top.mpr hNG_ne_top)
            have hLM : L = M0 := by
              by_contra hne
              have hltML : D < M0 ⊓ L :=
                lt_of_lt_of_le (hD_lt_norm M0 hM0 hDltM) (inf_le_inf_left M0 hNG_le_L)
              have hle : Nat.card ↥(M0 ⊓ L) ≤ t.max' htne :=
                Finset.le_max' t _ (ht_mem M0 L hM0 hL (Ne.symm hne))
              have hlt' : t.max' htne < Nat.card ↥(M0 ⊓ L) :=
                hdm ▸ card_lt_card_of_lt hltML
              omega
            have hLN : L = N0 := by
              by_contra hne
              have hltNL : D < N0 ⊓ L :=
                lt_of_lt_of_le (hD_lt_norm N0 hN0 hDltN) (inf_le_inf_left N0 hNG_le_L)
              have hle : Nat.card ↥(N0 ⊓ L) ≤ t.max' htne :=
                Finset.le_max' t _ (ht_mem N0 L hN0 hL (Ne.symm hne))
              have hlt' : t.max' htne < Nat.card ↥(N0 ⊓ L) :=
                hdm ▸ card_lt_card_of_lt hltNL
              omega
            exact hM0N0 (hLM.symm.trans hLN)
          have hle1 : Nat.card ↥(M ⊓ N) ≤ 1 := hdm1 ▸ Finset.le_max' t _ (ht_mem M N hM hN hMN)
          exact Subgroup.eq_bot_of_card_eq _ (le_antisymm hle1 Nat.card_pos)
        -- Every maximal subgroup is self-normalizing.
        have hself_norm : ∀ M : Subgroup G, IsCoatom M → Subgroup.normalizer (M : Set G) = M := by
          intro M hM
          by_contra hne
          have htop : Subgroup.normalizer (M : Set G) = ⊤ :=
            hM.2 _ (lt_of_le_of_ne Subgroup.le_normalizer (Ne.symm hne))
          have hMn : M.Normal := Subgroup.normalizer_eq_top_iff.mp htop
          rcases hsimp.eq_bot_or_eq_top_of_normal M hMn with h | h
          · have := hmax_card M hM; rw [h, Subgroup.card_bot] at this; omega
          · exact hM.1 h
        -- Helper: conjugating a subgroup by g preserves IsCoatom and cardinality.
        let conjSub (g : G) (M : Subgroup G) : Subgroup G := M.map (MulAut.conj g).toMonoidHom
        have hconj_max : ∀ g M, IsCoatom M → IsCoatom (conjSub g M) := by
          intro g M hM
          refine ⟨fun ht => hM.1 ?_, fun L hL => ?_⟩
          · ext x
            simp only [Subgroup.mem_top, iff_true]
            have : g * x * g⁻¹ ∈ conjSub g M := ht ▸ Subgroup.mem_top _
            obtain ⟨y, hy, hye⟩ := this
            exact (MulAut.conj g).injective hye ▸ hy
          · let L' := L.map (MulAut.conj g⁻¹).toMonoidHom
            have hML' : M < L' := by
              refine lt_of_le_of_ne ?_ ?_
              · intro x hx
                refine ⟨g * x * g⁻¹, hL.le ⟨x, hx, rfl⟩, ?_⟩
                change g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x; group
              · intro heq
                apply hL.2
                intro y hy
                have : g⁻¹ * y * g ∈ M := heq ▸ ⟨y, hy, by change g⁻¹ * y * (g⁻¹)⁻¹ = _; group⟩
                exact ⟨g⁻¹ * y * g, this, by change g * (g⁻¹ * y * g) * g⁻¹ = y; group⟩
            have ht' : L' = ⊤ := hM.2 L' hML'
            ext y
            simp only [Subgroup.mem_top, iff_true]
            have : g⁻¹ * y * g ∈ L' := ht' ▸ Subgroup.mem_top _
            obtain ⟨z, hz, hze⟩ := this
            have : z = y := by
              change g⁻¹ * z * (g⁻¹)⁻¹ = g⁻¹ * y * g at hze
              have := congrArg (fun w => g * w * g⁻¹) hze
              simpa [mul_assoc] using this
            exact this ▸ hz
        -- Count non-identity elements in conjugates of maximal subgroups:
        -- For each maximal subgroup M, its distinct conjugates are indexed by G ⧸ M,
        -- so the union of (M^g \ {1}) over g has cardinality M.index * (|M| - 1) = |G| - M.index!
        classical
        letI : Fintype G := Fintype.ofFinite G
        let classSet (M : Subgroup G) : Finset G :=
          Finset.univ.filter (fun x : G => x ≠ 1 ∧ ∃ g : G, x ∈ conjSub g M)
        have hclass_card : ∀ M : Subgroup G, IsCoatom M →
            (classSet M).card = Nat.card G - M.index := by
          intro M hM
          -- Bijection between (classSet M) and (G ⧸ M) × {m : ↥M // m ≠ 1}.
          let S_ne := {m : ↥M // m ≠ 1}
          have hcard_prod : Fintype.card ((G ⧸ M) × S_ne) = Nat.card G - M.index := by
            rw [Fintype.card_prod]
            have h1 : Fintype.card (G ⧸ M) = M.index := by
              rw [← Nat.card_eq_fintype_card]; rfl
            have h2 : Fintype.card S_ne = Nat.card ↥M - 1 := by
              rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.card_eq_fintype_card]
            rw [h1, h2, Nat.mul_sub_left_distrib, mul_one, Subgroup.index_mul_card]
          rw [← hcard_prod]
          -- Use `Quotient.out` on G ⧸ M.
          let ψ : (G ⧸ M) × S_ne → G := fun p => p.1.out * p.2.1.1 * p.1.out⁻¹
          have hψ_mem : ∀ p, ψ p ∈ classSet M := by
            intro p
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, p.1.out, p.2.1.1, p.2.1.2, rfl⟩
            intro h1
            apply p.2.2
            apply Subtype.ext
            have h1' : p.1.out * p.2.1.1 * p.1.out⁻¹ = 1 := h1
            calc p.2.1.1 = p.1.out⁻¹ * (p.1.out * p.2.1.1 * p.1.out⁻¹) * p.1.out := by group
              _ = p.1.out⁻¹ * 1 * p.1.out := by rw [h1']
              _ = 1 := by group
          have hψ_inj : Function.Injective ψ := by
            rintro ⟨q1, ⟨m1, hm1⟩⟩ ⟨q2, ⟨m2, hm2⟩⟩ heq
            have hne1 : ψ (q1, ⟨m1, hm1⟩) ≠ 1 := (Finset.mem_filter.mp (hψ_mem _)).2.1
            have hsame : conjSub q1.out M = conjSub q2.out M := by
              by_contra hdiff
              have hbot := hmax_inter _ _ (hconj_max q1.out M hM) (hconj_max q2.out M hM) hdiff
              have hmem : ψ (q1, ⟨m1, hm1⟩) ∈ conjSub q1.out M ⊓ conjSub q2.out M :=
                ⟨⟨m1, m1.2, rfl⟩, heq ▸ ⟨m2, m2.2, rfl⟩⟩
              rw [hbot, Subgroup.mem_bot] at hmem
              exact hne1 hmem
            have hqeq : q1 = q2 := by
              have hnorm : q2.out⁻¹ * q1.out ∈ Subgroup.normalizer (M : Set G) := by
                intro x
                constructor
                · intro hx
                  have : q1.out * x * q1.out⁻¹ ∈ conjSub q2.out M := hsame ▸ ⟨x, hx, rfl⟩
                  obtain ⟨y, hy, hye⟩ := this
                  have : y = q2.out⁻¹ * q1.out * x * (q2.out⁻¹ * q1.out)⁻¹ := by
                    change q2.out * y * q2.out⁻¹ = q1.out * x * q1.out⁻¹ at hye
                    have := congrArg (fun w => q2.out⁻¹ * w * q2.out) hye
                    simpa [mul_assoc] using this
                  exact this ▸ hy
                · intro hx
                  have : q2.out * (q2.out⁻¹ * q1.out * x * (q2.out⁻¹ * q1.out)⁻¹) * q2.out⁻¹ ∈
                      conjSub q1.out M := hsame.symm ▸ ⟨_, hx, rfl⟩
                  obtain ⟨y, hy, hye⟩ := this
                  have : y = x := by
                    change q1.out * y * q1.out⁻¹ = _ at hye
                    have := congrArg (fun w => q1.out⁻¹ * w * q1.out) hye
                    simpa [mul_assoc] using this
                  exact this ▸ hy
              rw [hself_norm M hM] at hnorm
              have hq : QuotientGroup.mk (s := M) q2.out = QuotientGroup.mk (s := M) q1.out :=
                QuotientGroup.eq.mpr hnorm
              have ho2 : QuotientGroup.mk (s := M) q2.out = q2 := Quotient.out_eq q2
              have ho1 : QuotientGroup.mk (s := M) q1.out = q1 := Quotient.out_eq q1
              rw [ho2, ho1] at hq
              exact hq.symm
            subst hqeq
            have hmeq : m1 = m2 := by
              apply Subtype.ext
              change q1.out * m1.1 * q1.out⁻¹ = q1.out * m2.1 * q1.out⁻¹ at heq
              have := congrArg (fun w => q1.out⁻¹ * w * q1.out) heq
              simpa [mul_assoc] using this
            subst hmeq
            rfl
          have hψ_surj : ∀ x ∈ classSet M, ∃ p, ψ p = x := by
            intro x hx
            obtain ⟨_, hxne, g, m, hm, rfl⟩ := Finset.mem_filter.mp hx
            let q : G ⧸ M := (g : G ⧸ M)
            have hmemM : q.out⁻¹ * g ∈ M := by
              have : (q.out : G ⧸ M) = (g : G ⧸ M) := Quotient.out_eq q
              exact QuotientGroup.eq.mp this
            let m' : ↥M := ⟨(q.out⁻¹ * g) * m * (q.out⁻¹ * g)⁻¹,
              mul_mem (mul_mem hmemM hm) (inv_mem hmemM)⟩
            have hm'ne : m' ≠ 1 := by
              intro h1
              have : m'.1 = 1 := congrArg Subtype.val h1
              have hm1 : m = 1 := by
                have := congrArg (fun w => (q.out⁻¹ * g)⁻¹ * w * (q.out⁻¹ * g)) this
                simpa [m', mul_assoc] using this
              apply hxne
              change g * m * g⁻¹ = 1
              rw [hm1]; group
            refine ⟨(q, ⟨m', hm'ne⟩), ?_⟩
            change q.out * ((q.out⁻¹ * g) * m * (q.out⁻¹ * g)⁻¹) * q.out⁻¹ = g * m * g⁻¹
            group
          have hcard_eq : (classSet M).card = (Finset.univ.image ψ).card := by
            congr 1
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨hψ_surj x, fun ⟨p, hp⟩ => hp ▸ hψ_mem p⟩
          rw [hcard_eq, Finset.card_image_of_injective _ hψ_inj, Finset.card_univ]
        -- Since any maximal subgroup exists and |classSet M| ≥ |G|/2, any two distinct
        -- maximal conjugacy classes would give |classSet M1| + |classSet M2| ≥ |G| > |G| - 1!
        obtain ⟨g0, hg0⟩ := exists_ne (1 : G)
        have hz0 : Subgroup.zpowers g0 < ⊤ := lt_top_iff_ne_top.mpr (hnotcyc g0)
        obtain ⟨M1, hM1, _⟩ := hex_max _ hz0
        have hM1_ge : Nat.card G ≤ 2 * (classSet M1).card := by
          rw [hclass_card M1 hM1]
          have h2 := hmax_card M1 hM1
          have hmul : M1.index * Nat.card ↥M1 = Nat.card G := Subgroup.index_mul_card M1
          have hle : M1.index ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card M1)
          have h1 : 2 * M1.index ≤ Nat.card G := by nlinarith
          omega
        -- Every non-identity element belongs to classSet M1!
        have hall_in_M1 : ∀ g : G, g ≠ 1 → g ∈ classSet M1 := by
          intro g hg
          by_contra hnot
          obtain ⟨M2, hM2, hgM2⟩ := hex_max _ (lt_top_iff_ne_top.mpr (hnotcyc g))
          have hdisj : Disjoint (classSet M1) (classSet M2) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            obtain ⟨_, hxne, g1, hx1'⟩ := Finset.mem_filter.mp hx1
            obtain ⟨_, _, g2, hx2'⟩ := Finset.mem_filter.mp hx2
            have heq : conjSub g1 M1 = conjSub g2 M2 := by
              by_contra hdiff
              have hbot := hmax_inter _ _ (hconj_max g1 M1 hM1) (hconj_max g2 M2 hM2) hdiff
              have hmem : x ∈ conjSub g1 M1 ⊓ conjSub g2 M2 := ⟨hx1', hx2'⟩
              rw [hbot, Subgroup.mem_bot] at hmem
              exact hxne hmem
            -- Then g ∈ classSet M1 because g ∈ M2 = conjSub (g2⁻¹ * g1) M1!
            apply hnot
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, g2⁻¹ * g1, ?_⟩
            have hmem : g2 * g * g2⁻¹ ∈ conjSub g1 M1 := heq ▸ ⟨g, hgM2 (Subgroup.mem_zpowers g), rfl⟩
            obtain ⟨y, hy, hye⟩ := hmem
            refine ⟨y, hy, ?_⟩
            change (g2⁻¹ * g1) * y * (g2⁻¹ * g1)⁻¹ = g
            change g1 * y * g1⁻¹ = g2 * g * g2⁻¹ at hye
            have := congrArg (fun w => g2⁻¹ * w * g2) hye
            simpa [mul_assoc] using this
          have hM2_ge : Nat.card G ≤ 2 * (classSet M2).card := by
            rw [hclass_card M2 hM2]
            have h2 := hmax_card M2 hM2
            have hmul : M2.index * Nat.card ↥M2 = Nat.card G := Subgroup.index_mul_card M2
            have hle : M2.index ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card M2)
            have h1 : 2 * M2.index ≤ Nat.card G := by nlinarith
            omega
          have hunion_sub : (classSet M1 ∪ classSet M2) ⊆ Finset.univ.erase (1 : G) := by
            intro x hx
            rcases Finset.mem_union.mp hx with h1 | h2
            · exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp h1).2.1, Finset.mem_univ x⟩
            · exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp h2).2.1, Finset.mem_univ x⟩
          have hcard_le : (classSet M1).card + (classSet M2).card ≤ Nat.card G - 1 := by
            calc (classSet M1).card + (classSet M2).card
                = (classSet M1 ∪ classSet M2).card := (Finset.card_union_of_disjoint hdisj).symm
              _ ≤ (Finset.univ.erase (1 : G)).card := Finset.card_le_card hunion_sub
              _ = Nat.card G - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                    Nat.card_eq_fintype_card]
          have hposG : 0 < Nat.card G := Nat.card_pos
          omega
        -- Therefore |classSet M1| = |G| - 1, so M1.index = 1, so M1 = ⊤! Contradiction!
        have hfull : classSet M1 = Finset.univ.erase (1 : G) := by
          ext x
          constructor
          · intro hx; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.1, Finset.mem_univ x⟩
          · intro hx; exact hall_in_M1 x (Finset.mem_erase.mp hx).1
        have hidx1 : M1.index = 1 := by
          have hc := hclass_card M1 hM1
          rw [hfull, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            ← Nat.card_eq_fintype_card] at hc
          have hpos : 0 < M1.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
          have hle : M1.index ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card M1)
          omega
        exact False.elim (hM1.1 (Subgroup.index_eq_one.mp hidx1))

theorem OMA.solution : OMA.R_kourovka_19_82_generalized_fitting_height_R1.H1 := by
  intro G _ _ hle
  obtain ⟨k0, hk0⟩ := exists_upperSeries_genFitting_eq_top G
  have hne_set : ({k : ℕ | upperSeries genFitting G k = ⊤}).Nonempty := ⟨k0, hk0⟩
  have htop_h : upperSeries genFitting G (genFittingHeight G) = ⊤ := Nat.sInf_mem hne_set
  have hlt_ne : ∀ i < genFittingHeight G, upperSeries genFitting G i ≠ ⊤ := fun i hi heq =>
    not_lt_of_ge (Nat.sInf_le heq) hi
  match hh : genFittingHeight G with
  | 0 =>
    rw [hh] at htop_h
    have hbot_top : (⊥ : Subgroup G) = ⊤ := htop_h
    haveI : Subsingleton G := ⟨fun a b => by
      have ha : a = 1 := Subgroup.mem_bot.mp (hbot_top ▸ Subgroup.mem_top a)
      have hb : b = 1 := Subgroup.mem_bot.mp (hbot_top ▸ Subgroup.mem_top b)
      rw [ha, hb]⟩
    refine ⟨⊥, inferInstance, ?_⟩
    symm
    have h0 : upperSeries fitting (⊥ : Subgroup G) 0 = ⊤ := by
      ext x; simp [Subsingleton.elim x 1]
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
  | 1 =>
    have h0ne : (⊥ : Subgroup G) ≠ ⊤ := by
      simpa [upperSeries] using hlt_ne 0 (by omega)
    haveI : Nontrivial G := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact h0ne (by ext x; simp [Subsingleton.elim x 1])
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    let K : Subgroup G := Subgroup.zpowers g
    haveI : IsCyclic ↥K := ⟨⟨g, Subgroup.mem_zpowers g⟩, fun ⟨x, hx⟩ => by
      obtain ⟨m, hm⟩ := hx
      exact ⟨m, Subtype.ext hm⟩⟩
    haveI : Group.IsNilpotent ↥K := isNilpotent_of_mul_comm fun a b => by
      obtain ⟨m, hm⟩ := a.2
      obtain ⟨k, hk⟩ := b.2
      apply Subtype.ext
      change a.1 * b.1 = b.1 * a.1
      rw [← hm, ← hk, ← zpow_add, add_comm, zpow_add]
    haveI : Group.IsSolvable ↥K := inferInstance
    refine ⟨K, inferInstance, ?_⟩
    have hK0 : upperSeries fitting ↥K 0 ≠ ⊤ := by
      change (⊥ : Subgroup ↥K) ≠ ⊤
      intro hbot
      have : (⟨g, Subgroup.mem_zpowers g⟩ : ↥K) = 1 :=
        Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top _)
      exact hg (congrArg Subtype.val this)
    have hK1 : upperSeries fitting ↥K 1 = ⊤ := by
      rw [upperSeries_succ_eq fitting fitting_map_mulEquiv fitting_characteristic ↥K 0]
      haveI : (upperSeries fitting ↥K 0).Normal :=
        upperSeries_normal fitting fitting_characteristic ↥K 0
      haveI : Group.IsNilpotent (↥K ⧸ upperSeries fitting ↥K 0) := inferInstance
      rw [fitting_eq_top_of_isNilpotent]
      rfl
    have hfhK : fittingHeight ↥K = 1 := by
      unfold fittingHeight height
      refine le_antisymm (Nat.sInf_le hK1) ?_
      refine le_csInf ⟨1, hK1⟩ ?_
      intro k hk
      by_contra hlt; push Not at hlt
      have hk0' : k = 0 := by omega
      rw [hk0'] at hk; exact hK0 hk
    exact hfhK.symm
  | 2 =>
    have h1ne : genFitting G ≠ ⊤ := by
      have hne := hlt_ne 1 (by omega)
      rw [upperSeries_succ_eq genFitting genFitting_map_mulEquiv genFitting_characteristic G 0] at hne
      intro hGtop
      apply hne
      have hmap := genFitting_map_mulEquiv (QuotientGroup.quotientBot (G := G)).symm
      rw [hGtop, Subgroup.map_top_of_surjective _ (QuotientGroup.quotientBot.symm.surjective)] at hmap
      ext x
      simp only [Subgroup.mem_top, iff_true]
      change QuotientGroup.mk' (⊥ : Subgroup G) x ∈ genFitting (G ⧸ (⊥ : Subgroup G))
      rw [← hmap]
      exact Subgroup.mem_top _
    have hnotnil : ¬ Group.IsNilpotent G := fun hnil => by
      haveI := hnil
      exact h1ne (top_unique ((fitting_eq_top_of_isNilpotent G) ▸ le_sup_left))
    obtain ⟨K, hKsol, hKnotnil⟩ := exists_solvable_not_nilpotent (Nat.card G) G rfl hnotnil
    have hfh_ge : 2 ≤ fittingHeight ↥K := by
      obtain ⟨kK, hkK⟩ := exists_upperSeries_fitting_eq_top ↥K
      have hK0 : upperSeries fitting ↥K 0 ≠ ⊤ := by
        change (⊥ : Subgroup ↥K) ≠ ⊤
        intro hbot
        haveI : Subsingleton ↥K := ⟨fun a b => by
          have ha : a = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top a)
          have hb : b = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top b)
          rw [ha, hb]⟩
        exact hKnotnil inferInstance
      have hK1 : upperSeries fitting ↥K 1 ≠ ⊤ := by
        rw [upperSeries_succ_eq fitting fitting_map_mulEquiv fitting_characteristic ↥K 0]
        intro htop
        have hFtop : fitting ↥K = ⊤ := by
          haveI : (upperSeries fitting ↥K 0).Normal :=
            upperSeries_normal fitting fitting_characteristic ↥K 0
          have hmap := fitting_map_mulEquiv (QuotientGroup.quotientBot (G := ↥K))
          have hqtop : fitting (↥K ⧸ (⊥ : Subgroup ↥K)) = ⊤ := by
            ext y
            induction y using QuotientGroup.induction_on with
            | H x =>
              simp only [Subgroup.mem_top, iff_true]
              have hx : x ∈ (fitting (↥K ⧸ upperSeries fitting ↥K 0)).comap
                  (QuotientGroup.mk' (upperSeries fitting ↥K 0)) := htop ▸ Subgroup.mem_top x
              exact hx
          have hmap_top : (⊤ : Subgroup (↥K ⧸ (⊥ : Subgroup ↥K))).map
              QuotientGroup.quotientBot.toMonoidHom = ⊤ :=
            Subgroup.map_top_of_surjective _ QuotientGroup.quotientBot.surjective
          rw [hqtop, hmap_top] at hmap
          exact hmap.symm
        haveI : Group.IsNilpotent (fitting ↥K) := fitting_isNilpotent ↥K
        rw [hFtop] at this
        exact hKnotnil (isNilpotent_of_mulEquiv Subgroup.topEquiv)
      refine le_csInf ⟨kK, hkK⟩ ?_
      intro k hk
      by_contra hlt; push Not at hlt
      interval_cases k
      · exact hK0 hk
      · exact hK1 hk
    exact hh ▸ h2_trim G K hKsol (hh ▸ hfh_ge)
  | n + 3 => omega
