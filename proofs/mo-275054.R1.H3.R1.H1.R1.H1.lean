import OMAReductions.R_mo_275054_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_275054_R1_H3_R1_H1_R1_H1

open OMA.R_mo_275054_R1_H3_R1_H1_R1
open scoped commutatorElement

private lemma map_subtype_normal_of_char {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (K : Subgroup N) [hK : K.Characteristic] : (K.map N.subtype).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ g
  refine ⟨MulAut.conjNormal g x, ?_, rfl⟩
  have hfixed : K.comap (MulAut.conjNormal g).toMonoidHom = K :=
    hK.fixed (MulAut.conjNormal g)
  have hmem : x ∈ K.comap (MulAut.conjNormal g).toMonoidHom := hfixed.symm ▸ hx
  exact hmem

/-- Every minimal normal subgroup of a finite solvable group is a `p`-group for some prime `p`. -/
private lemma minimal_normal_isPGroup {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (N : Subgroup G) [N.Normal] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ N → K = N) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p N := by
  have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hne
  have hcomm_lt : commutator N < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial N
  have : (commutator N).Characteristic := Subgroup.commutator_characteristic ⊤ ⊤
  have hcomm_norm : ((commutator N).map N.subtype).Normal :=
    map_subtype_normal_of_char N (commutator N)
  have hcomm_le : (commutator N).map N.subtype ≤ N := Subgroup.map_subtype_le _
  have hcomm_bot : (commutator N).map N.subtype = ⊥ := by
    by_contra hne'
    have heq := hmin _ hcomm_norm hne' hcomm_le
    apply hcomm_lt.ne
    rw [eq_top_iff]
    intro x _
    have hx : (x : G) ∈ (commutator N).map N.subtype := heq.symm ▸ x.2
    obtain ⟨y, hy, hyx⟩ := hx
    exact (N.subtype_injective hyx) ▸ hy
  have hcomm_eq_bot : commutator N = ⊥ :=
    Subgroup.map_subtype_inj.mp (hcomm_bot.trans (Subgroup.map_bot N.subtype).symm)
  have hcomm : ∀ a b : N, a * b = b * a := by
    intro a b
    have hmem : ⁅a, b⁆ ∈ (⊥ : Subgroup N) :=
      hcomm_eq_bot ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [Subgroup.mem_bot, commutatorElement_def, mul_assoc, ← mul_inv_rev, mul_inv_eq_one] at hmem
    exact hmem
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hcomm }
  have hcard_gt : 1 < Nat.card N := Finite.one_lt_card
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hcard_gt.ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p N))
  have hPnorm : P.toSubgroup.Normal := Subgroup.normal_of_isMulCommutative _
  have : P.toSubgroup.Characteristic := Sylow.characteristic_of_normal P hPnorm
  have hPmap_norm : (P.toSubgroup.map N.subtype).Normal :=
    map_subtype_normal_of_char N P.toSubgroup
  have hPcard_dvd : p ∣ Nat.card P := by
    have hcardP : Nat.card P = p ^ (Nat.card N).factorization p := P.card_eq_multiplicity
    rw [hcardP]
    have hpos : 1 ≤ (Nat.card N).factorization p :=
      (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hpdvd
    exact dvd_pow_self p (by omega)
  have hPne : P.toSubgroup.map N.subtype ≠ ⊥ := by
    intro hbot
    have hPbot : P.toSubgroup = ⊥ :=
      Subgroup.map_subtype_inj.mp (hbot.trans (Subgroup.map_bot N.subtype).symm)
    have hcard1 : Nat.card P = 1 := by
      rw [hPbot]
      exact Nat.card_unique
    rw [hcard1] at hPcard_dvd
    exact hp.not_dvd_one hPcard_dvd
  have hPeq := hmin _ hPmap_norm hPne (Subgroup.map_subtype_le _)
  have hPtop : P.toSubgroup = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : (x : G) ∈ P.toSubgroup.map N.subtype := hPeq.symm ▸ x.2
    obtain ⟨y, hy, hyx⟩ := hx
    exact (N.subtype_injective hyx) ▸ hy
  refine ⟨p, hp, ?_⟩
  intro x
  have hx : x ∈ P.toSubgroup := hPtop.symm ▸ Subgroup.mem_top x
  obtain ⟨k, hk⟩ := P.isPGroup' ⟨x, hx⟩
  exact ⟨k, congrArg Subtype.val hk⟩

/-- Existence of Hall `π`-subgroups in finite solvable groups, proved by strong induction
on group cardinality via minimal normal subgroups and Schur-Zassenhaus. -/
private lemma exists_hall_subgroup (π : ℕ → Prop) :
    ∀ n : ℕ, ∀ (G : Type) [Group G] [Finite G], Nat.card G = n → Group.IsSolvable G →
      ∃ H : Subgroup G,
        (∀ p ∈ (Nat.card H).primeFactors, π p) ∧
        (∀ p ∈ H.index.primeFactors, ¬ π p) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcardG hsol
    rcases subsingleton_or_nontrivial G with hsub | hnt
    · refine ⟨⊤, ?_, ?_⟩
      · simp
      · simp
    · let X : Set (Subgroup G) := {N | N.Normal ∧ N ≠ ⊥}
      obtain ⟨N, ⟨hNnorm, hNne⟩, hNmin⟩ := (Set.toFinite X).exists_minimal
        (show X.Nonempty from ⟨⊤, Subgroup.normal_top, top_ne_bot⟩)
      have : N.Normal := hNnorm
      obtain ⟨p, hp, hpN⟩ := minimal_normal_isPGroup N hNne
        (fun K hKn hKne hKle => le_antisymm hKle (hNmin (show K ∈ X from ⟨hKn, hKne⟩) hKle))
      have : Fact p.Prime := ⟨hp⟩
      have hNcard_gt : 1 < Nat.card N := N.one_lt_card_iff_ne_bot.mpr hNne
      have hmul : Nat.card (G ⧸ N) * Nat.card N = Nat.card G := N.index_mul_card
      have hlt : Nat.card (G ⧸ N) < n := by
        rw [← hcardG, ← hmul]
        exact lt_mul_of_one_lt_right Nat.card_pos hNcard_gt
      obtain ⟨Q, hQπ, hQidx⟩ := ih _ hlt (G ⧸ N) rfl inferInstance
      let M : Subgroup G := Q.comap (QuotientGroup.mk' N)
      have hNleM : N ≤ M := by
        intro x hx
        change QuotientGroup.mk' N x ∈ Q
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
        exact Q.one_mem
      have hMidx : M.index = Q.index := by
        simpa [M] using Subgroup.index_comap_of_surjective Q (QuotientGroup.mk'_surjective N)
      have hMcard : Nat.card M = Nat.card Q * Nat.card N := by
        have h1 : Nat.card M * M.index = Nat.card G := M.card_mul_index
        have h2 : Nat.card Q * Q.index = Nat.card (G ⧸ N) := Q.card_mul_index
        have h3 : (Nat.card Q * Nat.card N) * Q.index = Nat.card G := by
          calc (Nat.card Q * Nat.card N) * Q.index
              = (Nat.card Q * Q.index) * Nat.card N := by ring
            _ = Nat.card (G ⧸ N) * Nat.card N := by rw [h2]
            _ = Nat.card G := hmul
        rw [hMidx] at h1
        have hQidx_pos : 0 < Q.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        exact Nat.eq_of_mul_eq_mul_right hQidx_pos (h1.trans h3.symm)
      have hNprimes : ∀ q ∈ (Nat.card N).primeFactors, q = p := by
        intro q hq
        obtain ⟨hq', hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
        obtain ⟨k, hk⟩ := hpN.exists_card_eq
        rw [hk] at hqdvd
        exact (Nat.prime_dvd_prime_iff_eq hq' hp).mp (hq'.dvd_of_dvd_pow hqdvd)
      by_cases hπp : π p
      · refine ⟨M, ?_, ?_⟩
        · intro q hq
          rw [hMcard, Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne'] at hq
          rcases Finset.mem_union.mp hq with hqQ | hqN
          · exact hQπ q hqQ
          · exact hNprimes q hqN ▸ hπp
        · rw [hMidx]
          exact hQidx
      · let N' : Subgroup M := N.subgroupOf M
        have : N'.Normal := Subgroup.normal_subgroupOf
        have hN'card : Nat.card N' = Nat.card N := by
          have heq : N'.map M.subtype = N := Subgroup.map_subgroupOf_eq_of_le hNleM
          rw [← heq]
          exact Nat.card_congr (Subgroup.equivMapOfInjective N' M.subtype M.subtype_injective).toEquiv
        have hN'idx : N'.index = Nat.card Q := by
          have h1 := N'.card_mul_index
          rw [hN'card, hMcard, mul_comm] at h1
          exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
        have hcop : Nat.Coprime (Nat.card N') N'.index := by
          rw [hN'card, hN'idx, Nat.coprime_iff_gcd_eq_one]
          by_contra hne1
          obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
          have hqN : q ∈ (Nat.card N).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq, hqdvd.trans (Nat.gcd_dvd_left _ _), Nat.card_pos.ne'⟩
          have hqQ : q ∈ (Nat.card Q).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq, hqdvd.trans (Nat.gcd_dvd_right _ _), Nat.card_pos.ne'⟩
          exact hπp (hNprimes q hqN ▸ hQπ q hqQ)
        obtain ⟨K', hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop
        let H : Subgroup G := K'.map M.subtype
        have hHcard : Nat.card H = Nat.card Q := by
          have hK'card : Nat.card K' = N'.index := by
            have h1 : Nat.card N' * Nat.card K' = Nat.card M := by
              rw [← Nat.card_prod]
              exact Nat.card_congr (Equiv.ofBijective _ hcomp)
            have h2 := N'.card_mul_index
            exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2.symm)
          have hHK' : Nat.card H = Nat.card K' :=
            Nat.card_congr (Subgroup.equivMapOfInjective K' M.subtype M.subtype_injective).symm.toEquiv
          rw [hHK', hK'card, hN'idx]
        have hHidx : H.index = Q.index * Nat.card N := by
          have h1 : Nat.card H * H.index = Nat.card G := H.card_mul_index
          rw [hHcard] at h1
          have h2 : Nat.card Q * (Q.index * Nat.card N) = Nat.card G := by
            calc Nat.card Q * (Q.index * Nat.card N)
                = (Nat.card Q * Q.index) * Nat.card N := by ring
              _ = Nat.card (G ⧸ N) * Nat.card N := by rw [Q.card_mul_index]
              _ = Nat.card G := hmul
          exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2.symm)
        refine ⟨H, ?_, ?_⟩
        · rw [hHcard]
          exact hQπ
        · intro q hq
          rw [hHidx, Nat.primeFactors_mul Subgroup.index_ne_zero_of_finite Nat.card_pos.ne'] at hq
          rcases Finset.mem_union.mp hq with hqQ | hqN
          · exact hQidx q hqQ
          · exact hNprimes q hqN ▸ hπp

/-- Elementary prime counting upper bound: at most `k / 2 + 1` primes lie in `{1, ..., k}`. -/
private lemma card_primes_le (k : ℕ) :
    ((Finset.Icc 1 k).filter Nat.Prime).card ≤ k / 2 + 1 := by
  let S := (Finset.Icc 1 k).filter Nat.Prime
  let Sodd := S.filter (fun p => p ≠ 2)
  have hsub : S ⊆ insert 2 Sodd := by
    intro p hp
    by_cases h2 : p = 2
    · exact Finset.mem_insert.mpr (Or.inl h2)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp, h2⟩))
  have hcard1 : S.card ≤ Sodd.card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hinj : Set.InjOn (fun p : ℕ => p / 2) (Sodd : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hap : Nat.Prime a := (Finset.mem_filter.mp ha'.1).2
    have hbp : Nat.Prime b := (Finset.mem_filter.mp hb'.1).2
    have haodd : a % 2 = 1 := hap.eq_two_or_odd.resolve_left ha'.2
    have hbodd : b % 2 = 1 := hbp.eq_two_or_odd.resolve_left hb'.2
    dsimp only at hab
    omega
  have himg : Sodd.image (fun p => p / 2) ⊆ Finset.Icc 1 (k / 2) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    have hp1 := Finset.mem_filter.mp hp
    have hp2 := Finset.mem_filter.mp hp1.1
    have hp3 := Finset.mem_Icc.mp hp2.1
    have hp_ge2 : 2 ≤ p := hp2.2.two_le
    have hp_ne2 : p ≠ 2 := hp1.2
    have hp_ge : 3 ≤ p := by omega
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.div_le_div_right hp3.2⟩
  have hcard2 : Sodd.card ≤ k / 2 := by
    calc Sodd.card
        = (Sodd.image (fun p => p / 2)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (k / 2)).card := Finset.card_le_card himg
      _ = k / 2 := by rw [Nat.card_Icc]; omega
  exact hcard1.trans (Nat.add_le_add_right hcard2 1)

/-- Every finite group contains a prime-minimal subgroup with the same prime factors. -/
private lemma exists_primeMinimal_subgroup (G : Type) [Group G] [Finite G] :
    ∃ H : Subgroup G,
      (∀ L : Subgroup H, (Nat.card L).primeFactors = (Nat.card H).primeFactors → L = ⊤) ∧
      (Nat.card H).primeFactors = (Nat.card G).primeFactors := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ H : Subgroup G, (Nat.card H).primeFactors = (Nat.card G).primeFactors ∧ Nat.card H = m
  have hex : ∃ m, P m := ⟨Nat.card G, ⊤, by simp, by simp⟩
  let m0 := Nat.find hex
  obtain ⟨H, hHpf, hHcard⟩ := Nat.find_spec hex
  refine ⟨H, ?_, hHpf⟩
  intro L hL
  let L' : Subgroup G := L.map H.subtype
  have hL'card : Nat.card L' = Nat.card L :=
    Nat.card_congr (Subgroup.equivMapOfInjective L H.subtype H.subtype_injective).symm.toEquiv
  have hL'P : P (Nat.card L) := ⟨L', by rw [hL'card, hL, hHpf], hL'card⟩
  have hge : m0 ≤ Nat.card L := Nat.find_min' hex hL'P
  have hle : Nat.card L ≤ Nat.card H := Nat.le_of_dvd Nat.card_pos L.card_subgroup_dvd_card
  have heq : Nat.card L = Nat.card H := le_antisymm hle (hHcard.symm ▸ hge)
  exact Subgroup.eq_top_of_card_eq L heq

end OMA.P_mo_275054_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_275054_R1_H3_R1_H1_R1.H1 := by
  classical
  intro G _ _ hsol
  let k := (Nat.card G).primeFactors.card
  obtain ⟨K, hKπ, hKidx⟩ := OMA.P_mo_275054_R1_H3_R1_H1_R1_H1.exists_hall_subgroup (fun p => k < p)
    (Nat.card G) G rfl hsol
  obtain ⟨H0, hH0min, hH0pf⟩ := OMA.P_mo_275054_R1_H3_R1_H1_R1_H1.exists_primeMinimal_subgroup K
  let H : Subgroup G := H0.map K.subtype
  have hHK : Nat.card H = Nat.card H0 :=
    Nat.card_congr (Subgroup.equivMapOfInjective H0 K.subtype K.subtype_injective).symm.toEquiv
  have hHpf : (Nat.card H).primeFactors = (Nat.card K).primeFactors := by
    rw [hHK, hH0pf]
  have hHmin : ∀ L : Subgroup H, (Nat.card L).primeFactors = (Nat.card H).primeFactors → L = ⊤ := by
    intro L hL
    let e : H0 ≃* H := Subgroup.equivMapOfInjective H0 K.subtype K.subtype_injective
    let L0 : Subgroup H0 := L.comap e.toMonoidHom
    have hL0card : Nat.card L0 = Nat.card L := by
      let eqv : L0 ≃ L :=
        { toFun := fun x => ⟨e x.1, x.2⟩
          invFun := fun y => ⟨e.symm y.1, by change e (e.symm y.1) ∈ L; simp [y.2]⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
      exact Nat.card_congr eqv
    have hL0top : L0 = ⊤ := hH0min L0 (by rw [hL0card, hL, hHK])
    rw [eq_top_iff]
    intro y _
    have hy : e.symm y ∈ L0 := hL0top.symm ▸ Subgroup.mem_top _
    have hy' : e (e.symm y) ∈ L := hy
    simpa using hy'
  have hKcard_le : (Nat.card K).primeFactors.card ≤ k :=
    Finset.card_le_card (Nat.primeFactors_mono K.card_subgroup_dvd_card Nat.card_pos.ne')
  have hbig : ∀ p ∈ (Nat.card H).primeFactors, (Nat.card H).primeFactors.card < p := by
    intro p hp
    rw [hHpf] at hp ⊢
    exact lt_of_le_of_lt hKcard_le (hKπ p hp)
  have hGsub : (Nat.card G).primeFactors ⊆
      (Nat.card K).primeFactors ∪ (Finset.Icc 1 k).filter Nat.Prime := by
    intro p hp
    by_cases hpk : k < p
    · apply Finset.mem_union_left
      have hmul : Nat.card K * K.index = Nat.card G := K.card_mul_index
      rw [← hmul, Nat.primeFactors_mul Nat.card_pos.ne' Subgroup.index_ne_zero_of_finite] at hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact h1
      · exact (hKidx p h2 hpk).elim
    · apply Finset.mem_union_right
      have hp' := (Nat.mem_primeFactors.mp hp).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.pos, Nat.le_of_not_lt hpk⟩, hp'⟩
  have hGbound : k ≤ (Nat.card K).primeFactors.card + (k / 2 + 1) := by
    have h1 := (Finset.card_le_card hGsub).trans (Finset.card_union_le _ _)
    have h2 := OMA.P_mo_275054_R1_H3_R1_H1_R1_H1.card_primes_le k
    omega
  refine ⟨H, hHmin, hbig, ?_⟩
  rw [hHpf]
  change k ≤ 2 * (Nat.card K).primeFactors.card + 2
  omega
