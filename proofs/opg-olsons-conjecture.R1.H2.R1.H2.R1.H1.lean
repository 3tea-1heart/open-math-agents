import OMAReductions.R_opg_olsons_conjecture_R1_H2_R1_H2_R1

-- Step opg-olsons-conjecture.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction opg-olsons-conjecture.R1.H2.R1.H2.R1
-- Credit: @a458312

/-! # A Sylow normalizer test for the nonsolvable branch of Olson's conjecture

We show the stronger restriction that a nonsolvable group with fewer than
264 elements has order 60, 120, 168, 180 or 240. This rules out the small
branch without imposing any further condition on the sequence.

Pass to a nonsolvable simple group of dividing order. For each prime
divisor p, the number t of Sylow subgroups is the index of a proper
noncommutative normalizer, by Burnside transfer. Its order can therefore
be neither p nor p squared. In addition, the coset action forces twice the
simple order to divide t factorial. These tests have a short finite
certificate, leaving the squarefree order 210 for a separate argument.

Inspired by @chrisneeley on mo-514726.R2.H1.R1.H1, especially the
alternating group bound below. -/

namespace OlsonOrders

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6726f79df78d459298508dbe57daec0167d4ab77/proofs/mo-514726.R2.H1.R1.H1.lean#L1044-L1117 (via LTS Wiki)
-- Credit: @chrisneeley
/-- The coset action of a simple nonsolvable group lands in the alternating
group. We work directly on cosets without choosing an enumeration. -/
theorem twice_dvd {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hs : ¬ Group.IsSolvable G) (H : Subgroup G) (hH : H ≠ ⊤) :
    2 * Nat.card G ∣ H.index.factorial := by
  classical
  let Ω := G ⧸ H
  let : Fintype Ω := Fintype.ofFinite Ω
  have : Nontrivial Ω := by
    by_contra! h
    apply hH
    rw [← Subgroup.index_eq_one, Subgroup.index_eq_card]
    exact Nat.card_eq_one_iff_unique.mpr ⟨h,inferInstance⟩
  let ρ := MulAction.toPermHom G Ω
  have inj : Function.Injective ρ := by
    apply (MonoidHom.ker_eq_bot_iff ρ).mp
    rw [show ρ.ker = H.normalCore from H.normalCore_eq_ker.symm]
    exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ inferInstance).resolve_right
      (fun ht => hH (top_unique (ht ▸ H.normalCore_le : ⊤ ≤ H)))
  let sign := Equiv.Perm.sign.comp ρ
  have trivial_sign : sign.ker = ⊤ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal sign.ker inferInstance).resolve_left
    intro he
    have e := (MonoidHom.ker_eq_bot_iff sign).mp he
    exact hs (Group.isSolvable_of_comm fun a b => e (by rw [map_mul,map_mul,mul_comm]))
  let f := ρ.codRestrict (alternatingGroup Ω) fun x =>
    Equiv.Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp
      (show x ∈ sign.ker by rw [trivial_sign]; trivial))
  have fi : Function.Injective f := fun _ _ h => inj (congrArg Subtype.val h)
  have he : Nat.card G = Nat.card f.range := Nat.card_congr (Equiv.ofInjective f fi)
  have hd : Nat.card G ∣ Nat.card (alternatingGroup Ω) :=
    he.symm ▸ f.range.card_subgroup_dvd_card
  have hc : 2 * Nat.card (alternatingGroup Ω) = H.index.factorial := by
    rw [Nat.card_eq_fintype_card,two_mul_card_alternatingGroup,Fintype.card_perm,
      ← Nat.card_eq_fintype_card,Subgroup.index_eq_card]
  rw [← hc]
  exact Nat.mul_dvd_mul_left _ hd

/-- Sylow normalizers in a simple nonsolvable group are noncommutative.
Otherwise the transfer kernel supplies a proper nontrivial normal subgroup. -/
theorem normalizer {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hs : ¬ Group.IsSolvable G) {p : ℕ} [Fact p.Prime] (hd : p ∣ Nat.card G)
    (P : Sylow p G) :
    let N := Subgroup.normalizer (P : Set G)
    N ≠ ⊤ ∧ ¬ IsMulCommutative N := by
  classical
  intro N
  have : Finite (Sylow p G) := Finite.of_injective
    (fun Q : Sylow p G => (Q.toSubgroup : Set G))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))
  have small : P.toSubgroup ≠ ⊥ := P.ne_bot_of_dvd_card hd
  have large : P.toSubgroup ≠ ⊤ := by
    intro he
    have hc := P.card_eq_multiplicity
    change Nat.card P.toSubgroup = _ at hc
    rw [he,Subgroup.card_top] at hc
    have := (IsPGroup.of_card hc).isNilpotent
    exact hs inferInstance
  refine ⟨fun h => large ((IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup
    (Subgroup.normalizer_eq_top_iff.mp h)).resolve_left small), ?_⟩
  rintro ⟨⟨hc⟩⟩
  have hNP : N ≤ Subgroup.centralizer (P : Set G) := by
    intro x hx
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    exact congrArg Subtype.val (hc ⟨y,Subgroup.le_normalizer hy⟩ ⟨x,hx⟩)
  have he := MonoidHom.ker_transferSylow_isComplement' P hNP
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
      (MonoidHom.transferSylow P hNP).ker inferInstance with h|h
  · rw [h] at he
    exact large (Subgroup.isComplement'_bot_left.mp he)
  · rw [h] at he
    exact small (Subgroup.isComplement'_top_left.mp he)

/-- A necessary arithmetic test for each prime dividing a simple order. -/
theorem prime_test {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hs : ¬ Group.IsSolvable G) {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G) :
    ∃ t : ℕ, 1 < t ∧ t % p = 1 ∧ p*t ∣ Nat.card G ∧
      Nat.card G ≠ p*t ∧ Nat.card G ≠ p^2*t ∧ 2*Nat.card G ∣ t.factorial := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Sylow p G) := Finite.of_injective
    (fun Q : Sylow p G => (Q.toSubgroup : Set G))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))
  let P := Classical.arbitrary (Sylow p G)
  let N := Subgroup.normalizer (P : Set G)
  obtain ⟨hN,hcomm⟩ := normalizer hs hd P
  have hi : N.index ≠ 1 := mt Subgroup.index_eq_one.mp hN
  have hn := N.index_mul_card
  have pos : 0 < N.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
  have div : p ∣ Nat.card N :=
    (P.dvd_card_of_dvd_card hd).trans (Subgroup.card_dvd_of_le Subgroup.le_normalizer)
  have cut (m : ℕ) (h : Nat.card G = m*N.index) : Nat.card N = m := by
    rw [h,mul_comm m] at hn
    exact Nat.eq_of_mul_eq_mul_left pos hn
  refine ⟨N.index,by omega,?_,?_,?_,?_,twice_dvd hs N hN⟩
  · rw [show N.index = Nat.card (Sylow p G) from P.card_eq_index_normalizer.symm]
    exact Eq.trans (card_sylow_modEq_one p G) (Nat.mod_eq_of_lt hp.one_lt)
  · rw [mul_comm p,← hn]
    exact Nat.mul_dvd_mul_left _ div
  · intro h
    have := isCyclic_of_prime_card (cut p h)
    exact hcomm IsCyclic.isMulCommutative
  · intro h
    exact hcomm (IsPGroup.isMulCommutative_of_card_eq_prime_sq (cut _ h))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
/-- For every excluded order one prime rules out all normalizer indices.
The squarefree order 210 is dealt with separately. -/
theorem obstruction : ∀ n : Fin 264, 1 < n.val → ¬ 60 ∣ n.val → ¬ 168 ∣ n.val →
    n.val ≠ 210 → ¬ n.val.Prime → ∃ p : Fin 44, p.val ∣ n.val ∧ p.val.Prime ∧
    ∀ j : Fin (n.val/p.val/p.val + 1),
    let t := 1 + p.val*j.val
    0 < j.val → p.val*t ∣ n.val →
    n.val ≠ p.val*t → n.val ≠ p.val^2*t → ¬ 2*n.val ∣ t.factorial := by
  decide +kernel

/-- Nonsolvability descends to a simple group of dividing order. -/
theorem simple_divisor.{u} (G : Type u) [Group G] [Finite G]
    (hs : ¬ Group.IsSolvable G) :
    ∃ (S : Type u) (_ : Group S) (_ : Finite S) (_ : IsSimpleGroup S),
      ¬ Group.IsSolvable S ∧ Nat.card S ∣ Nat.card G := by
  classical
  generalize eq : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    have nt : Nontrivial G := by
      by_contra! h
      exact hs inferInstance
    by_cases simple : IsSimpleGroup G
    · exact ⟨G,inferInstance,inferInstance,simple,hs,eq ▸ dvd_refl _⟩
    obtain ⟨H,hn,hb,ht⟩ : ∃ H : Subgroup G, H.Normal ∧ H ≠ ⊥ ∧ H ≠ ⊤ := by
      by_contra! h
      exact simple ((isSimpleGroup_iff G).mpr ⟨nt,fun H hH => or_iff_not_imp_left.mpr (h H hH)⟩)
    have hnt := (Subgroup.nontrivial_iff_ne_bot H).mpr hb
    have hc : 1 < Nat.card H := Finite.one_lt_card
    have hi : 1 < H.index := by
      have h₁ : H.index ≠ 1 := mt Subgroup.index_eq_one.mp ht
      have h₂ : 0 < H.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
      omega
    have hmul := H.index_mul_card.trans eq
    by_cases solv : Group.IsSolvable H
    · have hq : ¬Group.IsSolvable (G ⧸ H) :=
        fun q => hs ((Group.isSolvable_iff_subgroup_quotient H).mpr ⟨solv,q⟩)
      have small : Nat.card (G ⧸ H) < n := by
        rw [← Subgroup.index_eq_card, ← hmul]
        simpa using Nat.mul_lt_mul_of_pos_left hc (by omega : 0 < H.index)
      obtain ⟨S,gs,fs,ss,ns,d⟩ := ih _ small (G ⧸ H) hq rfl
      exact ⟨S,gs,fs,ss,ns,d.trans (eq ▸ H.card_quotient_dvd_card)⟩
    · have small : Nat.card H < n := by
        rw [← hmul]
        simpa using Nat.mul_lt_mul_of_pos_right hi (by omega : 0 < Nat.card H)
      obtain ⟨S,gs,fs,ss,ns,d⟩ := ih _ small H solv rfl
      exact ⟨S,gs,fs,ss,ns,d.trans (eq ▸ H.card_subgroup_dvd_card)⟩

/-- Below 264 the only possible nonsolvable orders are 60, 120, 168,
180 and 240. -/
theorem restrictions (G : Type*) [Group G] [Finite G] (hs : ¬ Group.IsSolvable G)
    (hlt : Nat.card G < 264) : 60 ∣ Nat.card G ∨ 168 ∣ Nat.card G := by
  obtain ⟨S,gs,fs,ss,ns,d⟩ := simple_divisor G hs
  have sm := lt_of_le_of_lt (Nat.le_of_dvd Nat.card_pos d) hlt
  by_contra! bad
  have h210 : Nat.card S ≠ 210 := by
    intro e
    have := IsZGroup.of_squarefree (G:=S) (by rw [e]; decide +kernel)
    exact ns inferInstance
  have np : ¬ (Nat.card S).Prime := by
    intro hp
    have : Fact (Nat.card S).Prime := ⟨hp⟩
    have := isCyclic_of_prime_card (α:=S) (p:=Nat.card S) rfl
    obtain ⟨⟨hc⟩⟩ := IsCyclic.isMulCommutative (α := S)
    exact ns (Group.isSolvable_of_comm hc)
  obtain ⟨p,hp,prime,test⟩ := obstruction ⟨Nat.card S,sm⟩ Finite.one_lt_card
    (fun h => bad.1 (dvd_trans h d)) (fun h => bad.2 (dvd_trans h d)) h210 np
  obtain ⟨t,ht,hm,hd,h₁,h₂,hf⟩ := prime_test ns prime hp
  have bound : t ≤ Nat.card S / p.val :=
    (Nat.le_div_iff_mul_le prime.pos).mpr (by rw [mul_comm]; exact Nat.le_of_dvd Nat.card_pos hd)
  have jeq : 1 + p.val*(t/p.val) = t := by
    simpa only [hm] using Nat.mod_add_div t p.val
  have jp : 0 < t/p.val := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero,add_zero] at jeq
    omega
  have possible := test ⟨t/p.val,Nat.lt_succ_of_le (Nat.div_le_div_right bound)⟩
  dsimp only at possible
  rw [jeq] at possible
  exact possible jp hd h₁ h₂ hf

theorem five_orders (G : Type*) [Group G] [Finite G] (hs : ¬ Group.IsSolvable G)
    (hlt : Nat.card G < 264) :
    Nat.card G = 60 ∨ Nat.card G = 120 ∨ Nat.card G = 168 ∨
    Nat.card G = 180 ∨ Nat.card G = 240 := by
  have hn : 0 < Nat.card G := Nat.card_pos
  rcases restrictions G hs hlt with h|h <;> omega

end OlsonOrders

theorem OMA.solution : OMA.R_opg_olsons_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro G _ _ m small _ _ _ _ _ ns
  rw [← Nat.card_eq_fintype_card] at small
  have h := OlsonOrders.five_orders G ns (by omega)
  omega
