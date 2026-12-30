import OMAReductions.R_mo_514726_R2_H1_R1
import Mathlib

-- Step mo-514726.R2.H1.R1.H1: hypothesis H1 of reduction mo-514726.R2.H1.R1
-- Credit: @chrisneeley

/-!
Classification: every finite nonabelian simple group of order at most 100 is isomorphic to A_5.
Reuses the merged Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H1.R1.* proofs, trimmed to order <= 100.
-/

namespace OMA.SimpleSmallOrders

/-- Finiteness of `Sylow p S` for finite `S`. -/
lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

/-- Permutations conjugated along an equivalence form a `MulEquiv`. -/
def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { e.permCongr with
    map_mul' := fun p q => by
      ext y
      simp [Equiv.permCongr_apply] }

/-- Number of non-identity elements of a finite subgroup `H`. -/
lemma nat_card_subtype_val_ne_one {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card {x : H // x.1 ≠ 1} = Nat.card H - 1 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype {x : H // x.1 ≠ 1} := Fintype.ofFinite _
  let e : Option {x : H // x.1 ≠ 1} ≃ H :=
    { toFun := fun o => match o with | none => 1 | some x => x.1
      invFun := fun y => if h : y.1 = 1 then none else some ⟨y, h⟩
      left_inv := fun o => by
        cases o with
        | none => simp
        | some x => simp [x.2]
      right_inv := fun y => by
        by_cases h : y.1 = 1
        · dsimp; rw [dif_pos h]; exact Subtype.ext h.symm
        · dsimp; rw [dif_neg h] }
  have hc := Fintype.card_congr e
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hc
  omega

/-- A finite nonabelian simple group cannot be a `p`-group. -/
lemma not_isPGroup_of_simple_noncomm {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} [Fact p.Prime] (hP : IsPGroup p S) : False := by
  have hbot_lt : ⊥ < Subgroup.center S := hP.bot_lt_center
  have htop : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
      hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : b ∈ Subgroup.center S := htop ▸ Subgroup.mem_top b
  exact Subgroup.mem_center_iff.mp hb a

/-- A finite nonabelian simple group cannot have prime-power order `p ^ k`. -/
lemma not_card_prime_pow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k : ℕ) (hp : p.Prime)
    (hcard : Nat.card S = p ^ k) : False := by
  have : Fact p.Prime := ⟨hp⟩
  exact not_isPGroup_of_simple_noncomm hnc (IsPGroup.of_card hcard)

/-- Coset action on `S ⧸ H` is faithful for any proper subgroup `H < S` of a simple group `S`. -/
lemma toPermHom_quotient_injective {S : Type*} [Group S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom S (S ⧸ H)) := by
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    have hex : ∃ g : S, g ∉ H := by
      by_contra! hall
      exact hH (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨g, hg⟩ := hex
    have hg_ker : g ∈ φ.ker := htop ▸ Subgroup.mem_top g
    let q1 : S ⧸ H := QuotientGroup.mk 1
    have hact : φ g q1 = q1 := by
      rw [MonoidHom.mem_ker.mp hg_ker]; rfl
    have hsmul : φ g q1 = QuotientGroup.mk g := by
      change g • (QuotientGroup.mk (1 : S) : S ⧸ H) = QuotientGroup.mk g
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g
      rw [mul_one]
    have hmk : (QuotientGroup.mk g : S ⧸ H) = QuotientGroup.mk 1 := hsmul.symm.trans hact
    have hginv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp hmk
    rw [mul_one] at hginv
    exact hg (inv_inv g ▸ H.inv_mem hginv)
  have hker_bot : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne_top
  exact (MonoidHom.ker_eq_bot_iff φ).mp hker_bot

/-- Coset representation: for any proper subgroup `H < S` of a simple group `S`,
`|S| ∣ [S : H]!`. -/
lemma card_dvd_index_factorial {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Nat.card S ∣ H.index.factorial := by
  classical
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hinj : Function.Injective φ := toPermHom_quotient_injective H hH
  let _ : Fintype (S ⧸ H) := Fintype.ofFinite (S ⧸ H)
  have hcard_eq : Nat.card S = Nat.card φ.range :=
    Nat.card_congr (Equiv.ofInjective φ hinj)
  have hdvd : Nat.card φ.range ∣ Nat.card (Equiv.Perm (S ⧸ H)) :=
    φ.range.card_subgroup_dvd_card
  rw [hcard_eq]
  refine hdvd.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_perm,
    ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]

/-- Cardinality of a Sylow `p`-subgroup when `|S| = p ^ k * m` with `p ∤ m`. -/
lemma sylow_card_of_eq_pow_mul {S : Type*} [Group S] [Finite S]
    (p k m : ℕ) (hp : p.Prime) [Fact p.Prime] (hm0 : m ≠ 0) (hpm : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ k * m) (P : Sylow p S) : Nat.card P = p ^ k := by
  have hfact : (Nat.card S).factorization p = k := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0,
      Nat.Prime.factorization_pow hp, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
  rw [P.card_eq_multiplicity, hfact]

/-- Sylow index test: if `|S| = p ^ k * m` with `p ∤ m`, `1 < m`, and `|S| ∤ m!`,
then `S` cannot be simple. -/
lemma not_card_eq_pow_mul_of_not_dvd_fact {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (p k m : ℕ) (hp : p.Prime) (hm1 : 1 < m) (hpm : ¬ p ∣ m)
    (hndvd : ¬ (p ^ k * m ∣ m.factorial)) (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hP_card : Nat.card P = p ^ k :=
    sylow_card_of_eq_pow_mul p k m hp (by omega) hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hne_top : P.toSubgroup ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hidx
    omega
  have hdvd := card_dvd_index_factorial P.toSubgroup hne_top
  rw [hcard, hidx] at hdvd
  exact hndvd hdvd

/-- In a finite nonabelian simple group `S`, every prime `p ∣ |S|` has `2 ≤ |Sylow p S|`. -/
lemma two_le_card_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card S) :
    haveI : Fact p.Prime := ⟨hp⟩
    2 ≤ Nat.card (Sylow p S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  by_contra hlt
  have hle1 : Nat.card (Sylow p S) ≤ 1 := by omega
  have hsub : Subsingleton (Sylow p S) := Finite.card_le_one_iff_subsingleton.mp hle1
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hfact_pos : 1 ≤ (Nat.card S).factorization p :=
    hp.factorization_pos_of_dvd (Nat.card_pos.ne') hdvd
  have hP_gt1 : 1 < Nat.card P := by
    rw [P.card_eq_multiplicity]
    calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ (Nat.card S).factorization p := Nat.pow_le_pow_right hp.pos hfact_pos
  have hne_bot : P.toSubgroup ≠ ⊥ := by
    intro hbot
    change Nat.card P.toSubgroup > 1 at hP_gt1
    rw [hbot] at hP_gt1
    simp at hP_gt1
  have htop : P.toSubgroup = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm).resolve_left hne_bot
  have hS_card : Nat.card S = p ^ (Nat.card S).factorization p := by
    have h1 : Nat.card P = p ^ (Nat.card S).factorization p := P.card_eq_multiplicity
    change Nat.card P.toSubgroup = _ at h1
    rw [htop] at h1
    simpa using h1
  exact not_card_prime_pow hnc p _ hp hS_card

/-- If Sylow `p`-subgroups of `S` have prime order `p`, then `S` contains at least
`|Sylow p S| * (p - 1)` elements of order `p`. -/
lemma card_orderOf_prime_ge_sylow_mul {S : Type*} [Group S] [Finite S]
    {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (hP_card : ∀ P : Sylow p S, Nat.card P = p) :
    Nat.card (Sylow p S) * (p - 1) ≤ Nat.card {g : S // orderOf g = p} := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Finite (Sylow p S) := finite_sylow S p
  let _ : Fintype (Sylow p S) := Fintype.ofFinite (Sylow p S)
  let Src := Σ P : Sylow p S, {x : P // x.1 ≠ 1}
  let Dst := {g : S // orderOf g = p}
  have hord_p : ∀ (P : Sylow p S) (x : P), x.1 ≠ 1 → orderOf x.1 = p := by
    intro P x hx1
    have hdvd : orderOf x.1 ∣ p := by
      have hd0 : orderOf x ∣ Nat.card P := orderOf_dvd_natCard x
      rwa [hP_card P, ← Subgroup.orderOf_coe x] at hd0
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exfalso; exact hx1 (orderOf_eq_one_iff.mp h1)
    · exact hp_eq
  let f (s : Src) : Dst := ⟨s.2.1.1, hord_p s.1 s.2.1 s.2.2⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨P₁, ⟨x₁, hx₁⟩⟩ ⟨P₂, ⟨x₂, hx₂⟩⟩ h
    have hg : x₁.1 = x₂.1 := congrArg Subtype.val h
    have hP_eq : P₁ = P₂ := by
      apply Sylow.ext
      have hz_le₁ : Subgroup.zpowers x₁.1 ≤ P₁.toSubgroup := Subgroup.zpowers_le.mpr x₁.2
      have hz_le₂ : Subgroup.zpowers x₁.1 ≤ P₂.toSubgroup := by
        rw [hg]; exact Subgroup.zpowers_le.mpr x₂.2
      have hz_card : Nat.card (Subgroup.zpowers x₁.1) = p := by
        rw [Nat.card_zpowers, hord_p P₁ x₁ hx₁]
      have eq_of_le_card : ∀ (H : Subgroup S), Subgroup.zpowers x₁.1 ≤ H → Nat.card H = p →
          Subgroup.zpowers x₁.1 = H := by
        intro H hle hH
        let _ : Fintype (Subgroup.zpowers x₁.1) := Fintype.ofFinite _
        let _ : Fintype H := Fintype.ofFinite _
        let inc (z : Subgroup.zpowers x₁.1) : H := ⟨z.1, hle z.2⟩
        have hinj : Function.Injective inc := fun a b hab =>
          Subtype.ext (congrArg (Subtype.val : H → S) hab)
        have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
          ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hz_card, hH]⟩
        apply le_antisymm hle
        intro y hy; obtain ⟨z, hz⟩ := hbij.2 ⟨y, hy⟩
        have hzy : z.1 = y := congrArg Subtype.val hz; rw [← hzy]; exact z.2
      exact (eq_of_le_card P₁.toSubgroup hz_le₁ (hP_card P₁)).symm.trans
        (eq_of_le_card P₂.toSubgroup hz_le₂ (hP_card P₂))
    subst hP_eq
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hg)))
  let _ : ∀ P : Sylow p S, Fintype {x : P // x.1 ≠ 1} := fun _ => Fintype.ofFinite _
  let _ : Fintype Src := Sigma.instFintype
  let _ : Fintype Dst := Fintype.ofFinite Dst
  have hcard_fib : ∀ P : Sylow p S, Fintype.card {x : P // x.1 ≠ 1} = p - 1 := by
    intro P
    rw [← Nat.card_eq_fintype_card]
    exact (nat_card_subtype_val_ne_one P.toSubgroup).trans (by rw [show Nat.card P.toSubgroup = p from hP_card P])
  have hSrc_card : Fintype.card Src = Nat.card (Sylow p S) * (p - 1) := by
    rw [Fintype.card_sigma, Finset.sum_congr rfl fun P _ => hcard_fib P,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
  rw [← hSrc_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf_inj


/-- Every finite nonabelian simple group has order at least `60`. -/
theorem sixty_le_card_of_simple_noncomm (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) : 60 ≤ Nat.card S := by
  classical
  by_contra hlt
  have hgt1 : 1 < Nat.card S := Finite.one_lt_card
  set n := Nat.card S with hn_def
  have hn_eq : Nat.card S = n := rfl
  interval_cases n
  · exact not_card_prime_pow hnc 2 1 (by decide) hn_eq -- 2
  · exact not_card_prime_pow hnc 3 1 (by decide) hn_eq -- 3
  · exact not_card_prime_pow hnc 2 2 (by decide) hn_eq -- 4
  · exact not_card_prime_pow hnc 5 1 (by decide) hn_eq -- 5
  · exact not_card_eq_pow_mul_of_not_dvd_fact 3 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 6
  · exact not_card_prime_pow hnc 7 1 (by decide) hn_eq -- 7
  · exact not_card_prime_pow hnc 2 3 (by decide) hn_eq -- 8
  · exact not_card_prime_pow hnc 3 2 (by decide) hn_eq -- 9
  · exact not_card_eq_pow_mul_of_not_dvd_fact 5 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 10
  · exact not_card_prime_pow hnc 11 1 (by decide) hn_eq -- 11
  · exact not_card_eq_pow_mul_of_not_dvd_fact 2 2 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 12
  · exact not_card_prime_pow hnc 13 1 (by decide) hn_eq -- 13
  · exact not_card_eq_pow_mul_of_not_dvd_fact 7 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 14
  · exact not_card_eq_pow_mul_of_not_dvd_fact 5 1 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 15
  · exact not_card_prime_pow hnc 2 4 (by decide) hn_eq -- 16
  · exact not_card_prime_pow hnc 17 1 (by decide) hn_eq -- 17
  · exact not_card_eq_pow_mul_of_not_dvd_fact 3 2 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 18
  · exact not_card_prime_pow hnc 19 1 (by decide) hn_eq -- 19
  · exact not_card_eq_pow_mul_of_not_dvd_fact 5 1 4 (by decide) (by decide) (by decide) (by decide) hn_eq -- 20
  · exact not_card_eq_pow_mul_of_not_dvd_fact 7 1 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 21
  · exact not_card_eq_pow_mul_of_not_dvd_fact 11 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 22
  · exact not_card_prime_pow hnc 23 1 (by decide) hn_eq -- 23
  · exact not_card_eq_pow_mul_of_not_dvd_fact 2 3 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 24
  · exact not_card_prime_pow hnc 5 2 (by decide) hn_eq -- 25
  · exact not_card_eq_pow_mul_of_not_dvd_fact 13 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 26
  · exact not_card_prime_pow hnc 3 3 (by decide) hn_eq -- 27
  · exact not_card_eq_pow_mul_of_not_dvd_fact 7 1 4 (by decide) (by decide) (by decide) (by decide) hn_eq -- 28
  · exact not_card_prime_pow hnc 29 1 (by decide) hn_eq -- 29
  · -- 30 = 2 * 3 * 5
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Finite (Sylow 5 S) := finite_sylow S 5
    let _ : Finite (Sylow 3 S) := finite_sylow S 3
    have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := two_le_card_sylow hnc (by decide) (by omega)
    have h3_ge2 : 2 ≤ Nat.card (Sylow 3 S) := two_le_card_sylow hnc (by decide) (by omega)
    have hP5_card : ∀ P : Sylow 5 S, Nat.card P = 5 := fun P =>
      sylow_card_of_eq_pow_mul 5 1 6 (by decide) (by decide) (by decide) hn_eq P
    have hP3_card : ∀ P : Sylow 3 S, Nat.card P = 3 := fun P =>
      sylow_card_of_eq_pow_mul 3 1 10 (by decide) (by decide) (by decide) hn_eq P
    let P5₀ : Sylow 5 S := Classical.arbitrary _
    let P3₀ : Sylow 3 S := Classical.arbitrary _
    have h5_idx : P5₀.toSubgroup.index = 6 := by
      have h := P5₀.toSubgroup.index_mul_card
      change P5₀.toSubgroup.index * Nat.card P5₀ = Nat.card S at h
      rw [hP5_card P5₀, hn_eq] at h; omega
    have h3_idx : P3₀.toSubgroup.index = 10 := by
      have h := P3₀.toSubgroup.index_mul_card
      change P3₀.toSubgroup.index * Nat.card P3₀ = Nat.card S at h
      rw [hP3_card P3₀, hn_eq] at h; omega
    have h5_dvd : Nat.card (Sylow 5 S) ∣ 6 := h5_idx ▸ Sylow.card_dvd_index P5₀
    have h3_dvd : Nat.card (Sylow 3 S) ∣ 10 := h3_idx ▸ Sylow.card_dvd_index P3₀
    have h5_mod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
    have h3_mod : Nat.card (Sylow 3 S) % 3 = 1 := card_sylow_modEq_one 3 S
    have hn5 : Nat.card (Sylow 5 S) = 6 := by
      have hle : Nat.card (Sylow 5 S) ≤ 6 := Nat.le_of_dvd (by decide) h5_dvd
      set c5 := Nat.card (Sylow 5 S)
      interval_cases c5 <;> omega
    have hn3 : Nat.card (Sylow 3 S) = 10 := by
      have hle : Nat.card (Sylow 3 S) ≤ 10 := Nat.le_of_dvd (by decide) h3_dvd
      set c3 := Nat.card (Sylow 3 S)
      interval_cases c3 <;> omega
    have hc5 := card_orderOf_prime_ge_sylow_mul (p := 5) (by decide) hP5_card
    have hc3 := card_orderOf_prime_ge_sylow_mul (p := 3) (by decide) hP3_card
    rw [hn5] at hc5; rw [hn3] at hc3
    let _ : Fintype S := Fintype.ofFinite S
    let E5 := {g : S // orderOf g = 5}
    let E3 := {g : S // orderOf g = 3}
    let _ : Fintype E5 := Fintype.ofFinite E5
    let _ : Fintype E3 := Fintype.ofFinite E3
    let emb : E5 ⊕ E3 → S := Sum.elim Subtype.val Subtype.val
    have hemb_inj : Function.Injective emb := by
      rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exfalso; have h1 := a.2; rw [show a.1 = b.1 from h, b.2] at h1; omega
      · exfalso; have h1 := a.2; rw [show a.1 = b.1 from h, b.2] at h1; omega
      · exact congrArg Sum.inr (Subtype.ext h)
    have hsum := Fintype.card_le_of_injective emb hemb_inj
    rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hn_eq] at hsum
    change 6 * 4 ≤ Nat.card E5 at hc5
    change 10 * 2 ≤ Nat.card E3 at hc3
    omega
  · exact not_card_prime_pow hnc 31 1 (by decide) hn_eq -- 31
  · exact not_card_prime_pow hnc 2 5 (by decide) hn_eq -- 32
  · exact not_card_eq_pow_mul_of_not_dvd_fact 11 1 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 33
  · exact not_card_eq_pow_mul_of_not_dvd_fact 17 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 34
  · exact not_card_eq_pow_mul_of_not_dvd_fact 7 1 5 (by decide) (by decide) (by decide) (by decide) hn_eq -- 35
  · exact not_card_eq_pow_mul_of_not_dvd_fact 3 2 4 (by decide) (by decide) (by decide) (by decide) hn_eq -- 36
  · exact not_card_prime_pow hnc 37 1 (by decide) hn_eq -- 37
  · exact not_card_eq_pow_mul_of_not_dvd_fact 19 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 38
  · exact not_card_eq_pow_mul_of_not_dvd_fact 13 1 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 39
  · -- 40 = 2^3 * 5
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Finite (Sylow 5 S) := finite_sylow S 5
    have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := two_le_card_sylow hnc (by decide) (by omega)
    let P5₀ : Sylow 5 S := Classical.arbitrary _
    have hP5_card : Nat.card P5₀ = 5 :=
      sylow_card_of_eq_pow_mul 5 1 8 (by decide) (by decide) (by decide) hn_eq P5₀
    have h5_idx : P5₀.toSubgroup.index = 8 := by
      have h := P5₀.toSubgroup.index_mul_card
      change P5₀.toSubgroup.index * Nat.card P5₀ = Nat.card S at h
      rw [hP5_card, hn_eq] at h; omega
    have h5_dvd : Nat.card (Sylow 5 S) ∣ 8 := h5_idx ▸ Sylow.card_dvd_index P5₀
    have h5_mod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
    have hle : Nat.card (Sylow 5 S) ≤ 8 := Nat.le_of_dvd (by decide) h5_dvd
    set c5 := Nat.card (Sylow 5 S)
    interval_cases c5 <;> omega
  · exact not_card_prime_pow hnc 41 1 (by decide) hn_eq -- 41
  · exact not_card_eq_pow_mul_of_not_dvd_fact 7 1 6 (by decide) (by decide) (by decide) (by decide) hn_eq -- 42
  · exact not_card_prime_pow hnc 43 1 (by decide) hn_eq -- 43
  · exact not_card_eq_pow_mul_of_not_dvd_fact 11 1 4 (by decide) (by decide) (by decide) (by decide) hn_eq -- 44
  · exact not_card_eq_pow_mul_of_not_dvd_fact 3 2 5 (by decide) (by decide) (by decide) (by decide) hn_eq -- 45
  · exact not_card_eq_pow_mul_of_not_dvd_fact 23 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 46
  · exact not_card_prime_pow hnc 47 1 (by decide) hn_eq -- 47
  · exact not_card_eq_pow_mul_of_not_dvd_fact 2 4 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 48
  · exact not_card_prime_pow hnc 7 2 (by decide) hn_eq -- 49
  · exact not_card_eq_pow_mul_of_not_dvd_fact 5 2 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 50
  · exact not_card_eq_pow_mul_of_not_dvd_fact 17 1 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 51
  · exact not_card_eq_pow_mul_of_not_dvd_fact 13 1 4 (by decide) (by decide) (by decide) (by decide) hn_eq -- 52
  · exact not_card_prime_pow hnc 53 1 (by decide) hn_eq -- 53
  · exact not_card_eq_pow_mul_of_not_dvd_fact 3 3 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 54
  · exact not_card_eq_pow_mul_of_not_dvd_fact 11 1 5 (by decide) (by decide) (by decide) (by decide) hn_eq -- 55
  · -- 56 = 2^3 * 7
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    let _ : Finite (Sylow 7 S) := finite_sylow S 7
    let _ : Finite (Sylow 2 S) := finite_sylow S 2
    have h7_ge2 : 2 ≤ Nat.card (Sylow 7 S) := two_le_card_sylow hnc (by decide) (by omega)
    have h2_ge2 : 2 ≤ Nat.card (Sylow 2 S) := two_le_card_sylow hnc (by decide) (by omega)
    have hP7_card : ∀ P : Sylow 7 S, Nat.card P = 7 := fun P =>
      sylow_card_of_eq_pow_mul 7 1 8 (by decide) (by decide) (by decide) hn_eq P
    have hP2_card : ∀ P : Sylow 2 S, Nat.card P = 8 := fun P =>
      sylow_card_of_eq_pow_mul 2 3 7 (by decide) (by decide) (by decide) hn_eq P
    let P7₀ : Sylow 7 S := Classical.arbitrary _
    have h7_idx : P7₀.toSubgroup.index = 8 := by
      have h := P7₀.toSubgroup.index_mul_card
      change P7₀.toSubgroup.index * Nat.card P7₀ = Nat.card S at h
      rw [hP7_card P7₀, hn_eq] at h; omega
    have h7_dvd : Nat.card (Sylow 7 S) ∣ 8 := h7_idx ▸ Sylow.card_dvd_index P7₀
    have h7_mod : Nat.card (Sylow 7 S) % 7 = 1 := card_sylow_modEq_one 7 S
    have hn7 : Nat.card (Sylow 7 S) = 8 := by
      have hle : Nat.card (Sylow 7 S) ≤ 8 := Nat.le_of_dvd (by decide) h7_dvd
      set c7 := Nat.card (Sylow 7 S)
      interval_cases c7 <;> omega
    have hc7 := card_orderOf_prime_ge_sylow_mul (p := 7) (by decide) hP7_card
    rw [hn7] at hc7
    have hnt_syl2 : Nontrivial (Sylow 2 S) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨P₁, P₂, hP12⟩ := exists_pair_ne (Sylow 2 S)
    have hnot_le : ¬ (P₂.toSubgroup ≤ P₁.toSubgroup) := by
      intro hle
      apply hP12; apply Sylow.ext
      let _ : Fintype P₂.toSubgroup := Fintype.ofFinite _
      let _ : Fintype P₁.toSubgroup := Fintype.ofFinite _
      let inc (x : P₂.toSubgroup) : P₁.toSubgroup := ⟨x.1, hle x.2⟩
      have hinj : Function.Injective inc := fun a b h =>
        Subtype.ext (congrArg (Subtype.val : P₁.toSubgroup → S) h)
      have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
        ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          show Nat.card P₂.toSubgroup = 8 from hP2_card P₂,
          show Nat.card P₁.toSubgroup = 8 from hP2_card P₁]⟩
      apply le_antisymm _ hle
      intro y hy; obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
      have hxy : x.1 = y := congrArg Subtype.val hx; rw [← hxy]; exact x.2
    obtain ⟨y₀, hy₀P₂, hy₀_notP₁⟩ : ∃ y₀ ∈ P₂.toSubgroup, y₀ ∉ P₁.toSubgroup := by
      by_contra! hall; exact hnot_le hall
    let _ : Fintype S := Fintype.ofFinite S
    let E7 := {g : S // orderOf g = 7}
    let _ : Fintype E7 := Fintype.ofFinite E7
    let _ : Fintype P₁.toSubgroup := Fintype.ofFinite _
    let emb : E7 ⊕ (Unit ⊕ P₁.toSubgroup) → S := fun s =>
      match s with
      | Sum.inl g => g.1
      | Sum.inr (Sum.inl ()) => y₀
      | Sum.inr (Sum.inr x) => x.1
    have hord_dvd8 : ∀ (P : Sylow 2 S) (z : P.toSubgroup), orderOf z.1 ∣ 8 := fun P z => by
      have hd0 : orderOf z ∣ Nat.card P.toSubgroup := orderOf_dvd_natCard z
      rwa [show Nat.card P.toSubgroup = 8 from hP2_card P, ← Subgroup.orderOf_coe z] at hd0
    have hemb_inj : Function.Injective emb := by
      rintro (a | (⟨⟩ | a)) (b | (⟨⟩ | b)) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exfalso; have hd := hord_dvd8 P₂ ⟨y₀, hy₀P₂⟩
        change orderOf y₀ ∣ 8 at hd; rw [← show a.1 = y₀ from h, a.2] at hd; omega
      · exfalso; have hd := hord_dvd8 P₁ b
        rw [← show a.1 = b.1 from h, a.2] at hd; omega
      · exfalso; have hd := hord_dvd8 P₂ ⟨y₀, hy₀P₂⟩
        change orderOf y₀ ∣ 8 at hd; rw [show y₀ = b.1 from h, b.2] at hd; omega
      · rfl
      · exfalso; exact hy₀_notP₁ ((show y₀ = b.1 from h) ▸ b.2)
      · exfalso; have hd := hord_dvd8 P₁ a
        rw [show a.1 = b.1 from h, b.2] at hd; omega
      · exfalso; exact hy₀_notP₁ ((show a.1 = y₀ from h) ▸ a.2)
      · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h)
    have hsum := Fintype.card_le_of_injective emb hemb_inj
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, show Nat.card P₁.toSubgroup = 8 from hP2_card P₁,
      hn_eq] at hsum
    change 8 * 6 ≤ Nat.card E7 at hc7
    omega
  · exact not_card_eq_pow_mul_of_not_dvd_fact 19 1 3 (by decide) (by decide) (by decide) (by decide) hn_eq -- 57
  · exact not_card_eq_pow_mul_of_not_dvd_fact 29 1 2 (by decide) (by decide) (by decide) (by decide) hn_eq -- 58
  · exact not_card_prime_pow hnc 59 1 (by decide) hn_eq -- 59


/-! ### Part 2: Classification of Simple Groups of Order `60` (`S ≃* A_5`) and 2-Generation -/

/-- Any group of order `4` is commutative. -/
lemma comm_of_card_four {G : Type*} [Group G] [Finite G] (hcard : Nat.card G = 4) :
    IsMulCommutative G := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hcard

/-- If a finite nonabelian simple group `S` of order `60` has a subgroup `H` of index `5`,
then `S ≃* alternatingGroup (Fin 5)`. -/
lemma iso_alternating_of_index_five {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 60)
    (H : Subgroup S) (hidx : H.index = 5) :
    Nonempty (S ≃* alternatingGroup (Fin 5)) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (S ⧸ H) := Fintype.ofFinite (S ⧸ H)
  have hcard_Q : Fintype.card (S ⧸ H) = 5 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx]
  let eQ : S ⧸ H ≃ Fin 5 := Fintype.equivFinOfCardEq hcard_Q
  let φ₀ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hH_ne_top : H ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hidx; omega
  have hφ₀_inj : Function.Injective φ₀ := toPermHom_quotient_injective H hH_ne_top
  let φ : S →* Equiv.Perm (Fin 5) := (permCongrMulEquiv eQ).toMonoidHom.comp φ₀
  have hφ_inj : Function.Injective φ := (permCongrMulEquiv eQ).injective.comp hφ₀_inj
  let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ
  have hψ_top : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
    · exfalso; apply hnc
      have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
      exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
    · exact htop
  have hmem_alt : ∀ x : S, φ x ∈ alternatingGroup (Fin 5) := fun x => by
    have hx : x ∈ ψ.ker := by rw [hψ_top]; trivial
    exact Equiv.Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp hx)
  let φ_alt : S →* alternatingGroup (Fin 5) :=
    { toFun := fun x => ⟨φ x, hmem_alt x⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ a b) }
  have hφ_alt_inj : Function.Injective φ_alt := fun a b h =>
    hφ_inj (congrArg Subtype.val h)
  have hcard_alt : Fintype.card (alternatingGroup (Fin 5)) = 60 := by decide
  have hcard_S : Fintype.card S = 60 := by rwa [← Nat.card_eq_fintype_card]
  have hbij : Function.Bijective φ_alt := (Fintype.bijective_iff_injective_and_card φ_alt).mpr
    ⟨hφ_alt_inj, hcard_S.trans hcard_alt.symm⟩
  exact ⟨MulEquiv.ofBijective φ_alt hbij⟩

/-- Every finite nonabelian simple group `S` of order `60` is isomorphic to `alternatingGroup (Fin 5)`. -/
theorem simple_order_60_equiv_A5 (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 60) :
    Nonempty (S ≃* alternatingGroup (Fin 5)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Finite (Sylow 2 S) := finite_sylow S 2
  let _ : Finite (Sylow 5 S) := finite_sylow S 5
  have h2_ge2 : 2 ≤ Nat.card (Sylow 2 S) := two_le_card_sylow hnc (by decide) (by omega)
  have hP2_card : ∀ P : Sylow 2 S, Nat.card P = 4 := fun P =>
    sylow_card_of_eq_pow_mul 2 2 15 (by decide) (by decide) (by decide) hcard P
  let P₀ : Sylow 2 S := Classical.arbitrary _
  have h2_idx : P₀.toSubgroup.index = 15 := by
    have h := P₀.toSubgroup.index_mul_card
    change P₀.toSubgroup.index * Nat.card P₀ = Nat.card S at h
    rw [hP2_card P₀, hcard] at h; omega
  have h2_dvd : Nat.card (Sylow 2 S) ∣ 15 := h2_idx ▸ Sylow.card_dvd_index P₀
  have h2_le15 : Nat.card (Sylow 2 S) ≤ 15 := Nat.le_of_dvd (by decide) h2_dvd
  have hn2_cases : Nat.card (Sylow 2 S) = 3 ∨ Nat.card (Sylow 2 S) = 5 ∨
      Nat.card (Sylow 2 S) = 15 := by
    set c2 := Nat.card (Sylow 2 S)
    interval_cases c2 <;> omega
  have hnorm_idx : (Subgroup.normalizer (P₀ : Set S)).index = Nat.card (Sylow 2 S) :=
    (Sylow.card_eq_index_normalizer P₀).symm
  rcases hn2_cases with hc3 | hc5 | hc15
  · exfalso
    have hidx3 : (Subgroup.normalizer (P₀ : Set S)).index = 3 := hnorm_idx.trans hc3
    have hne_top : Subgroup.normalizer (P₀ : Set S) ≠ ⊤ := by
      intro htop; rw [htop, Subgroup.index_top] at hidx3; omega
    have hdvd := card_dvd_index_factorial (Subgroup.normalizer (P₀ : Set S)) hne_top
    rw [hcard, hidx3] at hdvd
    revert hdvd; decide
  · exact iso_alternating_of_index_five hnc hcard (Subgroup.normalizer (P₀ : Set S))
      (hnorm_idx.trans hc5)
  · by_cases hex_inter : ∃ P₁ P₂ : Sylow 2 S, P₁ ≠ P₂ ∧ P₁.toSubgroup ⊓ P₂.toSubgroup ≠ ⊥
    · obtain ⟨P₁, P₂, hne12, hI_ne_bot⟩ := hex_inter
      obtain ⟨t, ht_mem, ht_ne1⟩ : ∃ t ∈ P₁.toSubgroup ⊓ P₂.toSubgroup, t ≠ (1 : S) := by
        by_contra! hall
        exact hI_ne_bot (eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (hall x hx))
      have hcomm₁ : IsMulCommutative P₁.toSubgroup := comm_of_card_four (hP2_card P₁)
      have hcomm₂ : IsMulCommutative P₂.toSubgroup := comm_of_card_four (hP2_card P₂)
      let C := Subgroup.centralizer ({t} : Set S)
      have hP1_le_C : P₁.toSubgroup ≤ C := by
        intro x hx y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact congrArg Subtype.val (hcomm₁.is_comm.comm ⟨t, ht_mem.1⟩ ⟨x, hx⟩)
      have hP2_le_C : P₂.toSubgroup ≤ C := by
        intro x hx y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact congrArg Subtype.val (hcomm₂.is_comm.comm ⟨t, ht_mem.2⟩ ⟨x, hx⟩)
      have h4_dvd_C : 4 ∣ Nat.card C := by
        rw [← show Nat.card P₁.toSubgroup = 4 from hP2_card P₁]
        exact Subgroup.card_dvd_of_le hP1_le_C
      have h4_lt_C : 4 < Nat.card C := by
        by_contra hle4
        have hc4 : Nat.card C = 4 := by
          have hpos : 0 < Nat.card C := Nat.card_pos
          have := Nat.le_of_dvd hpos h4_dvd_C; omega
        have eq_C : ∀ (P : Sylow 2 S), P.toSubgroup ≤ C → P.toSubgroup = C := fun P hle => by
          let _ : Fintype P.toSubgroup := Fintype.ofFinite _
          let _ : Fintype C := Fintype.ofFinite _
          let inc (x : P.toSubgroup) : C := ⟨x.1, hle x.2⟩
          have hinj : Function.Injective inc := fun a b h =>
            Subtype.ext (congrArg (Subtype.val : C → S) h)
          have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
            ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
              show Nat.card P.toSubgroup = 4 from hP2_card P, hc4]⟩
          apply le_antisymm hle
          intro y hy; obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
          have hxy : x.1 = y := congrArg Subtype.val hx; rw [← hxy]; exact x.2
        exact hne12 (Sylow.ext ((eq_C P₁ hP1_le_C).trans (eq_C P₂ hP2_le_C).symm))
      have hC_ne_top : C ≠ ⊤ := by
        intro htop
        have ht_cent : t ∈ Subgroup.center S := by
          rw [Subgroup.mem_center_iff]
          intro g
          have hgC : g ∈ C := htop ▸ Subgroup.mem_top g
          exact (hgC t rfl).symm
        have hZ_ne_bot : Subgroup.center S ≠ ⊥ := by
          intro hbot; exact ht_ne1 (Subgroup.mem_bot.mp (hbot ▸ ht_cent))
        have hZ_top : Subgroup.center S = ⊤ :=
          (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
            hZ_ne_bot
        exact hnc ⟨⟨fun a b => Subgroup.mem_center_iff.mp (hZ_top ▸ Subgroup.mem_top b) a⟩⟩
      have hC_dvd_60 : Nat.card C ∣ 60 := hcard ▸ C.card_subgroup_dvd_card
      have hC_lt_60 : Nat.card C < 60 := by
        by_contra hge60
        have hc60 : Nat.card C = 60 := le_antisymm (Nat.le_of_dvd (by decide) hC_dvd_60) (by omega)
        have hidx1 : C.index = 1 := by
          have hm := C.index_mul_card; rw [hc60, hcard] at hm; omega
        exact hC_ne_top (Subgroup.index_eq_one.mp hidx1)
      have hC_12_or_20 : Nat.card C = 12 ∨ Nat.card C = 20 := by
        set c := Nat.card C
        interval_cases c <;> omega
      rcases hC_12_or_20 with hc12 | hc20
      · have hidx5 : C.index = 5 := by
          have hm := C.index_mul_card; rw [hc12, hcard] at hm; omega
        exact iso_alternating_of_index_five hnc hcard C hidx5
      · exfalso
        have hidx3 : C.index = 3 := by
          have hm := C.index_mul_card; rw [hc20, hcard] at hm; omega
        have hdvd := card_dvd_index_factorial C hC_ne_top
        rw [hcard, hidx3] at hdvd
        revert hdvd; decide
    · exfalso
      have hall_triv : ∀ P₁ P₂ : Sylow 2 S, P₁ ≠ P₂ → P₁.toSubgroup ⊓ P₂.toSubgroup = ⊥ :=
        fun P₁ P₂ hne => Classical.byContradiction fun h => hex_inter ⟨P₁, P₂, hne, h⟩
      have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := two_le_card_sylow hnc (by decide) (by omega)
      have hP5_card : ∀ P : Sylow 5 S, Nat.card P = 5 := fun P =>
        sylow_card_of_eq_pow_mul 5 1 12 (by decide) (by decide) (by decide) hcard P
      let P5₀ : Sylow 5 S := Classical.arbitrary _
      have h5_idx : P5₀.toSubgroup.index = 12 := by
        have h := P5₀.toSubgroup.index_mul_card
        change P5₀.toSubgroup.index * Nat.card P5₀ = Nat.card S at h
        rw [hP5_card P5₀, hcard] at h; omega
      have h5_dvd : Nat.card (Sylow 5 S) ∣ 12 := h5_idx ▸ Sylow.card_dvd_index P5₀
      have h5_mod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
      have hn5 : Nat.card (Sylow 5 S) = 6 := by
        have hle : Nat.card (Sylow 5 S) ≤ 12 := Nat.le_of_dvd (by decide) h5_dvd
        set c5 := Nat.card (Sylow 5 S)
        interval_cases c5 <;> omega
      have hc5 := card_orderOf_prime_ge_sylow_mul (p := 5) (by decide) hP5_card
      rw [hn5] at hc5
      let _ : Fintype S := Fintype.ofFinite S
      let _ : Fintype (Sylow 2 S) := Fintype.ofFinite _
      let _ : ∀ P : Sylow 2 S, Fintype {x : P // x.1 ≠ 1} := fun _ => Fintype.ofFinite _
      let Src2 := Σ P : Sylow 2 S, {x : P // x.1 ≠ 1}
      let _ : Fintype Src2 := Sigma.instFintype
      let E5 := {g : S // orderOf g = 5}
      let _ : Fintype E5 := Fintype.ofFinite E5
      have hSrc2_card : Fintype.card Src2 = 45 := by
        have hfib : ∀ P : Sylow 2 S, Fintype.card {x : P // x.1 ≠ 1} = 3 := by
          intro P
          rw [← Nat.card_eq_fintype_card]
          exact (nat_card_subtype_val_ne_one P.toSubgroup).trans
            (by rw [show Nat.card P.toSubgroup = 4 from hP2_card P])
        rw [Fintype.card_sigma, Finset.sum_congr rfl fun P _ => hfib P,
          Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hc15, smul_eq_mul]
      let emb : E5 ⊕ Src2 → S := fun s =>
        match s with
        | Sum.inl g => g.1
        | Sum.inr ⟨_, x⟩ => x.1.1
      have hord_dvd4 : ∀ (P : Sylow 2 S) (x : P), orderOf x.1 ∣ 4 := fun P x => by
        have hd0 : orderOf x ∣ Nat.card P := orderOf_dvd_natCard x
        rwa [hP2_card P, ← Subgroup.orderOf_coe x] at hd0
      have hemb_inj : Function.Injective emb := by
        rintro (a | ⟨P₁, x₁, hx₁⟩) (b | ⟨P₂, x₂, hx₂⟩) h
        · exact congrArg Sum.inl (Subtype.ext h)
        · exfalso; have hd := hord_dvd4 P₂ x₂
          rw [← show a.1 = x₂.1 from h, a.2] at hd; omega
        · exfalso; have hd := hord_dvd4 P₁ x₁
          rw [show x₁.1 = b.1 from h, b.2] at hd; omega
        · by_cases hP : P₁ = P₂
          · subst hP
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext h))))
          · exfalso
            have hmem : x₁.1 ∈ P₁.toSubgroup ⊓ P₂.toSubgroup :=
              ⟨x₁.2, (show x₁.1 = x₂.1 from h) ▸ x₂.2⟩
            rw [hall_triv P₁ P₂ hP, Subgroup.mem_bot] at hmem
            exact hx₁ hmem
      have hsum := Fintype.card_le_of_injective emb hemb_inj
      rw [Fintype.card_sum, hSrc2_card, ← Nat.card_eq_fintype_card (α := E5),
        ← Nat.card_eq_fintype_card (α := S), hcard] at hsum
      change 6 * 4 ≤ Nat.card E5 at hc5
      omega

end OMA.SimpleSmallOrders

namespace OMA.BurnsideMinFacCube

/-- Finiteness of `Sylow p S` for finite `S`. -/
lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

/-- A finite nonabelian simple group cannot have prime-power order `p ^ k`. -/
lemma not_card_prime_pow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k : ℕ) (hp : p.Prime)
    (hcard : Nat.card S = p ^ k) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p S := IsPGroup.of_card hcard
  have hbot_lt : ⊥ < Subgroup.center S := hP.bot_lt_center
  have htop : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
      hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : b ∈ Subgroup.center S := htop ▸ Subgroup.mem_top b
  exact Subgroup.mem_center_iff.mp hb a

/-- Helper: `x ^ (n % p) = x ^ n` when `x ^ p = 1`. -/
lemma pow_mod_eq_pow {G : Type*} [Group G] {p : ℕ} {x : G} (hxp : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n p]
  rw [pow_add, pow_mul, hxp, one_pow, mul_one]

/-- Number of elements of `α` outside a predicate `Q` equals `|α| - |{x // Q x}|`. -/
lemma nat_card_compl_subtype {α : Type*} [Finite α] (Q : α → Prop) :
    Nat.card {x : α // ¬ Q x} = Nat.card α - Nat.card {x : α // Q x} := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hsum : Fintype.card ({x : α // Q x} ⊕ {x : α // ¬ Q x}) = Fintype.card α :=
    Fintype.card_congr (Equiv.sumCompl Q)
  rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at hsum
  omega

/-- Evaluation homomorphism `Multiplicative (ZMod p × ZMod p) →* G` for commuting `u₁, u₂` of exponent `p`. -/
def evalPairHom {G : Type*} [Group G] (hcomm : IsMulCommutative G) {p : ℕ} [NeZero p]
    (hexp : ∀ x : G, x ^ p = 1) (u₁ u₂ : G) :
    Multiplicative (ZMod p × ZMod p) →* G where
  toFun m := u₁ ^ (Multiplicative.toAdd m).1.val * u₂ ^ (Multiplicative.toAdd m).2.val
  map_one' := by
    change u₁ ^ (0 : ZMod p).val * u₂ ^ (0 : ZMod p).val = 1
    simp
  map_mul' m n := by
    let a₁ := (Multiplicative.toAdd m).1
    let b₁ := (Multiplicative.toAdd m).2
    let a₂ := (Multiplicative.toAdd n).1
    let b₂ := (Multiplicative.toAdd n).2
    change u₁ ^ (a₁ + a₂).val * u₂ ^ (b₁ + b₂).val =
      (u₁ ^ a₁.val * u₂ ^ b₁.val) * (u₁ ^ a₂.val * u₂ ^ b₂.val)
    rw [ZMod.val_add, ZMod.val_add, pow_mod_eq_pow (hexp u₁), pow_mod_eq_pow (hexp u₂),
      pow_add, pow_add]
    have hc : u₂ ^ b₁.val * u₁ ^ a₂.val = u₁ ^ a₂.val * u₂ ^ b₁.val :=
      hcomm.is_comm.comm _ _
    calc (u₁ ^ a₁.val * u₁ ^ a₂.val) * (u₂ ^ b₁.val * u₂ ^ b₂.val)
        = u₁ ^ a₁.val * (u₁ ^ a₂.val * u₂ ^ b₁.val) * u₂ ^ b₂.val := by group
      _ = u₁ ^ a₁.val * (u₂ ^ b₁.val * u₁ ^ a₂.val) * u₂ ^ b₂.val := by rw [hc]
      _ = (u₁ ^ a₁.val * u₂ ^ b₁.val) * (u₁ ^ a₂.val * u₂ ^ b₂.val) := by group

/-- `evalPairHom` is bijective when `|G| = p ^ 2`, `u₁ ≠ 1`, and `u₂ ∉ zpowers u₁`. -/
lemma evalPairHom_bijective {G : Type*} [Group G] [Finite G] (hcomm : IsMulCommutative G)
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hcard : Nat.card G = p ^ 2)
    (hexp : ∀ x : G, x ^ p = 1) {u₁ u₂ : G} (hu₁ : u₁ ≠ 1) (hu₂ : u₂ ∉ Subgroup.zpowers u₁) :
    Function.Bijective (evalPairHom hcomm hexp u₁ u₂) := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let _ : Fintype G := Fintype.ofFinite G
  let φ := evalPairHom hcomm hexp u₁ u₂
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro m hm
    let a := (Multiplicative.toAdd m).1
    let b := (Multiplicative.toAdd m).2
    have hprod : u₁ ^ a.val * u₂ ^ b.val = 1 := MonoidHom.mem_ker.mp hm
    have hb0 : b = 0 := by
      by_contra hb_ne
      let c : ZMod p := b⁻¹
      have hbc : b * c = 1 := mul_inv_cancel₀ hb_ne
      have hbc_val : (b.val * c.val) % p = 1 := by
        have h1 := congrArg ZMod.val hbc
        rwa [ZMod.val_mul, ZMod.val_one p] at h1
      have hpow_c : (u₁ ^ a.val * u₂ ^ b.val) ^ c.val = 1 := by rw [hprod, one_pow]
      have hcomm_ab : Commute (u₁ ^ a.val) (u₂ ^ b.val) := hcomm.is_comm.comm _ _
      rw [hcomm_ab.mul_pow, ← pow_mul, ← pow_mul, ← pow_mod_eq_pow (hexp u₂), hbc_val, pow_one] at hpow_c
      have hu₂_eq : u₂ = (u₁ ^ (a.val * c.val))⁻¹ := (inv_eq_of_mul_eq_one_right hpow_c).symm
      rw [hu₂_eq] at hu₂
      exact hu₂ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers u₁) _))
    have ha0 : a = 0 := by
      rw [hb0, ZMod.val_zero, pow_zero, mul_one] at hprod
      have hord_u₁ : orderOf u₁ = p := by
        have hd := orderOf_dvd_of_pow_eq_one (hexp u₁)
        rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp_eq
        · exact absurd (orderOf_eq_one_iff.mp h1) hu₁
        · exact hp_eq
      have hdvd_a : p ∣ a.val := by
        have hd0 := orderOf_dvd_of_pow_eq_one hprod
        rwa [hord_u₁] at hd0
      have ha_val0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_a a.val_lt
      exact (ZMod.val_eq_zero a).mp ha_val0
    have hm_zero : Multiplicative.toAdd m = (0, 0) := Prod.ext ha0 hb0
    exact Subgroup.mem_bot.mpr (Multiplicative.toAdd.injective hm_zero)
  have hcard_dom : Fintype.card (Multiplicative (ZMod p × ZMod p)) = Fintype.card G := by
    rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod, ZMod.card,
      ← sq, ← Nat.card_eq_fintype_card, hcard]
  exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_dom⟩

/-- If `G` is a finite group of order `p ^ 2` (`p` prime) that is not cyclic, then
`Nat.card (MulAut G) = (p ^ 2 - 1) * (p ^ 2 - p)`. -/
lemma card_mulAut_of_card_prime_sq_not_cyclic {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hcard : Nat.card G = p ^ 2) (hncyc : ¬ IsCyclic G) :
    Nat.card (MulAut G) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hcomm : IsMulCommutative G := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hcard
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Finite (MulAut G) :=
    Finite.of_injective (fun φ : MulAut G => (φ : G → G)) DFunLike.coe_injective
  let _ : Fintype (MulAut G) := Fintype.ofFinite _
  have hexp : ∀ x : G, x ^ p = 1 := by
    intro x
    have hdvd : orderOf x ∣ p ^ 2 := hcard ▸ orderOf_dvd_natCard x
    obtain ⟨i, hi_le, hord⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    interval_cases i
    · rw [pow_zero] at hord
      rw [orderOf_eq_one_iff.mp hord, one_pow]
    · rw [pow_one] at hord
      rw [← hord]; exact pow_orderOf_eq_one x
    · exfalso; apply hncyc
      have hz_card : Nat.card (Subgroup.zpowers x) = p ^ 2 := by rw [Nat.card_zpowers, hord]
      have hbij : Function.Bijective (Subgroup.zpowers x).subtype :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨Subgroup.subtype_injective _,
            by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hz_card, hcard]⟩
      refine ⟨⟨x, fun y => ?_⟩⟩
      obtain ⟨z, rfl⟩ := hbij.2 y
      exact z.2
  have hord_ne1 : ∀ x : G, x ≠ 1 → orderOf x = p := fun x hx => by
    have hd := orderOf_dvd_of_pow_eq_one (hexp x)
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hx
    · exact hp_eq
  have hgt1 : 1 < Nat.card G := by
    rw [hcard]; calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos (by decide)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hgt1
  obtain ⟨e₁, he₁_ne1⟩ := exists_ne (1 : G)
  have hex_e₂ : ∃ e₂ : G, e₂ ∉ Subgroup.zpowers e₁ := by
    by_contra! hall
    have htop : Subgroup.zpowers e₁ = ⊤ := eq_top_iff.mpr fun x _ => hall x
    have hc : Nat.card (Subgroup.zpowers e₁) = p := by rw [Nat.card_zpowers, hord_ne1 e₁ he₁_ne1]
    rw [htop, Subgroup.card_top, hcard] at hc
    have hp2 : p ^ 1 = p ^ 2 := by rw [pow_one]; exact hc.symm
    have := Nat.pow_right_injective hp.one_lt hp2
    omega
  obtain ⟨e₂, he₂_not⟩ := hex_e₂
  let Φ₀ : Multiplicative (ZMod p × ZMod p) ≃* G :=
    MulEquiv.ofBijective (evalPairHom hcomm hexp e₁ e₂)
      (evalPairHom_bijective hcomm hp hcard hexp he₁_ne1 he₂_not)
  let m₁ : Multiplicative (ZMod p × ZMod p) := Multiplicative.ofAdd (1, 0)
  let m₂ : Multiplicative (ZMod p × ZMod p) := Multiplicative.ofAdd (0, 1)
  have hval_one : (1 : ZMod p).val = 1 := ZMod.val_one p
  have heval_m₁ : ∀ u₁ u₂ : G, evalPairHom hcomm hexp u₁ u₂ m₁ = u₁ := fun u₁ u₂ => by
    change u₁ ^ (1 : ZMod p).val * u₂ ^ (0 : ZMod p).val = u₁
    rw [hval_one, ZMod.val_zero, pow_one, pow_zero, mul_one]
  have heval_m₂ : ∀ u₁ u₂ : G, evalPairHom hcomm hexp u₁ u₂ m₂ = u₂ := fun u₁ u₂ => by
    change u₁ ^ (0 : ZMod p).val * u₂ ^ (1 : ZMod p).val = u₂
    rw [ZMod.val_zero, hval_one, pow_zero, pow_one, one_mul]
  let BasisSet := Σ u₁ : {x : G // x ≠ 1}, {u₂ : G // u₂ ∉ Subgroup.zpowers u₁.1}
  have basis_ext : ∀ s₁ s₂ : BasisSet, s₁.1.1 = s₂.1.1 → s₁.2.1 = s₂.2.1 → s₁ = s₂ := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ rfl rfl
    rfl
  let toBasis (φ : MulAut G) : BasisSet :=
    ⟨⟨φ e₁, fun h => he₁_ne1 (φ.injective (h.trans (map_one φ).symm))⟩,
     ⟨φ e₂, fun ⟨k, hk⟩ => he₂_not ⟨k, φ.injective (by simpa [map_zpow] using hk)⟩⟩⟩
  let ofBasis (b : BasisSet) : MulAut G :=
    Φ₀.symm.trans (MulEquiv.ofBijective (evalPairHom hcomm hexp b.1.1 b.2.1)
      (evalPairHom_bijective hcomm hp hcard hexp b.1.2 b.2.2))
  have hleft : Function.LeftInverse ofBasis toBasis := by
    intro φ
    apply MulEquiv.ext
    intro x
    obtain ⟨m, rfl⟩ := Φ₀.surjective x
    let a := (Multiplicative.toAdd m).1
    let b := (Multiplicative.toAdd m).2
    change evalPairHom hcomm hexp (φ e₁) (φ e₂) (Φ₀.symm (Φ₀ m)) = φ (Φ₀ m)
    rw [Φ₀.symm_apply_apply]
    change (φ e₁) ^ a.val * (φ e₂) ^ b.val = φ (e₁ ^ a.val * e₂ ^ b.val)
    rw [map_mul, map_pow, map_pow]
  have hright : Function.RightInverse ofBasis toBasis := by
    rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    apply basis_ext
    · have hm₁ : Φ₀ m₁ = e₁ := heval_m₁ e₁ e₂
      change (ofBasis ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩) e₁ = u₁
      rw [← hm₁]
      change evalPairHom hcomm hexp u₁ u₂ (Φ₀.symm (Φ₀ m₁)) = u₁
      rw [Φ₀.symm_apply_apply, heval_m₁]
    · have hm₂ : Φ₀ m₂ = e₂ := heval_m₂ e₁ e₂
      change (ofBasis ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩) e₂ = u₂
      rw [← hm₂]
      change evalPairHom hcomm hexp u₁ u₂ (Φ₀.symm (Φ₀ m₂)) = u₂
      rw [Φ₀.symm_apply_apply, heval_m₂]
  have hcard_u₁ : Fintype.card {x : G // x ≠ 1} = p ^ 2 - 1 := by
    rw [← Nat.card_eq_fintype_card]
    have h1 := nat_card_compl_subtype (fun x : G => x = 1)
    have hunit : Nat.card {x : G // x = 1} = 1 := Nat.card_unique
    rw [hcard, hunit] at h1
    exact h1
  have hcard_u₂ : ∀ u₁ : {x : G // x ≠ 1},
      Fintype.card {u₂ : G // u₂ ∉ Subgroup.zpowers u₁.1} = p ^ 2 - p := fun u₁ => by
    rw [← Nat.card_eq_fintype_card]
    have h1 := nat_card_compl_subtype (fun x : G => x ∈ Subgroup.zpowers u₁.1)
    have hzp : Nat.card {x : G // x ∈ Subgroup.zpowers u₁.1} = p := by
      change Nat.card (Subgroup.zpowers u₁.1) = p
      rw [Nat.card_zpowers, hord_ne1 u₁.1 u₁.2]
    rw [hcard, hzp] at h1
    exact h1
  rw [Nat.card_eq_fintype_card, Fintype.card_congr ⟨toBasis, ofBasis, hleft, hright⟩,
    Fintype.card_sigma, Finset.sum_congr rfl fun u₁ _ => hcard_u₂ u₁,
    Finset.sum_const, Finset.card_univ, hcard_u₁, smul_eq_mul]

/-- **Burnside Normal `p`-Complement Cube-Divisibility Theorem for Odd-Order Simple Groups**:
If `S` is a finite nonabelian simple group of odd order, then `((Nat.card S).minFac) ^ 3 ∣ Nat.card S`. -/
theorem minFac_cubed_dvd_of_odd_simple (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hodd : Odd (Nat.card S)) :
    ((Nat.card S).minFac) ^ 3 ∣ Nat.card S := by
  classical
  by_contra hndvd3
  have hgt1 : 1 < Nat.card S := Finite.one_lt_card
  set p := (Nat.card S).minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime hgt1.ne'
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd : p ∣ Nat.card S := Nat.minFac_dvd _
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp_dvd)
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  let _ : Finite (Sylow p S) := finite_sylow S p
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  set k := (Nat.card S).factorization p
  have hk_pos : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) hp_dvd
  have hP_card : Nat.card P = p ^ k := P.card_eq_multiplicity
  have hpk_dvd : p ^ k ∣ Nat.card S := by
    rw [← show Nat.card P.toSubgroup = p ^ k from hP_card]
    exact P.toSubgroup.card_subgroup_dvd_card
  have hk_le2 : k ≤ 2 := by
    by_contra hk3
    exact hndvd3 ((Nat.pow_dvd_pow p (by omega : 3 ≤ k)).trans hpk_dvd)
  have hNP_le_CP : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S) := by
    by_cases hcyc : IsCyclic P
    · exact hcyc.normalizer_le_centralizer hp_def.symm
    · have hk2 : k = 2 := by
        interval_cases k
        · exfalso; apply hcyc
          rw [pow_one] at hP_card
          exact isCyclic_of_prime_card hP_card
        · rfl
      rw [hk2] at hP_card
      have hAut : Nat.card (MulAut P) = (p ^ 2 - 1) * (p ^ 2 - p) :=
        card_mulAut_of_card_prime_sq_not_cyclic hp hP_card hcyc
      have key := Subgroup.card_dvd_of_injective _
        (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
      rw [Subgroup.normalizerMonoidHom_ker, ← Subgroup.index, ← Subgroup.relIndex, hAut] at key
      set r := (Subgroup.centralizer (P : Set S)).relIndex (Subgroup.normalizer (P : Set S))
      suffices hr1 : r = 1 by exact Subgroup.relIndex_eq_one.mp hr1
      by_contra hr_ne1
      let q := r.minFac
      have hq : q.Prime := Nat.minFac_prime hr_ne1
      have hq_dvd_r : q ∣ r := Nat.minFac_dvd r
      have hr_dvd_S : r ∣ Nat.card S :=
        (Subgroup.relIndex_dvd_card _ _).trans (Subgroup.card_subgroup_dvd_card _)
      have hq_dvd_S : q ∣ Nat.card S := hq_dvd_r.trans hr_dvd_S
      have hp_le_q : p ≤ q := by
        rw [hp_def]
        exact Nat.minFac_le_of_dvd hq.two_le hq_dvd_S
      have hq_ne2 : q ≠ 2 := by
        intro h2; rw [h2] at hq_dvd_S
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hq_dvd_S)
      have : IsMulCommutative P.toSubgroup :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hP_card
      have hr_dvd_idx : r ∣ P.toSubgroup.index :=
        (Subgroup.relIndex_dvd_of_le_left _ P.le_centralizer).trans
          (Subgroup.relIndex_dvd_index_of_le P.le_normalizer)
      have hp_ndvd_r : ¬ p ∣ r := fun hd => P.not_dvd_index (hd.trans hr_dvd_idx)
      have hq_ne_p : q ≠ p := fun h => hp_ndvd_r (h ▸ hq_dvd_r)
      have hp_lt_q : p < q := lt_of_le_of_ne hp_le_q hq_ne_p.symm
      have hfac_aut : (p ^ 2 - 1) * (p ^ 2 - p) = p * (p - 1) ^ 2 * (p + 1) := by
        have hp1 : 1 ≤ p := by omega
        have hp2_ge : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left p (by omega)
        zify [hp1, hp2_ge, show 1 ≤ p ^ 2 by omega]
        ring
      have hq_dvd_aut : q ∣ (p * (p - 1) ^ 2) * (p + 1) :=
        hq_dvd_r.trans (hfac_aut ▸ key)
      rcases hq.dvd_mul.mp hq_dvd_aut with hq_left | hq_p1
      · rcases hq.dvd_mul.mp hq_left with hq_p | hq_pm1_sq
        · have := Nat.le_of_dvd (by omega) hq_p; omega
        · have hq_pm1 : q ∣ p - 1 := hq.dvd_of_dvd_pow hq_pm1_sq
          have := Nat.le_of_dvd (by omega) hq_pm1; omega
      · have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left hp_ne2
        have h2_dvd_p1 : 2 ∣ p + 1 := even_iff_two_dvd.mp (hp_odd.add_odd odd_one)
        have hcop_2q : Nat.Coprime 2 q :=
          (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr fun hd =>
            hq_ne2 ((hq.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)).symm
        have h2q_dvd : 2 * q ∣ p + 1 := hcop_2q.mul_dvd_of_dvd_of_dvd h2_dvd_p1 hq_p1
        have h2q_le : 2 * q ≤ p + 1 := Nat.le_of_dvd (by omega) h2q_dvd
        omega
  let _ : P.toSubgroup.FiniteIndex := inferInstance
  let K := (MonoidHom.transferSylow P hNP_le_CP).ker
  have hcomp : K.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P hNP_le_CP
  have hK_idx : K.index = p ^ k := hcomp.symm.index_eq_card.trans hP_card
  have hpk_gt1 : 1 < p ^ k :=
    calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk_pos
  have hK_ne_top : K ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hK_idx; omega
  have hK_bot : K = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K inferInstance).resolve_right hK_ne_top
  have hS_card : Nat.card S = p ^ k := by
    have hm := K.index_mul_card
    rw [hK_idx, hK_bot, Subgroup.card_bot, mul_one] at hm
    exact hm.symm
  exact not_card_prime_pow hnc p k hp hS_card

end OMA.BurnsideMinFacCube

namespace OMA.EvenSimple64To164

lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { e.permCongr with
    map_mul' := fun p q => by ext y; simp [Equiv.permCongr_apply] }

lemma nat_card_subtype_val_ne_one {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card {x : H // x.1 ≠ 1} = Nat.card H - 1 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype {x : H // x.1 ≠ 1} := Fintype.ofFinite _
  let e : Option {x : H // x.1 ≠ 1} ≃ H :=
    { toFun := fun o => match o with | none => 1 | some x => x.1
      invFun := fun y => if h : y.1 = 1 then none else some ⟨y, h⟩
      left_inv := fun o => by cases o with | none => simp | some x => simp [x.2]
      right_inv := fun y => by
        by_cases h : y.1 = 1
        · dsimp; rw [dif_pos h]; exact Subtype.ext h.symm
        · dsimp; rw [dif_neg h] }
  have hc := Fintype.card_congr e
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hc
  omega

lemma not_card_prime_pow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k : ℕ) (hp : p.Prime)
    (hcard : Nat.card S = p ^ k) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p S := IsPGroup.of_card hcard
  have hbot_lt : ⊥ < Subgroup.center S := hP.bot_lt_center
  have htop : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
      hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : b ∈ Subgroup.center S := htop ▸ Subgroup.mem_top b
  exact Subgroup.mem_center_iff.mp hb a

lemma toPermHom_quotient_injective {S : Type*} [Group S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom S (S ⧸ H)) := by
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    obtain ⟨g, hg⟩ : ∃ g : S, g ∉ H := by
      by_contra! hall; exact hH (eq_top_iff.mpr fun x _ => hall x)
    have hg_ker : g ∈ φ.ker := htop ▸ Subgroup.mem_top g
    let q1 : S ⧸ H := QuotientGroup.mk 1
    have hact : φ g q1 = q1 := by rw [MonoidHom.mem_ker.mp hg_ker]; rfl
    have hsmul : φ g q1 = QuotientGroup.mk g := by
      change g • (QuotientGroup.mk (1 : S) : S ⧸ H) = QuotientGroup.mk g
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g; rw [mul_one]
    have hginv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp (hsmul.symm.trans hact)
    rw [mul_one] at hginv
    exact hg (inv_inv g ▸ H.inv_mem hginv)
  have hker_bot : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne_top
  exact (MonoidHom.ker_eq_bot_iff φ).mp hker_bot

/-- Embeddings into `alternatingGroup (Fin m)` from a subgroup `H < S` of index `m`. -/
lemma exists_inj_hom_alternating_of_index {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (H : Subgroup S) (hH : H ≠ ⊤) {m : ℕ} (hidx : H.index = m) :
    ∃ φ : S →* alternatingGroup (Fin m), Function.Injective φ := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (S ⧸ H) := Fintype.ofFinite (S ⧸ H)
  have hcard_Q : Fintype.card (S ⧸ H) = m := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx]
  let eQ : S ⧸ H ≃ Fin m := Fintype.equivFinOfCardEq hcard_Q
  let φ₀ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hφ₀_inj : Function.Injective φ₀ := toPermHom_quotient_injective H hH
  let φ : S →* Equiv.Perm (Fin m) := (permCongrMulEquiv eQ).toMonoidHom.comp φ₀
  have hφ_inj : Function.Injective φ := (permCongrMulEquiv eQ).injective.comp hφ₀_inj
  let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ
  have hψ_top : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
    · exfalso; apply hnc
      have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
      exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
    · exact htop
  have hmem_alt : ∀ x : S, φ x ∈ alternatingGroup (Fin m) := fun x => by
    have hx : x ∈ ψ.ker := by rw [hψ_top]; trivial
    exact Equiv.Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp hx)
  refine ⟨{ toFun := fun x => ⟨φ x, hmem_alt x⟩
            map_one' := Subtype.ext (map_one φ)
            map_mul' := fun a b => Subtype.ext (map_mul φ a b) },
    fun a b h => hφ_inj (congrArg Subtype.val h)⟩

lemma two_mul_card_dvd_index_factorial {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (H : Subgroup S) (hH : H ≠ ⊤) :
    2 * Nat.card S ∣ H.index.factorial := by
  classical
  let m := H.index
  obtain ⟨φ_alt, hφ_alt_inj⟩ := exists_inj_hom_alternating_of_index hnc H hH (m := m) rfl
  have hS_eq : Nat.card S = Nat.card φ_alt.range :=
    Nat.card_congr (Equiv.ofInjective φ_alt hφ_alt_inj)
  have hdvd_alt : Nat.card S ∣ Nat.card (alternatingGroup (Fin m)) :=
    hS_eq ▸ φ_alt.range.card_subgroup_dvd_card
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt2
    have hm1 : m ≤ 1 := by omega
    have hperm_le1 : Nat.card (alternatingGroup (Fin m)) ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      interval_cases m <;> decide
    have hS_le1 : Nat.card S ≤ 1 :=
      (Nat.card_le_card_of_injective φ_alt hφ_alt_inj).trans hperm_le1
    have hgt1 : 1 < Nat.card S := Finite.one_lt_card
    omega
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm_ge2
  have halt_mul : 2 * Nat.card (alternatingGroup (Fin m)) = m.factorial := by
    rw [Nat.card_eq_fintype_card, two_mul_card_alternatingGroup, Fintype.card_perm, Fintype.card_fin]
  obtain ⟨d, hd⟩ := hdvd_alt
  refine ⟨d, ?_⟩
  rw [← halt_mul, hd, mul_assoc]

lemma sylow_card_of_eq_pow_mul {S : Type*} [Group S] [Finite S]
    (p k m : ℕ) (hp : p.Prime) [Fact p.Prime] (hm0 : m ≠ 0) (hpm : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ k * m) (P : Sylow p S) : Nat.card P = p ^ k := by
  have hfact : (Nat.card S).factorization p = k := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0,
      Nat.Prime.factorization_pow hp, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
  rw [P.card_eq_multiplicity, hfact]

lemma not_card_eq_pow_mul_of_not_dvd_half_fact {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hm1 : 1 < m) (hpm : ¬ p ∣ m)
    (hndvd : ¬ (2 * (p ^ k * m) ∣ m.factorial)) (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hP_card : Nat.card P = p ^ k := sylow_card_of_eq_pow_mul p k m hp (by omega) hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hne_top : P.toSubgroup ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hidx; omega
  have hdvd := two_mul_card_dvd_index_factorial hnc P.toSubgroup hne_top
  rw [hcard, hidx] at hdvd
  exact hndvd hdvd

lemma two_le_card_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card S) :
    haveI : Fact p.Prime := ⟨hp⟩
    2 ≤ Nat.card (Sylow p S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  by_contra hlt
  have hsub : Subsingleton (Sylow p S) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hfact_pos : 1 ≤ (Nat.card S).factorization p :=
    hp.factorization_pos_of_dvd (Nat.card_pos.ne') hdvd
  have hP_gt1 : 1 < Nat.card P := by
    rw [P.card_eq_multiplicity]
    calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ (Nat.card S).factorization p := Nat.pow_le_pow_right hp.pos hfact_pos
  have hne_bot : P.toSubgroup ≠ ⊥ := by
    intro hbot; change Nat.card P.toSubgroup > 1 at hP_gt1; rw [hbot] at hP_gt1; simp at hP_gt1
  have htop : P.toSubgroup = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm).resolve_left hne_bot
  have hS_card : Nat.card S = p ^ (Nat.card S).factorization p := by
    have h1 : Nat.card P = p ^ (Nat.card S).factorization p := P.card_eq_multiplicity
    change Nat.card P.toSubgroup = _ at h1; rw [htop] at h1; simpa using h1
  exact not_card_prime_pow hnc p _ hp hS_card

lemma not_card_eq_pow_mul_unique_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (huniq : ∀ d : Fin (m + 1), d.val ∣ m → d.val % p = 1 → d.val = 1)
    (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hp_dvd : p ∣ Nat.card S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p ^ k := sylow_card_of_eq_pow_mul p k m hp (by omega) hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hdvd : Nat.card (Sylow p S) ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow p S) % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : Nat.card (Sylow p S) ≤ m := Nat.le_of_dvd hm0 hdvd
  have heq1 : Nat.card (Sylow p S) = 1 :=
    huniq ⟨Nat.card (Sylow p S), Nat.lt_succ_of_le hle⟩ hdvd hmod
  omega

lemma card_orderOf_prime_ge_sylow_mul {S : Type*} [Group S] [Finite S]
    {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (hP_card : ∀ P : Sylow p S, Nat.card P = p) :
    Nat.card (Sylow p S) * (p - 1) ≤ Nat.card {g : S // orderOf g = p} := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Finite (Sylow p S) := finite_sylow S p
  let _ : Fintype (Sylow p S) := Fintype.ofFinite (Sylow p S)
  let Src := Σ P : Sylow p S, {x : P // x.1 ≠ 1}
  let Dst := {g : S // orderOf g = p}
  have hord_p : ∀ (P : Sylow p S) (x : P), x.1 ≠ 1 → orderOf x.1 = p := by
    intro P x hx1
    have hdvd : orderOf x.1 ∣ p := by
      have hd0 : orderOf x ∣ Nat.card P := orderOf_dvd_natCard x
      rwa [hP_card P, ← Subgroup.orderOf_coe x] at hd0
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exfalso; exact hx1 (orderOf_eq_one_iff.mp h1)
    · exact hp_eq
  let f (s : Src) : Dst := ⟨s.2.1.1, hord_p s.1 s.2.1 s.2.2⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨P₁, ⟨x₁, hx₁⟩⟩ ⟨P₂, ⟨x₂, hx₂⟩⟩ h
    have hg : x₁.1 = x₂.1 := congrArg Subtype.val h
    have hP_eq : P₁ = P₂ := by
      apply Sylow.ext
      have hz_le₁ : Subgroup.zpowers x₁.1 ≤ P₁.toSubgroup := Subgroup.zpowers_le.mpr x₁.2
      have hz_le₂ : Subgroup.zpowers x₁.1 ≤ P₂.toSubgroup := by
        rw [hg]; exact Subgroup.zpowers_le.mpr x₂.2
      have hz_card : Nat.card (Subgroup.zpowers x₁.1) = p := by
        rw [Nat.card_zpowers, hord_p P₁ x₁ hx₁]
      have eq_of_le_card : ∀ (H : Subgroup S), Subgroup.zpowers x₁.1 ≤ H → Nat.card H = p →
          Subgroup.zpowers x₁.1 = H := by
        intro H hle hH
        let _ : Fintype (Subgroup.zpowers x₁.1) := Fintype.ofFinite _
        let _ : Fintype H := Fintype.ofFinite _
        let inc (z : Subgroup.zpowers x₁.1) : H := ⟨z.1, hle z.2⟩
        have hinj : Function.Injective inc := fun a b hab =>
          Subtype.ext (congrArg (Subtype.val : H → S) hab)
        have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
          ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hz_card, hH]⟩
        apply le_antisymm hle
        intro y hy; obtain ⟨z, hz⟩ := hbij.2 ⟨y, hy⟩
        have hzy : z.1 = y := congrArg Subtype.val hz; rw [← hzy]; exact z.2
      exact (eq_of_le_card P₁.toSubgroup hz_le₁ (hP_card P₁)).symm.trans
        (eq_of_le_card P₂.toSubgroup hz_le₂ (hP_card P₂))
    subst hP_eq
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hg)))
  let _ : ∀ P : Sylow p S, Fintype {x : P // x.1 ≠ 1} := fun _ => Fintype.ofFinite _
  let _ : Fintype Src := Sigma.instFintype
  let _ : Fintype Dst := Fintype.ofFinite Dst
  have hcard_fib : ∀ P : Sylow p S, Fintype.card {x : P // x.1 ≠ 1} = p - 1 := by
    intro P
    rw [← Nat.card_eq_fintype_card]
    exact (nat_card_subtype_val_ne_one P.toSubgroup).trans
      (by rw [show Nat.card P.toSubgroup = p from hP_card P])
  have hSrc_card : Fintype.card Src = Nat.card (Sylow p S) * (p - 1) := by
    rw [Fintype.card_sigma, Finset.sum_congr rfl fun P _ => hcard_fib P,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
  rw [← hSrc_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf_inj

/-- Rule out order `72 = 3 ^ 2 * 8`. -/
lemma not_simple_card_72 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 72) : False := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Finite (Sylow 3 S) := finite_sylow S 3
  have h3_ge2 : 2 ≤ Nat.card (Sylow 3 S) := two_le_card_sylow hnc (by decide) (by omega)
  let P3 : Sylow 3 S := Classical.arbitrary _
  have hP3_card : Nat.card P3 = 9 :=
    sylow_card_of_eq_pow_mul 3 2 8 (by decide) (by decide) (by decide) hcard P3
  have h3_idx : P3.toSubgroup.index = 8 := by
    have h := P3.toSubgroup.index_mul_card
    change P3.toSubgroup.index * Nat.card P3 = Nat.card S at h
    rw [hP3_card, hcard] at h; omega
  have h3_dvd : Nat.card (Sylow 3 S) ∣ 8 := h3_idx ▸ Sylow.card_dvd_index P3
  have h3_mod : Nat.card (Sylow 3 S) % 3 = 1 := card_sylow_modEq_one 3 S
  have hn3 : Nat.card (Sylow 3 S) = 4 := by
    have hle : Nat.card (Sylow 3 S) ≤ 8 := Nat.le_of_dvd (by decide) h3_dvd
    set c3 := Nat.card (Sylow 3 S)
    interval_cases c3 <;> omega
  let N3 := Subgroup.normalizer (P3 : Set S)
  have hN3_idx : N3.index = 4 := (Sylow.card_eq_index_normalizer P3).symm.trans hn3
  have hN3_ne_top : N3 ≠ ⊤ := by intro htop; rw [htop, Subgroup.index_top] at hN3_idx; omega
  have hdvd := two_mul_card_dvd_index_factorial hnc N3 hN3_ne_top
  rw [hcard, hN3_idx] at hdvd
  revert hdvd; decide

theorem not_simple_between_60_and_100 (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hdvd4 : 4 ∣ Nat.card S)
    (hgt60 : 60 < Nat.card S) (hle100 : Nat.card S ≤ 100) : False := by
  obtain ⟨j, hj⟩ := hdvd4
  have hj16 : 16 ≤ j := by omega
  have hj25 : j ≤ 25 := by omega
  interval_cases j
  · exact not_card_prime_pow hnc 2 6 (by decide) (by omega) -- 64
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 17 1 4 (by decide) (by decide) (by decide) (by decide) (by omega) -- 68
  · exact not_simple_card_72 hnc (by omega) -- 72
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 19 1 4 (by decide) (by decide) (by decide) (by decide) (by omega) -- 76
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 2 4 5 (by decide) (by decide) (by decide) (by decide) (by omega) -- 80
  · exact not_card_eq_pow_mul_unique_sylow hnc 7 1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- 84
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 11 1 8 (by decide) (by decide) (by decide) (by decide) (by omega) -- 88
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 23 1 4 (by decide) (by decide) (by decide) (by decide) (by omega) -- 92
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 2 5 3 (by decide) (by decide) (by decide) (by decide) (by omega) -- 96
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 5 2 4 (by decide) (by decide) (by decide) (by decide) (by omega) -- 100

end OMA.EvenSimple64To164

namespace OMA.SimpleLe100

theorem four_dvd (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hS : ¬ IsMulCommutative S) (he : Even (Nat.card S)) : 4 ∣ Nat.card S := by
  by_contra h4
  have h2 := even_iff_two_dvd.mp he
  have hn : Nat.card S ≠ 0 := Nat.card_pos.ne'
  have a := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) hn).mp (by simpa using h2)
  have b := mt (Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hn).mpr h4
  let P : Sylow 2 S := default
  have hP : Nat.card P = 2 := by rw [P.card_eq_multiplicity, show (Nat.card S).factorization 2 = 1 by omega, pow_one]
  suffices ∀ K : Subgroup S, K.Normal → K.IsComplement' P → False from
    this _ inferInstance (IsCyclic.isComplement' ((Nat.minFac_eq_two_iff _).2 h2) (isCyclic_of_prime_card hP))
  intro K hK hc
  have hc := hc.card_mul_card
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K hK with rfl | rfl <;> rw [hP] at hc
  · rw [Subgroup.card_bot, one_mul] at hc
    exact hS (have := isCyclic_of_prime_card hc.symm; inferInstance)
  · rw [Subgroup.card_top] at hc
    omega

theorem odd_only_81 : ∀ n : ℕ, n ≤ 100 → 60 < n → n % 2 = 1 → (n.minFac) ^ 3 ∣ n → n = 81 := by
  decide +kernel

theorem equiv_A5 (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hle : Nat.card S ≤ 100) (hnc : ¬ IsMulCommutative S) :
    Nonempty (S ≃* alternatingGroup (Fin 5)) := by
  have hge := OMA.SimpleSmallOrders.sixty_le_card_of_simple_noncomm S hnc
  rcases eq_or_lt_of_le hge with heq | hgt
  · exact OMA.SimpleSmallOrders.simple_order_60_equiv_A5 S hnc heq.symm
  exfalso
  by_cases hev : Even (Nat.card S)
  · exact OMA.EvenSimple64To164.not_simple_between_60_and_100 S hnc (four_dvd S hnc hev) hgt hle
  · have hodd : Odd (Nat.card S) := Nat.not_even_iff_odd.mp hev
    have hcube := OMA.BurnsideMinFacCube.minFac_cubed_dvd_of_odd_simple S hnc hodd
    have h81 := odd_only_81 (Nat.card S) hle hgt (Nat.odd_iff.mp hodd) hcube
    exact OMA.BurnsideMinFacCube.not_card_prime_pow hnc 3 4 (by decide) (by rw [h81]; norm_num)

end OMA.SimpleLe100

namespace OMA.A5Witness

def wxp : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 0 2

def wx : alternatingGroup (Fin 5) := ⟨wxp, by
  dsimp [wxp]
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  decide⟩

def wcp : Equiv.Perm (Fin 5) := Equiv.swap 0 3 * Equiv.swap 1 4

def wc : alternatingGroup (Fin 5) := ⟨wcp, by
  dsimp [wcp]
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  decide⟩

def wdp : Equiv.Perm (Fin 5) := Equiv.swap 0 3 * Equiv.swap 0 4

def wd : alternatingGroup (Fin 5) := ⟨wdp, by
  dsimp [wdp]
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  decide⟩

theorem witness : OMA.S_mo_514726.HasWitness (alternatingGroup (Fin 5)) := by
  refine ⟨wx, wc * wx * wc⁻¹, ?_, ?_, isConj_iff.mpr ⟨wc, rfl⟩, isConj_iff.mpr ⟨wd, ?_⟩⟩
  · intro h
    exact absurd (congrArg (fun g : alternatingGroup (Fin 5) => (g : Equiv.Perm (Fin 5)) 0) h) (by decide)
  · intro h
    exact absurd (congrArg (fun g : alternatingGroup (Fin 5) => (g : Equiv.Perm (Fin 5)) 2) h) (by decide)
  · apply Subtype.ext
    apply Equiv.ext
    intro i
    fin_cases i <;> decide

end OMA.A5Witness

theorem OMA.solution : OMA.R_mo_514726_R2_H1_R1.H1 := by
  intro S _ _ hle hS hmin
  have hnc : ¬ IsMulCommutative S := by
    rintro ⟨⟨hcomm⟩⟩
    let _ : CommGroup S := { ‹Group S› with mul_comm := hcomm }
    exact hmin.1 inferInstance
  obtain ⟨e⟩ := OMA.SimpleLe100.equiv_A5 S hle hnc
  exact OMA.R_mo_514726_R2.hasWitness_of_injective e.symm.toMonoidHom e.symm.injective OMA.A5Witness.witness
