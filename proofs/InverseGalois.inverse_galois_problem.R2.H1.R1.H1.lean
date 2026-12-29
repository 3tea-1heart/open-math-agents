import OMAReductions.R_InverseGalois_inverse_galois_problem_R2_H1_R1
import Mathlib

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

/-!
The quintic x^5 - 10 x^2 - 24 has Galois group A_5 over Q.
Reuses the merged oeis-a135064 proof (Siman Wong, Proc. AMS 145 (2017)), specialized to n = 1.
-/

namespace OMA.S_oeis_a135064

open Polynomial

noncomputable def quintic (n : ℕ) : ℚ[X] :=
  X ^ 5 - C (10 * (n : ℚ)) * X ^ 2 - C (24 * (n : ℚ))

end OMA.S_oeis_a135064

section
open Polynomial

namespace OMA.R_oeis_a135064_R2

theorem sign_id0 {R : Type*} [CommRing R] (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : R) :
    (a01 * a02 * a03 * a04 * a12 * a13 * a14 * a23 * a24 * a34) ^ 2 =
      (a01 * a02 * a03 * a04) * ((-a01) * a12 * a13 * a14) *
        ((-a02) * (-a12) * a23 * a24) * ((-a03) * (-a13) * (-a23) * a34) *
        ((-a04) * (-a14) * (-a24) * (-a34)) := by
  ring

theorem sign_id {R : Type*} [CommRing R] (a b c d e : R) :
    ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 =
      ((a-b)*(a-c)*(a-d)*(a-e)) * ((b-a)*(b-c)*(b-d)*(b-e)) * ((c-a)*(c-b)*(c-d)*(c-e)) *
        ((d-a)*(d-b)*(d-c)*(d-e)) * ((e-a)*(e-b)*(e-c)*(e-d)) := by
  have := sign_id0 (a-b) (a-c) (a-d) (a-e) (b-c) (b-d) (b-e) (c-d) (c-e) (d-e)
  simp only [neg_sub] at this
  exact this

theorem reorder5 {R : Type*} [CommRing R] (x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : R) :
    x1 * y1 * (x2 * y2) * (x3 * y3) * (x4 * y4) * (x5 * y5) = (x1 * x2 * x3 * x4 * x5) * (y1 * y2 * y3 * y4 * y5) := by
  ring

theorem reorder5' {R : Type*} [CommRing R] (g1 g2 g3 g4 g5 a b c d e : R) :
    g1 * g2 * g3 * g4 * g5 * (a * b * c * d * e) = (g1 * a) * (g2 * b) * (g3 * c) * (g4 * d) * (g5 * e) := by
  ring

theorem reorder5'' {R : Type*} [CommRing R] (k a b c d e : R) :
    (k * a) * (k * b) * (k * c) * (k * d) * (k * e) = k ^ 5 * (a * b * c * d * e) := by
  ring

/-- derivative at a root -/
theorem deriv_root {K : Type*} [Field K] (n r a b c d : K)
    (hP : (X ^ 5 - C (10 * n) * X ^ 2 - C (24 * n) : K[X]) =
      (X - C r) * ((X - C a) * (X - C b) * (X - C c) * (X - C d))) :
    (r - a) * (r - b) * (r - c) * (r - d) = 5 * r ^ 4 - 20 * n * r := by
  have h := congrArg (fun q : K[X] => (derivative q).eval r) hP
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, derivative_X_pow,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_pow, sub_self, zero_mul,
    sub_zero, one_mul, mul_one, zero_add, add_zero] at h
  simp at h
  linear_combination -h

theorem disc_sq {K : Type*} [Field K] [CharZero K] (n : K) (hn : n ≠ 0) (I : K) (hI : I ^ 2 = -4) (a b c d e : K)
    (hP : (X ^ 5 - C (10 * n) * X ^ 2 - C (24 * n) : K[X]) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e)) :
    ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 =
      259200000 * n ^ 4 * (n ^ 2 + 4) := by
  have ev : ∀ t : K, t ^ 5 - 10 * n * t ^ 2 - 24 * n = (t - a) * (t - b) * (t - c) * (t - d) * (t - e) := by
    intro t
    have := congrArg (fun q : K[X] => q.eval t) hP
    simpa using this
  have ha := deriv_root n a b c d e (by rw [hP]; ring)
  have hb := deriv_root n b a c d e (by rw [hP]; ring)
  have hc := deriv_root n c a b d e (by rw [hP]; ring)
  have hd := deriv_root n d a b c e (by rw [hP]; ring)
  have he := deriv_root n e a b c d (by rw [hP]; ring)
  have ra := ev a; have rb := ev b; have rc := ev c; have rd := ev d; have re := ev e
  simp only [sub_self, zero_mul, mul_zero] at ra rb rc rd re
  have h0 := ev 0
  have hI1 := ev I
  have hI2 := ev (-I)
  have hprod : a * b * c * d * e = 24 * n := by linear_combination h0
  have hsq : (a^2+4)*(b^2+4)*(c^2+4)*(d^2+4)*(e^2+4) = 256 * (n^2+4) := by
    have e1 : ∀ r : K, r ^ 2 + 4 = (I - r) * (-I - r) := by intro r; linear_combination hI
    rw [e1 a, e1 b, e1 c, e1 d, e1 e]
    have I5 : I ^ 5 = 16 * I := by linear_combination (I^3 - 4 * I) * hI
    have : (I - a) * (-I - a) * ((I - b) * (-I - b)) * ((I - c) * (-I - c)) * ((I - d) * (-I - d)) * ((I - e) * (-I - e))
       = (I ^ 5 - 10 * n * I ^ 2 - 24 * n) * ((-I) ^ 5 - 10 * n * (-I) ^ 2 - 24 * n) := by
      rw [hI1, hI2]; exact reorder5 _ _ _ _ _ _ _ _ _ _
    rw [this]
    linear_combination (n^2*10*(10*I^2+8) - (I^8-4*I^6+16*I^4-64*I^2+256)) * hI
  have key : ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 * (24 * n) =
      259200000 * n ^ 4 * (n ^ 2 + 4) * (24 * n) := by
    rw [sign_id, ← hprod]
    have fa : (a-b)*(a-c)*(a-d)*(a-e) * a = 30 * n * (a^2+4) := by rw [ha]; linear_combination 5 * ra
    have fb : (b-a)*(b-c)*(b-d)*(b-e) * b = 30 * n * (b^2+4) := by rw [hb]; linear_combination 5 * rb
    have fc : (c-a)*(c-b)*(c-d)*(c-e) * c = 30 * n * (c^2+4) := by rw [hc]; linear_combination 5 * rc
    have fd : (d-a)*(d-b)*(d-c)*(d-e) * d = 30 * n * (d^2+4) := by rw [hd]; linear_combination 5 * rd
    have fe : (e-a)*(e-b)*(e-c)*(e-d) * e = 30 * n * (e^2+4) := by rw [he]; linear_combination 5 * re
    rw [reorder5' _ _ _ _ _ a b c d e, fa, fb, fc, fd, fe, reorder5'' (30 * n), hsq, hprod]
    ring
  exact mul_right_cancel₀ (mul_ne_zero (by norm_num) hn) key


theorem no_index_two {G : Type*} [Group G] (e : G ≃* alternatingGroup (Fin 5)) (H : Subgroup G)
    (h : H.index ≤ 2) : H = ⊤ := by
  have : Nontrivial G := e.toEquiv.nontrivial
  have : Finite G := Finite.of_equiv _ e.symm.toEquiv
  have : IsSimpleGroup G :=
    IsSimpleGroup.isSimpleGroup_of_surjective e.symm.toMonoidHom e.symm.surjective
  have h0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hc : Nat.card G = 60 := by
    rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup]; norm_num [Nat.factorial]
  rcases (show H.index = 1 ∨ H.index = 2 by omega) with h1 | h2
  · exact Subgroup.index_eq_one.mp h1
  · have := Subgroup.normal_of_index_eq_two h2
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H this with hb | ht
    · rw [hb, Subgroup.index_bot, hc] at h2; omega
    · exact ht

open OMA.S_oeis_a135064 in
theorem quintic_monic (n : ℕ) : (quintic n).Monic := by
  unfold quintic; monicity!

open OMA.S_oeis_a135064 in
theorem quintic_natDegree (n : ℕ) : (quintic n).natDegree = 5 := by
  unfold quintic; compute_degree!

theorem five_roots {K : Type*} [Field K] (p : K[X]) (hm : p.Monic) (hs : p.Splits)
    (hd : p.natDegree = 5) : ∃ a b c d e : K,
    p = (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e) ∧
      p.roots = ↑[a, b, c, d, e] := by
  obtain ⟨l, hl⟩ : ∃ l : List K, p.roots = ↑l := ⟨p.roots.toList, (Multiset.coe_toList _).symm⟩
  have hp := hs.eq_prod_roots_of_monic hm
  have hc := hs.natDegree_eq_card_roots
  rw [hl] at hp
  rw [hl, hd] at hc
  have hl' : l.length = 5 := by simpa using hc.symm
  match l, hl' with
  | [a, b, c, d, e], _ =>
    refine ⟨a, b, c, d, e, ?_, hl⟩
    rw [hp]; simp; ring

open OMA.S_oeis_a135064 in
theorem quintic_map {K : Type*} [Field K] [Algebra ℚ K] (n : ℕ) :
    (quintic n).map (algebraMap ℚ K) = X ^ 5 - C (10 * (n : K)) * X ^ 2 - C (24 * (n : K)) := by
  simp [quintic]

open OMA.S_oeis_a135064 in
theorem delta_sq_closed {K : Type*} [Field K] [Algebra ℚ K] [IsAlgClosed K] (n : ℕ) (hn : 0 < n)
    (a b c d e : K)
    (hP : (quintic n).map (algebraMap ℚ K) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e)) :
    ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 =
      259200000 * (n:K) ^ 4 * ((n:K) ^ 2 + 4) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_pow_nat_eq (-4 : K) (n := 2) (by norm_num)
  rw [quintic_map] at hP
  exact disc_sq (K := K) (n : K) (by exact_mod_cast hn.ne') I hI a b c d e hP

open OMA.S_oeis_a135064 in
theorem delta_sq {L : Type*} [Field L] [Algebra ℚ L] (n : ℕ) (hn : 0 < n) (a b c d e : L)
    (hP : (quintic n).map (algebraMap ℚ L) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e)) :
    ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 =
      algebraMap ℚ L (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) := by
  have h := congrArg (Polynomial.map (algebraMap L (AlgebraicClosure L))) hP
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_X, map_C] at h
  have key := delta_sq_closed n hn _ _ _ _ _ h
  apply (algebraMap L (AlgebraicClosure L)).injective
  simp only [map_pow, map_mul, map_sub, map_add, map_natCast, map_ofNat]
  rw [key]


theorem ten_ne {L : Type*} [Field L] (a b c d e : L)
    (h : (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) ≠ 0) :
    [a, b, c, d, e].Nodup := by
  simp only [mul_ne_zero_iff, sub_ne_zero] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem arith (n : ℕ) (hn : 0 < n) (q : ℚ)
    (hq2 : q ^ 2 = 259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) : ∃ m : ℕ, n ^ 2 + 4 = 5 * m ^ 2 := by
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : IsSquare ((5 * (n ^ 2 + 4) : ℕ) : ℚ) := by
    refine ⟨q / (7200 * n ^ 2), ?_⟩
    rw [div_mul_div_comm, eq_div_iff (by positivity)]
    push_cast
    linear_combination -hq2
  rw [Rat.isSquare_natCast_iff] at h1
  obtain ⟨s, hs⟩ := h1
  have h5 : 5 ∣ s := by
    have : 5 ∣ s * s := ⟨_, hs.symm⟩
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp this with h | h <;> exact h
  obtain ⟨m, rfl⟩ := h5
  exact ⟨m, by nlinarith⟩

open OMA.S_oeis_a135064 in
theorem separable_and_delta (n : ℕ) (hn : 0 < n) :
    (quintic n).Separable ∧ ∃ δ : (quintic n).SplittingField,
      δ ^ 2 = algebraMap ℚ _ (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) := by
  obtain ⟨a, b, c, d, e, hP, hr⟩ := five_roots _ ((quintic_monic n).map _)
    (SplittingField.splits (quintic n))
    (by rw [(quintic_monic n).natDegree_map, quintic_natDegree])
  have hsq := delta_sq n hn a b c d e hP
  refine ⟨?_, _, hsq⟩
  have hD : (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) ≠ 0 := by positivity
  have h0 : (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) ≠ 0 := by
    intro h0
    rw [h0] at hsq
    apply hD
    apply (algebraMap ℚ (quintic n).SplittingField).injective
    rw [← hsq]; simp
  have hnd := (nodup_roots_iff_of_splits (Polynomial.map_ne_zero (quintic_monic n).ne_zero)
      (SplittingField.splits (quintic n))).mp (hr ▸ Multiset.coe_nodup.mpr (ten_ne a b c d e h0))
  exact (Polynomial.separable_map _).mp hnd

open OMA.S_oeis_a135064 in
/-- An A5 Galois group forces the Pell condition n^2 + 4 = 5 m^2. -/
theorem gal_imp_sq (n : ℕ) (hn : 0 < n)
    (h : Nonempty ((quintic n).Gal ≃* alternatingGroup (Fin 5))) :
    ∃ m : ℕ, n ^ 2 + 4 = 5 * m ^ 2 := by
  obtain ⟨e⟩ := h
  obtain ⟨hsep, δ, hsq⟩ := separable_and_delta n hn
  have : IsGalois ℚ (quintic n).SplittingField :=
    @IsGalois.of_separable_splitting_field ℚ _ (quintic n).SplittingField _ _ (quintic n)
      (Polynomial.IsSplittingField.splittingField (quintic n)) hsep
  let H : Subgroup (quintic n).Gal := MulAction.stabilizer (quintic n).Gal δ
  have hidx : H.index ≤ 2 := by
    rw [MulAction.index_stabilizer]
    refine (Set.ncard_le_ncard (t := {δ, -δ}) ?_ (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
    rintro _ ⟨σ, rfl⟩
    have h2 : (σ • δ) ^ 2 = δ ^ 2 := by
      change (σ δ) ^ 2 = _
      rw [← map_pow, hsq]
      exact AlgEquiv.commutes σ _
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h <;> simp [h]
  have hT := no_index_two e H hidx
  have hfix : ∀ σ : (quintic n).Gal, σ • δ = δ := fun σ => by
    have : σ ∈ H := hT ▸ Subgroup.mem_top σ
    exact MulAction.mem_stabilizer_iff.mp this
  obtain ⟨q, hq⟩ := (@IsGalois.mem_range_algebraMap_iff_fixed ℚ _ _ _ _ this _ δ).mpr (fun σ => hfix σ)
  refine arith n hn q ((algebraMap ℚ (quintic n).SplittingField).injective ?_)
  rw [map_pow]
  exact (congrArg (· ^ 2) hq).trans hsq


theorem a5_sub (H : Subgroup (alternatingGroup (Fin 5))) (h15 : 15 ∣ Nat.card H) : H = ⊤ := by
  have hc : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup]; norm_num [Nat.factorial]
  have hmul := H.card_mul_index
  rw [hc] at hmul
  have h15' : 15 ≤ Nat.card H := Nat.le_of_dvd Nat.card_pos h15
  have hidx : H.index ≤ 4 := by
    by_contra! hh
    have := Nat.mul_le_mul h15' (show 5 ≤ H.index by omega)
    omega
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore inferInstance with hb | ht
  · have hinj : Function.Injective
        (MulAction.toPermHom (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5) ⧸ H)) := by
      rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker, hb]
    have h1 := Nat.card_le_card_of_injective _ hinj
    rw [hc, Nat.card_perm, ← Subgroup.index_eq_card] at h1
    have h2 := Nat.factorial_le hidx
    norm_num [Nat.factorial] at h2
    omega
  · exact top_le_iff.mp (ht ▸ H.normalCore_le)

theorem iso_of_injective (G : Type*) [Group G]
    (f : G →* alternatingGroup (Fin 5)) (hf : Function.Injective f)
    (hdiv : 15 ∣ Nat.card G) : Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have hcard := Nat.card_congr (MonoidHom.ofInjective hf).toEquiv
  have htop := a5_sub f.range (hcard ▸ hdiv)
  exact ⟨MulEquiv.ofBijective f ⟨hf, MonoidHom.range_eq_top.mp htop⟩⟩

theorem perm_inj (p : ℚ[X]) :
    Function.Injective (MulAction.toPermHom p.Gal (rootSet p p.SplittingField)) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have h : ∀ x ∈ p.rootSet p.SplittingField, σ x = x := fun x hx => by
    have := congrArg
      (fun π : Equiv.Perm (rootSet p p.SplittingField) => (π ⟨x, hx⟩ : p.SplittingField)) hσ
    exact this
  apply AlgEquiv.coe_toAlgHom_injective
  exact AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet p) (fun x hx => h x hx)

theorem sign_of_fixed {L : Type*} [Field L] [CharZero L] (v : Fin 5 → L)
    (hv : Function.Injective v) (σ : L →+* L) (π : Equiv.Perm (Fin 5))
    (hπ : ∀ i, σ (v i) = v (π i))
    (hfix : σ (Matrix.vandermonde v).det = (Matrix.vandermonde v).det) :
    Equiv.Perm.sign π = 1 := by
  have h1 : σ (Matrix.vandermonde v).det = (Equiv.Perm.sign π : ℤ) * (Matrix.vandermonde v).det := by
    have hm : σ.mapMatrix (Matrix.vandermonde v) = (Matrix.vandermonde v).submatrix π id := by
      ext i j
      simp [Matrix.vandermonde_apply, hπ]
    rw [RingHom.map_det, hm, Matrix.det_permute]
  rw [hfix] at h1
  have h0 : (Matrix.vandermonde v).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have h2 : (((Equiv.Perm.sign π : ℤ) : L)) = 1 := by
    have := mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm)
    exact_mod_cast this
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · exact h
  · rw [h] at h2; norm_num at h2


theorem neg10 {R : Type*} [CommRing R] (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : R) :
    (-x1) * ((-x2) * ((-x3) * (-x4))) * ((-x5) * ((-x6) * (-x7)) * ((-x8) * (-x9) * (-x10))) =
      x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9 * x10 := by
  ring

theorem vdm5 {R : Type*} [CommRing R] (a b c d e : R) :
    (Matrix.vandermonde ![a, b, c, d, e]).det =
      (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) := by
  rw [Matrix.det_vandermonde]
  simp [Fin.prod_univ_succ, Fin.prod_Ioi_succ]
  rw [← neg10 (a-b) (a-c) (a-d) (a-e) (b-c) (b-d) (b-e) (c-d) (c-e) (d-e)]
  simp only [neg_sub]

open OMA.S_oeis_a135064 in
theorem setup (n : ℕ) (hn : 0 < n) : ∃ a b c d e : (quintic n).SplittingField,
    ((quintic n).map (algebraMap ℚ (quintic n).SplittingField)).roots = ↑[a, b, c, d, e] ∧
    (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) ≠ 0 ∧
    ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 =
      algebraMap ℚ _ (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) ∧
    (quintic n).Separable := by
  obtain ⟨a, b, c, d, e, hP, hr⟩ := five_roots _ ((quintic_monic n).map _)
    (SplittingField.splits (quintic n))
    (by rw [(quintic_monic n).natDegree_map, quintic_natDegree])
  have hsq := delta_sq n hn a b c d e hP
  have hD : (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) ≠ 0 := by positivity
  have h0 : (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) ≠ 0 := by
    intro h0
    rw [h0] at hsq
    apply hD
    apply (algebraMap ℚ (quintic n).SplittingField).injective
    rw [← hsq]; simp
  refine ⟨a, b, c, d, e, hr, h0, hsq, ?_⟩
  have hnd := (nodup_roots_iff_of_splits (Polynomial.map_ne_zero (quintic_monic n).ne_zero)
      (SplittingField.splits (quintic n))).mp (hr ▸ Multiset.coe_nodup.mpr (ten_ne a b c d e h0))
  exact (Polynomial.separable_map _).mp hnd

open OMA.S_oeis_a135064 in
/-- Square discriminant + irreducible + order divisible by 3 gives A5. -/
theorem lucas_gal (n m : ℕ) (hn : 0 < n) (hm : n ^ 2 + 4 = 5 * m ^ 2)
    (hirr : Irreducible (quintic n)) (h3 : 3 ∣ Nat.card (quintic n).Gal) :
    Nonempty ((quintic n).Gal ≃* alternatingGroup (Fin 5)) := by
  classical
  obtain ⟨a, b, c, d, e, hr, h0, hsq, hsep⟩ := setup n hn
  have hne := h0
  simp only [mul_ne_zero_iff, sub_ne_zero] at hne
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3'⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hne
  let v : Fin 5 → (quintic n).SplittingField := ![a, b, c, d, e]
  have hvinj : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [v, eq_comm]
  have hmem : ∀ i, v i ∈ (quintic n).rootSet (quintic n).SplittingField := by
    intro i
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset]
    unfold aroots
    rw [hr]
    fin_cases i <;> simp [v]
  have hsurj : ∀ x ∈ (quintic n).rootSet (quintic n).SplittingField, ∃ i, v i = x := by
    intro x hx
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset] at hx
    unfold aroots at hx
    rw [hr] at hx
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  let F : Fin 5 ≃ (quintic n).rootSet (quintic n).SplittingField :=
    Equiv.ofBijective (fun i => ⟨v i, hmem i⟩)
      ⟨fun i j h => hvinj (Subtype.ext_iff.mp h),
       fun ⟨x, hx⟩ => by obtain ⟨i, hi⟩ := hsurj x hx; exact ⟨i, Subtype.ext hi⟩⟩
  let Φ : (quintic n).Gal →* Equiv.Perm (Fin 5) :=
    (F.symm.permCongrHom.toMonoidHom).comp
      (MulAction.toPermHom (quintic n).Gal ((quintic n).rootSet (quintic n).SplittingField))
  have hΦ : ∀ (σ : (quintic n).Gal) (i : Fin 5), v (Φ σ i) = σ (v i) := by
    intro σ i
    have : F (Φ σ i) = σ • F i := by simp [Φ, Equiv.permCongrHom]
    exact congrArg Subtype.val this
  have hΦinj : Function.Injective Φ :=
    (F.symm.permCongrHom.injective).comp (perm_inj (quintic n))
  -- the Vandermonde determinant is rational
  have hdet : (Matrix.vandermonde v).det ^ 2 =
      (algebraMap ℚ (quintic n).SplittingField (7200 * (n:ℚ) ^ 2 * (5 * m))) ^ 2 := by
    rw [vdm5, hsq, ← map_pow]
    congr 1
    have : ((n:ℚ)) ^ 2 + 4 = 5 * (m:ℚ) ^ 2 := by exact_mod_cast hm
    rw [this]; ring
  have hfix : ∀ σ : (quintic n).Gal, σ (Matrix.vandermonde v).det = (Matrix.vandermonde v).det := by
    intro σ
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdet with h | h
    · rw [h]; exact AlgEquiv.commutes σ _
    · rw [h, map_neg]; congr 1; exact AlgEquiv.commutes σ _
  have hsign : ∀ σ : (quintic n).Gal, Equiv.Perm.sign (Φ σ) = 1 := fun σ =>
    sign_of_fixed v hvinj (σ : (quintic n).SplittingField ≃ₐ[ℚ] (quintic n).SplittingField).toRingEquiv.toRingHom
      (Φ σ) (fun i => (hΦ σ i).symm) (hfix σ)
  let Ψ : (quintic n).Gal →* alternatingGroup (Fin 5) :=
    Φ.codRestrict _ (fun σ => Equiv.Perm.mem_alternatingGroup.mpr (hsign σ))
  have hΨ : Function.Injective Ψ := by
    intro x y h
    exact hΦinj (congrArg Subtype.val h)
  have h5' : 5 ∣ Nat.card (quintic n).Gal := by
    have := Gal.prime_degree_dvd_card hirr (by rw [quintic_natDegree]; norm_num)
    rwa [quintic_natDegree] at this
  exact iso_of_injective _ Ψ hΨ (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h5')


theorem irr_quintic {F : Type*} [Field F] (s : F)
    (hroot : ∀ x : F, x ^ 5 - 10 * s * x ^ 2 - 24 * s ≠ 0)
    (hquad : ∀ u v : F, ¬ ((u ^ 2 - v) * v + (-10 * s + 2 * u * v - u ^ 3) * u = 0 ∧
      (-10 * s + 2 * u * v - u ^ 3) * v + 24 * s = 0)) :
    Irreducible (X ^ 5 - C (10 * s) * X ^ 2 - C (24 * s) : F[X]) := by
  have hm : (X ^ 5 - C (10 * s) * X ^ 2 - C (24 * s) : F[X]).Monic := by monicity!
  have hd : (X ^ 5 - C (10 * s) * X ^ 2 - C (24 * s) : F[X]).natDegree = 5 := by compute_degree!
  rw [hm.irreducible_iff_natDegree']
  refine ⟨fun h => by rw [h] at hd; simp at hd, ?_⟩
  intro f g hf hg hfg hmem
  rw [hd] at hmem
  have hdeg := congrArg natDegree hfg
  rw [hf.natDegree_mul hg, hd] at hdeg
  simp only [Finset.mem_Ioc] at hmem
  have hg12 : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
  rcases hg12 with h1 | h2
  · -- a root
    have hgx := hg.eq_X_add_C h1
    have := congrArg (eval (-(g.coeff 0))) hfg
    rw [hgx] at this
    simp at this
    exact hroot (-(g.coeff 0)) (by linear_combination -this)
  · have hf3 : f.natDegree = 3 := by omega
    have f3 : f.coeff 3 = 1 := by have := hf.coeff_natDegree; rwa [hf3] at this
    have g2 : g.coeff 2 = 1 := by have := hg.coeff_natDegree; rwa [h2] at this
    have f4 : f.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have g3 : g.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have g4 : g.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have c0 := congrArg (fun q => coeff q 0) hfg
    have c1 := congrArg (fun q => coeff q 1) hfg
    have c2 := congrArg (fun q => coeff q 2) hfg
    have c3 := congrArg (fun q => coeff q 3) hfg
    have c4 := congrArg (fun q => coeff q 4) hfg
    simp only [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_cons, Finset.map_cons, Finset.map_singleton,
      Finset.sum_singleton, Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk,
      Prod.map, Function.Embedding.refl_apply, Nat.succ_eq_add_one,
      coeff_sub, coeff_X_pow, coeff_C] at c0 c1 c2 c3 c4
    norm_num [f3, g2, f4, g3, g4] at c0 c1 c2 c3 c4
    apply hquad (g.coeff 1) (g.coeff 0)
    have ha : f.coeff 2 = -(g.coeff 1) := by linear_combination c4
    have hb : f.coeff 1 = (g.coeff 1) ^ 2 - g.coeff 0 := by linear_combination c3 - (g.coeff 1) * ha
    have hc : f.coeff 0 = -10 * s + 2 * g.coeff 1 * g.coeff 0 - (g.coeff 1) ^ 3 := by
      linear_combination c2 - (g.coeff 0) * ha - (g.coeff 1) * hb
    constructor
    · rw [← hb, ← hc]; linear_combination c1
    · rw [← hc]; linear_combination c0

theorem irr_mod (p : ℕ) [Fact p.Prime] (n : ℤ)
    (h1 : ∀ x : ℕ, x < p → ¬ (p : ℤ) ∣ (x : ℤ) ^ 5 - 10 * n * (x : ℤ) ^ 2 - 24 * n)
    (h2 : ∀ u : ℕ, u < p → ∀ v : ℕ, v < p →
      ¬ ((p : ℤ) ∣ ((u : ℤ) ^ 2 - v) * v + (-10 * n + 2 * u * v - (u : ℤ) ^ 3) * u ∧
        (p : ℤ) ∣ (-10 * n + 2 * u * v - (u : ℤ) ^ 3) * v + 24 * n)) :
    Irreducible (X ^ 5 - C (10 * (n : ZMod p)) * X ^ 2 - C (24 * (n : ZMod p)) : (ZMod p)[X]) := by
  apply irr_quintic
  · intro x hx
    apply h1 x.val (ZMod.val_lt x)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hx
  · rintro u v ⟨hu, hv⟩
    apply h2 u.val (ZMod.val_lt u) v.val (ZMod.val_lt v)
    constructor
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hu
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hv

/-- irreducible mod p implies irreducible over ℚ -/
theorem irr_rat (p : ℕ) [Fact p.Prime] (n : ℕ)
    (h : Irreducible (X ^ 5 - C (10 * ((n : ℤ) : ZMod p)) * X ^ 2 - C (24 * ((n : ℤ) : ZMod p)) :
      (ZMod p)[X])) :
    Irreducible (X ^ 5 - C (10 * (n : ℚ)) * X ^ 2 - C (24 * (n : ℚ)) : ℚ[X]) := by
  have hm : (X ^ 5 - C (10 * (n : ℤ)) * X ^ 2 - C (24 * (n : ℤ)) : ℤ[X]).Monic := by monicity!
  have hZ : Irreducible (X ^ 5 - C (10 * (n : ℤ)) * X ^ 2 - C (24 * (n : ℤ)) : ℤ[X]) := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) _ hm
    have e : (X ^ 5 - C (10 * (n : ℤ)) * X ^ 2 - C (24 * (n : ℤ)) : ℤ[X]).map
        (Int.castRingHom (ZMod p)) =
        X ^ 5 - C (10 * ((n : ℤ) : ZMod p)) * X ^ 2 - C (24 * ((n : ℤ) : ZMod p)) := by
      have ha : (Int.castRingHom (ZMod p)) (10 * (n : ℤ)) = 10 * ((n : ℤ) : ZMod p) := by simp
      have hb : (Int.castRingHom (ZMod p)) (24 * (n : ℤ)) = 24 * ((n : ℤ) : ZMod p) := by simp
      rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, ha, hb]
    rw [e]; exact h
  have := (Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hm).mp hZ
  have e : (X ^ 5 - C (10 * (n : ℤ)) * X ^ 2 - C (24 * (n : ℤ)) : ℤ[X]).map (algebraMap ℤ ℚ) =
      X ^ 5 - C (10 * (n : ℚ)) * X ^ 2 - C (24 * (n : ℚ)) := by
    have ha : (algebraMap ℤ ℚ) (10 * (n : ℤ)) = 10 * (n : ℚ) := by simp
    have hb : (algebraMap ℤ ℚ) (24 * (n : ℤ)) = 24 * (n : ℚ) := by simp
    rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, ha, hb]
  rwa [e] at this


/-- A rational root of a monic integer sextic of this shape is an integer. -/
theorem int_root (t : ℚ) (A B C : ℤ) (h : t ^ 6 - A * t ^ 2 - B * t - C = 0) : ∃ z : ℤ, t = z := by
  refine ⟨t.num, ?_⟩
  have hz : (t.num : ℚ) = t * t.den := (Rat.mul_den_eq_num t).symm
  have hq : (t.num ^ 6 : ℤ) = (t.den : ℤ) * (A * t.num ^ 2 * t.den ^ 3 + B * t.num * t.den ^ 4 + C * t.den ^ 5) := by
    have : ((t.num : ℚ)) ^ 6 = (t.den : ℚ) * (A * (t.num : ℚ) ^ 2 * (t.den : ℚ) ^ 3 + B * t.num * (t.den : ℚ) ^ 4 +
        C * (t.den : ℚ) ^ 5) := by
      rw [hz]; linear_combination (t.den : ℚ) ^ 6 * h
    exact_mod_cast this
  have hcop : IsCoprime (t.den : ℤ) (t.num ^ 6) := by
    apply IsCoprime.pow_right
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact t.reduced
  have hu : IsUnit (t.den : ℤ) := hcop.isUnit_of_dvd' (dvd_refl _) ⟨_, hq⟩
  have h1 : t.den = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h
    · exact_mod_cast h
    · have := t.den_pos; omega
  rw [← Rat.num_div_den t, h1]; simp


theorem irr_one : Irreducible (OMA.S_oeis_a135064.quintic 1) := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  apply irr_rat 19 1
  apply irr_mod 19 ((1 : ℕ) : ℤ)
  · decide +kernel
  · decide +kernel

theorem no_root_one (t : ℚ) (ht : t ^ 6 - 6000 * ((1 : ℕ) : ℚ) ^ 2 * t ^ 2 - 36000 * ((1 : ℕ) : ℚ) ^ 2 * ((1 : ℕ) : ℚ) * t
      - 10000 * ((1 : ℕ) : ℚ) ^ 4 = 0) : False := by
  obtain ⟨z, rfl⟩ := int_root t 6000 36000 10000 (by push_cast at ht ⊢; linear_combination ht)
  have hz : z ^ 6 - 6000 * z ^ 2 - 36000 * z - 10000 = 0 := by
    have : (z : ℚ) ^ 6 - 6000 * (z : ℚ) ^ 2 - 36000 * (z : ℚ) - 10000 = 0 := by
      push_cast at ht; linear_combination ht
    exact_mod_cast this
  have h7 := congrArg (Int.cast : ℤ → ZMod 7) hz
  push_cast at h7
  have key : ∀ x : ZMod 7, x ^ 6 - 6000 * x ^ 2 - 36000 * x - 10000 ≠ 0 := by decide
  exact key _ h7

end OMA.R_oeis_a135064_R2

namespace OMA.A135064R2H1

open OMA.R_oeis_a135064_R2


/-- The pentagonal resolvent identity for a quintic with e1 = e2 = e4 = 0. -/
theorem pent_id {R : Type*} [CommRing R] (a b c d e : R) (h1 : a + b + c + d + e = 0)
    (h2 : a*b+a*c+a*d+a*e+b*c+b*d+b*e+c*d+c*e+d*e = 0)
    (h4 : a*b*c*d+a*b*c*e+a*b*d*e+a*c*d*e+b*c*d*e = 0) :
    (a*b+b*c+c*d+d*e+e*a) ^ 6 - 25 * (a*b*c+a*b*d+a*b*e+a*c*d+a*c*e+a*d*e+b*c*d+b*c*e+b*d*e+c*d*e) * (a*b*c*d*e) * (a*b+b*c+c*d+d*e+e*a) ^ 2
      - ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) * (a*b+b*c+c*d+d*e+e*a)
      - (a*b*c+a*b*d+a*b*e+a*c*d+a*c*e+a*d*e+b*c*d+b*c*e+b*d*e+c*d*e) ^ 4 = 0 := by
  obtain rfl : e = -(a + b + c + d) := by linear_combination h1
  linear_combination
    (      - d^10 + c*d^9 - c^3*d^7 + 2*c^4*d^6 + 3*c^5*d^5 + c^6*d^4 - 5*b*d^9 + 11*b*c*d^8
      + b*c^2*d^7 + 66*b*c^3*d^6 + 172*b*c^4*d^5 + 162*b*c^5*d^4 + 59*b*c^6*d^3 - 5*b*c^7*d^2
      - 5*b*c^8*d - 9*b^2*d^8 + 24*b^2*c*d^7 - 68*b^2*c^2*d^6 + 79*b^2*c^3*d^5 + 202*b^2*c^4*d^4
      + 55*b^2*c^5*d^3 - 66*b^2*c^6*d^2 - 25*b^2*c^7*d - 6*b^3*d^7 + 53*b^3*c*d^6
      - 32*b^3*c^2*d^5 + 192*b^3*c^3*d^4 + 91*b^3*c^4*d^3 - 77*b^3*c^5*d^2 - 19*b^3*c^6*d
      + b^4*d^6 + 35*b^4*c*d^5 + 64*b^4*c^2*d^4 + 203*b^4*c^3*d^3 + 24*b^4*c^4*d^2
      + 50*b^4*c^5*d + b^4*c^6 + 3*b^5*d^5 + 28*b^5*c*d^4 + 92*b^5*c^2*d^3 + 95*b^5*c^3*d^2
      + 115*b^5*c^4*d + 3*b^5*c^5 + b^6*d^4 + 22*b^6*c*d^3 + 15*b^6*c^2*d^2 + 102*b^6*c^3*d
      + b^6*c^4 - 5*b^7*c*d^2 + 35*b^7*c^2*d + 5*b^8*c*d - 11*a*d^9 + 5*a*c*d^8 + 17*a*c^2*d^7
      + 70*a*c^3*d^6 + 162*a*c^4*d^5 + 158*a*c^5*d^4 + 59*a*c^6*d^3 - 5*a*c^7*d^2 - 5*a*c^8*d
      - 43*a*b*d^8 + 67*a*b*c*d^7 + 42*a*b*c^2*d^6 + 202*a*b*c^3*d^5 + 452*a*b*c^4*d^4
      + 302*a*b*c^5*d^3 + 21*a*b*c^6*d^2 - 30*a*b*c^7*d - 5*a*b*c^8 - 64*a*b^2*d^7
      + 185*a*b^2*c*d^6 + 58*a*b^2*c^2*d^5 + 379*a*b^2*c^3*d^4 + 452*a*b^2*c^4*d^3
      + 8*a*b^2*c^5*d^2 - 105*a*b^2*c^6*d - 25*a*b^2*c^7 - 3*a*b^3*d^6 + 225*a*b^3*c*d^5
      + 186*a*b^3*c^2*d^4 + 503*a*b^3*c^3*d^3 + 144*a*b^3*c^4*d^2 - 83*a*b^3*c^5*d
      - 23*a*b^3*c^6 + 35*a*b^4*d^5 + 153*a*b^4*c*d^4 + 368*a*b^4*c^2*d^3 + 313*a*b^4*c^3*d^2
      + 133*a*b^4*c^4*d + 40*a*b^4*c^5 + 42*a*b^5*d^4 + 141*a*b^5*c*d^3 + 225*a*b^5*c^2*d^2
      + 237*a*b^5*c^3*d + 125*a*b^5*c^4 + 26*a*b^6*d^3 + 35*a*b^6*c*d^2 + 135*a*b^6*c^2*d
      + 106*a*b^6*c^3 - 5*a*b^7*d^2 + 35*a*b^7*c*d + 35*a*b^7*c^2 + 5*a*b^8*d + 5*a*b^8*c
      - 54*a^2*d^8 - 8*a^2*c*d^7 + 20*a^2*c^2*d^6 + 2*a^2*c^3*d^5 + 42*a^2*c^4*d^4
      + 78*a^2*c^5*d^3 + 29*a^2*c^6*d^2 - 160*a^2*b*d^7 + 212*a^2*b*c*d^6 + 259*a^2*b*c^2*d^5
      + 180*a^2*b*c^3*d^4 + 277*a^2*b*c^4*d^3 + 162*a^2*b*c^5*d^2 + 20*a^2*b*c^6*d
      - 101*a^2*b^2*d^6 + 603*a^2*b^2*c*d^5 + 415*a^2*b^2*c^2*d^4 + 390*a^2*b^2*c^3*d^3
      + 296*a^2*b^2*c^4*d^2 + 60*a^2*b^2*c^5*d - 5*a^2*b^2*c^6 + 46*a^2*b^3*d^5
      + 426*a^2*b^3*c*d^4 + 389*a^2*b^3*c^2*d^3 + 383*a^2*b^3*c^3*d^2 + 88*a^2*b^3*c^4*d
      - 10*a^2*b^3*c^5 + 19*a^2*b^4*d^4 + 229*a^2*b^4*c*d^3 + 286*a^2*b^4*c^2*d^2
      + 114*a^2*b^4*c^3*d - 41*a^2*b^4*c^4 + 57*a^2*b^5*d^3 + 117*a^2*b^5*c*d^2
      + 73*a^2*b^5*c^2*d + 13*a^2*b^5*c^3 - a^2*b^6*d^2 + 26*a^2*b^6*c*d + 19*a^2*b^6*c^2
      + 5*a^2*b^7*d + 5*a^2*b^7*c - 155*a^3*d^7 - 70*a^3*c*d^6 + 87*a^3*c^2*d^5 + 25*a^3*c^3*d^4
      - 9*a^3*c^4*d^3 + 27*a^3*c^5*d^2 + 11*a^3*c^6*d - 298*a^3*b*d^6 + 492*a^3*b*c*d^5
      + 810*a^3*b*c^2*d^4 + 410*a^3*b*c^3*d^3 + 194*a^3*b*c^4*d^2 + 61*a^3*b*c^5*d + 7*a^3*b*c^6
      - 8*a^3*b^2*d^5 + 1014*a^3*b^2*c*d^4 + 756*a^3*b^2*c^2*d^3 + 399*a^3*b^2*c^3*d^2
      + 223*a^3*b^2*c^4*d + 52*a^3*b^2*c^5 + 77*a^3*b^3*d^4 + 440*a^3*b^3*c*d^3
      + 380*a^3*b^3*c^2*d^2 + 308*a^3*b^3*c^3*d + 108*a^3*b^3*c^4 + 36*a^3*b^4*d^3
      + 227*a^3*b^4*c*d^2 + 202*a^3*b^4*c^2*d + 11*a^3*b^4*c^3 + 33*a^3*b^5*d^2 + 52*a^3*b^5*c*d
      - 5*a^3*b^5*c^2 - a^3*b^6*d - a^3*b^6*c - 285*a^4*d^6 - 203*a^4*c*d^5 + 112*a^4*c^2*d^4
      + 117*a^4*c^3*d^3 + 44*a^4*c^4*d^2 + 17*a^4*c^5*d + a^4*c^6 - 321*a^4*b*d^5
      + 642*a^4*b*c*d^4 + 1019*a^4*b*c^2*d^3 + 471*a^4*b*c^3*d^2 + 98*a^4*b*c^4*d + 3*a^4*b*c^5
      + 92*a^4*b^2*d^4 + 815*a^4*b^2*c*d^3 + 465*a^4*b^2*c^2*d^2 + 131*a^4*b^2*c^3*d
      + 29*a^4*b^2*c^4 + 65*a^4*b^3*d^3 + 215*a^4*b^3*c*d^2 + 209*a^4*b^3*c^2*d
      + 147*a^4*b^3*c^3 + 42*a^4*b^4*d^2 + 122*a^4*b^4*c*d + 77*a^4*b^4*c^2 + 13*a^4*b^5*d
      + 17*a^4*b^5*c + a^4*b^6 - 348*a^5*d^5 - 326*a^5*c*d^4 - 23*a^5*c^2*d^3 + 46*a^5*c^3*d^2
      + 20*a^5*c^4*d + 3*a^5*c^5 - 208*a^5*b*d^4 + 482*a^5*b*c*d^3 + 618*a^5*b*c^2*d^2
      + 215*a^5*b*c^3*d + 20*a^5*b*c^4 + 92*a^5*b^2*d^3 + 294*a^5*b^2*c*d^2 + 33*a^5*b^2*c^2*d
      - 37*a^5*b^2*c^3 + 22*a^5*b^3*d^2 + 32*a^5*b^3*c*d + 44*a^5*b^3*c^2 + 17*a^5*b^4*d
      + 27*a^5*b^4*c + 3*a^5*b^5 - 285*a^6*d^4 - 298*a^6*c*d^3 - 101*a^6*c^2*d^2 - 13*a^6*c^3*d
      + a^6*c^4 - 70*a^6*b*d^3 + 232*a^6*b*c*d^2 + 205*a^6*b*c^2*d + 43*a^6*b*c^3
      + 40*a^6*b^2*d^2 + 22*a^6*b^2*c*d - 38*a^6*b^2*c^2 - 4*a^6*b^3*c + 2*a^6*b^4 - 155*a^7*d^3
      - 155*a^7*c*d^2 - 54*a^7*c^2*d - 6*a^7*c^3 - 3*a^7*b*d^2 + 72*a^7*b*c*d + 34*a^7*b*c^2
      + 7*a^7*b^2*d - 9*a^7*b^2*c - a^7*b^3 - 54*a^8*d^2 - 43*a^8*c*d - 9*a^8*c^2 + 5*a^8*b*d
      + 11*a^8*b*c - 11*a^9*d - 5*a^9*c + a^9*b - a^10) * h2 +
    (      - 10*c*d^7 - 70*c^2*d^6 - 155*c^3*d^5 - 205*c^4*d^4 - 145*c^5*d^3 - 50*c^6*d^2 + 5*c^7*d
      + 5*c^8 + 10*b*d^7 + 30*b*c*d^6 - 35*b*c^2*d^5 - 155*b*c^3*d^4 - 150*b*c^4*d^3
      - 10*b*c^5*d^2 + 75*b*c^6*d + 25*b*c^7 - 10*b^2*d^6 - 5*b^2*c*d^5 - 95*b^2*c^2*d^4
      - 185*b^2*c^3*d^3 - 30*b^2*c^4*d^2 + 125*b^2*c^5*d + 30*b^2*c^6 - 5*b^3*d^5 - 25*b^3*c*d^4
      - 110*b^3*c^2*d^3 - 150*b^3*c^3*d^2 + 80*b^3*c^4*d - 10*b^3*c^5 - 45*b^4*d^4
      - 50*b^4*c*d^3 - 185*b^4*c^2*d^2 - 50*b^4*c^3*d - 95*b^4*c^4 - 10*b^5*d^3 - 75*b^5*c*d^2
      - 80*b^5*c^2*d - 135*b^5*c^3 - 25*b^6*d^2 - 10*b^6*c*d - 105*b^6*c^2 + 5*b^7*d - 35*b^7*c
      - 5*b^8 + 5*a*d^7 + 20*a*c*d^6 + 15*a*c^2*d^5 - 35*a*c^3*d^4 - 75*a*c^4*d^3 - 60*a*c^5*d^2
      - 20*a*c^6*d + 20*a*b*c*d^5 + 10*a*b*c^2*d^4 - 80*a*b*c^3*d^3 - 75*a*b*c^4*d^2
      + 20*a*b*c^6 + 15*a*b^2*d^5 + 35*a*b^2*c*d^4 + 45*a*b^2*c^2*d^3 + 75*a*b^2*c^4*d
      + 60*a*b^2*c^5 - 10*a*b^3*d^4 - 45*a*b^3*c^2*d^2 + 80*a*b^3*c^3*d + 75*a*b^3*c^4
      + 10*a*b^4*d^3 - 35*a*b^4*c*d^2 - 10*a*b^4*c^2*d + 35*a*b^4*c^3 - 15*a*b^5*d^2
      - 20*a*b^5*c*d - 15*a*b^5*c^2 - 20*a*b^6*c - 5*a*b^7) * h4


theorem d5_dec : ∀ h : Equiv.Perm (Fin 5), Equiv.Perm.sign h = 1 →
    (∀ j : Fin 5, ((finRotate 5) ^ (j : ℕ) * h) ^ 3 = 1 → (finRotate 5) ^ (j : ℕ) * h = 1) →
    (∀ i, h i = h 0 + i) ∨ (∀ i, h i = h 0 - i) := by
  decide +kernel

theorem conj_dec : ∀ c : Equiv.Perm (Fin 5), c ^ 5 = 1 → c ≠ 1 →
    ∃ P : Equiv.Perm (Fin 5), P⁻¹ * c * P = finRotate 5 := by
  decide +kernel


theorem vieta {K : Type*} [Field K] [CharZero K] (n a b c d e : K)
    (hP : (X ^ 5 - C (10 * n) * X ^ 2 - C (24 * n) : K[X]) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e)) :
    a + b + c + d + e = 0 ∧
    a*b+a*c+a*d+a*e+b*c+b*d+b*e+c*d+c*e+d*e = 0 ∧
    a*b*c+a*b*d+a*b*e+a*c*d+a*c*e+a*d*e+b*c*d+b*c*e+b*d*e+c*d*e = 10 * n ∧
    a*b*c*d+a*b*c*e+a*b*d*e+a*c*d*e+b*c*d*e = 0 ∧
    a*b*c*d*e = 24 * n := by
  have ev : ∀ t : K, t ^ 5 - 10 * n * t ^ 2 - 24 * n = (t - a) * (t - b) * (t - c) * (t - d) * (t - e) := by
    intro t
    have := congrArg (fun q : K[X] => q.eval t) hP
    simpa using this
  have e0 := ev 0
  have e1 := ev 1
  have e1' := ev (-1)
  have e2 := ev 2
  have e2' := ev (-2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1/4 : K) * e0 - (1/6 : K) * e1 - (1/6 : K) * e1' + (1/24 : K) * e2 + (1/24 : K) * e2'
  · linear_combination (1/6 : K) * e1 - (1/6 : K) * e1' - (1/12 : K) * e2 + (1/12 : K) * e2'
  · linear_combination (-5/4 : K) * e0 + (2/3 : K) * e1 + (2/3 : K) * e1' - (1/24 : K) * e2 - (1/24 : K) * e2'
  · linear_combination (-2/3 : K) * e1 + (2/3 : K) * e1' + (1/12 : K) * e2 - (1/12 : K) * e2'
  · linear_combination e0

open OMA.S_oeis_a135064 in
theorem perm_rep (n m : ℕ) (hn : 0 < n) (hm : n ^ 2 + 4 = 5 * m ^ 2) :
    ∃ (v : Fin 5 → (quintic n).SplittingField) (Φ : (quintic n).Gal →* Equiv.Perm (Fin 5)),
      Function.Injective Φ ∧
      (∀ (σ : (quintic n).Gal) (i : Fin 5), v (Φ σ i) = σ (v i)) ∧
      (∀ σ : (quintic n).Gal, Equiv.Perm.sign (Φ σ) = 1) ∧
      (quintic n).map (algebraMap ℚ (quintic n).SplittingField) = ∏ i : Fin 5, (X - C (v i)) ∧
      (quintic n).Separable := by
  classical
  obtain ⟨a, b, c, d, e, hP, hr⟩ := five_roots _ ((quintic_monic n).map _)
    (SplittingField.splits (quintic n))
    (by rw [(quintic_monic n).natDegree_map, quintic_natDegree])
  have hr : ((quintic n).map (algebraMap ℚ (quintic n).SplittingField)).roots =
      ↑[a, b, c, d, e] := hr
  have hP : (quintic n).map (algebraMap ℚ (quintic n).SplittingField) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e) := hP
  have hsq := delta_sq n hn a b c d e hP
  have hD : (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) ≠ 0 := by positivity
  have h0 : (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) ≠ 0 := by
    intro h0
    rw [h0] at hsq
    apply hD
    apply (algebraMap ℚ (quintic n).SplittingField).injective
    rw [← hsq]; simp
  have hsep : (quintic n).Separable := by
    have hnd := (nodup_roots_iff_of_splits (Polynomial.map_ne_zero (quintic_monic n).ne_zero)
      (SplittingField.splits (quintic n))).mp (hr ▸ Multiset.coe_nodup.mpr (ten_ne a b c d e h0))
    exact (Polynomial.separable_map _).mp hnd
  have hne := h0
  simp only [mul_ne_zero_iff, sub_ne_zero] at hne
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3'⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hne
  let v : Fin 5 → (quintic n).SplittingField := ![a, b, c, d, e]
  have hvinj : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [v, eq_comm]
  have hmem : ∀ i, v i ∈ (quintic n).rootSet (quintic n).SplittingField := by
    intro i
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset]
    unfold aroots
    rw [hr]
    fin_cases i <;> simp [v]
  have hsurj : ∀ x ∈ (quintic n).rootSet (quintic n).SplittingField, ∃ i, v i = x := by
    intro x hx
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset] at hx
    unfold aroots at hx
    rw [hr] at hx
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  let F : Fin 5 ≃ (quintic n).rootSet (quintic n).SplittingField :=
    Equiv.ofBijective (fun i => ⟨v i, hmem i⟩)
      ⟨fun i j h => hvinj (Subtype.ext_iff.mp h),
       fun ⟨x, hx⟩ => by obtain ⟨i, hi⟩ := hsurj x hx; exact ⟨i, Subtype.ext hi⟩⟩
  let Φ : (quintic n).Gal →* Equiv.Perm (Fin 5) :=
    (F.symm.permCongrHom.toMonoidHom).comp
      (MulAction.toPermHom (quintic n).Gal ((quintic n).rootSet (quintic n).SplittingField))
  have hΦ : ∀ (σ : (quintic n).Gal) (i : Fin 5), v (Φ σ i) = σ (v i) := by
    intro σ i
    have : F (Φ σ i) = σ • F i := by simp [Φ, Equiv.permCongrHom]
    exact congrArg Subtype.val this
  have hΦinj : Function.Injective Φ :=
    (F.symm.permCongrHom.injective).comp (perm_inj (quintic n))
  have hdet : (Matrix.vandermonde v).det ^ 2 =
      (algebraMap ℚ (quintic n).SplittingField (7200 * (n:ℚ) ^ 2 * (5 * m))) ^ 2 := by
    rw [vdm5, hsq, ← map_pow]
    congr 1
    have : ((n:ℚ)) ^ 2 + 4 = 5 * (m:ℚ) ^ 2 := by exact_mod_cast hm
    rw [this]; ring
  have hfix : ∀ σ : (quintic n).Gal, σ (Matrix.vandermonde v).det = (Matrix.vandermonde v).det := by
    intro σ
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdet with h | h
    · rw [h]; exact AlgEquiv.commutes σ _
    · rw [h, map_neg]; congr 1; exact AlgEquiv.commutes σ _
  have hsign : ∀ σ : (quintic n).Gal, Equiv.Perm.sign (Φ σ) = 1 := fun σ =>
    sign_of_fixed v hvinj (σ : (quintic n).SplittingField ≃ₐ[ℚ] (quintic n).SplittingField).toRingEquiv.toRingHom
      (Φ σ) (fun i => (hΦ σ i).symm) (hfix σ)
  refine ⟨v, Φ, hΦinj, hΦ, hsign, ?_, hsep⟩
  rw [hP, Fin.prod_univ_five]
  rfl


/-- an affine relabelling of Z/5 preserves the pentagon sum -/
theorem pent_affine {L : Type*} [CommRing L] (w : Fin 5 → L) (h : Equiv.Perm (Fin 5))
    (hh : (∀ i, h i = h 0 + i) ∨ (∀ i, h i = h 0 - i)) :
    ∑ i : Fin 5, w (h i) * w (h (i + 1)) = ∑ i : Fin 5, w i * w (i + 1) := by
  rcases hh with hh | hh
  · refine Fintype.sum_equiv (Equiv.addLeft (h 0)) _ _ (fun i => ?_)
    rw [hh i, hh (i + 1)]
    simp [add_assoc]
  · refine Fintype.sum_equiv ((Equiv.addRight 1).trans (Equiv.subLeft (h 0))) _ _ (fun i => ?_)
    rw [hh i, hh (i + 1)]
    simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.subLeft_apply]
    have key : ∀ a i : Fin 5, a - (i + 1) + 1 = a - i := by decide
    rw [key, mul_comm]

open OMA.S_oeis_a135064 in
theorem resolvent_root (n m : ℕ) (hn : 0 < n) (hm : n ^ 2 + 4 = 5 * m ^ 2)
    (hirr : Irreducible (quintic n)) (h3 : ¬ 3 ∣ Nat.card (quintic n).Gal) :
    ∃ t : ℚ, t ^ 6 - 6000 * (n : ℚ) ^ 2 * t ^ 2 - 36000 * (n : ℚ) ^ 2 * (m : ℚ) * t
      - 10000 * (n : ℚ) ^ 4 = 0 := by
  obtain ⟨v, Φ, hΦinj, hΦ, hsign, hP, hsep⟩ := perm_rep n m hn hm
  have hgal : IsGalois ℚ (quintic n).SplittingField :=
    @IsGalois.of_separable_splitting_field ℚ _ (quintic n).SplittingField _ _ (quintic n)
      (Polynomial.IsSplittingField.splittingField (quintic n)) hsep
  have h5 : 5 ∣ Nat.card (quintic n).Gal := by
    have := Gal.prime_degree_dvd_card hirr (by rw [quintic_natDegree]; norm_num)
    rwa [quintic_natDegree] at this
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨ρ, hρ⟩ := exists_prime_orderOf_dvd_card' (G := (quintic n).Gal) 5 h5
  have no3 : ∀ τ : (quintic n).Gal, τ ^ 3 = 1 → τ = 1 := by
    intro τ hτ
    have hd : orderOf τ ∣ 3 := orderOf_dvd_of_pow_eq_one hτ
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd with h | h
    · exact orderOf_eq_one_iff.mp h
    · exact absurd (h ▸ orderOf_dvd_natCard τ) h3
  have hc5 : (Φ ρ) ^ 5 = 1 := by
    have : ρ ^ 5 = 1 := hρ ▸ pow_orderOf_eq_one ρ
    rw [← map_pow, this, map_one]
  have hc1 : Φ ρ ≠ 1 := by
    intro h
    have : ρ = 1 := hΦinj (h.trans (map_one Φ).symm)
    rw [this, orderOf_one] at hρ
    norm_num at hρ
  obtain ⟨P, hPc⟩ := conj_dec (Φ ρ) hc5 hc1
  -- conjugated representation
  let Φ' : (quintic n).Gal →* Equiv.Perm (Fin 5) := (MulAut.conj P⁻¹).toMonoidHom.comp Φ
  have hΦ'app : ∀ σ, Φ' σ = P⁻¹ * Φ σ * P := by
    intro σ; simp [Φ']
  have hΦ'inj : Function.Injective Φ' := (MulAut.conj P⁻¹).injective.comp hΦinj
  have hrot : Φ' ρ = finRotate 5 := by rw [hΦ'app, hPc]
  let w : Fin 5 → (quintic n).SplittingField := fun i => v (P i)
  have hw : ∀ (σ : (quintic n).Gal) (i : Fin 5), σ (w i) = w (Φ' σ i) := by
    intro σ i
    simp [w, hΦ'app, hΦ]
  have haff : ∀ σ : (quintic n).Gal,
      (∀ i, Φ' σ i = Φ' σ 0 + i) ∨ (∀ i, Φ' σ i = Φ' σ 0 - i) := by
    intro σ
    apply d5_dec
    · rw [hΦ'app, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, hsign,
        mul_one, Int.units_mul_self]
    · intro j hj
      rw [← hrot, ← map_pow, ← map_mul] at hj ⊢
      rw [← map_pow] at hj
      have := no3 _ (hΦ'inj (hj.trans (map_one Φ').symm))
      rw [this, map_one]
  -- the pentagon sum is fixed, hence rational
  have hθfix : ∀ σ : (quintic n).Gal, σ (∑ i : Fin 5, w i * w (i + 1)) = ∑ i : Fin 5, w i * w (i + 1) := by
    intro σ
    rw [map_sum]
    simp only [map_mul, hw]
    exact pent_affine w (Φ' σ) (haff σ)
  obtain ⟨q, hq⟩ := (@IsGalois.mem_range_algebraMap_iff_fixed ℚ _ _ _ _ hgal _
    (∑ i : Fin 5, w i * w (i + 1))).mpr (fun σ => hθfix σ)
  -- Vieta and the resolvent identity
  have hPw : (quintic n).map (algebraMap ℚ (quintic n).SplittingField) =
      (X - C (w 0)) * (X - C (w 1)) * (X - C (w 2)) * (X - C (w 3)) * (X - C (w 4)) := by
    rw [hP, ← Equiv.prod_comp P, Fin.prod_univ_five]
  have hPw' := hPw
  rw [quintic_map] at hPw'
  obtain ⟨v1, v2, v3, v4, v5⟩ := vieta _ _ _ _ _ _ hPw'
  have hid := pent_id (w 0) (w 1) (w 2) (w 3) (w 4) v1 v2 v4
  rw [v3, v5] at hid
  have hθ : w 0 * w 1 + w 1 * w 2 + w 2 * w 3 + w 3 * w 4 + w 4 * w 0 =
      algebraMap ℚ (quintic n).SplittingField q := by
    rw [hq, Fin.sum_univ_five]; rfl
  rw [hθ] at hid
  have hδ := delta_sq n hn (w 0) (w 1) (w 2) (w 3) (w 4) hPw
  have hδ' : ((w 0 - w 1) * (w 0 - w 2) * (w 0 - w 3) * (w 0 - w 4) * (w 1 - w 2) * (w 1 - w 3) *
      (w 1 - w 4) * (w 2 - w 3) * (w 2 - w 4) * (w 3 - w 4)) ^ 2 =
      (algebraMap ℚ (quintic n).SplittingField (36000 * (n : ℚ) ^ 2 * (m : ℚ))) ^ 2 := by
    rw [hδ, ← map_pow]
    congr 1
    have : ((n:ℚ)) ^ 2 + 4 = 5 * (m:ℚ) ^ 2 := by exact_mod_cast hm
    rw [this]; ring
  have hinj := (algebraMap ℚ (quintic n).SplittingField).injective
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hδ' with h | h
  · rw [h] at hid
    refine ⟨q, hinj ?_⟩
    rw [map_zero, ← hid]
    simp only [map_sub, map_mul, map_pow, map_natCast, map_ofNat]
    ring
  · rw [h] at hid
    refine ⟨-q, hinj ?_⟩
    rw [map_zero, ← hid]
    simp only [map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_neg]
    ring

end OMA.A135064R2H1

namespace OMA.QuinticA5

open OMA.S_oeis_a135064 OMA.R_oeis_a135064_R2

theorem gal_one : Nonempty ((quintic 1).Gal ≃* alternatingGroup (Fin 5)) := by
  have hn : 0 < 1 := by norm_num
  have hm : 1 ^ 2 + 4 = 5 * 1 ^ 2 := by norm_num
  refine lucas_gal 1 1 hn hm irr_one ?_
  by_contra h3
  obtain ⟨t, ht⟩ := OMA.A135064R2H1.resolvent_root 1 1 hn hm irr_one h3
  exact no_root_one t ht

end OMA.QuinticA5
end

open Polynomial OMA.S_oeis_a135064 in
theorem OMA.solution : OMA.R_InverseGalois_inverse_galois_problem_R2_H1_R1.H1 := by
  intro S _ _ _ hle hnc
  obtain ⟨e⟩ := OMA.SimpleLe100.equiv_A5 S hle hnc
  obtain ⟨g⟩ := OMA.QuinticA5.gal_one
  have hsep : (quintic 1).Separable := (OMA.R_oeis_a135064_R2.separable_and_delta 1 (by norm_num)).1
  have hgal : IsGalois ℚ (quintic 1).SplittingField :=
    @IsGalois.of_separable_splitting_field ℚ _ (quintic 1).SplittingField _ _ (quintic 1)
      (Polynomial.IsSplittingField.splittingField (quintic 1)) hsep
  let f : (quintic 1).Gal ≃* S := g.trans e.symm
  exact ⟨(quintic 1).SplittingField, inferInstance, inferInstance, inferInstance, hgal,
    f.toMonoidHom, f.surjective⟩
