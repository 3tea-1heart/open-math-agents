import OMAReductions.R_wp_mckay_conjecture_R2
import Mathlib

/-!
Compare character counts across maximal inclusions by looking at the action
on the coset space. A maximal overgroup of the Sylow normalizer has exactly
one Sylow-fixed coset. If an element of order p in P fixes a second
coset, fusion in the abelian Sylow subgroup lets us choose a representative
of that coset centralizing the element. Otherwise distinct point stabilizers have no
common element of order p.

The two transfer statements apply at every stage of descent, including
intermediate groups whose elements of order prime to p commute.
-/

namespace OMA.R_wp_mckay_conjecture_R2_H2_R1

open OMA.S_wp_mckay_conjecture OMA.R_wp_mckay_conjecture_R2
open scoped Pointwise

/-- Maximal point stabilizers whose intersections with other point stabilizers
have no element of order p. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G)
    (M : Subgroup G), IsMulCommutative (P : Subgroup G) → IsCoatom M →
    (P : Subgroup G) ≤ M → M.index ≡ 1 [MOD p] →
    (P : Subgroup G) ≠ ⊥ →
    (∀ g : G, g ∉ M → ∀ x ∈ M, orderOf x = p → g⁻¹ * x * g ∉ M) →
    p'Count G p = p'Count M p

/-- A unique Sylow-fixed point, but a second point reached by an element
of the centralizer of some element of order p in the Sylow subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G)
    (M : Subgroup G), IsMulCommutative (P : Subgroup G) → IsCoatom M →
    (P : Subgroup G) ≤ M → M.index ≡ 1 [MOD p] →
    MulAction.fixedPoints (P : Subgroup G) (G ⧸ M) = {(↑(1 : G) : G ⧸ M)} →
    (∃ x ∈ P, orderOf x = p ∧ ∃ c : G, c ∉ M ∧ c * x = x * c ∧
      ∃ y ∈ P, c⁻¹ * y * c ∉ M) →
    p'Count G p = p'Count M p

variable {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
  {P : Sylow p G} {M : Subgroup G}

omit [Finite G] [Fact p.Prime] in
private lemma smul_mem (Q : Sylow p G) (g x : G) :
    x ∈ g • Q ↔ g⁻¹ * x * g ∈ Q := by
  change x ∈ (MulAut.conj g • (Q : Subgroup G)) ↔ _
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  rfl

/-- Two Sylow subgroups inside M are conjugate inside M. If one is
obtained by transporting P, the transporter therefore lies in M. -/
private lemma transporter (hn : Subgroup.normalizer (P : Set G) ≤ M)
    (g : G) (hg : ∀ x ∈ P, g⁻¹ * x * g ∈ M) : g ∈ M := by
  have hp : (P : Subgroup G) ≤ M := Subgroup.le_normalizer.trans hn
  have hq : ((g⁻¹ • P : Sylow p G) : Subgroup G) ≤ M := by
    intro x hx
    have ht := (smul_mem P g⁻¹ x).mp hx
    simpa [mul_assoc] using hg _ ht
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq M (P.subtype hp) ((g⁻¹ • P).subtype hq)
  rw [Sylow.smul_subtype] at ha
  have he : (a : G) • P = g⁻¹ • P := Sylow.subtype_injective ha
  have hga : g * (a : G) ∈ Subgroup.normalizer (P : Set G) :=
    Sylow.smul_eq_iff_mem_normalizer.mp (by rw [mul_smul, he, smul_inv_smul])
  simpa using M.mul_mem (hn hga) (M.inv_mem a.property)

private lemma fixed (hn : Subgroup.normalizer (P : Set G) ≤ M) :
    MulAction.fixedPoints (P : Subgroup G) (G ⧸ M) = {(↑(1 : G) : G ⧸ M)} := by
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MulAction.mem_fixedPoints, Set.mem_singleton_iff]
  constructor
  · intro h
    have hg : g ∈ M := by
      apply transporter hn
      intro x hx
      have he : (↑g : G ⧸ M) = ↑(x * g) := (h ⟨x, hx⟩).symm
      simpa [mul_assoc] using QuotientGroup.eq.mp he
    exact (QuotientGroup.eq.mpr (by simpa using hg : (1 : G)⁻¹ * g ∈ M)).symm
  · intro h a
    rw [h]
    change (↑((a : G) * 1) : G ⧸ M) = ↑(1 : G)
    exact (QuotientGroup.eq.mpr (by simpa using
      (show (a : G) ∈ M from hn (Subgroup.le_normalizer a.property)) :
      (1 : G)⁻¹ * ((a : G) * 1) ∈ M)).symm

private lemma into_sylow (hp : (P : Subgroup G) ≤ M)
    (x : G) (hx : x ∈ M) (ho : orderOf x = p) :
    ∃ a ∈ M, a⁻¹ * x * a ∈ P := by
  let z : M := ⟨x, hx⟩
  have hz : IsPGroup p (Subgroup.zpowers z) := by
    apply IsPGroup.of_card (n := 1)
    rw [Nat.card_zpowers, ← Subgroup.orderOf_coe, pow_one]
    exact ho
  obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq M (P.subtype hp) Q
  have hm : z ∈ a • P.subtype hp := ha.symm ▸ (show z ∈ Q from hQ (Subgroup.mem_zpowers z))
  exact ⟨a, a.property, (smul_mem (P.subtype hp) a z).mp hm⟩

/-- A common element of prime order in distinct stabilizers gives a
centralizer outside M. The entire Sylow subgroup cannot fix that coset. -/
private lemma overlap [IsMulCommutative (P : Subgroup G)]
    (hn : Subgroup.normalizer (P : Set G) ≤ M)
    (g : G) (hg : g ∉ M) (x : G) (hx : x ∈ M) (ho : orderOf x = p)
    (hxg : g⁻¹ * x * g ∈ M) :
    ∃ z ∈ P, orderOf z = p ∧ ∃ c : G, c ∉ M ∧ c * z = z * c ∧
      ∃ y ∈ P, c⁻¹ * y * c ∉ M := by
  have hp : (P : Subgroup G) ≤ M := Subgroup.le_normalizer.trans hn
  have ord (u : G) : orderOf (u⁻¹ * x * u) = p :=
    ((MulAut.conj u).symm.orderOf_eq x).trans ho
  obtain ⟨a, ha, hax⟩ := into_sylow hp x hx ho
  obtain ⟨b, hb, hbx⟩ := into_sylow hp _ hxg (ord g)
  let z := a⁻¹ * x * a
  let t := a⁻¹ * g * b
  have ht : t ∉ M := by
    intro h
    apply hg
    simpa [t, mul_assoc] using M.mul_mem ha (M.mul_mem h (M.inv_mem hb))
  have hf : t⁻¹ * z * t ∈ P := by
    rw [show t⁻¹ * z * t = b⁻¹ * (g⁻¹ * x * g) * b by unfold t z; group]
    exact hbx
  obtain ⟨n, hnm, he⟩ := P.conj_eq_normalizer_conj_of_mem z t hax hf
  let c := t * n⁻¹
  have hc : c ∉ M := by
    intro h
    exact ht (by simpa [c] using M.mul_mem h (hn hnm))
  refine ⟨z, hax, ord a, c, hc, ?_, ?_⟩
  · calc
      c * z = t * (n⁻¹ * z * n) * n⁻¹ := by unfold c; group
      _ = z * c := by rw [← he]; unfold c; group
  · by_contra! h
    exact hc (transporter hn c h)

private lemma descent (h₁ : H1) (h₂ : H2) (n : ℕ) :
    ∀ (L : Type) [Group L] [Finite L], Nat.card L ≤ n →
      ∀ (Q : Sylow p L), IsMulCommutative (Q : Subgroup L) →
        p'Count L p = p'Count (Subgroup.normalizer (Q : Set L)) p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L _ _ hsize Q hcomm
    rcases eq_top_or_exists_le_coatom (Subgroup.normalizer (Q : Set L)) with hn | ⟨U, hu, hn⟩
    · exact p'Count_of_normal p Q (Subgroup.normalizer_eq_top_iff.mp hn)
    have hq : (Q : Subgroup L) ≤ U := Subgroup.le_normalizer.trans hn
    have hne : (Q : Subgroup L) ≠ ⊥ := by
      intro h
      have he : (Q : Subgroup L).Normal := by rw [h]; infer_instance
      exact hu.1 (top_unique ((Subgroup.normalizer_eq_top_iff.mpr he) ▸ hn))
    have hfix := fixed hn
    have hi : U.index ≡ 1 [MOD p] := by
      have hd := Q.isPGroup'.card_modEq_card_fixedPoints (L ⧸ U)
      rw [hfix, Nat.card_coe_set_eq, Set.ncard_singleton] at hd
      exact hd
    have step : p'Count L p = p'Count U p := by
      by_cases hsep : ∀ g : L, g ∉ U → ∀ x ∈ U, orderOf x = p → g⁻¹ * x * g ∉ U
      · exact h₁ L p Q U hcomm hu hq hi hne hsep
      push Not at hsep
      obtain ⟨g, hg, x, hx, ho, hxg⟩ := hsep
      exact h₂ L p Q U hcomm hu hq hi hfix (overlap hn g hg x hx ho hxg)
    have hlt : Nat.card U < Nat.card L := by
      rw [← Subgroup.card_top (G := L)]
      exact Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr (lt_top_iff_ne_top.mpr hu.1))
    have hc : IsMulCommutative ((Q.subtype hq) : Subgroup U) := by
      refine ⟨⟨fun a b => Subtype.ext (Subtype.ext ?_)⟩⟩
      exact setLike_mul_comm (s := (Q : Subgroup L)) a.property b.property
    rw [step, ih _ (hlt.trans_le hsize) U le_rfl (Q.subtype hq) hc]
    change p'Count (Subgroup.normalizer (((Q : Subgroup L).subgroupOf U) : Set U)) p = _
    rw [← Subgroup.subgroupOf_normalizer_eq hq]
    exact p'Count_congr p (Subgroup.subgroupOfEquivOfLe hn)

theorem main : H1 → H2 → OMA.R_wp_mckay_conjecture_R2.H2 := by
  intro h₁ h₂ L _ _ q _ Q _ hcomm _
  exact descent h₁ h₂ (Nat.card L) L le_rfl Q hcomm

end OMA.R_wp_mckay_conjecture_R2_H2_R1
