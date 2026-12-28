import OMAReductions.R_mo_107817_R1_H1_R1
import Mathlib

-- Step mo-107817.R1.H1.R1.H1: hypothesis H1 of reduction mo-107817.R1.H1.R1
-- Credit: @ebastos
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-376772.R1.H3.lean (via LTS Wiki)

private theorem jordan_contract_strip {G A : Type} [Group G] [NormedRing A]
    (ρ : G →* A) (hb : ∀ g, ‖ρ g‖ ≤ 1) (x y : G) :
    ‖ρ (x*y*x⁻¹*y⁻¹) - 1‖ ≤ ‖ρ x * ρ y - ρ y * ρ x‖ := by
  have strip (a : A) (g : G) : ‖a * ρ g‖ ≤ ‖a‖ :=
    (norm_mul_le _ _).trans (by simpa using mul_le_mul_of_nonneg_left (hb g) (norm_nonneg a))
  have h : ρ (x*y*x⁻¹*y⁻¹) - 1 =
      (ρ x * ρ y - ρ y * ρ x) * ρ x⁻¹ * ρ y⁻¹ := by
    rw [sub_mul, sub_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    simp
  rw [h]
  exact (strip _ _).trans (strip _ _)

private theorem jordan_contract_swap {A : Type} [NormedRing A] (a b : A) :
    ‖a * b - b * a‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  calc
    _ ≤ ‖a * b‖ + ‖b * a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ * ‖b‖ + ‖b‖ * ‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

private theorem jordan_contract {G A : Type} [Group G] [NormedRing A]
    (ρ : G →* A) (hb : ∀ g, ‖ρ g‖ ≤ 1) (x y : G) :
    ‖ρ (x*y*x⁻¹*y⁻¹) - 1‖ ≤ 2 * ‖ρ x - 1‖ * ‖ρ y - 1‖ := by
  refine (jordan_contract_strip ρ hb x y).trans ?_
  rw [show ρ x * ρ y - ρ y * ρ x =
    (ρ x - 1) * (ρ y - 1) - (ρ y - 1) * (ρ x - 1) by noncomm_ring]
  exact jordan_contract_swap _ _

private theorem jordan_loose {G A : Type} [Group G] [NormedRing A]
    (ρ : G →* A) (hb : ∀ g, ‖ρ g‖ ≤ 1) (x y : G) :
    ‖ρ (x*y*x⁻¹*y⁻¹) - 1‖ ≤ 2 * ‖ρ y - 1‖ := by
  refine (jordan_contract_strip ρ hb x y).trans ?_
  rw [show ρ x * ρ y - ρ y * ρ x =
    ρ x * (ρ y - 1) - (ρ y - 1) * ρ x by noncomm_ring]
  refine (jordan_contract_swap _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [hb x]) (norm_nonneg _)

private theorem jordan_power {G A : Type} [Group G] [Finite G] [NormedRing A]
    [NormedSpace ℝ A] (ρ : G →* A) (hinj : Function.Injective ρ) (g : G)
    (h : ∀ k : ℕ, ‖ρ (g ^ k) - 1‖ < 1) : g = 1 := by
  let S := Set.range (fun k : ℕ => g ^ k)
  obtain ⟨x, ⟨k, rfl⟩, hmax⟩ :=
    Set.exists_max_image S (fun x => ‖ρ x - 1‖) (Set.toFinite S) (Set.range_nonempty _)
  have h₁ : ‖ρ g - 1‖ ≤ ‖ρ (g ^ k) - 1‖ := hmax g ⟨1, pow_one g⟩
  have h₂ : ‖ρ (g ^ k) ^ 2 - 1‖ ≤ ‖ρ (g ^ k) - 1‖ := by
    rw [← map_pow]
    exact hmax _ ⟨k * 2, pow_mul g k 2⟩
  by_contra hne
  have hpos : 0 < ‖ρ (g ^ k) - 1‖ := by
    apply lt_of_lt_of_le _ h₁
    exact norm_pos_iff.mpr (sub_ne_zero.mpr fun he => hne (hinj (he.trans (map_one ρ).symm)))
  have hbound : 2 * ‖ρ (g ^ k) - 1‖ ≤ ‖ρ (g ^ k) - 1‖ + ‖ρ (g ^ k) - 1‖ ^ 2 := by
    let y := ρ (g ^ k)
    calc
      2 * ‖y - 1‖ = ‖(2 : ℝ) • (y - 1)‖ := by rw [norm_smul]; norm_num
      _ = ‖(y ^ 2 - 1) - (y - 1) ^ 2‖ := by rw [two_smul]; congr 1; noncomm_ring
      _ ≤ ‖y ^ 2 - 1‖ + ‖(y - 1) ^ 2‖ := norm_sub_le _ _
      _ ≤ ‖y - 1‖ + ‖y - 1‖ ^ 2 := add_le_add h₂ (by simp only [pow_two]; exact norm_mul_le _ _)
  nlinarith only [hbound, hpos, h k]

private theorem jordan_core {G A : Type} [Group G] [Finite G] [NormedRing A]
    (ρ : G →* A) (hinj : Function.Injective ρ)
    (contract : ∀ x y : G, ‖ρ (x*y*x⁻¹*y⁻¹) - 1‖ ≤ 2 * ‖ρ x - 1‖ * ‖ρ y - 1‖)
    (loose : ∀ x y : G, ‖ρ (x*y*x⁻¹*y⁻¹) - 1‖ ≤ 2 * ‖ρ y - 1‖)
    (power : ∀ g : G, (∀ k : ℕ, ‖ρ (g ^ k) - 1‖ < 1) → g = 1)
    (a b : G) (ha : ‖ρ a - 1‖ < 1/2) (hb : ‖ρ b - 1‖ < 1/2) : Commute a b := by
  classical
  by_contra hab
  let d := fun g : G => ‖ρ g - 1‖
  let S : Set G := {x | d x < 1/2 ∧ ∃ y, d y < 1/2 ∧ ¬ Commute x y}
  have hS : S.Nonempty := ⟨a, ha, b, hb, hab⟩
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image S d (Set.toFinite S) hS
  obtain ⟨hx, y, hy, hxy⟩ := hx
  have hxpos : 0 < d x := by
    apply norm_pos_iff.mpr
    intro hz
    have hone : x = 1 := hinj ((sub_eq_zero.mp hz).trans (map_one ρ).symm)
    exact hxy (by rw [hone]; exact Commute.one_left y)
  let c := x * y * x⁻¹ * y⁻¹
  have hlt : d c < d x := by
    refine (contract x y).trans_lt ?_
    change 2 * d x * d y < d x
    nlinarith [mul_pos hxpos (sub_pos.mpr hy)]
  have hcx : Commute c x := by
    by_contra hn
    exact hlt.not_ge (hmin c ⟨hlt.trans hx, x, hx, hn⟩)
  have hcyx : c * y * x = x * y := by unfold c; group
  have hpow (k : ℕ) : x ^ k * y = c ^ k * y * x ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        x ^ (k + 1) * y = x * (x ^ k * y) := by rw [pow_succ', mul_assoc]
        _ = x * (c ^ k * y * x ^ k) := by rw [ih]
        _ = (x * c ^ k) * y * x ^ k := by simp only [mul_assoc]
        _ = (c ^ k * x) * y * x ^ k := by rw [(hcx.symm.pow_right k).eq]
        _ = c ^ k * (c * y * x) * x ^ k := by rw [hcyx]; simp only [mul_assoc]
        _ = c ^ (k + 1) * y * x ^ (k + 1) := by
          rw [pow_succ c, pow_succ' x]
          simp only [mul_assoc]
  have hce : c = 1 := by
    apply power
    intro k
    have he : x ^ k * y * (x ^ k)⁻¹ * y⁻¹ = c ^ k := by
      rw [hpow k, mul_inv_cancel_right, mul_inv_cancel_right]
    have hl := loose (x ^ k) y
    rw [he] at hl
    exact hl.trans_lt (show 2 * d y < 1 by linarith)
  exact hxy (by rw [hce, one_mul] at hcyx; exact hcyx.symm)

private theorem jordan_closure {G A : Type} [Group G] [NormedRing A]
    (ρ : G →* A) (hb : ∀ g, ‖ρ g‖ ≤ 1)
    (hc : ∀ x y : G, ‖ρ x - 1‖ < 1/2 → ‖ρ y - 1‖ < 1/2 → Commute x y) :
    ∃ H : Subgroup G, H.Normal ∧ IsMulCommutative H ∧ ∀ g, ‖ρ g - 1‖ < 1/2 → g ∈ H := by
  let S := {x : G | ‖ρ x - 1‖ < 1/2}
  refine ⟨Subgroup.closure S, ?_, Subgroup.isMulCommutative_closure
    (fun x hx y hy => (hc x y hx hy).eq), fun _ hg => Subgroup.subset_closure hg⟩
  constructor
  intro x hx g
  have h : Subgroup.closure S ≤ (Subgroup.closure S).comap (MulAut.conj g).toMonoidHom := by
    rw [Subgroup.closure_le]
    intro y hy
    change g * y * g⁻¹ ∈ Subgroup.closure S
    apply Subgroup.subset_closure
    change ‖ρ (g * y * g⁻¹) - 1‖ < 1/2
    have he : ρ (g * y * g⁻¹) - 1 = ρ g * (ρ y - 1) * ρ g⁻¹ := by
      rw [map_mul, map_mul, mul_sub, mul_one, sub_mul, ← map_mul ρ g g⁻¹,
        mul_inv_cancel, map_one]
    rw [he]
    calc
      _ ≤ ‖ρ g * (ρ y - 1)‖ * ‖ρ g⁻¹‖ := norm_mul_le _ _
      _ ≤ ‖ρ g * (ρ y - 1)‖ := mul_le_of_le_one_right (norm_nonneg _) (hb _)
      _ ≤ ‖ρ g‖ * ‖ρ y - 1‖ := norm_mul_le _ _
      _ ≤ ‖ρ y - 1‖ := mul_le_of_le_one_left (norm_nonneg _) (hb _)
      _ < 1/2 := hy
  exact h hx

private theorem jordan_pack {G A : Type} [Group G] [Finite G] [NormedRing A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (ρ : G →* A) (hb : ∀ g, ‖ρ g‖ ≤ 1) (H : Subgroup G)
    (hH : ∀ g, ‖ρ g - 1‖ < 1/2 → g ∈ H) : H.index ≤ 5 ^ Module.finrank ℝ A := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  let f : G ⧸ H → A := fun q => (2 : ℝ) • ρ q.out
  have hsep (q r : G ⧸ H) (hqr : q ≠ r) : 1 ≤ ‖f q - f r‖ := by
    have hne : r.out⁻¹ * q.out ∉ H := by
      intro h
      have he : QuotientGroup.mk r.out = (QuotientGroup.mk q.out : G ⧸ H) :=
        QuotientGroup.eq.mpr h
      rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at he
      exact hqr he.symm
    have hdist : 1/2 ≤ ‖ρ q.out - ρ r.out‖ := by
      calc
        1/2 ≤ ‖ρ (r.out⁻¹ * q.out) - 1‖ := le_of_not_gt (mt (hH _) hne)
        _ = ‖ρ r.out⁻¹ * (ρ q.out - ρ r.out)‖ := by
          rw [mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one]
        _ ≤ ‖ρ r.out⁻¹‖ * ‖ρ q.out - ρ r.out‖ := norm_mul_le _ _
        _ ≤ 1 * ‖ρ q.out - ρ r.out‖ := mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
        _ = ‖ρ q.out - ρ r.out‖ := one_mul _
    dsimp only [f]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hinj : Function.Injective f := by
    intro q r h
    by_contra hne
    have hbad := hsep q r hne
    rw [h, sub_self, norm_zero] at hbad
    exact (not_le_of_gt zero_lt_one) hbad
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.card_image_of_injective _ hinj]
  apply Besicovitch.card_le_of_separated
  · intro c hc
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hc
    dsimp only [f]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hb q.out]
  · intro c hc d hd hcd
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hd
    exact hsep q r (mt (congrArg f) hcd)

theorem OMA.solution : OMA.R_mo_107817_R1_H1_R1.H1 := by
  intro d
  refine ⟨5 ^ (d * d), ?_⟩
  intro G _ _ V _ _ _ hd ρ hinj
  let T : G →* (V →L[ℝ] V) :=
    { toFun := fun g => (ρ g).toContinuousLinearMap
      map_one' := by ext v; simp
      map_mul' := fun x y => by ext v; simp }
  have hT_inj : Function.Injective T := by
    intro x y hxy
    apply hinj
    ext v
    exact congrArg (fun f : V →L[ℝ] V => f v) hxy
  have hT_norm : ∀ g, ‖T g‖ ≤ 1 := by
    intro g
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact ((ρ g).norm_map v).le
  have hdim : Module.finrank ℝ (V →L[ℝ] V) ≤ d * d := by
    have heq : Module.finrank ℝ (V →L[ℝ] V) = Module.finrank ℝ (Module.End ℝ V) :=
      (Module.End.toContinuousLinearMap V).toLinearEquiv.finrank_eq.symm
    rw [heq, Module.finrank_linearMap]
    exact Nat.mul_le_mul hd hd
  have hc := jordan_core T hT_inj (jordan_contract T hT_norm)
    (jordan_loose T hT_norm) (jordan_power T hT_inj)
  obtain ⟨H, _, ha, hH⟩ := jordan_closure T hT_norm hc
  refine ⟨H, (jordan_pack T hT_norm H hH).trans (Nat.pow_le_pow_right (by norm_num) hdim), ?_⟩
  intro a b
  exact ha.is_comm.comm a b
