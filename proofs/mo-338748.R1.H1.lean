import OMAReductions.R_mo_338748_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_338748_R1_H1

open OMA.S_mo_338748

lemma inv_zero (p : ℕ) (hp : p.Prime) : inv p 0 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  simp [inv]

lemma inv_mem_Icc {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i ∈ Finset.Icc 1 (p - 1)) :
    inv p i ∈ Finset.Icc 1 (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.mem_Icc] at hi ⊢
  have hp1 : 1 < p := hp.one_lt
  have hne : (i : ZMod p) ≠ 0 := by
    intro h0
    have h1 := congr_arg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at h1
    omega
  have hinv_ne : (i : ZMod p)⁻¹ ≠ 0 := inv_ne_zero hne
  have hval_ne : inv p i ≠ 0 := by
    unfold inv
    exact (ZMod.val_eq_zero _).not.mpr hinv_ne
  have hval_lt : inv p i < p := ZMod.val_lt _
  omega

lemma inv_inv_of_lt {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i < p) :
    inv p (inv p i) = i := by
  have : Fact p.Prime := ⟨hp⟩
  unfold inv
  rw [ZMod.natCast_zmod_val, inv_inv, ZMod.val_natCast_of_lt hi]

lemma inv_inv_of_mem {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i ∈ Finset.Icc 1 (p - 1)) :
    inv p (inv p i) = i := by
  rw [Finset.mem_Icc] at hi
  have hp1 : 1 < p := hp.one_lt
  exact inv_inv_of_lt hp (by omega)

lemma inv_eq_self_iff {p : ℕ} (hp : p.Prime) (h5 : 5 < p) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 (p - 1)) :
    inv p i = i ↔ i = 1 ∨ i = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.mem_Icc] at hi
  have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    have h : ((p - 1 + 1 : ℕ) : ZMod p) = 0 := by
      have hp0 : p - 1 + 1 = p := by omega
      rw [hp0, ZMod.natCast_self]
    push_cast at h
    linear_combination h
  constructor
  · intro heq
    have hne : (i : ZMod p) ≠ 0 := by
      intro h0
      have h1 := congr_arg ZMod.val h0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at h1
      omega
    have hcast : ((i : ZMod p)⁻¹ : ZMod p) = (i : ZMod p) := by
      have h1 := congr_arg (fun n : ℕ => (n : ZMod p)) heq
      dsimp [inv] at h1
      rw [ZMod.natCast_zmod_val] at h1
      exact h1
    have hsq : ((i : ZMod p) - 1) * ((i : ZMod p) + 1) = 0 := by
      have hmul : (i : ZMod p) * (i : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hne
      rw [hcast] at hmul
      linear_combination hmul
    rcases mul_eq_zero.mp hsq with h1 | h2
    · left
      have hx : (i : ZMod p) = ((1 : ℕ) : ZMod p) := by
        push_cast
        linear_combination h1
      have hv := congr_arg ZMod.val hx
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    · right
      have hx : (i : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
        rw [hpm1]
        linear_combination h2
      have hv := congr_arg ZMod.val hx
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  · rintro (rfl | rfl)
    · unfold inv
      have h1 : ((1 : ℕ) : ZMod p)⁻¹ = ((1 : ℕ) : ZMod p) := by simp
      rw [h1, ZMod.val_natCast_of_lt (by omega)]
    · unfold inv
      have hm1 : (((p - 1 : ℕ) : ZMod p))⁻¹ = ((p - 1 : ℕ) : ZMod p) := by
        rw [hpm1]
        exact inv_eq_of_mul_eq_one_right (by ring)
      rw [hm1, ZMod.val_natCast_of_lt (by omega)]

lemma disp_eq_pair_sum {p : ℕ} (hp : p.Prime) :
    let u := inv p
    let t := Finset.Icc 1 (p - 1)
    (∑ a ∈ t, |(a : ℤ) - u a|) =
      ∑ x ∈ t ×ˢ t,
        ((if x.1 < x.2 ∧ x.2 ≤ u x.1 then (1 : ℤ) else 0) +
         (if x.1 < x.2 ∧ u x.2 ≤ x.1 then (1 : ℤ) else 0)) := by
  intro u t
  have hterm : ∀ a ∈ t, |(a : ℤ) - u a| =
      (∑ b ∈ t, if a < b ∧ b ≤ u a then (1 : ℤ) else 0) +
      (∑ b ∈ t, if b < a ∧ u a ≤ b then (1 : ℤ) else 0) := by
    intro a ha
    have hua : u a ∈ t := inv_mem_Icc hp ha
    rw [Finset.mem_Icc] at ha hua
    rw [Finset.sum_boole, Finset.sum_boole]
    have hf1 : t.filter (fun b => a < b ∧ b ≤ u a) = Finset.Ioc a (u a) := by
      ext b
      simp only [t, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hf2 : t.filter (fun b => b < a ∧ u a ≤ b) = Finset.Ico (u a) a := by
      ext b
      simp only [t, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hf1, hf2, Nat.card_Ioc, Nat.card_Ico]
    rcases le_total a (u a) with h | h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  nth_rw 2 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib]

theorem prove_H1 : OMA.R_mo_338748_R1.H1 := by
  intro p hp h5
  dsimp only
  let u := inv p
  let t := Finset.Icc 1 (p - 1)
  let P := t ×ˢ t
  have hrange : Finset.range p = insert 0 t := by
    ext x
    simp only [t, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not : (0 : ℕ) ∉ t := by simp [t]
  have hu0 : u 0 = 0 := inv_zero p hp
  have hrhs_strip : (∑ i ∈ Finset.range p, |(i : ℤ) - u i|) = ∑ i ∈ t, |(i : ℤ) - u i| := by
    rw [hrange, Finset.sum_insert h0_not]
    simp [hu0]
  have hinv_strip :
      (∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, if i < j ∧ u j < u i then (1 : ℤ) else 0) =
      ∑ x ∈ P, if x.1 < x.2 ∧ u x.2 < u x.1 then (1 : ℤ) else 0 := by
    rw [hrange, Finset.sum_insert h0_not]
    have h0row : (∑ j ∈ insert 0 t, if 0 < j ∧ u j < u 0 then (1 : ℤ) else 0) = 0 := by
      simp [hu0]
    rw [h0row, zero_add, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_insert h0_not]
    simp
  have hcr_sum : (cr p : ℤ) =
      ∑ x ∈ P, if x.1 < x.2 ∧ ((x.2 ≤ u x.1 ∧ u x.1 < u x.2) ∨ (u x.1 < u x.2 ∧ u x.2 < x.1))
        then (1 : ℤ) else 0 := by
    unfold cr
    rw [← Finset.sum_boole]
  let C : ℕ × ℕ → ℤ := fun x =>
    if x.1 < x.2 ∧ ((x.2 ≤ u x.1 ∧ u x.1 < u x.2) ∨ (u x.1 < u x.2 ∧ u x.2 < x.1)) then 1 else 0
  let R₁ : ℕ × ℕ → ℤ := fun x => if x.1 < x.2 ∧ u x.2 < u x.1 ∧ x.2 ≤ u x.1 then 1 else 0
  let R₂ : ℕ × ℕ → ℤ := fun x => if x.1 < x.2 ∧ u x.2 < u x.1 ∧ u x.2 ≤ x.1 then 1 else 0
  have hsplit : (∑ i ∈ t, |(i : ℤ) - u i|) =
      (∑ x ∈ P, C x) + (∑ x ∈ P, R₁ x) + (∑ x ∈ P, R₂ x) := by
    rw [disp_eq_pair_sum hp, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_product] at hx
    have hi : u (u x.1) = x.1 := inv_inv_of_mem hp hx.1
    have hj : u (u x.2) = x.2 := inv_inv_of_mem hp hx.2
    have hneq : x.1 = x.2 ∨ u x.1 ≠ u x.2 := by
      by_cases h : u x.1 = u x.2
      · left; rw [← hi, ← hj, h]
      · right; exact h
    have heq2 : u x.2 ≠ x.1 ∨ u x.1 = x.2 := by
      by_cases h : u x.2 = x.1
      · right; rw [← hj, h]
      · left; exact h
    dsimp only [C, R₁, R₂, u]
    have hi' : inv p (inv p x.1) = x.1 := hi
    have hj' : inv p (inv p x.2) = x.2 := hj
    have hneq' : x.1 = x.2 ∨ inv p x.1 ≠ inv p x.2 := hneq
    have heq2' : inv p x.2 ≠ x.1 ∨ inv p x.1 = x.2 := heq2
    split_ifs <;> omega
  let φ : ℕ × ℕ → ℕ × ℕ := fun x => (u x.2, u x.1)
  have hφ_mem : ∀ x ∈ P, φ x ∈ P := by
    intro x hx
    rw [Finset.mem_product] at hx ⊢
    exact ⟨inv_mem_Icc hp hx.2, inv_mem_Icc hp hx.1⟩
  have hφ_inv : ∀ x ∈ P, φ (φ x) = x := by
    intro x hx
    rw [Finset.mem_product] at hx
    ext <;> dsimp [φ]
    · exact inv_inv_of_mem hp hx.1
    · exact inv_inv_of_mem hp hx.2
  have hR₁_symm : (∑ x ∈ P, R₁ (φ x)) = ∑ x ∈ P, R₁ x :=
    Finset.sum_bij' (fun x _ => φ x) (fun x _ => φ x) hφ_mem hφ_mem hφ_inv hφ_inv (fun _ _ => rfl)
  have hR₂_symm : (∑ x ∈ P, R₂ (φ x)) = ∑ x ∈ P, R₂ x :=
    Finset.sum_bij' (fun x _ => φ x) (fun x _ => φ x) hφ_mem hφ_mem hφ_inv hφ_inv (fun _ _ => rfl)
  have hpair_R : 2 * ((∑ x ∈ P, R₁ x) + (∑ x ∈ P, R₂ x)) =
      2 * (∑ x ∈ P, if x.1 < x.2 ∧ u x.2 < u x.1 then (1 : ℤ) else 0) +
      2 * (∑ x ∈ P, if x.1 < x.2 ∧ u x.1 = x.2 then (1 : ℤ) else 0) := by
    have hdouble : 2 * ((∑ x ∈ P, R₁ x) + (∑ x ∈ P, R₂ x)) =
        ∑ x ∈ P, (R₁ x + R₁ (φ x) + R₂ x + R₂ (φ x)) := by
      simp only [Finset.sum_add_distrib]
      rw [hR₁_symm, hR₂_symm]
      ring
    rw [hdouble, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_product] at hx
    have hi : u (u x.1) = x.1 := inv_inv_of_mem hp hx.1
    have hj : u (u x.2) = x.2 := inv_inv_of_mem hp hx.2
    have heq_iff : u x.2 = x.1 ↔ u x.1 = x.2 := by
      constructor <;> intro h
      · rw [← hj, h]
      · rw [← hi, h]
    dsimp only [R₁, R₂, φ]
    rw [hi, hj]
    split_ifs <;> omega
  have htrans : 2 * (∑ x ∈ P, if x.1 < x.2 ∧ u x.1 = x.2 then (1 : ℤ) else 0) =
      2 * (((p - 3) / 2 : ℕ) : ℤ) := by
    have h1 : (∑ x ∈ P, if x.1 < x.2 ∧ u x.1 = x.2 then (1 : ℤ) else 0) =
        ∑ i ∈ t, if i < u i then (1 : ℤ) else 0 := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro i hi
      have hui : u i ∈ t := inv_mem_Icc hp hi
      have hinner : ∀ j ∈ t, (if i < j ∧ u i = j then (1 : ℤ) else 0) =
          if j = u i then (if i < u i then (1 : ℤ) else 0) else 0 := by
        intro j _
        split_ifs <;> omega
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' t (u i)]
      simp [hui]
    have hsymm_t : (∑ i ∈ t, if u i < i then (1 : ℤ) else 0) =
        ∑ i ∈ t, if i < u i then (1 : ℤ) else 0 := by
      refine Finset.sum_bij' (fun i _ => u i) (fun i _ => u i)
        (fun i hi => inv_mem_Icc hp hi) (fun i hi => inv_mem_Icc hp hi)
        (fun i hi => inv_inv_of_mem hp hi) (fun i hi => inv_inv_of_mem hp hi) ?_
      intro i hi
      simp only [u, inv_inv_of_mem hp hi]
    have h2 : 2 * (∑ i ∈ t, if i < u i then (1 : ℤ) else 0) =
        ∑ i ∈ t, (1 - (if i = 1 then (1 : ℤ) else 0) - (if i = p - 1 then (1 : ℤ) else 0)) := by
      have htwo : 2 * (∑ i ∈ t, if i < u i then (1 : ℤ) else 0) =
          ∑ i ∈ t, ((if i < u i then (1 : ℤ) else 0) + (if u i < i then (1 : ℤ) else 0)) := by
        rw [Finset.sum_add_distrib, hsymm_t]
        ring
      rw [htwo]
      apply Finset.sum_congr rfl
      intro i hi
      have hfix : u i = i ↔ i = 1 ∨ i = p - 1 := inv_eq_self_iff hp h5 hi
      split_ifs <;> omega
    have h1_mem : 1 ∈ t := by simp [t]; omega
    have hpm1_mem : p - 1 ∈ t := by simp [t]; omega
    have hcard : t.card = p - 1 := by
      dsimp [t]
      rw [Nat.card_Icc]
      omega
    have h3 : (∑ i ∈ t, (1 - (if i = 1 then (1 : ℤ) else 0) -
        (if i = p - 1 then (1 : ℤ) else 0))) = ((p - 1 : ℕ) : ℤ) - 1 - 1 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.sum_ite_eq', h1_mem, hpm1_mem, ↓reduceIte, hcard]
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    rw [h1, h2, h3]
    omega
  rw [hrhs_strip, hinv_strip, hcr_sum]
  change (∑ x ∈ P, C x) + (∑ x ∈ P, if x.1 < x.2 ∧ u x.2 < u x.1 then (1 : ℤ) else 0) +
      (((p - 3) / 2 : ℕ) : ℤ) = ∑ i ∈ t, |(i : ℤ) - u i|
  linarith

end OMA.P_mo_338748_R1_H1

theorem OMA.solution : OMA.R_mo_338748_R1.H1 :=
  OMA.P_mo_338748_R1_H1.prove_H1
