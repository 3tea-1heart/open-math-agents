import OMAReductions.R_mo_338748_R1

-- Credit: @ordinarybob

namespace OMA.P_mo_338748_R1_H2

open Finset OMA.S_mo_338748

private lemma zmod_val_eq_emod (p : ℕ) [Fact p.Prime] (z : ℤ) :
    ((z : ZMod p).val : ℤ) = z % (p : ℤ) := by
  have hp : 0 < (p : ℤ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hnn : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z hp.ne'
  have hlt : z % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos z hp
  let n : ℕ := (z % (p : ℤ)).toNat
  have hn_cast : (n : ℤ) = z % (p : ℤ) := Int.toNat_of_nonneg hnn
  have hn_lt : n < p := by omega
  have hz_eq : (z : ZMod p) = (n : ZMod p) := by
    have hdvd : (p : ℤ) ∣ z - (n : ℤ) := by
      rw [hn_cast, Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
    obtain ⟨k, hk⟩ := hdvd
    have hdiv : z = (n : ℤ) + (p : ℤ) * k := by linarith
    have hcast := congrArg (fun a : ℤ => (a : ZMod p)) hdiv
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero] at hcast
    exact hcast
  rw [hz_eq, ZMod.val_natCast_of_lt hn_lt, hn_cast]

private lemma d_eq_zmod_val (p : ℕ) [Fact p.Prime] {i j : ℕ} (hi : i < p) (hj : j < p) :
    (i : ℤ) - j + (if i < j then (p : ℤ) else 0) =
      (((i : ZMod p) - (j : ZMod p)).val : ℤ) := by
  have hcast : ((i : ZMod p) - (j : ZMod p)) = (((i : ℤ) - (j : ℤ) : ℤ) : ZMod p) := by
    simp
  rw [hcast, zmod_val_eq_emod]
  split_ifs with hij
  · have h1 : ((i : ℤ) - (j : ℤ)) % (p : ℤ) = ((i : ℤ) - (j : ℤ) + (p : ℤ)) % (p : ℤ) := by
      rw [Int.add_emod_right]
    rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    ring

private lemma sum_range_eq_zmod (p : ℕ) [Fact p.Prime] (f : ZMod p → ℤ) :
    (∑ i ∈ range p, f (i : ZMod p)) = ∑ i : ZMod p, f i := by
  refine Finset.sum_bij' (fun i _ => (i : ZMod p)) (fun z _ => z.val) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro z _; exact mem_range.mpr (ZMod.val_lt z)
  · intro i hi; exact ZMod.val_natCast_of_lt (mem_range.mp hi)
  · intro z _; exact ZMod.natCast_zmod_val z
  · intro _ _; rfl

private lemma sum_Ico_eq_zmod_erase (p : ℕ) [Fact p.Prime] (f : ZMod p → ℤ) :
    (∑ t ∈ Ico 1 p, f (t : ZMod p)) = ∑ t ∈ (univ : Finset (ZMod p)).erase 0, f t := by
  refine Finset.sum_bij' (fun t _ => (t : ZMod p)) (fun z _ => z.val) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_Ico] at ht
    rw [mem_erase]
    refine ⟨?_, mem_univ _⟩
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt ht.2, ZMod.val_zero] at hv
    omega
  · intro z hz
    rw [mem_erase] at hz
    rw [mem_Ico]
    have hpos : 0 < z.val := Nat.pos_of_ne_zero fun hv => hz.1 ((ZMod.val_eq_zero z).mp hv)
    exact ⟨hpos, ZMod.val_lt z⟩
  · intro t ht
    exact ZMod.val_natCast_of_lt (mem_Ico.mp ht).2
  · intro z _
    exact ZMod.natCast_zmod_val z
  · intro _ _
    rfl

private lemma zmod_identity (p : ℕ) [Fact p.Prime] :
    (∑ i : ZMod p, ∑ j : ZMod p,
        ((i - j).val : ℤ) * ((j⁻¹ - i⁻¹).val : ℤ)) =
      2 * (∑ x : ZMod p, (x.val : ℤ) * ((-x⁻¹).val : ℤ)) +
        ∑ t ∈ (univ : Finset (ZMod p)).erase 0,
          ∑ x : ZMod p, (x.val : ℤ) * (((t + t⁻¹ - 2) * x⁻¹).val : ℤ) := by
  let g : ZMod p → ZMod p → ℤ := fun i j => ((i - j).val : ℤ) * ((j⁻¹ - i⁻¹).val : ℤ)
  have hL_split :
      (∑ i : ZMod p, ∑ j : ZMod p, g i j) =
        (∑ j : ZMod p, g 0 j) +
        (∑ i ∈ (univ : Finset (ZMod p)).erase 0, g i 0) +
        (∑ i ∈ (univ : Finset (ZMod p)).erase 0,
          ∑ j ∈ (univ : Finset (ZMod p)).erase 0, g i j) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    have hinner :
        (∑ i ∈ (univ : Finset (ZMod p)).erase 0, ∑ j : ZMod p, g i j) =
          (∑ i ∈ (univ : Finset (ZMod p)).erase 0, g i 0) +
          (∑ i ∈ (univ : Finset (ZMod p)).erase 0,
            ∑ j ∈ (univ : Finset (ZMod p)).erase 0, g i j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    rw [hinner, add_assoc]
  have haxis1 : (∑ j : ZMod p, g 0 j) = ∑ x : ZMod p, (x.val : ℤ) * ((-x⁻¹).val : ℤ) := by
    refine Finset.sum_bij' (fun j _ => -j) (fun x _ => -x)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun j _ => neg_neg j) (fun x _ => neg_neg x) ?_
    intro j _
    simp only [g, zero_sub, inv_zero, sub_zero, inv_neg, neg_neg]
  have haxis2 :
      (∑ i ∈ (univ : Finset (ZMod p)).erase 0, g i 0) =
        ∑ x : ZMod p, (x.val : ℤ) * ((-x⁻¹).val : ℤ) := by
    rw [← Finset.add_sum_erase (univ : Finset (ZMod p))
      (fun x => (x.val : ℤ) * ((-x⁻¹).val : ℤ)) (mem_univ (0 : ZMod p))]
    simp only [ZMod.val_zero, Int.ofNat_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g, sub_zero, inv_zero, zero_sub]
  have hdiag :
      (∑ i ∈ (univ : Finset (ZMod p)).erase 0,
        ∑ j ∈ (univ : Finset (ZMod p)).erase 0, g i j) =
      ∑ ij ∈ ((univ : Finset (ZMod p)).erase 0 ×ˢ (univ : Finset (ZMod p)).erase 0).filter
          (fun ij => ij.1 ≠ ij.2), g ij.1 ij.2 := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset (filter_subset _ _) fun ij hij hnot => ?_
    have heq : ij.1 = ij.2 := by
      by_contra hne
      exact hnot (mem_filter.mpr ⟨hij, hne⟩)
    simp [g, heq]
  have hR_trim :
      (∑ t ∈ (univ : Finset (ZMod p)).erase 0,
        ∑ x : ZMod p, (x.val : ℤ) * (((t + t⁻¹ - 2) * x⁻¹).val : ℤ)) =
      ∑ tx ∈ (((univ : Finset (ZMod p)).erase 0).erase 1) ×ˢ ((univ : Finset (ZMod p)).erase 0),
        (tx.2.val : ℤ) * (((tx.1 + tx.1⁻¹ - 2) * tx.2⁻¹).val : ℤ) := by
    have h1 : (1 : ZMod p) ∈ (univ : Finset (ZMod p)).erase 0 :=
      mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h1]
    have ht1 : (∑ x : ZMod p, (x.val : ℤ) * (((1 + (1 : ZMod p)⁻¹ - 2) * x⁻¹).val : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have h0 : (1 : ZMod p) + (1 : ZMod p)⁻¹ - 2 = 0 := by
        rw [inv_one]
        ring
      rw [h0, zero_mul, ZMod.val_zero, Int.ofNat_zero, mul_zero]
    rw [ht1, zero_add, Finset.sum_product]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.add_sum_erase (univ : Finset (ZMod p)) _ (mem_univ (0 : ZMod p))]
    simp only [ZMod.val_zero, Int.ofNat_zero, zero_mul, zero_add]
  have hbij :
      (∑ ij ∈ ((univ : Finset (ZMod p)).erase 0 ×ˢ (univ : Finset (ZMod p)).erase 0).filter
          (fun ij => ij.1 ≠ ij.2), g ij.1 ij.2) =
      ∑ tx ∈ (((univ : Finset (ZMod p)).erase 0).erase 1) ×ˢ ((univ : Finset (ZMod p)).erase 0),
        (tx.2.val : ℤ) * (((tx.1 + tx.1⁻¹ - 2) * tx.2⁻¹).val : ℤ) := by
    refine Finset.sum_bij'
      (fun ij _ => (ij.1 * ij.2⁻¹, ij.1 - ij.2))
      (fun tx _ => (tx.1 * tx.2 * (tx.1 - 1)⁻¹, tx.2 * (tx.1 - 1)⁻¹)) ?_ ?_ ?_ ?_ ?_
    · intro ij hij
      simp only [mem_filter, mem_product, mem_erase, mem_univ, and_true] at hij ⊢
      obtain ⟨⟨hi, hj⟩, hne⟩ := hij
      refine ⟨⟨?_, mul_ne_zero hi (inv_ne_zero hj)⟩, sub_ne_zero.mpr hne⟩
      intro h1
      apply hne
      calc ij.1 = ij.1 * ij.2⁻¹ * ij.2 := by rw [mul_assoc, inv_mul_cancel₀ hj, mul_one]
        _ = 1 * ij.2 := by rw [h1]
        _ = ij.2 := one_mul _
    · intro tx htx
      simp only [mem_filter, mem_product, mem_erase, mem_univ, and_true] at htx ⊢
      obtain ⟨⟨ht1, ht0⟩, hx0⟩ := htx
      have ht1' : tx.1 - 1 ≠ 0 := sub_ne_zero.mpr ht1
      refine ⟨⟨mul_ne_zero (mul_ne_zero ht0 hx0) (inv_ne_zero ht1'),
        mul_ne_zero hx0 (inv_ne_zero ht1')⟩, ?_⟩
      intro heq
      have hsub : tx.1 * tx.2 * (tx.1 - 1)⁻¹ - tx.2 * (tx.1 - 1)⁻¹ = 0 := sub_eq_zero.mpr heq
      have hsimp : tx.1 * tx.2 * (tx.1 - 1)⁻¹ - tx.2 * (tx.1 - 1)⁻¹ = tx.2 := by
        field_simp [ht1']
      exact hx0 (hsimp ▸ hsub)
    · intro ij hij
      simp only [mem_filter, mem_product, mem_erase, mem_univ, and_true] at hij
      obtain ⟨⟨hi, hj⟩, hne⟩ := hij
      have hsub : ij.1 - ij.2 ≠ 0 := sub_ne_zero.mpr hne
      have ht1 : ij.1 * ij.2⁻¹ - 1 ≠ 0 := by
        intro h
        apply hsub
        have : ij.1 * ij.2⁻¹ = 1 := sub_eq_zero.mp h
        calc ij.1 - ij.2 = (ij.1 * ij.2⁻¹ - 1) * ij.2 := by field_simp [hj]
          _ = 0 := by rw [h, zero_mul]
      ext
      · dsimp only
        field_simp [hj, hsub, ht1]
      · dsimp only
        field_simp [hj, hsub, ht1]
    · intro tx htx
      simp only [mem_product, mem_erase, mem_univ, and_true] at htx
      obtain ⟨⟨ht1, ht0⟩, hx0⟩ := htx
      have ht1' : tx.1 - 1 ≠ 0 := sub_ne_zero.mpr ht1
      ext
      · dsimp only
        field_simp [ht1', hx0]
      · dsimp only
        field_simp [ht1']
    · intro ij hij
      simp only [mem_filter, mem_product, mem_erase, mem_univ, and_true] at hij
      obtain ⟨⟨hi, hj⟩, hne⟩ := hij
      have hsub : ij.1 - ij.2 ≠ 0 := sub_ne_zero.mpr hne
      dsimp only [g]
      congr 2
      have hval : ij.2⁻¹ - ij.1⁻¹ = (ij.1 * ij.2⁻¹ + (ij.1 * ij.2⁻¹)⁻¹ - 2) * (ij.1 - ij.2)⁻¹ := by
        field_simp [hi, hj, hsub]
        ring
      rw [hval]
  rw [hL_split, haxis1, haxis2, hdiag, hbij, ← hR_trim]
  ring

private lemma main_proof : OMA.R_mo_338748_R1.H2 := by
  intro p hp _
  let _ : Fact p.Prime := ⟨hp⟩
  dsimp only
  have hinv_lt : ∀ x : ℕ, inv p x < p := fun x => ZMod.val_lt _
  have hL :
      (∑ i ∈ range p, ∑ j ∈ range p,
        ((i : ℤ) - j + if i < j then (p : ℤ) else 0) *
          ((inv p j : ℤ) - inv p i + if inv p j < inv p i then (p : ℤ) else 0)) =
      ∑ i : ZMod p, ∑ j : ZMod p, ((i - j).val : ℤ) * ((j⁻¹ - i⁻¹).val : ℤ) := by
    have h1 :
        (∑ i ∈ range p, ∑ j ∈ range p,
          ((i : ℤ) - j + if i < j then (p : ℤ) else 0) *
            ((inv p j : ℤ) - inv p i + if inv p j < inv p i then (p : ℤ) else 0)) =
        ∑ i ∈ range p, ∑ j ∈ range p,
          (((i : ZMod p) - (j : ZMod p)).val : ℤ) *
            ((((j : ZMod p)⁻¹ - (i : ZMod p)⁻¹)).val : ℤ) := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      rw [d_eq_zmod_val p (mem_range.mp hi) (mem_range.mp hj),
        d_eq_zmod_val p (hinv_lt j) (hinv_lt i)]
      simp only [inv, ZMod.natCast_zmod_val]
    have h2 :
        (∑ i ∈ range p, ∑ j ∈ range p,
          (((i : ZMod p) - (j : ZMod p)).val : ℤ) *
            ((((j : ZMod p)⁻¹ - (i : ZMod p)⁻¹)).val : ℤ)) =
        ∑ i ∈ range p, ∑ j : ZMod p,
          (((i : ZMod p) - j).val : ℤ) * ((j⁻¹ - (i : ZMod p)⁻¹).val : ℤ) := by
      refine Finset.sum_congr rfl fun i _ =>
        sum_range_eq_zmod p (fun j => (((i : ZMod p) - j).val : ℤ) * ((j⁻¹ - (i : ZMod p)⁻¹).val : ℤ))
    rw [h1, h2]
    exact sum_range_eq_zmod p (fun i => ∑ j : ZMod p, ((i - j).val : ℤ) * ((j⁻¹ - i⁻¹).val : ℤ))
  have hD (a : ℤ) :
      (∑ x ∈ range p, (x : ℤ) * (a * (inv p x : ℤ) % (p : ℤ))) =
        ∑ x : ZMod p, (x.val : ℤ) * (((a : ZMod p) * x⁻¹).val : ℤ) := by
    have h1 :
        (∑ x ∈ range p, (x : ℤ) * (a * (inv p x : ℤ) % (p : ℤ))) =
        ∑ x ∈ range p, (((x : ZMod p).val : ℤ) * (((a : ZMod p) * (x : ZMod p)⁻¹).val : ℤ)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [ZMod.val_natCast_of_lt (mem_range.mp hx), ← zmod_val_eq_emod p (a * (inv p x : ℤ))]
      simp only [inv, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [h1]
    exact sum_range_eq_zmod p (fun x => (x.val : ℤ) * (((a : ZMod p) * x⁻¹).val : ℤ))
  have hR1 :
      (∑ x ∈ range p, (x : ℤ) * (-1 * (inv p x : ℤ) % (p : ℤ))) =
        ∑ x : ZMod p, (x.val : ℤ) * ((-x⁻¹).val : ℤ) := by
    rw [hD (-1)]
    refine Finset.sum_congr rfl fun x _ => by simp
  have hR2 :
      (∑ t ∈ Ico 1 p, ∑ x ∈ range p,
          (x : ℤ) * (((t : ℤ) + (inv p t : ℤ) - 2) * (inv p x : ℤ) % (p : ℤ))) =
        ∑ t ∈ (univ : Finset (ZMod p)).erase 0,
          ∑ x : ZMod p, (x.val : ℤ) * (((t + t⁻¹ - 2) * x⁻¹).val : ℤ) := by
    have h1 :
        (∑ t ∈ Ico 1 p, ∑ x ∈ range p,
          (x : ℤ) * (((t : ℤ) + (inv p t : ℤ) - 2) * (inv p x : ℤ) % (p : ℤ))) =
        ∑ t ∈ Ico 1 p, ∑ x : ZMod p,
          (x.val : ℤ) * ((((t : ZMod p) + (t : ZMod p)⁻¹ - 2) * x⁻¹).val : ℤ) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hD ((t : ℤ) + (inv p t : ℤ) - 2)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [inv, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_ofNat,
        ZMod.natCast_zmod_val]
    rw [h1]
    exact sum_Ico_eq_zmod_erase p
      (fun t => ∑ x : ZMod p, (x.val : ℤ) * (((t + t⁻¹ - 2) * x⁻¹).val : ℤ))
  rw [hL, hR1, hR2]
  exact zmod_identity p

end OMA.P_mo_338748_R1_H2

theorem OMA.solution : OMA.R_mo_338748_R1.H2 :=
  OMA.P_mo_338748_R1_H2.main_proof
