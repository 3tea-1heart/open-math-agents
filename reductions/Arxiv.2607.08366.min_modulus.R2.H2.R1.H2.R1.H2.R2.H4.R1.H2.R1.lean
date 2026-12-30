import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1
import Mathlib

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H2_R1

open Finset

private abbrev V462 := ZMod 462
private abbrev V154 := ZMod 154

private def mul3Map (u : V154) : V462 := ((3 * u.val : ℕ) : V462)

private lemma mul3Map_val (u : V154) : (mul3Map u).val = 3 * u.val := by
  simp only [mul3Map]
  have hu : u.val < 154 := u.val_lt
  exact ZMod.val_natCast_of_lt (by omega)

private lemma mul3Map_injective : Function.Injective mul3Map := by
  intro u v h
  have hv := congrArg ZMod.val h
  rw [mul3Map_val, mul3Map_val] at hv
  exact ZMod.val_injective 154 (by omega)

private lemma mul3Map_add (u v : V154) : mul3Map (u + v) = mul3Map u + mul3Map v := by
  apply ZMod.val_injective 462
  rw [mul3Map_val, ZMod.val_add, ZMod.val_add, mul3Map_val, mul3Map_val]
  have hu : u.val < 154 := u.val_lt
  have hv : v.val < 154 := v.val_lt
  omega

private lemma mul3Map_zero : mul3Map 0 = 0 := by
  apply ZMod.val_injective 462; rw [mul3Map_val]; simp

private def mul3Hom : V154 →+ V462 where
  toFun := mul3Map
  map_zero' := mul3Map_zero
  map_add' := mul3Map_add

private def div3Map (x : V462) : V154 := ((x.val / 3 : ℕ) : V154)

private lemma div3Map_val (x : V462) : (div3Map x).val = x.val / 3 := by
  simp only [div3Map]
  have hx : x.val < 462 := x.val_lt
  exact ZMod.val_natCast_of_lt (by omega)

private lemma mul3_div3 {x : V462} (hx : x.val % 3 = 0) : mul3Map (div3Map x) = x := by
  apply ZMod.val_injective 462
  rw [mul3Map_val, div3Map_val]; omega

private lemma noCollision154_mul {U : Finset V154}
    (hnc : ∀ a ∈ U, ∀ S T : Finset V154,
      S ⊆ U.erase a → T ⊆ U.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a))
    (u : V154ˣ) :
    ∀ a ∈ U.image (fun x => (u : V154) * x), ∀ S T : Finset V154,
      S ⊆ (U.image (fun x => (u : V154) * x)).erase a →
      T ⊆ (U.image (fun x => (u : V154) * x)).erase a → S ≠ T →
      (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a) := by
  let f : V154 → V154 := fun x => (u : V154) * x
  have hfinj : Function.Injective f := by
    intro x y hxy
    have h1 := congrArg (fun z : V154 => (↑u⁻¹ : V154) * z) hxy
    dsimp only [f] at h1
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using h1
  intro a' ha' S' T' hS' hT' hne heq
  obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
  have herase : (U.image f).erase (f a) = (U.erase a).image f := by
    ext z; simp only [mem_erase, mem_image]
    constructor
    · rintro ⟨hzne, ⟨x, hx, rfl⟩⟩; exact ⟨x, ⟨fun h => hzne (by rw [h]), hx⟩, rfl⟩
    · rintro ⟨x, ⟨hxne, hx⟩, rfl⟩; exact ⟨fun h => hxne (hfinj h), ⟨x, hx, rfl⟩⟩
  rw [herase] at hS' hT'
  let S := (U.erase a).filter (fun x => f x ∈ S')
  let T := (U.erase a).filter (fun x => f x ∈ T')
  have hSf : S.image f = S' := by
    ext z; simp only [S, mem_image, mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
    · intro hz; obtain ⟨x, hx, rfl⟩ := mem_image.mp (hS' hz); exact ⟨x, ⟨hx, hz⟩, rfl⟩
  have hTf : T.image f = T' := by
    ext z; simp only [T, mem_image, mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
    · intro hz; obtain ⟨x, hx, rfl⟩ := mem_image.mp (hT' hz); exact ⟨x, ⟨hx, hz⟩, rfl⟩
  have hSTne : S ≠ T := fun h => hne (by rw [← hSf, ← hTf, h])
  have hsum : ∀ X : Finset V154, (∑ y ∈ X.image f, (y - f a)) = (u : V154) * ∑ x ∈ X, (x - a) := by
    intro X
    rw [sum_image (fun _ _ _ _ h => hfinj h), mul_sum]
    refine sum_congr rfl fun x _ => ?_
    dsimp only [f]; ring
  rw [← hSf, ← hTf, hsum S, hsum T] at heq
  have hsum_eq : (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a) := by
    have h1 := congrArg (fun z : V154 => (↑u⁻¹ : V154) * z) heq
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using h1
  exact hnc a ha S T (filter_subset _ _) (filter_subset _ _) hSTne hsum_eq

private lemma exists_norm_unit_7 : ∀ b0 : Fin 77, b0.val % 7 = 0 → b0.val % 11 ≠ 0 →
    ∃ y0 ∈ ({0, 7, 14, 21, 28, 35, 42, 56, 63, 70} : Finset ℕ),
      Nat.Coprime (2 * y0 + 1) 154 ∧ ((2 * y0 + 1) * b0.val) % 77 = 7 := by
  decide +kernel

private lemma exists_norm_unit_11 : ∀ b0 : Fin 77, b0.val % 7 ≠ 0 → b0.val % 11 = 0 →
    ∃ y0 ∈ ({0, 11, 22, 33, 44, 55} : Finset ℕ),
      Nat.Coprime (2 * y0 + 1) 154 ∧ ((2 * y0 + 1) * b0.val) % 77 = 11 := by
  decide +kernel

private lemma odd_non3_gcd_ge3 (n : Fin 462) (h2 : n.val % 2 = 1) (h3 : n.val % 3 ≠ 0)
    (hg : 3 ≤ n.val.gcd 462) : n.val % 7 = 0 ∨ n.val % 11 = 0 := by
  revert n h2 h3 hg; decide +kernel

def H1 : Prop :=
  ∀ U : Finset (ZMod 154),
    U.card = 8 →
    (∀ a ∈ U, ∀ S T : Finset (ZMod 154),
      S ⊆ U.erase a → T ⊆ U.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    (U.filter (fun x => x.val % 2 = 0)).card ≤ 3 → False

def H2 : Prop :=
  ∀ U : Finset (ZMod 154), ∀ b0 : ℕ,
    U.card = 8 → (0 : ZMod 154) ∈ U →
    (∀ a ∈ U, ∀ S T : Finset (ZMod 154),
      S ⊆ U.erase a → T ⊆ U.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    (U.filter (fun x => x.val % 2 = 0)).card = 4 →
    (b0 = 0 ∨ b0 = 7) →
    (∀ u ∈ U, u.val % 2 = 0 →
      ((b0 + 462 - (3 * u.val) % 77) % 7 = 0 ∨ (b0 + 462 - (3 * u.val) % 77) % 11 = 0)) →
    (∃ y0 ∈ (if b0 = 0 then ({0} : Finset ℕ) else {0, 7, 14, 21, 28, 35, 42, 56, 63, 70}),
      ((2 * y0 + 1 : ℕ) : ZMod 154) ∈ U) →
    False

def H3 : Prop :=
  ∀ U : Finset (ZMod 154),
    U.card = 8 → (0 : ZMod 154) ∈ U →
    (∀ a ∈ U, ∀ S T : Finset (ZMod 154),
      S ⊆ U.erase a → T ⊆ U.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    (U.filter (fun x => x.val % 2 = 0)).card = 4 →
    (∀ u ∈ U, u.val % 2 = 0 →
      ((11 + 462 - (3 * u.val) % 77) % 7 = 0 ∨ (11 + 462 - (3 * u.val) % 77) % 11 = 0)) →
    (∃ y0 ∈ ({0, 11, 22, 33, 44, 55} : Finset ℕ),
      ((2 * y0 + 1 : ℕ) : ZMod 154) ∈ U) →
    False

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1.H2 := by
  intro h₁ h₂ h₃ B hcard hzero _hgen _hunit hnc462 heven h3B hcross houts1 b hbB hbo3 hbo2
  have hb_ne0 : b ≠ 0 := fun h => by subst h; simp at hbo3
  have hfilt_eq : B.filter (fun x => x.val % 3 ≠ 0) = {b} := by
    obtain ⟨c, hc⟩ := card_eq_one.mp houts1
    have hbm : b ∈ B.filter (fun x => x.val % 3 ≠ 0) := mem_filter.mpr ⟨hbB, hbo3⟩
    rw [hc, mem_singleton] at hbm
    subst hbm; exact hc
  let A0 := B.erase b
  have hA0_card : A0.card = 8 := by rw [card_erase_of_mem hbB, hcard]
  have hA0_mod3 : ∀ x ∈ A0, x.val % 3 = 0 := by
    intro x hx
    by_contra hne
    have hm : x ∈ B.filter (fun z => z.val % 3 ≠ 0) := mem_filter.mpr ⟨erase_subset _ _ hx, hne⟩
    rw [hfilt_eq, mem_singleton] at hm
    exact (mem_erase.mp hx).1 hm
  have h0A0 : (0 : V462) ∈ A0 := mem_erase.mpr ⟨hb_ne0.symm, hzero⟩
  have h3A0 : (3 : V462) ∈ A0 := by
    refine mem_erase.mpr ⟨fun h => ?_, h3B⟩
    subst h; exact hbo3 (by decide)
  let U := A0.image div3Map
  have hdiv3_inj : Set.InjOn div3Map A0 := by
    intro x hx y hy hxy
    rw [← mul3_div3 (hA0_mod3 x hx), ← mul3_div3 (hA0_mod3 y hy), hxy]
  have hUcard : U.card = 8 := by rw [card_image_of_injOn hdiv3_inj, hA0_card]
  have h0U : (0 : V154) ∈ U := mem_image.mpr ⟨0, h0A0, by simp [div3Map]⟩
  have h1U : (1 : V154) ∈ U := mem_image.mpr ⟨3, h3A0, by decide⟩
  have hnc154 : ∀ a ∈ U, ∀ S T : Finset V154,
      S ⊆ U.erase a → T ⊆ U.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a) := by
    intro a' ha' S' T' hS' hT' hne heq
    obtain ⟨a, haA0, rfl⟩ := mem_image.mp ha'
    have hA0sub : A0 ⊆ B := erase_subset _ _
    have hUsub_mul3 : ∀ u ∈ U, mul3Map u ∈ A0 := by
      intro u hu; obtain ⟨x, hx, rfl⟩ := mem_image.mp hu; rwa [mul3_div3 (hA0_mod3 x hx)]
    let S := S'.image mul3Map
    let T := T'.image mul3Map
    have hSne : S ≠ T := fun h => hne (by
      ext z; constructor <;> intro hz
      · have hm : mul3Map z ∈ T := h ▸ mem_image_of_mem _ hz
        obtain ⟨w, hw, hzw⟩ := mem_image.mp hm; rwa [mul3Map_injective hzw] at hw
      · have hm : mul3Map z ∈ S := h.symm ▸ mem_image_of_mem _ hz
        obtain ⟨w, hw, hzw⟩ := mem_image.mp hm; rwa [mul3Map_injective hzw] at hw)
    have hSsub : S ⊆ B.erase a := by
      intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      obtain ⟨hune, huU⟩ := mem_erase.mp (hS' hu)
      refine mem_erase.mpr ⟨fun h => hune ?_, hA0sub (hUsub_mul3 u huU)⟩
      rw [← mul3_div3 (hA0_mod3 a haA0)] at h; exact mul3Map_injective h
    have hTsub : T ⊆ B.erase a := by
      intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      obtain ⟨hune, huU⟩ := mem_erase.mp (hT' hu)
      refine mem_erase.mpr ⟨fun h => hune ?_, hA0sub (hUsub_mul3 u huU)⟩
      rw [← mul3_div3 (hA0_mod3 a haA0)] at h; exact mul3Map_injective h
    have hsum : ∀ X : Finset V154,
        (∑ x ∈ X.image mul3Map, (x - a)) = mul3Map (∑ u ∈ X, (u - div3Map a)) := by
      intro X
      rw [sum_image (fun _ _ _ _ h => mul3Map_injective h)]
      have ha_eq : mul3Map (div3Map a) = a := mul3_div3 (hA0_mod3 a haA0)
      change (∑ u ∈ X, (mul3Hom u - a)) = mul3Hom (∑ u ∈ X, (u - div3Map a))
      rw [map_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [map_sub]; exact congrArg (mul3Hom u - ·) ha_eq.symm
    exact hnc462 a (hA0sub haA0) S T hSsub hTsub hSne (by rw [hsum S', hsum T', heq])
  have hE_le4 : (U.filter (fun u => u.val % 2 = 0)).card ≤ 4 := by
    have hE_img : (U.filter (fun u => u.val % 2 = 0)).image mul3Map ⊆ B.filter (fun x => x.val % 2 = 0) := by
      intro x hx
      obtain ⟨u, huE, rfl⟩ := mem_image.mp hx
      obtain ⟨huU, hue⟩ := mem_filter.mp huE
      obtain ⟨y, hyA0, rfl⟩ := mem_image.mp huU
      rw [mul3_div3 (hA0_mod3 y hyA0)]
      refine mem_filter.mpr ⟨erase_subset _ _ hyA0, ?_⟩
      rw [div3Map_val] at hue; have := hA0_mod3 y hyA0; omega
    calc (U.filter (fun u => u.val % 2 = 0)).card
        = ((U.filter (fun u => u.val % 2 = 0)).image mul3Map).card :=
          (card_image_of_injective _ mul3Map_injective).symm
      _ ≤ (B.filter (fun x => x.val % 2 = 0)).card := card_le_card hE_img
      _ ≤ 4 := heven
  by_cases hEle3 : (U.filter (fun u => u.val % 2 = 0)).card ≤ 3
  · exact h₁ U hUcard hnc154 hEle3
  have hEeq4 : (U.filter (fun u => u.val % 2 = 0)).card = 4 := by omega
  have heven_div : ∀ u ∈ U, u.val % 2 = 0 →
      (b.val % 77 + 462 - (3 * u.val) % 77) % 7 = 0 ∨
      (b.val % 77 + 462 - (3 * u.val) % 77) % 11 = 0 := by
    intro u hu hue
    obtain ⟨x, hxA0, rfl⟩ := mem_image.mp hu
    have hx3 := hA0_mod3 x hxA0
    have hxe : x.val % 2 = 0 := by rw [div3Map_val] at hue; omega
    have hgc : 3 ≤ (b - x).val.gcd 462 := hcross x (erase_subset _ _ hxA0) hxe b hbB hbo2
    have hsub_val : (b - x).val = (b.val + 462 - x.val) % 462 := by
      have h1 : b - x = ((b.val + (462 - x.val) : ℕ) : V462) := by
        rw [Nat.cast_add, Nat.cast_sub (le_of_lt x.val_lt), ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, ZMod.natCast_self]; ring
      rw [h1, ZMod.val_natCast]; congr 1; have := x.val_lt; omega
    have hsub2 : (b - x).val % 2 = 1 := by rw [hsub_val]; have := b.val_lt; have := x.val_lt; omega
    have hsub3 : (b - x).val % 3 ≠ 0 := by rw [hsub_val]; have := b.val_lt; have := x.val_lt; omega
    have h711 := odd_non3_gcd_ge3 ⟨(b - x).val, (b - x).val_lt⟩ hsub2 hsub3 hgc
    dsimp only at h711
    have h3u : 3 * (div3Map x).val = x.val := by rw [div3Map_val]; omega
    rw [h3u]
    rcases h711 with h7 | h11
    · left; rw [hsub_val] at h7; have := x.val_lt; omega
    · right; rw [hsub_val] at h11; have := x.val_lt; omega
  have hb0_div : (b.val % 77) % 7 = 0 ∨ (b.val % 77) % 11 = 0 := by
    have h0d := heven_div 0 h0U (by simp)
    simp only [ZMod.val_zero, mul_zero, Nat.zero_mod, Nat.sub_zero] at h0d
    rcases h0d with h7 | h11 <;> [left; right] <;> omega
  have hscale_even : ∀ (u : V154ˣ),
      ((U.image (fun x => (u : V154) * x)).filter (fun x => x.val % 2 = 0)).card = 4 := by
    intro u
    have hu_odd : (u : V154).val % 2 = 1 := by
      have hcop := (ZMod.isUnit_iff_coprime (u : V154).val 154).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
      by_contra he
      have hd : 2 ∣ Nat.gcd (u : V154).val 154 :=
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (by decide)
      rw [hcop] at hd; exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)
    have hfinj : Function.Injective (fun x : V154 => (u : V154) * x) := by
      intro x y hxy
      have h1 := congrArg (fun z : V154 => (↑u⁻¹ : V154) * z) hxy
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using h1
    have hfe : (U.image (fun x => (u : V154) * x)).filter (fun x => x.val % 2 = 0) =
        (U.filter (fun x => x.val % 2 = 0)).image (fun x => (u : V154) * x) := by
      ext z; simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hze⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 154), Nat.mul_mod, hu_odd,
          one_mul, Nat.mod_mod] at hze
        exact hze
      · rintro ⟨x, ⟨hx, hxe⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 154), Nat.mul_mod, hxe, mul_zero]; rfl
    rw [hfe, card_image_of_injective _ hfinj, hEeq4]
  by_cases h7 : (b.val % 77) % 7 = 0
  · by_cases h11 : (b.val % 77) % 11 = 0
    · have hb0 : b.val % 77 = 0 := by omega
      rw [hb0] at heven_div
      exact h₂ U 0 hUcard h0U hnc154 hEeq4 (Or.inl rfl) heven_div ⟨0, by simp, h1U⟩
    · obtain ⟨y0, hy0mem, hcop, hmul7⟩ := exists_norm_unit_7 ⟨b.val % 77, Nat.mod_lt _ (by decide)⟩ h7 h11
      have hy0lt : 2 * y0 + 1 < 154 := by
        have hle : y0 ≤ 70 := by
          simp only [mem_insert, mem_singleton] at hy0mem
          rcases hy0mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        omega
      have hu_unit : IsUnit (((2 * y0 + 1 : ℕ) : V154)) := by
        rw [ZMod.isUnit_iff_coprime]; exact hcop
      obtain ⟨u, hu_eq⟩ := hu_unit
      let U' := U.image (fun x => (u : V154) * x)
      have hfinj : Function.Injective (fun x : V154 => (u : V154) * x) := by
        intro x y hxy
        have h1 := congrArg (fun z : V154 => (↑u⁻¹ : V154) * z) hxy
        simpa only [← mul_assoc, Units.inv_mul, one_mul] using h1
      have hU'card : U'.card = 8 := by rw [card_image_of_injective _ hfinj, hUcard]
      have h0U' : (0 : V154) ∈ U' := mem_image.mpr ⟨0, h0U, by simp⟩
      have huval : (u : V154).val = 2 * y0 + 1 := by rw [hu_eq, ZMod.val_natCast_of_lt hy0lt]
      have hdiv' : ∀ w ∈ U', w.val % 2 = 0 →
          (7 + 462 - (3 * w.val) % 77) % 7 = 0 ∨ (7 + 462 - (3 * w.val) % 77) % 11 = 0 := by
        intro w hw hwe
        obtain ⟨x, hxU, rfl⟩ := mem_image.mp hw
        have hxe : x.val % 2 = 0 := by
          have hodd2 : (2 * y0 + 1) % 2 = 1 := by omega
          rw [ZMod.val_mul, huval, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 154), Nat.mul_mod,
            hodd2, one_mul, Nat.mod_mod] at hwe
          exact hwe
        have hxd := heven_div x hxU hxe
        have hwv : ((u : V154) * x).val % 77 = ((2 * y0 + 1) * x.val) % 77 := by
          rw [ZMod.val_mul, huval, Nat.mod_mod_of_dvd _ (by decide : 77 ∣ 154)]
        have h3w : (3 * ((u : V154) * x).val) % 77 = ((2 * y0 + 1) * ((3 * x.val) % 77)) % 77 := by
          rw [Nat.mul_mod, hwv, ← Nat.mul_mod, ← Nat.mul_assoc, mul_comm 3 (2 * y0 + 1),
            Nat.mul_assoc, Nat.mul_mod (2 * y0 + 1), Nat.mul_mod (2 * y0 + 1) (3 * x.val % 77),
            Nat.mod_mod]
        rw [h3w]
        dsimp only at hmul7
        rcases hxd with h7x | h11x
        · left
          have h1 : ((2 * y0 + 1) * ((3 * x.val) % 77)) % 7 = ((2 * y0 + 1) * (b.val % 77)) % 7 := by
            have heq7 : ((3 * x.val) % 77) % 7 = (b.val % 77) % 7 := by omega
            rw [Nat.mul_mod, heq7, ← Nat.mul_mod]
          have h2 : ((2 * y0 + 1) * (b.val % 77)) % 7 = 0 := by
            rw [← Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 77), hmul7]
          have h3 : (((2 * y0 + 1) * ((3 * x.val) % 77)) % 77) % 7 = 0 := by
            rw [Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 77), h1, h2]
          omega
        · right
          have h1 : ((2 * y0 + 1) * ((3 * x.val) % 77)) % 11 = ((2 * y0 + 1) * (b.val % 77)) % 11 := by
            have heq11 : ((3 * x.val) % 77) % 11 = (b.val % 77) % 11 := by omega
            rw [Nat.mul_mod, heq11, ← Nat.mul_mod]
          have h2 : ((2 * y0 + 1) * (b.val % 77)) % 11 = 7 := by
            rw [← Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 77), hmul7]
          have h3 : (((2 * y0 + 1) * ((3 * x.val) % 77)) % 77) % 11 = 7 := by
            rw [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 77), h1, h2]
          omega
      refine h₂ U' 7 hU'card h0U' (noCollision154_mul hnc154 u) (hscale_even u) (Or.inr rfl) hdiv' ?_
      refine ⟨y0, by simp [hy0mem], ?_⟩
      exact mem_image.mpr ⟨1, h1U, by rw [mul_one, hu_eq]⟩
  · have h11 : (b.val % 77) % 11 = 0 := hb0_div.resolve_left h7
    obtain ⟨y0, hy0mem, hcop, hmul11⟩ := exists_norm_unit_11 ⟨b.val % 77, Nat.mod_lt _ (by decide)⟩ h7 h11
    have hy0lt : 2 * y0 + 1 < 154 := by
      have hle : y0 ≤ 55 := by
        simp only [mem_insert, mem_singleton] at hy0mem
        rcases hy0mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      omega
    have hu_unit : IsUnit (((2 * y0 + 1 : ℕ) : V154)) := by
      rw [ZMod.isUnit_iff_coprime]; exact hcop
    obtain ⟨u, hu_eq⟩ := hu_unit
    let U' := U.image (fun x => (u : V154) * x)
    have hfinj : Function.Injective (fun x : V154 => (u : V154) * x) := by
      intro x y hxy
      have h1 := congrArg (fun z : V154 => (↑u⁻¹ : V154) * z) hxy
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using h1
    have hU'card : U'.card = 8 := by rw [card_image_of_injective _ hfinj, hUcard]
    have h0U' : (0 : V154) ∈ U' := mem_image.mpr ⟨0, h0U, by simp⟩
    have huval : (u : V154).val = 2 * y0 + 1 := by rw [hu_eq, ZMod.val_natCast_of_lt hy0lt]
    have hdiv' : ∀ w ∈ U', w.val % 2 = 0 →
        (11 + 462 - (3 * w.val) % 77) % 7 = 0 ∨ (11 + 462 - (3 * w.val) % 77) % 11 = 0 := by
      intro w hw hwe
      obtain ⟨x, hxU, rfl⟩ := mem_image.mp hw
      have hxe : x.val % 2 = 0 := by
        have hodd2 : (2 * y0 + 1) % 2 = 1 := by omega
        rw [ZMod.val_mul, huval, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 154), Nat.mul_mod,
          hodd2, one_mul, Nat.mod_mod] at hwe
        exact hwe
      have hxd := heven_div x hxU hxe
      have hwv : ((u : V154) * x).val % 77 = ((2 * y0 + 1) * x.val) % 77 := by
        rw [ZMod.val_mul, huval, Nat.mod_mod_of_dvd _ (by decide : 77 ∣ 154)]
      have h3w : (3 * ((u : V154) * x).val) % 77 = ((2 * y0 + 1) * ((3 * x.val) % 77)) % 77 := by
        rw [Nat.mul_mod, hwv, ← Nat.mul_mod, ← Nat.mul_assoc, mul_comm 3 (2 * y0 + 1),
          Nat.mul_assoc, Nat.mul_mod (2 * y0 + 1), Nat.mul_mod (2 * y0 + 1) (3 * x.val % 77),
          Nat.mod_mod]
      rw [h3w]
      dsimp only at hmul11
      rcases hxd with h7x | h11x
      · left
        have h1 : ((2 * y0 + 1) * ((3 * x.val) % 77)) % 7 = ((2 * y0 + 1) * (b.val % 77)) % 7 := by
          have heq7 : ((3 * x.val) % 77) % 7 = (b.val % 77) % 7 := by omega
          rw [Nat.mul_mod, heq7, ← Nat.mul_mod]
        have h2 : ((2 * y0 + 1) * (b.val % 77)) % 7 = 4 := by
          rw [← Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 77), hmul11]
        have h3 : (((2 * y0 + 1) * ((3 * x.val) % 77)) % 77) % 7 = 4 := by
          rw [Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 77), h1, h2]
        omega
      · right
        have h1 : ((2 * y0 + 1) * ((3 * x.val) % 77)) % 11 = ((2 * y0 + 1) * (b.val % 77)) % 11 := by
          have heq11 : ((3 * x.val) % 77) % 11 = (b.val % 77) % 11 := by omega
          rw [Nat.mul_mod, heq11, ← Nat.mul_mod]
        have h2 : ((2 * y0 + 1) * (b.val % 77)) % 11 = 0 := by
          rw [← Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 77), hmul11]
        have h3 : (((2 * y0 + 1) * ((3 * x.val) % 77)) % 77) % 11 = 0 := by
          rw [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 77), h1, h2]
        omega
    refine h₃ U' hU'card h0U' (noCollision154_mul hnc154 u) (hscale_even u) hdiv' ?_
    exact ⟨y0, hy0mem, mem_image.mpr ⟨1, h1U, by rw [mul_one, hu_eq]⟩⟩

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H2_R1
