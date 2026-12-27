import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1
import Mathlib

/-
Algebraic 4-way reduction of Arxiv.2607.08366.min_modulus...H4.R1.H4 (modulus 462, >= 3 mod-3 outsiders).

Splits by presence of even outsiders (canonicalized under the involution unit u = 155 fixing 0 and 3),
presence of nonzero even mod-3 multiples, and when E(B) = {0} splits |Outs3| = 3 (CRT-lifting the
5-element odd mod-3 fiber to a canonical V <= ZMod 77 with >= 3 even outsiders) vs |Outs3| >= 4.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1

open Finset

private abbrev V462 := ZMod 462
private abbrev V154 := ZMod 154
private abbrev V77 := ZMod 77

private def NoCollision462 (B : Finset V462) : Prop :=
  ∀ a ∈ B, ∀ S T : Finset V462,
    S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)

private def NoCollision154 (U : Finset V154) : Prop :=
  ∀ a ∈ U, ∀ S T : Finset V154,
    S ⊆ U.erase a → T ⊆ U.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)

private def NoCollision77 (V : Finset V77) : Prop :=
  ∀ a ∈ V, ∀ S T : Finset V77,
    S ⊆ V.erase a → T ⊆ V.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)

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

private lemma mul3Map_sub (u v : V154) : mul3Map (u - v) = mul3Map u - mul3Map v := by
  have h := mul3Map_add (u - v) v
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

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
  rw [mul3Map_val, div3Map_val]; have := x.val_lt; omega

private def mul2Map (v : V77) : V154 := ((2 * v.val : ℕ) : V154)

private lemma mul2Map_val (v : V77) : (mul2Map v).val = 2 * v.val := by
  simp only [mul2Map]
  have hv : v.val < 77 := v.val_lt
  exact ZMod.val_natCast_of_lt (by omega)

private lemma mul2Map_injective : Function.Injective mul2Map := by
  intro u v h
  have hv := congrArg ZMod.val h
  rw [mul2Map_val, mul2Map_val] at hv
  exact ZMod.val_injective 77 (by omega)

private lemma mul2Map_add (u v : V77) : mul2Map (u + v) = mul2Map u + mul2Map v := by
  apply ZMod.val_injective 154
  rw [mul2Map_val, ZMod.val_add, ZMod.val_add, mul2Map_val, mul2Map_val]
  have hu : u.val < 77 := u.val_lt
  have hv : v.val < 77 := v.val_lt
  omega

private lemma mul2Map_zero : mul2Map 0 = 0 := by
  apply ZMod.val_injective 154; rw [mul2Map_val]; simp

private lemma mul2Map_sub (u v : V77) : mul2Map (u - v) = mul2Map u - mul2Map v := by
  have h := mul2Map_add (u - v) v
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private def mul2Hom : V77 →+ V154 where
  toFun := mul2Map
  map_zero' := mul2Map_zero
  map_add' := mul2Map_add

private def div2Map (x : V154) : V77 := ((x.val / 2 : ℕ) : V77)

private lemma div2Map_val (x : V154) : (div2Map x).val = x.val / 2 := by
  simp only [div2Map]
  have hx : x.val < 154 := x.val_lt
  exact ZMod.val_natCast_of_lt (by omega)

private lemma mul2_div2_even {x : V154} (hx : x.val % 2 = 0) : mul2Map (div2Map x) = x := by
  apply ZMod.val_injective 154
  rw [mul2Map_val, div2Map_val]; have := x.val_lt; omega

private lemma mul2_div2_odd {x : V154} (hx : x.val % 2 = 1) : mul2Map (div2Map x) + 1 = x := by
  apply ZMod.val_injective 154
  rw [ZMod.val_add, mul2Map_val, div2Map_val]
  have h1 : (1 : V154).val = 1 := by decide
  have hxlt : x.val < 154 := x.val_lt
  rw [h1]; omega

private lemma noCollision462_affine {B : Finset V462} (hnc : NoCollision462 B)
    (u : V462ˣ) (c : V462) : NoCollision462 (B.image (fun x => (u : V462) * (x - c))) := by
  let f : V462 → V462 := fun x => (u : V462) * (x - c)
  have hfinj : Function.Injective f := by
    intro x y hxy
    have h1 := congrArg (fun z : V462 => (↑u⁻¹ : V462) * z) hxy
    dsimp only [f] at h1
    simp only [← mul_assoc, Units.inv_mul, one_mul] at h1
    exact sub_left_inj.mp h1
  intro a' ha' S' T' hS' hT' hne heq
  obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
  have herase : (B.image f).erase (f a) = (B.erase a).image f := by
    ext z; simp only [mem_erase, mem_image]
    constructor
    · rintro ⟨hzne, ⟨x, hx, rfl⟩⟩; exact ⟨x, ⟨fun h => hzne (by rw [h]), hx⟩, rfl⟩
    · rintro ⟨x, ⟨hxne, hx⟩, rfl⟩; exact ⟨fun h => hxne (hfinj h), ⟨x, hx, rfl⟩⟩
  rw [herase] at hS' hT'
  let S := (B.erase a).filter (fun x => f x ∈ S')
  let T := (B.erase a).filter (fun x => f x ∈ T')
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
  have hsum : ∀ X : Finset V462, (∑ y ∈ X.image f, (y - f a)) = (u : V462) * ∑ x ∈ X, (x - a) := by
    intro X
    rw [sum_image (fun _ _ _ _ h => hfinj h), mul_sum]
    refine sum_congr rfl fun x _ => ?_
    dsimp only [f]; ring
  rw [← hSf, ← hTf, hsum S, hsum T] at heq
  have hsum_eq : (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a) := by
    have h1 := congrArg (fun z : V462 => (↑u⁻¹ : V462) * z) heq
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using h1
  exact hnc a ha S T (filter_subset _ _) (filter_subset _ _) hSTne hsum_eq

private lemma no_four_mod7 : ∀ (a b : Fin 7), 2 ≤ a.val → a.val < b.val →
    ∃ (anc : Fin 4) (s1 s2 : Fin 16), s1 ≠ s2 ∧
      let arr : Fin 4 → ℕ := ![0, 1, a.val, b.val]
      (s1.val / 2 ^ anc.val) % 2 = 0 ∧ (s2.val / 2 ^ anc.val) % 2 = 0 ∧
      (∑ i : Fin 4, if (s1.val / 2 ^ i.val) % 2 = 1 then (arr i + 7 - arr anc) % 7 else 0) % 7 =
      (∑ i : Fin 4, if (s2.val / 2 ^ i.val) % 2 = 1 then (arr i + 7 - arr anc) % 7 else 0) % 7 := by
  decide +kernel

private lemma no_four_mod11 : ∀ (a b : Fin 11), 2 ≤ a.val → a.val < b.val →
    ∃ (anc : Fin 4) (s1 s2 : Fin 16), s1 ≠ s2 ∧
      let arr : Fin 4 → ℕ := ![0, 1, a.val, b.val]
      (s1.val / 2 ^ anc.val) % 2 = 0 ∧ (s2.val / 2 ^ anc.val) % 2 = 0 ∧
      (∑ i : Fin 4, if (s1.val / 2 ^ i.val) % 2 = 1 then (arr i + 11 - arr anc) % 11 else 0) % 11 =
      (∑ i : Fin 4, if (s2.val / 2 ^ i.val) % 2 = 1 then (arr i + 11 - arr anc) % 11 else 0) % 11 := by
  decide +kernel

private lemma no_four_modP {p : ℕ} [Fact p.Prime] (hp : p = 7 ∨ p = 11)
    (W : Finset (ZMod p)) (hW : 4 ≤ W.card)
    (hnc : ∀ a ∈ W, ∀ S T : Finset (ZMod p),
      S ⊆ W.erase a → T ⊆ W.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) : False := by
  obtain ⟨W4, hW4sub, hW4card⟩ := exists_subset_card_eq hW
  have hnc4 : ∀ a ∈ W4, ∀ S T : Finset (ZMod p),
      S ⊆ W4.erase a → T ⊆ W4.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a) :=
    fun a ha S T hS hT => hnc a (hW4sub ha) S T (hS.trans (erase_subset_erase a hW4sub))
      (hT.trans (erase_subset_erase a hW4sub))
  obtain ⟨x0, hx0, x1, hx1, h01⟩ := one_lt_card.mp (show 1 < W4.card by omega)
  obtain ⟨u, hu_eq⟩ := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h01.symm)
  let f : ZMod p → ZMod p := fun x => (↑u⁻¹ : ZMod p) * (x - x0)
  have hfinj : Function.Injective f := by
    intro x y hxy
    have h1 := congrArg (fun z : ZMod p => (u : ZMod p) * z) hxy
    dsimp only [f] at h1
    simp only [← mul_assoc, Units.mul_inv, one_mul] at h1
    exact sub_left_inj.mp h1
  let W' := W4.image f
  have hW'card : W'.card = 4 := by rw [card_image_of_injective _ hfinj, hW4card]
  have h0W' : (0 : ZMod p) ∈ W' := mem_image.mpr ⟨x0, hx0, by dsimp only [f]; rw [sub_self, mul_zero]⟩
  have h1W' : (1 : ZMod p) ∈ W' := mem_image.mpr ⟨x1, hx1, by dsimp only [f]; rw [← hu_eq, Units.inv_mul]⟩
  have hnc' : ∀ a ∈ W', ∀ S T : Finset (ZMod p),
      S ⊆ W'.erase a → T ⊆ W'.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a) := by
    intro a' ha' S' T' hS' hT' hne heq
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
    have herase : W'.erase (f a) = (W4.erase a).image f := by
      ext z; simp only [W', mem_erase, mem_image]
      constructor
      · rintro ⟨hzne, ⟨x, hx, rfl⟩⟩; exact ⟨x, ⟨fun h => hzne (by rw [h]), hx⟩, rfl⟩
      · rintro ⟨x, ⟨hxne, hx⟩, rfl⟩; exact ⟨fun h => hxne (hfinj h), ⟨x, hx, rfl⟩⟩
    rw [herase] at hS' hT'
    let S := (W4.erase a).filter (fun x => f x ∈ S')
    let T := (W4.erase a).filter (fun x => f x ∈ T')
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
    have hsum : ∀ X : Finset (ZMod p), (∑ y ∈ X.image f, (y - f a)) = (↑u⁻¹ : ZMod p) * ∑ x ∈ X, (x - a) := by
      intro X; rw [sum_image (fun _ _ _ _ h => hfinj h), mul_sum]
      refine sum_congr rfl fun x _ => ?_; dsimp only [f]; ring
    rw [← hSf, ← hTf, hsum S, hsum T] at heq
    have hsum_eq : (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a) := by
      have h1 := congrArg (fun z : ZMod p => (u : ZMod p) * z) heq
      simpa only [← mul_assoc, Units.mul_inv, one_mul] using h1
    exact hnc4 a ha S T (filter_subset _ _) (filter_subset _ _) hSTne hsum_eq
  let R := (W'.erase 0).erase 1
  have h1ne0 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hRcard : R.card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨h1ne0, h1W'⟩), card_erase_of_mem h0W', hW'card]
  obtain ⟨r1, r2, hr12, hReq⟩ := card_eq_two.mp hRcard
  have hr1R : r1 ∈ R := by rw [hReq]; simp
  have hr2R : r2 ∈ R := by rw [hReq]; simp
  have hr1W : r1 ∈ W' := erase_subset _ _ (erase_subset _ _ hr1R)
  have hr2W : r2 ∈ W' := erase_subset _ _ (erase_subset _ _ hr2R)
  have hr1_ne0 : r1 ≠ 0 := (mem_erase.mp (erase_subset _ _ hr1R)).1
  have hr1_ne1 : r1 ≠ 1 := (mem_erase.mp hr1R).1
  have hr2_ne0 : r2 ≠ 0 := (mem_erase.mp (erase_subset _ _ hr2R)).1
  have hr2_ne1 : r2 ≠ 1 := (mem_erase.mp hr2R).1
  have hval_ge2 : ∀ r : ZMod p, r ≠ 0 → r ≠ 1 → 2 ≤ r.val := by
    intro r h0 h1; by_contra hlt
    have h01 : r.val = 0 ∨ r.val = 1 := by omega
    rcases h01 with hv | hv
    · exact h0 (ZMod.val_injective p (by rw [hv, ZMod.val_zero]))
    · have h1v : (1 : ZMod p).val = 1 := ZMod.val_one p
      exact h1 (ZMod.val_injective p (by rw [hv, h1v]))
  obtain ⟨a, b, haW, hbW, ha2, hab⟩ :
      ∃ a b : ZMod p, a ∈ W' ∧ b ∈ W' ∧ 2 ≤ a.val ∧ a.val < b.val := by
    rcases lt_or_gt_of_ne (fun h => hr12 (ZMod.val_injective p h)) with hlt | hgt
    · exact ⟨r1, r2, hr1W, hr2W, hval_ge2 r1 hr1_ne0 hr1_ne1, hlt⟩
    · exact ⟨r2, r1, hr2W, hr1W, hval_ge2 r2 hr2_ne0 hr2_ne1, hgt⟩
  have hkill : ∀ (arr : Fin 4 → ZMod p), (∀ i, arr i ∈ W') → Function.Injective arr →
      (∃ (anc : Fin 4) (s1 s2 : Fin 16), s1 ≠ s2 ∧
        (s1.val / 2 ^ anc.val) % 2 = 0 ∧ (s2.val / 2 ^ anc.val) % 2 = 0 ∧
        (∑ i : Fin 4, if (s1.val / 2 ^ i.val) % 2 = 1 then ((arr i).val + p - (arr anc).val) % p else 0) % p =
        (∑ i : Fin 4, if (s2.val / 2 ^ i.val) % 2 = 1 then ((arr i).val + p - (arr anc).val) % p else 0) % p) →
      False := by
    intro arr hmem hinj ⟨anc, s1, s2, hsne, hok1, hok2, hsum⟩
    let mkS (m : Fin 16) : Finset (ZMod p) :=
      (Finset.univ.filter (fun i : Fin 4 => (m.val / 2 ^ i.val) % 2 = 1)).image arr
    have hsub : ∀ m : Fin 16, (m.val / 2 ^ anc.val) % 2 = 0 → mkS m ⊆ W'.erase (arr anc) := by
      intro m hok z hz; obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      have hi1 := (mem_filter.mp hi).2
      refine mem_erase.mpr ⟨fun heq => ?_, hmem i⟩
      have := hinj heq; subst this; omega
    have hSne : mkS s1 ≠ mkS s2 := by
      intro heq
      have hfilt : ∀ i : Fin 4, ((s1.val / 2 ^ i.val) % 2 = 1 ↔ (s2.val / 2 ^ i.val) % 2 = 1) := by
        intro i
        have hm1 : arr i ∈ mkS s1 ↔ (s1.val / 2 ^ i.val) % 2 = 1 := by
          simp only [mkS, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨j, hj, hji⟩ => by rwa [← hinj hji], fun h => ⟨i, h, rfl⟩⟩
        have hm2 : arr i ∈ mkS s2 ↔ (s2.val / 2 ^ i.val) % 2 = 1 := by
          simp only [mkS, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨j, hj, hji⟩ => by rwa [← hinj hji], fun h => ⟨i, h, rfl⟩⟩
        rw [← hm1, heq, hm2]
      apply hsne; apply Fin.ext
      have h1lt := s1.isLt; have h2lt := s2.isLt
      have b0 := hfilt ⟨0, by decide⟩; have b1 := hfilt ⟨1, by decide⟩
      have b2 := hfilt ⟨2, by decide⟩; have b3 := hfilt ⟨3, by decide⟩
      dsimp only at b0 b1 b2 b3; omega
    have hcast : ∀ m : Fin 16, (∑ x ∈ mkS m, (x - arr anc)) =
        (((∑ i : Fin 4, if (m.val / 2 ^ i.val) % 2 = 1 then ((arr i).val + p - (arr anc).val) % p else 0) % p : ℕ) : ZMod p) := by
      intro m
      dsimp only [mkS]
      rw [ZMod.natCast_mod, Nat.cast_sum, sum_image (fun _ _ _ _ h => hinj h)]
      simp only [apply_ite Nat.cast, Nat.cast_zero]
      rw [← sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rw [ZMod.natCast_mod, Nat.cast_sub (by have := (arr anc).val_lt; omega), Nat.cast_add,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
    exact hnc' (arr anc) (hmem anc) (mkS s1) (mkS s2) (hsub s1 hok1) (hsub s2 hok2) hSne
      (by rw [hcast s1, hcast s2, hsum])
  let arr : Fin 4 → ZMod p := ![0, 1, a, b]
  have hmem : ∀ i, arr i ∈ W' := fun i => by fin_cases i <;> simp [arr, h0W', h1W', haW, hbW]
  have hinj : Function.Injective arr := by
    intro i j hij
    have h1v : (1 : ZMod p).val = 1 := ZMod.val_one p
    have hv := congrArg ZMod.val hij
    fin_cases i <;> fin_cases j <;> simp only [arr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ZMod.val_zero, h1v] at hv ⊢ <;>
      first | rfl | omega
  have hval_arr : ∀ i : Fin 4, (arr i).val = (![0, 1, a.val, b.val] : Fin 4 → ℕ) i := by
    intro i; have h1v : (1 : ZMod p).val = 1 := ZMod.val_one p
    fin_cases i <;> simp [arr, ZMod.val_zero, h1v]
  rcases hp with rfl | rfl
  · obtain ⟨anc, s1, s2, hsne, hok1, hok2, hsum⟩ :=
      no_four_mod7 ⟨a.val, a.val_lt⟩ ⟨b.val, b.val_lt⟩ ha2 hab
    exact hkill arr hmem hinj ⟨anc, s1, s2, hsne, hok1, hok2, by simpa only [hval_arr] using hsum⟩
  · obtain ⟨anc, s1, s2, hsne, hok1, hok2, hsum⟩ :=
      no_four_mod11 ⟨a.val, a.val_lt⟩ ⟨b.val, b.val_lt⟩ ha2 hab
    exact hkill arr hmem hinj ⟨anc, s1, s2, hsne, hok1, hok2, by simpa only [hval_arr] using hsum⟩

private lemma isUnit_v77_iff (x : V77) : IsUnit x ↔ x.val % 7 ≠ 0 ∧ x.val % 11 ≠ 0 := by
  have hx : x.val < 77 := x.val_lt
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.isUnit_iff_coprime]
  constructor
  · intro h
    refine ⟨fun h7 => ?_, fun h11 => ?_⟩
    · have hd : 7 ∣ Nat.gcd x.val 77 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h7) (by decide)
      rw [h] at hd; exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)
    · have hd : 11 ∣ Nat.gcd x.val 77 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h11) (by decide)
      rw [h] at hd; exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)
  · rintro ⟨h7, h11⟩
    have hd : ∀ d : Fin 77, d.val % 7 ≠ 0 → d.val % 11 ≠ 0 → Nat.Coprime d.val 77 := by decide
    exact hd ⟨x.val, hx⟩ h7 h11

private lemma exists_unit_diff_v77 {V : Finset V77} (hcard : 4 ≤ V.card) (hnc : NoCollision77 V) :
    ∃ x ∈ V, ∃ y ∈ V, IsUnit (y - x) := by
  by_contra hnone; push Not at hnone
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
  have hdiv : ∀ v ∈ V, (v - v0).val % 7 = 0 ∨ (v - v0).val % 11 = 0 := by
    intro v hv; have hnu := hnone v0 hv0 v hv; rw [isUnit_v77_iff] at hnu
    by_contra h; push Not at h; exact hnu h
  by_cases hall7 : ∀ v ∈ V, (v - v0).val % 7 = 0
  · let g : V77 → ZMod 11 := fun v => (((v - v0).val / 7 : ℕ) : ZMod 11)
    have hmul7 : ∀ v ∈ V, ((7 * (g v).val : ℕ) : V77) = v - v0 := by
      intro v hv; have h7 := hall7 v hv; have hlt := (v - v0).val_lt
      have hgv : (g v).val = (v - v0).val / 7 := ZMod.val_natCast_of_lt (by omega)
      apply ZMod.val_injective 77; rw [ZMod.val_natCast_of_lt (by omega), hgv]; omega
    have hginj : Set.InjOn g V := fun x hx y hy hxy =>
      sub_left_inj.mp ((hmul7 x hx).symm.trans (by rw [hxy, hmul7 y hy]))
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    refine no_four_modP (Or.inr rfl) (V.image g) (by rwa [card_image_of_injOn hginj]) ?_
    intro a' ha' S' T' hS' hT' hne heq
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
    have herase : (V.image g).erase (g a) = (V.erase a).image g := by
      ext z; simp only [mem_erase, mem_image]
      exact ⟨fun ⟨hzne, x, hx, hxEq⟩ => ⟨x, ⟨fun h => hzne (by rw [← hxEq, h]), hx⟩, hxEq⟩,
        fun ⟨x, ⟨hxne, hx⟩, hxEq⟩ => ⟨fun h => hxne (hginj hx ha (hxEq.trans h)), ⟨x, hx, hxEq⟩⟩⟩
    rw [herase] at hS' hT'
    let S := (V.erase a).filter (fun x => g x ∈ S')
    let T := (V.erase a).filter (fun x => g x ∈ T')
    have hSf : S.image g = S' := by
      ext z; simp only [S, mem_image, mem_filter]
      exact ⟨fun ⟨x, ⟨_, hfx⟩, hxz⟩ => hxz ▸ hfx, fun hz => by obtain ⟨x, hx, rfl⟩ := mem_image.mp (hS' hz); exact ⟨x, ⟨hx, hz⟩, rfl⟩⟩
    have hTf : T.image g = T' := by
      ext z; simp only [T, mem_image, mem_filter]
      exact ⟨fun ⟨x, ⟨_, hfx⟩, hxz⟩ => hxz ▸ hfx, fun hz => by obtain ⟨x, hx, rfl⟩ := mem_image.mp (hT' hz); exact ⟨x, ⟨hx, hz⟩, rfl⟩⟩
    let lift7 : ZMod 11 →+ V77 :=
      { toFun := fun z => ((7 * z.val : ℕ) : V77), map_zero' := by simp
        map_add' := fun x y => by
          apply ZMod.val_injective 77
          have hx := x.val_lt; have hy := y.val_lt
          rw [ZMod.val_natCast_of_lt (by have := (x + y).val_lt; omega), ZMod.val_add,
            ZMod.val_add, ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
          omega }
    have hsum : ∀ X : Finset V77, X ⊆ V → lift7 (∑ y ∈ X.image g, (y - g a)) = ∑ x ∈ X, (x - a) := by
      intro X hXV; rw [sum_image (fun x hx y hy h => hginj (hXV hx) (hXV hy) h), map_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [map_sub]; change ((7 * (g x).val : ℕ) : V77) - ((7 * (g a).val : ℕ) : V77) = x - a
      rw [hmul7 x (hXV hx), hmul7 a ha]; ring
    exact hnc a ha S T (filter_subset _ _) (filter_subset _ _) (fun h => hne (by rw [← hSf, ← hTf, h]))
      (by rw [← hsum S ((filter_subset _ _).trans (erase_subset _ _)),
        ← hsum T ((filter_subset _ _).trans (erase_subset _ _)), hSf, hTf, heq])
  · by_cases hall11 : ∀ v ∈ V, (v - v0).val % 11 = 0
    · let g : V77 → ZMod 7 := fun v => (((v - v0).val / 11 : ℕ) : ZMod 7)
      have hmul11 : ∀ v ∈ V, ((11 * (g v).val : ℕ) : V77) = v - v0 := by
        intro v hv; have h11 := hall11 v hv; have hlt := (v - v0).val_lt
        have hgv : (g v).val = (v - v0).val / 11 := ZMod.val_natCast_of_lt (by omega)
        apply ZMod.val_injective 77; rw [ZMod.val_natCast_of_lt (by omega), hgv]; omega
      have hginj : Set.InjOn g V := fun x hx y hy hxy =>
        sub_left_inj.mp ((hmul11 x hx).symm.trans (by rw [hxy, hmul11 y hy]))
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      refine no_four_modP (Or.inl rfl) (V.image g) (by rwa [card_image_of_injOn hginj]) ?_
      intro a' ha' S' T' hS' hT' hne heq
      obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
      have herase : (V.image g).erase (g a) = (V.erase a).image g := by
        ext z; simp only [mem_erase, mem_image]
        exact ⟨fun ⟨hzne, x, hx, hxEq⟩ => ⟨x, ⟨fun h => hzne (by rw [← hxEq, h]), hx⟩, hxEq⟩,
          fun ⟨x, ⟨hxne, hx⟩, hxEq⟩ => ⟨fun h => hxne (hginj hx ha (hxEq.trans h)), ⟨x, hx, hxEq⟩⟩⟩
      rw [herase] at hS' hT'
      let S := (V.erase a).filter (fun x => g x ∈ S')
      let T := (V.erase a).filter (fun x => g x ∈ T')
      have hSf : S.image g = S' := by
        ext z; simp only [S, mem_image, mem_filter]
        exact ⟨fun ⟨x, ⟨_, hfx⟩, hxz⟩ => hxz ▸ hfx, fun hz => by obtain ⟨x, hx, rfl⟩ := mem_image.mp (hS' hz); exact ⟨x, ⟨hx, hz⟩, rfl⟩⟩
      have hTf : T.image g = T' := by
        ext z; simp only [T, mem_image, mem_filter]
        exact ⟨fun ⟨x, ⟨_, hfx⟩, hxz⟩ => hxz ▸ hfx, fun hz => by obtain ⟨x, hx, rfl⟩ := mem_image.mp (hT' hz); exact ⟨x, ⟨hx, hz⟩, rfl⟩⟩
      let lift11 : ZMod 7 →+ V77 :=
        { toFun := fun z => ((11 * z.val : ℕ) : V77), map_zero' := by simp
          map_add' := fun x y => by
            apply ZMod.val_injective 77
            have hx := x.val_lt; have hy := y.val_lt
            rw [ZMod.val_natCast_of_lt (by have := (x + y).val_lt; omega), ZMod.val_add,
              ZMod.val_add, ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
            omega }
      have hsum : ∀ X : Finset V77, X ⊆ V → lift11 (∑ y ∈ X.image g, (y - g a)) = ∑ x ∈ X, (x - a) := by
        intro X hXV; rw [sum_image (fun x hx y hy h => hginj (hXV hx) (hXV hy) h), map_sum]
        refine sum_congr rfl fun x hx => ?_
        rw [map_sub]; change ((11 * (g x).val : ℕ) : V77) - ((11 * (g a).val : ℕ) : V77) = x - a
        rw [hmul11 x (hXV hx), hmul11 a ha]; ring
      exact hnc a ha S T (filter_subset _ _) (filter_subset _ _) (fun h => hne (by rw [← hSf, ← hTf, h]))
        (by rw [← hsum S ((filter_subset _ _).trans (erase_subset _ _)),
          ← hsum T ((filter_subset _ _).trans (erase_subset _ _)), hSf, hTf, heq])
    · push Not at hall7 hall11
      obtain ⟨v1, hv1, hv1_n7⟩ := hall7
      obtain ⟨v2, hv2, hv2_n11⟩ := hall11
      have hv1_11 := (hdiv v1 hv1).resolve_left hv1_n7
      have hv2_7 := (hdiv v2 hv2).resolve_right hv2_n11
      refine hnone v1 hv1 v2 hv2 ?_
      rw [isUnit_v77_iff, show v2 - v1 = (v2 - v0) - (v1 - v0) by ring]
      have hval_sub : ∀ x y : V77, (x - y).val = (x.val + 77 - y.val) % 77 := by
        intro x y
        have h1 : x - y = ((x.val + (77 - y.val) : ℕ) : V77) := by
          rw [Nat.cast_add, Nat.cast_sub (le_of_lt y.val_lt), ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val, ZMod.natCast_self]; ring
        rw [h1, ZMod.val_natCast]; congr 1; have := y.val_lt; omega
      have hdec : ∀ a b : Fin 77, a.val % 7 = 0 → a.val % 11 ≠ 0 →
          b.val % 7 ≠ 0 → b.val % 11 = 0 →
          ((a.val + 77 - b.val) % 77) % 7 ≠ 0 ∧ ((a.val + 77 - b.val) % 77) % 11 ≠ 0 := by decide +kernel
      rw [hval_sub]
      exact hdec ⟨(v2 - v0).val, (v2 - v0).val_lt⟩ ⟨(v1 - v0).val, (v1 - v0).val_lt⟩
        hv2_7 hv2_n11 hv1_n7 hv1_11

private lemma exists_lift462 : ∀ a : Fin 77, Nat.Coprime a.val 77 →
    ∃ k : Fin 462, k.val % 77 = a.val ∧ k.val % 6 = 1 ∧ Nat.Coprime k.val 462 := by
  decide +kernel

private lemma lift_unit_77_to_462 (u : V77ˣ) :
    ∃ u462 : V462ˣ, (u462 : V462).val % 6 = 1 ∧
      ∀ v : V77, (u462 : V462) * mul3Map (mul2Map v) = mul3Map (mul2Map ((u : V77) * v)) := by
  have hcop77 : Nat.Coprime (u : V77).val 77 :=
    (ZMod.isUnit_iff_coprime (u : V77).val 77).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
  obtain ⟨k, hk77, hk6, hkcop⟩ := exists_lift462 ⟨(u : V77).val, (u : V77).val_lt⟩ hcop77
  have hunit : IsUnit ((k.val : ℕ) : V462) := by
    rw [ZMod.isUnit_iff_coprime]; exact hkcop
  obtain ⟨u462, hu462⟩ := hunit
  have huval : (u462 : V462).val = k.val := by rw [hu462, ZMod.val_natCast_of_lt k.isLt]
  refine ⟨u462, by rw [huval]; exact hk6, fun v => ?_⟩
  apply ZMod.val_injective 462
  rw [ZMod.val_mul, huval, mul3Map_val, mul2Map_val, mul3Map_val, mul2Map_val, ZMod.val_mul]
  have h1 : (k.val * (3 * (2 * v.val))) % 462 = 6 * ((k.val * v.val) % 77) := by
    rw [show k.val * (3 * (2 * v.val)) = 6 * (k.val * v.val) by ring]
    exact Nat.mul_mod_mul_left 6 (k.val * v.val) 77
  have h2 : (k.val * v.val) % 77 = ((u : V77).val * v.val) % 77 := by
    rw [Nat.mul_mod k.val, hk77]
    conv_rhs => rw [Nat.mul_mod, Nat.mod_eq_of_lt (u : V77).val_lt]
  rw [h1, h2]; ring


private def u155 : V462ˣ :=
  ⟨(155 : V462), (155 : V462), by decide, by decide⟩

private lemma u155_val : (u155 : V462).val = 155 := by decide

private lemma u155_mul_three : (u155 : V462) * 3 = 3 := by decide

private lemma u155_mul_self (x : V462) : (u155 : V462) * ((u155 : V462) * x) = x := by
  rw [← mul_assoc]; have h : (u155 : V462) * (u155 : V462) = 1 := by decide
  rw [h, one_mul]

private lemma u155_mod2 (x : V462) : ((u155 : V462) * x).val % 2 = x.val % 2 := by
  rw [ZMod.val_mul, u155_val, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 462), Nat.mul_mod]
  omega

private lemma u155_mod3 (x : V462) : ((u155 : V462) * x).val % 3 = 0 ↔ x.val % 3 = 0 := by
  rw [ZMod.val_mul, u155_val, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 462), Nat.mul_mod]
  omega

def H1 : Prop :=
  ∀ (B : Finset (ZMod 462)) (e : ZMod 462),
    B.card = 9 → (0 : ZMod 462) ∈ B → (3 : ZMod 462) ∈ B →
    (∀ a ∈ B, ∀ b' ∈ B, ¬ IsUnit (b' - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    5 ≤ (B.filter (fun x => x.val % 2 = 1)).card →
    e ∈ B → e.val % 2 = 0 → e.val % 3 ≠ 0 →
    e.val ≤ ((155 : ZMod 462) * e).val →
    (∀ x ∈ B, x.val % 2 = 0 → x.val % 3 ≠ 0 → e.val ≤ x.val) →
    False

def H2 : Prop :=
  ∀ (B : Finset (ZMod 462)) (e b1 : ZMod 462),
    B.card = 9 → (0 : ZMod 462) ∈ B → (3 : ZMod 462) ∈ B →
    (∀ a ∈ B, ∀ b' ∈ B, ¬ IsUnit (b' - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    (∀ x ∈ B, x.val % 2 = 0 → x.val % 3 = 0) →
    e ∈ B → e ≠ 0 → e.val % 2 = 0 →
    (∀ x ∈ B, x ≠ 0 → x.val % 2 = 0 → e.val ≤ x.val) →
    3 ≤ (B.filter (fun x => x.val % 3 ≠ 0)).card →
    b1 ∈ B → b1.val % 3 ≠ 0 →
    b1.val ≤ ((155 : ZMod 462) * b1).val →
    (∀ x ∈ B, x.val % 3 ≠ 0 → b1.val ≤ x.val) →
    False

def H3 : Prop :=
  ∀ (B : Finset (ZMod 462)) (V : Finset (ZMod 77)),
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    V.card = 5 → (0 : ZMod 77) ∈ V → (1 : ZMod 77) ∈ V →
    (∀ v ∈ V, ((6 * v.val : ℕ) : ZMod 462) ∈ B) →
    3 ≤ (B.filter (fun x => x.val % 2 = 0 ∧ x.val % 3 ≠ 0)).card →
    (∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ b → c ≠ a → c ≠ b →
      ∀ u : (ZMod 77)ˣ, (u : ZMod 77) * (b - a) = 1 →
      ∀ x2 ∈ V, x2 ≠ 0 → x2 ≠ 1 → (∀ z ∈ V, z ≠ 0 → z ≠ 1 → x2.val ≤ z.val) →
      x2.val ≤ ((u : ZMod 77) * (c - a)).val) →
    False

def H4 : Prop :=
  ∀ B : Finset (ZMod 462),
    B.card = 9 → (0 : ZMod 462) ∈ B →
    (∀ a ∈ B, ∀ b' ∈ B, ¬ IsUnit (b' - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    (∀ x ∈ B, x.val % 2 = 0 → x = 0) →
    4 ≤ (B.filter (fun x => x.val % 3 ≠ 0)).card →
    False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1.H4 := by
  intro h₁ h₂ h₃ h₄ B b hcard hzero _hgen hunit hnc_raw heven h3B _hcross houts3 hbB hbo hmin1 hmin2
  have hnc462 : NoCollision462 B := hnc_raw
  have hOge5 : 5 ≤ (B.filter (fun x => x.val % 2 = 1)).card := by
    have hsum := B.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)
    have hOeq : B.filter (fun x => ¬ x.val % 2 = 0) = B.filter (fun x => x.val % 2 = 1) := by
      ext x; simp only [mem_filter]; exact and_congr_right fun _ => by omega
    rw [hOeq, hcard] at hsum; omega
  let Eout := B.filter (fun x => x.val % 2 = 0 ∧ x.val % 3 ≠ 0)
  by_cases hEout : Eout.Nonempty
  · let mul155 : V462 → V462 := fun x => (u155 : V462) * x
    have hmul155_inj : Function.Injective mul155 := fun x y h => by
      have := congrArg mul155 h; dsimp only [mul155] at this
      rwa [u155_mul_self, u155_mul_self] at this
    let B1 := B.image mul155
    let Eout1 := B1.filter (fun x => x.val % 2 = 0 ∧ x.val % 3 ≠ 0)
    have hEout1_eq : Eout1 = Eout.image mul155 := by
      ext z; simp only [Eout1, Eout, B1, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨x, hxB, rfl⟩, h2, h3⟩
        exact ⟨x, ⟨hxB, by rwa [← u155_mod2], fun h0 => h3 ((u155_mod3 x).mpr h0)⟩, rfl⟩
      · rintro ⟨x, ⟨hxB, h2, h3⟩, rfl⟩
        exact ⟨⟨x, hxB, rfl⟩, by rwa [u155_mod2], fun h0 => h3 ((u155_mod3 x).mp h0)⟩
    let Uall := Eout ∪ Eout1
    have hUall_ne : Uall.Nonempty := hEout.mono subset_union_left
    obtain ⟨e, heU, he_min⟩ := Uall.exists_min_image ZMod.val hUall_ne
    have h155_in_U : ∀ x ∈ Uall, mul155 x ∈ Uall := fun x hx => by
      rcases mem_union.mp hx with h0 | h1
      · exact mem_union_right _ (hEout1_eq ▸ mem_image_of_mem mul155 h0)
      · rw [hEout1_eq] at h1; obtain ⟨y, hy, rfl⟩ := mem_image.mp h1
        dsimp only [mul155]; rw [u155_mul_self]; exact mem_union_left _ hy
    have he155 : e.val ≤ ((155 : V462) * e).val := he_min (mul155 e) (h155_in_U e heU)
    rcases mem_union.mp heU with he0 | he1
    · obtain ⟨heB, he2, he3⟩ := mem_filter.mp he0
      exact h₁ B e hcard hzero h3B hunit hnc_raw hOge5 heB he2 he3 he155
        (fun x hxB hx2 hx3 => he_min x (mem_union_left _ (mem_filter.mpr ⟨hxB, hx2, hx3⟩)))
    · obtain ⟨heB1, he2, he3⟩ := mem_filter.mp he1
      have hB1card : B1.card = 9 := by rw [card_image_of_injective _ hmul155_inj, hcard]
      have h0B1 : (0 : V462) ∈ B1 := mem_image.mpr ⟨0, hzero, by simp [mul155]⟩
      have h3B1 : (3 : V462) ∈ B1 := mem_image.mpr ⟨3, h3B, u155_mul_three⟩
      have hB1unit : ∀ a ∈ B1, ∀ b' ∈ B1, ¬ IsUnit (b' - a) := fun a ha b' hb' hu => by
        obtain ⟨x, hxB, rfl⟩ := mem_image.mp ha
        obtain ⟨y, hyB, rfl⟩ := mem_image.mp hb'
        have hdiff : mul155 y - mul155 x = (u155 : V462) * (y - x) := by dsimp only [mul155]; ring
        rw [hdiff] at hu
        exact hunit x hxB y hyB (by
          have hmul : (↑u155⁻¹ : V462) * ((u155 : V462) * (y - x)) = y - x := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
          rw [← hmul]; exact u155⁻¹.isUnit.mul hu)
      have hB1nc : NoCollision462 B1 := by
        have hEq : B1 = B.image (fun x => (u155 : V462) * (x - 0)) := by
          ext z; simp [B1, mul155]
        rw [hEq]; exact noCollision462_affine hnc462 u155 0
      have hB1O : 5 ≤ (B1.filter (fun x => x.val % 2 = 1)).card := by
        have hEq : B1.filter (fun x => x.val % 2 = 1) = (B.filter (fun x => x.val % 2 = 1)).image mul155 := by
          ext z; simp only [B1, mem_filter, mem_image]
          constructor
          · rintro ⟨⟨x, hxB, rfl⟩, h1⟩; exact ⟨x, ⟨hxB, by rwa [← u155_mod2]⟩, rfl⟩
          · rintro ⟨x, ⟨hxB, h1⟩, rfl⟩; exact ⟨⟨x, hxB, rfl⟩, by rwa [u155_mod2]⟩
        rw [hEq, card_image_of_injective _ hmul155_inj]; exact hOge5
      exact h₁ B1 e hB1card h0B1 h3B1 hB1unit hB1nc hB1O heB1 he2 he3 he155
        (fun x hxB1 hx2 hx3 => he_min x (mem_union_right _ (mem_filter.mpr ⟨hxB1, hx2, hx3⟩)))
  · have hEsubA0 : ∀ x ∈ B, x.val % 2 = 0 → x.val % 3 = 0 := fun x hxB hx2 => by
      by_contra hx3
      exact hEout ⟨x, mem_filter.mpr ⟨hxB, hx2, hx3⟩⟩
    let Enz := B.filter (fun x => x ≠ 0 ∧ x.val % 2 = 0)
    by_cases hEnz : Enz.Nonempty
    · obtain ⟨e, heEnz, he_min⟩ := Enz.exists_min_image ZMod.val hEnz
      obtain ⟨heB, hene0, he2⟩ := mem_filter.mp heEnz
      have hb155 : b.val ≤ ((155 : V462) * b).val := by
        have h3_eq : (u155 : V462) * (3 - 0) = 3 := by rw [sub_zero]; exact u155_mul_three
        have hbo155 : ((u155 : V462) * (b - 0)).val % 3 ≠ 0 := by
          rw [sub_zero]; exact fun h0 => hbo ((u155_mod3 b).mp h0)
        have hm := hmin2 0 3 b u155 hzero (by simp) h3B h3_eq hbB hbo155
        simpa [u155] using hm
      exact h₂ B e b hcard hzero h3B hunit hnc_raw hEsubA0 heB hene0 he2
        (fun x hxB hxne hx2 => he_min x (mem_filter.mpr ⟨hxB, hxne, hx2⟩))
        houts3 hbB hbo hb155 hmin1
    · have hEonly0 : ∀ x ∈ B, x.val % 2 = 0 → x = 0 := fun x hxB hx2 => by
        by_contra hxne
        exact hEnz ⟨x, mem_filter.mpr ⟨hxB, hxne, hx2⟩⟩
      by_cases houts4 : 4 ≤ (B.filter (fun x => x.val % 3 ≠ 0)).card
      · exact h₄ B hcard hzero hunit hnc_raw hEonly0 houts4
      · have houts_eq3 : (B.filter (fun x => x.val % 3 ≠ 0)).card = 3 := by omega
        let A0 := B.filter (fun x => x.val % 3 = 0)
        have hA0_card : A0.card = 6 := by
          have hsum := B.card_filter_add_card_filter_not (fun x => x.val % 3 = 0)
          change A0.card + (B.filter (fun x => x.val % 3 ≠ 0)).card = B.card at hsum
          rw [hcard, houts_eq3] at hsum; omega
        let O0 := A0.erase 0
        have h0A0 : (0 : V462) ∈ A0 := mem_filter.mpr ⟨hzero, by simp⟩
        have hO0_card : O0.card = 5 := by rw [card_erase_of_mem h0A0, hA0_card]
        have hO0_prop : ∀ x ∈ O0, x.val % 3 = 0 ∧ x.val % 2 = 1 := fun x hx => by
          obtain ⟨hxne0, hxA0⟩ := mem_erase.mp hx
          obtain ⟨hxB, hx3⟩ := mem_filter.mp hxA0
          refine ⟨hx3, ?_⟩
          by_contra hne1
          exact hxne0 (hEonly0 x hxB (by omega))
        have hO0_div3_odd : ∀ x ∈ O0, (div3Map x).val % 2 = 1 := fun x hx => by
          rw [div3Map_val]; have := hO0_prop x hx; omega
        let V0 := (O0.image div3Map).image div2Map
        have hdiv3_inj : Set.InjOn div3Map O0 := fun x hx y hy hxy => by
          rw [← mul3_div3 (hO0_prop x hx).1, ← mul3_div3 (hO0_prop y hy).1, hxy]
        have hdiv2_inj : Set.InjOn div2Map (O0.image div3Map) := fun x hx y hy hxy => by
          obtain ⟨ax, hax, rfl⟩ := mem_image.mp hx
          obtain ⟨ay, hay, rfl⟩ := mem_image.mp hy
          rw [← mul2_div2_odd (hO0_div3_odd ax hax), ← mul2_div2_odd (hO0_div3_odd ay hay), hxy]
        have hV0_card : V0.card = 5 := by
          rw [card_image_of_injOn hdiv2_inj, card_image_of_injOn hdiv3_inj, hO0_card]
        have hV0_re : ∀ v ∈ V0, mul3Map (mul2Map v + 1) ∈ O0 := fun v hv => by
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
          rwa [mul2_div2_odd (hO0_div3_odd x hx), mul3_div3 (hO0_prop x hx).1]
        have hncV0 : NoCollision77 V0 := by
          intro a' ha' S' T' hS' hT' hne heq
          let f6 : V77 → V462 := fun v => mul3Map (mul2Map v + 1)
          have hf6_inj : Function.Injective f6 := fun x y h =>
            mul2Map_injective (add_right_cancel (mul3Map_injective h))
          let S := S'.image f6
          let T := T'.image f6
          have hSne : S ≠ T := fun h => hne (by
            ext z; constructor <;> intro hz
            · have hm : f6 z ∈ T := by rw [← h]; exact mem_image_of_mem f6 hz
              obtain ⟨w, hw, hzw⟩ := mem_image.mp hm; rwa [hf6_inj hzw] at hw
            · have hm : f6 z ∈ S := by rw [h]; exact mem_image_of_mem f6 hz
              obtain ⟨w, hw, hzw⟩ := mem_image.mp hm; rwa [hf6_inj hzw] at hw)
          have hO0B : O0 ⊆ B := (erase_subset _ _).trans (filter_subset _ _)
          have hsub : ∀ X : Finset V77, X ⊆ V0.erase a' → X.image f6 ⊆ B.erase (f6 a') := fun X hX z hz => by
            obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
            obtain ⟨hvne, hvV0⟩ := mem_erase.mp (hX hv)
            exact mem_erase.mpr ⟨fun h => hvne (hf6_inj h), hO0B (hV0_re v hvV0)⟩
          have hsum : ∀ X : Finset V77, (∑ x ∈ X.image f6, (x - f6 a')) = mul3Map (mul2Map (∑ v ∈ X, (v - a'))) := fun X => by
            rw [sum_image (fun _ _ _ _ h => hf6_inj h)]
            change (∑ v ∈ X, (mul3Hom (mul2Hom v + 1) - mul3Hom (mul2Hom a' + 1))) = mul3Hom (mul2Hom (∑ v ∈ X, (v - a')))
            rw [map_sum, map_sum]
            refine sum_congr rfl fun v _ => ?_
            rw [← map_sub mul3Hom, add_sub_add_right_eq_sub, ← map_sub mul2Hom]
          exact hnc462 (f6 a') (hO0B (hV0_re a' ha')) S T (hsub S' hS') (hsub T' hT') hSne
            (by rw [hsum S', hsum T', heq])
        obtain ⟨u1, hu1, u2, hu2, hu12⟩ := exists_unit_diff_v77 (by omega) hncV0
        have h12ne : u1 ≠ u2 := by
          intro h; subst h; rw [sub_self] at hu12; obtain ⟨u, hu⟩ := hu12
          have h01 : (0 : V77) = 1 := by
            calc (0 : V77) = 0 * (↑u⁻¹ : V77) := by simp
              _ = (u : V77) * (↑u⁻¹ : V77) := by rw [hu]
              _ = 1 := Units.mul_inv u
          exact absurd h01 (by decide)
        obtain ⟨u3, hu3⟩ := Finset.card_pos.mp (show 0 < ((V0.erase u1).erase u2).card by
          rw [card_erase_of_mem (mem_erase.mpr ⟨h12ne.symm, hu2⟩), card_erase_of_mem hu1]; omega)
        have hu3V : u3 ∈ V0 := erase_subset _ _ (erase_subset _ _ hu3)
        let PropP (n : ℕ) : Prop :=
          ∃ (v1 v2 v3 : V77) (u : V77ˣ),
            v1 ∈ V0 ∧ v2 ∈ V0 ∧ v3 ∈ V0 ∧ v3 ≠ v1 ∧ v3 ≠ v2 ∧
            (u : V77) * (v2 - v1) = 1 ∧ ((u : V77) * (v3 - v1)).val = n
        have hPex : ∃ n, PropP n := by
          obtain ⟨w, hw⟩ := hu12
          exact ⟨((↑w⁻¹ : V77) * (u3 - u1)).val, u1, u2, u3, w⁻¹, hu1, hu2, hu3V,
            (mem_erase.mp (erase_subset _ _ hu3)).1, (mem_erase.mp hu3).1, by rw [← hw, Units.inv_mul], rfl⟩
        classical
        obtain ⟨v1, v2, v3, u77, hv1, hv2, hv3, hv31, hv32, hu77_eq, hmin_val⟩ := Nat.find_spec hPex
        have hmin_spec : ∀ (a b c : V77) (u : V77ˣ),
            a ∈ V0 → b ∈ V0 → c ∈ V0 → c ≠ a → c ≠ b → (u : V77) * (b - a) = 1 →
            ((u77 : V77) * (v3 - v1)).val ≤ ((u : V77) * (c - a)).val := fun a b c u ha hb hc hca hcb hu => by
          rw [hmin_val]; exact Nat.find_min' hPex ⟨a, b, c, u, ha, hb, hc, hca, hcb, hu, rfl⟩
        obtain ⟨u462, hu462_mod6, hu462_mul⟩ := lift_unit_77_to_462 u77
        let c462 : V462 := mul3Map (mul2Map v1 + 1)
        let aff462 : V462 → V462 := fun x => (u462 : V462) * (x - c462)
        have haff462_inj : Function.Injective aff462 := fun x y hxy => by
          have h1 := congrArg (fun z : V462 => (↑u462⁻¹ : V462) * z) hxy
          dsimp only [aff462] at h1; simp only [← mul_assoc, Units.inv_mul, one_mul] at h1
          exact sub_left_inj.mp h1
        let B' := B.image aff462
        have hB'nc : NoCollision462 B' := noCollision462_affine hnc462 u462 c462
        let aff77 : V77 → V77 := fun v => (u77 : V77) * (v - v1)
        have haff77_inj : Function.Injective aff77 := fun x y hxy => by
          have h1 := congrArg (fun z : V77 => (↑u77⁻¹ : V77) * z) hxy
          dsimp only [aff77] at h1; simp only [← mul_assoc, Units.inv_mul, one_mul] at h1
          exact sub_left_inj.mp h1
        let V := V0.image aff77
        have hVcard : V.card = 5 := by rw [card_image_of_injective _ haff77_inj, hV0_card]
        have h0V : (0 : V77) ∈ V := mem_image.mpr ⟨v1, hv1, by dsimp only [aff77]; rw [sub_self, mul_zero]⟩
        have h1V : (1 : V77) ∈ V := mem_image.mpr ⟨v2, hv2, hu77_eq⟩
        have hV_in_B' : ∀ v ∈ V, ((6 * v.val : ℕ) : V462) ∈ B' := by
          intro v hv
          obtain ⟨w, hwV0, rfl⟩ := mem_image.mp hv
          have hm6 : ((6 * (aff77 w).val : ℕ) : V462) = mul3Map (mul2Map (aff77 w)) := by
            simp only [mul3Map, mul2Map_val]; ring_nf
          rw [hm6]
          refine mem_image.mpr ⟨mul3Map (mul2Map w + 1), (erase_subset _ _).trans (filter_subset _ _) (hV0_re w hwV0), ?_⟩
          dsimp only [aff462, c462, aff77]
          rw [← mul3Map_sub, add_sub_add_right_eq_sub, ← mul2Map_sub, hu462_mul]
        have hc462_mod : c462.val % 3 = 0 ∧ c462.val % 2 = 1 := hO0_prop c462 (hV0_re v1 hv1)
        have hOuts_img : (B.filter (fun x => x.val % 3 ≠ 0)).image aff462 ⊆
            B'.filter (fun x => x.val % 2 = 0 ∧ x.val % 3 ≠ 0) := by
          intro z hz
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
          obtain ⟨hxB, hx3⟩ := mem_filter.mp hx
          have hx2 : x.val % 2 = 1 := by
            by_contra hne1
            have hx0 := hEonly0 x hxB (by omega)
            rw [hx0] at hx3; simp at hx3
          have hsub_val : (x - c462).val = (x.val + (462 - c462.val)) % 462 := by
            have h1 : x - c462 = ((x.val + (462 - c462.val) : ℕ) : V462) := by
              rw [Nat.cast_add, Nat.cast_sub (le_of_lt c462.val_lt), ZMod.natCast_zmod_val,
                ZMod.natCast_zmod_val, ZMod.natCast_self]; ring
            rw [h1, ZMod.val_natCast]
          refine mem_filter.mpr ⟨mem_image_of_mem _ hxB, ?_, ?_⟩
          · dsimp only [aff462]
            rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 462), Nat.mul_mod, hsub_val,
              Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 462),
              show (u462 : V462).val % 2 = 1 by omega, one_mul]
            have := c462.val_lt; omega
          · dsimp only [aff462]
            rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 462), Nat.mul_mod, hsub_val,
              Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 462),
              show (u462 : V462).val % 3 = 1 by omega, one_mul]
            have := c462.val_lt; omega
        have hB'outs : 3 ≤ (B'.filter (fun x => x.val % 2 = 0 ∧ x.val % 3 ≠ 0)).card := by
          have hc := card_le_card hOuts_img
          rw [card_image_of_injective _ haff462_inj] at hc; omega
        have hminV : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ b → c ≠ a → c ≠ b →
            ∀ u : V77ˣ, (u : V77) * (b - a) = 1 →
            ∀ x2 ∈ V, x2 ≠ 0 → x2 ≠ 1 → (∀ z ∈ V, z ≠ 0 → z ≠ 1 → x2.val ≤ z.val) →
            x2.val ≤ ((u : V77) * (c - a)).val := by
          intro a ha b hb c hc _hab hca hcb u hu x2 _ _ _ hx2min
          obtain ⟨a0, ha0, rfl⟩ := mem_image.mp ha
          obtain ⟨b0, hb0, rfl⟩ := mem_image.mp hb
          obtain ⟨c0, hc0, rfl⟩ := mem_image.mp hc
          have hprod_unit : ((u * u77 : V77ˣ) : V77) * (b0 - a0) = 1 := by
            rw [Units.val_mul, mul_assoc]; dsimp only [aff77] at hu; linear_combination hu
          have hprod_val : ((u : V77) * (aff77 c0 - aff77 a0)) = ((u * u77 : V77ˣ) : V77) * (c0 - a0) := by
            rw [Units.val_mul, mul_assoc]; dsimp only [aff77]; ring
          have hx2_le_v3 : x2.val ≤ ((u77 : V77) * (v3 - v1)).val :=
            hx2min (aff77 v3) (mem_image_of_mem _ hv3)
              (fun h0 => hv31 (haff77_inj (by rw [h0]; dsimp only [aff77]; rw [sub_self, mul_zero])))
              (fun h1 => hv32 (haff77_inj (by rw [h1, ← hu77_eq])))
          rw [hprod_val]
          exact hx2_le_v3.trans (hmin_spec a0 b0 c0 (u * u77) ha0 hb0 hc0
            (fun h => hca (by rw [h])) (fun h => hcb (by rw [h])) hprod_unit)
        exact h₃ B' V hB'nc hVcard h0V h1V hV_in_B' hB'outs hminV

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1
