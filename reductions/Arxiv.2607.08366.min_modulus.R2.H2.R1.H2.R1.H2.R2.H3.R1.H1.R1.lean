import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-
Quotient reduction of Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H3.R1.H1
from ZMod 420 to ZMod 210 via the 2-to-1 ring projection pi : ZMod 420 -> ZMod 210.

Because 420 = 2 * 210 shares the exact same prime divisors {2, 3, 5, 7} as 210,
the nonunit difference condition depends only on residues mod 210, and every
fiber of pi has size at most 2:
- If |pi(A)| <= 7, two distinct duplicate fibers {x1, x1+210} and {x2, x2+210}
  produce an immediate centered-sum collision at anchor x1.
- If |pi(A)| = 8, the single duplicate fiber {d, d+210} lifts any 2-way centered
  collision in ZMod 210 (at any anchor of pi(A)) to a collision in ZMod 420 (H1).
- If |pi(A)| = 9, pi is injective on A, so any 3-way centered collision in ZMod 210
  lifts by pigeonhole on 2-element fibers to a collision in ZMod 420; moreover,
  if 105 in pi(A), any two subsets of pi(A) \ {0, 105} whose sums differ by 105
  mod 210 lift to a collision in ZMod 420.

Applying the parity-swapping involution x |-> 3 - x in ZMod 420 forces at most 4
even residues in B = pi(A) with 0 in B, splitting |B| = 9 into |E(B)| = 1 (H2),
|E(B)| = 2 normalized by (ZMod 210)* to {0, 2d} for d in {1,3,5,7,15,21,35} (H3),
and 3 <= |E(B)| <= 4 (H4).
-/

open Finset

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1

private abbrev V420 := ZMod 420
private abbrev V210 := ZMod 210

private def pi : V420 →+* V210 :=
  ZMod.castHom (by decide : 210 ∣ 420) V210

private def Coll420 (A : Finset V420) : Prop :=
  ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a, S ≠ T ∧
    (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

private def Coll2 (B : Finset V210) : Prop :=
  ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
    (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

private def Coll3 (B : Finset V210) : Prop :=
  ∃ a ∈ B, ∃ S1 ⊆ B.erase a, ∃ S2 ⊆ B.erase a, ∃ S3 ⊆ B.erase a,
    S1 ≠ S2 ∧ S1 ≠ S3 ∧ S2 ≠ S3 ∧
    (∑ x ∈ S1, (x - a)) = ∑ x ∈ S2, (x - a) ∧
    (∑ x ∈ S1, (x - a)) = ∑ x ∈ S3, (x - a)

private lemma pi_val (x : V420) : (pi x).val = x.val % 210 := by
  change (ZMod.castHom (by decide : 210 ∣ 420) V210 x).val = x.val % 210
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

private lemma pi_mod2 (x : V420) : (pi x).val % 2 = x.val % 2 := by
  rw [pi_val]
  omega

private lemma pi_eq_iff (x y : V420) : pi x = pi y ↔ x = y ∨ x = y + 210 := by
  constructor
  · intro h
    have hv : x.val % 210 = y.val % 210 := by
      have := congrArg ZMod.val h
      rwa [pi_val, pi_val] at this
    have hx := x.val_lt
    have hy := y.val_lt
    have hcases : x.val = y.val ∨ x.val = (y.val + 210) % 420 := by omega
    rcases hcases with h1 | h2
    · left
      exact (ZMod.val_injective 420) h1
    · right
      apply ZMod.val_injective 420
      rw [h2, ZMod.val_add, show (210 : V420).val = 210 by decide]
  · intro h
    rcases h with rfl | rfl
    · rfl
    · rw [map_add, show pi (210 : V420) = 0 by decide, add_zero]

private lemma add210_ne (x : V420) : x + 210 ≠ x := by
  intro h
  have : (210 : V420) = 0 := by
    have := congrArg (fun z => z - x) h
    simpa using this
  exact (by decide : (210 : V420) ≠ 0) this

private lemma add210_add210 (x : V420) : x + 210 + 210 = x := by
  rw [add_assoc, show (210 : V420) + 210 = 0 by decide, add_zero]

private lemma nonunit_pi {z : V420} (h : ¬ IsUnit z) : ¬ IsUnit (pi z) := by
  intro hu
  apply h
  have hc210 : (pi z).val.gcd 210 = 1 :=
    (ZMod.isUnit_iff_coprime (pi z).val 210).mp (by simpa only [ZMod.natCast_zmod_val] using hu)
  rw [pi_val] at hc210
  have h210 : z.val.gcd 210 = 1 := by
    have hmod : z.val % 210 ≡ z.val [MOD 210] := by simp [Nat.ModEq]
    rwa [Nat.ModEq.gcd_eq hmod] at hc210
  have h420 : z.val.gcd 420 = 1 := by
    have hcop2 : Nat.Coprime z.val 2 := by
      have : Nat.Coprime z.val 210 := h210
      exact this.coprime_dvd_right (by decide : 2 ∣ 210)
    have hmul : Nat.Coprime z.val (2 * 210) := hcop2.mul_right h210
    simpa using hmul
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime z.val 420).mpr h420

private lemma nonunit_210_gcd105 {x : V210} (hodd : x.val % 2 = 1) (hn : ¬ IsUnit x) :
    x.val.gcd 105 ≠ 1 := by
  intro hcop
  apply hn
  have hcop2 : Nat.Coprime x.val 2 := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by omega)
  have h210 : Nat.Coprime x.val 210 := by
    have : Nat.Coprime x.val (2 * 105) := hcop2.mul_right hcop
    simpa using this
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val 210).mpr h210

private lemma odd_sub_even_odd {x e : V210} (hx : x.val % 2 = 1) (he : e.val % 2 = 0) :
    (x - e).val % 2 = 1 := by
  have hxlt := x.val_lt
  have helt := e.val_lt
  have hsub : (x - e).val = (x.val + 210 - e.val) % 210 := by
    have : (x - e) = (((x.val + 210 - e.val : ℕ) : V210)) := by
      have hle : e.val ≤ x.val + 210 := by omega
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        show ((210 : ℕ) : V210) = 0 by decide, add_zero]
    rw [this, ZMod.val_natCast]
  rw [hsub]
  omega

private lemma flip3_val_mod2 (x : V210) : ((3 : V210) - x).val % 2 = 1 - x.val % 2 := by
  have hxlt := x.val_lt
  have hsub : ((3 : V210) - x).val = (3 + 210 - x.val) % 210 := by
    have : ((3 : V210) - x) = (((3 + 210 - x.val : ℕ) : V210)) := by
      have hle : x.val ≤ 3 + 210 := by omega
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val,
        show ((210 : ℕ) : V210) = 0 by decide, add_zero]
      norm_num
    rw [this, ZMod.val_natCast]
  rw [hsub]
  omega

private lemma coll420_of_flip3 {A : Finset V420}
    (h : Coll420 (A.image (fun x => (3 : V420) - x))) : Coll420 A := by
  classical
  let f : V420 → V420 := fun x => 3 - x
  have hfinv : ∀ x, f (f x) = x := fun x => by dsimp [f]; ring
  have hfinj : Function.Injective f := fun x y hxy => by
    have := congrArg f hxy; rwa [hfinv, hfinv] at this
  rcases h with ⟨a', ha', S', hS', T', hT', hne, hsum⟩
  rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
  let S := S'.image f
  let T := T'.image f
  have hSsub : S ⊆ A.erase a := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hyA := hS' hy
    rw [Finset.mem_erase] at hyA
    rcases Finset.mem_image.mp hyA.2 with ⟨z, hz, rfl⟩
    rw [hfinv]
    refine Finset.mem_erase.mpr ⟨?_, hz⟩
    intro hza
    apply hyA.1
    rw [hza]
  have hTsub : T ⊆ A.erase a := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hyA := hT' hy
    rw [Finset.mem_erase] at hyA
    rcases Finset.mem_image.mp hyA.2 with ⟨z, hz, rfl⟩
    rw [hfinv]
    refine Finset.mem_erase.mpr ⟨?_, hz⟩
    intro hza
    apply hyA.1
    rw [hza]
  have hSTne : S ≠ T := by
    intro heq
    apply hne
    have h1 : S'.image f = T'.image f := heq
    ext y
    constructor
    · intro hy
      have : f y ∈ T'.image f := by rw [← h1]; exact Finset.mem_image_of_mem f hy
      rcases Finset.mem_image.mp this with ⟨z, hz, hfz⟩
      rwa [hfinj hfz] at hz
    · intro hy
      have : f y ∈ S'.image f := by rw [h1]; exact Finset.mem_image_of_mem f hy
      rcases Finset.mem_image.mp this with ⟨z, hz, hfz⟩
      rwa [hfinj hfz] at hz
  have hsumS : (∑ x ∈ S, (x - a)) = -(∑ y ∈ S', (y - f a)) := by
    rw [Finset.sum_image (fun x _ y _ hxy => hfinj hxy), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    dsimp [f]; ring
  have hsumT : (∑ x ∈ T, (x - a)) = -(∑ y ∈ T', (y - f a)) := by
    rw [Finset.sum_image (fun x _ y _ hxy => hfinj hxy), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    dsimp [f]; ring
  exact ⟨a, ha, S, hSsub, T, hTsub, hSTne, by rw [hsumS, hsumT, hsum]⟩

private lemma fiber_card_le_two (A : Finset V420) (y : V210) :
    (A.filter (fun x => pi x = y)).card ≤ 2 := by
  classical
  by_cases hne : (A.filter (fun x => pi x = y)).Nonempty
  · rcases hne with ⟨x0, hx0⟩
    have hsub : A.filter (fun x => pi x = y) ⊆ ({x0, x0 + 210} : Finset V420) := by
      intro x hx
      have h1 : pi x = y := (Finset.mem_filter.mp hx).2
      have h2 : pi x0 = y := (Finset.mem_filter.mp hx0).2
      have h3 : pi x = pi x0 := h1.trans h2.symm
      rcases (pi_eq_iff x x0).mp h3 with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma sum_fiber_card (A : Finset V420) :
    ∑ y ∈ A.image pi, (A.filter (fun x => pi x = y)).card = A.card := by
  classical
  simpa using (Finset.card_eq_sum_card_fiberwise (f := pi) (s := A) (t := A.image pi)
    (fun x hx => Finset.mem_image_of_mem pi hx)).symm

private lemma coll420_of_two_dups {A : Finset V420}
    {x1 x2 : V420} (hx1 : x1 ∈ A) (hx1' : x1 + 210 ∈ A)
    (hx2 : x2 ∈ A) (hx2' : x2 + 210 ∈ A) (hne : pi x1 ≠ pi x2) : Coll420 A := by
  classical
  have h12 : x2 ≠ x1 := fun h => hne (by rw [h])
  have h12' : x2 + 210 ≠ x1 := fun h => hne (by
    have := congrArg pi h
    rw [map_add, show pi (210 : V420) = 0 by decide, add_zero] at this
    exact this.symm)
  have h11' : x1 + 210 ≠ x1 := add210_ne x1
  have h21' : x2 ≠ x1 + 210 := fun h => hne (by
    have := congrArg pi h
    rw [map_add, show pi (210 : V420) = 0 by decide, add_zero] at this
    exact this.symm)
  let S : Finset V420 := {x1 + 210, x2}
  let T : Finset V420 := {x2 + 210}
  have hSsub : S ⊆ A.erase x1 := by
    intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_erase.mpr ⟨h11', hx1'⟩
    · exact Finset.mem_erase.mpr ⟨h12, hx2⟩
  have hTsub : T ⊆ A.erase x1 := by
    intro z hz
    simp only [T, Finset.mem_singleton] at hz
    subst hz
    exact Finset.mem_erase.mpr ⟨h12', hx2'⟩
  have hSTne : S ≠ T := by
    intro h
    have hc : S.card = T.card := congrArg Finset.card h
    rw [Finset.card_pair (Ne.symm h21'), Finset.card_singleton] at hc
    omega
  have hsum : (∑ z ∈ S, (z - x1)) = ∑ z ∈ T, (z - x1) := by
    rw [Finset.sum_pair (Ne.symm h21'), Finset.sum_singleton]
    ring
  exact ⟨x1, hx1, S, hSsub, T, hTsub, hSTne, hsum⟩

private lemma coll420_of_card_le_seven {A : Finset V420} (hcard : A.card = 9)
    (hle : (A.image pi).card ≤ 7) : Coll420 A := by
  classical
  let B := A.image pi
  let D := B.filter (fun y => (A.filter (fun x => pi x = y)).card = 2)
  have hDge : 2 ≤ D.card := by
    have hsumB : ∑ y ∈ B, (A.filter (fun x => pi x = y)).card = 9 := (sum_fiber_card A).trans hcard
    have hBle7 : B.card ≤ 7 := hle
    have hDsub : D ⊆ B := Finset.filter_subset _ _
    have hbound : ∑ y ∈ B, (A.filter (fun x => pi x = y)).card ≤ B.card + D.card := by
      have hsplit : ∑ y ∈ B, (A.filter (fun x => pi x = y)).card =
          (∑ y ∈ D, (A.filter (fun x => pi x = y)).card) +
          (∑ y ∈ B \ D, (A.filter (fun x => pi x = y)).card) := by
        rw [← Finset.sum_sdiff hDsub, add_comm]
      have h1 : ∑ y ∈ D, (A.filter (fun x => pi x = y)).card = 2 * D.card := by
        calc ∑ y ∈ D, (A.filter (fun x => pi x = y)).card
            = ∑ _y ∈ D, 2 := Finset.sum_congr rfl (fun y hy => (Finset.mem_filter.mp hy).2)
          _ = D.card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
          _ = 2 * D.card := by ring
      have h2 : ∑ y ∈ B \ D, (A.filter (fun x => pi x = y)).card ≤ (B \ D).card := by
        calc ∑ y ∈ B \ D, (A.filter (fun x => pi x = y)).card
            ≤ ∑ _y ∈ B \ D, 1 := by
              refine Finset.sum_le_sum (fun y hy => ?_)
              have hyB : y ∈ B := (Finset.mem_sdiff.mp hy).1
              have hyD : y ∉ D := (Finset.mem_sdiff.mp hy).2
              have hle2 := fiber_card_le_two A y
              have hne2 : (A.filter (fun x => pi x = y)).card ≠ 2 := fun h =>
                hyD (Finset.mem_filter.mpr ⟨hyB, h⟩)
              omega
          _ = (B \ D).card := by simp
      have hsdiff : (B \ D).card + D.card = B.card := Finset.card_sdiff_add_card_eq_card hDsub
      omega
    omega
  obtain ⟨y1, hy1, y2, hy2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < D.card)
  have hf1 : (A.filter (fun x => pi x = y1)).card = 2 := (Finset.mem_filter.mp hy1).2
  have hf2 : (A.filter (fun x => pi x = y2)).card = 2 := (Finset.mem_filter.mp hy2).2
  obtain ⟨u1, hu1, v1, hv1, huv1⟩ := Finset.one_lt_card.mp (by omega : 1 < (A.filter (fun x => pi x = y1)).card)
  obtain ⟨u2, hu2, v2, hv2, huv2⟩ := Finset.one_lt_card.mp (by omega : 1 < (A.filter (fun x => pi x = y2)).card)
  have hu1A := (Finset.mem_filter.mp hu1).1
  have hv1A := (Finset.mem_filter.mp hv1).1
  have hu2A := (Finset.mem_filter.mp hu2).1
  have hv2A := (Finset.mem_filter.mp hv2).1
  have hpi1 : pi u1 = y1 := (Finset.mem_filter.mp hu1).2
  have hpi1' : pi v1 = y1 := (Finset.mem_filter.mp hv1).2
  have hpi2 : pi u2 = y2 := (Finset.mem_filter.mp hu2).2
  have hpi2' : pi v2 = y2 := (Finset.mem_filter.mp hv2).2
  have hv1_eq : v1 = u1 + 210 := by
    rcases (pi_eq_iff v1 u1).mp (hpi1'.trans hpi1.symm) with h | h
    · exact absurd h.symm huv1
    · exact h
  have hv2_eq : v2 = u2 + 210 := by
    rcases (pi_eq_iff v2 u2).mp (hpi2'.trans hpi2.symm) with h | h
    · exact absurd h.symm huv2
    · exact h
  rw [hv1_eq] at hv1A
  rw [hv2_eq] at hv2A
  exact coll420_of_two_dups hu1A hv1A hu2A hv2A (by rw [hpi1, hpi2]; exact hne)

private lemma sum_sdiff_add_inter {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → V210) :
    (∑ x ∈ s \ t, f x) + (∑ x ∈ s ∩ t, f x) = ∑ x ∈ s, f x := by
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]

private lemma coll420_of_card_eight {A : Finset V420} (hcard : A.card = 9)
    (hB8 : (A.image pi).card = 8) (hColl : Coll2 (A.image pi)) : Coll420 A := by
  classical
  let B := A.image pi
  let D := B.filter (fun y => (A.filter (fun x => pi x = y)).card = 2)
  have hDcard : D.card = 1 := by
    have hsumB : ∑ y ∈ B, (A.filter (fun x => pi x = y)).card = 9 := (sum_fiber_card A).trans hcard
    have hBeq8 : B.card = 8 := hB8
    have hDsub : D ⊆ B := Finset.filter_subset _ _
    have hsplit : ∑ y ∈ B, (A.filter (fun x => pi x = y)).card =
        (∑ y ∈ D, (A.filter (fun x => pi x = y)).card) +
        (∑ y ∈ B \ D, (A.filter (fun x => pi x = y)).card) := by
      rw [← Finset.sum_sdiff hDsub, add_comm]
    have h1 : ∑ y ∈ D, (A.filter (fun x => pi x = y)).card = 2 * D.card := by
      calc ∑ y ∈ D, (A.filter (fun x => pi x = y)).card
          = ∑ _y ∈ D, 2 := Finset.sum_congr rfl (fun y hy => (Finset.mem_filter.mp hy).2)
        _ = D.card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
        _ = 2 * D.card := by ring
    have h2 : ∑ y ∈ B \ D, (A.filter (fun x => pi x = y)).card = (B \ D).card := by
      calc ∑ y ∈ B \ D, (A.filter (fun x => pi x = y)).card
          = ∑ _y ∈ B \ D, 1 := by
            refine Finset.sum_congr rfl (fun y hy => ?_)
            have hyB : y ∈ B := (Finset.mem_sdiff.mp hy).1
            have hyD : y ∉ D := (Finset.mem_sdiff.mp hy).2
            have hle2 := fiber_card_le_two A y
            have hne2 : (A.filter (fun x => pi x = y)).card ≠ 2 := fun h =>
              hyD (Finset.mem_filter.mpr ⟨hyB, h⟩)
            have hpos : 0 < (A.filter (fun x => pi x = y)).card := by
              rcases Finset.mem_image.mp hyB with ⟨x, hx, rfl⟩
              exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
            omega
        _ = (B \ D).card := by simp
    have hsdiff : (B \ D).card + D.card = B.card := Finset.card_sdiff_add_card_eq_card hDsub
    omega
  obtain ⟨yd, hyd⟩ := Finset.card_eq_one.mp hDcard
  have hyd_mem : yd ∈ D := by rw [hyd]; exact Finset.mem_singleton_self yd
  have hfib_d : (A.filter (fun x => pi x = yd)).card = 2 := (Finset.mem_filter.mp hyd_mem).2
  obtain ⟨d0, hd0, d1, hd1, hdne⟩ := Finset.one_lt_card.mp (by omega : 1 < (A.filter (fun x => pi x = yd)).card)
  have hd0A : d0 ∈ A := (Finset.mem_filter.mp hd0).1
  have hd1A : d1 ∈ A := (Finset.mem_filter.mp hd1).1
  have hpid0 : pi d0 = yd := (Finset.mem_filter.mp hd0).2
  have hpid1 : pi d1 = yd := (Finset.mem_filter.mp hd1).2
  have hd1_eq : d1 = d0 + 210 := by
    rcases (pi_eq_iff d1 d0).mp (hpid1.trans hpid0.symm) with h | h
    · exact absurd h.symm hdne
    · exact h
  let A0 := A.erase d1
  have hA0_img : A0.image pi = B := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact Finset.mem_image_of_mem pi (Finset.mem_of_mem_erase hx)
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      by_cases hxd1 : x = d1
      · subst hxd1
        refine Finset.mem_image.mpr ⟨d0, Finset.mem_erase.mpr ⟨hdne, hd0A⟩, ?_⟩
        exact hpid0.trans hpid1.symm
      · exact Finset.mem_image_of_mem pi (Finset.mem_erase.mpr ⟨hxd1, hx⟩)
  have hA0_card : A0.card = 8 := by rw [Finset.card_erase_of_mem hd1A, hcard]
  have hpi_inj : Set.InjOn pi (A0 : Set V420) :=
    Finset.injOn_of_card_image_eq (by rw [hA0_img, hB8, hA0_card])
  -- Choose a section lift : V210 -> V420 inverting pi on A0
  have hex_lift : ∀ y : V210, y ∈ B → ∃ x ∈ A0, pi x = y := by
    intro y hy
    rw [← hA0_img] at hy
    exact Finset.mem_image.mp hy
  let lift : V210 → V420 := fun y => if h : y ∈ B then (hex_lift y h).choose else 0
  have hlift_mem : ∀ y ∈ B, lift y ∈ A0 := fun y hy => by
    dsimp [lift]; rw [dif_pos hy]; exact (hex_lift y hy).choose_spec.1
  have hlift_pi : ∀ y ∈ B, pi (lift y) = y := fun y hy => by
    dsimp [lift]; rw [dif_pos hy]; exact (hex_lift y hy).choose_spec.2
  have hlift_inj : ∀ y1 ∈ B, ∀ y2 ∈ B, lift y1 = lift y2 → y1 = y2 := fun y1 h1 y2 h2 heq => by
    have := congrArg pi heq; rwa [hlift_pi y1 h1, hlift_pi y2 h2] at this
  have hlift_d0 : lift yd = d0 := by
    have hyB : yd ∈ B := (Finset.mem_filter.mp hyd_mem).1
    exact hpi_inj (hlift_mem yd hyB) (Finset.mem_erase.mpr ⟨hdne, hd0A⟩)
      ((hlift_pi yd hyB).trans hpid0.symm)
  -- Unpack Coll2 B and make S, T disjoint by taking S \ T and T \ S
  rcases hColl with ⟨a, haB, S0, hS0, T0, hT0, hST0ne, hsum0⟩
  let S := S0 \ T0
  let T := T0 \ S0
  have hSsub : S ⊆ B.erase a := Finset.Subset.trans Finset.sdiff_subset hS0
  have hTsub : T ⊆ B.erase a := Finset.Subset.trans Finset.sdiff_subset hT0
  have hdisj : Disjoint S T := disjoint_sdiff_sdiff
  have hSTne : S ≠ T := by
    intro heq
    apply hST0ne
    have hSe : S = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx =>
      Finset.disjoint_left.mp hdisj hx (heq ▸ hx))
    have hTe : T = ∅ := heq.symm.trans hSe
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hSe)
      (Finset.sdiff_eq_empty_iff_subset.mp hTe)
  have hsum : (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a) := by
    have h1 : (∑ x ∈ S, (x - a)) + (∑ x ∈ S0 ∩ T0, (x - a)) = ∑ x ∈ S0, (x - a) :=
      sum_sdiff_add_inter S0 T0 (fun x => x - a)
    have h2 : (∑ x ∈ T, (x - a)) + (∑ x ∈ T0 ∩ S0, (x - a)) = ∑ x ∈ T0, (x - a) :=
      sum_sdiff_add_inter T0 S0 (fun x => x - a)
    rw [Finset.inter_comm] at h2
    have h3 : (∑ x ∈ S, (x - a)) + (∑ x ∈ S0 ∩ T0, (x - a)) =
        (∑ x ∈ T, (x - a)) + (∑ x ∈ S0 ∩ T0, (x - a)) := h1.trans (hsum0.trans h2.symm)
    exact add_right_cancel h3
  have lift_sub : ∀ U : Finset V210, U ⊆ B.erase a →
      U.image lift ⊆ A0.erase (lift a) := by
    intro U hU x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hyE := hU hy
    rw [Finset.mem_erase] at hyE
    refine Finset.mem_erase.mpr ⟨?_, hlift_mem y hyE.2⟩
    intro heq
    exact hyE.1 (hlift_inj y hyE.2 a haB heq)
  have lift_pi_sum : ∀ U : Finset V210, U ⊆ B.erase a →
      pi (∑ x ∈ U.image lift, (x - lift a)) = ∑ y ∈ U, (y - a) := by
    intro U hU
    rw [Finset.sum_image (fun y1 h1 y2 h2 heq =>
      hlift_inj y1 (Finset.mem_of_mem_erase (hU h1)) y2 (Finset.mem_of_mem_erase (hU h2)) heq)]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    rw [map_sub, hlift_pi y (Finset.mem_of_mem_erase (hU hy)), hlift_pi a haB]
  have lift_ne : ∀ U V : Finset V210, U ⊆ B.erase a → V ⊆ B.erase a → U ≠ V →
      U.image lift ≠ V.image lift := by
    intro U V hU hV hne heq
    apply hne
    ext y
    constructor
    · intro hy
      have : lift y ∈ V.image lift := by rw [← heq]; exact Finset.mem_image_of_mem lift hy
      rcases Finset.mem_image.mp this with ⟨z, hz, hfz⟩
      rwa [hlift_inj z (Finset.mem_of_mem_erase (hV hz)) y (Finset.mem_of_mem_erase (hU hy)) hfz] at hz
    · intro hy
      have : lift y ∈ U.image lift := by rw [heq]; exact Finset.mem_image_of_mem lift hy
      rcases Finset.mem_image.mp this with ⟨z, hz, hfz⟩
      rwa [hlift_inj z (Finset.mem_of_mem_erase (hU hz)) y (Finset.mem_of_mem_erase (hV hy)) hfz] at hz
  have hA0_sub : A0 ⊆ A := Finset.erase_subset _ _
  have ha0A : lift a ∈ A := hA0_sub (hlift_mem a haB)
  have hd1_not_in_A0 : d1 ∉ A0 := Finset.notMem_erase d1 A
  have hd1_not_lift : ∀ U : Finset V210, U ⊆ B.erase a → d1 ∉ U.image lift := fun U hU hmem =>
    hd1_not_in_A0 (Finset.mem_of_mem_erase (lift_sub U hU hmem))
  -- Case split on whether a = yd, yd in S, yd in T, or yd in neither
  by_cases ha_eq : a = yd
  · let SL := S.image lift
    let TL := T.image lift
    have hSLsub : SL ⊆ A.erase (lift a) := Finset.Subset.trans (lift_sub S hSsub) (Finset.erase_subset_erase _ hA0_sub)
    have hTLsub : TL ⊆ A.erase (lift a) := Finset.Subset.trans (lift_sub T hTsub) (Finset.erase_subset_erase _ hA0_sub)
    have hpi_eq : pi (∑ x ∈ SL, (x - lift a)) = pi (∑ x ∈ TL, (x - lift a)) := by
      rw [lift_pi_sum S hSsub, lift_pi_sum T hTsub, hsum]
    rcases (pi_eq_iff _ _).mp hpi_eq with heq | h210
    · exact ⟨lift a, ha0A, SL, hSLsub, TL, hTLsub, lift_ne S T hSsub hTsub hSTne, heq⟩
    · refine ⟨lift a, ha0A, SL, hSLsub, insert d1 TL, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · refine Finset.mem_erase.mpr ⟨?_, hd1A⟩
          rw [ha_eq, hlift_d0]; exact hdne.symm
        · exact hTLsub hx'
      · intro heq
        have : d1 ∈ SL := by rw [heq]; exact Finset.mem_insert_self d1 TL
        exact hd1_not_lift S hSsub this
      · rw [Finset.sum_insert (hd1_not_lift T hTsub), ha_eq, hlift_d0, hd1_eq]
        rw [ha_eq, hlift_d0] at h210
        rw [h210]; ring
  · have hd0_in_Ae : d0 ∈ A.erase (lift a) := by
      refine Finset.mem_erase.mpr ⟨?_, hd0A⟩
      intro heq
      apply ha_eq
      have := congrArg pi heq
      rw [hlift_pi a haB, hpid0] at this
      exact this.symm
    have hd1_in_Ae : d1 ∈ A.erase (lift a) := by
      refine Finset.mem_erase.mpr ⟨?_, hd1A⟩
      intro heq
      exact hd1_not_in_A0 (heq ▸ hlift_mem a haB)
    by_cases hydS : yd ∈ S
    · have hydT : yd ∉ T := Finset.disjoint_left.mp hdisj hydS
      let S' := S.erase yd
      have hS'sub : S' ⊆ B.erase a := Finset.Subset.trans (Finset.erase_subset _ _) hSsub
      let SL0 := S'.image lift
      let TL := T.image lift
      have hd0_not_SL0 : d0 ∉ SL0 := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨y, hy, hyEq⟩
        have hyB : y ∈ B := Finset.mem_of_mem_erase (hS'sub hy)
        have : y = yd := by
          have := congrArg pi hyEq
          rwa [hlift_pi y hyB, hpid0] at this
        exact (Finset.mem_erase.mp hy).1 this
      have hd0_not_TL : d0 ∉ TL := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨y, hy, hyEq⟩
        have hyB : y ∈ B := Finset.mem_of_mem_erase (hTsub hy)
        have : y = yd := by
          have := congrArg pi hyEq
          rwa [hlift_pi y hyB, hpid0] at this
        exact hydT (this ▸ hy)
      have hSL0sub : SL0 ⊆ A.erase (lift a) := Finset.Subset.trans (lift_sub S' hS'sub) (Finset.erase_subset_erase _ hA0_sub)
      have hTLsub : TL ⊆ A.erase (lift a) := Finset.Subset.trans (lift_sub T hTsub) (Finset.erase_subset_erase _ hA0_sub)
      have hSL_eq : S.image lift = insert d0 SL0 := by
        rw [← hlift_d0, ← Finset.image_insert, Finset.insert_erase hydS]
      have hpi_eq : pi (∑ x ∈ insert d0 SL0, (x - lift a)) = pi (∑ x ∈ TL, (x - lift a)) := by
        rw [← hSL_eq, lift_pi_sum S hSsub, lift_pi_sum T hTsub, hsum]
      rcases (pi_eq_iff _ _).mp hpi_eq with heq | h210
      · refine ⟨lift a, ha0A, insert d0 SL0, Finset.insert_subset hd0_in_Ae hSL0sub, TL, hTLsub, ?_, heq⟩
        intro h
        exact hd0_not_TL (h ▸ Finset.mem_insert_self d0 SL0)
      · refine ⟨lift a, ha0A, insert d1 SL0, Finset.insert_subset hd1_in_Ae hSL0sub, TL, hTLsub, ?_, ?_⟩
        · intro h
          have hmem : d1 ∈ TL := by rw [← h]; exact Finset.mem_insert_self d1 SL0
          exact hd1_not_lift T hTsub hmem
        · rw [Finset.sum_insert hd0_not_SL0] at h210
          rw [Finset.sum_insert (hd1_not_lift S' hS'sub), hd1_eq]
          have : (d0 + 210 - lift a) + ∑ x ∈ SL0, (x - lift a) =
              ((d0 - lift a) + ∑ x ∈ SL0, (x - lift a)) + 210 := by ring
          rw [this, h210, add210_add210]
    · by_cases hydT : yd ∈ T
      · let T' := T.erase yd
        have hT'sub : T' ⊆ B.erase a := Finset.Subset.trans (Finset.erase_subset _ _) hTsub
        let SL := S.image lift
        let TL0 := T'.image lift
        have hd0_not_TL0 : d0 ∉ TL0 := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨y, hy, hyEq⟩
          have hyB : y ∈ B := Finset.mem_of_mem_erase (hT'sub hy)
          have : y = yd := by
            have := congrArg pi hyEq
            rwa [hlift_pi y hyB, hpid0] at this
          exact (Finset.mem_erase.mp hy).1 this
        have hd0_not_SL : d0 ∉ SL := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨y, hy, hyEq⟩
          have hyB : y ∈ B := Finset.mem_of_mem_erase (hSsub hy)
          have : y = yd := by
            have := congrArg pi hyEq
            rwa [hlift_pi y hyB, hpid0] at this
          exact hydS (this ▸ hy)
        have hSLsub : SL ⊆ A.erase (lift a) := Finset.Subset.trans (lift_sub S hSsub) (Finset.erase_subset_erase _ hA0_sub)
        have hTL0sub : TL0 ⊆ A.erase (lift a) := Finset.Subset.trans (lift_sub T' hT'sub) (Finset.erase_subset_erase _ hA0_sub)
        have hTL_eq : T.image lift = insert d0 TL0 := by
          rw [← hlift_d0, ← Finset.image_insert, Finset.insert_erase hydT]
        have hpi_eq : pi (∑ x ∈ SL, (x - lift a)) = pi (∑ x ∈ insert d0 TL0, (x - lift a)) := by
          rw [← hTL_eq, lift_pi_sum S hSsub, lift_pi_sum T hTsub, hsum]
        rcases (pi_eq_iff _ _).mp hpi_eq with heq | h210
        · refine ⟨lift a, ha0A, SL, hSLsub, insert d0 TL0, Finset.insert_subset hd0_in_Ae hTL0sub, ?_, heq⟩
          intro h
          exact hd0_not_SL (h.symm ▸ Finset.mem_insert_self d0 TL0)
        · refine ⟨lift a, ha0A, SL, hSLsub, insert d1 TL0, Finset.insert_subset hd1_in_Ae hTL0sub, ?_, ?_⟩
          · intro h
            have hmem : d1 ∈ SL := by rw [h]; exact Finset.mem_insert_self d1 TL0
            exact hd1_not_lift S hSsub hmem
          · rw [Finset.sum_insert hd0_not_TL0] at h210
            rw [Finset.sum_insert (hd1_not_lift T' hT'sub), hd1_eq, h210]
            ring
      · let SL := S.image lift
        let TL := T.image lift
        have hd0_not_SL : d0 ∉ SL := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨y, hy, hyEq⟩
          have hyB : y ∈ B := Finset.mem_of_mem_erase (hSsub hy)
          have : y = yd := by
            have := congrArg pi hyEq
            rwa [hlift_pi y hyB, hpid0] at this
          exact hydS (this ▸ hy)
        have hd0_not_TL : d0 ∉ TL := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨y, hy, hyEq⟩
          have hyB : y ∈ B := Finset.mem_of_mem_erase (hTsub hy)
          have : y = yd := by
            have := congrArg pi hyEq
            rwa [hlift_pi y hyB, hpid0] at this
          exact hydT (this ▸ hy)
        have hSLsub : SL ⊆ A.erase (lift a) := Finset.Subset.trans (lift_sub S hSsub) (Finset.erase_subset_erase _ hA0_sub)
        have hTLsub : TL ⊆ A.erase (lift a) := Finset.Subset.trans (lift_sub T hTsub) (Finset.erase_subset_erase _ hA0_sub)
        have hpi_eq : pi (∑ x ∈ SL, (x - lift a)) = pi (∑ x ∈ TL, (x - lift a)) := by
          rw [lift_pi_sum S hSsub, lift_pi_sum T hTsub, hsum]
        rcases (pi_eq_iff _ _).mp hpi_eq with heq | h210
        · exact ⟨lift a, ha0A, SL, hSLsub, TL, hTLsub, lift_ne S T hSsub hTsub hSTne, heq⟩
        · refine ⟨lift a, ha0A, insert d0 SL, Finset.insert_subset hd0_in_Ae hSLsub,
            insert d1 TL, Finset.insert_subset hd1_in_Ae hTLsub, ?_, ?_⟩
          · intro h
            have hd0in : d0 ∈ insert d1 TL := h ▸ Finset.mem_insert_self d0 SL
            rcases Finset.mem_insert.mp hd0in with h01 | h0T
            · exact hdne h01
            · exact hd0_not_TL h0T
          · rw [Finset.sum_insert hd0_not_SL, Finset.sum_insert (hd1_not_lift T hTsub), hd1_eq, h210]
            ring

private lemma coll420_of_coll3 {A : Finset V420} (hcard : A.card = 9)
    (hB9 : (A.image pi).card = 9) (hColl : Coll3 (A.image pi)) : Coll420 A := by
  classical
  let B := A.image pi
  have hpi_inj : Set.InjOn pi (A : Set V420) :=
    Finset.injOn_of_card_image_eq (by rw [hB9, hcard])
  have hex_lift : ∀ y : V210, y ∈ B → ∃ x ∈ A, pi x = y := fun y hy => Finset.mem_image.mp hy
  let lift : V210 → V420 := fun y => if h : y ∈ B then (hex_lift y h).choose else 0
  have hlift_mem : ∀ y ∈ B, lift y ∈ A := fun y hy => by
    dsimp [lift]; rw [dif_pos hy]; exact (hex_lift y hy).choose_spec.1
  have hlift_pi : ∀ y ∈ B, pi (lift y) = y := fun y hy => by
    dsimp [lift]; rw [dif_pos hy]; exact (hex_lift y hy).choose_spec.2
  have hlift_inj : ∀ y1 ∈ B, ∀ y2 ∈ B, lift y1 = lift y2 → y1 = y2 := fun y1 h1 y2 h2 heq => by
    have := congrArg pi heq; rwa [hlift_pi y1 h1, hlift_pi y2 h2] at this
  rcases hColl with ⟨a, haB, S1, hS1, S2, hS2, S3, hS3, hne12, hne13, hne23, hsum12, hsum13⟩
  have lift_sub : ∀ U : Finset V210, U ⊆ B.erase a → U.image lift ⊆ A.erase (lift a) := by
    intro U hU x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hyE := hU hy
    rw [Finset.mem_erase] at hyE
    exact Finset.mem_erase.mpr ⟨fun heq => hyE.1 (hlift_inj y hyE.2 a haB heq), hlift_mem y hyE.2⟩
  have lift_pi_sum : ∀ U : Finset V210, U ⊆ B.erase a →
      pi (∑ x ∈ U.image lift, (x - lift a)) = ∑ y ∈ U, (y - a) := by
    intro U hU
    rw [Finset.sum_image (fun y1 h1 y2 h2 heq =>
      hlift_inj y1 (Finset.mem_of_mem_erase (hU h1)) y2 (Finset.mem_of_mem_erase (hU h2)) heq)]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    rw [map_sub, hlift_pi y (Finset.mem_of_mem_erase (hU hy)), hlift_pi a haB]
  have lift_ne : ∀ U V : Finset V210, U ⊆ B.erase a → V ⊆ B.erase a → U ≠ V →
      U.image lift ≠ V.image lift := by
    intro U V hU hV hne heq
    apply hne
    ext y
    constructor
    · intro hy
      have : lift y ∈ V.image lift := by rw [← heq]; exact Finset.mem_image_of_mem lift hy
      rcases Finset.mem_image.mp this with ⟨z, hz, hfz⟩
      rwa [hlift_inj z (Finset.mem_of_mem_erase (hV hz)) y (Finset.mem_of_mem_erase (hU hy)) hfz] at hz
    · intro hy
      have : lift y ∈ U.image lift := by rw [heq]; exact Finset.mem_image_of_mem lift hy
      rcases Finset.mem_image.mp this with ⟨z, hz, hfz⟩
      rwa [hlift_inj z (Finset.mem_of_mem_erase (hU hz)) y (Finset.mem_of_mem_erase (hV hy)) hfz] at hz
  let L1 := S1.image lift
  let L2 := S2.image lift
  let L3 := S3.image lift
  let v1 := ∑ x ∈ L1, (x - lift a)
  let v2 := ∑ x ∈ L2, (x - lift a)
  let v3 := ∑ x ∈ L3, (x - lift a)
  have h12 : pi v2 = pi v1 := by
    dsimp [v1, v2, L1, L2]; rw [lift_pi_sum S1 hS1, lift_pi_sum S2 hS2, hsum12]
  have h13 : pi v3 = pi v1 := by
    dsimp [v1, v3, L1, L3]; rw [lift_pi_sum S1 hS1, lift_pi_sum S3 hS3, hsum13]
  rcases (pi_eq_iff v2 v1).mp h12 with e12 | e12
  · exact ⟨lift a, hlift_mem a haB, L1, lift_sub S1 hS1, L2, lift_sub S2 hS2,
      lift_ne S1 S2 hS1 hS2 hne12, e12.symm⟩
  · rcases (pi_eq_iff v3 v1).mp h13 with e13 | e13
    · exact ⟨lift a, hlift_mem a haB, L1, lift_sub S1 hS1, L3, lift_sub S3 hS3,
        lift_ne S1 S3 hS1 hS3 hne13, e13.symm⟩
    · exact ⟨lift a, hlift_mem a haB, L2, lift_sub S2 hS2, L3, lift_sub S3 hS3,
        lift_ne S2 S3 hS2 hS3 hne23, e12.trans e13.symm⟩

private lemma coll420_of_coll105 {A : Finset V420} (hcard : A.card = 9)
    (h0A : (0 : V420) ∈ A) (hB9 : (A.image pi).card = 9)
    (h105 : (105 : V210) ∈ (A.image pi).erase 0)
    (hXY : ∃ X ⊆ ((A.image pi).erase 0).erase 105,
      ∃ Y ⊆ ((A.image pi).erase 0).erase 105,
      (∑ x ∈ X, x) - (∑ y ∈ Y, y) = (105 : V210)) : Coll420 A := by
  classical
  let B := A.image pi
  have hpi_inj : Set.InjOn pi (A : Set V420) :=
    Finset.injOn_of_card_image_eq (by rw [hB9, hcard])
  have hex_lift : ∀ y : V210, y ∈ B → ∃ x ∈ A, pi x = y := fun y hy => Finset.mem_image.mp hy
  let lift : V210 → V420 := fun y => if h : y ∈ B then (hex_lift y h).choose else 0
  have hlift_mem : ∀ y ∈ B, lift y ∈ A := fun y hy => by
    dsimp [lift]; rw [dif_pos hy]; exact (hex_lift y hy).choose_spec.1
  have hlift_pi : ∀ y ∈ B, pi (lift y) = y := fun y hy => by
    dsimp [lift]; rw [dif_pos hy]; exact (hex_lift y hy).choose_spec.2
  have hlift_inj : ∀ y1 ∈ B, ∀ y2 ∈ B, lift y1 = lift y2 → y1 = y2 := fun y1 h1 y2 h2 heq => by
    have := congrArg pi heq; rwa [hlift_pi y1 h1, hlift_pi y2 h2] at this
  have h105B : (105 : V210) ∈ B := Finset.mem_of_mem_erase h105
  let h := lift 105
  have hhA : h ∈ A := hlift_mem 105 h105B
  have hhpi : pi h = 105 := hlift_pi 105 h105B
  have hhne0 : h ≠ 0 := fun heq => by
    have := congrArg pi heq
    rw [hhpi, map_zero] at this
    exact (by decide : (105 : V210) ≠ 0) this
  have hh_cases : h = 105 ∨ h = 315 := by
    have : pi h = pi (105 : V420) := by rw [hhpi]; decide
    rcases (pi_eq_iff h 105).mp this with h1 | h2
    · exact Or.inl h1
    · right; rw [h2]; decide
  have hh_add210 : h + 210 = -h := by
    rcases hh_cases with h1 | h2
    · rw [h1]; decide
    · rw [h2]; decide
  rcases hXY with ⟨X0, hX0, Y0, hY0, hdiff0⟩
  let X := X0 \ Y0
  let Y := Y0 \ X0
  have hXsub : X ⊆ (B.erase 0).erase 105 := Finset.Subset.trans Finset.sdiff_subset hX0
  have hYsub : Y ⊆ (B.erase 0).erase 105 := Finset.Subset.trans Finset.sdiff_subset hY0
  have hdiff : (∑ x ∈ X, x) - (∑ y ∈ Y, y) = (105 : V210) := by
    have h1 : (∑ x ∈ X, x) + (∑ x ∈ X0 ∩ Y0, x) = ∑ x ∈ X0, x :=
      sum_sdiff_add_inter X0 Y0 (fun x => x)
    have h2 : (∑ y ∈ Y, y) + (∑ y ∈ Y0 ∩ X0, y) = ∑ y ∈ Y0, y :=
      sum_sdiff_add_inter Y0 X0 (fun x => x)
    rw [Finset.inter_comm] at h2
    rw [← h1, ← h2] at hdiff0
    simpa [add_sub_add_right_eq_sub] using hdiff0
  let XL := X.image lift
  let YL := Y.image lift
  have hsubAe : ∀ U : Finset V210, U ⊆ (B.erase 0).erase 105 → U.image lift ⊆ A.erase 0 := by
    intro U hU x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hy1 := hU hy
    have hy2 := Finset.mem_of_mem_erase hy1
    refine Finset.mem_erase.mpr ⟨?_, hlift_mem y (Finset.mem_of_mem_erase hy2)⟩
    intro heq
    have := congrArg pi heq
    rw [hlift_pi y (Finset.mem_of_mem_erase hy2), map_zero] at this
    exact (Finset.mem_erase.mp hy2).1 this
  have hnot_h : ∀ U : Finset V210, U ⊆ (B.erase 0).erase 105 → h ∉ U.image lift := by
    intro U hU hmem
    rcases Finset.mem_image.mp hmem with ⟨y, hy, hyEq⟩
    have hy1 := hU hy
    have hyB := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy1)
    have : y = 105 := by
      have := congrArg pi hyEq
      rwa [hlift_pi y hyB, hhpi] at this
    exact (Finset.mem_erase.mp hy1).1 this
  have hpi_sum : ∀ U : Finset V210, U ⊆ (B.erase 0).erase 105 →
      pi (∑ x ∈ U.image lift, x) = ∑ y ∈ U, y := by
    intro U hU
    rw [Finset.sum_image (fun y1 h1 y2 h2 heq =>
      hlift_inj y1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hU h1)))
        y2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hU h2))) heq)]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun y hy =>
      hlift_pi y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hU hy))))
  have hpi_delta : pi ((∑ x ∈ XL, x) - (∑ y ∈ YL, y)) = pi h := by
    rw [map_sub, hpi_sum X hXsub, hpi_sum Y hYsub, hdiff, hhpi]
  have hh_in_Ae : h ∈ A.erase 0 := Finset.mem_erase.mpr ⟨hhne0, hhA⟩
  rcases (pi_eq_iff _ _).mp hpi_delta with hEq | h210
  · refine ⟨0, h0A, XL, hsubAe X hXsub, insert h YL, Finset.insert_subset hh_in_Ae (hsubAe Y hYsub), ?_, ?_⟩
    · intro heq
      have hmem : h ∈ XL := by rw [heq]; exact Finset.mem_insert_self h YL
      exact hnot_h X hXsub hmem
    · simp only [sub_zero]
      rw [Finset.sum_insert (hnot_h Y hYsub)]
      calc ∑ x ∈ XL, x = ((∑ x ∈ XL, x) - (∑ y ∈ YL, y)) + ∑ y ∈ YL, y := by ring
        _ = h + ∑ y ∈ YL, y := by rw [hEq]
  · refine ⟨0, h0A, insert h XL, Finset.insert_subset hh_in_Ae (hsubAe X hXsub), YL, hsubAe Y hYsub, ?_, ?_⟩
    · intro heq
      have hmem : h ∈ YL := by rw [← heq]; exact Finset.mem_insert_self h XL
      exact hnot_h Y hYsub hmem
    · simp only [sub_zero]
      rw [Finset.sum_insert (hnot_h X hXsub)]
      have h210' : (∑ x ∈ XL, x) - (∑ y ∈ YL, y) = -h := h210.trans hh_add210
      calc h + ∑ x ∈ XL, x = h + (((∑ x ∈ XL, x) - (∑ y ∈ YL, y)) + ∑ y ∈ YL, y) := by ring
        _ = h + (-h + ∑ y ∈ YL, y) := by rw [h210']
        _ = ∑ y ∈ YL, y := by ring

private lemma coll3_unit_scale (u : V210ˣ) {B : Finset V210}
    (h : Coll3 (B.image (fun x => (u : V210) * x))) : Coll3 B := by
  classical
  let f : V210 → V210 := fun x => (u : V210) * x
  let g : V210 → V210 := fun x => (u⁻¹ : V210ˣ) * x
  have hfg : ∀ x, g (f x) = x := fun x => by
    dsimp [f, g]; rw [← mul_assoc]; simp
  have hgf : ∀ x, f (g x) = x := fun x => by
    dsimp [f, g]; rw [← mul_assoc]; simp
  have hginj : Function.Injective g := fun x y hxy => by
    have := congrArg f hxy; rwa [hgf, hgf] at this
  rcases h with ⟨a', ha', S1', hS1', S2', hS2', S3', hS3', hne12, hne13, hne23, hsum12, hsum13⟩
  rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
  have hsub : ∀ U' : Finset V210, U' ⊆ (B.image f).erase (f a) → U'.image g ⊆ B.erase a := by
    intro U' hU' x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hyE := hU' hy
    rw [Finset.mem_erase] at hyE
    rcases Finset.mem_image.mp hyE.2 with ⟨z, hz, rfl⟩
    rw [hfg]
    exact Finset.mem_erase.mpr ⟨fun hza => hyE.1 (by rw [hza]), hz⟩
  have hne : ∀ U' V' : Finset V210, U' ≠ V' → U'.image g ≠ V'.image g := by
    intro U' V' hneq heq
    apply hneq
    ext y
    constructor
    · intro hy
      have : g y ∈ V'.image g := by rw [← heq]; exact Finset.mem_image_of_mem g hy
      rcases Finset.mem_image.mp this with ⟨z, hz, hgz⟩
      rwa [hginj hgz] at hz
    · intro hy
      have : g y ∈ U'.image g := by rw [heq]; exact Finset.mem_image_of_mem g hy
      rcases Finset.mem_image.mp this with ⟨z, hz, hgz⟩
      rwa [hginj hgz] at hz
  have hsum : ∀ U' : Finset V210,
      (∑ x ∈ U'.image g, (x - a)) = (u⁻¹ : V210ˣ) * (∑ y ∈ U', (y - f a)) := by
    intro U'
    rw [Finset.sum_image (fun x _ y _ hxy => hginj hxy), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    dsimp [f, g]
    rw [mul_sub, ← mul_assoc]
    simp
  exact ⟨a, ha, S1'.image g, hsub S1' hS1', S2'.image g, hsub S2' hS2', S3'.image g, hsub S3' hS3',
    hne S1' S2' hne12, hne S1' S3' hne13, hne S2' S3' hne23,
    by rw [hsum S1', hsum S2', hsum12], by rw [hsum S1', hsum S3', hsum13]⟩

private lemma unit_scale_even210 (e : V210) (he0 : e ≠ 0) (heven : e.val % 2 = 0) :
    ∃ (u : V210ˣ) (d : ℕ), d ∈ ({1, 3, 5, 7, 15, 21, 35} : Finset ℕ) ∧
      (u : V210) * e = ((2 * d : ℕ) : V210) := by
  obtain ⟨g, hg_dvd, _, ⟨v, rfl⟩, he_eq⟩ := ZMod.eq_unit_mul_divisor e
  have hgv : e.val.gcd 210 = g := by
    have hmul : ((v : V210) * (g : V210)).val.gcd 210 = ((g : V210)).val.gcd 210 := by
      rw [ZMod.val_mul]
      have hmod : ((v : V210).val * (g : V210).val) % 210 ≡ (v : V210).val * (g : V210).val [MOD 210] := by
        simp [Nat.ModEq]
      rw [Nat.ModEq.gcd_eq hmod]
      exact Nat.Coprime.gcd_mul_left_cancel _ (ZMod.val_coe_unit_coprime v)
    rw [he_eq, hmul, ZMod.val_natCast]
    have hmod : g % 210 ≡ g [MOD 210] := by simp [Nat.ModEq]
    rw [Nat.ModEq.gcd_eq hmod, Nat.gcd_eq_left hg_dvd]
  have h2dvd : 2 ∣ g := by
    rw [← hgv]
    exact Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero heven) (by decide : 2 ∣ 210)
  have hglt : g < 210 := by
    have hle : g ≤ 210 := Nat.le_of_dvd (by decide) hg_dvd
    by_contra hge
    have hgeq : g = 210 := by omega
    apply he0
    rw [he_eq, hgeq, show ((210 : ℕ) : V210) = 0 by decide, mul_zero]
  rcases h2dvd with ⟨d, rfl⟩
  have hd_dvd : d ∣ 105 := by
    rcases hg_dvd with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  have hd_lt : d < 105 := by omega
  have hd_mem : d ∈ ({1, 3, 5, 7, 15, 21, 35} : Finset ℕ) := by
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      apply he0
      rw [he_eq]; simp
    have hdec : ∀ n < 105, 0 < n → n ∣ 105 → n ∈ ({1, 3, 5, 7, 15, 21, 35} : Finset ℕ) := by decide
    exact hdec d hd_lt hd_pos hd_dvd
  refine ⟨v⁻¹, d, hd_mem, ?_⟩
  rw [he_eq, ← mul_assoc]
  simp

private lemma unit_val_mod2 (u : V210ˣ) : (u : V210).val % 2 = 1 := by
  have hcop : Nat.Coprime (u : V210).val 210 := ZMod.val_coe_unit_coprime u
  have hcop2 : Nat.Coprime (u : V210).val 2 := hcop.coprime_dvd_right (by decide : 2 ∣ 210)
  have hndvd : ¬ 2 ∣ (u : V210).val := fun hd => by
    have := Nat.dvd_gcd hd (dvd_refl 2)
    rw [hcop2] at this
    omega
  omega

private lemma unit_mul_mod2 (u : V210ˣ) (x : V210) : ((u : V210) * x).val % 2 = x.val % 2 := by
  rw [ZMod.val_mul]
  have hu := unit_val_mod2 u
  have h1 : ((u : V210).val * x.val % 210) % 2 = ((u : V210).val * x.val) % 2 := by omega
  rw [h1, Nat.mul_mod, hu, one_mul, Nat.mod_mod]

def H1 : Prop :=
  ∀ B : Finset (ZMod 210), B.card = 8 → (0 : ZMod 210) ∈ B →
    (B.filter (fun x => x.val % 2 = 0)).card ≤ 4 →
    (∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x)) →
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H2 : Prop :=
  ∀ O : Finset (ZMod 210), O.card = 8 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 105 ≠ 1) →
    (∃ a ∈ insert (0 : ZMod 210) O,
      ∃ S1 ⊆ (insert (0 : ZMod 210) O).erase a,
      ∃ S2 ⊆ (insert (0 : ZMod 210) O).erase a,
      ∃ S3 ⊆ (insert (0 : ZMod 210) O).erase a,
      S1 ≠ S2 ∧ S1 ≠ S3 ∧ S2 ≠ S3 ∧
      (∑ x ∈ S1, (x - a)) = ∑ x ∈ S2, (x - a) ∧
      (∑ x ∈ S1, (x - a)) = ∑ x ∈ S3, (x - a)) ∨
    ((105 : ZMod 210) ∈ O ∧
      ∃ X ⊆ O.erase 105, ∃ Y ⊆ O.erase 105,
        (∑ x ∈ X, x) - (∑ y ∈ Y, y) = (105 : ZMod 210))

def H3 : Prop :=
  ∀ d ∈ ({1, 3, 5, 7, 15, 21, 35} : Finset ℕ),
    ∀ O : Finset (ZMod 210), O.card = 7 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 105 ≠ 1 ∧
      (x - ((2 * d : ℕ) : ZMod 210)).val.gcd 105 ≠ 1) →
    ∃ a ∈ insert (0 : ZMod 210) (insert ((2 * d : ℕ) : ZMod 210) O),
      ∃ S1 ⊆ (insert (0 : ZMod 210) (insert ((2 * d : ℕ) : ZMod 210) O)).erase a,
      ∃ S2 ⊆ (insert (0 : ZMod 210) (insert ((2 * d : ℕ) : ZMod 210) O)).erase a,
      ∃ S3 ⊆ (insert (0 : ZMod 210) (insert ((2 * d : ℕ) : ZMod 210) O)).erase a,
      S1 ≠ S2 ∧ S1 ≠ S3 ∧ S2 ≠ S3 ∧
      (∑ x ∈ S1, (x - a)) = ∑ x ∈ S2, (x - a) ∧
      (∑ x ∈ S1, (x - a)) = ∑ x ∈ S3, (x - a)

def H4 : Prop :=
  ∀ B : Finset (ZMod 210), B.card = 9 → (0 : ZMod 210) ∈ B →
    3 ≤ (B.filter (fun x => x.val % 2 = 0)).card →
    (B.filter (fun x => x.val % 2 = 0)).card ≤ 4 →
    (∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x)) →
    ∃ a ∈ B, ∃ S1 ⊆ B.erase a, ∃ S2 ⊆ B.erase a, ∃ S3 ⊆ B.erase a,
      S1 ≠ S2 ∧ S1 ≠ S3 ∧ S2 ≠ S3 ∧
      (∑ x ∈ S1, (x - a)) = ∑ x ∈ S2, (x - a) ∧
      (∑ x ∈ S1, (x - a)) = ∑ x ∈ S3, (x - a)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1.H1 := by
  classical
  intro h1 h2 h3 h4 b _hb A hcard h0 h3A _hbA hn
  -- Normalize parity in ZMod 420 via x |-> 3 - x so |(A'.image pi).filter Even| <= 4
  have hnorm : ∀ A' : Finset V420, A'.card = 9 → (0 : V420) ∈ A' → (3 : V420) ∈ A' →
      ((A'.image pi).filter (fun x => x.val % 2 = 0)).card ≤ 4 →
      (∀ x ∈ A', ∀ y ∈ A', ¬ IsUnit (y - x)) → Coll420 A' := by
    intro A' hcard' h0' h3' hEv4 hn'
    let B := A'.image pi
    have h0B : (0 : V210) ∈ B := Finset.mem_image.mpr ⟨0, h0', map_zero pi⟩
    have h3B : (3 : V210) ∈ B := Finset.mem_image.mpr ⟨3, h3', by decide⟩
    have hnB : ∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x) := by
      intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
      rw [← map_sub]
      exact nonunit_pi (hn' x' hx' y' hy')
    have hBle9 : B.card ≤ 9 := (Finset.card_image_le).trans (le_of_eq hcard')
    by_cases hB7 : B.card ≤ 7
    · exact coll420_of_card_le_seven hcard' hB7
    · by_cases hB8 : B.card = 8
      · exact coll420_of_card_eight hcard' hB8 (h1 B hB8 h0B hEv4 hnB)
      · have hB9 : B.card = 9 := by omega
        let E := B.filter (fun x => x.val % 2 = 0)
        have h0E : (0 : V210) ∈ E := Finset.mem_filter.mpr ⟨h0B, by decide⟩
        have hEge1 : 1 ≤ E.card := Finset.card_pos.mpr ⟨0, h0E⟩
        have hEle4 : E.card ≤ 4 := hEv4
        have hEcases : E.card = 1 ∨ E.card = 2 ∨ E.card = 3 ∨ E.card = 4 := by omega
        rcases hEcases with hE1 | hE2 | hE3 | hE4
        · -- |E| = 1: E = {0}, apply H2 to O = B.erase 0
          have hEeq : E = {0} := Finset.card_eq_one.mp hE1 |> fun ⟨e, he⟩ => by
            have h0in : (0 : V210) ∈ ({e} : Finset V210) := he ▸ h0E
            rw [Finset.mem_singleton] at h0in
            rw [he, h0in]
          let O := B.erase 0
          have hOcard : O.card = 8 := by rw [Finset.card_erase_of_mem h0B, hB9]
          have hOprop : ∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 105 ≠ 1 := by
            intro x hx
            have hxE := Finset.mem_erase.mp hx
            have hodd : x.val % 2 = 1 := by
              by_contra hne1
              have hev : x.val % 2 = 0 := by omega
              have : x ∈ E := Finset.mem_filter.mpr ⟨hxE.2, hev⟩
              rw [hEeq, Finset.mem_singleton] at this
              exact hxE.1 this
            have hn0 : ¬ IsUnit x := by
              simpa only [sub_zero] using hnB 0 h0B x hxE.2
            exact ⟨hodd, nonunit_210_gcd105 hodd hn0⟩
          have hBins : insert (0 : V210) O = B := Finset.insert_erase h0B
          rcases h2 O hOcard hOprop with hc3 | ⟨h105O, hXY⟩
          · rw [hBins] at hc3
            exact coll420_of_coll3 hcard' hB9 hc3
          · exact coll420_of_coll105 hcard' h0' hB9 h105O hXY
        · -- |E| = 2: E = {0, e}, scale by u in (ZMod 210)* so u*e = 2*d, apply H3
          have hEe_card : (E.erase 0).card = 1 := by rw [Finset.card_erase_of_mem h0E, hE2]
          obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hEe_card
          have he_in : e ∈ E.erase 0 := by rw [he_eq]; exact Finset.mem_singleton_self e
          have he_ne0 : e ≠ 0 := (Finset.mem_erase.mp he_in).1
          have heE : e ∈ E := (Finset.mem_erase.mp he_in).2
          have he_even : e.val % 2 = 0 := (Finset.mem_filter.mp heE).2
          have hEeq : E = {0, e} := by
            have := Finset.insert_erase h0E
            rw [he_eq] at this
            exact this.symm
          obtain ⟨u, d, hd_mem, hue⟩ := unit_scale_even210 e he_ne0 he_even
          let B' := B.image (fun x => (u : V210) * x)
          let e' : V210 := ((2 * d : ℕ) : V210)
          have hu_inj : Function.Injective (fun x : V210 => (u : V210) * x) := fun x y hxy => by
            have := congrArg (fun z : V210 => ((u⁻¹ : V210ˣ) : V210) * z) hxy
            simpa [← mul_assoc] using this
          have hB'card : B'.card = 9 := (Finset.card_image_of_injective B hu_inj).trans hB9
          have h0B' : (0 : V210) ∈ B' := Finset.mem_image.mpr ⟨0, h0B, mul_zero _⟩
          have he'B' : e' ∈ B' := Finset.mem_image.mpr ⟨e, (Finset.mem_filter.mp heE).1, hue⟩
          have he'ne0 : e' ≠ 0 := by
            dsimp only [e']
            rw [← hue]; intro h0u
            apply he_ne0
            have := congrArg (fun z : V210 => ((u⁻¹ : V210ˣ) : V210) * z) h0u
            simpa [← mul_assoc] using this
          let O' := (B'.erase 0).erase e'
          have hO'card : O'.card = 7 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he'ne0, he'B'⟩),
              Finset.card_erase_of_mem h0B', hB'card]
          have hB'eq : B' = insert (0 : V210) (insert e' O') := by
            rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨he'ne0, he'B'⟩), Finset.insert_erase h0B']
          have hnB' : ∀ x ∈ B', ∀ y ∈ B', ¬ IsUnit (y - x) := by
            intro x hx y hy hunit
            rcases Finset.mem_image.mp hx with ⟨x0, hx0, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨y0, hy0, rfl⟩
            apply hnB x0 hx0 y0 hy0
            have hmul : (u : V210) * (y0 - x0) = (u : V210) * y0 - (u : V210) * x0 := by ring
            rw [← hmul] at hunit
            have := (u⁻¹).isUnit.mul hunit
            simpa only [← mul_assoc, Units.inv_mul, one_mul] using this
          have hO'prop : ∀ x ∈ O', x.val % 2 = 1 ∧ x.val.gcd 105 ≠ 1 ∧
              (x - e').val.gcd 105 ≠ 1 := by
            intro x hx
            have hx1 := Finset.mem_erase.mp hx
            have hx2 := Finset.mem_erase.mp hx1.2
            have hxB' := hx2.2
            rcases Finset.mem_image.mp hxB' with ⟨x0, hx0B, rfl⟩
            have hodd : ((u : V210) * x0).val % 2 = 1 := by
              rw [unit_mul_mod2]
              by_contra hne1
              have hev : x0.val % 2 = 0 := by omega
              have hx0E : x0 ∈ E := Finset.mem_filter.mpr ⟨hx0B, hev⟩
              rw [hEeq, Finset.mem_insert, Finset.mem_singleton] at hx0E
              rcases hx0E with rfl | rfl
              · exact hx2.1 (mul_zero _)
              · exact hx1.1 hue
            have hgcd0 : ((u : V210) * x0).val.gcd 105 ≠ 1 :=
              nonunit_210_gcd105 hodd (by simpa only [sub_zero] using hnB' 0 h0B' _ hxB')
            have he'ev : e'.val % 2 = 0 := by
              dsimp only [e']
              rw [← hue, unit_mul_mod2]; exact he_even
            have hodd_sub : ((u : V210) * x0 - e').val % 2 = 1 := odd_sub_even_odd hodd he'ev
            have hgcde : ((u : V210) * x0 - e').val.gcd 105 ≠ 1 :=
              nonunit_210_gcd105 hodd_sub (hnB' e' he'B' _ hxB')
            exact ⟨hodd, hgcd0, hgcde⟩
          have hc3' : Coll3 B' := by
            rw [hB'eq]
            exact h3 d hd_mem O' hO'card hO'prop
          exact coll420_of_coll3 hcard' hB9 (coll3_unit_scale u hc3')
        · -- |E| = 3
          exact coll420_of_coll3 hcard' hB9 (h4 B hB9 h0B (show 3 ≤ E.card by omega) hEv4 hnB)
        · -- |E| = 4
          exact coll420_of_coll3 hcard' hB9 (h4 B hB9 h0B (show 3 ≤ E.card by omega) hEv4 hnB)
  by_cases hEv : ((A.image pi).filter (fun x => x.val % 2 = 0)).card ≤ 4
  · exact hnorm A hcard h0 h3A hEv hn
  · let f : V420 → V420 := fun x => 3 - x
    have hfinv : ∀ x, f (f x) = x := fun x => by dsimp [f]; ring
    have hfinj : Function.Injective f := fun x y hxy => by
      have := congrArg f hxy; rwa [hfinv, hfinv] at this
    let A' := A.image f
    have hcard' : A'.card = 9 := (Finset.card_image_of_injective A hfinj).trans hcard
    have h0' : (0 : V420) ∈ A' := Finset.mem_image.mpr ⟨3, h3A, by dsimp [f]; ring⟩
    have h3' : (3 : V420) ∈ A' := Finset.mem_image.mpr ⟨0, h0, by dsimp [f]; ring⟩
    have hn' : ∀ x ∈ A', ∀ y ∈ A', ¬ IsUnit (y - x) := by
      intro x hx y hy hunit
      rcases Finset.mem_image.mp hx with ⟨x0, hx0, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨y0, hy0, rfl⟩
      apply hn x0 hx0 y0 hy0
      have hneg : f y0 - f x0 = -(y0 - x0) := by dsimp [f]; ring
      rw [hneg] at hunit
      rcases hunit with ⟨w, hw⟩
      exact ⟨-w, by simp [hw]⟩
    have hEv' : ((A'.image pi).filter (fun x => x.val % 2 = 0)).card ≤ 4 := by
      let g : V210 → V210 := fun y => 3 - y
      have hginv : ∀ y, g (g y) = y := fun y => by dsimp [g]; ring
      have hginj : Function.Injective g := fun x y hxy => by
        have := congrArg g hxy; rwa [hginv, hginv] at this
      have himg : A'.image pi = (A.image pi).image g := by
        ext y
        simp only [A', Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨pi x, ⟨x, hx, rfl⟩, by dsimp [f, g]; rw [map_sub]; rfl⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨f x, ⟨x, hx, rfl⟩, by dsimp [f, g]; rw [map_sub]; rfl⟩
      rw [himg]
      have hfil : ((A.image pi).image g).filter (fun x => x.val % 2 = 0) =
          ((A.image pi).filter (fun x => ¬ x.val % 2 = 0)).image g := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, hmod⟩
          refine ⟨z, ⟨hz, ?_⟩, rfl⟩
          have hfl := flip3_val_mod2 z
          change (g z).val % 2 = 1 - z.val % 2 at hfl
          omega
        · rintro ⟨z, ⟨hz, hne0⟩, rfl⟩
          refine ⟨⟨z, hz, rfl⟩, ?_⟩
          have hfl := flip3_val_mod2 z
          change (g z).val % 2 = 1 - z.val % 2 at hfl
          omega
      rw [hfil, Finset.card_image_of_injective _ hginj]
      have hadd := Finset.card_filter_add_card_filter_not
        (s := A.image pi) (p := fun x : V210 => x.val % 2 = 0)
      have hle9 : (A.image pi).card ≤ 9 := (Finset.card_image_le).trans (le_of_eq hcard)
      omega
    exact coll420_of_flip3 (hnorm A' hcard' h0' h3' hEv' hn')

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1
