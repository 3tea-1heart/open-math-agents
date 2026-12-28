import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-
Even-count and multiplicative normal-form reduction of the duplicate-fiber
ZMod 210 branch Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H3.R1.H1.R1.H1.

Splits |B| = 8 (with 0 in B and 1 <= |E(B)| <= 4) into:
- H1: |E(B)| = 1 (E = {0}, |O| = 7 odd elements with gcd(x, 105) > 1);
- H2: |E(B)| = 2, normalized via (ZMod 210)* to E = {0, 2d} for d in {1,3,5,7,15,21,35};
- H3: |E(B)| = 3;
- H4: |E(B)| = 4.
-/

open Finset

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1

private abbrev V210 := ZMod 210

private def Coll2 (B : Finset V210) : Prop :=
  ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
    (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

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
    have hdiv : d ∈ Nat.divisors 105 := Nat.mem_divisors.mpr ⟨hd_dvd, by decide⟩
    have heq : Nat.divisors 105 = ({1, 3, 5, 7, 15, 21, 35, 105} : Finset ℕ) := by decide
    rw [heq] at hdiv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv ⊢
    omega
  refine ⟨v⁻¹, d, hd_mem, ?_⟩
  rw [he_eq, ← mul_assoc]
  simp

private lemma coll2_unit_scale (u : V210ˣ) {B : Finset V210}
    (h : Coll2 (B.image (fun x => (u : V210) * x))) : Coll2 B := by
  classical
  let f : V210 → V210 := fun x => (u : V210) * x
  let g : V210 → V210 := fun x => ((u⁻¹ : V210ˣ) : V210) * x
  have hgf : ∀ x, g (f x) = x := fun x => by dsimp [f, g]; rw [← mul_assoc]; simp
  have hfg : ∀ x, f (g x) = x := fun x => by dsimp [f, g]; rw [← mul_assoc]; simp
  have hginj : Function.Injective g := fun x y hxy => by
    have := congrArg f hxy; rwa [hfg, hfg] at this
  rcases h with ⟨a', ha', S', hS', T', hT', hne, hsum⟩
  rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
  have hsub : ∀ U' : Finset V210, U' ⊆ (B.image f).erase (f a) → U'.image g ⊆ B.erase a := by
    intro U' hU' x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hyE := hU' hy
    rw [Finset.mem_erase] at hyE
    rcases Finset.mem_image.mp hyE.2 with ⟨z, hz, rfl⟩
    rw [hgf]
    exact Finset.mem_erase.mpr ⟨fun hza => hyE.1 (by rw [hza]), hz⟩
  have hne' : S'.image g ≠ T'.image g := by
    intro heq
    apply hne
    ext y
    constructor
    · intro hy
      have : g y ∈ T'.image g := by rw [← heq]; exact Finset.mem_image_of_mem g hy
      rcases Finset.mem_image.mp this with ⟨z, hz, hgz⟩
      rwa [hginj hgz] at hz
    · intro hy
      have : g y ∈ S'.image g := by rw [heq]; exact Finset.mem_image_of_mem g hy
      rcases Finset.mem_image.mp this with ⟨z, hz, hgz⟩
      rwa [hginj hgz] at hz
  have hsum_eq : ∀ U' : Finset V210,
      (∑ x ∈ U'.image g, (x - a)) = ((u⁻¹ : V210ˣ) : V210) * (∑ y ∈ U', (y - f a)) := by
    intro U'
    rw [Finset.sum_image (fun x _ y _ hxy => hginj hxy), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    dsimp [f, g]
    rw [mul_sub, ← mul_assoc]
    simp
  exact ⟨a, ha, S'.image g, hsub S' hS', T'.image g, hsub T' hT', hne',
    by rw [hsum_eq S', hsum_eq T', hsum]⟩

def H1 : Prop :=
  ∀ O : Finset (ZMod 210), O.card = 7 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 105 ≠ 1) →
    ∃ a ∈ insert (0 : ZMod 210) O,
      ∃ S ⊆ (insert (0 : ZMod 210) O).erase a,
      ∃ T ⊆ (insert (0 : ZMod 210) O).erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H2 : Prop :=
  ∀ d ∈ ({1, 3, 5, 7, 15, 21, 35} : Finset ℕ),
    ∀ O : Finset (ZMod 210), O.card = 6 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 105 ≠ 1 ∧
      (x - ((2 * d : ℕ) : ZMod 210)).val.gcd 105 ≠ 1) →
    ∃ a ∈ insert (0 : ZMod 210) (insert ((2 * d : ℕ) : ZMod 210) O),
      ∃ S ⊆ (insert (0 : ZMod 210) (insert ((2 * d : ℕ) : ZMod 210) O)).erase a,
      ∃ T ⊆ (insert (0 : ZMod 210) (insert ((2 * d : ℕ) : ZMod 210) O)).erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H3 : Prop :=
  ∀ B : Finset (ZMod 210), B.card = 8 → (0 : ZMod 210) ∈ B →
    (B.filter (fun x => x.val % 2 = 0)).card = 3 →
    (∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x)) →
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H4 : Prop :=
  ∀ B : Finset (ZMod 210), B.card = 8 → (0 : ZMod 210) ∈ B →
    (B.filter (fun x => x.val % 2 = 0)).card = 4 →
    (∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x)) →
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 h4 B hB8 h0B hEv4 hnB
  let E := B.filter (fun x => x.val % 2 = 0)
  have h0E : (0 : V210) ∈ E := Finset.mem_filter.mpr ⟨h0B, by decide⟩
  have hEge1 : 1 ≤ E.card := Finset.card_pos.mpr ⟨0, h0E⟩
  have hEle4 : E.card ≤ 4 := hEv4
  have hEcases : E.card = 1 ∨ E.card = 2 ∨ E.card = 3 ∨ E.card = 4 := by omega
  rcases hEcases with hE1 | hE2 | hE3 | hE4
  · have hEeq : E = {0} := Finset.card_eq_one.mp hE1 |> fun ⟨e, he⟩ => by
      have h0in : (0 : V210) ∈ ({e} : Finset V210) := he ▸ h0E
      rw [Finset.mem_singleton] at h0in
      rw [he, h0in]
    let O := B.erase 0
    have hOcard : O.card = 7 := by rw [Finset.card_erase_of_mem h0B, hB8]
    have hOprop : ∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 105 ≠ 1 := by
      intro x hx
      have hxE := Finset.mem_erase.mp hx
      have hodd : x.val % 2 = 1 := by
        by_contra hne1
        have hev : x.val % 2 = 0 := by omega
        have : x ∈ E := Finset.mem_filter.mpr ⟨hxE.2, hev⟩
        rw [hEeq, Finset.mem_singleton] at this
        exact hxE.1 this
      have hn0 : ¬ IsUnit x := by simpa only [sub_zero] using hnB 0 h0B x hxE.2
      exact ⟨hodd, nonunit_210_gcd105 hodd hn0⟩
    have hBins : insert (0 : V210) O = B := Finset.insert_erase h0B
    rw [← hBins]
    exact h1 O hOcard hOprop
  · have hEe_card : (E.erase 0).card = 1 := by rw [Finset.card_erase_of_mem h0E, hE2]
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
    have hB'card : B'.card = 8 := (Finset.card_image_of_injective B hu_inj).trans hB8
    have h0B' : (0 : V210) ∈ B' := Finset.mem_image.mpr ⟨0, h0B, mul_zero _⟩
    have he'B' : e' ∈ B' := Finset.mem_image.mpr ⟨e, (Finset.mem_filter.mp heE).1, hue⟩
    have he'ne0 : e' ≠ 0 := by
      dsimp only [e']
      rw [← hue]; intro h0u
      apply he_ne0
      have := congrArg (fun z : V210 => ((u⁻¹ : V210ˣ) : V210) * z) h0u
      simpa [← mul_assoc] using this
    let O' := (B'.erase 0).erase e'
    have hO'card : O'.card = 6 := by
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
    have hc' : Coll2 B' := by
      rw [hB'eq]
      exact h2 d hd_mem O' hO'card hO'prop
    exact coll2_unit_scale u hc'
  · exact h3 B hB8 h0B hE3 hnB
  · exact h4 B hB8 h0B hE4 hnB

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1
