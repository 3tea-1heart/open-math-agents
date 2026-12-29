import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-
Parity and multiplicative normal-form reduction of modulus-390 capacity
target Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H2.

For any 9-element subset A of ZMod 390 with 0 in A and nonunit pairwise
differences:
- Any centered-sum collision (a, S, T) yields d = 390 over-capacity since
  390 / 390 = 1 < 2.
- If all 9 elements of A are even, all 2^8 = 256 centered subset sums at
  anchor 0 lie in 2 ZMod 390, exceeding capacity 390 / 2 = 195 directly.
- Otherwise A has at least one odd element; translating an odd element to 0
  when |E(A)| >= 5 reduces to 1 <= |E(A)| <= 4 with 0 in A.
- Splitting by |E(A)| in {1, 2, 3, 4} gives H1 (|E| = 1, E = {0}),
  H2 (|E| = 2, scaled by (ZMod 390)* to E = {0, 2d} for d in {1,3,5,13,15,39,65}),
  H3 (|E| = 3), and H4 (|E| = 4).
-/

open Finset

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1

private abbrev V390 := ZMod 390

private def Coll390 (A : Finset V390) : Prop :=
  ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a, S ≠ T ∧
    (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

private def OverCap390 (A : Finset V390) : Prop :=
  ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 390 ∧ ∃ r < d,
    390 / d < ((A.erase a).powerset.filter
      (fun S => (∑ x ∈ S, (x - a)).val % d = r)).card

private lemma overCap_of_coll {A : Finset V390} (h : Coll390 A) : OverCap390 A := by
  classical
  rcases h with ⟨a, ha, S, hS, T, hT, hne, hsum⟩
  let r := (∑ x ∈ S, (x - a)).val
  have hrlt : r < 390 := ZMod.val_lt _
  refine ⟨a, ha, 390, by decide, dvd_refl 390, r, hrlt, ?_⟩
  have hSmem : S ∈ (A.erase a).powerset.filter (fun U => (∑ x ∈ U, (x - a)).val % 390 = r) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, ?_⟩
    exact Nat.mod_eq_of_lt hrlt
  have hTmem : T ∈ (A.erase a).powerset.filter (fun U => (∑ x ∈ U, (x - a)).val % 390 = r) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT, ?_⟩
    rw [← hsum]
    exact Nat.mod_eq_of_lt hrlt
  have h2 : 2 ≤ ((A.erase a).powerset.filter (fun U => (∑ x ∈ U, (x - a)).val % 390 = r)).card := by
    have hsub : ({S, T} : Finset (Finset V390)) ⊆
        (A.erase a).powerset.filter (fun U => (∑ x ∈ U, (x - a)).val % 390 = r) := by
      intro U hU
      simp only [Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl
      · exact hSmem
      · exact hTmem
    calc 2 = ({S, T} : Finset (Finset V390)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  omega

private lemma val_sub_mod2 (x y : V390) : (x - y).val % 2 = (x.val + y.val) % 2 := by
  have hx := x.val_lt
  have hy := y.val_lt
  have hsub : (x - y).val = (x.val + 390 - y.val) % 390 := by
    have : x - y = (((x.val + 390 - y.val : ℕ) : V390)) := by
      have hle : y.val ≤ x.val + 390 := by omega
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        show ((390 : ℕ) : V390) = 0 by decide, add_zero]
    rw [this, ZMod.val_natCast]
  rw [hsub]
  omega

private lemma even_sum_mod2 (S : Finset V390) (he : ∀ x ∈ S, x.val % 2 = 0) :
    (∑ x ∈ S, x).val % 2 = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ZMod.val_add]
    have ha0 : a.val % 2 = 0 := he a (Finset.mem_insert_self a s)
    have hs0 : (∑ x ∈ s, x).val % 2 = 0 := ih (fun x hx => he x (Finset.mem_insert_of_mem hx))
    omega

private lemma overCap_of_all_even {A : Finset V390} (hcard : A.card = 9) (h0 : (0 : V390) ∈ A)
    (hall : ∀ x ∈ A, x.val % 2 = 0) : OverCap390 A := by
  classical
  refine ⟨0, h0, 2, by decide, by decide, 0, by decide, ?_⟩
  have hfil : (A.erase 0).powerset.filter (fun S => (∑ x ∈ S, (x - 0)).val % 2 = 0) =
      (A.erase 0).powerset := by
    apply Finset.filter_true_of_mem
    intro S hS
    simp only [sub_zero]
    exact even_sum_mod2 S (fun x hx => hall x (Finset.mem_of_mem_erase (Finset.mem_powerset.mp hS hx)))
  rw [hfil, Finset.card_powerset, Finset.card_erase_of_mem h0, hcard]
  decide

private lemma coll390_of_translate (t : V390) {A : Finset V390}
    (h : Coll390 (A.image (fun x => x - t))) : Coll390 A := by
  classical
  let f : V390 → V390 := fun x => x - t
  let g : V390 → V390 := fun x => x + t
  have hgf : ∀ x, g (f x) = x := fun x => by dsimp [f, g]; ring
  have hfg : ∀ x, f (g x) = x := fun x => by dsimp [f, g]; ring
  have hginj : Function.Injective g := fun x y hxy => by
    have := congrArg f hxy; rwa [hfg, hfg] at this
  rcases h with ⟨a', ha', S', hS', T', hT', hne, hsum⟩
  rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
  have hsub : ∀ U' : Finset V390, U' ⊆ (A.image f).erase (f a) → U'.image g ⊆ A.erase a := by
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
  have hsum_eq : ∀ U' : Finset V390, (∑ x ∈ U'.image g, (x - a)) = ∑ y ∈ U', (y - f a) := by
    intro U'
    rw [Finset.sum_image (fun x _ y _ hxy => hginj hxy)]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    dsimp [f, g]; ring
  exact ⟨a, ha, S'.image g, hsub S' hS', T'.image g, hsub T' hT', hne',
    by rw [hsum_eq S', hsum_eq T', hsum]⟩

private lemma coll390_of_unit_scale (u : V390ˣ) {A : Finset V390}
    (h : Coll390 (A.image (fun x => (u : V390) * x))) : Coll390 A := by
  classical
  let f : V390 → V390 := fun x => (u : V390) * x
  let g : V390 → V390 := fun x => ((u⁻¹ : V390ˣ) : V390) * x
  have hgf : ∀ x, g (f x) = x := fun x => by dsimp [f, g]; rw [← mul_assoc]; simp
  have hfg : ∀ x, f (g x) = x := fun x => by dsimp [f, g]; rw [← mul_assoc]; simp
  have hginj : Function.Injective g := fun x y hxy => by
    have := congrArg f hxy; rwa [hfg, hfg] at this
  rcases h with ⟨a', ha', S', hS', T', hT', hne, hsum⟩
  rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
  have hsub : ∀ U' : Finset V390, U' ⊆ (A.image f).erase (f a) → U'.image g ⊆ A.erase a := by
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
  have hsum_eq : ∀ U' : Finset V390,
      (∑ x ∈ U'.image g, (x - a)) = ((u⁻¹ : V390ˣ) : V390) * (∑ y ∈ U', (y - f a)) := by
    intro U'
    rw [Finset.sum_image (fun x _ y _ hxy => hginj hxy), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    dsimp [f, g]
    rw [mul_sub, ← mul_assoc]
    simp
  exact ⟨a, ha, S'.image g, hsub S' hS', T'.image g, hsub T' hT', hne',
    by rw [hsum_eq S', hsum_eq T', hsum]⟩

private lemma nonunit_390_gcd195 {x : V390} (hodd : x.val % 2 = 1) (hn : ¬ IsUnit x) :
    x.val.gcd 195 ≠ 1 := by
  intro hcop
  apply hn
  have hcop2 : Nat.Coprime x.val 2 := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by omega)
  have h390 : Nat.Coprime x.val 390 := by
    have : Nat.Coprime x.val (2 * 195) := hcop2.mul_right hcop
    simpa using this
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val 390).mpr h390

private lemma unit_val_mod2 (u : V390ˣ) : (u : V390).val % 2 = 1 := by
  have hcop : Nat.Coprime (u : V390).val 390 := ZMod.val_coe_unit_coprime u
  have hcop2 : Nat.Coprime (u : V390).val 2 := hcop.coprime_dvd_right (by decide : 2 ∣ 390)
  have hndvd : ¬ 2 ∣ (u : V390).val := fun hd => by
    have := Nat.dvd_gcd hd (dvd_refl 2)
    rw [hcop2] at this
    omega
  omega

private lemma unit_mul_mod2 (u : V390ˣ) (x : V390) : ((u : V390) * x).val % 2 = x.val % 2 := by
  rw [ZMod.val_mul]
  have hu := unit_val_mod2 u
  have h1 : ((u : V390).val * x.val % 390) % 2 = ((u : V390).val * x.val) % 2 := by omega
  rw [h1, Nat.mul_mod, hu, one_mul, Nat.mod_mod]

private lemma unit_scale_even390 (e : V390) (he0 : e ≠ 0) (heven : e.val % 2 = 0) :
    ∃ (u : V390ˣ) (d : ℕ), d ∈ ({1, 3, 5, 13, 15, 39, 65} : Finset ℕ) ∧
      (u : V390) * e = ((2 * d : ℕ) : V390) := by
  obtain ⟨g, hg_dvd, _, ⟨v, rfl⟩, he_eq⟩ := ZMod.eq_unit_mul_divisor e
  have hgv : e.val.gcd 390 = g := by
    have hmul : ((v : V390) * (g : V390)).val.gcd 390 = ((g : V390)).val.gcd 390 := by
      rw [ZMod.val_mul]
      have hmod : ((v : V390).val * (g : V390).val) % 390 ≡ (v : V390).val * (g : V390).val [MOD 390] := by
        simp [Nat.ModEq]
      rw [Nat.ModEq.gcd_eq hmod]
      exact Nat.Coprime.gcd_mul_left_cancel _ (ZMod.val_coe_unit_coprime v)
    rw [he_eq, hmul, ZMod.val_natCast]
    have hmod : g % 390 ≡ g [MOD 390] := by simp [Nat.ModEq]
    rw [Nat.ModEq.gcd_eq hmod, Nat.gcd_eq_left hg_dvd]
  have h2dvd : 2 ∣ g := by
    rw [← hgv]
    exact Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero heven) (by decide : 2 ∣ 390)
  have hglt : g < 390 := by
    have hle : g ≤ 390 := Nat.le_of_dvd (by decide) hg_dvd
    by_contra hge
    have hgeq : g = 390 := by omega
    apply he0
    rw [he_eq, hgeq, show ((390 : ℕ) : V390) = 0 by decide, mul_zero]
  rcases h2dvd with ⟨d, rfl⟩
  have hd_dvd : d ∣ 195 := by
    rcases hg_dvd with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  have hd_lt : d < 195 := by omega
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    apply he0
    rw [he_eq]; simp
  have hd_mem : d ∈ ({1, 3, 5, 13, 15, 39, 65} : Finset ℕ) := by
    have hdiv : d ∈ Nat.divisors 195 := Nat.mem_divisors.mpr ⟨hd_dvd, by decide⟩
    have heq : Nat.divisors 195 = ({1, 3, 5, 13, 15, 39, 65, 195} : Finset ℕ) := by decide
    rw [heq] at hdiv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv ⊢
    omega
  refine ⟨v⁻¹, d, hd_mem, ?_⟩
  rw [he_eq, ← mul_assoc]
  simp

def H1 : Prop :=
  ∀ O : Finset (ZMod 390), O.card = 8 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 195 ≠ 1) →
    ∃ a ∈ insert (0 : ZMod 390) O,
      ∃ S ⊆ (insert (0 : ZMod 390) O).erase a,
      ∃ T ⊆ (insert (0 : ZMod 390) O).erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H2 : Prop :=
  ∀ d ∈ ({1, 3, 5, 13, 15, 39, 65} : Finset ℕ),
    ∀ O : Finset (ZMod 390), O.card = 7 →
    (∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 195 ≠ 1 ∧
      (x - ((2 * d : ℕ) : ZMod 390)).val.gcd 195 ≠ 1) →
    ∃ a ∈ insert (0 : ZMod 390) (insert ((2 * d : ℕ) : ZMod 390) O),
      ∃ S ⊆ (insert (0 : ZMod 390) (insert ((2 * d : ℕ) : ZMod 390) O)).erase a,
      ∃ T ⊆ (insert (0 : ZMod 390) (insert ((2 * d : ℕ) : ZMod 390) O)).erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H3 : Prop :=
  ∀ B : Finset (ZMod 390), B.card = 9 → (0 : ZMod 390) ∈ B →
    (B.filter (fun x => x.val % 2 = 0)).card = 3 →
    (∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x)) →
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H4 : Prop :=
  ∀ B : Finset (ZMod 390), B.card = 9 → (0 : ZMod 390) ∈ B →
    (B.filter (fun x => x.val % 2 = 0)).card = 4 →
    (∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x)) →
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H2 := by
  classical
  intro h1 h2 h3 h4 A hcard h0 _hgen hn
  have hnorm : ∀ B : Finset V390, B.card = 9 → (0 : V390) ∈ B →
      (B.filter (fun x => x.val % 2 = 0)).card ≤ 4 →
      (∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x)) → Coll390 B := by
    intro B hB9 h0B hEv4 hnB
    let E := B.filter (fun x => x.val % 2 = 0)
    have h0E : (0 : V390) ∈ E := Finset.mem_filter.mpr ⟨h0B, by decide⟩
    have hEge1 : 1 ≤ E.card := Finset.card_pos.mpr ⟨0, h0E⟩
    have hEle4 : E.card ≤ 4 := hEv4
    have hEcases : E.card = 1 ∨ E.card = 2 ∨ E.card = 3 ∨ E.card = 4 := by omega
    rcases hEcases with hE1 | hE2 | hE3 | hE4
    · have hEeq : E = {0} := Finset.card_eq_one.mp hE1 |> fun ⟨e, he⟩ => by
        have h0in : (0 : V390) ∈ ({e} : Finset V390) := he ▸ h0E
        rw [Finset.mem_singleton] at h0in
        rw [he, h0in]
      let O := B.erase 0
      have hOcard : O.card = 8 := by rw [Finset.card_erase_of_mem h0B, hB9]
      have hOprop : ∀ x ∈ O, x.val % 2 = 1 ∧ x.val.gcd 195 ≠ 1 := by
        intro x hx
        have hxE := Finset.mem_erase.mp hx
        have hodd : x.val % 2 = 1 := by
          by_contra hne1
          have hev : x.val % 2 = 0 := by omega
          have : x ∈ E := Finset.mem_filter.mpr ⟨hxE.2, hev⟩
          rw [hEeq, Finset.mem_singleton] at this
          exact hxE.1 this
        have hn0 : ¬ IsUnit x := by simpa only [sub_zero] using hnB 0 h0B x hxE.2
        exact ⟨hodd, nonunit_390_gcd195 hodd hn0⟩
      have hBins : insert (0 : V390) O = B := Finset.insert_erase h0B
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
      obtain ⟨u, d, hd_mem, hue⟩ := unit_scale_even390 e he_ne0 he_even
      let B' := B.image (fun x => (u : V390) * x)
      let e' : V390 := ((2 * d : ℕ) : V390)
      have hu_inj : Function.Injective (fun x : V390 => (u : V390) * x) := fun x y hxy => by
        have := congrArg (fun z : V390 => ((u⁻¹ : V390ˣ) : V390) * z) hxy
        simpa [← mul_assoc] using this
      have hB'card : B'.card = 9 := (Finset.card_image_of_injective B hu_inj).trans hB9
      have h0B' : (0 : V390) ∈ B' := Finset.mem_image.mpr ⟨0, h0B, mul_zero _⟩
      have he'B' : e' ∈ B' := Finset.mem_image.mpr ⟨e, (Finset.mem_filter.mp heE).1, hue⟩
      have he'ne0 : e' ≠ 0 := by
        dsimp only [e']
        rw [← hue]; intro h0u
        apply he_ne0
        have := congrArg (fun z : V390 => ((u⁻¹ : V390ˣ) : V390) * z) h0u
        simpa [← mul_assoc] using this
      let O' := (B'.erase 0).erase e'
      have hO'card : O'.card = 7 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he'ne0, he'B'⟩),
          Finset.card_erase_of_mem h0B', hB'card]
      have hB'eq : B' = insert (0 : V390) (insert e' O') := by
        rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨he'ne0, he'B'⟩), Finset.insert_erase h0B']
      have hnB' : ∀ x ∈ B', ∀ y ∈ B', ¬ IsUnit (y - x) := by
        intro x hx y hy hunit
        rcases Finset.mem_image.mp hx with ⟨x0, hx0, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨y0, hy0, rfl⟩
        apply hnB x0 hx0 y0 hy0
        have hmul : (u : V390) * (y0 - x0) = (u : V390) * y0 - (u : V390) * x0 := by ring
        rw [← hmul] at hunit
        have := (u⁻¹).isUnit.mul hunit
        simpa only [← mul_assoc, Units.inv_mul, one_mul] using this
      have hO'prop : ∀ x ∈ O', x.val % 2 = 1 ∧ x.val.gcd 195 ≠ 1 ∧
          (x - e').val.gcd 195 ≠ 1 := by
        intro x hx
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        have hxB' := hx2.2
        rcases Finset.mem_image.mp hxB' with ⟨x0, hx0B, rfl⟩
        have hodd : ((u : V390) * x0).val % 2 = 1 := by
          rw [unit_mul_mod2]
          by_contra hne1
          have hev : x0.val % 2 = 0 := by omega
          have hx0E : x0 ∈ E := Finset.mem_filter.mpr ⟨hx0B, hev⟩
          rw [hEeq, Finset.mem_insert, Finset.mem_singleton] at hx0E
          rcases hx0E with rfl | rfl
          · exact hx2.1 (mul_zero _)
          · exact hx1.1 hue
        have hgcd0 : ((u : V390) * x0).val.gcd 195 ≠ 1 :=
          nonunit_390_gcd195 hodd (by simpa only [sub_zero] using hnB' 0 h0B' _ hxB')
        have he'ev : e'.val % 2 = 0 := by
          dsimp only [e']
          rw [← hue, unit_mul_mod2]; exact he_even
        have hodd_sub : ((u : V390) * x0 - e').val % 2 = 1 := by
          rw [val_sub_mod2]; omega
        have hgcde : ((u : V390) * x0 - e').val.gcd 195 ≠ 1 :=
          nonunit_390_gcd195 hodd_sub (hnB' e' he'B' _ hxB')
        exact ⟨hodd, hgcd0, hgcde⟩
      have hc' : Coll390 B' := by
        rw [hB'eq]
        exact h2 d hd_mem O' hO'card hO'prop
      exact coll390_of_unit_scale u hc'
    · exact h3 B hB9 h0B hE3 hnB
    · exact h4 B hB9 h0B hE4 hnB
  by_cases hEv : (A.filter (fun x => x.val % 2 = 0)).card ≤ 4
  · exact overCap_of_coll (hnorm A hcard h0 hEv hn)
  · by_cases hall : ∀ x ∈ A, x.val % 2 = 0
    · exact overCap_of_all_even hcard h0 hall
    · push Not at hall
      rcases hall with ⟨t, htA, htodd⟩
      have ht1 : t.val % 2 = 1 := by omega
      let f : V390 → V390 := fun x => x - t
      have hfinj : Function.Injective f := fun x y hxy => by
        dsimp [f] at hxy
        exact sub_left_inj.mp hxy
      let B := A.image f
      have hB9 : B.card = 9 := (Finset.card_image_of_injective A hfinj).trans hcard
      have h0B : (0 : V390) ∈ B := Finset.mem_image.mpr ⟨t, htA, sub_self t⟩
      have hnB : ∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x) := by
        intro x hx y hy hunit
        rcases Finset.mem_image.mp hx with ⟨x0, hx0, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨y0, hy0, rfl⟩
        apply hn x0 hx0 y0 hy0
        have heq : f y0 - f x0 = y0 - x0 := by dsimp [f]; ring
        rwa [heq] at hunit
      have hEvB : (B.filter (fun x => x.val % 2 = 0)).card ≤ 4 := by
        have hfil : B.filter (fun x => x.val % 2 = 0) =
            (A.filter (fun x => ¬ x.val % 2 = 0)).image f := by
          ext y
          simp only [B, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨x, hx, rfl⟩, hmod⟩
            refine ⟨x, ⟨hx, ?_⟩, rfl⟩
            have hs := val_sub_mod2 x t
            change (f x).val % 2 = (x.val + t.val) % 2 at hs
            omega
          · rintro ⟨x, ⟨hx, hne0⟩, rfl⟩
            refine ⟨⟨x, hx, rfl⟩, ?_⟩
            have hs := val_sub_mod2 x t
            change (f x).val % 2 = (x.val + t.val) % 2 at hs
            omega
        rw [hfil, Finset.card_image_of_injective _ hfinj]
        have hadd : (A.filter (fun x => x.val % 2 = 0)).card +
            (A.filter (fun x => ¬ x.val % 2 = 0)).card = A.card :=
          Finset.card_filter_add_card_filter_not (s := A) (p := fun x : ZMod 390 => x.val % 2 = 0)
        omega
      exact overCap_of_coll (coll390_of_translate t (hnorm B hB9 h0B hEvB hnB))

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1
