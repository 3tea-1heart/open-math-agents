import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3
import Mathlib

/-!
# Root sets and intersections with their translates

The first count allows descent to a subgroup minimal among those with
order divisible by n. The second count concerns two simultaneous power
equations in this smaller group.

For a symmetric set A containing 1, write t(g) for the number of x in A
with gx in A. If t exceeds two thirds of |A| on A, then it exceeds one
third on A² and is positive on A³. Hence A³ is contained in A².
Counting pairs by their quotient then gives |A²| < 2|A|.
For the root set, every prime power dividing n is the order of a
subgroup contained in A. This forces the order of A² to be exactly n.
-/

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3_H2_R1

open Finset

/-- The one-equation lower bound. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ), 0 < n → n ∣ Nat.card G →
    n ≤ {x : G | x ^ n = 1}.ncard

/-- A uniform intersection estimate at equality, only for divisors
missed by every proper subgroup and involving more than one prime. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ), 1 < n → ¬ IsPrimePow n →
    n ∣ Nat.card G → (∀ K : Subgroup G, K ≠ ⊤ → ¬ n ∣ Nat.card K) →
    {x : G | x ^ n = 1}.ncard = n →
    ∀ a : G, a ^ n = 1 → 2 * n < 3 * {x : G | x ^ n = 1 ∧ (a*x) ^ n = 1}.ncard

section Overlap

variable {G : Type} [Group G] [DecidableEq G]

/-- Among the points surviving b, the ones lost under a inject into
the original set of points lost under a. -/
private theorem triangle (A : Finset G) (a b : G) :
    (A.filter fun x => a*x ∈ A).card + (A.filter fun x => b*x ∈ A).card ≤
      A.card + (A.filter fun x => a*b*x ∈ A).card := by
  let B := A.filter fun x => b*x ∈ A
  have loss : (B.filter fun x => a*b*x ∉ A).card ≤
      (A.filter fun x => a*x ∉ A).card := by
    apply card_le_card_of_injOn (fun x => b*x)
    · intro x hx
      obtain ⟨h, h'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp h).2, by rwa [← mul_assoc]⟩
    · exact (mul_right_injective b).injOn
  have keep : (B.filter fun x => a*b*x ∈ A).card ≤
      (A.filter fun x => a*b*x ∈ A).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have h := card_filter_add_card_filter_not (s := A) (fun x => a*x ∈ A)
  have k := card_filter_add_card_filter_not (s := B) (fun x => a*b*x ∈ A)
  change _ + B.card ≤ _
  omega

private theorem mass (A S : Finset G) :
    (∑ g ∈ S, (A.filter fun x => g*x ∈ A).card) ≤ A.card * A.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _x ∈ A, A.card := by
      apply sum_le_sum
      intro x _
      rw [← Finset.card_filter]
      exact card_le_card_of_injOn (fun g => g*x)
        (fun _ hg => (mem_filter.mp hg).2) (mul_left_injective x).injOn
    _ = _ := by simp

theorem dense_square [Finite G] (A : Finset G) (one : (1 : G) ∈ A)
    (symm : ∀ a ∈ A, a⁻¹ ∈ A)
    (dense : ∀ a ∈ A, 2 * A.card < 3 * (A.filter fun x => a*x ∈ A).card) :
    ∃ H : Subgroup G, (∀ a ∈ A, a ∈ H) ∧ Nat.card H < 2 * A.card := by
  let t (g : G) := (A.filter fun x => g*x ∈ A).card
  let D : Set G := {g | ∃ a ∈ A, ∃ b ∈ A, a*b = g}
  have sub : ∀ a ∈ A, a ∈ D := fun a ha => ⟨a, ha, 1, one, mul_one a⟩
  have pos (g : G) (hg : g ∈ D) : A.card < 3 * t g := by
    obtain ⟨a, ha, b, hb, rfl⟩ := hg
    have h := triangle A a b
    have u := dense a ha
    have v := dense b hb
    unfold t
    omega
  have step (g : G) (hg : g ∈ D) (a : G) (ha : a ∈ A) : g*a ∈ D := by
    have h := pos g hg
    unfold t at h
    have u := dense a ha
    have v := triangle A g a
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (A.filter fun x => g*a*x ∈ A).card by omega)
    obtain ⟨hx, hax⟩ := mem_filter.mp hx
    exact ⟨g*a*x, hax, x⁻¹, symm x hx, mul_inv_cancel_right _ _⟩
  let H : Subgroup G := {
    carrier := D
    one_mem' := sub 1 one
    mul_mem' := by
      rintro g _ hg ⟨a, ha, b, hb, rfl⟩
      rw [← mul_assoc]
      exact step _ (step g hg a ha) b hb
    inv_mem' := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact ⟨b⁻¹, symm b hb, a⁻¹, symm a ha, (mul_inv_rev a b).symm⟩ }
  refine ⟨H, sub, ?_⟩
  let _ : Fintype D := Fintype.ofFinite D
  let S := D.toFinset
  have inc : A ⊆ S := fun a ha => Set.mem_toFinset.mpr (sub a ha)
  have total : S.card * A.card + A.card * A.card < 3 * (A.card * A.card) := by
    calc
      _ = ∑ g ∈ S, (A.card + if g ∈ A then A.card else 0) := by
        rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr inc]
        simp
      _ < ∑ g ∈ S, 3 * t g := by
        apply sum_lt_sum_of_nonempty ⟨1, inc one⟩
        intro g hg
        split_ifs with h
        · simpa only [two_mul] using dense g h
        · simpa only [add_zero] using pos g (Set.mem_toFinset.mp hg)
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left 3 (mass A S)
  have eq : Nat.card H = S.card := (Nat.card_coe_set_eq (H : Set G)).trans
    (Set.ncard_eq_toFinset_card' D)
  rw [eq]
  exact Nat.lt_of_mul_lt_mul_right (show S.card * A.card < 2 * A.card * A.card by nlinarith)

end Overlap

/-- A subgroup containing the roots captures the full prime-power
part of n for each prime, whether or not the roots are closed. -/
theorem captures_divisor {G : Type} [Group G] [Finite G] (n : ℕ)
    (hd : n ∣ Nat.card G) (H : Subgroup G) (contains : ∀ x : G, x ^ n = 1 → x ∈ H) :
    n ∣ Nat.card H := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime p (hpk.trans hd)
  have le : K ≤ H := by
    intro x hx
    apply contains
    have e : x ^ Nat.card K = 1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨x,hx⟩ : K)))
    rw [hK] at e
    obtain ⟨m, rfl⟩ := hpk
    rw [pow_mul, e, one_pow]
  rw [← hK]
  exact Subgroup.card_dvd_of_le le

theorem of_intersections {G : Type} [Group G] [Finite G] (n : ℕ)
    (hd : n ∣ Nat.card G) (count : {x : G | x ^ n = 1}.ncard = n)
    (dense : ∀ a : G, a ^ n = 1 →
      2 * n < 3 * {x : G | x ^ n = 1 ∧ (a*x) ^ n = 1}.ncard) :
    ∃ H : Subgroup G, Nat.card H = n := by
  classical
  let _ := Fintype.ofFinite G
  let A := univ.filter (fun x : G => x ^ n = 1)
  have mem (x : G) : x ∈ A ↔ x ^ n = 1 := by simp [A]
  have size : A.card = n := by
    rw [← Set.ncard_coe_finset, show (A : Set G) = {x : G | x ^ n = 1} by ext x; exact mem x]
    exact count
  have symm (x : G) (hx : x ∈ A) : x⁻¹ ∈ A := by
    rw [mem, inv_pow, (mem x).mp hx, inv_one]
  have localCount (a : G) (ha : a ∈ A) :
      2 * A.card < 3 * (A.filter fun x => a*x ∈ A).card := by
    rw [size, ← Set.ncard_coe_finset]
    have eq : (↑(A.filter fun x => a*x ∈ A) : Set G) = {x : G | x^n = 1 ∧ (a*x)^n = 1} := by
      ext x
      simp only [mem_coe, mem_filter, mem, Set.mem_ofPred_eq]
    rw [eq]
    exact dense a ((mem a).mp ha)
  obtain ⟨H, sub, lt⟩ := dense_square A ((mem 1).mpr (one_pow n)) symm localCount
  rw [size] at lt
  obtain ⟨k, hk⟩ := captures_divisor n hd H (fun x hx => sub x ((mem x).mpr hx))
  have pos := Nat.card_pos (α := H)
  have small : k < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left n h
    nlinarith
  have nonzero : k ≠ 0 := fun h => by rw [hk, h, mul_zero] at pos; exact (lt_irrefl 0) pos
  exact ⟨H, by rwa [show k = 1 by omega, mul_one] at hk⟩

private theorem descend (lower : H1) (overlap : H2)
    (G : Type) [Group G] [Finite G] (n : ℕ) (hn : 0 < n) (hd : n ∣ Nat.card G)
    (count : {x : G | x ^ n = 1}.ncard = n) : ∃ H : Subgroup G, Nat.card H = n := by
  classical
  by_cases unit : n = 1
  · exact ⟨⊥, by simp [unit]⟩
  by_cases pp : IsPrimePow n
  · obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff n).mp pp
    let _ : Fact p.Prime := ⟨hp⟩
    exact Sylow.exists_subgroup_card_pow_prime p hd
  generalize hs : Nat.card G = s
  induction s using Nat.strong_induction_on generalizing G with
  | h s ih =>
    by_cases minimal : ∀ K : Subgroup G, K ≠ ⊤ → ¬ n ∣ Nat.card K
    · exact of_intersections n hd count (overlap G n (by omega) pp hd minimal count)
    push Not at minimal
    obtain ⟨K, proper, dvd⟩ := minimal
    have smaller : Nat.card K < s := by
      have lt := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr (lt_top_iff_ne_top.mpr proper))
      change Nat.card K < Nat.card (⊤ : Subgroup G) at lt
      rwa [Subgroup.card_top, hs] at lt
    have eq : {x : K | x ^ n = 1}.ncard = n := by
      refine le_antisymm (le_trans ?_ count.le) (lower K n hn dvd)
      apply Set.ncard_le_ncard_of_injOn K.subtype
      · intro x hx
        exact congrArg Subtype.val (show x ^ n = 1 from hx)
      · exact K.subtype_injective.injOn
    obtain ⟨L, hL⟩ := ih _ smaller K dvd eq rfl
    exact ⟨L.map K.subtype, (Subgroup.card_map_of_injective K.subtype_injective).trans hL⟩

theorem main : H1 → H2 → OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3.H2 := by
  intro lower overlap G _ _ _ n hn hd count
  rw [← Nat.card_eq_fintype_card] at hd
  exact descend lower overlap G n hn hd count

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3_H2_R1
