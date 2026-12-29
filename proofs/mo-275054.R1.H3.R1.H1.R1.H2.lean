import OMAReductions.R_mo_275054_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_275054_R1_H3_R1_H1_R1_H2

open OMA.R_mo_275054_R1_H3_R1_H1_R1
open scoped commutatorElement

/-- In a finite commutative group `A`, there exists an element whose order is divisible by
every prime factor of `Nat.card A`. -/
private lemma exists_element_all_primes_of_comm (A : Type*) [CommGroup A] [Finite A] :
    ∃ a : A, ∀ p ∈ (Nat.card A).primeFactors, p ∣ orderOf a := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p ∈ (Nat.card A).primeFactors) →
      ∃ a : A, orderOf a = ∏ p ∈ S, p := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨1, by simp⟩
    | @insert q S hq ih =>
      intro hS
      obtain ⟨a, ha⟩ := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
      have hqmem := hS q (Finset.mem_insert_self q S)
      obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hqmem
      have : Fact q.Prime := ⟨hq_prime⟩
      rw [Nat.card_eq_fintype_card] at hq_dvd
      obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card q hq_dvd
      have hcop : Nat.Coprime (orderOf b) (orderOf a) := by
        rw [hb, ha]
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hp_prime := (Nat.mem_primeFactors.mp (hS p (Finset.mem_insert_of_mem hp))).1
        have hne : q ≠ p := fun h => hq (h ▸ hp)
        exact (Nat.coprime_primes hq_prime hp_prime).mpr hne
      refine ⟨b * a, ?_⟩
      rw [(Commute.all b a).orderOf_mul_eq_mul_orderOf_of_coprime hcop, hb, ha,
        Finset.prod_insert hq]
  obtain ⟨a, ha⟩ := haux (Nat.card A).primeFactors (fun _ h => h)
  exact ⟨a, fun p hp => ha ▸ Finset.dvd_prod_of_mem _ hp⟩

/-- For any subgroup `H ≤ G`, the abelianization `H / [H, H]` has at most `m` prime factors
whenever every element of `G` has order with at most `m` distinct prime factors. -/
private lemma primeFactors_abelianization_le {G : Type} [Group G] [Finite G]
    (H : Subgroup G) {m : ℕ} (hm : ∀ g : G, (orderOf g).primeFactors.card ≤ m) :
    (Nat.card (H ⧸ commutator H)).primeFactors.card ≤ m := by
  have hcomm : ∀ x y : H ⧸ commutator H, x * y = y * x := by
    intro x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (commutator H) x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (commutator H) y
    rw [← map_mul, ← map_mul]
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    have hmem : ⁅b⁻¹, a⁻¹⁆ ∈ commutator H :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top b⁻¹) (Subgroup.mem_top a⁻¹)
    simpa [commutatorElement_def, mul_assoc] using hmem
  let _ : CommGroup (H ⧸ commutator H) :=
    { (inferInstance : Group (H ⧸ commutator H)) with mul_comm := hcomm }
  obtain ⟨q, hq⟩ := exists_element_all_primes_of_comm (H ⧸ commutator H)
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (commutator H) q
  have hdvd : orderOf q ∣ orderOf (H.subtype x) := by
    rw [← hx]
    have h1 : orderOf (QuotientGroup.mk' (commutator H) x) ∣ orderOf x :=
      orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow, pow_orderOf_eq_one, map_one])
    rwa [orderOf_injective H.subtype H.subtype_injective x]
  have hsub : (Nat.card (H ⧸ commutator H)).primeFactors ⊆
      (orderOf (H.subtype x)).primeFactors := by
    intro p hp
    have hp_prime := (Nat.mem_primeFactors.mp hp).1
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, (hq p hp).trans hdvd, (orderOf_pos _).ne'⟩
  exact (Finset.card_le_card hsub).trans (hm (H.subtype x))

/-- Relate `commutator H` (inside `H`) to `⁅H, H⁆` (inside `G`). -/
private lemma card_commutator_eq_card_bracket {G : Type} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card (commutator H) = Nat.card (⁅H, H⁆ : Subgroup G) := by
  have hmap : (commutator H).map H.subtype = ⁅H, H⁆ := by
    rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rw [← hmap]
  exact Nat.card_congr (Subgroup.equivMapOfInjective (commutator H) H.subtype H.subtype_injective).toEquiv

/-- One derived step: `|pi(H)| ≤ m + |pi(⁅H, H⁆)|`. -/
private lemma primeFactors_step {G : Type} [Group G] [Finite G]
    (H : Subgroup G) {m : ℕ} (hm : ∀ g : G, (orderOf g).primeFactors.card ≤ m) :
    (Nat.card H).primeFactors.card ≤ m + (Nat.card (⁅H, H⁆ : Subgroup G)).primeFactors.card := by
  have hmul : Nat.card (H ⧸ commutator H) * Nat.card (commutator H) = Nat.card H :=
    (commutator H).index_mul_card
  rw [← hmul, Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne',
    card_commutator_eq_card_bracket H]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (primeFactors_abelianization_le H hm) _)

end OMA.P_mo_275054_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_275054_R1_H3_R1_H1_R1.H2 := by
  intro G _ _ m hm
  have h0 : Nat.card (derivedSeries G 0) = Nat.card G := by
    rw [derivedSeries_zero]
    exact Nat.card_congr (Subgroup.topEquiv.toEquiv)
  have h1 := OMA.P_mo_275054_R1_H3_R1_H1_R1_H2.primeFactors_step (derivedSeries G 0) hm
  have h2 := OMA.P_mo_275054_R1_H3_R1_H1_R1_H2.primeFactors_step (derivedSeries G 1) hm
  have h3 := OMA.P_mo_275054_R1_H3_R1_H1_R1_H2.primeFactors_step (derivedSeries G 2) hm
  rw [← derivedSeries_succ G 0, show (0 : ℕ) + 1 = 1 from rfl] at h1
  rw [← derivedSeries_succ G 1, show (1 : ℕ) + 1 = 2 from rfl] at h2
  rw [← derivedSeries_succ G 2, show (2 : ℕ) + 1 = 3 from rfl] at h3
  rw [h0] at h1
  omega
