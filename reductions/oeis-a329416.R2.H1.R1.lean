import OMAReductions.R_oeis_a329416_R2
import Mathlib

/-!
# A329416: find a pair among five shifts and exclude all other hits

Credit: @retiredrats
Source: https://oeis.org/A329416
The moving threshold follows @Zihanbubu's A329452 reduction
(oeis-a329452.R1.H1.R1). The nine-term problem allows a weaker
pair hypothesis: one abundant pair in each monochromatic five-set
suffices. No prescribed even gap is required. The second step is a
uniform upper bound over any finite list of additional shifts.
The argument works even without the zero-internal-pairs condition.
-/

namespace OMA.R_oeis_a329416_R2_H1_R1
open Finset

/-- Among any five different offsets of the same parity one pair beats
the threshold at arbitrarily large cutoffs. -/
def H1 : Prop :=
  ∀ U : Finset ℕ, U.card = 5 → (∀ x ∈ U, ∀ y ∈ U, x % 2 = y % 2) →
  ∀ B : ℕ, ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ∀ M : ℕ, ∃ N ≥ M,
    N^2 < ((Ico B N).filter fun k => (k+x).Prime ∧ (k+y).Prime).card^2 *
      (1+Nat.log 2 N)^5

/-- Discarding every shift which gives a third prime costs at most
the same threshold, for any fixed finite set of other offsets. -/
def H2 : Prop :=
  ∀ x y : ℕ, x ≠ y → ∀ E : Finset ℕ, x ∉ E → y ∉ E →
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      ((range N).filter fun k => (k+x).Prime ∧ (k+y).Prime ∧
        ∃ z ∈ E, (k+z).Prime).card^2 * (1+Nat.log 2 N)^5 ≤ N^2

theorem five {S : Finset ℕ} (size : S.card = 9) :
    ∃ U ⊆ S, U.card = 5 ∧ ∀ x ∈ U, ∀ y ∈ U, x % 2 = y % 2 := by
  have total := card_filter_add_card_filter_not (s:=S) (fun u => u % 2 = 0)
  by_cases he : 5 ≤ (S.filter fun u => u % 2 = 0).card
  · obtain ⟨U,hu,hs⟩ := exists_subset_card_eq he
    refine ⟨U,hu.trans (filter_subset _ _),hs,?_⟩
    exact fun _ hx _ hy => (mem_filter.mp (hu hx)).2.trans (mem_filter.mp (hu hy)).2.symm
  · have ho : 5 ≤ (S.filter fun u => ¬ u % 2 = 0).card := by omega
    obtain ⟨U,hu,hs⟩ := exists_subset_card_eq ho
    refine ⟨U,hu.trans (filter_subset _ _),hs,?_⟩
    intro x hx y hy
    have h := (mem_filter.mp (hu hx)).2
    have g := (mem_filter.mp (hu hy)).2
    omega

theorem separate (lower : H1) (upper : H2) (S : Finset ℕ) (size : S.card = 9)
    (B : ℕ) : ∃ k > B, (S.filter fun x => (k+x).Prime).card = 2 := by
  obtain ⟨U,hU,hu,par⟩ := five size
  obtain ⟨x,hx,y,hy,hxy,rich⟩ := lower U hu par (B+1)
  let E := (S.erase x).erase y
  obtain ⟨M,bad⟩ := upper x y hxy E (by simp [E]) (by simp [E])
  obtain ⟨N,large,many⟩ := rich M
  by_contra! none
  have sub : ((Ico (B+1) N).filter fun k => (k+x).Prime ∧ (k+y).Prime) ⊆
      ((range N).filter fun k => (k+x).Prime ∧ (k+y).Prime ∧
        ∃ z ∈ E, (k+z).Prime) := by
    intro k hk
    obtain ⟨hI,px,py⟩ := mem_filter.mp hk
    obtain ⟨gt,lt⟩ := mem_Ico.mp hI
    refine mem_filter.mpr ⟨mem_range.mpr lt,px,py,?_⟩
    by_contra! missing
    apply none k gt
    have heq : (S.filter fun z => (k+z).Prime) = {x,y} := by
      ext z
      rw [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hz,pz⟩
        by_contra! h
        exact missing z (mem_erase.mpr ⟨h.2,mem_erase.mpr ⟨h.1,hz⟩⟩) pz
      · rintro (rfl|rfl)
        · exact ⟨hU hx,px⟩
        · exact ⟨hU hy,py⟩
    rw [heq,card_pair hxy]
  exact (not_lt_of_ge ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (card_le_card sub) 2)).trans (bad N large))) many

theorem main : H1 → H2 → OMA.R_oeis_a329416_R2.H1 := by
  intro lower upper L hlen nd _ B
  let f := fun i => L.getD i 0
  have inj : Set.InjOn f (↑(range L.length) : Set ℕ) := by
    intro i hi j hj eq
    dsimp [f] at eq
    rw [List.getD_eq_getElem _ 0 (mem_range.mp hi),
      List.getD_eq_getElem _ 0 (mem_range.mp hj)] at eq
    exact nd.getElem_inj_iff.mp eq
  have size : ((range L.length).image f).card = 9 := by
    rw [card_image_iff.mpr inj,card_range,hlen]
  obtain ⟨k,hk,hcard⟩ := separate lower upper _ size B
  refine ⟨k,hk,?_⟩
  rw [filter_image,card_image_iff.mpr (inj.mono (by
    intro i hi
    exact (mem_filter.mp hi).1))] at hcard
  exact hcard

end OMA.R_oeis_a329416_R2_H1_R1
