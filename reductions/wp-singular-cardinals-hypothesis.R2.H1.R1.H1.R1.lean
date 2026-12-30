import OMAReductions.R_wp_singular_cardinals_hypothesis_R2_H1_R1
import Mathlib

open Cardinal Ordinal Set Order
namespace OMA.R_wp_singular_cardinals_hypothesis_R2_H1_R1_H1_R1

/-- An initial enumeration, stated independently of products and ultrafilters. -/
def H1 : Prop :=
  ∀ (Y : Type) (F : Set Y), ∃ R : Y → Y → Prop,
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → R x y ∨ R y x) ∧
    (∀ S : Set Y, S ⊆ F → S.Nonempty → ∃ x ∈ S, ∀ y ∈ S, ¬ R y x) ∧
    ∀ x ∈ F, #({y ∈ F | R y x} : Set Y) < #F

/-- Count only cofinal strict scales with small initial segments. -/
def H2 : Prop :=
  (aleph.{0} ω).IsStrongLimit →
  ∀ m : ℕ, (2 : Cardinal.{0}) ^ ℵ₀ < aleph.{0} (m : Ordinal) →
    let X (n : ℕ) := (succ (aleph.{0} ((m + n : ℕ) : Ordinal))).ord.ToType
    {k : Cardinal.{0} | aleph.{0} ω < k ∧ (∃ c : Cardinal.{0}, k = succ c) ∧
      ∃ U : Ultrafilter ℕ, (∀ n₀ : ℕ, ({n₀} : Set ℕ) ∉ U) ∧
        ∃ G : Set (∀ n, X n), #G = k ∧
          (∀ f : ∀ n, X n, ∃ g ∈ G, {n | f n ≤ g n} ∈ U) ∧
          (∀ S : Set (∀ n, X n), S ⊆ G → S.Nonempty →
            ∃ g ∈ S, ∀ h ∈ S, h ≠ g → {n | g n < h n} ∈ U) ∧
          ∀ g ∈ G, #({h ∈ G | {n | h n < g n} ∈ U} : Set (∀ n, X n)) < k}.Countable

theorem main : H1 → H2 → OMA.R_wp_singular_cardinals_hypothesis_R2_H1_R1.H1 := by
  intro enumerate scales hsl m hm
  let X (n : ℕ) := (succ (aleph.{0} ((m + n : ℕ) : Ordinal))).ord.ToType
  apply (scales hsl m hm).mono
  rintro k ⟨hk, hs, U, hu, least⟩
  obtain ⟨F, cardF, dom⟩ := least.1
  obtain ⟨R, total, first, small⟩ := enumerate (∀ n, X n) F
  let G : Set (∀ n, X n) :=
    {g ∈ F | ∀ h ∈ F, R h g → {n | g n ≤ h n} ∉ U}
  have sub : G ⊆ F := fun _ hg => hg.1
  have cofinal (f : ∀ n, X n) : ∃ g ∈ G, {n | f n ≤ g n} ∈ U := by
    let S : Set (∀ n, X n) := {g ∈ F | {n | f n ≤ g n} ∈ U}
    obtain ⟨z, hz, above⟩ := dom f
    obtain ⟨g, hg, minG⟩ := first S (fun _ h => h.1) ⟨z, hz, above⟩
    refine ⟨g, ⟨hg.1, ?_⟩, hg.2⟩
    intro h hF before ge
    refine minG h ⟨hF, ?_⟩ before
    have both : {n | f n ≤ g n} ∩ {n | g n ≤ h n} ∈ U :=
      Filter.inter_mem (f := U.toFilter) hg.2 ge
    exact U.mem_of_superset both (fun n hn => le_trans (show f n ≤ g n from hn.1) (show g n ≤ h n from hn.2))
  have cardG : #G = k := le_antisymm
    ((Cardinal.mk_le_mk_of_subset sub).trans_eq cardF)
    (least.2 ⟨G, rfl, cofinal⟩)
  refine ⟨hk, hs, U, hu, G, cardG, cofinal, ?_, ?_⟩
  · intro S hS ne
    obtain ⟨g, hg, head⟩ := first S (hS.trans sub) ne
    refine ⟨g, hg, ?_⟩
    intro h hh diff
    have before := (total h (sub (hS hh)) g (sub (hS hg)) diff).resolve_left (head h hh)
    have no := (hS hh).2 g (sub (hS hg)) before
    exact U.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr no)
      (fun n hn => lt_of_not_ge (show ¬ h n ≤ g n from hn))
  · intro g hg
    refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_) ((small g (sub hg)).trans_eq cardF)
    intro h hh
    have ltU : {n | h n < g n} ∈ U := hh.2
    have diff : h ≠ g := by
      intro e
      subst h
      have empty : (∅ : Set ℕ) ∈ U := U.mem_of_superset ltU (fun n hn => (lt_irrefl (g n) hn).elim)
      have he : (∅ : Set ℕ) ∈ U.toFilter := empty
      exact Filter.empty_notMem U.toFilter he
    refine ⟨sub hh.1, (total h (sub hh.1) g (sub hg) diff).resolve_right ?_⟩
    intro back
    exact hh.1.2 g (sub hg) back (U.mem_of_superset ltU (fun n hn => le_of_lt (show h n < g n from hn)))

end OMA.R_wp_singular_cardinals_hypothesis_R2_H1_R1_H1_R1
