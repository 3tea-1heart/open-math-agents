import OMAReductions.R_Erdos1146_erdos_1146_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos1146_erdos_1146_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n P D m : ℕ) [NeZero n] (S A B : Finset (ZMod n)),
    2 * m = n → 0 ∈ S → 1 ∈ S → (∀ x ∈ A, ∀ s ∈ S, x + s ∈ B) →
    n ≤ P * A.card → n ≤ D * (n - A.card) → 2 * D * (B \ A).card < n →
    ∃ U V : Finset (ZMod n), 2 * U.card = n ∧ (∀ x ∈ U, ∀ s ∈ S, x + s ∈ V) ∧
      (V \ U).card ≤ (P + 2 * D + 2) * (B \ A).card

-- The remaining step has one fixed density and needs only one absolute constant.
-- At half density, every set and its complement have the same cardinality.
def H2 : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ (a : ℕ) (U V : Finset (ZMod (2 ^ a))),
    0 < a → 2 * U.card = 2 ^ a → U ⊆ V →
    (∀ x ∈ U, ∀ u v : ℕ, 2 ^ u * 3 ^ v < 2 ^ a →
      x + ((2 ^ u * 3 ^ v : ℕ) : ZMod (2 ^ a)) ∈ V) →
    2 ^ a ≤ L * (V \ U).card

theorem main : H1 → H2 → OMA.R_Erdos1146_erdos_1146_R1_H2_R1_H2_R1.H2 := by
  intro normalize expand P D hP hD
  obtain ⟨L, hL, half⟩ := expand
  let C := P + 2 * D + 2
  refine ⟨L * C, Nat.mul_pos hL (by dsimp [C]; omega), ?_⟩
  intro a X hX hlo hhi
  let n := 2 ^ a
  change X ⊆ range n at hX
  change n ≤ P * X.card at hlo
  change n ≤ D * (n - X.card) at hhi
  have hn : 0 < n := pow_pos (by decide) _
  let inst : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hlower : 0 < X.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hlo
    omega
  have hupper : X.card < n := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero] at hhi
    omega
  have ha : 0 < a := by
    by_contra! h
    have hz : a = 0 := by omega
    have hc : X.card < 1 := by simpa only [n, hz, pow_zero] using hupper
    omega
  have hm : 2 * 2 ^ (a - 1) = n := by
    calc
      _ = 2 ^ (a - 1 + 1) := by rw [pow_succ, Nat.mul_comm]
      _ = _ := by rw [Nat.sub_add_cancel ha]
  let E := (range n).filter fun r =>
    r ∉ X ∧ ∃ x ∈ X, ∃ u v : ℕ,
      2 ^ u * 3 ^ v < n ∧ r = (x + 2 ^ u * 3 ^ v) % n
  let f : ℕ → ZMod n := fun x => x
  let A := X.image f
  let B := (X ∪ E).image f
  have hinj : Set.InjOn f (range n : Set ℕ) := by
    intro x hx y hy he
    have hx' := mem_range.mp (show x ∈ range n from hx)
    have hy' := mem_range.mp (show y ∈ range n from hy)
    simpa only [f, ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] using
      congrArg ZMod.val he
  have hXE : X ∪ E ⊆ range n := union_subset hX (filter_subset _ _)
  have hAcard : A.card = X.card := card_image_of_injOn (hinj.mono hX)
  have hAB : A ⊆ B := image_subset_image subset_union_left
  have hBcard : B.card = X.card + E.card := by
    rw [card_image_of_injOn (hinj.mono hXE), card_union_of_disjoint]
    exact disjoint_left.mpr fun x hx he => (mem_filter.mp he).2.1 hx
  have hsize : (B \ A).card = E.card := by
    rw [card_sdiff_of_subset hAB, hAcard, hBcard]
    omega
  let S : Finset (ZMod n) := univ.filter fun s => s = 0 ∨
    ∃ u v : ℕ, 2 ^ u * 3 ^ v < n ∧ s = ((2 ^ u * 3 ^ v : ℕ) : ZMod n)
  have h0 : 0 ∈ S := mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
  have h1 : 1 ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, Or.inr ⟨0, 0, ?_, ?_⟩⟩
    · change 1 < 2 ^ a
      exact one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (Nat.ne_of_gt ha)
    · simp
  have hc : ∀ x ∈ A, ∀ s ∈ S, x + s ∈ B := by
    intro z hz s hs
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rcases (mem_filter.mp hs).2 with hzero | ⟨u, v, hslt, hsval⟩
    · subst s
      simpa using hAB (mem_image_of_mem f hx)
    let r := (x + 2 ^ u * 3 ^ v) % n
    have hr : r ∈ X ∪ E := by
      by_cases h : r ∈ X
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_filter.mpr
          ⟨mem_range.mpr (Nat.mod_lt _ hn), h, x, hx, u, v, hslt, rfl⟩)
    refine mem_image.mpr ⟨r, hr, ?_⟩
    simp only [r, f, ZMod.natCast_mod, Nat.cast_add, hsval]
  change n ≤ (L * C) * E.card
  by_contra! small
  have hgap : 2 * D * (B \ A).card < n := by
    rw [hsize]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) small
    exact (show 2 * D ≤ C by dsimp [C]; omega).trans (by simpa using Nat.mul_le_mul_right C hL)
  obtain ⟨U, V, hu, huv, hg⟩ := normalize n P D (2 ^ (a - 1)) S A B
    hm h0 h1 hc (by simpa only [hAcard] using hlo) (by simpa only [hAcard] using hhi) hgap
  have hsub : U ⊆ V := by
    intro x hx
    simpa using huv x hx 0 h0
  have hhalf := half a U V ha hu hsub (fun x hx u v hs =>
    huv x hx _ (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨u, v, hs, rfl⟩⟩))
  have hbound := hhalf.trans (Nat.mul_le_mul_left L hg)
  rw [hsize, ← Nat.mul_assoc] at hbound
  exact (not_lt_of_ge hbound) small

end OMA.R_Erdos1146_erdos_1146_R1_H2_R1_H2_R1_H2_R1
