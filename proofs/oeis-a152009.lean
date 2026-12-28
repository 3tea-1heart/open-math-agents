import OMAStatements.S_oeis_a152009
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card

namespace OMA.S_oeis_a152009
open Classical Finset

theorem ss (f) (hi : (Set.range f)ᶜ.Infinite) : StrictMono (sieve f) :=
  strictMono_nat_of_lt_succ fun _ => Nat.lt_succ_of_le (Nat.nth_strictMono hi).le_apply

theorem sc (f) (hi : (Set.range f)ᶜ.Infinite) : (Set.range (sieve f))ᶜ.Infinite := by
  have he := Nat.nth_strictMono hi
  have h0 : f 0 < Nat.nth (· ∉ Set.range f) (f 0) :=
    he.le_apply.lt_of_ne fun h => Nat.nth_mem_of_infinite hi (f 0) ⟨0, h⟩
  have hs := ss f hi
  refine Set.infinite_of_forall_exists_gt fun a => ⟨sieve f (max a (f 0)) + 1, fun ⟨m, hm⟩ => ?_, ?_⟩
  · have := hs.le_apply (x := max a (f 0))
    rcases le_or_gt m (max a (f 0)) with h | h
    · have := hs.monotone h; omega
    · have := hs.monotone h
      have := he.add_le_nat (sieve f (max a (f 0)) - f 0) (f 0)
      rw [Nat.sub_add_cancel (by omega)] at this
      change _ + 1 ≤ _ at *
      omega
  · have := hs.le_apply (x := max a (f 0)); omega

theorem rp (f : ℕ → ℕ) (x) : #{n ∈ range x | n ∈ Set.range f} + Nat.count (· ∉ Set.range f) x = x := by
  simpa [Nat.count_eq_card_filter_range] using card_filter_add_card_filter_not (s := range x) (· ∈ Set.range f)

theorem rl (f) (hf : StrictMono f) (hi : (Set.range f)ᶜ.Infinite) (k) (hp : f k = tri k) :
    tri (k+1) ≤ Nat.nth (· ∉ Set.range f) (tri k) + 1 := by
  have := card_le_card (show (range (k+1)).image f ⊆ {n ∈ range (tri k + k + 1) | n ∈ Set.range f} by
    intro z; simp; rintro i hi rfl; exact ⟨by have := hf.monotone hi; omega, i, rfl⟩)
  rw [card_image_of_injective _ hf.injective, card_range] at this
  have := (Nat.count_le_iff_le_nth hi).1 (show Nat.count _ (tri k + k + 1) ≤ tri k by have := rp f (tri k + k + 1); omega)
  change _ + 2 ≤ _; omega

theorem re (f) (hf : StrictMono f) (hi : (Set.range f)ᶜ.Infinite) (k) (hp : f k = tri k)
    (hn : tri (k+1) ≤ f (k+1)) : Nat.nth (· ∉ Set.range f) (tri k) + 1 = tri (k+1) := by
  have := card_le_card (show {n ∈ range (tri (k+1)) | n ∈ Set.range f} ⊆ (range (k+1)).image f by
    intro z; simp; rintro h i rfl; exact ⟨i, Nat.lt_succ_iff.1 (hf.lt_iff_lt.1 (h.trans_le hn)), rfl⟩)
  rw [card_image_of_injective _ hf.injective, card_range] at this
  have := rp f (tri (k+1))
  have : tri (k+1) = tri k + k + 2 := rfl
  exact le_antisymm (Nat.nth_lt_of_lt_count (by omega)) (rl f hf hi k hp)

theorem regular (f) (hc : (Set.range f)ᶜ.Infinite) (r : ℕ) :
    StrictMono (sieve^[r+1] f) ∧ (Set.range (sieve^[r+1] f))ᶜ.Infinite := by
  induction r with
  | zero => exact ⟨ss _ hc,sc _ hc⟩
  | succ r ih => rw [Function.iterate_succ_apply']; exact ⟨ss _ ih.2,sc _ ih.2⟩

theorem sp (f) (hc : (Set.range f)ᶜ.Infinite) (k m) (hm : 2*k+1 ≤ m) :
    (sieve^[m] f) k = tri k := by
  induction k generalizing m with
  | zero =>
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [Function.iterate_succ_apply']
    rfl
  | succ k ih =>
    have move (q : ℕ) (hq : 2*k+1 ≤ q) :
        (sieve^[q+1] f) (k+1) = step (sieve^[q] f) (tri k) := by
      have e := ih (q+1) (by omega)
      rw [Function.iterate_succ_apply'] at e ⊢
      rw [sieve,e]
    obtain ⟨q,rfl⟩ : ∃ q, m = q+3 := ⟨m-3,by omega⟩
    rw [move (q+2) (by omega)]
    obtain ⟨a,b⟩ := regular f hc (q+1)
    refine re _ a b k (ih _ (by omega)) ?_
    rw [move (q+1) (by omega)]
    obtain ⟨c,d⟩ := regular f hc q
    exact rl _ c d k (ih _ (by omega))

end OMA.S_oeis_a152009

open OMA.S_oeis_a152009 in
theorem OMA.solution : type_of% @OMA.S_oeis_a152009.main := fun f hc k => ⟨2*k+1, fun m hm => by
  rw [sp f hc k m hm]
  have : ∀ k, (tri k + 1)*2 = (k+1)*(k+2) := fun k => by induction k <;> simp [tri] <;> linarith
  have := this k
  omega⟩
