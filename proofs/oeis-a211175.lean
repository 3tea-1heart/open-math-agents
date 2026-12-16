import OMAStatements.S_oeis_a211175
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Set.Finite.Lemmas

-- Problem: A211175
-- Upstream: formal-conjectures statements/oeis-a211175.lean:0 (declaration OMA.S_oeis_a211175.main)
-- Credit: @OpenAI

open OMA.S_oeis_a211175

lemma oma211175_dvd_tail_iff {p : ℕ} (hp : p.Prime) (b : ℕ) :
    (∃ k : ℕ, b < k ∧ p ∣ k ^ 2 + 1) ↔ p % 4 ≠ 3 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.exists_sq_eq_neg_one_iff]
  constructor
  · rintro ⟨k, _, hk⟩
    have hz := (ZMod.natCast_eq_zero_iff (k ^ 2 + 1) p).2 hk
    push_cast at hz
    exact ⟨(k : ZMod p), by linear_combination -hz⟩
  · rintro ⟨x, hx⟩
    have hb : b < (b + 1) * p := by
      have hle := Nat.mul_le_mul_left (b + 1) hp.two_le
      omega
    refine ⟨x.val + (b + 1) * p, by omega, (ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
    push_cast
    simp only [ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val, pow_two]
    rw [← hx, neg_add_cancel]

theorem OMA.solution : type_of% @OMA.S_oeis_a211175.main := by
  intro hf
  have hn : primeIndices.Nonempty := by
    refine ⟨1, ?_⟩
    change Nat.Prime (1 ^ 2 + 1)
    decide
  obtain ⟨last, hl, hmax⟩ := Set.exists_max_image primeIndices id hf hn
  refine ⟨last, ⟨hl, hmax⟩, ?_⟩
  ext p
  unfold row
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, k, hk, _, _, hd⟩
    have h4 := (oma211175_dvd_tail_iff hp last).1 ⟨k, hk, hd⟩
    by_cases h2 : p = 2
    · exact Or.inl h2
    · have hm := (hp.mod_two_eq_one_iff_ne_two).2 h2
      exact Or.inr ⟨hp, by omega⟩
  · intro h
    have hh : p.Prime ∧ p % 4 ≠ 3 := by
      rcases h with rfl | ⟨hp, h4⟩
      · exact ⟨Nat.prime_two, by decide⟩
      · exact ⟨hp, by omega⟩
    obtain ⟨hp, h4⟩ := hh
    obtain ⟨k, hk, hd⟩ := (oma211175_dvd_tail_iff hp last).2 h4
    refine ⟨hp, k, hk, WithTop.coe_lt_top k, ?_, hd⟩
    intro hkp
    exact (Nat.not_le_of_lt hk) (hmax k hkp)
