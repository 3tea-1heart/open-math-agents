import OMAStatements.S_oeis_a329456_c2
import Mathlib

namespace OMA_Helpers

-- Choose the next adjacent sum prime, alternating residues 1 and 5 modulo 6.
lemma step (n x : ℕ) :
    ∃ y : ℕ, x < y ∧ Nat.Prime (x + y) ∧ (x + y) % 6 = 1 + 4 * (n % 2) := by
  have hc : Nat.Coprime (1 + 4 * (n % 2)) 6 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> decide
  obtain ⟨p, hgt, hp, hm⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (2 * x) (by decide : 6 ≠ 0) hc
  change p % 6 = (1 + 4 * (n % 2)) % 6 at hm
  refine ⟨p - x, by omega, ?_⟩
  rw [show x + (p - x) = p by omega]
  exact ⟨hp, by omega⟩

lemma build :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 4 ≤ a n) ∧
      ∀ n, Nat.Prime (a n + a (n+1)) ∧ (a n + a (n+1)) % 6 = 1 + 4 * (n % 2) := by
  choose f hf using step
  let a : ℕ → ℕ := Nat.rec 4 f
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun n => (hf n (a n)).1
  exact ⟨a, ha, fun n => ha.monotone (Nat.zero_le n), fun n => (hf n (a n)).2⟩

lemma composite {x : ℕ} (hx : 4 ≤ x) (hd : 2 ∣ x ∨ 3 ∣ x) : ¬ Nat.Prime x := by
  intro hp
  rcases hd with h | h <;> have := hp.eq_one_or_self_of_dvd _ h <;> omega

lemma nearby (a : ℕ → ℕ) (hl : ∀ n, 4 ≤ a n)
    (hs : ∀ n, Nat.Prime (a n + a (n+1)) ∧ (a n + a (n+1)) % 6 = 1 + 4 * (n % 2))
    (i j : ℕ) (hij : i < j) (hji : j ≤ i + 4) :
    Nat.Prime (a i + a j) ↔ j = i + 1 := by
  refine ⟨fun hp => ?_, fun h => h.symm ▸ (hs i).1⟩
  have h0 := (hs i).2
  have h1 := (hs (i+1)).2
  have h2 := (hs (i+2)).2
  have h3 := (hs (i+3)).2
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3
  have hi := hl i
  by_contra hn
  apply composite (by omega : 4 ≤ a i + a j) _ hp
  have h : j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by omega
  rcases h with rfl | rfl | rfl
  · left
    omega
  · right
    -- The sum across a gap of three is the first adjacent sum
    -- minus the second plus the third.
    have hpar : i % 2 + 2 * ((i+1) % 2) + (i+2) % 2 = 2 := by omega
    omega
  · left
    omega

end OMA_Helpers

open OMA.S_oeis_a329456_c2 OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a329456_c2.main := by
  obtain ⟨a, ha, hl, hs⟩ := build
  refine ⟨a, ha.injective, fun n => ?_⟩
  unfold primeSumCount
  let s := (Finset.univ : Finset (Fin 5 × Fin 5)).filter fun ij =>
    ij.2.val = ij.1.val + 1
  have hcard : s.card = 4 := by decide
  refine Eq.trans (congrArg Finset.card (Finset.filter_congr ?_)) hcard
  rintro ⟨i, j⟩ _
  change (i < j ∧ Nat.Prime (a (n + i.val) + a (n + j.val))) ↔ j.val = i.val + 1
  by_cases hij : i < j
  · rw [and_iff_right hij, nearby a hl hs _ _ (by omega) (by omega)]
    omega
  · omega
