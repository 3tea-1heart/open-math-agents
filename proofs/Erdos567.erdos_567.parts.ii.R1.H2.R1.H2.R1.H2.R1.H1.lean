import OMAReductions.R_Erdos567_erdos_567_parts_ii_R1_H2_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373334
-- Step Erdos567.erdos_567.parts.ii.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos567.erdos_567.parts.ii.R1.H2.R1.H2.R1.H2.R1
-- Credit: @istamenkovic
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos567.erdos_567.parts.ii.R1.H2.R1.H2.R1.H2.R1.H1.lean

open Finset
open scoped Classical

/- The cutoff floor(N/(4d)) + 2 gives a direct bound of 128d³
on the discarded vertices and leaves at least 3N/8 in the prescribed set. -/
namespace TripleHost

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d121cc435d00ac32ed9552bb42ab6a43039007c3/proofs/Erdos567.erdos_567.parts.ii.R1.H2.R1.H2.R1.H1.lean#L51-L87
-- Credit: @bennybuoy for the ordered-triple double count in PR #287157.
lemma bound {N : ℕ} (C : SimpleGraph (Fin N))
    (no : ¬ ∃ a b : Fin 3 → Fin N, Function.Injective a ∧ Function.Injective b ∧
      (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) (k : ℕ) :
    (univ.filter (fun x => k+1 < (univ.filter (C.Adj x)).card)).card * k^3 ≤ N^3 * 2 := by
  classical
  let U := fun x : Fin N => univ.filter (C.Adj x)
  let B := univ.filter (fun x => (k+1) < (U x).card)
  let T : Finset (Fin 3 ↪ Fin N) := univ
  let r := fun (x : Fin N) (a : Fin 3 ↪ Fin N) => ∀ i, C.Adj x (a i)
  have count : B.card * k^3 ≤ T.card * 2 := by
    apply card_mul_le_card_mul r
    · intro x hx
      have high : k+1 < (U x).card := (mem_filter.mp hx).2
      let f : (Fin 3 ↪ ↥(U x)) → (Fin 3 ↪ Fin N) :=
        fun a => a.trans (Function.Embedding.subtype _)
      calc
        _ ≤ ((U x).card + 1 - 3)^3 := Nat.pow_le_pow_left (by omega) _
        _ ≤ (U x).card.descFactorial 3 := Nat.pow_sub_le_descFactorial _ _
        _ = (univ : Finset (Fin 3 ↪ ↥(U x))).card := by simp
        _ ≤ _ := by
          apply card_le_card_of_injOn f
          · intro a _
            exact mem_filter.mpr ⟨mem_univ _, fun i => (mem_filter.mp (a i).property).2⟩
          · intro a _ b _ e
            exact Function.Embedding.ext fun i => Subtype.ext
              (congrArg (fun g : Fin 3 ↪ Fin N => g i) e)
    · intro a _
      by_contra! h
      let V := B.bipartiteBelow r a
      obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Fin 3) ≤ Fintype.card ↥V by
          rw [Fintype.card_fin, Fintype.card_coe]; exact h)
      have adj (i j : Fin 3) : C.Adj (b i).val (a j) :=
        (mem_filter.mp (b i).property).2 j
      exact no ⟨fun i => (b i).val, a, fun _ _ e => b.injective (Subtype.ext e),
        a.injective, fun i j => (adj i j).ne, adj⟩
  have upper : T.card ≤ N^3 := by
    simp only [T, card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
    exact Nat.descFactorial_le_pow _ _
  exact count.trans (Nat.mul_le_mul_right _ upper)

end TripleHost

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro N n m d hm hn hN hl hu hdm C no S hS
  have hd : 0 < d := by
    by_contra! e
    simp [show d = 0 by omega] at hl
    omega
  let k := N/(4*d) + 1
  let B := univ.filter (fun x => k+1 < (univ.filter (C.Adj x)).card)
  have sc : N < k * (4*d) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 4*d)).mp (Nat.lt_succ_self (N/(4*d)))
  have small : B.card ≤ 128*d^3 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k^3 by dsimp [k]; positivity)
    calc
      B.card * k^3 ≤ N^3 * 2 := TripleHost.bound C no k
      _ ≤ (k*(4*d))^3 * 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sc.le _)
      _ = 128*d^3 * k^3 := by ring
  have rem : S.card - B.card ≤ (S \ B).card := le_card_sdiff B S
  have spare : 4*(d*(k+1)) ≤ N+8*d := by
    have lo := Nat.mul_div_le N (4*d)
    rw [Nat.mul_assoc] at lo
    simp only [k, Nat.mul_add, mul_one]
    omega
  refine ⟨k+1, S \ B, sdiff_subset, by omega, by omega, ?_⟩
  intro x hx
  exact le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
