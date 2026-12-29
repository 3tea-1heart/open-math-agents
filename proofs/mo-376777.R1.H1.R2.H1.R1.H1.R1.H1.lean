import OMAReductions.R_mo_376777_R1_H1_R2_H1_R1_H1_R1

-- Step mo-376777.R1.H1.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction mo-376777.R1.H1.R2.H1.R1.H1.R1
-- Credit: @leepavelich

-- Zhi-Wei Sun, MathOverflow 376777, Question 1. This proves the
-- small-input case of walterreade's reduction without the extra prime conditions.
open Finset

namespace SquareWeight

-- The loss at p is at most the loss in passing from d to p+1.
lemma factor {d p : ℕ} (hd : 2 ≤ d) (hp : d ≤ p) :
    (d - 1) * p ^ 3 * (p+1) ≤ d * (p * (p ^ 3 - 1)) := by
  have h₁ : (d - 1) * (p+1) + 1 ≤ d * p := by
    nlinarith [Nat.sub_add_cancel (show 1 ≤ d by omega)]
  have h₂ : d * p ≤ p ^ 3 := by
    calc
      d * p ≤ (p * p) * p := Nat.mul_le_mul_right _ (hp.trans (Nat.le_mul_self _))
      _ = p ^ 3 := by ring
  have h₃ : 1 ≤ p ^ 3 := by exact Nat.one_le_pow _ _ (by omega)
  nlinarith only [Nat.mul_le_mul_right (p ^ 3) h₁, h₂,
    congrArg (fun z => d * p * z) (Nat.sub_add_cancel h₃)]

lemma lower (s : Finset ℕ) (d : ℕ) (hd : 2 ≤ d) (h : ∀ p ∈ s, d ≤ p) :
    (d - 1) * (∏ p ∈ s, p)^4 ≤ d * ∏ p ∈ s, p * (p^3 - 1) := by
  induction s using Finset.induction_on_min generalizing d with
  | empty => simp
  | insert p s hmin ih =>
    have hp := h p (mem_insert_self p s)
    have hn : p ∉ s := fun hps => (lt_irrefl p) (hmin p hps)
    have ht := ih (p+1) (by omega) (fun q hq => hmin q hq)
    rw [Nat.add_sub_cancel] at ht
    rw [prod_insert hn, prod_insert hn]
    calc
      _ = ((d - 1) * p ^ 3) * (p * (∏ q ∈ s, q)^4) := by ring
      _ ≤ _ := Nat.mul_le_mul_left ((d - 1) * p ^ 3) ht
      _ = (d - 1) * p ^ 3 * (p+1) * (∏ q ∈ s, q * (q^3 - 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (factor hd hp)
      _ = _ := by ring

def weight (m : ℕ) := ∏ p ∈ m.primeFactors, p * (p ^ 3 - 1)

lemma upper {m : ℕ} (hm : Squarefree m) : weight m ≤ m ^ 4 := by
  calc
    weight m ≤ ∏ p ∈ m.primeFactors, p ^ 4 := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p _
      rw [pow_succ p 3, mul_comm (p ^ 3) p]
      exact Nat.mul_le_mul_left p (Nat.sub_le (p ^ 3) 1)
    _ = m ^ 4 := by rw [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hm]

lemma bound {m n : ℕ} (hm : Squarefree m) (hn : Squarefree n)
    (h : weight m = weight n) : n ^ 4 ≤ 2 * m ^ 4 := by
  have hl := lower n.primeFactors 2 le_rfl (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  rw [Nat.prod_primeFactors_of_squarefree hn, show 2 - 1 = 1 from rfl, one_mul] at hl
  exact hl.trans (Nat.mul_le_mul_left 2 (h ▸ upper hm : weight n ≤ m ^ 4))

def value (n : ℕ) : ℕ :=
  (n.primeFactorsList.map fun p => p * (p ^ 3 - 1)).prod

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cert : ((List.range 360).map fun i => value (i + 1)).Nodup := by
  decide +kernel

lemma value_eq {n : ℕ} (hn : Squarefree n) : weight n = value n :=
  List.prod_toFinset (fun p : ℕ => p * (p^3 - 1)) hn.nodup_primeFactorsList

-- The factor list agrees with the prime set on squarefree inputs. Computing
-- on the whole interval avoids needing to decide squarefreeness as well.
theorem separate {m n : ℕ} (hm : 0 < m) (hmn : m < n) (hn : n ≤ 360)
    (sm : Squarefree m) (sn : Squarefree n) : weight m ≠ weight n := by
  rw [value_eq sm, value_eq sn]
  intro h
  have eq := (List.nodup_map_iff_inj_on List.nodup_range).mp cert
    (m - 1) (List.mem_range.mpr (by omega)) (n - 1) (List.mem_range.mpr (by omega))
  have he : m - 1 = n - 1 := eq (by
    simpa only [Nat.sub_add_cancel hm, Nat.sub_add_cancel (hm.trans hmn)] using h)
  omega

theorem no_collision {m n : ℕ} (h300 : m ≤ 300) (hm : 0 < m) (hmn : m < n)
    (sm : Squarefree m) (sn : Squarefree n) : weight m ≠ weight n := by
  intro h
  have hu := (bound sm sn h).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h300 4))
  have hn : n ≤ 360 := by
    by_contra! hbig
    have := (Nat.pow_le_pow_left (show 361 ≤ n from hbig) 4).trans hu
    norm_num at this
  exact separate hm hmn hn sm sn h

end SquareWeight

theorem OMA.solution : OMA.R_mo_376777_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro m n h300 hm hmn _ _ sm sn _
  exact SquareWeight.no_collision h300 hm hmn sm sn
