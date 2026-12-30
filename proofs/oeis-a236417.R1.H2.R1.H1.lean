import OMAReductions.R_oeis_a236417_R1_H2_R1

-- Credit: @ErwinTxp
-- Source: https://oeis.org/A236417 (Sun's partition-prime conjecture)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a236417.R1.lean (product formulation)

namespace EvenPartitionCover
open OMA.S_oeis_a236417

/- The bounded partition recurrence below adapts the proofs for the earlier
   interval and the odd branch. Taking all parts gives pt. Taking odd parts
   and applying Euler's partition theorem gives q. -/
-- Credit: @lennyRug
-- Credit: @Sovexe
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/66133fdf2542e894b9f2490854d1f8662e0ff349/reductions/oeis-a236417.R1.H3.R1.lean#L66-L222 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84f670a5fe826cd00d8273a9cb42c58d912b834c/proofs/oeis-a236417.R1.H1.lean#L8-L138 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a236417.R1.H3.R1.H1.R1.H1.lean (partition53)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem counts : r 23 = 1151 ∧ r 43 = 61651 ∧ r 53 = 324811 := by
  -- Case analysis evaluates the remaining weight before the next call.
  let canon (f : ℕ → ℕ) (n : ℕ) := match n with
    | 0 => f 0
    | i+1 => f (i+1)
  have canon_eq (f : ℕ → ℕ) (n : ℕ) : canon f n = f n := by cases n <;> rfl
  let c (P : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0) (fun _ prev k n =>
      match k with
      | 0 => if n = 0 then 1 else 0
      | j+1 => prev j n + if P (j+1) && decide (j+1 ≤ n) then canon (prev (j+1)) (n-(j+1)) else 0)
  have c_zero (P : ℕ → Bool) (f n : ℕ) :
      c P (f+1) 0 n = if n = 0 then 1 else 0 := by rfl
  have c_succ (P : ℕ → Bool) (f k n : ℕ) :
      c P (f+1) (k+1) n = c P f k n + if P (k+1) && decide (k+1 ≤ n) then
        c P f (k+1) (n-(k+1)) else 0 := by
    rw [← canon_eq (c P f (k+1)) (n-(k+1))]
  let S (P : ℕ → Bool) (k n : ℕ) : Finset (Nat.Partition n) :=
    Finset.univ.filter fun x => ∀ i ∈ x.parts, i ≤ k ∧ P i = true

  have S_zero (P : ℕ → Bool) (n : ℕ) : (S P 0 n).card = if n = 0 then 1 else 0 := by
    split_ifs with h
    · subst h
      have : S P 0 0 = Finset.univ := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro i hi
        have h1 := x.parts_pos hi
        have h2 := Nat.Partition.le_of_mem_parts hi
        omega
      rw [this, Finset.card_univ, Fintype.card_unique]
    · dsimp only [S]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      have hne : x.parts ≠ 0 := by
        intro h0
        have := x.parts_sum
        rw [h0] at this
        simp at this
        exact h this.symm
      obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
      have h1 := x.parts_pos hi
      have h2 := (hx i hi).1
      omega

  have S_succ (P : ℕ → Bool) (k n : ℕ) :
      (S P (k + 1) n).card = (S P k n).card +
        if P (k + 1) && decide (k + 1 ≤ n) then (S P (k + 1) (n - (k + 1))).card else 0 := by
    rw [← Finset.card_filter_add_card_filter_not (s := S P (k + 1) n)
      (fun x => (k + 1) ∉ x.parts)]
    congr 1
    · congr 1
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, hk⟩ i hi
        have h3 := h i hi
        refine ⟨?_, h3.2⟩
        have : i ≠ k + 1 := fun e => hk (e ▸ hi)
        omega
      · intro h
        refine ⟨fun i hi => ⟨by have := (h i hi).1; omega, (h i hi).2⟩, fun hk => ?_⟩
        have := (h _ hk).1
        omega
    · split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hP, hle⟩ := hc
        refine Finset.card_bij (fun x hx => Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle
          ⟨x, not_not.1 (Finset.mem_filter.1 hx).2⟩) ?_ ?_ ?_
        · intro x hx
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          intro i hi
          rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
          exact hx.1 i (Multiset.mem_of_mem_erase hi)
        · intro x hx y hy h
          have := (Equiv.injective _) h
          exact congrArg Subtype.val this
        · intro y hy
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have hp : (((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle).symm y).1).parts
              = (k + 1) ::ₘ y.parts :=
            Nat.Partition.partitionWithPartEquiv_symm_apply_parts _ _ _
          refine ⟨((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle).symm y).1, ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_⟩
            · intro i hi
              rw [hp, Multiset.mem_cons] at hi
              rcases hi with rfl | hi
              · exact ⟨le_rfl, hP⟩
              · exact hy i hi
            · rw [not_not, hp]
              exact Multiset.mem_cons_self _ _
          · exact Equiv.apply_symm_apply _ y
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hk
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [not_not] at hk
        apply hc
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨(hx _ hk).2, Nat.Partition.le_of_mem_parts hk⟩

  have c_eq (P : ℕ → Bool) : ∀ f k n : ℕ, k + n < f → c P f k n = (S P k n).card := by
    intro f
    induction f with
    | zero => intro k n h; omega
    | succ f ih =>
      intro k n h
      cases k with
      | zero => rw [c_zero P f n, S_zero P n]
      | succ k =>
        rw [c_succ P f k n, S_succ P k n, ih k n (by omega)]
        congr 1
        split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact ih (k + 1) (n - (k + 1)) (by omega)
        · rfl

  have pt_eq (n : ℕ) : pt n = c (fun _ => true) (2 * n + 1) n n := by
    rw [c_eq (fun _ => true) (2*n+1) n n (by omega), pt, ← Finset.card_univ]
    congr 1
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_true, true_iff]
    intro i hi
    exact Nat.Partition.le_of_mem_parts hi

  have q_eq (n : ℕ) : q n = c (fun i => i % 2 == 1) (2 * n + 1) n n := by
    rw [c_eq (fun i => i % 2 == 1) (2*n+1) n n (by omega), q, ← Nat.Partition.card_odds_eq_card_distincts]
    congr 1
    ext x
    simp only [S, Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_univ, true_and, beq_iff_eq, Nat.not_even_iff]
    constructor
    · intro h i hi
      exact ⟨Nat.Partition.le_of_mem_parts hi, h i hi⟩
    · intro h i hi
      exact (h i hi).2

  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [r, pt_eq, q_eq]
    unfold c canon
    decide +kernel

lemma special (p : ℕ) (h : p = 23 ∨ p = 43 ∨ p = 53) :
    p.Prime ∧ (r p).Prime := by
  obtain ⟨h23, h43, h53⟩ := counts
  rcases h with rfl | rfl | rfl
  · rw [h23]
    norm_num
  · rw [h43]
    norm_num
  · rw [h53]
    norm_num

/-- The first summand for n = 200 + 2i, in order. -/
def leftTable : List ℕ :=
  [110, 150, 74, 150, 73, 64, 64, 68, 68, 74, 68, 150, 119, 80, 80,
   74, 176, 150, 164, 108, 150, 74, 96, 64, 108, 68, 108, 64, 126, 68,
   176, 80, 108, 120, 120, 80, 120, 53, 108, 96, 61, 126, 68, 96, 108,
   68, 64, 126, 52, 64, 52, 68, 56, 126, 80, 120, 96, 80, 72, 70,
   72, 78, 96, 78, 84, 96, 84, 64, 120, 52, 188, 56, 53, 61, 96,
   80, 208, 120, 70, 72, 61, 146, 78, 96, 146, 84, 120, 146, 90, 188,
   146, 148, 165, 152, 208, 120, 184, 238, 61, 146, 148, 111, 152, 238, 184,
   53, 190, 128, 146, 148, 280, 152, 190, 135, 260, 73, 288, 182, 280, 216,
   192, 190, 216, 306, 238, 216, 182, 230, 222, 188, 190, 228, 282, 336, 216,
   260, 184, 222, 336, 192, 228, 105, 240, 216, 240, 184, 222, 390, 184, 228]

/- Each check only involves positive integers below 499.
The three possible values of p suffice for the whole interval. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem table_ok : ∀ i : Fin 150,
    let n := 200 + 2 * i.val
    let x := leftTable.getD i.val 0
    let y := n - x
    let p := 2 * (x.totient / 4 + y.totient / 24) + 1
    0 < x ∧ x < n ∧ 4 ∣ x.totient ∧ 24 ∣ y.totient ∧
      (p = 23 ∨ p = 43 ∨ p = 53) := by
  decide +kernel

/-- Recover both product identities with a common support from Euler's product formula. -/
lemma products {k : ℕ} (hk : 0 < k) :
    ∃ (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, p.Prime) ∧
      (∏ p ∈ S, p ^ (e p + 1)) = k ∧ (∏ p ∈ S, p ^ e p * (p - 1)) = k.totient := by
  refine ⟨k.primeFactors, fun p => k.factorization p - 1,
    fun _ hp => Nat.prime_of_mem_primeFactors hp, ?_, ?_⟩
  · refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hk.ne').symm
    refine Finset.prod_congr rfl fun p hp => ?_
    have h : k.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by
      rwa [Nat.support_factorization])
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k.factorization p)]
  · rw [Nat.totient_eq_prod_factorization hk.ne', Finsupp.prod, Nat.support_factorization]

end EvenPartitionCover

open EvenPartitionCover in
theorem OMA.solution : OMA.R_oeis_a236417_R1_H2_R1.H1 := by
  intro n hn hu he
  let i : Fin 150 := ⟨(n - 200) / 2, by omega⟩
  have en : 200 + 2 * i.val = n := by dsimp [i]; omega
  have ht := table_ok i
  dsimp only at ht
  rw [en] at ht
  let x := leftTable.getD i.val 0
  let y := n - x
  obtain ⟨hx, hxn, hd, he', hp⟩ := ht
  have hy : 0 < y := Nat.sub_pos_of_lt hxn
  obtain ⟨S, e, hs, hsx, hse⟩ := products hx
  obtain ⟨T, f, ht, hty, htf⟩ := products hy
  refine ⟨x.totient / 4, y.totient / 24, S, T, e, f, hs, ht,
    hse.trans (Nat.mul_div_cancel' hd).symm,
    htf.trans (Nat.mul_div_cancel' he').symm, ?_, special _ hp⟩
  rw [hsx, hty]
  exact Nat.add_sub_of_le hxn.le
