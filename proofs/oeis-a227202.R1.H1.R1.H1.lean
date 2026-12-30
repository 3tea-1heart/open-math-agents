import OMAReductions.R_oeis_a227202_R1_H1_R1

-- Step oeis-a227202.R1.H1.R1.H1: each prime r = 1 mod 4 in (200, 300] reaches the orbit of 2 under next.
-- Each value next p = q is certified by the kernel: q prime, p of order q - 1 mod q, and every
-- q' in (p, q) composite or with p of smaller order mod q'.

namespace A227202W
open OMA.S_oeis_a227202

def primeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || (p % d != 0))

theorem primeB_sound (p : ℕ) (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rw [Nat.prime_def_lt]
  refine ⟨h.1, fun m hm hd => ?_⟩
  rcases h.2 m hm with h2 | h2
  · rcases Nat.lt_succ_iff.mp (show m < 2 by omega) |>.lt_or_eq with h3 | h3
    · have : m = 0 := by omega
      subst this; rw [Nat.zero_dvd] at hd; omega
    · exact h3
  · exact absurd (Nat.mod_eq_zero_of_dvd hd) h2

def compB (q : ℕ) : Bool := (List.range q).any (fun d => decide (2 ≤ d) && q % d == 0)

theorem compB_sound (q : ℕ) (h : compB q = true) : ¬ q.Prime := by
  simp only [compB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨d, hd, h2, hm⟩ := h
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega

theorem zpow_one_iff (p q m : ℕ) : ((p : ZMod q) ^ m = 1) ↔ p ^ m % q = 1 % q := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']

def rootB (p q : ℕ) : Bool :=
  (p ^ (q - 1) % q == 1 % q) && (List.range (q - 1)).all (fun m => m == 0 || p ^ m % q != 1 % q)

theorem rootB_sound (p q : ℕ) (hq : 2 ≤ q) (h : rootB p q = true) :
    IsPrimitiveRoot (p : ZMod q) (q - 1) := by
  simp only [rootB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine IsPrimitiveRoot.mk_of_lt _ (by omega) ((zpow_one_iff _ _ _).mpr h.1) ?_
  intro l hl0 hl
  rw [Ne, zpow_one_iff]
  rcases h.2 l hl with h2 | h2
  · omega
  · exact h2

def negB (p q : ℕ) : Bool :=
  decide (q ≤ p) || compB q || (List.range (q - 1)).any (fun m => m != 0 && p ^ m % q == 1 % q)

theorem negB_sound (p q : ℕ) (h : negB p q = true) :
    ¬ (p < q ∧ q.Prime ∧ IsPrimitiveRoot (p : ZMod q) (q - 1)) := by
  simp only [negB, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  rintro ⟨h1, h2, h3⟩
  rcases h with (h | h) | ⟨m, hm, hm0, hpm⟩
  · omega
  · exact compB_sound q h h2
  · have := (h3.pow_eq_one_iff_dvd m).mp ((zpow_one_iff _ _ _).mpr hpm)
    have := Nat.le_of_dvd (by omega) this
    omega

def nextB (p q : ℕ) : Bool :=
  decide (p < q) && primeB q && rootB p q && (List.range q).all (fun q' => negB p q')

theorem nextB_sound (p q : ℕ) (h : nextB p q = true) : next p = q := by
  simp only [nextB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hp := primeB_sound q h2
  have hmem : q ∈ {q : ℕ | p < q ∧ q.Prime ∧ IsPrimitiveRoot (p : ZMod q) (q - 1)} :=
    ⟨h1, hp, rootB_sound p q hp.two_le h3⟩
  apply le_antisymm (Nat.sInf_le hmem)
  by_contra hc
  push Not at hc
  exact negB_sound p _ (h4 _ hc) (Nat.sInf_mem ⟨q, hmem⟩)

def chainB : List ℕ → Bool
  | a :: b :: t => nextB a b && chainB (b :: t)
  | _ => true

theorem chain_iter : ∀ (L : List ℕ), chainB L = true → ∀ i, i < L.length →
    next^[i] (L.getD 0 0) = L.getD i 0
  | [], _, i, hi => by simp at hi
  | [a], _, i, hi => by
    have : i = 0 := by simp at hi; omega
    subst this; rfl
  | a :: b :: t, h, i, hi => by
    simp only [chainB, Bool.and_eq_true] at h
    rcases i with _ | i
    · rfl
    · have ih := chain_iter (b :: t) h.2 i (by simp at hi ⊢; omega)
      rw [Function.iterate_succ_apply, show (a :: b :: t).getD 0 0 = a from rfl,
        nextB_sound a b h.1]
      simpa using ih

def S : List ℕ := [2, 3, 5, 7, 11, 13, 19, 23, 47, 59, 61, 67, 71, 83, 89, 101, 103, 107, 113, 137, 149, 163, 167, 179, 181, 191, 211, 227, 233, 257, 263, 277, 283, 311, 331, 347]

theorem meet (L : List ℕ) (m n : ℕ) (hL : chainB L = true)
    (hx : decide (L.getD m 0 = S.getD n 0 ∧ m < L.length ∧ n < S.length) = true ∧ chainB S = true) :
    ∃ m' n' : ℕ, next^[m'] (L.getD 0 0) = next^[n'] 2 := by
  obtain ⟨hd, hS⟩ := hx
  rw [decide_eq_true_eq] at hd
  obtain ⟨he, hm, hn⟩ := hd
  refine ⟨m, n, ?_⟩
  rw [chain_iter L hL m hm, he]
  exact (chain_iter S hS n hn).symm

end A227202W

open OMA.S_oeis_a227202 in
theorem OMA.solution : OMA.R_oeis_a227202_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a227202_R1_H1_R1.H1
  intro r h1 hp h2 hm
  interval_cases r
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hm (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hm (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hm (by norm_num)
  · exact absurd hp (by norm_num)
  · exact A227202W.meet [229, 251, 257] 2 29 (by decide +kernel) (by decide +kernel)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact A227202W.meet [233] 0 28 (by decide +kernel) (by decide +kernel)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hm (by norm_num)
  · exact absurd hp (by norm_num)
  · exact A227202W.meet [241, 263] 1 30 (by decide +kernel) (by decide +kernel)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hm (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact A227202W.meet [257] 0 29 (by decide +kernel) (by decide +kernel)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hm (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact A227202W.meet [269, 271, 277] 2 31 (by decide +kernel) (by decide +kernel)
  · exact absurd hp (by norm_num)
  · exact absurd hm (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact A227202W.meet [277] 0 31 (by decide +kernel) (by decide +kernel)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact A227202W.meet [281, 293, 313, 347] 3 35 (by decide +kernel) (by decide +kernel)
  · exact absurd hp (by norm_num)
  · exact absurd hm (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact A227202W.meet [293, 313, 347] 2 35 (by decide +kernel) (by decide +kernel)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
