import OMAReductions.R_oeis_a361629_R1

-- Reduction oeis-a361629.R1.H1.R1 of step oeis-a361629.R1.H1
-- Credit: @czm111111
-- Source: https://oeis.org/A361629
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386254

/-!
The greedy construction is positive and injective without assumptions.
Surjectivity can be tested only on sparse prime-power subsequences.
Whenever a power p^k greater than two appears, the prime chosen at that
step has to be p. Every smaller positive multiple of p is then already
present. In particular no bound on the gap between visits is needed.
-/

namespace OMA.R_oeis_a361629_R1_H1_R1

open OMA.S_oeis_a361629

/-- The powers of two seen by the sequence are unbounded. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ k i : ℕ, B < 2^k ∧ 1 ≤ i ∧ a i = 2^k

/-- For each odd prime it suffices to reach arbitrarily large pure powers. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ B : ℕ, ∃ k i : ℕ, B < p^k ∧ 1 ≤ i ∧ a i = p^k

lemma best_prime {x y : ℕ} (hx : 0 < x) (hy : 1 < y) :
    (bestPrime x y).Prime := by
  let P := (x*y).primeFactors
  let S := if ∃ q ∈ P, cnt x y q = 1 then 1 else 2
  have ne : (P.filter (fun q => cnt x y q = S)).Nonempty := by
    by_cases h : ∃ q ∈ P, cnt x y q = 1
    · obtain ⟨q,hq,eq⟩ := h
      refine ⟨q, Finset.mem_filter.mpr ⟨hq, ?_⟩⟩
      exact eq.trans (if_pos (show ∃ r ∈ P, cnt x y r = 1 from ⟨q,hq,eq⟩)).symm
    · obtain ⟨q,hq⟩ : P.Nonempty :=
        Nat.nonempty_primeFactors.mpr (one_lt_mul_of_le_of_lt hx hy)
      refine ⟨q, Finset.mem_filter.mpr ⟨hq, ?_⟩⟩
      have hn : cnt x y q ≠ 1 := fun e => h ⟨q,hq,e⟩
      obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hq
      unfold S
      rw [if_neg h]
      rcases prime.dvd_mul.mp dvd with left | right
      · simp only [cnt, if_pos left] at hn ⊢
        split_ifs at * <;> omega
      · simp only [cnt, if_pos right] at hn ⊢
        split_ifs at * <;> omega
  obtain ⟨q,hq,eq⟩ := Finset.sup_mem_of_nonempty (f := id) ne
  change q = bestPrime x y at eq
  rw [← eq]
  exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1

lemma tab_length (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

lemma appended (n : ℕ) : a (n+1) = OMA.S_oeis_a361629.next (tab n) := by
  rw [a, Nat.add_sub_cancel, tab, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (le_of_eq (tab_length n)), tab_length, Nat.sub_self]
  rfl

lemma tab_at (n i : ℕ) (hi : i < n) : (tab n).getD i 0 = a (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i < n
    · rw [tab, List.getD_append _ _ _ _ (by rw [tab_length]; exact h)]
      exact ih h
    · have eq : i = n := by omega
      subst i
      rfl

lemma tab_mem (n m : ℕ) : m ∈ tab n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = m := by
  induction n with
  | zero => simp [tab]
  | succ n ih =>
    rw [tab, List.mem_append, List.mem_singleton, ← appended, ih]
    constructor
    · rintro (⟨i,hi,le,eq⟩ | eq)
      · exact ⟨i,hi,by omega,eq⟩
      · exact ⟨n+1,by omega,le_rfl,eq.symm⟩
    · rintro ⟨i,hi,le,eq⟩
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · exact Or.inr eq.symm
      · exact Or.inl ⟨i,hi,by omega,eq⟩

lemma greedy (n : ℕ) :
    a (n+3) = sInf {m : ℕ | 1 ≤ m ∧ bestPrime (a (n+1)) (a (n+2)) ∣ m ∧
      m ∉ tab (n+2)} := by
  rw [appended, OMA.S_oeis_a361629.next, tab_length, if_neg (by omega),
      show n+2-2=n by omega, show n+2-1=n+1 by omega,
      tab_at _ n (by omega), tab_at _ (n+1) (by omega)]

lemma available (l : List ℕ) {p : ℕ} (hp : p.Prime) :
    {m : ℕ | 1 ≤ m ∧ p ∣ m ∧ m ∉ l}.Nonempty := by
  let b := l.toFinset.sup id
  have lt : b < p*(b+1) := by
    have h := Nat.mul_le_mul_right (b+1) hp.pos
    simpa using (show b < 1*(b+1) from by simp).trans_le h
  refine ⟨p*(b+1), by omega, dvd_mul_right _ _, ?_⟩
  intro h
  exact lt.not_ge (Finset.le_sup (f := id) (List.mem_toFinset.mpr h))

lemma fresh (n : ℕ) :
    0 < a (n+1) ∧ a (n+1) ∉ tab n ∧ (1 ≤ n → 1 < a (n+1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [appended, tab, OMA.S_oeis_a361629.next]
    | 1 => simp [appended, tab, OMA.S_oeis_a361629.next]
    | n + 2 =>
      have hh := best_prime (ih n (by omega)).1 ((ih (n+1) (by omega)).2.2 (by omega))
      obtain ⟨pos,dvd,novel⟩ := Nat.sInf_mem (available (tab (n+2)) hh)
      rw [greedy]
      exact ⟨pos,novel,fun _ => hh.one_lt.trans_le (Nat.le_of_dvd pos dvd)⟩

lemma selected_prime (n : ℕ) : (bestPrime (a (n+1)) (a (n+2))).Prime :=
  best_prime (fresh n).1 ((fresh (n+1)).2.2 (by omega))

lemma distinct {i j : ℕ} (hi : 1 ≤ i) (lt : i < j) : a i ≠ a j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  intro eq
  exact (fresh k).2.1 ((tab_mem k _).mpr ⟨i, hi, by omega, eq⟩)

/-- Reaching a power certifies an entire initial interval of multiples. -/
lemma covers {p k i : ℕ} (hp : p.Prime) (large : 2 < p^k) (hi : 1 ≤ i)
    (hit : a i = p^k) {m : ℕ} (hm : 1 ≤ m) (dvd : p ∣ m) (lt : m < p^k) :
    ∃ j, 1 ≤ j ∧ j < i ∧ a j = m := by
  have li : 3 ≤ i := by
    by_contra h
    have cases : i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl
    · have one : a 1 = 1 := rfl
      omega
    · have two : a 2 = 2 := rfl
      omega
  obtain ⟨n, hn⟩ : ∃ n, i = n+3 := ⟨i-3, by omega⟩
  subst i
  have selector := selected_prime n
  have hd : bestPrime (a (n+1)) (a (n+2)) ∣ p^k := by
    rw [← hit, greedy]
    exact (Nat.sInf_mem (available (tab (n+2)) selector)).2.1
  have eq := (Nat.prime_dvd_prime_iff_eq selector hp).mp (selector.dvd_of_dvd_pow hd)
  have old : m ∈ tab (n+2) := by
    by_contra absent
    have le : a (n+3) ≤ m := by
      rw [greedy, eq]
      exact Nat.sInf_le ⟨hm,dvd,absent⟩
    omega
  obtain ⟨j,hj,le,h⟩ := (tab_mem _ _).mp old
  exact ⟨j,hj,by omega,h⟩

lemma prime_powers_iff :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ↔
      ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ k i : ℕ, B < p^k ∧ 1 ≤ i ∧ a i = p^k := by
  constructor
  · intro bij p hp B
    have big : B < p^B := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le B)
    obtain ⟨i, pi, eq⟩ := bij.2.2 (show p^B ∈ {m : ℕ | 1 ≤ m} from
      show 1 ≤ p^B by omega)
    exact ⟨B, i, big, pi, eq⟩
  · intro powers
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | n) hn
      · exact False.elim (Nat.not_succ_le_zero 0 hn)
      · exact (fresh n).1
    · intro i hi j hj eq
      rcases lt_trichotomy i j with lt | rfl | gt
      · exact (distinct hi lt eq).elim
      · rfl
      · exact (distinct hj gt eq.symm).elim
    · intro m hm
      change 1 ≤ m at hm
      by_cases one : m = 1
      · exact ⟨1, show (1:ℕ) ≤ 1 from le_rfl, one.symm⟩
      obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd one
      obtain ⟨k,i,large,hi,hit⟩ := powers p hp (m+2)
      obtain ⟨j,hj,_,eq⟩ := covers hp (by omega : 2 < p^k) hi hit hm dvd (by omega)
      exact ⟨j,hj,eq⟩

theorem main : H1 → H2 → OMA.R_oeis_a361629_R1.H1 := by
  intro twos odds
  apply prime_powers_iff.mpr
  intro p hp
  by_cases eq : p = 2
  · subst p
    exact twos
  · exact odds p hp (lt_of_le_of_ne hp.two_le (Ne.symm eq))

end OMA.R_oeis_a361629_R1_H1_R1
