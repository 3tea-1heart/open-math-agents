import OMAReductions.R_oeis_a361629_R1_H1_R1_H1_R1

-- Step oeis-a361629.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a361629.R1.H1.R1.H1.R1
-- Credit: @czm111111
-- Source: https://oeis.org/A361629
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386779
-- Source: https://github.com/Brean0/open-math-agents/blob/21270baf48bcb7ee4caa94cb8a0cc761003cda7d/research/a361629-special-primes/README.md
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/739c9daca3d8c01ee32ce0ee5b5e9425ef87510e/proofs/oeis-a361629.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388014
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388553
-- The block description follows @Brean0 and the prime order
-- argument of @vika527. This is the first-occurrence argument of
-- my PR 388553 specialized to the condition in PR 388014.

open OMA.S_oeis_a361629
open OMA.R_oeis_a361629_R1_H1_R1 (fresh greedy available tab_mem selected_prime)
open OMA.R_oeis_a361629_R1_H1_R1_H1_R1 (escapes)

private lemma positive (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact (fresh k).1

private lemma next_term {n t : ℕ} (hn : 2 ≤ n) (ht : t.Prime)
    (pick : bestPrime (a (n-1)) (a n) = t) :
    t ∣ a (n+1) ∧ a (n+1) ∉ tab n ∧
      ∀ x, 0 < x → t ∣ x → x ∉ tab n → a (n+1) ≤ x := by
  have eq : a (n+1) = sInf {m : ℕ | 1 ≤ m ∧ t ∣ m ∧ m ∉ tab n} := by
    have h := greedy (n-2)
    rw [show n-2+3 = n+1 by omega,show n-2+2 = n by omega,
      show n-2+1 = n-1 by omega,pick] at h
    exact h
  rw [eq]
  have m := Nat.sInf_mem (available (tab n) ht)
  exact ⟨m.2.1,m.2.2,fun x hx d h => Nat.sInf_le ⟨hx,d,h⟩⟩

/-- A trigger always divides one of the two preceding terms. -/
private lemma trigger (n : ℕ) (hn : 2 ≤ n) :
    let c := bestPrime (a (n-1)) (a n)
    c.Prime ∧ (c ∣ a (n-1) ∨ c ∣ a n) := by
  have prime := selected_prime (n-2)
  rw [show n-2+1 = n-1 by omega,show n-2+2 = n by omega] at prime
  refine ⟨prime,prime.dvd_mul.mp ?_⟩
  let x := a (n-1)
  let y := a n
  let P := (x*y).primeFactors
  let S := if ∃ q ∈ P, cnt x y q = 1 then 1 else 2
  let A := P.filter (fun q => cnt x y q = S)
  have mem : A.Nonempty := by
    by_contra h
    have e : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have z : (A.sup id : ℕ) = 0 := by simp [e]
    exact prime.ne_zero z
  obtain ⟨t,ht,eq⟩ := Finset.sup_mem_of_nonempty (f := id) mem
  change A.sup id ∣ x*y
  rw [← eq]
  exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp ht).1).2.1

/-- Some term contains a prime at least as large as p. -/
private lemma large_factor (p : ℕ) (hp : p.Prime) :
    ∃ i, 1 ≤ i ∧ ∃ r : ℕ, r.Prime ∧ p ≤ r ∧ r ∣ a i := by
  by_contra h
  have small (i : ℕ) (hi : 1 ≤ i) (r : ℕ) (hr : r.Prime) (d : r ∣ a i) : r < p :=
    lt_of_not_ge fun le => h ⟨i,hi,r,hr,le,d⟩
  obtain ⟨N,big⟩ := escapes (p*p)
  let n := N+2
  let c := bestPrime (a (n-1)) (a n)
  obtain ⟨hc,d⟩ := trigger n (by omega)
  have cp : c < p := d.elim (small _ (by omega) c hc) (small _ (by omega) c hc)
  have absent : c*p ∉ tab n := by
    intro mem
    obtain ⟨i,hi,_,eq⟩ := (tab_mem _ _).mp mem
    exact h ⟨i,hi,p,hp,le_rfl,by rw [eq]; exact dvd_mul_left _ _⟩
  have le := (next_term (by omega : 2 ≤ n) hc rfl).2.2 (c*p)
    (Nat.mul_pos hc.pos hp.pos) (dvd_mul_right _ _) absent
  exact (big n (by omega)).not_ge (le.trans (Nat.mul_le_mul_right _ cp.le))

theorem OMA.solution : OMA.R_oeis_a361629_R1_H1_R1_H1_R1.H1 := by
  intro p hp large
  classical
  let H := large_factor p hp
  let i := Nat.find H
  obtain ⟨hi,r,hr,pr,dvd⟩ := Nat.find_spec H
  have small (l : ℕ) (hl : 1 ≤ l) (li : l < i) (t : ℕ) (ht : t.Prime) (d : t ∣ a l) :
      t < p := lt_of_not_ge fun le => Nat.find_min H li ⟨hl,t,ht,le,d⟩
  have start : 3 ≤ i := by
    have dr : r ∣ a i := dvd
    by_contra! lt
    have e : i = 1 ∨ i = 2 := by change 1 ≤ i at hi; omega
    have bd := Nat.le_of_dvd (positive i hi) dr
    rcases e with e|e
    · rw [e,show a 1 = 1 by rfl] at bd
      omega
    · rw [e,show a 2 = 2 by rfl] at bd
      omega
  let n := i-1
  have eq : n+1 = i := by omega
  let c := bestPrime (a (n-1)) (a n)
  obtain ⟨hc,d⟩ := trigger n (by omega)
  have cp : c < p := d.elim (small _ (by omega) (by omega) c hc)
    (small _ (by omega) (by omega) c hc)
  obtain ⟨div,_,least⟩ := next_term (by omega : 2 ≤ n) hc rfl
  rw [eq] at div least
  have absent : c*p ∉ tab n := by
    intro mem
    obtain ⟨l,hl,le,h⟩ := (tab_mem _ _).mp mem
    exact lt_irrefl p (small l hl (by omega) p hp (by rw [h]; exact dvd_mul_left _ _))
  have lo : c*p ≤ a i := by
    have co : c.Coprime r := (Nat.coprime_primes hc hr).mpr (by omega)
    exact (Nat.mul_le_mul_left _ pr).trans
      (Nat.le_of_dvd (positive i hi) (co.mul_dvd_of_dvd_of_dvd div dvd))
  have hit : a i = c*p :=
    le_antisymm (least _ (Nat.mul_pos hc.pos hp.pos) (dvd_mul_right _ _) absent) lo
  let S := {l : ℕ | 1 ≤ l ∧ p ∣ a l}
  have mem : i ∈ S := ⟨hi,by rw [hit]; exact dvd_mul_left _ _⟩
  have first : sInf S = i := by
    have m := Nat.sInf_mem (show S.Nonempty from ⟨i,mem⟩)
    exact (Nat.sInf_le mem).antisymm (le_of_not_gt fun h =>
      lt_irrefl p (small _ m.1 h p hp m.2))
  dsimp only
  rw [first]
  exact ⟨start,⟨c,hc,cp,hit⟩,small⟩
