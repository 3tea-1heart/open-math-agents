import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1

/-!
A uniform pruning lemma at arbitrary depth for the branching case.
Follow odd prime divisors of 1+p inside S. A vertex in S has at most
one predecessor, and a divisor of the seed has none. Hence discarding
every root whose descendants ever touch a small prime has bounded cost.
The remaining components satisfy an exact product identity. Their
terminal vertices are Mersenne primes. The two open cases separate
components with exactly two terminals from those with at least three.

Uses the demand, seed and support lemmas from the imported reductions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1

private theorem same_root {R : ℕ → ℕ → Prop}
    (unique : ∀ {i j k}, R i k → R j k → i = j)
    {x y z : ℕ} (hx : ∀ i, ¬ R i x) (hy : ∀ i, ¬ R i y)
    (px : Relation.ReflTransGen R x z) (py : Relation.ReflTransGen R y z) :
    x = y := by
  induction px with
  | refl =>
    rcases py.cases_tail with eq | ⟨i,_,h⟩
    · exact eq
    · exact (hx i h).elim
  | @tail a b _ h ih =>
    rcases py.cases_tail with eq | ⟨i,pi,hi⟩
    · exact (hy a (eq ▸ h)).elim
    · have e := unique h hi
      subst i
      exact ih pi

/-- Charging the first bad vertex to its root costs no depth factor. -/
private theorem prune {R : ℕ → ℕ → Prop} (A B : Finset ℕ)
    (unique : ∀ {i j k}, R i k → R j k → i = j)
    (root : ∀ q ∈ A, ∀ i, ¬ R i q) :
    (A.filter (fun q => ∃ p ∈ B, Relation.ReflTransGen R q p)).card ≤ B.card := by
  let C := A.filter (fun q => ∃ p ∈ B, Relation.ReflTransGen R q p)
  have pick : ∀ q ∈ C, ∃ p ∈ B, Relation.ReflTransGen R q p :=
    fun q h => (mem_filter.mp h).2
  choose! f hf hr using pick
  apply card_le_card_of_injOn f
  · intro q hq
    exact hf q hq
  · intro x hx y hy eq
    exact same_root (R := R) (x := x) (y := y) (z := f x) unique (root x (mem_filter.mp hx).1) (root y (mem_filter.mp hy).1)
      (hr x hx) (eq.symm ▸ hr y hy)

/-- If a seed and an odd successor have a common prime in S, the
balance would require at least two copies where there is only one. -/
private theorem no_entry {c seed : ℕ} {S : Finset ℕ} {d : ℕ → ℕ}
    (hc : c ≠ 0) (hn : seed ≠ 0) (hp : ∀ p ∈ S, p.Prime)
    (ho : ∀ p ∈ S, ¬ p ∣ c) (hd : ∀ p ∈ S, d p ≠ 0)
    (bal : seed * (∏ p ∈ S, d p) ∣ c * ∏ p ∈ S, p)
    {q i : ℕ} (hq : q ∈ S) (hs : q ∣ seed) (hi : i ∈ S) (h : q ∣ d i) : False := by
  have ds := prod_ne_zero_iff.mpr hd
  have ps := prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  have v := (Nat.factorization_le_iff_dvd (mul_ne_zero hn ds) (mul_ne_zero hc ps)).mpr bal q
  rw [Nat.factorization_mul hn ds, Finsupp.add_apply, Nat.factorization_mul hc ps,
    Finsupp.add_apply, factorization_prime_prod hp, if_pos hq,
    Nat.factorization_eq_zero_of_not_dvd (ho q hq)] at v
  have x := (hp q hq).factorization_pos_of_dvd hn hs
  have y := (hp q hq).factorization_pos_of_dvd ds (h.trans (dvd_prod_of_mem d hi))
  omega

/-- The nonroot vertices are partitioned by parent. Count edges and
multiply vertex labels using the same disjoint union. -/
private theorem tree_totals {T : Finset ℕ} {q : ℕ} {d : ℕ → ℕ}
    (hq : q ∈ T) (sf : ∀ p ∈ T, Squarefree (d p))
    (cover : T.biUnion (fun p => (d p).primeFactors) = T.erase q)
    (disj : Set.PairwiseDisjoint (↑T : Set ℕ) (fun p => (d p).primeFactors))
    (branch : ∃ h ∈ T, 2 ≤ (d h).primeFactors.card) :
    (∏ p ∈ T, d p) = ∏ p ∈ T.erase q, p ∧ 2 ≤ (T.filter fun p => d p = 1).card := by
  constructor
  · rw [← cover, prod_biUnion disj]
    exact prod_congr rfl fun p hp => (Nat.prod_primeFactors_of_squarefree (sf p hp)).symm
  have edges : (∑ p ∈ T, (d p).primeFactors.card) = T.card - 1 := by
    rw [← card_biUnion disj, cover, card_erase_of_mem hq]
  obtain ⟨h,hh,h2⟩ := branch
  have count : (∑ p ∈ T, 1) <
      ∑ p ∈ T, ((d p).primeFactors.card + if d p = 1 then 1 else 0) := by
    apply sum_lt_sum
    · intro p hp
      split
      · omega
      · next ne =>
          have nz := (sf p hp).ne_zero
          have pos := card_pos.mpr (Nat.nonempty_primeFactors.mpr (show 1 < d p by omega))
          omega
    · exact ⟨h,hh,by omega⟩
  rw [sum_add_distrib, edges, ← card_filter] at count
  have hpos := card_pos.mpr (show T.Nonempty from ⟨q,hq⟩)
  simp only [sum_const, smul_eq_mul, mul_one] at count
  omega

/-- Components with exactly two Mersenne leaves. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let d := fun p : ℕ => ordCompl[2] (1+p)
      (S.filter (fun q =>
        (let h := (1+q)/2
        let z := ordCompl[2] (1+h)
        (q ∣ 2^(2^a.factorization 2)+1 ∧ 1+q=2*h ∧ Squarefree h ∧
          (∀ p∈h.primeFactors, max c 5 < p ∧ p∈S ∧ ¬p∣2^a+1 ∧
            ∀ r∈S, r≠q → ¬p∣ordCompl[2] (1+r)) ∧ h.Prime) ∧
        (Squarefree z ∧ 1<z ∧ ∀ r∈z.primeFactors,
          max c 5 < r ∧ r∈S ∧ ¬r∣2^a+1 ∧ r%3=1 ∧ ¬5∣1+r) ∧
        2≤z.primeFactors.card) ∧
        ∃ T : Finset ℕ, q ∈ T ∧ T ⊆ S ∧
          (∀ p ∈ T, max c M < p ∧ p % 3 = 1 ∧ ¬5 ∣ 1+p ∧
            Squarefree (d p) ∧ (d p).primeFactors ⊆ T) ∧
          (∏ p ∈ T, d p) = (∏ p ∈ T.erase q, p) ∧
          (T.filter fun p => d p = 1).card = 2)).card ≤ K

/-- Components with three or more Mersenne leaves. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let d := fun p : ℕ => ordCompl[2] (1+p)
      (S.filter (fun q =>
        (let h := (1+q)/2
        let z := ordCompl[2] (1+h)
        (q ∣ 2^(2^a.factorization 2)+1 ∧ 1+q=2*h ∧ Squarefree h ∧
          (∀ p∈h.primeFactors, max c 5 < p ∧ p∈S ∧ ¬p∣2^a+1 ∧
            ∀ r∈S, r≠q → ¬p∣ordCompl[2] (1+r)) ∧ h.Prime) ∧
        (Squarefree z ∧ 1<z ∧ ∀ r∈z.primeFactors,
          max c 5 < r ∧ r∈S ∧ ¬r∣2^a+1 ∧ r%3=1 ∧ ¬5∣1+r) ∧
        2≤z.primeFactors.card) ∧
        ∃ T : Finset ℕ, q ∈ T ∧ T ⊆ S ∧
          (∀ p ∈ T, max c M < p ∧ p % 3 = 1 ∧ ¬5 ∣ 1+p ∧
            Squarefree (d p) ∧ (d p).primeFactors ⊆ T) ∧
          (∏ p ∈ T, d p) = (∏ p ∈ T.erase q, p) ∧
          3 ≤ (T.filter fun p => d p = 1).card)).card ≤ K

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro two many c hc hpow
  obtain ⟨L,U,hu⟩ := two c hc hpow
  obtain ⟨J,V,hv⟩ := many c hc hpow
  let M := max 5 (max L J)
  let N := max c M
  let P := (range (N+1)).filter Nat.Prime
  let budget := ∑ p ∈ P, (c.factorization p + 1)
  refine ⟨5, N+1+budget+(U+V), ?_⟩
  intro a S
  dsimp only
  intro ha ht hcard box hp eq
  specialize hu a S ha ht hcard box hp eq
  specialize hv a S ha ht hcard box hp eq
  let d := fun p : ℕ => ordCompl[2] (1+p)
  let seed := 2^a+1
  let Root (q : ℕ) : Prop :=
        let h := (1+q)/2
        let z := ordCompl[2] (1+h)
        (q ∣ 2^(2^a.factorization 2)+1 ∧ 1+q=2*h ∧ Squarefree h ∧
          (∀ p∈h.primeFactors, max c 5 < p ∧ p∈S ∧ ¬p∣2^a+1 ∧
            ∀ r∈S, r≠q → ¬p∣ordCompl[2] (1+r)) ∧ h.Prime) ∧
        (Squarefree z ∧ 1<z ∧ ∀ r∈z.primeFactors,
          max c 5 < r ∧ r∈S ∧ ¬r∣2^a+1 ∧ r%3=1 ∧ ¬5∣1+r) ∧
        2≤z.primeFactors.card
  let A := S.filter Root
  let R (p r : ℕ) := p ∈ S ∧ r ∈ S ∧ r ∣ d p
  let Small := P.biUnion (fun l => S.filter (fun p => l ∣ d p))
  let B := range (N+1) ∪ Small
  let Bad := A.filter (fun q => ∃ p ∈ B, Relation.ReflTransGen R q p)
  let Part (q : ℕ) (T : Finset ℕ) (m : ℕ) :=
    q ∈ T ∧ T ⊆ S ∧
    (∀ p ∈ T, max c m < p ∧ p % 3 = 1 ∧ ¬5 ∣ 1+p ∧
      Squarefree (d p) ∧ (d p).primeFactors ⊆ T) ∧
    (∏ p ∈ T, d p) = (∏ p ∈ T.erase q, p)
  let Two := S.filter (fun q => Root q ∧ ∃ T : Finset ℕ, Part q T L ∧
      (T.filter fun p => d p = 1).card = 2)
  let Many := S.filter (fun q => Root q ∧ ∃ T : Finset ℕ, Part q T J ∧
      3 ≤ (T.filter fun p => d p = 1).card)
  have ps (q) (h : q ∈ S) := (hp q h).1
  have off (q) (h : q ∈ S) : ¬ q ∣ c := fun dv => (hp q h).2 (dvd_mul_of_dvd_right dv _)
  have oddS (q) (h : q ∈ S) : q ≠ 2 := by
    rintro rfl
    exact (hp _ h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have nz (p : ℕ) : d p ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+p ≠ 0)).ne'
  have sn : seed ≠ 0 := Nat.succ_ne_zero (2^a)
  have bal : seed * (∏ p ∈ S, d p) ∣ c * ∏ p ∈ S, p := by
    rw [← odd_balance_eq (by omega : 0 < a) hc (fun q h => ⟨ps q h,oddS q h⟩) eq]
    exact mul_dvd_mul (dvd_mul_right _ _) dvd_rfl
  have div := (dvd_mul_left (∏ p ∈ S, d p) seed).trans bal
  have unique : ∀ {i j k}, R i k → R j k → i = j := by
    intro i j k hi hj
    have cap := demand_budget hc.pos.ne' ps (fun p _ => nz p) div (ps k hi.2.1)
    rw [Nat.factorization_eq_zero_of_not_dvd (off k hi.2.1), if_pos hi.2.1] at cap
    exact card_le_one.mp cap i (mem_filter.mpr ⟨hi.1,hi.2.2⟩) j (mem_filter.mpr ⟨hj.1,hj.2.2⟩)
  have root (q) (hq : q ∈ A) : ∀ i, ¬ R i q := by
    intro i hi
    have f : q ∣ seed := (mem_filter.mp hq).2.1.1.trans (fermat_dvd_seed (by omega : 0 < a))
    exact no_entry hc.pos.ne' sn ps off (fun p _ => nz p) bal hi.2.1 f hi.1 hi.2.2
  have bad : Bad.card ≤ N+1+budget := by
    have sm : Small.card ≤ budget :=
      discard_small hc.pos.ne' ps (fun p _ => nz p) div (fun _ h => (mem_filter.mp h).2)
    exact (prune (R := R) A B unique root).trans ((card_union_le ..).trans
      (Nat.add_le_add (card_range _).le sm))
  have cover : A ⊆ Bad ∪ (Two ∪ Many) := by
    intro q hq
    by_cases hbad : q ∈ Bad
    · exact mem_union_left _ hbad
    apply mem_union_right
    obtain ⟨qs,rq⟩ := mem_filter.mp hq
    let T := S.filter (fun p => Relation.ReflTransGen R q p)
    have qt : q ∈ T := mem_filter.mpr ⟨qs,.refl⟩
    have sub : T ⊆ S := filter_subset ..
    have avoid (p) (pt : p ∈ T) : p ∉ B :=
      fun hb => hbad (mem_filter.mpr ⟨hq,p,hb,(mem_filter.mp pt).2⟩)
    have big (p) (pt : p ∈ T) : N < p := by
      by_contra! h
      exact avoid p pt (mem_union_left _ (mem_range.mpr (by omega)))
    have large (p) (pt : p ∈ T) (r) (rh : r ∈ (d p).primeFactors) : N < r := by
      by_contra! h
      exact avoid p pt (mem_union_right _ (mem_biUnion.mpr
        ⟨r,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_of_mem_primeFactors rh⟩,
          mem_filter.mpr ⟨sub pt,Nat.dvd_of_mem_primeFactors rh⟩⟩))
    have clean (p) (pt : p ∈ T) : Squarefree (d p) ∧ (d p).primeFactors ⊆ T := by
      have dv := (Nat.mul_dvd_mul_left seed (dvd_prod_of_mem d (sub pt))).trans bal
      obtain ⟨sf,all⟩ := clean_support (M := M) hc.pos.ne' sn (nz p) ps dv (large p pt)
      refine ⟨sf, fun r rh => ?_⟩
      have rs := (all r rh).2.1
      exact mem_filter.mpr ⟨rs,(mem_filter.mp pt).2.tail ⟨sub pt,rs,Nat.dvd_of_mem_primeFactors rh⟩⟩
    have children : T.biUnion (fun p => (d p).primeFactors) = T.erase q := by
      ext r
      rw [mem_biUnion, mem_erase]
      constructor
      · rintro ⟨p,pt,rh⟩
        have rt := (clean p pt).2 rh
        refine ⟨?_, rt⟩
        rintro rfl
        exact root _ hq p ⟨sub pt,sub rt,Nat.dvd_of_mem_primeFactors rh⟩
      · rintro ⟨ne,rt⟩
        obtain ⟨p,pr,e⟩ := (mem_filter.mp rt).2.cases_tail.resolve_left ne
        exact ⟨p,mem_filter.mpr ⟨e.1,pr⟩,Nat.mem_primeFactors.mpr ⟨ps r (sub rt),e.2.2,nz p⟩⟩
    have disj : Set.PairwiseDisjoint (↑T : Set ℕ) (fun p => (d p).primeFactors) := by
      intro i hi j hj ne
      apply disjoint_left.mpr
      intro k ki kj
      have ks := sub ((clean i hi).2 ki)
      exact ne (unique (k := k) ⟨sub hi,ks,Nat.dvd_of_mem_primeFactors ki⟩
        ⟨sub hj,ks,Nat.dvd_of_mem_primeFactors kj⟩)
    let h := (1+q)/2
    have ph : h.Prime := rq.1.2.2.2.2
    have hs := (rq.1.2.2.2.1 h (Nat.mem_primeFactors.mpr ⟨ph,dvd_rfl,ph.ne_zero⟩)).2.1
    have hd : h ∣ d q :=
      Nat.dvd_ordCompl_of_dvd_not_dvd (show h ∣ 1+q by rw [rq.1.2.1]; exact dvd_mul_left _ _)
        (fun dv => by rcases (Nat.dvd_prime ph).mp dv with e|e <;> have := (mem_Icc.mp (box hs)).1 <;> omega)
    have ht' : h ∈ T := mem_filter.mpr ⟨hs,Relation.ReflTransGen.single ⟨qs,hs,hd⟩⟩
    obtain ⟨prod,leaves⟩ := tree_totals (d := d) qt (fun p pt => (clean p pt).1)
      children disj ⟨h,ht',rq.2.2⟩
    have part (m : ℕ) (hm : m ≤ M) : Part q T m := by
      refine ⟨qt,sub,?_,prod⟩
      intro p pt
      have largep := big p pt
      have five : 5 ≤ N := (show 5 ≤ M from le_max_left ..).trans (le_max_right ..)
      have avoidPrime (l : ℕ) (pl : l.Prime) (odd : ¬2 ∣ l) (le : l ≤ N) : ¬l ∣ 1+p := by
        intro dv
        have lt := large p pt l (Nat.mem_primeFactors.mpr
          ⟨pl,Nat.dvd_ordCompl_of_dvd_not_dvd dv odd,nz p⟩)
        omega
      have no3 := avoidPrime 3 Nat.prime_three (by decide) (by omega)
      have no : ¬3 ∣ p := fun dv => by
        rcases (Nat.dvd_prime (ps p (sub pt))).mp dv with e|e <;> omega
      exact ⟨(max_le_max_left c hm).trans_lt largep,by omega,
        avoidPrime 5 (by decide) (by decide) five,clean p pt⟩
    rcases leaves.eq_or_lt with e|lt
    · exact mem_union_left _ (mem_filter.mpr ⟨qs,rq,T,part L
        ((le_max_left L J).trans (le_max_right ..)),e.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨qs,rq,T,part J
        ((le_max_right L J).trans (le_max_right ..)),lt⟩)
  have tbound : Two.card ≤ U := by
    refine (card_le_card ?_).trans hu
    intro q h
    obtain ⟨qs,rq,T,⟨qt,st,all,prod⟩,n⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨qs,rq,T,qt,st,all,prod,n⟩
  have mbound : Many.card ≤ V := by
    refine (card_le_card ?_).trans hv
    intro q h
    obtain ⟨qs,rq,T,⟨qt,st,all,prod⟩,n⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨qs,rq,T,qt,st,all,prod,n⟩
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add bad
    ((card_union_le ..).trans (Nat.add_le_add tbound mbound))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
