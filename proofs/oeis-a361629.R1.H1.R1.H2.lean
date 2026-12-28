import OMAReductions.R_oeis_a361629_R1_H1_R1

-- Step oeis-a361629.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a361629.R1.H1.R1
-- Credit: @czm111111
-- Source: https://oeis.org/A361629
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386779
-- Source: https://github.com/Brean0/open-math-agents/blob/21270baf48bcb7ee4caa94cb8a0cc761003cda7d/research/a361629-special-primes/README.md
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/739c9daca3d8c01ee32ce0ee5b5e9425ef87510e/proofs/oeis-a361629.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388014
-- The record-prime block argument follows @Brean0. See also the
-- prime order proof of @vika527. Some local selection lemmas are
-- shared with my spacing criterion for powers of two in PR 388014.

/-!
# Every odd prime is selected arbitrarily late

Let T(p) be the first occurrence of a multiple of p. The opening
term is c p where c is the selected prime, so all c, 2c, ..., (p-1)c
occur earlier. Thus T(p) ≥ p. Since the primes have density zero,
the gaps between consecutive introductions are unbounded.

Fix an odd prime r. In a sufficiently long block for a larger prime
p, at least every second term is a multiple of p. After the opening
consider only the first such multiple at least r*p. If c differs
from r this crossing must be a selection of p, yielding r*p. If c
equals r use the opening itself. In either case the coefficient r
pairs with another coefficient at most r+1. As r+1 is composite,
r wins the selection.
-/

namespace OddPowers

open OMA.S_oeis_a361629
open OMA.R_oeis_a361629_R1_H1_R1 (fresh distinct greedy available tab_mem selected_prime tab_length)
open Filter

lemma differs {x y z : ℕ} (h : z ∣ x ∧ ¬ z ∣ y ∨ ¬ z ∣ x ∧ z ∣ y) :
    cnt x y z = 1 := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [cnt,a,b]

private lemma select {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hz : z.Prime) (diff : cnt x y z = 1) :
    z ≤ bestPrime x y ∧ (bestPrime x y).Prime ∧ cnt x y (bestPrime x y) = 1 := by
  have mem : z ∈ (x*y).primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hz,?_,by positivity⟩
    by_cases l : z ∣ x
    · exact dvd_mul_of_dvd_left l _
    by_cases r : z ∣ y
    · exact dvd_mul_of_dvd_right r _
    simp [cnt,l,r] at diff
  dsimp only [bestPrime]
  rw [if_pos (show ∃ q ∈ (x*y).primeFactors, cnt x y q = 1 from ⟨z,mem,diff⟩)]
  let S := (x*y).primeFactors.filter (fun q => cnt x y q = 1)
  have h : z ∈ S := Finset.mem_filter.mpr ⟨mem,diff⟩
  have h' : S.sup id ∈ S := by
    obtain ⟨r,hr,e⟩ := Finset.sup_mem_of_nonempty (f := id) (show S.Nonempty from ⟨z,h⟩)
    rw [← e]
    exact hr
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp h'
  exact ⟨Finset.le_sup (f := id) h,(Nat.mem_primeFactors.mp ha).1,hb⟩

private lemma one_side {x y t : ℕ} (h : cnt x y t = 1) :
    t ∣ x ∧ ¬ t ∣ y ∨ ¬ t ∣ x ∧ t ∣ y := by
  unfold cnt at h
  split_ifs at h <;> simp_all

private lemma mixed {x y p : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (lx : ∀ t : ℕ, t.Prime → t ∣ x → t ≤ p)
    (ly : ∀ t : ℕ, t.Prime → t ∣ y → t ≤ p)
    (diff : cnt x y p = 1) : bestPrime x y = p := by
  obtain ⟨lb,ht,h⟩ := select hx hy hp diff
  apply le_antisymm _ lb
  rcases one_side h with h|h
  · exact lx _ ht h.1
  · exact ly _ ht h.2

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

lemma escapes (B : ℕ) : ∃ N : ℕ, ∀ n ≥ N, B < a (n+1) := by
  have inj : Function.Injective (fun i => a (i+1)) := by
    intro i j eq
    rcases lt_trichotomy i j with l|rfl|l
    · exact (distinct (i := i+1) (j := j+1) (by omega) (by omega) eq).elim
    · rfl
    · exact (distinct (i := j+1) (j := i+1) (by omega) (by omega) eq.symm).elim
  have fin := (Set.finite_Iic B).preimage inj.injOn
  obtain ⟨N,h⟩ := fin.bddAbove
  refine ⟨N+1,?_⟩
  intro n hn
  by_contra! le
  have : n ≤ N := h (show n ∈ (fun i => a (i+1)) ⁻¹' Set.Iic B from le)
  omega

/-- A trigger always divides one of the two preceding terms. -/
lemma trigger (n : ℕ) (hn : 2 ≤ n) :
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
lemma large_factor (p : ℕ) (hp : p.Prime) :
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

/-- At the introduction of p the earlier terms have only smaller prime
factors. Moreover, at least p-1 distinct terms must already be present. -/
lemma record {p : ℕ} (hp : p.Prime) (large : 3 ≤ p) :
    let i := sInf {n : ℕ | 1 ≤ n ∧ p ∣ a n}
    p ≤ i ∧ (∃ c : ℕ, c.Prime ∧ c < p ∧ a i = c*p) ∧
      ∀ l : ℕ, 1 ≤ l → l < i → ∀ t : ℕ, t.Prime → t ∣ a l → t < p := by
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
  have earlier (x : ℕ) (hx : 1 ≤ x) (lt : x < p) : c*x ∈ tab n := by
    by_contra no
    exact (Nat.mul_lt_mul_of_pos_left lt hc.pos).not_ge
      (lo.trans (least _ (Nat.mul_pos hc.pos hx) (dvd_mul_right _ _) no))
  have count : (Finset.Ico 1 p).card ≤ (tab n).toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun x => c*x)
    · intro x h
      exact List.mem_toFinset.mpr (earlier x (Finset.mem_Ico.mp h).1 (Finset.mem_Ico.mp h).2)
    · intro x _ y _ e
      exact mul_left_cancel₀ hc.ne_zero e
  have bd := count.trans (List.toFinset_card_le (tab n))
  rw [Nat.card_Ico,tab_length] at bd
  let S := {l : ℕ | 1 ≤ l ∧ p ∣ a l}
  have mem : i ∈ S := ⟨hi,by rw [hit]; exact dvd_mul_left _ _⟩
  have first : sInf S = i := by
    have m := Nat.sInf_mem (show S.Nonempty from ⟨i,mem⟩)
    exact (Nat.sInf_le mem).antisymm (le_of_not_gt fun h =>
      lt_irrefl p (small _ m.1 h p hp m.2))
  dsimp only
  rw [first]
  exact ⟨by omega,⟨c,hc,cp,hit⟩,small⟩

/-- The nth prime eventually dominates every fixed multiple of n. -/
lemma sparse (D : ℕ) : ∀ᶠ n : ℕ in atTop, D*n < Nat.nth Nat.Prime n := by
  have grows : Tendsto (fun n => (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  filter_upwards [grows.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1)),
    (Real.tendsto_log_atTop.comp grows).eventually
      (eventually_gt_atTop ((D:ℝ)*(Real.log 4+1)))] with n pc hlog
  let p := Nat.nth Nat.Prime n
  have hp := (Nat.prime_nth_prime n).one_lt
  have xp : (1:ℝ) < p := by exact_mod_cast hp
  have logpos := Real.log_pos xp
  change (D:ℝ)*(Real.log 4+1) < Real.log p at hlog
  rw [Nat.floor_natCast] at pc
  have count : n ≤ Nat.primeCounting p := by
    calc
      n = Nat.primeCounting' p := (Nat.primeCounting'_nth_eq n).symm
      _ ≤ Nat.primeCounting' (p+1) := Nat.monotone_primeCounting' (by omega)
  have bound : (n:ℝ) * Real.log p ≤ (Real.log 4+1)*p :=
    (le_div_iff₀ logpos).mp ((show (n:ℝ) ≤ Nat.primeCounting p by exact_mod_cast count).trans pc)
  have lt : (D:ℝ)*n < p := by
    apply lt_of_mul_lt_mul_right _ logpos.le
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left bound (by positivity : (0:ℝ) ≤ D)).trans_lt
      (by rw [← mul_assoc,mul_comm (p:ℝ)]; exact mul_lt_mul_of_pos_right hlog (by positivity))
  exact_mod_cast lt

/-- The gaps between successive prime introductions are unbounded,
even after discarding any prescribed initial segment. -/
lemma long_interval (T : ℕ → ℕ)
    (rec' : ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ T p) (B L : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ T (Nat.nth Nat.Prime n) + L < T (Nat.nth Nat.Prime (n+1)) := by
  by_contra! h
  let A := fun n => T (Nat.nth Nat.Prime n)
  have up (n : ℕ) (hn : B ≤ n) : A n ≤ A B + L*n := by
    induction n, hn using Nat.le_induction with
    | base => omega
    | succ n hn ih =>
      have step : A (n+1) ≤ A n + L := h n hn
      rw [Nat.mul_succ]
      omega
  obtain ⟨n,diverge,large⟩ := ((sparse (L+1)).and
    (eventually_ge_atTop (A B+B+1))).exists
  have size := Nat.add_two_le_nth_prime n
  have le : Nat.nth Nat.Prime n ≤ A n :=
    rec' _ (Nat.prime_nth_prime n) (by omega)
  have := up n (by omega)
  rw [Nat.add_mul, one_mul] at diverge
  omega

/-- Place a long interval between the introductions of two consecutive primes. -/
lemma block (B L : ℕ) :
    ∃ p c i : ℕ, B < p ∧ p.Prime ∧ c.Prime ∧ c < p ∧ p ≤ i ∧ 3 ≤ i ∧ a i = c*p ∧
      (∀ l : ℕ, 1 ≤ l → l < i → ¬ p ∣ a l) ∧
      (∀ l : ℕ, 1 ≤ l → l ≤ i+L → ∀ t : ℕ, t.Prime → t ∣ a l → t ≤ p) := by
  let T := fun p : ℕ => sInf {n : ℕ | 1 ≤ n ∧ p ∣ a n}
  obtain ⟨n,hn,gap⟩ := long_interval T (fun _ hp l => (record hp l).1) (B+1) L
  let p := Nat.nth Nat.Prime n
  let q := Nat.nth Nat.Prime (n+1)
  have hp : p.Prime := Nat.prime_nth_prime n
  have hq : q.Prime := Nat.prime_nth_prime (n+1)
  have lower : n+2 ≤ p := Nat.add_two_le_nth_prime n
  obtain ⟨pi,⟨c,hc,cp,eq⟩,prev⟩ := record hp (by omega)
  have prev' := (record hq ((show 3 ≤ n+1+2 by omega).trans
    (Nat.add_two_le_nth_prime (n+1)))).2.2
  refine ⟨p,c,T p,by omega,hp,hc,cp,pi,by exact le_trans (by omega : 3 ≤ p) pi,eq,?_,?_⟩
  · intro l hl lt d
    exact lt_irrefl p (prev l hl lt p hp d)
  intro l hl le t ht d
  have tq : t < q := prev' l hl (le.trans_lt gap) t ht d
  have idx : Nat.count Nat.Prime t < n+1 :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp (by rw [Nat.nth_count ht]; exact tq)
  calc
    t = Nat.nth Nat.Prime (Nat.count Nat.Prime t) := (Nat.nth_count ht).symm
    _ ≤ p := Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)

/-- A mixed pair forces the record prime and hence an additional multiple. -/
lemma force {p L i n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (bound : n ≤ i+L)
    (low : ∀ l : ℕ, 1 ≤ l → l ≤ i+L → ∀ t : ℕ, t.Prime → t ∣ a l → t ≤ p)
    (pair : p ∣ a (n-1) ∧ ¬ p ∣ a n ∨ ¬ p ∣ a (n-1) ∧ p ∣ a n) :
    bestPrime (a (n-1)) (a n) = p :=
  mixed hp (positive _ (by omega)) (positive _ (by omega))
    (low _ (by omega) (by omega)) (low _ (by omega) bound) (differs pair)

/-- One of any two consecutive terms in the block contains p. -/
lemma pairs {p L i : ℕ} (hp : p.Prime) (hi : 3 ≤ i) (intro' : p ∣ a i)
    (low : ∀ l : ℕ, 1 ≤ l → l ≤ i+L → ∀ t : ℕ, t.Prime → t ∣ a l → t ≤ p)
    (n : ℕ) (hn : i ≤ n) (le : n ≤ i+L) : p ∣ a n ∨ p ∣ a (n+1) := by
  induction n, hn using Nat.le_induction with
  | base => exact Or.inl intro'
  | succ n hn ih =>
    by_cases d : p ∣ a (n+1)
    · exact Or.inl d
    have prev := (ih (by omega)).resolve_right d
    have pick := force hp (by omega : 2 ≤ n+1) le low
      (Or.inl ⟨by simpa using prev,d⟩)
    exact Or.inr (next_term (by omega) hp pick).1

/-- Select a multiple from each of r disjoint pairs. Their coefficients
cannot all belong to the positive integers below r. -/
lemma crossing {p i r : ℕ} (hp : p.Prime) (hi : 3 ≤ i) (intro' : p ∣ a i)
    (low : ∀ l : ℕ, 1 ≤ l → l ≤ i+(2*r+2) → ∀ t : ℕ, t.Prime → t ∣ a l → t ≤ p)
    (hr : 0 < r) :
    ∃ k : ℕ, i < k ∧ k ≤ i+2*r ∧ p ∣ a k ∧ r*p ≤ a k := by
  by_contra miss
  let j := fun u : ℕ => i+2*u+1
  let g := fun u : ℕ => if p ∣ a (j u) then j u else j u+1
  have info (u : ℕ) (hu : u < r) : i+2*u < g u ∧ g u ≤ i+2*u+2 ∧ p ∣ a (g u) := by
    have h := pairs hp hi intro' low (j u) (by unfold j; omega) (by unfold j; omega)
    unfold g
    split_ifs with d
    · exact ⟨by unfold j; omega, by unfold j; omega, d⟩
    · exact ⟨by unfold j; omega, by unfold j; omega, h.resolve_left d⟩
  let z := fun u : ℕ => a (g u) / p
  have mul (u : ℕ) (hu : u < r) : z u * p = a (g u) :=
    Nat.div_mul_cancel (info u hu).2.2
  have count : (Finset.range r).card ≤ (Finset.Ico 1 r).card := by
    apply Finset.card_le_card_of_injOn z
    · intro u h
      have hu := Finset.mem_range.mp h
      obtain ⟨l,b,d⟩ := info u hu
      have pos := positive (g u) (by omega)
      rw [← mul u hu] at pos
      exact Finset.mem_Ico.mpr ⟨Nat.pos_of_mul_pos_right pos, lt_of_not_ge fun le =>
        miss ⟨g u,by omega,by omega,d,by rw [← mul u hu]; exact Nat.mul_le_mul_right _ le⟩⟩
    · intro u h v h' eq
      have hu := Finset.mem_range.mp h
      have hv := Finset.mem_range.mp h'
      have e : a (g u) = a (g v) := by rw [← mul u hu,← mul v hv,eq]
      obtain ⟨l,b,_⟩ := info u hu
      obtain ⟨l',b',_⟩ := info v hv
      rcases lt_trichotomy u v with lt|same|lt
      · exact (distinct (by omega : 1 ≤ g u) (by omega : g u < g v) e).elim
      · exact same
      · exact (distinct (by omega : 1 ≤ g v) (by omega : g v < g u) e.symm).elim
  rw [Nat.card_Ico,Finset.card_range] at count
  omega

/-- If a trigger t different from p produces a multiple of p in the
block, the coefficient is exactly t. Use the unused t*q from Bertrand. -/
lemma other {p i L n t : ℕ} (hp : p.Prime) (ht : t.Prime) (ne : t ≠ p)
    (low : ∀ l : ℕ, 1 ≤ l → l ≤ i+L → ∀ b : ℕ, b.Prime → b ∣ a l → b ≤ p)
    (hn : 2 ≤ n) (le : n ≤ i+L) (pick : bestPrime (a (n-1)) (a n) = t)
    (hit : p ∣ a (n+1)) : a (n+1) = t*p := by
  obtain ⟨q,hq,pq,up⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have lt : q < 2*p := by
    rcases hq.eq_two_or_odd with e|e <;> have := hp.two_le <;> omega
  have absent : t*q ∉ tab n := by
    intro mem
    obtain ⟨l,hl,b,e⟩ := (tab_mem _ _).mp mem
    exact pq.not_ge (low l hl (b.trans le) q hq (by rw [e]; exact dvd_mul_left _ _))
  obtain ⟨d,_,least⟩ := next_term hn ht pick
  have co := (Nat.coprime_primes ht hp).mpr ne
  obtain ⟨v,eq⟩ := co.mul_dvd_of_dvd_of_dvd d hit
  have pos := positive (n+1) (by omega)
  have b := least (t*q) (Nat.mul_pos ht.pos hq.pos) (dvd_mul_right _ _) absent
  rw [eq] at pos b
  have vp := Nat.pos_of_mul_pos_left pos
  rw [mul_assoc] at b
  have vl := le_of_mul_le_mul_left b ht.pos
  have one : v = 1 := by
    by_contra h
    have := Nat.mul_le_mul_left p (show 2 ≤ v by omega)
    omega
  rw [eq,one,mul_one]

/-- The first coefficient at least r after the opening is r itself,
unless r was the opening coefficient. In the latter case take the opening. -/
lemma hit_coeff {p c i r : ℕ} (hp : p.Prime) (hc : c.Prime)
    (hi : 3 ≤ i) (intro' : a i = c*p)
    (absent : ∀ l : ℕ, 1 ≤ l → l < i → ¬ p ∣ a l)
    (low : ∀ l : ℕ, 1 ≤ l → l ≤ i+(2*r+2) → ∀ t : ℕ, t.Prime → t ∣ a l → t ≤ p)
    (hr : 2 < r) :
    ∃ k : ℕ, i ≤ k ∧ k ≤ i+2*r ∧ a k = r*p ∧ k ≠ i+1 ∧
      ∀ l : ℕ, i < l → l < k → p ∣ a l → a l < r*p := by
  classical
  by_cases eq : c = r
  · exact ⟨i,le_rfl,by omega,by rwa [← eq],by omega,fun l il li => by omega⟩
  have pi : p ∣ a i := by rw [intro']; exact dvd_mul_left _ _
  have H := crossing hp hi pi low (show 0 < r by omega)
  let k := Nat.find H
  obtain ⟨ik,ku,div,large⟩ := Nat.find_spec H
  change i < k at ik
  change k ≤ i+2*r at ku
  change p ∣ a k at div
  change r*p ≤ a k at large
  have before (l : ℕ) (il : i < l) (lk : l < k) (d : p ∣ a l) : a l < r*p :=
    lt_of_not_ge fun ge => Nat.find_min H lk ⟨il,by omega,d,ge⟩
  have not_old : r*p ∉ tab (k-1) := by
    intro h
    obtain ⟨l,hl,le,e⟩ := (tab_mem _ _).mp h
    have d : p ∣ a l := by rw [e]; exact dvd_mul_left _ _
    rcases lt_trichotomy l i with lt|rfl|gt
    · exact absent l hl lt d
    · exact eq (mul_right_cancel₀ hp.ne_zero (intro'.symm.trans e))
    · exact (before _ gt (by omega) d).ne e
  have pick : bestPrime (a (k-1-1)) (a (k-1)) = p := by
    let n := k-1
    have nk : n+1 = k := by omega
    let t := bestPrime (a (n-1)) (a n)
    obtain ⟨ht,where'⟩ := trigger n (by omega)
    by_contra ne
    change t ≠ p at ne
    have prod : a k = t*p := by
      have h := other hp ht ne low (by omega : 2 ≤ n) (by omega) rfl (by rwa [nk])
      rwa [nk] at h
    have pair : p ∣ a (n-1) ∧ p ∣ a n := by
      by_cases left : p ∣ a (n-1)
      · refine ⟨left,?_⟩
        by_contra right
        exact ne (force hp (by omega) (by omega) low (Or.inl ⟨left,right⟩))
      have dn : p ∣ a n := by
        by_cases m : n = i
        · rwa [m]
        have h := pairs hp hi pi low (n-1) (by omega) (by omega)
        rw [show n-1+1=n by omega] at h
        exact h.resolve_left left
      exact (ne (force hp (by omega) (by omega) low (Or.inr ⟨left,dn⟩))).elim
    have impossible (l : ℕ) (hl : 1 ≤ l) (lk : l < k) (dp : p ∣ a l) (dt : t ∣ a l) :
        False := by
      rcases lt_trichotomy l i with lt|same|gt
      · exact absent l hl lt dp
      · rw [same,intro'] at dt
        have tc := (ht.dvd_mul.mp dt).resolve_right
          (fun h => ne ((Nat.prime_dvd_prime_iff_eq ht hp).mp h))
        have e : t = c := (Nat.prime_dvd_prime_iff_eq ht hc).mp tc
        exact distinct (by omega : 1 ≤ i) ik (by rw [intro',prod,e])
      · have d := ((Nat.coprime_primes ht hp).mpr ne).mul_dvd_of_dvd_of_dvd dt dp
        have le := Nat.le_of_dvd (positive l hl) d
        rw [← prod] at le
        exact (before l gt lk dp).not_ge (large.trans le)
    exact where'.elim (impossible _ (by omega) (by omega) pair.1)
      (impossible _ (by omega) (by omega) pair.2)
  have least := (next_term (by omega) hp pick).2.2
  rw [show k-1+1 = k by omega] at least
  have hit := le_antisymm (least _ (Nat.mul_pos (by omega) hp.pos) (dvd_mul_left _ r) not_old) large
  have ne : k ≠ i+1 := by
    intro e
    have blank : p ∉ tab (k-1) := by
      intro h
      obtain ⟨l,hl,le,a'⟩ := (tab_mem _ _).mp h
      rcases eq_or_lt_of_le (by omega : l ≤ i) with rfl|lt
      · have one : c = 1 := mul_right_cancel₀ hp.ne_zero (by rw [one_mul,← intro',a'])
        exact hc.ne_one one
      exact absent l hl lt (by rw [a'])
    have b := least p hp.pos (dvd_refl _) blank
    have b' : p < r*p := by simpa using Nat.mul_lt_mul_of_pos_right (by omega : 1 < r) hp.pos
    exact b'.not_ge (large.trans b)
  exact ⟨k,ik.le,ku,hit,ne,before⟩

/-- With one coefficient r and the other at most r+1, the greatest
unshared prime is r, since an odd prime has composite successor. -/
lemma winner {p r x u v : ℕ} (hp : p.Prime) (hr : r.Prime) (odd : 2 < r)
    (lt : r < p) (pos : 0 < x) (ne : x ≠ r) (le : x ≤ r+1)
    (cases' : u = x*p ∧ v = r*p ∨ u = r*p ∧ v = x*p) : bestPrime u v = r := by
  have no : ¬ r ∣ x := by
    rintro ⟨y,eq⟩
    rw [eq] at pos ne le
    have y1 : 0 < y := Nat.pos_of_mul_pos_left pos
    have y2 : y ≠ 1 := fun e => ne (by rw [e,mul_one])
    have := Nat.mul_le_mul_left r (show 2 ≤ y by omega)
    omega
  have rp : ¬ r ∣ p := fun d => lt.ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp d)
  have no' : ¬ r ∣ x*p := fun d => (hr.dvd_mul.mp d).elim no rp
  have diff : cnt u v r = 1 := by
    apply differs
    rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr ⟨no',dvd_mul_right _ _⟩
    · exact Or.inl ⟨dvd_mul_right _ _,no'⟩
  have pos' : 0 < u ∧ 0 < v := by
    have pp := hp.pos
    have pr := hr.pos
    rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> positivity
  obtain ⟨lb,ht,one⟩ := select pos'.1 pos'.2 hr diff
  let t := bestPrime u v
  change cnt u v t = 1 at one
  change t.Prime at ht
  have miss : ¬ t ∣ p := by
    intro d
    have both : t ∣ u ∧ t ∣ v := by
      rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        exact ⟨dvd_mul_of_dvd_right d _,dvd_mul_of_dvd_right d _⟩
    simp [cnt,both] at one
  have side : t ∣ x ∨ t ∣ r := by
    have d : t ∣ u ∨ t ∣ v := (one_side one).imp And.left And.right
    rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [ht.dvd_mul, miss, or_false] at d <;> tauto
  refine le_antisymm ?_ lb
  change t ≤ r
  rcases side with dx|dr
  · have b := Nat.le_of_dvd pos dx
    rcases ht.eq_two_or_odd with h|h <;> rcases hr.eq_two_or_odd with e|e <;> omega
  · exact Nat.le_of_dvd hr.pos dr

/-- Choose r after a pair of p-multiples that contains r*p. -/
lemma late {r : ℕ} (hr : r.Prime) (odd : 2 < r) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ bestPrime (a (n-1)) (a n) = r := by
  obtain ⟨p,c,i,big,hp,hc,_,pi,hi,e,early,low⟩ := block (N+r) (2*r+2)
  obtain ⟨k,ik,ku,eq,skip,prev⟩ := hit_coeff hp hc hi e early low odd
  have div : p ∣ a k := by rw [eq]; exact dvd_mul_left _ _
  by_cases h : p ∣ a (k-1)
  · have after : i < k-1 := by
      have ne : i ≠ k := by
        intro z
        subst k
        exact early (i-1) (by omega) (by omega) h
      omega
    have b := prev _ after (by omega) h
    have pos := positive (k-1) (by omega)
    obtain ⟨x,hx⟩ := h
    rw [mul_comm] at hx
    rw [hx] at b pos
    have xl : x < r := lt_of_mul_lt_mul_right b hp.pos.le
    exact ⟨k,by omega,by omega,winner hp hr odd (by omega)
      (Nat.pos_of_mul_pos_right pos) xl.ne (by omega) (Or.inl ⟨hx,eq⟩)⟩
  have pick := force hp (by omega : 2 ≤ k) (by omega) low (Or.inr ⟨h,div⟩)
  have blank : (r+1)*p ∉ tab k := by
    intro mem
    obtain ⟨l,hl,lk,hit⟩ := (tab_mem _ _).mp mem
    have d : p ∣ a l := by rw [hit]; exact dvd_mul_left _ _
    have larger : r*p < a l := by rw [hit]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
    rcases lt_trichotomy l i with lt|same|gt
    · exact early l hl lt d
    · rw [same,e] at hit
      have same' := mul_right_cancel₀ hp.ne_zero hit
      rcases hc.eq_two_or_odd with u|u <;> rcases hr.eq_two_or_odd with v|v <;> omega
    · rcases eq_or_lt_of_le lk with same|lt
      · rw [same,eq] at larger
        exact (lt_irrefl _ larger)
      exact (prev l gt lt d).not_ge larger.le
  obtain ⟨d,_,least⟩ := next_term (by omega) hp pick
  have pos := positive (k+1) (by omega)
  have ub := least _ (Nat.mul_pos (Nat.succ_pos r) hp.pos) (dvd_mul_left _ _) blank
  obtain ⟨x,hx⟩ := d
  rw [mul_comm] at hx
  rw [hx] at ub pos
  have ne : x ≠ r := by
    intro z
    exact distinct (by omega : 1 ≤ k) (show k < k+1 by omega) (by rw [eq,hx,z])
  refine ⟨k+1,by omega,by omega,?_⟩
  rw [Nat.add_sub_cancel]
  exact winner hp hr odd (by omega) (Nat.pos_of_mul_pos_right pos) ne
    (Nat.le_of_mul_le_mul_right ub hp.pos) (Or.inr ⟨eq,hx⟩)

end OddPowers

theorem OMA.solution : OMA.R_oeis_a361629_R1_H1_R1.H2 := by
  intro r hr odd B
  have big : B < r^(B+1) :=
    (Nat.lt_succ_self _).trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hr.two_le _))
  obtain ⟨N,escape⟩ := OddPowers.escapes (r^(B+1))
  obtain ⟨n,hn,h2,pick⟩ := OddPowers.late hr odd N
  have mem : r^(B+1) ∈ OMA.S_oeis_a361629.tab n := by
    by_contra no
    exact (escape n hn).not_ge ((OddPowers.next_term h2 hr pick).2.2 _
      (by omega) (dvd_pow_self _ (by omega : B+1 ≠ 0)) no)
  obtain ⟨i,hi,_,eq⟩ := (OMA.R_oeis_a361629_R1_H1_R1.tab_mem _ _).mp mem
  exact ⟨B+1,i,big,hi,eq⟩
