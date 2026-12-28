import OMAReductions.R_oeis_a361629_R1_H1_R1

-- Reduction oeis-a361629.R1.H1.R1.H1.R1 of step oeis-a361629.R1.H1.R1.H1
-- Credit: @czm111111

-- Source: https://oeis.org/A361629
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386779
-- Source: https://github.com/Brean0/open-math-agents/blob/21270baf48bcb7ee4caa94cb8a0cc761003cda7d/research/a361629-special-primes/README.md
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/276665
-- The prime blocks and special primes are due to @Brean0 and
-- @perturbedmuffin. The exception for opening coefficient 3 also
-- appears in the square-order approach of PR 276665.

/-!
# A spacing criterion at the introduction of new primes

Let T(p) be the first index of a multiple of p. At the opening
c p, p the trigger is c. Later multiples of p have coefficients
1,2,3,... with c omitted. A pair of ordinary coefficients forces a
break, except for the pair 2,4 when c = 3. At such a break, if t
is the trigger, t p has already appeared and t q is available,
where q is the next prime. Since q < 2 p the output is free of p.

Thus, for c different from 3, after the opening the pairs have
ranks (2,3), (4,5), ... in the list with c omitted. For c = 3
the first group has three entries and the pairs shift by one.
If 2 (T(q)-T(p)) ≥ 3 (p-1), one can continue this scan until the
pair with coefficients p and p+1, or p-1 and p, respectively.
This test only refers to prime introduction times and opening
values. There is no assumption on the occurrence of p squared.

The spacing hypothesis is unproved. The implication below uses no
surjectivity assumption and asks only for powers of two.
-/

namespace OMA.R_oeis_a361629_R1_H1_R1_H1_R1

open OMA.S_oeis_a361629
open OMA.R_oeis_a361629_R1_H1_R1 (fresh distinct greedy available tab_mem)

/-- Every prime from seven on enters as a new record times a smaller prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let i := sInf {n : ℕ | 1 ≤ n ∧ p ∣ a n}
    3 ≤ i ∧ (∃ c : ℕ, c.Prime ∧ c < p ∧ a i = c*p) ∧
      ∀ n : ℕ, 1 ≤ n → n < i → ∀ t : ℕ, t.Prime → t ∣ a n → t < p

/-- A lower bound for certain gaps between successive introductions. -/
def H2 : Prop :=
  let T := fun p : ℕ => sInf {n : ℕ | 1 ≤ n ∧ p ∣ a n}
  ∀ B : ℕ, ∃ p q : ℕ, B < p ∧ 7 ≤ p ∧ p.Prime ∧ q.Prime ∧ p < q ∧ q < 2*p ∧
    (∀ t : ℕ, t.Prime → t < q → t ≤ p) ∧ 3*(p-1) ≤ 2*(T q-T p) ∧
    ((a (T p) = 3*p ∧ ∃ e : ℕ, p-1 = 2^e) ∨
     (a (T p) ≠ 3*p ∧ ∃ e : ℕ, p+1 = 2^e))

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

private lemma two_only {p e : ℕ} (hp : p.Prime) (large : 7 ≤ p)
    (he : 0 < e) {x y : ℕ}
    (xy : x = p*p ∧ y = 2^e*p ∨ x = 2^e*p ∧ y = p*p) : bestPrime x y = 2 := by
  have no : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have a : ¬ 2 ∣ p*p := by simp [Nat.prime_two.dvd_mul,no]
  have b : 2 ∣ 2^e*p := dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _
  have d : cnt x y 2 = 1 := by
    apply differs
    rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr ⟨a,b⟩
    · exact Or.inl ⟨b,a⟩
  have pos : 0 < x ∧ 0 < y := by
    rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> positivity
  obtain ⟨_,t,h⟩ := select pos.1 pos.2 Nat.prime_two d
  by_contra ne
  have same : bestPrime x y ∣ 2^e*p ↔ bestPrime x y ∣ p := by
    rw [t.dvd_mul]
    exact or_iff_right (fun hit => ne ((Nat.prime_dvd_prime_iff_eq t Nat.prime_two).mp
      (t.dvd_of_dvd_pow hit)))
  have eq : bestPrime x y ∣ x ↔ bestPrime x y ∣ y := by
    rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [same,t.dvd_mul,or_self]
  rcases one_side h with ⟨u,v⟩|⟨u,v⟩
  · exact v (eq.mp u)
  · exact u (eq.mpr v)

private lemma odd_factor {x : ℕ} (hx : 2 < x) (h : ¬ 4 ∣ x) :
    ∃ t : ℕ, t.Prime ∧ t ∣ x ∧ t ≠ 2 := by
  by_cases a : 2 ∣ x
  · obtain ⟨k,rfl⟩ := a
    obtain ⟨t,ht,d⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    exact ⟨t,ht,dvd_mul_of_dvd_right d _,by rintro rfl; omega⟩
  · obtain ⟨t,ht,d⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
    exact ⟨t,ht,d,by rintro rfl; contradiction⟩

private lemma separated {x y p : ℕ} (hp : p.Prime)
    (hx : 2 ≤ x) (xy : y = x+1 ∨ y = x+2 ∧ x ≠ 2) (yp : y < p) :
    ∃ t : ℕ, t.Prime ∧ cnt (x*p) (y*p) t = 1 := by
  have l : ∃ t : ℕ, t.Prime ∧ (t ∣ x ∧ ¬ t ∣ y ∨ ¬ t ∣ x ∧ t ∣ y) := by
    rcases xy with xy | ⟨xy,ne⟩
    · exact ⟨2,Nat.prime_two,by omega⟩
    have dis : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∣ x → t ∣ y → False := by
      intro t ht h a b
      have dvd : t ∣ 2 := by
        rw [show 2 = y-x by omega]
        exact Nat.dvd_sub b a
      exact h ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp dvd)
    by_cases h : 4 ∣ x
    · obtain ⟨t,ht,d,ne⟩ := odd_factor (x := y) (by omega) (by omega)
      exact ⟨t,ht,Or.inr ⟨fun e => dis _ ht ne e d,d⟩⟩
    · obtain ⟨t,ht,d,ne⟩ := odd_factor (x := x) (by omega) h
      exact ⟨t,ht,Or.inl ⟨d,dis _ ht ne d⟩⟩
  obtain ⟨t,ht,one⟩ := l
  have small : t < p := by
    rcases one with h | h
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) h.1) (by omega)
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) h.2) yp
  have ne : ¬ t ∣ p := fun h => small.ne ((Nat.prime_dvd_prime_iff_eq ht hp).mp h)
  refine ⟨t,ht,differs ?_⟩
  simpa only [ht.dvd_mul,ne,or_false] using one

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

private lemma tab_step (n z : ℕ) :
    z ∈ tab (n+1) ↔ z ∈ tab n ∨ a (n+1) = z := by
  rw [tab_mem,tab_mem]
  constructor
  · rintro ⟨j,hj,le,e⟩
    rcases Nat.eq_or_lt_of_le le with rfl|l
    · exact Or.inr e
    · exact Or.inl ⟨j,hj,by omega,e⟩
  · rintro (⟨j,hj,le,e⟩|e)
    · exact ⟨j,hj,by omega,e⟩
    · exact ⟨n+1,by omega,le_rfl,e⟩

private lemma coeff {c : ℕ} {A : ℕ → ℕ}
    (form : ∀ i, A i = if i < c then i else i+1) (k : ℕ) :
    k < c ∧ A k = k ∨ c ≤ k ∧ A k = k+1 := by
  rw [form]
  split <;> omega

/-- The coefficient c which opened the block is already used. -/
private lemma advance {p c n k : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    {A : ℕ → ℕ} (form : ∀ i, A i = if i < c then i else i+1)
    {W : ℕ → ℕ → Prop} (spec : ∀ i j, W i j ↔
      ∀ x : ℕ, 0 < x → (x*p ∈ tab i ↔ x = c ∨ x ≤ A j))
    (w : W n k) (pick : bestPrime (a (n-1)) (a n) = p) :
    a (n+1) = A (k+1)*p ∧ W (n+1) (k+1) := by
  have ar := coeff form k
  have br := coeff form (k+1)
  have pos := hp.pos
  have prev := (spec _ _).mp w
  obtain ⟨d,unused,least⟩ := next_term hn hp pick
  have h : A (k+1)*p ∉ tab n := by
    rw [prev (A (k+1)) (by omega)]
    omega
  have le := least (A (k+1)*p) (mul_pos (by omega) pos) (dvd_mul_left _ _) h
  have eq : a (n+1) = A (k+1)*p := by
    obtain ⟨r,er⟩ := d
    rw [mul_comm] at er
    have hr : 0 < r := by
      by_contra! bad
      have ha := positive (n+1) (by omega)
      rw [er,show r=0 by omega,zero_mul] at ha
      omega
    rw [er,prev _ hr] at unused
    rw [er] at le ⊢
    exact congrArg (· * p) (show r = A (k+1) by
      have := le_of_mul_le_mul_right le pos
      omega)
  refine ⟨eq,(spec _ _).mpr ?_⟩
  intro x hx
  rw [tab_step,prev _ hx,eq,mul_left_inj' pos.ne']
  omega

/-- When an asymmetric prime is selected after two multiples of p,
its product with p is old, whereas its product with q is available. -/
private lemma take_break {p c q n k x y : ℕ} (hp : p.Prime) (hc : c.Prime)
    (hq : q.Prime) (lt : q < 2*p) (hn : 2 ≤ n)
    (free : ∀ j, 1 ≤ j → j ≤ n → ¬ q ∣ a j)
    {A : ℕ → ℕ} {W : ℕ → ℕ → Prop} (spec : ∀ i j, W i j ↔
      ∀ x : ℕ, 0 < x → (x*p ∈ tab i ↔ x = c ∨ x ≤ A j))
    (w : W n k) (left : a (n-1) = x*p) (right : a n = y*p)
    (asym : ∃ r : ℕ, r.Prime ∧ cnt (x*p) (y*p) r = 1) :
    W (n+1) k ∧ p ∣ a n ∧ ¬ p ∣ a (n+1) := by
  have hx : 0 < x*p := left ▸ positive (n-1) (by omega)
  have hy : 0 < y*p := right ▸ positive n (by omega)
  let t := bestPrime (x*p) (y*p)
  obtain ⟨r,hr,one⟩ := asym
  obtain ⟨_,prime,diff⟩ := select hx hy hr one
  change t.Prime at prime
  change cnt (x*p) (y*p) t = 1 at diff
  have ne : t ≠ p := by
    intro e
    rw [e] at diff
    simp [cnt] at diff
  have nt : ¬ t ∣ p := fun h => ne ((Nat.prime_dvd_prime_iff_eq prime hp).mp h)
  have used (z : ℕ) (hz : 0 < z*p) (seen : z*p ∈ tab n) (h : t ∣ z*p) : t*p ∈ tab n := by
    have zpos : 0 < z := Nat.pos_of_mul_pos_right hz
    have d := (prime.dvd_mul.mp h).resolve_right nt
    have e := ((spec _ _).mp w z zpos).mp seen
    apply ((spec _ _).mp w t prime.pos).mpr
    rcases e with h|h
    · subst z
      exact Or.inl ((Nat.prime_dvd_prime_iff_eq prime hc).mp d)
    · exact Or.inr ((Nat.le_of_dvd zpos d).trans h)
  have old : t*p ∈ tab n := by
    rcases one_side diff with h | h
    · exact used x hx ((tab_mem _ _).mpr ⟨n-1,by omega,by omega,left⟩) h.1
    · exact used y hy ((tab_mem _ _).mpr ⟨n,by omega,by omega,right⟩) h.2
  have pick : bestPrime (a (n-1)) (a n) = t := by rw [left,right]
  obtain ⟨dvd,fresh',small⟩ := next_term hn prime pick
  have vacant : t*q ∉ tab n := by
    intro h
    obtain ⟨j,hj,le,e⟩ := (tab_mem _ _).mp h
    exact free j hj le (by rw [e]; exact dvd_mul_left _ _)
  have break' : ¬ p ∣ a (n+1) := by
    intro h
    have C : t.Coprime p := (Nat.coprime_primes prime hp).mpr ne
    obtain ⟨l,e⟩ := C.mul_dvd_of_dvd_of_dvd dvd h
    have pos := positive (n+1) (by omega)
    have le := small (t*q) (mul_pos prime.pos hq.pos) (dvd_mul_right _ _) vacant
    rw [e] at pos le
    have u : 0 < l := Nat.pos_of_mul_pos_left pos
    have b : p*l ≤ q := by
      rw [mul_assoc] at le
      exact le_of_mul_le_mul_left le prime.pos
    have l1 : l = 1 := by
      by_contra h'
      have := Nat.mul_le_mul_left p (show 2 ≤ l by omega)
      omega
    rw [e,l1,mul_one] at fresh'
    contradiction
  refine ⟨(spec _ _).mpr ?_,by rw [right]; exact dvd_mul_left _ _,break'⟩
  intro z hz
  have h : a (n+1) ≠ z*p := fun e => break' (e.symm ▸ dvd_mul_left p z)
  rw [tab_step,or_iff_left h]
  exact (spec _ _).mp w z hz

private lemma two_terms {p c j n k : ℕ} (hp : p.Prime)
    (low : ∀ i, 1 ≤ i → i < j → ∀ t : ℕ, t.Prime → t ∣ a i → t ≤ p)
    {A : ℕ → ℕ} (form : ∀ i, A i = if i < c then i else i+1)
    {W : ℕ → ℕ → Prop} (spec : ∀ i j, W i j ↔
      ∀ x : ℕ, 0 < x → (x*p ∈ tab i ↔ x = c ∨ x ≤ A j))
    (hn : 2 ≤ n) (nj : n < j) (limit : k+2 ≤ p)
    (state : W n k ∧ p ∣ a (n-1) ∧ ¬ p ∣ a n) :
    a (n+1) = A (k+1)*p ∧ a (n+2) = A (k+2)*p ∧ W (n+2) (k+2) := by
  obtain ⟨w,d,nd⟩ := state
  have step := mixed hp (positive (n-1) (by omega)) (positive n (by omega))
    (low _ (by omega) (by omega)) (low _ (by omega) nj) (differs (Or.inl ⟨d,nd⟩))
  obtain ⟨h1,w1⟩ := advance hp hn form spec w step
  have bd : ∀ t : ℕ, t.Prime → t ∣ a (n+1) → t ≤ p := by
    intro t ht dvd
    rw [h1] at dvd
    rcases ht.dvd_mul.mp dvd with h | h
    · have := coeff form (k+1)
      exact le_trans (Nat.le_of_dvd (by omega) h) (by omega)
    · exact Nat.le_of_dvd hp.pos h
  have step' : bestPrime (a (n+1-1)) (a (n+1)) = p := by
    rw [Nat.add_sub_cancel]
    apply mixed hp (positive _ (by omega)) (positive _ (by omega)) (low _ (by omega) nj) bd
    exact differs (Or.inr ⟨nd,by rw [h1]; exact dvd_mul_left _ _⟩)
  exact ⟨h1,advance hp (by omega : 2 ≤ n+1) form spec w1 step'⟩

/-- Advance by two ordinary coefficients followed by one break. -/
lemma scan {p c q j n k : ℕ}
    (hp : p.Prime) (hc : c.Prime) (hq : q.Prime) (lt : q < 2*p)
    (low : ∀ i, 1 ≤ i → i < j → ∀ t : ℕ, t.Prime → t ∣ a i → t ≤ p)
    (free : ∀ i, 1 ≤ i → i < j → ¬ q ∣ a i)
    {A : ℕ → ℕ} (form : ∀ i, A i = if i < c then i else i+1)
    {W : ℕ → ℕ → Prop} (spec : ∀ i j, W i j ↔
      ∀ x : ℕ, 0 < x → (x*p ∈ tab i ↔ x = c ∨ x ≤ A j))
    (hn : 2 ≤ n) (hk : 1 ≤ k) (exception : c = 3 → 4 ≤ k)
    (state : W n k ∧ p ∣ a (n-1) ∧ ¬ p ∣ a n) (h : ℕ)
    (nj : n+3*h < j) (limit : k+2*h+2 ≤ p) :
    W (n+3*h) (k+2*h) ∧ p ∣ a (n+3*h-1) ∧ ¬ p ∣ a (n+3*h) := by
  induction h with
  | zero => simpa using state
  | succ h ih =>
    let N := n+3*h
    let K := k+2*h
    have last := ih (by omega) (by omega)
    obtain ⟨x,y,w⟩ := two_terms hp low form spec (by omega : 2 ≤ N) (by omega)
      (by omega : K+2 ≤ p) last
    have u := coeff form (K+1)
    have v := coeff form (K+2)
    have asym := separated (x := A (K+1)) (y := A (K+2)) hp
      (by omega) (by omega) (by omega)
    have br := take_break hp hc hq lt (by omega : 2 ≤ N+2)
      (fun i hi h' => free i hi (by omega)) spec w
      (by rw [show N+2-1 = N+1 by omega]; exact x : a (N+2-1) = A (K+1)*p) y asym
    rw [show n+3*(h+1) = N+2+1 by omega,show k+2*(h+1) = K+2 by omega,Nat.add_sub_cancel]
    exact br

private lemma tied_pair {p : ℕ} (hp : p.Prime) :
    bestPrime (2*p) (4*p) = p := by
  let P := (2*p*(4*p)).primeFactors
  have bound : ∀ t ∈ P, t = 2 ∨ t = p := by
    intro t ht
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp ht
    rw [show (4:ℕ) = 2*2 by decide] at d
    simp only [pr.dvd_mul, Nat.prime_dvd_prime_iff_eq pr Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq pr hp] at d
    tauto
  have same : ∀ t ∈ P, cnt (2*p) (4*p) t = 2 := by
    intro t ht
    rcases bound _ ht with rfl | rfl
    · simp [cnt,show 2 ∣ 4*p from dvd_mul_of_dvd_left (by decide) _]
    · simp [cnt]
  have none : ¬ ∃ t ∈ P, cnt (2*p) (4*p) t = 1 := by
    rintro ⟨t,ht,h⟩
    have := same _ ht
    omega
  have pos := hp.pos
  have mem : p ∈ P := Nat.mem_primeFactors.mpr
    ⟨hp,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,by positivity⟩
  dsimp only [bestPrime]
  rw [if_neg none]
  apply le_antisymm
  · apply Finset.sup_le
    intro t ht
    change t ≤ p
    rcases bound t (Finset.mem_filter.mp ht).1 with h|h
    · exact h.symm ▸ hp.two_le
    · exact h.le
  · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨mem,same _ mem⟩)

private lemma opening {p c q i j : ℕ}
    (hp : p.Prime) (hc : c.Prime) (hq : q.Prime) (lt : q < 2*p)
    (low : ∀ i, 1 ≤ i → i < j → ∀ t : ℕ, t.Prime → t ∣ a i → t ≤ p)
    (free : ∀ i, 1 ≤ i → i < j → ¬ q ∣ a i)
    {A : ℕ → ℕ} (form : ∀ i, A i = if i < c then i else i+1)
    {W : ℕ → ℕ → Prop} (spec : ∀ i j, W i j ↔
      ∀ x : ℕ, 0 < x → (x*p ∈ tab i ↔ x = c ∨ x ≤ A j))
    (cp : c < p) (hi : 3 ≤ i) (ij : i+1 < j) (intro' : a i = c*p)
    (absent : ∀ l, 1 ≤ l → l < i → ¬ p ∣ a l) :
    W (i+2) 1 ∧ p ∣ a (i+2-1) ∧ ¬ p ∣ a (i+2) := by
  have pos := hp.pos
  have hc2 := hc.two_le
  have w0 : W i 0 := by
    apply (spec _ _).mpr
    intro x hx
    have := coeff form 0
    rw [tab_mem]
    constructor
    · rintro ⟨l,hl,h,e⟩
      have eq : l = i := by
        by_contra ne
        exact absent l hl (by omega) (by rw [e]; exact dvd_mul_left _ _)
      subst l
      rw [intro',mul_left_inj' pos.ne'] at e
      omega
    · intro h
      exact ⟨i,by omega,le_rfl,by rw [intro',show x = c by omega]⟩
  have pick : bestPrime (a (i-1)) (a i) = p := by
    apply mixed hp (positive _ (by omega)) (positive _ (by omega))
      (low _ (by omega) (by omega)) (low _ (by omega) (by omega))
    exact differs (Or.inr ⟨absent _ (by omega) (by omega),by rw [intro']; exact dvd_mul_left _ _⟩)
  obtain ⟨e,w⟩ := advance hp (by omega : 2 ≤ i) form spec w0 pick
  have h1 : A 1 = 1 := by have := coeff form 1; omega
  rw [h1] at e
  have asym : ∃ t : ℕ, t.Prime ∧ cnt (c*p) (1*p) t = 1 := by
    have d : ¬ c ∣ p := by
      intro h
      have h' := (Nat.prime_dvd_prime_iff_eq hc hp).mp h
      exact cp.ne h'
    exact ⟨c,hc,differs (Or.inl ⟨dvd_mul_right _ _,by simpa using d⟩)⟩
  rw [show i+2-1 = i+1 by omega]
  exact take_break hp hc hq lt (by omega : 2 ≤ i+1)
    (fun l hl h => free l hl (by omega)) spec w
    (show a (i+1-1) = c*p by rwa [Nat.add_sub_cancel]) e asym

private lemma restart {p c q i j : ℕ}
    (hp : p.Prime) (hc : c.Prime) (hq : q.Prime) (lt : q < 2*p)
    (low : ∀ i, 1 ≤ i → i < j → ∀ t : ℕ, t.Prime → t ∣ a i → t ≤ p)
    (free : ∀ i, 1 ≤ i → i < j → ¬ q ∣ a i)
    {A : ℕ → ℕ} (form : ∀ i, A i = if i < c then i else i+1)
    {W : ℕ → ℕ → Prop} (spec : ∀ i j, W i j ↔
      ∀ x : ℕ, 0 < x → (x*p ∈ tab i ↔ x = c ∨ x ≤ A j))
    (large : 7 ≤ p) (eq : c = 3) (bound : i+5 < j)
    (st : W (i+2) 1 ∧ p ∣ a (i+2-1) ∧ ¬ p ∣ a (i+2)) :
    W (i+6) 4 ∧ p ∣ a (i+6-1) ∧ ¬ p ∣ a (i+6) := by
  obtain ⟨x,y,w⟩ := two_terms hp low form spec (by omega : 2 ≤ i+2) (by omega)
    (by omega : 1+2 ≤ p) st
  have e2 : A (1+1) = 2 := by rw [form,eq]; decide
  have e3 : A (1+2) = 4 := by rw [form,eq]; decide
  have e4 : A (1+2+1) = 5 := by rw [form,eq]; decide
  rw [e2] at x
  rw [e3] at y
  have pick : bestPrime (a (i+2+2-1)) (a (i+2+2)) = p := by
    rw [show i+2+2-1 = i+2+1 by omega,x,y]
    exact tied_pair hp
  obtain ⟨z,w'⟩ := advance hp (by omega : 2 ≤ i+2+2) form spec w pick
  rw [e4] at z
  have h := take_break hp hc hq lt (by omega : 2 ≤ i+2+2+1)
    (fun l hl hl' => free l hl (by omega)) spec w'
    (show a (i+2+2+1-1) = 4*p by rwa [Nat.add_sub_cancel]) z
    (separated hp (by decide) (by decide) (by omega))
  exact h

set_option maxHeartbeats 650000 in
/-- The length criterion implies a trigger of two inside the indicated block. -/
lemma long_gap {p c q i j : ℕ}
    (hp : p.Prime) (hc : c.Prime) (hq : q.Prime) (lt : q < 2*p)
    (low : ∀ i, 1 ≤ i → i < j → ∀ t : ℕ, t.Prime → t ∣ a i → t ≤ p)
    (free : ∀ i, 1 ≤ i → i < j → ¬ q ∣ a i)
    (large : 7 ≤ p) (cp : c < p) (hi : 3 ≤ i) (gap : 3*(p-1) ≤ 2*(j-i))
    (intro' : a i = c*p) (absent : ∀ l, 1 ≤ l → l < i → ¬ p ∣ a l)
    (special : (a i = 3*p ∧ ∃ e : ℕ, p-1 = 2^e) ∨
      (a i ≠ 3*p ∧ ∃ e : ℕ, p+1 = 2^e)) :
    ∃ n : ℕ, i ≤ n ∧ n < j ∧ bestPrime (a (n+1)) (a (n+2)) = 2 := by
  let A (k : ℕ) := if k < c then k else k+1
  let W (n k : ℕ) := ∀ x : ℕ, 0 < x → (x*p ∈ tab n ↔ x = c ∨ x ≤ A k)
  have form : ∀ k, A k = if k < c then k else k+1 := fun _ => rfl
  have spec : ∀ n k, W n k ↔
      ∀ x : ℕ, 0 < x → (x*p ∈ tab n ↔ x = c ∨ x ≤ A k) := fun _ _ => Iff.rfl
  have st := opening hp hc hq lt low free form spec cp hi (by omega) intro' absent
  have odd : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  simp only [intro',ne_eq,mul_left_inj' hp.ne_zero] at special
  rcases special with ⟨eq,e,pow⟩ | ⟨ne,e,pow⟩
  · have epos : 0 < e := by
      by_contra! bad
      rw [show e = 0 by omega,pow_zero] at pow
      omega
    have initial := restart hp hc hq lt low free form spec large eq (by omega) st
    let h := (p-7)/2
    let N := i+6+3*h
    let K := 4+2*h
    have nj : N < j := by unfold N h; omega
    have kval : K = p-3 := by unfold K h; omega
    have endState := scan hp hc hq lt low free form spec (by omega : 2 ≤ i+6)
      (by decide : 1 ≤ 4) (fun _ => le_rfl) initial h nj (by omega)
    obtain ⟨x,y,_⟩ := two_terms hp low form spec (by omega : 2 ≤ N) nj
      (by omega : K+2 ≤ p) endState
    have u := coeff form (K+1)
    have v := coeff form (K+2)
    rw [show A (K+1) = 2^e by omega] at x
    rw [show A (K+2) = p by omega] at y
    exact ⟨N,by omega,nj,two_only hp large epos (Or.inr ⟨x,y⟩)⟩
  · have epos : 0 < e := by
      by_contra! bad
      rw [show e = 0 by omega,pow_zero] at pow
      omega
    let h := (p-3)/2
    let N := i+2+3*h
    let K := 1+2*h
    have nj : N < j := by unfold N h; omega
    have kval : K = p-2 := by unfold K h; omega
    have endState := scan hp hc hq lt low free form spec (by omega : 2 ≤ i+2)
      (by decide : 1 ≤ 1) (fun h => (ne h).elim) st h nj (by omega)
    obtain ⟨x,y,_⟩ := two_terms hp low form spec (by omega : 2 ≤ N) nj
      (by omega : K+2 ≤ p) endState
    have u := coeff form (K+1)
    have v := coeff form (K+2)
    rw [show A (K+1) = p by omega] at x
    rw [show A (K+2) = 2^e by omega] at y
    exact ⟨N,by omega,nj,two_only hp large epos (Or.inl ⟨x,y⟩)⟩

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

/-- Long gaps at unbounded primes produce arbitrarily late selections. -/
lemma late (record : H1) (spacing : H2) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ bestPrime (a (n+1)) (a (n+2)) = 2 := by
  let T := fun p : ℕ => sInf {n : ℕ | 1 ≤ n ∧ p ∣ a n}
  let M := (Finset.range (N+1)).sup a
  obtain ⟨p,q,big,large,hp,hq,pq,lt,succ',gap,special⟩ := spacing M
  obtain ⟨hi,⟨c,hc,cp,first⟩,earlier⟩ := record p hp large
  have small := (record q hq (by omega)).2.2
  have lo : ∀ i, 1 ≤ i → i < T q → ∀ t : ℕ, t.Prime → t ∣ a i → t ≤ p :=
    fun i l u t ht d => succ' t ht (small i l u t ht d)
  have vacant : ∀ i, 1 ≤ i → i < T q → ¬ q ∣ a i :=
    fun i l u h => (lt_irrefl q) (small i l u q hq h)
  have absent : ∀ l, 1 ≤ l → l < T p → ¬ p ∣ a l :=
    fun l h u d => (lt_irrefl p) (earlier l h u p hp d)
  have bound : N < T p := by
    by_contra! le
    have e : a (T p) ≤ M := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))
    change a (T p) = c*p at first
    rw [first] at e
    exact big.not_ge (le_trans (le_mul_of_one_le_left (Nat.zero_le _) hc.pos) e)
  obtain ⟨n,hn,_,eq⟩ := long_gap hp hc hq lt lo vacant large cp hi gap first absent special
  exact ⟨n,bound.trans_le hn,eq⟩

theorem main : H1 → H2 → OMA.R_oeis_a361629_R1_H1_R1.H1 := by
  intro record spacing B
  have big : B < 2^(B+1) := (Nat.lt_succ_self B).trans (Nat.lt_two_pow_self)
  obtain ⟨N,escape⟩ := escapes (2^(B+1))
  obtain ⟨n,hn,h⟩ := late record spacing N
  have mem : 2^(B+1) ∈ tab (n+2) := by
    by_contra absent
    have le : a (n+3) ≤ 2^(B+1) := by
      rw [greedy,h]
      exact Nat.sInf_le ⟨by omega,dvd_pow_self _ (by omega : B+1 ≠ 0),absent⟩
    exact (escape (n+2) (by omega)).not_ge le
  obtain ⟨i,hi,_,eq⟩ := (tab_mem _ _).mp mem
  exact ⟨B+1,i,big,hi,eq⟩

end OMA.R_oeis_a361629_R1_H1_R1_H1_R1
