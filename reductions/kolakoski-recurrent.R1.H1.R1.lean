import OMAReductions.R_kolakoski_recurrent_R1

-- Reduction kolakoski-recurrent.R1.H1.R1 of step kolakoski-recurrent.R1.H1
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385987
-- Source: https://arxiv.org/abs/2611.06878 (question 1)
-- Related: https://arxiv.org/abs/2002.08306 (Della Corte, regular prefixes)

namespace OMA.R_kolakoski_recurrent_R1_H1_R1

open OMA.S_kolakoski_recurrent (IsKolakoski)
open OMA.R_kolakoski_recurrent_R1 (lift_prefix)

-- A starts 4, 7, 11, 18, … A seed is a positive occurrence of
-- 1221 whose first k iterates under the boundary map s are even,
-- counting the starting index. The new seed may be a different one.

-- Interior case. An odd run begins strictly before the next threshold
-- and its first letter takes the required length past A k.
def H1 : Prop :=
  ∀ K s : ℕ → ℕ, (∀ j, K j = 1 ∨ K j = 2) → K 0 = 1 → s 0 = 0 →
    (∀ j, s (j+1) = s j + K j) →
    (∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2) →
    let A := fun k : ℕ => (fun t => s t + 1)^[k] 4
    let seed := fun k r : ℕ => 0 < r ∧ (∀ t < 4, K (r+t) = K t) ∧
      ∀ i < k, (s^[i] r) % 2 = 0
    ∀ k, (∃ b, b % 2 = 1 ∧ b < A k ∧ 4*A k < 3*(s b+1)) →
      (∃ r, seed (k+1) r) → ∃ r, seed (k+2) r

-- Endpoint case. The odd run is exactly run A k. Only seeds with a
-- common fifth letter across the entire level need to be considered.
def H2 : Prop :=
  ∀ K s : ℕ → ℕ, (∀ j, K j = 1 ∨ K j = 2) → K 0 = 1 → s 0 = 0 →
    (∀ j, s (j+1) = s j + K j) →
    (∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2) →
    let A := fun k : ℕ => (fun t => s t + 1)^[k] 4
    let seed := fun k r : ℕ => 0 < r ∧ (∀ t < 4, K (r+t) = K t) ∧
      ∀ i < k, (s^[i] r) % 2 = 0
    ∀ k, A k % 2 = 1 → (∃ r, seed (k+1) r) →
      (∃ d, ∀ r, seed (k+1) r → K (r+4) = d) → ∃ r, seed (k+2) r

-- Elementary run facts, adapting the growth argument from the parent.
lemma facts (K s : ℕ → ℕ) (val : ∀ j, K j = 1 ∨ K j = 2)
    (first : K 0 = 1) (h0 : s 0 = 0) (hs : ∀ j, s (j+1) = s j + K j)
    (hr : ∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2) :
    StrictMono s ∧ (∀ i, ∃ j, s j ≤ i ∧ i < s (j+1)) ∧
    (∀ i, K i ≠ K (i+1) ∨ K (i+1) ≠ K (i+2)) ∧
    (∀ m, 2 ≤ m → 4*m < 3*s m) ∧ (∀ t < 4, K (6+t) = K t) := by
  have inc (j : ℕ) : s j < s (j+1) := by
    have := val j
    rw [hs]
    omega
  have cover (i : ℕ) : ∃ j, s j ≤ i ∧ i < s (j+1) := by
    induction i with
    | zero => exact ⟨0,h0.le,by have := inc 0; omega⟩
    | succ i ih =>
      obtain ⟨j,lo,hi⟩ := ih
      by_cases h : i+1 < s (j+1)
      · exact ⟨j,by omega,h⟩
      · exact ⟨j+1,by omega,by have := inc (j+1); omega⟩
  have triple (i : ℕ) : K i ≠ K (i+1) ∨ K (i+1) ≠ K (i+2) := by
    obtain ⟨j,lo,hi⟩ := cover i
    have change : K i ≠ K (s (j+1)) := by
      rw [hr j i lo hi,hr (j+1) _ le_rfl (inc _)]
      split_ifs <;> omega
    have := hs j
    have := val j
    rcases (show s (j+1) = i+1 ∨ s (j+1) = i+2 by omega) with e | e <;>
      rw [e] at change <;> omega
  have s1 : s 1 = 1 := by rw [hs 0,h0,first]
  have k1 : K 1 = 2 := hr 1 1 s1.le (by have := inc 1; omega)
  have s2 : s 2 = 3 := by rw [hs 1,s1,k1]
  have k2 : K 2 = 2 := hr 1 2 (by omega) (show 2 < s 2 by omega)
  have s3 : s 3 = 5 := by rw [hs 2,s2,k2]
  refine ⟨strictMono_nat_of_lt_succ inc,cover,triple,?_,?_⟩
  · intro m hm
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have : s 3 < s 4 := inc 3
      by_cases h : m < 5
      · interval_cases m <;> omega
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
      rw [Nat.add_comm 3 j]
      have base := ih j (by omega) (by omega)
      have := triple j
      have := val j
      have := val (j+1)
      have := val (j+2)
      rw [hs (j+2),hs (j+1),hs j]
      omega
  · have k3 : K 3 = 1 := hr 2 3 (by omega) (show 3 < s 3 by omega)
    have k4 : K 4 = 1 := hr 2 4 (by omega) (show 4 < s 3 by omega)
    have s4 : s 4 = 6 := by rw [hs 3,s3,k3]
    have k5 : K 5 = 2 := hr 3 5 (by omega) (show 5 < s 4 by omega)
    have s5 : s 5 = 7 := by rw [hs 4,s4,k4]
    have s6 : s 6 = 9 := by rw [hs 5,s5,k5]
    intro t ht
    interval_cases t
    · exact (hr 4 6 (by omega) (show 6 < s 5 by omega)).trans first.symm
    · exact (hr 5 7 (by omega) (show 7 < s 6 by omega)).trans k1.symm
    · exact (hr 5 8 (by omega) (show 8 < s 6 by omega)).trans k2.symm
    · exact (hr 6 9 (by omega) (by have := inc 6; omega)).trans k3.symm

-- A copy of 12211 cannot start halfway through a run. Otherwise
-- three consecutive run lengths would equal two.
lemma align (K s : ℕ → ℕ) (val : ∀ j, K j = 1 ∨ K j = 2)
    (first : K 0 = 1) (h0 : s 0 = 0) (hs : ∀ j, s (j+1) = s j + K j)
    (hr : ∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2)
    (p : ℕ) (hp : 0 < p) (cp : ∀ t < 5, K (p+t) = K t) :
    ∃ q, 0 < q ∧ q % 2 = 0 ∧ s q = p := by
  obtain ⟨mono,cover,triple,_⟩ := facts K s val first h0 hs hr
  have inc (j : ℕ) : s j < s (j+1) := mono (by omega)
  have s1 : s 1 = 1 := by rw [hs 0,h0,first]
  have k1 : K 1 = 2 := hr 1 1 s1.le (by have := inc 1; omega)
  have s2 : s 2 = 3 := by rw [hs 1,s1,k1]
  have k2 : K 2 = 2 := hr 1 2 (by omega) (show 2 < s 2 by omega)
  have s3 : s 3 = 5 := by rw [hs 2,s2,k2]
  have k3 : K 3 = 1 := hr 2 3 (by omega) (show 3 < s 3 by omega)
  have k4 : K 4 = 1 := hr 2 4 (by omega) (show 4 < s 3 by omega)
  obtain ⟨q,lo,hi⟩ := cover p
  have a : K p = 1 := (cp 0 (by decide)).trans first
  have b := (cp 1 (by decide)).trans k1
  have c := (cp 2 (by decide)).trans k2
  have d := (cp 3 (by decide)).trans k3
  have e := (cp 4 (by decide)).trans k4
  have par : q % 2 = 0 := by
    rw [hr q p lo hi] at a
    split at a <;> omega
  have next : s (q+1) = p+1 := by
    by_contra ne
    rw [hr q (p+1) (by omega) (by omega),if_pos par] at b
    omega
  have long (j : ℕ) (same : K (s j) = K (s j+1)) : K j = 2 := by
    rcases val j with one | two
    · have step : s (j+1) = s j+1 := by rw [hs,one]
      rw [← step,hr j _ le_rfl (inc _),hr (j+1) _ le_rfl (inc _)] at same
      split_ifs at same <;> omega
    · exact two
  have u : K (q+1) = 2 := long _ (by rw [next,b,c])
  have v : s (q+2) = p+3 := by rw [hs (q+1),next,u]
  have z : K (q+2) = 2 := long _ (by rw [v,d,e])
  have start : s q = p := by
    have := triple q
    have := val q
    have := hs q
    omega
  refine ⟨q,?_,par,start⟩
  by_contra neg
  obtain rfl : q = 0 := by omega
  omega

-- At an even shift the first letter of the next run always agrees.
-- Its second letter agrees precisely when the two run lengths agree.
lemma expand (K s : ℕ → ℕ) (val : ∀ j, K j = 1 ∨ K j = 2)
    (h0 : s 0 = 0) (hs : ∀ j, s (j+1) = s j + K j)
    (hr : ∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2)
    (q m : ℕ) (even : q % 2 = 0) (cp : ∀ t < m, K (q+t) = K t) :
    (∀ t < s m+1, K (s q+t) = K t) ∧
    (K (s q+(s m+1)) = K (s m+1) ↔ K (q+m) = K m) := by
  obtain ⟨len,copy⟩ := lift_prefix h0 hs hr even cp
  have inc (j : ℕ) : s j < s (j+1) := by rw [hs]; have := val j; omega
  have next (j : ℕ) : K (s j+1) =
      if K j = 1 then (if (j+1) % 2 = 0 then 1 else 2)
      else (if j % 2 = 0 then 1 else 2) := by
    rcases val j with h | h
    · rw [if_pos h,show s j+1 = s (j+1) by rw [hs,h]]
      exact hr _ _ le_rfl (inc _)
    · rw [if_neg (by omega : K j ≠ 1)]
      exact hr j _ (by omega) (by rw [hs,h]; omega)
  constructor
  · intro t ht
    rcases (show t < s m ∨ t = s m by omega) with h | rfl
    · exact copy _ h
    rw [← len,hr (q+m) _ le_rfl (inc _),hr m _ le_rfl (inc _),
      show (q+m) % 2 = m % 2 by omega]
  · rw [← Nat.add_assoc,← len,next,next]
    have := val (q+m)
    have := val m
    split_ifs <;> omega

lemma descend (K s : ℕ → ℕ) (val : ∀ j, K j = 1 ∨ K j = 2)
    (first : K 0 = 1) (h0 : s 0 = 0) (hs : ∀ j, s (j+1) = s j + K j)
    (hr : ∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2)
    (q m : ℕ) (even : q % 2 = 0) (cp : ∀ t < s m+2, K (s q+t) = K t) :
    ∀ t < m+1, K (q+t) = K t := by
  have mono := (facts K s val first h0 hs hr).1
  intro t ht
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have prev : ∀ j < t, K (q+j) = K j := fun j hj => ih j hj (by omega)
    apply (expand K s val h0 hs hr q t even prev).2.mp
    have := mono.monotone (show t ≤ m by omega)
    exact cp _ (by omega)

-- At every level, expanding a seed gives agreement through the
-- threshold. The first comparison beyond it depends only on the
-- fifth letter at the seed. Conversely even one letter beyond a
-- threshold identifies a seed at the next level.
set_option maxHeartbeats 1200000 in
lemma levels (K s : ℕ → ℕ) (val : ∀ j, K j = 1 ∨ K j = 2)
    (first : K 0 = 1) (h0 : s 0 = 0) (hs : ∀ j, s (j+1) = s j + K j)
    (hr : ∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2) :
  let A := fun k : ℕ => (fun t => s t + 1)^[k] 4
  let seed := fun k r : ℕ => 0 < r ∧ (∀ t < 4, K (r+t) = K t) ∧
    ∀ i < k, (s^[i] r) % 2 = 0
  ∀ k, 4 ≤ A k ∧ A (k+1) = s (A k)+1 ∧
    (∀ r, seed k r → 0 < s^[k] r ∧
      (∀ t < A k, K (s^[k] r+t) = K t) ∧
      (K (s^[k] r+A k) = K (A k) ↔ K (r+4) = K 4)) ∧
    (∀ p, 0 < p → (∀ t < A k+1, K (p+t) = K t) →
      ∃ r, seed (k+1) r ∧ s^[k+1] r = p) := by
  intro A seed
  obtain ⟨mono,_,_,growth,_⟩ := facts K s val first h0 hs hr
  have recA (k : ℕ) : A (k+1) = s (A k)+1 :=
    Function.iterate_succ_apply' (fun t => s t+1) k 4
  have low (k : ℕ) : 4 ≤ A k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have := growth (A k) (by omega)
      rw [recA]
      omega
  intro k
  refine ⟨low k,recA k,?_,?_⟩
  · induction k with
    | zero =>
      intro r v
      exact ⟨v.1,v.2.1,Iff.rfl⟩
    | succ k ih =>
      intro r v
      obtain ⟨pos,cp,last⟩ := ih r ⟨v.1,v.2.1,fun i hi => v.2.2 i (by omega)⟩
      have even := v.2.2 k (by omega)
      obtain ⟨more,iff⟩ := expand K s val h0 hs hr _ _ even cp
      rw [recA,Function.iterate_succ_apply']
      have := mono pos
      exact ⟨by omega,more,iff.trans last⟩
  · induction k with
    | zero =>
      intro p pos cp
      obtain ⟨q,hq,even,eq⟩ := align K s val first h0 hs hr _ pos cp
      have short : ∀ t < s 2+2, K (s q+t) = K t := by
        have s1 : s 1 = 1 := by rw [hs 0,h0,first]
        have b : s 2 ≤ 3 := by rw [hs 1,s1]; have := val 1; omega
        intro t ht
        rw [eq]
        exact cp _ (show t < 5 by omega)
      have three := descend K s val first h0 hs hr q 2 even short
      have four : ∀ t < 4, K (q+t) = K t := by
        intro t ht
        by_cases h : t < 3
        · exact three _ h
        obtain rfl : t = 3 := by omega
        have triple := (facts K s val first h0 hs hr).2.2.1
        have one : s 1 = 1 := by rw [hs 0,h0,first]
        have k1 : K 1 = 2 := hr 1 1 one.le
          (show 1 < s 2 by have := mono (show 1 < 2 by decide); omega)
        have two : s 2 = 3 := by rw [hs 1,one,k1]
        have k2 : K 2 = 2 := hr 1 2 (by omega) (show 2 < s 2 by omega)
        have a := three 1 (by decide)
        have b := three 2 (by decide)
        have t0 : K 1 ≠ K 2 ∨ K 2 ≠ K 3 := triple 1
        have tq : K (q+1) ≠ K (q+2) ∨ K (q+2) ≠ K (q+3) := triple (q+1)
        have := val 3
        have := val (q+3)
        omega
      refine ⟨q,⟨hq,four,?_⟩,eq⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      exact even
    | succ k ih =>
      intro p pos cp
      have h := low (k+1)
      obtain ⟨q,hq,even,eq⟩ := align K s val first h0 hs hr _ pos
        (fun t ht => cp t (by omega))
      rw [recA,← eq] at cp
      obtain ⟨r,v,e⟩ := ih q hq (descend K s val first h0 hs hr q (A k) even cp)
      refine ⟨r,⟨v.1,v.2.1,?_⟩,?_⟩
      · intro i hi
        rcases (show i < k+1 ∨ i = k+1 by omega) with h | rfl
        · exact v.2.2 i h
        rwa [e]
      · rw [Function.iterate_succ_apply',e,eq]

-- Throughout this interval the set of return positions is constant.
-- At its upper endpoint uniform continuation can be tested on seeds.
set_option maxHeartbeats 1200000 in
lemma criterion (K s : ℕ → ℕ) (val : ∀ j, K j = 1 ∨ K j = 2)
    (first : K 0 = 1) (h0 : s 0 = 0) (hs : ∀ j, s (j+1) = s j + K j)
    (hr : ∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2) :
  let A := fun k : ℕ => (fun t => s t + 1)^[k] 4
  let seed := fun k r : ℕ => 0 < r ∧ (∀ t < 4, K (r+t) = K t) ∧
    ∀ i < k, (s^[i] r) % 2 = 0
  let copy := fun n p : ℕ => 0 < p ∧ ∀ t < n, K (p+t) = K t
  ∀ k n, A k < n → n ≤ A (k+1) →
    ((∃ p, copy n p) ↔ ∃ r, seed (k+1) r) ∧
    ((∃ d, ∀ p, copy n p → K (p+n) = d) ↔
      n < A (k+1) ∨ ∃ d, ∀ r, seed (k+1) r → K (r+4) = d) ∧
    ((∃ p, p % 2 = 0 ∧ copy n p) ↔ ∃ r, seed (k+2) r) := by
  intro A seed copy k n lo hi
  have back (p : ℕ) (h : copy n p) : ∃ r, seed (k+1) r ∧ s^[k+1] r = p :=
    (levels K s val first h0 hs hr k).2.2.2 p h.1
      (fun t ht => h.2 t (lt_of_lt_of_le ht (show A k+1 ≤ n from lo)))
  have forward (r : ℕ) (h : seed (k+1) r) :
      copy (A (k+1)) (s^[k+1] r) ∧
      (K (s^[k+1] r+A (k+1)) = K (A (k+1)) ↔ K (r+4) = K 4) := by
    obtain ⟨pos,cp,endp⟩ := (levels K s val first h0 hs hr (k+1)).2.2.1 r h
    exact ⟨⟨pos,cp⟩,endp⟩
  have ret (r : ℕ) (h : seed (k+1) r) : copy n (s^[k+1] r) := by
    obtain ⟨pos,cp⟩ := (forward r h).1
    exact ⟨pos,fun t ht => cp t (lt_of_lt_of_le ht hi)⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨p,h⟩
    obtain ⟨r,v,_⟩ := back p h
    exact ⟨r,v⟩
  · rintro ⟨r,h⟩
    exact ⟨_,ret r h⟩
  · rintro ⟨d,f⟩
    rcases hi.lt_or_eq with lt | eq
    · exact Or.inl lt
    right
    refine ⟨if d = K n then K 4 else 3-K 4,?_⟩
    intro r h
    have endp := (forward r h).2
    rw [← eq,f _ (ret r h)] at endp
    have := val (r+4)
    have := val 4
    split_ifs <;> omega
  · rintro (lt | ⟨d,f⟩)
    · refine ⟨K n,?_⟩
      intro p hp
      obtain ⟨r,h,rfl⟩ := back p hp
      exact (forward r h).1.2 n lt
    rcases hi.lt_or_eq with lt | eq
    · refine ⟨K n,?_⟩
      intro p hp
      obtain ⟨r,h,rfl⟩ := back p hp
      exact (forward r h).1.2 n lt
    refine ⟨if d = K 4 then K n else 3-K n,?_⟩
    intro p hp
    obtain ⟨r,h,rfl⟩ := back p hp
    have endp := (forward r h).2
    rw [← eq,f r h] at endp
    have := val (s^[k+1] r+n)
    have := val n
    split_ifs <;> omega
  · rintro ⟨p,even,hp⟩
    obtain ⟨r,h,rfl⟩ := back p hp
    refine ⟨r,h.1,h.2.1,?_⟩
    intro i bound
    rcases (show i < k+1 ∨ i = k+1 by omega) with h' | rfl
    · exact h.2.2 i h'
    exact even
  · rintro ⟨r,h⟩
    exact ⟨_,h.2.2 (k+1) (by omega),
      ret r ⟨h.1,h.2.1,fun i hi => h.2.2 i (by omega)⟩⟩

lemma ends12 (K s : ℕ → ℕ) (val : ∀ j, K j = 1 ∨ K j = 2)
    (first : K 0 = 1) (h0 : s 0 = 0) (hs : ∀ j, s (j+1) = s j + K j)
    (hr : ∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2) (n : ℕ) (hn : 2 ≤ n) :
    K (n-2) = 1 ∧ K (n-1) = 2 ↔ ∃ b, b % 2 = 1 ∧ n = s b+1 := by
  obtain ⟨mono,cover,_⟩ := facts K s val first h0 hs hr
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨b,lo,hi⟩ := cover (n-1)
    rw [hr b _ lo hi] at v
    have odd : b % 2 = 1 := by split at v <;> omega
    refine ⟨b,odd,?_⟩
    by_contra h
    rw [hr b (n-2) (by omega) (by omega)] at u
    split at u <;> omega
  · rintro ⟨b,odd,eq⟩
    have a := mono (show b-1 < b by omega)
    have d := mono (show b < b+1 by omega)
    rw [hr (b-1) (n-2) (by omega) (by rw [show b-1+1 = b by omega]; omega),
      hr b (n-1) (by omega) (by omega)]
    split_ifs <;> omega

-- The two parity conditions are necessary too. For an odd run b
-- use the prefix ending at its first letter, of length s b + 1.
lemma necessary (target : OMA.R_kolakoski_recurrent_R1.H1)
    (K s : ℕ → ℕ) (val : ∀ j, K j = 1 ∨ K j = 2)
    (first : K 0 = 1) (h0 : s 0 = 0) (hs : ∀ j, s (j+1) = s j + K j)
    (hr : ∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2) :
  let A := fun k : ℕ => (fun t => s t + 1)^[k] 4
  let seed := fun k r : ℕ => 0 < r ∧ (∀ t < 4, K (r+t) = K t) ∧
    ∀ i < k, (s^[i] r) % 2 = 0
  ∀ k b, b % 2 = 1 → b ≤ A k → 4*A k < 3*(s b+1) →
    (∃ r, seed (k+1) r) →
    (b < A k ∨ ∃ d, ∀ r, seed (k+1) r → K (r+4) = d) →
    ∃ r, seed (k+2) r := by
  intro A seed k b odd le large occurs uniform
  have mono := (facts K s val first h0 hs hr).1
  obtain ⟨low,step,_⟩ := levels K s val first h0 hs hr k
  change 4 ≤ A k at low
  change A (k+1) = s (A k)+1 at step
  let n := s b + 1
  have lo : A k < n := by omega
  have hi : n ≤ A (k+1) := by have := mono.monotone le; omega
  obtain ⟨copies,forced,_⟩ := criterion K s val first h0 hs hr k n lo hi
  have same := forced.mpr (uniform.imp_left (fun h => by
    have := mono h
    change n < A (k+1)
    omega))
  obtain ⟨p,pos,cp⟩ := copies.mpr occurs
  obtain ⟨d,f⟩ := same
  have hk : IsKolakoski K := ⟨val,first,s,h0,hs,hr⟩
  obtain ⟨u,v⟩ := (ends12 K s val first h0 hs hr n (by omega)).mpr ⟨b,odd,rfl⟩
  obtain ⟨q,hq,even,matchq⟩ := target K hk n (by omega) u v ⟨p,pos,cp⟩
    ⟨d,fun p hp x => f p ⟨hp,x⟩⟩
  exact (criterion K s val first h0 hs hr k (n-n/4) (by omega : A k < n-n/4)
    (by omega : n-n/4 ≤ A (k+1))).2.2.mp ⟨q,even,hq,matchq⟩

lemma converse (target : OMA.R_kolakoski_recurrent_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro K s val first h0 hs hr A seed k h occurs
    obtain ⟨b,odd,lt,large⟩ := h
    exact necessary target K s val first h0 hs hr k b odd lt.le large occurs (Or.inl lt)
  · intro K s val first h0 hs hr A seed k odd occurs uniform
    have low : 4 ≤ A k := (levels K s val first h0 hs hr k).1
    have := (facts K s val first h0 hs hr).2.2.2.1 (A k) (by omega)
    exact necessary target K s val first h0 hs hr k (A k) odd le_rfl
      (by omega : 4*A k < 3*(s (A k)+1)) occurs (Or.inr uniform)

lemma locate (A : ℕ → ℕ) (start : A 0 = 4) (inc : ∀ k, A k < A (k+1))
    (n : ℕ) (hn : 4 < n) : ∃ k, A k < n ∧ n ≤ A (k+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sm : n = 5
    · have := inc 0
      exact ⟨0,by omega,by omega⟩
    obtain ⟨k,lo,hi⟩ := ih (n-1) (by omega) (by omega)
    by_cases le : n ≤ A (k+1)
    · exact ⟨k,by omega,le⟩
    have := inc (k+1)
    exact ⟨k+1,by omega,by omega⟩

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_kolakoski_recurrent_R1.H1 := by
  intro inside edge K hk n hn u v occurs uniform
  obtain ⟨val,first,s,h0,hs,hr⟩ := hk
  obtain ⟨mono,_,_,growth,six⟩ := facts K s val first h0 hs hr
  by_cases tiny : n ≤ 4
  · exact ⟨6,by decide,by decide,fun t ht => six t (by omega)⟩
  let A := fun k : ℕ => (fun t => s t + 1)^[k] 4
  have inc (k : ℕ) : A k < A (k+1) := by
    have low : 4 ≤ A k := (levels K s val first h0 hs hr k).1
    have step : A (k+1) = s (A k)+1 := (levels K s val first h0 hs hr k).2.1
    have := growth (A k) (by omega)
    omega
  obtain ⟨k,lo,hi⟩ := locate A rfl inc n (by omega)
  obtain ⟨copies,forced,_⟩ := criterion K s val first h0 hs hr k n lo hi
  obtain ⟨p,hp,cp⟩ := occurs
  obtain ⟨r,h⟩ := copies.mp ⟨p,hp,cp⟩
  by_cases short : n-n/4 ≤ A k
  · obtain ⟨pos,matchr,_⟩ := (levels K s val first h0 hs hr k).2.2.1 r
      ⟨h.1,h.2.1,fun i he => h.2.2 i (by omega)⟩
    exact ⟨_,pos,h.2.2 k (by omega),fun t ht => matchr t (lt_of_lt_of_le ht short)⟩
  obtain ⟨b,odd,eq⟩ := (ends12 K s val first h0 hs hr n hn).mp ⟨u,v⟩
  have step : A (k+1) = s (A k)+1 := (levels K s val first h0 hs hr k).2.1
  have le : b ≤ A k := mono.le_iff_le.mp (by omega : s b ≤ s (A k))
  have ready := (criterion K s val first h0 hs hr k (n-n/4)
    (by omega : A k < n-n/4) (by omega : n-n/4 ≤ A (k+1))).2.2.mpr
  suffices ∃ q, q % 2 = 0 ∧ 0 < q ∧ ∀ t < n-n/4, K (q+t) = K t by
    obtain ⟨q,even,pos,matchq⟩ := this
    exact ⟨q,pos,even,matchq⟩
  apply ready
  rcases le.lt_or_eq with lt | same
  · exact inside K s val first h0 hs hr k
      ⟨b,odd,lt,(by omega : 4*A k < 3*(s b+1))⟩ ⟨r,h⟩
  · obtain ⟨d,f⟩ := uniform
    have z := forced.mp ⟨d,fun q hq => f q hq.1 hq.2⟩
    have endp : n = A (k+1) := by rw [eq,same,step]
    exact edge K s val first h0 hs hr k (same ▸ odd : A k % 2 = 1) ⟨r,h⟩
      (z.resolve_left (not_lt_of_ge endp.ge))

end OMA.R_kolakoski_recurrent_R1_H1_R1
