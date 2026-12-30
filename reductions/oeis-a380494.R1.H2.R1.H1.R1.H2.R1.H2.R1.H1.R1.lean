import OMAReductions.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Reduction oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1 of step oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @dotneet

/-!
For x_i = a(i+1), put D_i = 1 + the decimal digit sum of x_i. This step
concerns the first visit to q for the 21 adjacent prime pairs 19 < p < q ≤ 113.

* The finite checks for p = 29, 31 and 41 below replay the greedy sequence
  through indices 1780, 2850 and 35236. Each proves that p occurs before
  any q. Both the initial state and each transition are justified here.
* For every other pair, suppose x_(j+1) introduces q and the prefix through
  x_j avoids both p and q. The imported prefix bound, an inductive restriction
  on D_j and a search through decimal digits leave no cases for 13 pairs.
* For p = 59, 71, 89, 101, 107 the rows leave respectively 18, 25, 20, 26
  and 38 possible divisors D_j. Only these cases are passed to H1 through H4.
  A pair (d,z) gives the tested upper bound on x_(j+1) when D_j = d.
  In addition, every smaller positive multiple of d has already appeared.
  No claim is made that any of these candidate inversions actually occurs.

The prefix bound and the facts about the greedy sequence and decimal
digits come from the imported A380494 reductions (including the permutation
lemmas by Brean0 as adapted by intellicoins1). The data in this file are
certificates, with every test performed by Lean's kernel.
-/

namespace OMA.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.S_oeis_a380494 OMA.T81Permutation A380494Crossing

private lemma zero_sum {n : ℕ} (hs : (Nat.digits 10 n).sum = 0) : n = 0 := by
  by_contra hn
  exact Nat.getLast_digit_ne_zero 10 hn (List.sum_eq_zero_iff.mp hs _ (List.getLast_mem _))

-- The smallest nonnegative integer of digit sum s consists of a leading
-- remainder (possibly zero) followed by as many nines as possible.
private lemma smallest (x s : ℕ) (hx : (Nat.digits 10 x).sum = s) :
    (s % 9 + 1) * 10^(s/9) ≤ x + 1 := by
  let k := s / 9
  let T := 10^k
  let u := x % T
  let v := x / T
  have hu : u < T := Nat.mod_lt _ (by unfold T; positivity)
  have hx' : u + T*v = x := Nat.mod_add_div x T
  have hd : (Nat.digits 10 u).sum + (Nat.digits 10 v).sum = s := by
    rw [← splitDigits (k := k) hu, hx']
    exact hx
  have hc := complement (k := k) (u := u) (v := T-u-1) (by change u+(T-u-1)+1 = T; omega)
  dsimp only at hc
  have hv := Nat.digit_sum_le 10 v
  have mod : s = s%9 + 9*k := (Nat.mod_add_div s 9).symm
  change (s%9+1)*T ≤ x+1
  by_cases big : s%9+1 ≤ v
  · have := Nat.mul_le_mul_right T big
    rw [Nat.mul_comm v T] at this
    omega
  have eq : v = s%9 := by omega
  have z : T-u-1 = 0 := zero_sum (by omega)
  rw [← eq, Nat.add_mul, one_mul, Nat.mul_comm v T]
  omega

-- The decimal lower bound is nondecreasing in the requested digit sum.
private lemma inc : Monotone (fun s : ℕ => (s%9+1)*10^(s/9)) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases h : (n+1)/9 = n/9
  · rw [h]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [show (n+1)/9 = n/9 + 1 by omega, pow_succ]
    have a : n%9+1 ≤ 10 := by omega
    have b : (n+1)%9+1 = 1 := by omega
    rw [b, one_mul, Nat.mul_comm (10^(n/9))]
    exact Nat.mul_le_mul_right _ a

-- Check one node of the search for a smaller multiple. The low digits
-- already fixed are u, the remaining contribution is m * x.
private lemma scan_sound
    (scan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (base : ∀ d u m w s, scan 0 d u m w s = false)
    (stepScan : ∀ k d u m w s, scan (k+1) d u m w s =
      if w < (s%9+1)*10^(s/9) then true else
      if s = 0 then u % d != 0 else
      (List.range 10).all fun t =>
        decide (s < t) || ((u+m*t) % Nat.gcd d (m*10) != 0) ||
          scan k d (u+m*t) (m*10) ((w+9-t)/10) (s-t))
    (k d u m w s : ℕ) (good : scan k d u m w s = true)
    (x : ℕ) (hx : x < w) (hs : (Nat.digits 10 x).sum = s) (hd : d ∣ u+m*x) : False := by
  induction k generalizing u m w s x with
  | zero => simp [base] at good
  | succ k ih =>
    rw [stepScan, if_neg (by have := smallest x s hs; omega)] at good
    by_cases h : s = 0
    · rw [if_pos h, bne_iff_ne] at good
      rw [zero_sum (hs.trans h), Nat.mul_zero, Nat.add_zero] at hd
      exact good (Nat.dvd_iff_mod_eq_zero.mp hd)
    rw [if_neg h] at good
    let t := x % 10
    let v := x / 10
    have ht : t < 10 := Nat.mod_lt _ (by decide)
    have repr : t + 10*v = x := Nat.mod_add_div x 10
    have decomp : t + (Nat.digits 10 v).sum = s := by
      rw [← sum_low ht, repr]
      exact hs
    have split : u+m*t+(m*10)*v = u+m*x := by
      rw [← repr]
      ring
    have gx : Nat.gcd d (m*10) ∣ u+m*t := by
      apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right d (m*10)) v)).mpr
      rw [split]
      exact dvd_trans (Nat.gcd_dvd_left _ _) hd
    have gg := List.all_eq_true.mp good t (List.mem_range.mpr ht)
    rw [decide_eq_false (by omega : ¬ s < t), Nat.dvd_iff_mod_eq_zero.mp gx,
        bne_self_eq_false, Bool.false_or, Bool.false_or] at gg
    exact ih _ _ _ _ gg v (by omega) (by omega) (by rwa [split])

private lemma sum_eval
    (ds : ℕ → ℕ → ℕ) (zero : ∀ n, ds 0 n = 0)
    (succ : ∀ k n, ds (k+1) n = n%10 + ds k (n/10))
    (k n : ℕ) (h : n < 10^k) : ds k n = (Nat.digits 10 n).sum := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [zero, this]
  | succ k ih =>
    rw [succ, ih (n/10) (by rw [pow_succ] at h; omega),
        ← sum_low (Nat.mod_lt n (by decide : 0 < 10)), Nat.mod_add_div]

-- In a row the two entries for d = 1,2,... are (w,z). A positive w
-- is a multiple witnessing p. When z is positive it witnesses q.
-- On an avoiding prefix, the next term is bounded by either unused witness.
-- B and L restrict the previous digit sum s to s < B or L dividing s.
-- The induction checks the transition to every excluded sum not already
-- ruled out by the congruence modulo 9 or the decimal lower bound.
-- Zeros are placeholders only. The checks require positive witnesses
-- wherever they are used, so the search does not assume optimality.
private lemma window (p q K M B L : ℕ) (candidates table : List (ℕ × ℕ))
    (check :
      let scan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
          (fun _ _ _ _ _ => false) (fun _ go d u m w s =>
            if w < (s%9+1)*10^(s/9) then true else
            if s = 0 then u % d != 0 else
            (List.range 10).all fun t =>
              decide (s < t) || ((u+m*t) % Nat.gcd d (m*10) != 0) ||
                go d (u+m*t) (m*10) ((w+9-t)/10) (s-t))
      let ds : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ)
        (fun _ => 0) (fun _ g n => n%10 + g (n/10))
      let valid (x p d : ℕ) := 0 < x ∧ x < 10^18 ∧ d ∣ x ∧ ds 18 x + 1 = p
      let keep (s : ℕ) := s < B ∨ L ∣ s
      0 < K ∧ (9*K+1)*((9*K+1)*M+1) < 10^K ∧ keep 1 ∧
      ∀ r : Fin (9*K+1),
        let d := r.val+1
        let pair := table.getD r.val (0,0)
        let w := pair.1
        let z := pair.2
        let u := if z = 0 then w else z
        (3 ∣ d ∨ (valid w p d ∧ w ≤ d*M)) ∧
        ((1 < d ∧ d ≠ p ∧ d ≠ q ∧ keep (d-1)) →
        (¬Nat.gcd d 9 ∣ q-1 ∨ (z=0 ∧ valid w p d ∧ scan 18 d 0 1 w (q-1) = true) ∨
          ((d,z) ∈ candidates ∧ valid z q d)) ∧
        (L ∣ Nat.gcd d 9 ∨
          (valid u p d ∨ valid u q d) ∧
          (let span := if u+1 < (B%9+1)*10^(B/9) then 0 else
              if u+1 < ((B+4)%9+1)*10^((B+4)/9) then 4 else 18
           u+1 < ((B+span)%9+1)*10^((B+span)/9) ∧
           ∀ t : Fin span, let s := t.val+B
             (¬L ∣ s ∧ s+1 ≠ p ∧ s+1 ≠ q ∧ Nat.gcd d 9 ∣ s) →
             scan 18 d 0 1 u s = true))))
    (neq : p ≠ q) (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = q)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ p ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ q) :
    j+1 < 10^K ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ candidates ∧
      a (j+2) ≤ z := by
  let scan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
      (fun _ _ _ _ _ => false) (fun _ go d u m w s =>
        if w < (s%9+1)*10^(s/9) then true else
        if s = 0 then u % d != 0 else
        (List.range 10).all fun t =>
          decide (s < t) || ((u+m*t) % Nat.gcd d (m*10) != 0) ||
            go d (u+m*t) (m*10) ((w+9-t)/10) (s-t))
  let ds : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun _ => 0) (fun _ g n => n%10 + g (n/10))
  let valid (x p d : ℕ) := 0 < x ∧ x < 10^18 ∧ d ∣ x ∧ ds 18 x + 1 = p
  let keep (s : ℕ) := s < B ∨ L ∣ s
  change 0 < K ∧ (9*K+1)*((9*K+1)*M+1) < 10^K ∧ keep 1 ∧
      ∀ r : Fin (9*K+1),
        let d := r.val+1
        let pair := table.getD r.val (0,0)
        let w := pair.1
        let z := pair.2
        let u := if z = 0 then w else z
        (3 ∣ d ∨ (valid w p d ∧ w ≤ d*M)) ∧
        ((1 < d ∧ d ≠ p ∧ d ≠ q ∧ keep (d-1)) →
        (¬Nat.gcd d 9 ∣ q-1 ∨ (z=0 ∧ valid w p d ∧ scan 18 d 0 1 w (q-1) = true) ∨
          ((d,z) ∈ candidates ∧ valid z q d)) ∧
        (L ∣ Nat.gcd d 9 ∨
          (valid u p d ∨ valid u q d) ∧
          (let span := if u+1 < (B%9+1)*10^(B/9) then 0 else
              if u+1 < ((B+4)%9+1)*10^((B+4)/9) then 4 else 18
           u+1 < ((B+span)%9+1)*10^((B+span)/9) ∧
           ∀ t : Fin span, let s := t.val+B
             (¬L ∣ s ∧ s+1 ≠ p ∧ s+1 ≠ q ∧ Nat.gcd d 9 ∣ s) →
             scan 18 d 0 1 u s = true))) at check
  obtain ⟨pos, scale, start, rows⟩ := check
  have ok {x r d : ℕ} (h : valid x r d) :
      0 < x ∧ d ∣ x ∧ (Nat.digits 10 x).sum+1 = r := by
    refine ⟨h.1, h.2.2.1, ?_⟩
    rw [← sum_eval ds (by intros; rfl) (by intros; rfl) 18 x h.2.1]
    exact h.2.2.2
  have need (d : ℕ) (hd : 0 < d) (hle : d ≤ 9*K+1) (ht : ¬3 ∣ d) :
      ∃ w, 0 < w ∧ d ∣ w ∧ w ≤ d*M ∧ (Nat.digits 10 w).sum+1 = p := by
    have hr := (rows ⟨d-1, by omega⟩).1
    dsimp only at hr
    rw [Nat.sub_add_cancel hd] at hr
    obtain ⟨hw, hm⟩ := hr.resolve_left ht
    exact ⟨_, (ok hw).1, (ok hw).2.1, hm, (ok hw).2.2⟩
  have size (i : ℕ) (hi : i ≤ j+1) : a (i+1) < 10^K :=
    prefix_bound pos scale need (fun k hk => (miss k (by omega)).1)
  refine ⟨OMA.A380494.index_lt_of_bounded_prefix _ xinj size, ?_⟩
  let D := fun n => (Nat.digits 10 (a (n+1))).sum + 1
  have more (n : ℕ) : 1 < D n := by
    by_contra h
    unfold D at h
    have hp : 0 < a (n+1) := xpos n
    exact hp.ne' (zero_sum (by omega))
  have bound (k : ℕ) (hk : k ≤ j) : D k ≤ 9*K+1 :=
    Nat.add_le_add_right (sum_bound (size k (by omega))) _
  have residue_of (k : ℕ) : Nat.gcd (D k) 9 ∣ (Nat.digits 10 (a (k+2))).sum := by
    have g : Nat.gcd (D k) 9 ∣ a (k+2) := dvd_trans (Nat.gcd_dvd_left _ _) (step k).2.2
    have e : a (k+2) % 9 = (Nat.digits 10 (a (k+2))).sum % 9 := Nat.modEq_nine_digits_sum _
    rw [← Nat.dvd_mod_iff (Nat.gcd_dvd_right (D k) 9), ← e, Nat.dvd_mod_iff (Nat.gcd_dvd_right (D k) 9)]
    exact g
  have limit {k w : ℕ} (hk : k ≤ j) (hw : 0 < w) (hdiv : D k ∣ w)
      (tr : (Nat.digits 10 w).sum+1 = p ∨ (Nat.digits 10 w).sum+1 = q) : a (k+2) ≤ w := by
    apply greedyLe (k := k)
    refine ⟨hw, fun i hi he => ?_, hdiv⟩
    have := miss i (hi.trans hk)
    rw [he] at this
    exact tr.elim this.1 this.2
  have skip {k u s : ℕ} (hk : k+1 ≤ j) (hs : (Nat.digits 10 (a (k+2))).sum = s)
      (hu : valid u p (D k) ∨ valid u q (D k)) (ht : scan 18 (D k) 0 1 u s = true) : False := by
    have hit : 0 < u ∧ D k ∣ u ∧ ((Nat.digits 10 u).sum+1 = p ∨ (Nat.digits 10 u).sum+1 = q) := by
      rcases hu with h | h
      · exact ⟨(ok h).1, (ok h).2.1, .inl (ok h).2.2⟩
      · exact ⟨(ok h).1, (ok h).2.1, .inr (ok h).2.2⟩
    have le := limit (show k ≤ j by omega) hit.1 hit.2.1 hit.2.2
    refine scan_sound scan (by intros; rfl) (by intros; rfl) 18 (D k) 0 1 u s ht (a (k+2)) ?_ hs ?_
    · apply lt_of_le_of_ne le
      intro he
      have hx := miss (k+1) hk
      rw [he] at hx
      exact hit.2.2.elim hx.1 hx.2
    · simpa using (step k).2.2
  have reachable (k : ℕ) (hk : k ≤ j) : keep (D k - 1) := by
    induction k with
    | zero =>
      have hx : a 1 = 1 := x0
      have one : D 0 = 2 := by
        unfold D
        rw [hx]
        decide
      rw [one]
      exact start
    | succ k ih =>
      have lo := more k
      have hi := bound k (by omega)
      have hr := (rows ⟨D k-1, by omega⟩).2
      dsimp only at hr
      rw [Nat.sub_add_cancel lo.le] at hr
      have trans := (hr ⟨lo,(miss k (by omega)).1,(miss k (by omega)).2,ih (by omega)⟩).2
      let s := (Nat.digits 10 (a (k+2))).sum
      change keep (s+1-1)
      rw [Nat.add_sub_cancel]
      by_cases small : s < B
      · exact .inl small
      refine .inr (Classical.byContradiction fun bad => ?_)
      rcases trans with auto | ⟨hu, low, pass⟩
      · exact bad (dvd_trans auto (residue_of k))
      let pair := table.getD (D k-1) (0,0)
      let u := if pair.2 = 0 then pair.1 else pair.2
      let span := if u+1 < (B%9+1)*10^(B/9) then 0 else
        if u+1 < ((B+4)%9+1)*10^((B+4)/9) then 4 else 18
      have raw : 0 < u ∧ D k ∣ u ∧ ((Nat.digits 10 u).sum+1 = p ∨ (Nat.digits 10 u).sum+1 = q) := by
        rcases hu with h | h
        · exact ⟨(ok h).1, (ok h).2.1, Or.inl (ok h).2.2⟩
        · exact ⟨(ok h).1, (ok h).2.1, Or.inr (ok h).2.2⟩
      have hx := limit (show k ≤ j by omega) raw.1 raw.2.1 raw.2.2
      have upper : s < B+span := by
        by_contra! fail
        have mx := (inc fail).trans (smallest (a (k+2)) s rfl)
        exact (Nat.not_lt_of_le mx) (lt_of_le_of_lt (Nat.succ_le_succ hx) low)
      have hh := pass (⟨s-B, by omega⟩ : Fin span)
      dsimp only at hh
      rw [Nat.sub_add_cancel (by omega : B ≤ s)] at hh
      have hscan := hh ⟨bad, (miss _ hk).1, (miss _ hk).2, residue_of k⟩
      exact skip hk (show (Nat.digits 10 (a (k+2))).sum = s from rfl) hu hscan
  let d := D j
  let y := a (j+2)
  have upper : d ≤ 9*K+1 := bound _ le_rfl
  have hd : d ∣ y := (step j).2.2
  have residue : Nat.gcd d 9 ∣ q-1 := by
    rw [← last, Nat.add_sub_cancel]
    exact residue_of j
  have cap {w : ℕ} (hw : 0 < w) (hdiv : d ∣ w)
      (tr : (Nat.digits 10 w).sum+1 = p ∨ (Nat.digits 10 w).sum+1 = q) : y ≤ w :=
    limit (k := j) le_rfl hw hdiv tr
  have lo : 1 < d := more j
  have hr := (rows ⟨d-1, by omega⟩).2
  dsimp only at hr
  rw [Nat.sub_add_cancel lo.le] at hr
  have hr' := (hr ⟨lo,(miss _ le_rfl).1,(miss _ le_rfl).2,reachable _ le_rfl⟩).1
  rcases hr'.resolve_left (not_not.mpr residue) with ⟨_, good, avoids⟩ | ⟨mem, hz⟩
  · obtain ⟨hw, div, trigger⟩ := ok good
    have le := cap hw div (Or.inl trigger)
    apply False.elim
    refine scan_sound scan (by intros; rfl) (by intros; rfl) 18 d 0 1 (table.getD (d-1) (0,0)).1 (q-1) avoids y ?_ ?_ ?_
    · apply lt_of_le_of_ne le
      intro he
      rw [← he] at trigger
      change (Nat.digits 10 y).sum+1 = q at last
      -- The two primes are different under the input certificate.
      exact neq (trigger.symm.trans last)
    · change (Nat.digits 10 y).sum+1 = q at last
      omega
    · simpa using hd
  · obtain ⟨hw, div, trigger⟩ := ok hz
    exact ⟨_, mem, cap hw div (Or.inr trigger)⟩

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 5000000 in
private lemma small_pairs (p q : ℕ) (lo : 19 < p) (hp : p.Prime) (hq : q.Prime)
    (h : p < q) (top : q ≤ 113) (gap : ∀ r, p < r → r < q → ¬ Nat.Prime r) :
     (p = 23 ∧ q = 29) ∨
       (p = 29 ∧ q = 31) ∨
       (p = 31 ∧ q = 37) ∨
       (p = 37 ∧ q = 41) ∨
       (p = 41 ∧ q = 43) ∨
       (p = 43 ∧ q = 47) ∨
       (p = 47 ∧ q = 53) ∨
       (p = 53 ∧ q = 59) ∨
       (p = 59 ∧ q = 61) ∨
       (p = 61 ∧ q = 67) ∨
       (p = 67 ∧ q = 71) ∨
       (p = 71 ∧ q = 73) ∨
       (p = 73 ∧ q = 79) ∨
       (p = 79 ∧ q = 83) ∨
       (p = 83 ∧ q = 89) ∨
       (p = 89 ∧ q = 97) ∨
       (p = 97 ∧ q = 101) ∨
       (p = 101 ∧ q = 103) ∨
       (p = 103 ∧ q = 107) ∨
       (p = 107 ∧ q = 109) ∨
       (p = 109 ∧ q = 113) := by
  have all_pairs : ∀ u : Fin 114,
      19 < u.val → u.val.Prime → ∀ v : Fin 114, v.val.Prime → u.val < v.val →
      (∀ r : Fin 114, u.val < r.val → r.val < v.val → ¬Nat.Prime r.val) →
       (u.val = 23 ∧ v.val = 29) ∨
       (u.val = 29 ∧ v.val = 31) ∨
       (u.val = 31 ∧ v.val = 37) ∨
       (u.val = 37 ∧ v.val = 41) ∨
       (u.val = 41 ∧ v.val = 43) ∨
       (u.val = 43 ∧ v.val = 47) ∨
       (u.val = 47 ∧ v.val = 53) ∨
       (u.val = 53 ∧ v.val = 59) ∨
       (u.val = 59 ∧ v.val = 61) ∨
       (u.val = 61 ∧ v.val = 67) ∨
       (u.val = 67 ∧ v.val = 71) ∨
       (u.val = 71 ∧ v.val = 73) ∨
       (u.val = 73 ∧ v.val = 79) ∨
       (u.val = 79 ∧ v.val = 83) ∨
       (u.val = 83 ∧ v.val = 89) ∨
       (u.val = 89 ∧ v.val = 97) ∨
       (u.val = 97 ∧ v.val = 101) ∨
       (u.val = 101 ∧ v.val = 103) ∨
       (u.val = 103 ∧ v.val = 107) ∨
       (u.val = 107 ∧ v.val = 109) ∨
       (u.val = 109 ∧ v.val = 113) := by decide +kernel
  exact all_pairs ⟨p,by omega⟩ lo hp ⟨q,by omega⟩ hq h (fun r => gap r.val)
-- Decimal packing keeps the next search for each divisor independent.
-- A slot records the last multiple assigned through that divisor.
private lemma slot {B cur d t y : ℕ} (hB : 0 < B) (ht : cur / B^d % B = t)
    (le : t ≤ y) (hy : y < B) (e : ℕ) :
    (cur + B^d * (y-t)) / B^e % B = if d = e then y else cur / B^e % B := by
  have hpos : 0 < B^d := pow_pos hB _
  have repr : cur / B^d + (y-t) = y + B*(cur / B^d / B) := by
    have hh := Nat.mod_add_div (cur / B^d) B
    omega
  split
  next e0 =>
    subst e
    rw [Nat.add_mul_div_left _ _ hpos, repr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  next ne =>
    rcases Nat.lt_or_gt_of_ne ne with h | h
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos, repr,
          Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hy, Nat.zero_add,
          Nat.div_div_eq_div_mul cur (B^d) B]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add, pow_succ, Nat.mul_assoc (B^e) B, Nat.mul_assoc (B^e) _ (y-t),
          Nat.add_mul_div_left _ _ (pow_pos hB _), Nat.mul_assoc, Nat.add_mul_mod_self_left]

-- A successful search is positive, new and divisible. Every intervening multiple
-- was present. If the fuel runs out, zero cannot satisfy the premise.
private lemma seek_ok (seek : ℕ → ℕ → ℕ → ℕ → ℕ)
    (base : ∀ d b t, seek 0 d b t = 0)
    (next : ∀ f d b t, seek (f+1) d b t =
      if b.testBit (t+d) then seek f d b (t+d) else t+d)
    (f d b t : ℕ) (hd : 0 < d) (div : d ∣ t)
    (past : ∀ m, 0 < m → m ≤ t → d ∣ m → b.testBit m = true)
    (valid : seek f d b t ≠ 0) :
    let y := seek f d b t
    t < y ∧ d ∣ y ∧ b.testBit y ≠ true ∧
      ∀ m, 0 < m → m < y → d ∣ m → b.testBit m = true := by
  induction f generalizing t with
  | zero => exact (valid (base d b t)).elim
  | succ f ih =>
    have noGap (m : ℕ) (hm : 0 < m) (lt : m < t+d) (h : d ∣ m) : b.testBit m = true := by
      apply past _ hm _ h
      by_contra he
      have := Nat.le_of_dvd (show 0 < m-t by omega) (Nat.dvd_sub h div)
      omega
    rw [next] at valid ⊢
    by_cases used : b.testBit (t+d) = true
    · rw [if_pos used] at valid ⊢
      have pass (m : ℕ) (hm : 0 < m) (le : m ≤ t+d) (h : d ∣ m) : b.testBit m = true := by
        rcases le.eq_or_lt with he | lt
        · rwa [he]
        · exact noGap m hm lt h
      obtain ⟨gt, rest⟩ := ih _ (dvd_add div (dvd_refl _)) pass valid
      exact ⟨by omega, rest⟩
    rw [if_neg used]
    exact ⟨by omega, dvd_add div (dvd_refl _), used, noGap⟩

-- A checkpoint contains the current value, a mask of used positive integers,
-- and one search cursor per divisor. No code or output from an external
-- calculation is trusted: the kernel replays each segment from its start.
private lemma initial (q : ℕ) :
    ∃ k : ℕ, 1 = a (k+1) ∧ 1 < 1000000 ∧
        (∀ i < k, (Nat.digits 10 (a (i+1))).sum+1 ≠ q) ∧
        (∀ m, Nat.testBit 2 m = true ↔ ∃ i ≤ k, a (i+1) = m) ∧
        (∀ e : ℕ, 0 < e →
          let t := 0 / 1000000^e % 1000000
          e ∣ t ∧ ∀ m, 0 < m → m ≤ t → e ∣ m → Nat.testBit 2 m = true) := by
  refine ⟨0, x0.symm, by decide, by simp, ?_, ?_⟩
  · intro m
    have z : a 1 = 1 := x0
    change Nat.testBit (2^1) m = true ↔ _
    rw [Nat.testBit_two_pow, decide_eq_true_eq]
    simp [z]
  · intro e _
    simp
    intro m hm h
    omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private lemma advance {q x seen cur : ℕ}
    (prior : ∃ k : ℕ, x = a (k+1) ∧ x < 1000000 ∧
        (∀ i < k, (Nat.digits 10 (a (i+1))).sum+1 ≠ q) ∧
        (∀ m, Nat.testBit seen m = true ↔ ∃ i ≤ k, a (i+1) = m) ∧
        (∀ e : ℕ, 0 < e →
          let t := cur / 1000000^e % 1000000
          e ∣ t ∧ ∀ m, 0 < m → m ≤ t → e ∣ m → Nat.testBit seen m = true))
    (f fuel v b c : ℕ)
    (check :
      let ds : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ)
        (fun _ => 0) (fun _ g n => n%10 + g (n/10))
      let seek : ℕ → ℕ → ℕ → ℕ → ℕ :=
        Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ _ => 0)
          (fun _ go (d seen t : ℕ) => if seen.testBit (t+d) then go d seen (t+d) else t+d)
      let run : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ :=
        Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ × ℕ × ℕ)
          (fun x seen cur => (x,seen,cur))
          (fun _ go (x seen cur : ℕ) =>
            let d : ℕ := ds 6 x + 1
            if Nat.beq d q then (0,0,0) else
            let t : ℕ := cur / 1000000^d % 1000000
            let y : ℕ := seek fuel d seen t
            if Nat.beq y 0 then (0,0,0) else if Nat.ble 1000000 y then (0,0,0) else
            go y (seen ||| 2^y) (cur + 1000000^d * (y-t)))
      run f x seen cur = (v,b,c) ∧ 0 < v) :
    ∃ k : ℕ, v = a (k+1) ∧ v < 1000000 ∧
        (∀ i < k, (Nat.digits 10 (a (i+1))).sum+1 ≠ q) ∧
        (∀ m, Nat.testBit b m = true ↔ ∃ i ≤ k, a (i+1) = m) ∧
        (∀ e : ℕ, 0 < e →
          let t := c / 1000000^e % 1000000
          e ∣ t ∧ ∀ m, 0 < m → m ≤ t → e ∣ m → Nat.testBit b m = true) := by
  let ds : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun _ => 0) (fun _ g n => n%10 + g (n/10))
  let seek : ℕ → ℕ → ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ _ => 0)
      (fun _ go (d seen t : ℕ) => if seen.testBit (t+d) then go d seen (t+d) else t+d)
  let run : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ × ℕ × ℕ)
      (fun x seen cur => (x,seen,cur))
      (fun _ go (x seen cur : ℕ) =>
        let d : ℕ := ds 6 x + 1
        if Nat.beq d q then (0,0,0) else
        let t : ℕ := cur / 1000000^d % 1000000
        let y : ℕ := seek fuel d seen t
        if Nat.beq y 0 then (0,0,0) else if Nat.ble 1000000 y then (0,0,0) else
        go y (seen ||| 2^y) (cur + 1000000^d * (y-t)))
  change run f x seen cur = (v,b,c) ∧ 0 < v at check
  have unfoldStep (f x seen cur : ℕ) : run (f+1) x seen cur =
        let d : ℕ := ds 6 x + 1
        if Nat.beq d q then (0,0,0) else
        let t : ℕ := cur / 1000000^d % 1000000
        let y : ℕ := seek fuel d seen t
        if Nat.beq y 0 then (0,0,0) else if Nat.ble 1000000 y then (0,0,0) else
        run f y (seen ||| 2^y) (cur + 1000000^d * (y-t)) := by rfl
  induction f generalizing x seen cur with
  | zero =>
    change (x, seen, cur) = (v,b,c) ∧ 0 < v at check
    obtain ⟨eq, _⟩ := check
    cases eq
    exact prior
  | succ f ih =>
    obtain ⟨k, hx, hsmall, clean, bits, slots⟩ := prior
    let d := ds 6 x + 1
    let t := cur / 1000000^d % 1000000
    let y := seek fuel d seen t
    have hd : 0 < d := Nat.succ_pos _
    have val : d = (Nat.digits 10 (a (k+1))).sum+1 := by
      have h := sum_eval ds (by intros; rfl) (by intros; rfl) 6 x hsmall
      exact congrArg Nat.succ (h.trans (by rw [hx]))
    obtain ⟨hc, hv⟩ := check
    rw [unfoldStep] at hc
    change (if Nat.beq d q then (0,0,0) else if Nat.beq y 0 then (0,0,0)
      else if Nat.ble 1000000 y then (0,0,0)
      else run f y (seen ||| 2^y) (cur + 1000000^d * (y-t))) = (v,b,c) at hc
    simp only [Nat.ble_eq, Nat.beq_eq] at hc
    split at hc
    · simp only [Prod.mk.injEq] at hc; omega
    rename_i ne
    split at hc
    · simp only [Prod.mk.injEq] at hc; omega
    rename_i positive
    split at hc
    · simp only [Prod.mk.injEq] at hc; omega
    rename_i small
    have hy : y < 1000000 := Nat.lt_of_not_ge small
    have hs := slots d hd
    obtain ⟨grow, divides, fresh, past⟩ :=
      seek_ok seek (by intros; rfl) (by intros; rfl) fuel d seen t hd hs.1 hs.2 positive
    have found : y = a (k+2) := by
      have upper : a (k+2) ≤ y := by
        apply greedyLe (k := k)
        exact ⟨Nat.pos_of_ne_zero positive, fun i hi he => fresh ((bits y).2 ⟨i,hi,he⟩),
          val ▸ divides⟩
      have taken := step k
      by_contra he
      have low : a (k+2) < y := by omega
      have hdiv : d ∣ a (k+2) := by rw [val]; exact taken.2.2
      obtain ⟨i, ihk, heq⟩ := (bits _).1 (past _ taken.1 low hdiv)
      exact taken.2.1 i ihk heq
    have add (m : ℕ) : (seen ||| 2^y).testBit m = true ↔
        Nat.testBit seen m = true ∨ y = m := by simp [Nat.testBit_two_pow]
    refine ih ?_ ⟨hc,hv⟩
    refine ⟨k+1, found, hy, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · rwa [← val]
      exact clean i lt
    · intro m
      rw [add, bits, found]
      constructor
      · rintro (⟨i,hi,he⟩ | he)
        · exact ⟨i, by omega, he⟩
        · exact ⟨k+1,le_rfl,he⟩
      · rintro ⟨i,hi,he⟩
        rcases hi.eq_or_lt with eq | lt
        · subst i; exact .inr he
        · exact .inl ⟨i,by omega,he⟩
    · intro e he
      dsimp only
      rw [slot (by decide : 0 < 1000000) (show cur / 1000000^d % 1000000 = t from rfl) grow.le hy e]
      split
      next eq =>
        subst e
        refine ⟨divides, fun m hm le hm' => (add m).2 ?_⟩
        rcases le.eq_or_lt with h | h
        · exact .inr h.symm
        exact .inl (past _ hm h hm')
      next _ =>
        have old := slots e he
        exact ⟨old.1, fun m hm le dm => (add m).2 (.inl (old.2 m hm le dm))⟩

private lemma before {x b c q : ℕ}
    (certified : ∃ k : ℕ, x = a (k+1) ∧ x < 1000000 ∧
        (∀ i < k, (Nat.digits 10 (a (i+1))).sum+1 ≠ q) ∧
        (∀ m, Nat.testBit b m = true ↔ ∃ i ≤ k, a (i+1) = m) ∧
        (∀ e : ℕ, 0 < e →
          let t := c / 1000000^e % 1000000
          e ∣ t ∧ ∀ m, 0 < m → m ≤ t → e ∣ m → Nat.testBit b m = true))
    (p : ℕ) (neq : p ≠ q) (hp : (Nat.digits 10 x).sum+1 = p)
    (i : ℕ) (hq : (Nat.digits 10 (a (i+1))).sum+1 = q) :
    ∃ j < i, (Nat.digits 10 (a (j+1))).sum+1 = p := by
  obtain ⟨k, rfl, _, early, _⟩ := certified
  rcases lt_trichotomy i k with h | h | h
  · exact (early i h hq).elim
  · subst i; exact (neq (hp.symm.trans hq)).elim
  exact ⟨k,h,hp⟩


-- The certificates record the used numbers and cursors after a bounded number of steps.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private lemma first29 (i : ℕ) (hit : (Nat.digits 10 (a (i+1))).sum+1 = 31) :
    ∃ j < i, (Nat.digits 10 (a (j+1))).sum+1 = 29 := by
  have h0 := initial 31
  have h1 := advance h0 1780 1600 2899
    0x20000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400009000141113019141441d0525104530d74d0152d184134d5330457191491d95552273510595cdd67155211e5550df015dd39305317965d40d75dd6b519443895755251b194b91c5af115534f5a591765b165d4947122d3511c355f721655b19a5795f44971fb75741399745695679c6971b4fd05d31736b159ec9d0db59753b9d74332d619dd936d5db2f5391e4d749f115df2d7b4d179473e4f39d15f31960d96569374f1f97f507d775ad9109f5d747a5b153f1dd09ad57393f91cf73139d65db4d73b55565db3967734b59b5cd359d69d5973f01d77b6dd92fcd1f9531f3e1fbdd6917f35595935f6b356d6f9b437d9fd1b1539fa757b951b96da753cf5d972bc9df5765393d6fd3d5ab957d39b74da577958db96b61f32f351ff935dde133571b557bcbc1fbc5ad9579779f670fdbd32755d9cf974f75f16bb59f6d4d73f5d593cbe5197fa573cf17f57b3f73598d376d6f95e5ed99cb17df7b2dd3f5a73dc9573bc7e59b473db5ed5dd37397b9597f51df371f5b95b57bbdd35dbdb3797797df75df5ffffffe
    0x2fc2f221d54d368905e7e230f56ecf14b67f237c59241c902623bd30f6ac7f906c365fb105155b2af2e48c4b9c44d80291b0aab904e61724b8d4078fbfae2a3673c44da4671a000
    (by decide +kernel)
  exact before h1 29 (by decide) (by decide +kernel) i hit

-- The certificates record the used numbers and cursors after a bounded number of steps.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private lemma first31 (i : ℕ) (hit : (Nat.digits 10 (a (i+1))).sum+1 = 37) :
    ∃ j < i, (Nat.digits 10 (a (j+1))).sum+1 = 31 := by
  have h0 := initial 37
  have h1 := advance h0 2850 1600 4998
    0x4000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100007000046000811010050a1010440148025110116505179101904110912305145120194901540d3511471512c5141313c7914944915d61517514b5491d1355c5171d171205e5d1411db41134533b153549d29545351bc718d55163db5105991d6574c7211dc955d6615353f54511295d910d65725335d505855659b4334959534d2f15515395650c779125d90976175f3118c1559f2711535d64f11f4510f5a15d413b950f5c535d07d35dc1b1d565b361949d7961569916558d5d92f523576f3ddd1360df5195351b64534d299c695795f93fd2154c39cd6bbb05779351f3d4c96c7739b53749c5d747a3585dd597a925d3d13c5379471efd35b5c731b73d16db534d9769741d9dad526731f74d3152fb8593cdd3b6457399491db7552af3513795cdfe7355619e55f0df0b5dd39b05b17d65d48d75df7b519c63a9775d259b994b91c5af135d34f7a591fe5b365d4947332d35d1c375f729655b19a7f95f65971fbf5741399745695779c7971bcfd15d31736b159fcdd1db59753b9d75332d619dd937d5db2f5391e5d749f115df2d7b4d179573e5f39d15f31961d96569374f1f97f507d775ad9109f5d747a5b153f1dd89af57393fb1cff3139d6ddb6d73b55765db396773cb5bb5cd35bd69d5973f09d77b6dd92fcd1f9531f3e1fbdd6917f35595935f6b356d6f9b437d9fd1b1539fa757b951b96da753cf5d972bc9df5765393d6fd3d5ab957d39b74da577958db96b65f36f351ff935dde337575b557bcbc5fbc5ad9579779f670fdbd32755d9cf974f75f16bb59f6d4d73f5d593cbe5197fa57bcf17f57b3f73598d376d6f95e5ed99cb17df7b2dd3f5a73dc9573bc7e59b473db5ed5dd37397b9597f51df371f5b95b57bbdd35dbdb3797797df75df7ffffffe
    0x3d0048b22bc9a430413315cc80b8a15204e042e3a57fb5b2925afd15de3ec383014d220ed2c801dcb0c9697ac7204d45e40da76c924f52948baadfb19f4f177cc601d63681e2df100c671a000
    (by decide +kernel)
  exact before h1 31 (by decide) (by decide +kernel) i hit

-- The certificates record the used numbers and cursors after a bounded number of steps.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private lemma first41 (i : ℕ) (hit : (Nat.digits 10 (a (i+1))).sum+1 = 43) :
    ∃ j < i, (Nat.digits 10 (a (j+1))).sum+1 = 41 := by
  have h0 := initial 43
  have h1 := advance h0 4000 1600 6233
    0x1000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020001402108111100052805141421c10311000b140151911b014511012181451411912d105106014953144905134111f04145d311852119305341615c491c854501027504154945918135055331d061044f191501492513053510c3509141071215e44319411549713149158605ac135165db090751132dd14110952955577105b34d19101f659b45159d51a3575165350d18d1c935164537972151d3dbc45119e57417251d5fbd945b07531585d56d48b165255af179d7451dd69915156bc31a4d21794755b519a4d75527f1894d17cd33585175d71d0d7b1154b94b751395f5d1d1d5966d11535b0d534f40136de1955bb49571397253b715d9559d4533b345719c854cdb953511d966796d65554b10d54321f215c67529e591552d1b5537d61169d75dd5316dc53f9571924b7095a707567925d9d941542f351357959ec534531bcf934946955d61d97514b5491dfb55c5571d579285e5d1611fb41934533b1d3549f29545351bc758d551e3db51059b1f6574c7a11dcb55d6795353f56511e95d938d65fb5335f70585d659b63b4959534d2f3551d3d5672cf79925d9297697df351ac15d9f2711735d64f11f4712f5a9dd413b950fdc535f07d35de1b1fd65b3e1949f79615e9916778d5d92f523576f3ddf1360df51b5351b64534d299c697795f93fd2154cb9cd6bbb0d779351f3d4c96c7739b53749c5d747a3585dd597a925d3d13c5379471efd35b5c731b73d16db534d9769741d9dad526731f74d3152fb8593cdd3b6457399491db7552af3513795cdfe7355619e55f1df0b5dd39b05b17d65d58d75df7b519d63a9775d259b994b91c5af135d35f7a591ff5b375d4947332d35d1c375f729655b19a7f95f65971fbf5741399f45695779c7971bcfd15d31736b159fcdd1df59753bbd75332d619dd93fd5db2f5391e5d749f115df2d7b4d979577e5f39d1df31961d9e569376f1f97f5c7d775af9129f5d747a5b9d3f1dd8daf57393fb9cff3139d6ddb6d73b55765db3b6773cb5bb5cd35bd69d7973f09d77b6dd92fcd1f9539f3e1fbfd6917f35595935feb356def9b437d9fd1b1739fa757b959b96da753cf5d972bcbdf5765393d6fd3d5ab957d39b74fa577958db96b65fb6f351ff935dde337575b557bcbc5fbc5ad9579779f670fdbd32755d9cf974f75f16bb59f6d4d73f5d593cbe519ffa57bcf17f57b3f73598d376d6f95e5ed99cb17df7b2dd3f5a73dc9573bc7e59b473db5ed5dd37397b9597f51df371f5b95b57bbdd35dbdb37977d7df75dffffffffe
    0x160a7094af8b547a9a415b965acf1e7de6b4a921e0d8e23570d39518a584eeb8012dcf73903c135085abfc874cffe0ffd95dcb17d13efc4d0e7f0d4a1218d64fd90b24ec59dddbfc58071f967ea3388fc3dee4474dc671a000
    (by decide +kernel)
  have h2 := advance h1 4000 1600 14205
    0x800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004020080101010821004500138001500103910145005930110145201914114583121125134151d1410c57112571290055493198411597071112514499090510952151551194e914135107174d40110d65d14315b1512552119415195112412153451d901148937105151926d50531144b10d541055a150531497191056519d131d4450257195511494113c521344154952185525125530945540d391143519625045715c59159541157255141109d4919525125530d4710c565995117dc1164735ba5750d74b1556d9a659295114dd7150c735979588de5176955b4e1b5d33d55150b42d1472518dbb5d75121577d9c1dc947129723d14571b7094c5f3175fb495e158db5327511d75d81d25b4db109d7147d255d411fd44913d3d325d34d743b95e1994174973f35539504956973117d65576f199545c0f791a51319ec535533365954dd4d09765526393947d7c535d1d135d433075f5915794b49130db59c457095e16d5251ae511d4196df31314595bf6d447751d591b94457752350cb3cd58b155271e5975d6199057d935317b55128db1d45b5297319456b52c51597814fd371d53159657307713d4d959459a753570d13cd62d59d2d905530fd61055e5b5493c95193c765136b559d0d0d5b57a5534dc5358db1d5411bb7455f521947954d47301d3d59c1d1d6593053d5457b3dcd914f61d963149715e1d67934551b5d10e5271b553194a5e4f35505bbdd70571d371ecb56956901779d84710b65d155a51d5137d7031cd7595f9159579325213451589d4dd553133575cbe51c6d35794931d65f0457b1d797496611d569514d36973911fe55253b0fc51d1561b34355d4b12dd3318d156d52574f65924598954779f3513c195963d555a3954d15b6c3015b5567331954999d35197371f54905d69fd49179c116c52d5745599f61075339a5f54d41f54d35984b55974553dad1c591ad6d521d3151d3319d09de5753e5134d6ad14767b17514955db97215443f29515245b91bdd15b56151d75925d51b765987a1d4c931fd612d525536995d45918f27315737dc516857799511c96db765651249d5d7138d5273a4758d7f170d791d7133b63504d3d557f1cb6c1955655e419595cb355b7d0593ad4570e773d341dd9c3d21f3550fb559d61355a9b35730b709e5df13ce5359f150a52555eb31965d595b1f05335fc29d752791597cd7e523d7d9bcb34f47760d619969f597c914739175d969e1b59d37d25313d7e5ad57196c9739dd9c5727d15b55972f94f3d1f51b2f451b0579b1cd3497b92f52798ed54b7334cdb5174f31f7496fd779873b9970d345617c591cff4545d2773715c94f93a575957bb9d46b1c5f1db5976965138dbd12c352bd5337f21de4f719439d5d7933e935d6c5acd3f365db094753372dd5c1b09f29755f710db34d7bd01f679b451dbd51a35f59e5370f58d1cd35166d3797a951d3dbe45919e57617259d5fbf945b0f5315a5d56de8b16f255af979d7653dd69915176bc39a4d21794f55b719a6d7552ff1896d17cdb3d85375d71d0d7b3154b9eb75139df5dbd1ddb66d31d35b0f534f48937de1955bb497733df25bb735f9559fc533b34d719c8d4cfb953791d966796d6d57cb32d547a1f61fe67729e591753d1bdd37f65169df5ff5316dd5bf9573924b7897af27567da5d9db69552f3d137795dfe535531bcf9b5947b55de1d97d17b74b1dfb55e5571dd79b8fe5d1797fb5393753bb1df749f39dcd353bc759d551e3db590d9f1f65fdcfa11dcb55d77b53f3f57511e95d938de5ff5335f72d85d759b7bb4d79534d2f7751d3d7672df7b925db29f797df359bc95dbf2711f35f65f11f4713f5e9dd413b951fdd535f27d3dde1f1fd65b3e1b59f79615f99177f8d5d97f523576f3ddf1371df51b5b51b65574d299d69f795f93fd3154dbbcd6bfb0d779351fbd5d96d7739b53769c5d747e3795dd597a925d3d93d537b471ffd37b5c731bf3d17dbd34d976d751d9dad536731f7cd315bfb8593cddbb767739d4b1dbf5d2bf3d13795cdff7375e19f55f9df2bddd39b05f97d65d78d77df7f51bd63a9775d2d9bb94bb1e7af1b5d75f7ad93ff5b777d49c7332f3dd1e375f7ab655b1da7f9df67971fbf7741b9df456957f9c7971bcfd95d3373eb179fcdd1ff59f53bbd7d332d61bddb3fdddb2f5391e7d749f135dfad7b4d9f9577e5f39f1dfb1961d9e56b376f1fb7f5c7d775af9129f5d747a5b9d3f1dd8daf57393fb9cff313dd6ddb6d77b55765db7b6773cb5fb5cd35bd69d7977f0dd77b6dd96fcd1fd53df3e1fffd6917f35595935fef356def9b437d9fd1b573dfa757f95db96da753cf5d976bcfdf5765397d6fd3d5af957d3db74fa577d58db96b65fb6f351ffb35dde33f575bd57bcbc7fbc5ad9d7b779f670fdbd3a775d9cf97cf75f96bb59f6d4d73f5d5b3cbe719ffa57bcf17f57b3f73598d376d6f95e5fd99db17df7b3dd3f5b73dd9573bd7f59b573db5fd5dd37397b9597f51df379f5bb5b77bbdd35dbdb37d77d7df75dffffffffe
    0x5a270e2fcc528d46ea779db00cdde3512eae20b5ce1ffc67c870dc0bd935344585e87659658817e2435b6d7a74399c5f8be688c4ffeb32cf1302875ea5db3a2a03ab1b391ef448cbbaa39789edee208b528062cbd4d8b46c2d2a000
    (by decide +kernel)
  have h3 := advance h2 4000 1600 21870
    0x40000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000101002100150001c0011111030500411009114100112001055110912111411311014805190511110271010500019481111142114071010911050109711114410483191505430113c105584111816125101534018941104d13114755021900115185b101441511a110511053091d40510d0341131029658541158055305313052149109941211e4134970501c3d105111927108171014971916105231505915980915525035330c5410916199441694116452591415581034c835125590d07171931004511938d05561146b14965501925494115a449141355c5031d0213c565d1591c817135437125150955d045b1d347119443448b1595015960511d2504ed1091512b12d544110953974125355135ca0181575915334915570569994171956507161124d14d19158b351741719a65515319e5910d0511d731504756950951965d85133d4532416591d195951d2c53110555497b194135126514b54141d31114f31f215051271d4b1595412997557511b964d1856f9055f4d32955171bd4314d05320db5115b51d761265351ad558940d569315651159f151d1a5754914947b81161516531941d1d53d507b34d075501ed9b4914f5513173194415499310d16113c715d02568935945197934572725954b1191cb455375851b496d9505351b5571d0c188375d17735d53934d21154956b5011552d1ac711935161935d9415d9607c4573145954f4491fd35505b18957d315e7105134de1d2c571b1c3159639335759c75d0b5411c5a1765534d551cddb5107975b63d1052df749599c6155571d3db18d549367a5185db4dd5301f65db4154d6517952b116153d5f945d39d257159703f0d751643919fd505d231c5f3694d515729d56d9596093bd351bd134f4e315571994d75b511675a15c437d95150cf271b75519c4964d313057139e5d5c5e515f91c97614b52550c970d45b935a51d5371f70114579b959569435b0d2752c374d545bd56997459096f144f73115995974540f37345bd0dcc131d315ad115d5299d52591573ef71158de59745379573285bd1075f1971b555217a4f14dd8341d351b6919975502d69954919f4472d5315c51559e2934d2d74533ad55d21d63d173559459ae5715b437597d1045b7525531b6455cf3199c1f197252773114cd14d47931525f34797b449d47b59dd130d5055d56f91615595b9a9d65324951bd75e4725134f1d9d5957d33165b17d6071852d1d5d52974151579d841f6941b1cd35715bb5d43186d7593551c94f5345279077589d1515f253b4594b41964df519e115d66729531d45d38b579155e3546174b74d1953d907375d479305e1bdd135de116453111dbdc95451e735974d51d56353d33f84155969594539174b379455c1d3d5857109579b0f65165d32d5894d76b915516de35257251bc1d5d5432c57112df769425d7d31984d1db707115a51659b09d510d527f1751594e91c575317174de0158d65d143bdb551275a1394951f51b34d21db555d963158d3f10d15bd67d70d31564bb0d541857e1535b14979b545675bd131d4c5037719771959451bc53d34c3549521a5d25965532bc5560db9154771972d0d575dc7915974b177357149109dc95b535135538d4754e565995917dc1364735ba5750d74b1556d9a659295114dd7150c735979588de5176955b4e1b5d33d55150b42d1472518dbb5d75121577d9c1dc947129723d14571b7094c5f3175fb495e158db5327511d75d81d25b4db109d7147d255d411fd44913d3d325d34d743b95e1994174973f35539504956973117d65576f199545c0f791a51319ec535533365954dd4d09765526393947d7c535d1d135d433075f5915794b49130db59c457097e16d5251ae511d4196df31314595bf6d647751d591b944577d2350cb3cd58b155271e5975d6199057d935317b55128db1d65b5297319456b52cd1597814fd371d53359657307713d4d959459a753570d13cd62d59dad905730fd69055e7b5493c95193c7651b6b55bd0d0ddb57a7534dcd358db1d5419bb7475f521947956d47309d3d5bc1d1de593073d545fb3dcf914f69d963349715e1d67b34551b5d10e5271bd53196a5e4fb5505bbdd70d71d371ecb5e956921779d84710b65d15da51d7137d7831cd7595f995957b32521b4515a9d4ddd53133575cbe51c6f35794931d67f0457b1d797496619d569714d36973913fe552d3b0fe51f15e1b34375d4b92dd3318d95ed72774f659b4598b54f79f3597e1b596bd555a3954d95b6c301db5d673339749b9d359b7371fd4905f6dfd4917be316cd3d5745799f61a7573ba5f76d41f56d3598cb5d974553dad1e5b3ad6dd21d33d1d3b99d09fe5753e5b34f6ad14f77b37d14b5ddf9725d463f29d1f245b99bdd17b76559d75d25d51bff5b87a1dcc931fd692d52d7769b5d75998f27b35737dc536a57799d13c96dbf65ed125bd5d71badd273a4759d7f178df99d7137b63d06f3d557f5cb6c195d655e41d595cb377b7d0593ed45f0e7f3d34ddd9e3d21f3552fb55dd61b55a9b35730b70be5df33ded359f1d0ad25d7eb31977d795b1f05335fce9d7527d9597cd7f523d7d9bcb34fc7760d6599e9f5b7c914739177d969e1b59d77d25b13d7e5bd57196cb7b9dd9c5727d15bf5972f95f3d1f51b2f451b4579b1cf3c97b93f52798ed56b7334cdf5176f31f7496fd7798f3b9b70d345657e591cff5545d277b715c96f93a575f57bb9d5eb1c5f1db5976967138dbf16c352bd5b37f29df4f71d43bd5d7933e935d6c5acdbf365db494753372dd5c5b09f297ddf710db74d7bd03f679b455dbd51abdf59e5770f58d3cf35167d3797a9d1dbdbe45919e57617259d5fbfd45b0f5395e5d56debb16f275bf979d7e53dd79d15176bf39b4d21794f55bf59a7d755aff18b6d17cdb3db5375d71d0d7f315db9eb75139df5dbf1ddb76d71d35b0fd34f49937de1955bb597733df35bb73df9559fd533b34d719d8d4dfb953791d967796d6d57cb33d547a1f71fe77729e591753d1bdd37f75169df5ff5316dd5bf9573934b7997af27577da5d9db69552f3d137795dfe535531bcf9b5947b55de1d97d17b74b1dfb55e5571dd79b8fe5d1797fb5393753bb1df749f39dcd353bc759d571e3db590d9f1f65fdcfa11dcb55d77b53f3f57511e95d938de5ff5335f72d85d759b7bb4d79534d2f7751d3d7672df7b925db29f797df359bc95dbf2719f35f65f11f4713f5e9dd413b951fdd735fa7d3dde9f1fd65b3e3b59f79615f99177f8d5db7f5a3576f3ddf3371df53b5bd1b6557cd2b9d69f7b5f9bfd3154dbbed6bfb0f779b51fbd5d96f7739b53769c5d747eb797dd597ab25dbd93d53fb471ffd37b5c7b1bf3d1fdbf34d976f751d9dad53e733f7cd317bfb8593cddbb767739d4b1dbf5d2bf3d13795cdff7375e19f55f9df2bddd39b05f97d65d78d77df7f51bd63a9775d2d9bb94bb1e7af1b5d75f7ad93ff5b777d49c7332f3dd1e375f7ab655b1da7f9df67971fbf7741b9df456957f9c7971bcfd95d3373eb179fcdd1ff59f53bbd7d332d61bddb3fdddb2f5391e7d749f135dfad7b4d9f9577e5f39f1dfb1965d9e56f376f1fb7f5c7d775af9169f5d747a5b9d3f5ddcdaf57793fb9cff713dd6ddb6d77b55765db7b6773eb5fb5cd35bd69d7977f0dd77b6dd96fcd1fd73df3e1fffd6917f35595935fef356def9b437d9fd1b573dfa757f95db96da753cf5d976bcfdf5765397d6fd3d5af9d7f3db76fad77d58db96b67fbef351ffb35dde33f575bd57bcbc7fbc5ad9d7b779f670fdbd3a775d9cf97cf75f96bb59f6d4d73f5d5b3cbe719ffa57bcf17f57b3f73598d377d7f95f5fd99db17df7b3dd3f5b73dd9573bd7f59b573db5fd5dd37397b9597f53df379f5bb5b77bbdd35dbdb37d77d7df75fffffffffe
    0x1064c46a2ad3082d379a384f5637466e1db5541bfed2baffbe1118cba4fe63e5ad513c66bf04c4458cf0088ab5aa838e2cfb1eef7fcee2d350f40911ca08bd8ca1759dee75d42a173f7ac32ae9ea72346f83bb2b561069b8ee5127daa000
    (by decide +kernel)
  have h4 := advance h3 4000 1600 30500
    0x200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100012000041000800110000210004001080001100020010400009000100102000050000801010000300004010080001000020100400018000101002000140000810010001200004100080011000021000400108000110002001040010900018010204005002080101000030800401408000300002110040091800050100320014410081009004124010412048001100002d00041411804211010300145180190141501121000514018119101147010143100d01011111a0510441118125111013010148011915010513311005114190c11111471500710109510111092415050510d3305109070019d401497113016531411581458c111125034102514919144915932101545125b101151013318941511c091503552503550011c905914116057161101904410911b04505134395921140835185511d6c11112100693095410d861114914b03d141250b5135804130531d5521c9011345231851548549058351243509051289b141511192290453111d8149641135251447108559111353850349411c5121914d35c01d2903d16511291611416582c911910505e311043559a11d19251f4911f44129531105912d0595c137905174832319025d141959251245615147f19581041713a7c14d41154935035111a3654d1259c4819d4713513153411d850911cf7105770d04f30171cd43149559354a514705593510c52d03d5119061629311550719a4514521744b15c14585125db4171945d1212d815531d0b10c075d15834913170f65184150d94125721125610d11d4c97119411786054413594d9149143191254445f0953995425145c34f1d100575836b55845120d33d95155b5015c1211b4515974169975504599d27520127254951d04955c31505314d679111a5485138d7411156193c13494152e5a11559558127141357655149441d1d319073359345051391c4d549471619675549119dc93c735135331dc2d95565934715d3116bd2515435291d1441399b4531d603459351859d5931718375164d1095fd03121d0611e941d14d6515d335f90104d75b95155945db0571506158b5090d533524d759239459b7114715b645185b1955f7093711556558c995d509735253651b0d05159b61b151159171e457710517cd18514d2d1247559561f19f51c4b11971f04f215559179a410917d527550d6691d12d585137d10765571954b149c13225351b47dd95550513592551198815e931346115d7ad01975156931b1516d561594331941d743b559553cf64910167954156d1792d53110d370d171341b1135dd59251c0f3553d311b245565639d491095d115523725515941d98925115331d76560979955196d03935569304f54d30105b651e55149d774193513493dd6051e53116591e9465515a5d351109d4b15535f053f0d01905161d9655594d13cd3d51717095513c9a1574510b93955975984355923564525d5db19d045233335851f095c93437511db34d165491e79b5514b2f1307a197c57191098e535167717914954d353cc1579f45e1129554d79925d8f129594915f62b10575185d70d7511276f91433e99156dd215b5b54df118d16533459391c94c973b07111d2271cf255459b4957131db554c71cb4f9315259b7571f46904df195d174f7133c5255861d19569257217365389c5144d3b114f5d96dd225351e5b11dc43d15a5d85350d70d1dd2d94d137d53102d6dd5471596d5b15713a5374958bd45331e5d34970543f3d105599967d2857115d9779d6105731f0dd15bd09155e5177370d54189565d96537b419645a5b14955bd135cd379355dcd4717bd3111cd11d78f255611c6bd4965511f2d794117f45954d375c5331d4a1bc565d3591d95f1b5537125350955d04fb1d74793944364db959d515962511d259ced14b5532b5bd54493095397e52535713dde0d81575b153349d5574569b94179956d07561126d14d59358f355f41719e75515b99e5912f4511df31d047569529d1d65dad133d4d32456791d195955d2c7311155d497b1f453712e514b5e141d31934f31f615855a71d4b35954129d7557711b964d1856fb055f4df2955571bd431cd45322db5115b51d763265351ad558960d56d395651179f151dda5754b14947b81561536531949d1d53f507b34d475507ed9b4994f5513173194c1549d310d56193c715f42568db59451b797457a725956b1195cb455377851b49ed9505351b5579d4c18a775d17f35d53b34d211d4956b7011552d1ac713975161d35d9435d9607c4573165954f4c91fd37505b18957d317e71051b4de1d2c571b1c3159639335759c75d0b5411c5a1765534d551cddb5107975b63d1052df749599c6155571d3db18d549367a5185db4dd5301f65db4154d6517952b116153d5f945d39d257159703f0d751643919fd505d231c5f3694d515729d56d9596093bd351bd134f4e315571994d75b511675a15c437d95150cf271b75519c4964d313057139e5d5c5e515f91c97614b52550c970d45b935a51d5371f70114579b959569435b0d2752c374d545bd56997459096f144f73115995974540f37345bd0dcc131d315ad115d5299d52591573ef71158de59745379573285bd1075f1971b555217a4f14dd8341d351b6919975502d69954919f4472d5315c51559e2934d2d74533ad55d21d63d173559459ae5715b437597d1045b7525531b6455cf3199c1f197252773114cd14d47931525f34797b449d47b59dd130d5055d56f91615595b9a9d65324951bd75e4725134f1d9d5957d33165b17d6071852d1d5d52974151579d841f6941b1cd35715bb5d43186d7593551c94f5345279077589d1515f253b4594b41964df519e115d66729531d45d38b579155e3546174b74d1953d907375d479305e1bdd135de116453191dbdc95451e735974d51d56353d33f84955969594539174b379455c1d3d5857109579b0f65165d32d7894d76b915516de3d257251bc1d5d5432c57112df769425d7d31984d1db707115a51659b09d510d527f1751594e91c575337174de0158d65d14bbdb571275a9394971f51bb4d21fb555d96315ad3f90d15bd67d70db3564bb0d549857eb535b1cd79b745675bd131f4c503ff197719594d1bc73d34c3d49523a5d25965572bc556adb91747719f2d0d775dc7d15976b3773d7159309dc9db535335538d4774e56599d917de1b647b5be5f50d76b1556f9a679a95916dd7158c7b5b79589de5176975bce1b5d37d551d8b42f1473598dbb7d75129577dbc1de9c7129733d14d79b7294c5ff175fb49de1d9db5327591d75d87d25f4db109ff157da55d4b1fd46953d3f367d3cd74bb95e199c174b73f35d3952695697b197d655f7f999547e0f79ba55339fc53d533b65954dd4d0b767526bd3947d7cd3dd1d135d433877f5b15795b69132db59ec57597e16d7a59ae731d4196df3b314dddbf6d66f771f591bb4457fd23d0ef3cd58b355273e59f5d65b90d7d9b5317b55328db1d75b729f3d9476b56cd1597a14fd3f1f733596d7f0771fd4db59659b753570db3cde2d5ddad9257b0fd69255f7b5493c95193c7651b6b5fbf0d0ddb57a753edcd378df1d541bbb74f5f5319479d6f6730dd3d5bc3d1de593073dd45fb3def954f69d96b349795e1d67b3c551b5f52e5279fd53196bde4fb5595bbdd74f71d373ecb5e9569a1779d85730b65d35da71d7d37d7831cd7d97f995d57b32521b4517b9d4ddddb1335f5cbe51c6f357b4935d67f24dfb9d797596699f569714d36d7391bfed52d7b0fe51f15e3b35375d4b9add3398d95ed72774f65bb4598b54f79f359fe1b596bd555a3974d95b6c701db5d6f3339749b9d359b7371fd4945f6dfd4917be317cd3d5747799f61a7573ba5ff6d41f57d3598cb7d974553dad1e5b3ad6dd21d33d1d3bb9d09fe5753e5b34f6ad14f77b37d14b5ddf9725d463f29d1f245b99bdd17b76559d75d25d51bff5b87a1dcc931fd692d52d7769b5d75998f27b35737dc536a57799d13c96dbf65ed125bd5d71badd273a4759d7f178df99d7137b63d06f3d557f5cb6c195d655e41d595cb377b7d0593ed45f0e7f3d34ddd9e3d21f3552fb55dd61b55a9b35730b70be5df33ded359f1d0ad25d7eb31977d795b1f05335fce9d7527d9597cd7f523d7d9bcb34fc7760d6599e9f5b7c914739177d969e1b59d77d25b13d7e5bd57196cb7b9dd9c5727d15bf5972f95f3d1f51b2f451b4579b1cf3c97b93f52798ed56b7334cdf5176f31f7496fd7798f3b9b70d345657f591dff5545d377b715c96f93a575f57bb9d5eb1d5f1db5976967138dbf17c353bd5b37f39df5f71d43bd5d7933e935d7c5addbf365db494753372dd5c5b19f297ddf710db74d7bd13f679b455dbd51abdf59e5770f59d3cf35177d3797a9d1dbdbe55919e57717259d5fbfd55b0f5395e5d56debb16f275bf979d7e53dd79d15176bf39b4d21794f55bf59a7d755aff18b6f17cdb3db5375d71d0d7f315db9eb75139df5dbf1ddb76d71d35b8fd34f49937de1955bb597733df35bb73df9559fd533b34d719dad4dfb953791d96779ed6d57cb33d547a1f71fe77729e591753d1bdd37f75169df5ff5316dd5bf9573934b7997af27577da5d9db6b552f3d137795dfe53d531bcf9b5947b55de1d97d17b74b1dfb55e5571dd79b8fe5d17b7fb5393753bb1df749f39dcd353bc759d571e3db590d9f1f65fdcfa11dcb55d77b53f3f57d11e95d938fe5ff5335f7ad87d759b7bb4df9534d2f7771d3d7672dffb925dba9f797df35bbc9ddbf2719f37f65f11f471bf5e9ddc13b951fdd735fa7d3dde9f1fd65b3e3b59f79615f99177f8d5db7f5a3576f3ddf3371df53b5bd1b6557cd2b9d69f7b5f9bfd3154dbbed6bfb0f779b51fbd5d96f7739b53769c5d747eb797dd597ab25dbd93d53fb471ffd37b5c7b1bf3d1fdbf34d976f751d9dad53e733f7cd317bfb8593cddbb767739d4b1dbf5d2bf3d13795cdff7375e19f55f9df2bddd39b05f97d65d78d77df7f51bd63a9775d2d9bb94bb1e7af1b5d75f7ad93ff5b777d49c7332f3dd1e375f7ab655b1da7f9df67971fbf7741b9df456957fbc7971bcfd95d3773eb979fcdd5ff59f53bfd7d336d65bddb3fdddb2f53d1e7d749f535dfaf7b4d9f9577e5f3df1dfb5965d9e56f376f1fb7f5c7d775af9169f5df47a5b9d3f5ddcdaf57793fb9cff713dd6ddbed77b55765db7b6773eb5fb5cd35bd69d7977f0dd77b6dd96fcd1fd73df3e1fffd6917f35595935fef356def9b437d9fd1b573dfa757f95fb9eda75bcf5d976bcfdf57e5397d6fd3d5af9d7f3db76fad77d58db96b67fbef351ffb35dde33f575bd57bcbc7fbc5ad9d7b779f670fdbd3a775d9cf97cf75f96bb59f6d4d73f5d5b3cbe719ffa57bcf17f57b3f73599d377d7f95f5fd99db17df7b3dd3f5b73dd9573bd7f59b573db5fd5dd37397b9597f53df379f5bb5b77bbdd35dbdb37d77d7df75fffffffffe
    0x1863f70224b5ac4e3a3558d9982fa29bdf61699908f5dca710ae20bcf23be43d1f39a272aed2da3e99d028e19dc340a2b18d0a6d7a433a1f9169d6b4bf51e60464d046441047f32ff9e9251d6c494f6cfdbd07ead5d44a43616cb7daa000
    (by decide +kernel)
  have h5 := advance h4 4000 1600 37527
    0x80001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001001020000500008010100003000040100800010000201004000180001010020001400008100100012000041000800110000210004001080001100020010400009000100102000050000801010000300404010380001500021180404058010121042010140008c10015001206004111080051800121400400309000115003091050141900131010611015109085105010033140501118011d001034110452119111111412803150505c102110913404151810925511114a101459011a119551106191043510d03090015a101954134c13135001304814911184541034331104500919985115162114161144914114109e25105110187931115035171d0090c411d152171211741059941108543051251244b010110c935114d1502a140115127910d44111d21814310310915065185135141520925c1411d005138113145050912914531125314934101cb510535192510052149c931944107031155914940918125225534817181125914034901564529114315c121058751a5910954130b710041119b0d0d121124814d271191251551139069505359053389043541359b49d48551210a5524511d1d30c121c36151942115931117415b25114d2d484b119141611615c4118dc1915127115375830d080759153159475321b110513493811543116ce34901142d350f5111974110335b05c5590499d521504137812d5582d11d130957120561814f55d119a4335185054bf0155525124910d1510993350403793314c161914915824705475125394905d10125bc5530d58105d31917014947129935114559a161341315e5011950934db551431d870301527584d5094594113501633190495c0bd105834d2213152587c154995133561944310911514121fb411594019287514513192c53c539045930916d45071584954971910735415735c849051719b5436d4113c52114cd5681114d0259245519073c0d35914191f21545531155e1491d111967486114c54d39925115074f2191c1619d4195923120435705158d14114d73025770912945835585a1d9655141a51759118641095b1d0d514943b17125545534c10151c65b56314d151a152d194171950d244791655149a2558975014b15836511321944831d85107521535b55c4c9180351a5172d45150161c9411591132d6651144d495390492543551390d564d3510f211970d549319d4954e7618512558c511f559385654559b9d1750427791585590197853717435093c1455e19b54919651c4d3531c355d3050a93554595390613512d61451c9719955255a5634d617001fd894915847366571505878d1051d321127d149d614587d324115d25d29561956f1798415d131dc5334951f10da58051b1e1513b57191455490b96453151e175c74164c351b5790f44154b31094571971d7512754491e90d14d52753c151d56991175905270d14194de1955316a31521d2d18cd549751371331f4515900b5dd31315d159665921751449f891450152d705331dc3914d65395935d5294037593751c985139525d24170d5314d1a1124556f01351d35d143519377211755cf990d45d3516950459497c93d325157130dc7540d63915335b4d5245319a5b559101b71255a471995c145933954173971d4c13d1d4f15927101fb5585514964b7053511db32d549071619dc11cd7153056531515599459c131325534b03d54d79546915933509567565b3491510d3b1d95151be0d15175d251f5d4211c975b1c116d57161d219055d0917b0472517479d9311509371a5511d6c5115a11669319543cd965514b14b57d159251f7137d04130579d5575c9211355231c51549d5b05935524f5094556a9f1d15119922d0653115d9149ec517535744730955951175387134d411cd361d14d35d01d295bd165152b1611416592cd51912545f3110c355da15f19251f4991f44129731515912d4595c137905174d3a319565d341959251a45655147f19581049713e7d16d4115493d135511b3654d1259c491dd4733513153c91d952913df7905778f04f301f1dd53349d593d5a534715593590c56d33f51198616a9315551799a55165a1744b15f14795125db4171967d1212d91d533d0b12c975d15bb49171f0f651b4150d9c165723125710d19d4cf711b41979605e413594db14916319925d445f2b539955ad145d34f7d1095759b6b55945b20d33f95955bd015e5211b451d97456bd75505d99de77245273d4951d64955d79507316d67919da5585338d751915e193c134b4953e5a395595595271473576d594d441f1d3190f3b59765057399d4d54b47161de75549319dc93c735137331dc2d95565b34715df116bd2515435a95d1465399b4d31d60345d351859d597171877d164d1295fd03d21d0631e941d94d6517d335fd8104d77b95155945db07715061d8b5092d53352cd75963945db7914715b645185b1955f7097711d56558e995d509735253651b0dc5159f61b1511d9571e657710597cd58714d2d1a47559761f1dfd1c4b13971f04f21555b179e418957d527550d6e91d52f585137d50765771954b949c13225351bc7dd957505535925511bc815edb1346135d7ad09d75156931b5596d5617943319c1d747b559553cf64912567954956d57b2d53118d370d771345b9135dd79651c0f3553d311b645d65639f491095d115523725515941d98f251153b1d76560d7995d196d43935569b04f54f70105fe51e55349d7749d3513693dd60d1e53136591e9c65515a5d351189d4b17535f05bf0d41b05561d9655596d13cd3d51717295513cda1574710bd39d5d759a435596b564527d5db19d445237335851f095c93477511db34d565495e79b5514b6f1307a197c57195098e535167717954954d353cc1579f45e1529554d79965d8f529594915f62b10575185d70d7511276f91433e9d156dd215b5b54df118d56533459395c94cd73b07111d6271cf255459b4957131db554c71cb4f9315259b7571f46904df195d174f7133c5255861d19569257217365389c5144d3b114f5d96dd225351e5b11dc43d15a5d85350d70d1dd2d94d137d53102d6dd5471596d5b15713a5374958bd45331e5d34970543f3d105599967d2857115d9779d6105731f0dd15bd09155e5177370d54189565d96537b419645a5b14955bd135cd379355dcd4717bd3111cd11d78f255611c6bd4965511f2d794117f45954d375c5331d4a1bc565d3591d95f1b5537125350955d04fb1d74793944364db959d515962511d259ced14b5532b5bd54493095397e52535713dde0d81575b153349d5574569b94179956d07561126d14d59358f355f41719e75515b99e5912f4511df31d047569529d1d65dad133d4d32456791d195955d2c7311155d497b1f453712e514b5e141d31934f31f615855a71d4b35954129d7557711b964d1856fb055f4df2955571bd431cd45322db5115b51d763265351ad558960d56d395651179f151dda5754b14947b81561536531949d1d53f507b34d475507ed9b4994f5513173194c1549d310d56193c715f42568db59451b797457a725956b1195cb45537f851b49ed9505351b5579d4c18a775d17f35d53b3cd211d4d76b7013552d1ad7139751e1d35d9435d9607c4573175954f4c91fd37545b18957d317e71051b4de9d2cd71f1c3159639335759c75d0bd411c5a5f65534f551cddb5127975b63d1056df7495b9c6155571d3db38d549367a5185db4dd5301f65db41d4d6517d52b116353d5f955d39d25f159703f0d751663d19fd505d231cdf3694d515729d76d9596193bdb59bd135f4e315571bb4d75f511675a9dc4b7d95150cf271b75719c4964d39b05713df5d5c5e535f91d97614b5a558c974d45b937a51f5371f70534d79b9d9569435b2d2752e374d545fd569974d9096f174f73915b959745c4f37365bd0dcc331d315bd935d5299d52595573ef73158de5b7453795f32a5fd50f5f1971b555b17a4f14fd8b41d371b6919bf5522d799d4919f6472dd715c71579ea934d2d7453bad57f21d63d573779459af5715b43f59fd3047b7525f31b665dcf3999d9f19725e773134ed14d4793b525f3c797b64dd67b59fd370d51d5dd6f99615d95f9a9f653a4955bd75e4fa5936f1d9dd957d33165b97d6071852d9d5d52d7415957bda41f79c1b1cfb5f15bb5d53186f7db3553c94f5b4d27b877589d1517f253bc594b61d6cdf519e715d66f29533d47d38b579f55e35c6974b74f19d3d917375d4f9345e1bdd1b5de336553191dbfe95c51e735d74d59df6353f33f849579eb59457d174b37b455c1d3d785710b579b2f6516dd32df894d7eb91571ede3d257275bc1fdd5c32d5711adff6b425d7d319c6f1db78f115a51759b09d534d527f1751794e99c57533f174de0578f65d34fbdb5712f5a9394971f55bb6d21fb555d97315ad3f90d15bd67d70fb3564bb4d549857eb535b1dd79b745675bd131f4c503ff997719594d1bc73f34cbd49723a5d25965572bd556adb9b747719f6d0d775dc7d15977b37f3d7359309dcdfb535b3d538d47f4e56599f917de1b64fb5be5f50d76b3556f9a67ba95996dd7158cfb5b79589de5176975bce1b5d37d551f8b42f1473598dbb7d75129d77dbc1de9c7129733d14d79b7294c5ff175fb49fe1d9db5327591d75da7d25f4db309ff957da55d4b1fd66953d3f367d3cd74bb95e199c174b73f35d3952695697b197d655f7f999547e0f79ba55339fcd3d533b65954df4d0bf67526bd3947d7cd3dd1d135d43b877f5b15f95b69132db59ec57597e16d7a59ae731d4196df3b314dddbf6d66f771f591bb4457fd23d0ef3cd58b355273e59f5d65b90d7d9b5317b55328db1d75b729f3d9476b56cd1597a14fd3f1f733596d7f0771fd4db59659b753570db3cde2d5ddad9257b0fd69255f7b5493c95193c7651b6b5fbf0d0ddb57a753edcd378df1d541bbb74f5f5319479d6f6730dd3d5bc3d1de593073dd45fb3def954f69d96b349795e1d67b3c551b5f52e5279fd53196bde4fb5595bbdd74f71d373ecb5e9569a1779d85730b65d35da71d7d37d7831cd7d97f995d57b32521b4517b9d4ddddb1335f5cbe51c6f357b4935d67f24dfb9d797596699f569714d36d7391bfed52d7b0fe51f15e3b35375d4b9add3398d95ed72774f65bb4598b54f79f359fe1b596bd555a3974d95b6c701db5d6f3339749b9d359b7371fd4945f6dfd4917be317cd3d5747799f61a7573ba5ff6d41f57d3598cb7d974553dad1e5b3ad6dd21d33d1d3bb9d09fe5753e5b34f6ad14f77b37d14b5ddf9725d463f29d1f245b99bdd17b76559d75d25d51bff5b87a1dcc931fd692d52d7769b5d75998f27b35737dc536a57799d13c96dbf65ed125bd5d71badd273a4759d7f178df99d7137b63d06f3d557f5cb6c195d655e41d595cb377b7d0593ed45f0e7f3d34ddd9f3d21f3552fb55dd71b55a9b35731b70be5df33dfd359f1d1ad25d7eb31977d795b1f05335fcf9d7527d9597dd7f523d7d9bdb34fc7770d6599e9f5b7c915739177d969e3b59d77d35b13d7e5bd57196db7b9dd9d5727d15bf5972f95f3d1f51b2f451b4579b1cf3d97b93f53798fd56b7335cdf5176f31f7696fd7798f3b9b71d3c5657f591dff5545d377b715c96f93a575fd7bb9d5eb1d5f1db5b76967138dbf17c353bd5b37f39df5f71d43bd5d7933e935d7c5addbf365db494753372dd5c5b19f297ddf718db74d7bd13f679b475dbd51abdf59e5770f59d3cf35177d3797a9d1dbdbe55919e57797259d5fbfd55b0f5395e5d56debb16f275bf979d7e53dd79d15376bf39b4d21794f55bf59a7d755aff18b6f17cdb3db5375d71d0d7f315db9eb75139df5dbf1ddb76d71d35b8fd34f49937de1955bb597733df35bb73df9559fd533b34d719dad4dfb953791d96779ed6d57cb33d547a1f71fe77729e591753d1bdd37f75169df5ff5316dd5bf9573934b7997af27577da5d9db6b552f3d137795dfe53d531bcf9b5947b55de1d97d17b74b1dfb55e5571dd79bafe5d17b7fbd393753bb1ff749f3bdcdb53bc759d571e3db5b0d9f1f65fdcfa31dcb55f77bd3f3f57d11e95d938fe5ff5335f7ad87d759b7bb4df9534d2f7771d3d7672dffb925dba9f797df35bbc9ddbf2719f37f65f11f471bf5e9ddc13b951fdd735fa7d3dde9f1fd65b3e3b59f79615f99177f8d5db7f5a3576f3ddf3371df53b5bd1b6557cd2b9d69f7b5f9bfd3154dbbed6bfb0f779b51fbd5d96f7739b53769c5d747eb797dd597ab25dbd93d53fb471ffd37b5c7b1bf3d1fdbf34d976f751d9dad53e733f7cd317bfb8593cddbb767739d4b1dbf5d2bf3d13795cdff7375e19f55f9df2bddd39f05f97d65f78d77df7f51bd63a97f5d2d9bb94bb1e7af1b5d75f7ad93ff5b777dc9c7332f3dd1e375f7ab655b1da7f9df67975fbf7741bddf456d57fbc7975bcfd95d3773eb979fcdd5ff59f53bfd7d336d65bddb3fdddb2f53d1e7d749f535dfaf7b4d9f9577e5f3df1dfb5965d9e56f376f1fb7f5c7d775af9169f5df47a5b9d3f5ddcdaf57793fb9cff713dd6ddbed77b55765db7b6773eb5fb5cd35bd69d7977f0dd77b6dd96fcd1fd73df3e1fffd6917f35595935fef356def9b437d9fd1b573dfa777f95fb9eda75bcf5d976bcfdf57e5397d6fd3d5af9d7f3db76fad77d58db96b67fbef351ffb35dde33f575bd57bcbc7fbc5ad9d7b779f670fdbd3a775d9cf97cf75f96bb59f6d4d73f5d5b3cbe719ffa57bcf17f57b3f73599d377d7f95f5fd99db17df7b3dd3f5b73dd9573bd7f59b573db5fd5dd37397b9597f53df379f5bb5b77bbdd35dbdb37d77d7df75fffffffffe
    0x1d96a48dd48734f027be209da8f0d0f72a5bf1fea779aebc66e6a173fdecf6953278306298c8069bc6b52a6a331b267d01afb1c458c2248fe8d8e57ebec113b80191fdc16e4e2e7fb1ce71b5d7d0693b4207a0a3a2a5c814c3f9b7daa000
    (by decide +kernel)
  have h6 := advance h5 4000 1600 44356
    0x4000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080011000021000400108000110002001040000900010010200005000080101000030000401008000100002010040001800010100200014000081001000120000410008001100002100040010800011000200104000090001001020000500008010100003000040100800010000201004000180001010020001400008100100012000041000800110000210004001080001101020010c0000940010030200015000088101004030102401409001100806010551001b400101002005940111c11051211301114501081111054121031501158001118103415051002905011011210945110581101711031101405189010141142131150011c401191512050141531910410401318505514091013540431181410d1a111513016391450511dd35901102415975314905170101b84114d5018502112403411150895d0141110265201511058149149157211443141b09114051a5130d4510813191417710116c011d05815912314105034190955101d3190461112910412519691504414183511511070493d105085131112925041d1411c9215205071143558149141111e5231144114db110591503414951513c950107103121c54111d0091453531527414019090589453405552112d50411091394c141134915532105a151051119b4511541124b3055450d031184916141951125875531104308515955094117134135104555818105d05526311145164911094111364904131185c15525139125404158816951107105070d01905511d14b151151240d51ad11097451452182d15411059f831144015b63110d152159158051a1533105774100d1c12d5d5135872105065914995955128721314531d93145835135814d06158d3512431bc341511219a48509553151e5114195801f1883550553490e131161856114955925c29115214b355241351f41519c412093150523d92051d123914d5585690313516471091d9105b581533192014443199d114d41173b2515451081493d161324116d03d8493111c17583051053d145b50907191561585930b5491567510587498110d127c35115c0752c131915012970154571924794911301835384591d65160921155d11d1e90d13510711d972910d65035130a545455a19943359053341215d491dd501055371271509049189398043519371251a15458159a5105d6501c311944d361359c5431941d16125b141148791e9035104134d175451290b4531912104e71145f15930d103250a49178d411552196c110d1195c5251151778061c0835915154f05330525504bd19119150231b44149691089354165119651089751158b0b06155121385915c10d31c2552533895710017789415d941d3503112561495411c9a5065510936361d3550d011925d07531156b5582415103d7951159449b4125055130dd050d169914f54903530565934951815146731d25610d881559711a4135c7054d9651c5912905569321d14515942b140351450b6d2111556581d71481d1215311c6070951184925534d15b0014cc351b5911967570123c54d1c91510d427514354d619509751953f1c441311f1b15014d3193cd6150d15493250706516451c905154d312753359605845b11c593494471113d424154856919165d07c31d171043699541158d1121d35165751d9513c5251a4712950d45831914015d2570b127054991c1f101571525571948dd4525187b34d51111a65df4516b4592456999555393412d0315ad45c912750937504951874da7531154a1cb45d055a1595d158e191443734d134d1495a165956135d3313d4617049f49111c45e5234731f04550939985155d6251416514c95cd14139e255251909c79313b5435171d00b4c473d153179291755259b715185478512d1246b095116c935154d178aa54113d167f10d64511d21cd4315b50b17075185935d49522d75d1413d8055785331d5050996914731325714d34941df510735392551c5214dc9319551070b1555954b40998165b25574e1718556591d834d0156452b1143d5c5610da751b5d14974171b730045919b8d0d521364815d37199925555313956950d3594533ad0435417d9b4dd48751214a55a4555d1d30c131c36d5194215793111741db25514d2d4c5b119941651617c4118dc1915167117375d30d08075d153359475325b1105174b3811543196ce74903142d351fd111d74530335b45dd590499d721514137952d5592f11d130d5f120561934f55d119a4735185354bf0155d25164d12d1514993b50453793354d1619d4915924705575525b94945d12125bc5538d58505d719171149c712dd35314559b169341715e751195097cdb551433d9717015a75c4d50b45951135d1637194695c1bd10d934d2213156597c1d4995133761954350911554123fb45159481d2d7516513192c5bc53d145b30916d459715c495697191073d515735da49051719b5536d4133c53114cd5695114f1259245599077c0d35915191fa1545531355f1491d911967586114d54d39925515174f2191c1e19d4195b23130535f05158d16114d7312d770d12965935585b9d9655143a51759119641495b3d0d51494bb17525565535d101d1d65b56314d151a1d2d1d4173950d245791655149a2559975194b15936711331944931dc5107521535b5dd4cd181351a5172dc5154161f94115911b2d7651165d495390c92553553390d564db510f311b70d549319d4954f7618512558c511f559385655559b9d1750437791595590197853717435093c1455e19b55919651c4d3531c355d3050a93554595390613512d71451c9719955255a5734d617801fd9b491594f366573505978d1051d321127d949d616597d32c115d27d29561956f17b8415d1b1dc5334951f18da59071b1f1593b571b1455498b96453151e17dd74166d351b5f90f44354b31194571971d7512f54491e90d14dd2753c351d56991175925370d1c194de3955316b31521f2d18cdd49751371331fc515902b5dd31b15d15b665921f51449f891450952d707331dc3914d65395935dd294037593751c98513b525d24970d5334d1a11a4556f21351d3dd143539377219755cfb90d45db516952459497c93d327157130dc7540f639153b5b4d5245319adb559121b7125da4719b5c1459b3954173971d4c13d1d6f15927901fb57855149e4b7053511db3ad549071619dc91cd717305653951559b459c139325536b03d54d79546b15973589567565b3495d10d7b3d95151be0d15775d251f5d4213cd75b1c116d57161d219055d0b57b047a51747bd971158d371a7511d6cd115a13669319d43cdd65514b1cb57d17d251f7937d44330579dd575c96113552b1c51569d5b05d35524f509455eadf1d3511996ad0653315d9149ec5177357447b095597157538f134d431cd761d14d35f41d295bd165172b5611c56592ed51952d45f3130c355de15f1d251f4999f4412b731515912d45b5c537985174d7a31956dd341979651a4d655147f1958184d713e7d16d49154d3f135511b7654d7259c499dd4733553153c91d952913df7905778f44f305f1dd53349d593d5a534715597590c56d33f5119c616ad315551799e55165a1744b15f54795525db4171967d1252d91d533d4b12cd75d15bb49571f0f651b4150ddc165723125710d59d4cf711b41979605e453594db14956319d25d445f2b539955ad145d34f7d1095759b6b55945b20d33f95955bd015e5211b451d97456bd75505d99de77245273d4951d64955d79507316d67919da5585338d751915e193c134b4953e5a395595595271473576d594d441f1d3190f3b59765057399d4d54b47161de75549319dc93c735137331dc2d95565b34715df116bd2515435a95d1465399b4d31d60345d351859d597171877d164d1295fd03d21d0731e941d94d6517d335fd8304d77b95155945db07715461d8b5292d53352cd7596b945db7d14715b645185b1955f709f711d56558e995f509735353651b0dc5159f61b1511f9571e657710597cd58714d2d1a47759761f1dfd1c4b93971f04f21555b179e419957d527d50d6e95d52f587137d5076577195cb949c17225351bc7dd9575055359a5511bcc15edb1346135d7ad09d75956931b5596d5637943319c1d747bd59553cf64912567954957d57b2d5b118d374d771347b9135dd79651c0f3553d351b645d65639f493095d11d523725515941db8f251153b1d765e0d79d5d196d4bb35569b14f54f72925fe51e55349d7f49d3513693dd68f1e53176591e9e65d15a5d351189d4b37535f25ff0f41b0d571d96d5596d13ed7d51717295513cda1574718bd39d5f759a437596b5655a7d5db99d44d277335853f0d5c93477d11db34d56549de79b7514b6f1307a197c571950d8e535b67717955954d353ec1579f55e1529774d79975d8f529d9c935f62b10577187d70d7515276f914b3edf157dd215b5b55df198d5e533459795c96df73b07131d6271cf255459fc957133db554c71eb4f9395659b7571f46924df197d174f713bc5255869d19d6b257217365389e5944d3b554f5d96fd225351e5b11dee3d15a5dc5350d70d1dd2d95d137dd3322d6dd54715b6d5b1d713a5374958bf45731e5d3697054bf3d905599967d2a57117d9779d6105f31f0dd95bd09157e5177374d541995e5d96d37b419645a5b16955ff135cd3f93d5dcd47d7bd3313cd11d79f255619c6bd4975511f2d794117f55954d37dc5331d4b1bc567d3591d95f5b553f12d350d55d04fb1d76f93944364db959dd35962511f259cef14b5532fdbd5449f097397f52535713dde0d89575b1573c9d5574569b9517b956d87d61126d14d59358f355f4171be7d515bd9e5912fc711df31d2475697a9d1d65dad933d6d32456791d1b59d7d2c7351555d4b7b9f453713e514b7e341d71934f33f61d855a71d5b3d954129d7557753b964d19d6fb055f4df2957571bd435cd45332db5915b51d763667351af55c960d56db956d9179f151dda5774b34d47b815695b653194dd1d53f707b34d775507ed9b4994f55931733b4c1549d712d5699bc715f43568db59651b797457a7a595eb1595cb45737f871b49ed950d351b5d79d4c19a775d17f35d53b3cd291d4df6b701b552d3ad7339751e3d35d9c35d9607c45f3175b56f4c91fd77545b18957d317f71851b4fe9d2cd75f1e3159eb9335759c75d0bf431c5a5f65536f5d1cddb5127975be3d1076df7495b9c6955579d3db38d54bb67a5385db4dd5383f65dbd1d4d6517d5ab116753d5f95dd3bd25f1d9703f2d751e63d1bfd505d231cff3694d515729d76d95961b3bdb59bd137f4e31d571bb4d75fd11677a9dc4b7d95350cf2f1b75719c49e4d39b05713df5d5e5e535f91d97614b5a558cb74d45b937a71f5379f70534d79b9d956b435b2d2752e374d5c5fd569974d9096f374f73915b979745ccf37365bd0dcc331f315bd935d5299d52d95573ef731d8de5b7453795f32a5fd50f5f1971b555b17a4f14fd8b41d371b6919bf5522d799d4919f6472dd715c71579ea934d2d7453bad57f21d63d573779459af5715b43f59fd3047b7525f31b665dcf3999d9f19725e773134ed14d4793b525f3c797b64dd67b59fd370d51d5dd6f99615d95f9a9f653a4955bd75e4fa5936f1d9dd957d33165b97d6071852d9d5d52d7415957bda41f79c1b1cfb5f15bb5d53186f7db3553c94f5b4d27b877589d1517f253bc594b61d6cdf519e715d66f29533d47d38b579f55e35c6974b74f19d3d917375d4f9345e1bdd1b5de336553191dbfe95c51e735d74d59df6353f33f849579eb59457d174b37b455c1d3d785710b579b2f6516dd32df894d7eb91571ede3d25f275bc1fdd5c32d5719adff6b42dd7d319c6f1db78f11da51759b09d536d527f1753794e99c57533f974de0578f65d34fbdb5712f5a9b94971f55bb6d21fb5d5d97315ad3f92d15bd67d70fb3d64bb4d549857eb535b1dd79b74d675bd131f4c523ff99771b594d9bc73f34cbd49723a5d25965572bd556adb9b747719f6d0d775dc7d15977b37f3d7359309dcdfb535b3d538d47f4e56599f917de1b64fb5be5f50d76b3556f9a67ba95996dd7158cfb5b79589de5176975bce1b5d37d551f8b42f1473598dbb7d75129d77dbc1de9c7129733d14d79b7294c5ff175fb49fe1d9db5327591d75da7d25f4db309ff957da55d4b1fd66953d3f367d3cd74bb95e199c174b73f35d3952695697b197d655f7f999547e0f79ba55339fcd3d533b65954df4d0bf67526bd3947d7cd3dd1d135d43b877f5b15f95b69132db59ec57597e16d7a59ae731d4196df3b314dddbf6d66f771f591bb4457fd23d0ef3cd58b355273e59f5d65b90d7d9b5317b55328db1d75b729f3d9476b56cd1597a14fd3f1f733596d7f0771fd4db59659b753570db3cde2d5ddad9257b0fd69255f7b5493c95193c7651b6b5fbf0d0ddb57a753edcd378df1d541bbb74f5f5319479d6f6730dd3d5bc3d1de593073dd45fb3def954f69d96b349795e1d67b3c551b5f52e5279fd53196bde4fb5595bbdd74f71d373ecb5e9569a1779d85730b65d35da71d7d37d7831cd7d97f995d57b32521b4517b9d4ddddb1335f5cbe51c6f357b4935d67f24dfb9d797596699f569714d36d7391bfed5ad7b0fe51f15e3b35375d4b9add3398d95ed72774f65bb4598b56f79f359fe1b596bd5d5a3974d95b6c701db5d6f3339749b9d359b7371fd4945f6dfd4b17be317cd3d5747799f61a7573ba5ff6d43f57d3598cb7d97455bdad1e5b3ad6dd21d33d1d3bb9d09fe5753e5b34f6ad14f77b37f14b5ddf9725d463f29d1f245b99bdd17b76559d75d25d51bff5b87a1dcc931fd692d52d7769b5d75998f27bb5737dd536b57799d33c96dbf65ed135bd5d71badd373a5759d7f178df99d7137b73d0ff3d557f5cb6d195d655f41d595cb377b7d8593ed45f1e7f3d34fdd9f3d21f3552fb55dd71b55a9b35731b72be5df33dfd359f1d1ad25d7eb31977d795b1f05335fcf9d7527d9597dd7f523d7d9bdb34fc7770d6599e9f5b7c915739177d969e3b59d77d35b13d7e5bd57196db7b9dd9d5727d15bf5972f95f3d1f51b2f451b4579b1cf3d97b93f53798fd56b7335cdf5176f31f7696fd7798f3b9b71d3c5657f591dff5545d377b715c96f93a575fd7bb9d5eb1d5f1db5b76967138dbf17c353bd5b37f39df5f71d43bd5d7933e935d7c5addbf365db494753372dd5c5b19f297ddf718db74d7bd13f679b475dbd51abdf59e5770f59d3cf35177d3797a9d1dbdbe55919e57797259d5fbfd55b0f5395e5d56debb16f275bf979d7e53dd79d15376bf39b4d21794f55bf59a7d755aff18b6f17cdb3db5375d71d0d7f315db9eb75139df5dbf1ddb76d71d35b8fd34f49937de1955bb597733df35bb73df9559fd533b34d719dad4dfb953791d96779ed6d57cb33d547a1f71fe77729e591753d1bdd37f75169df5ff5316dd5bf9573936b7997af275f7da5d9db6b552f3d337795dfe53d533bcf9b5b47bd5de1d9fd17b74b1dfb55e5571ddf9bafe5d17b7fbd393753bb1ff749f3bdcdb53bc759d571e3db5b0d9f1f65fdcfa31dcb55f77bd3f3f57d11e95d938fe5ff5335f7ad87d759b7bb4df9534d2f7771d3d7672dffb925dbabf797df35bbc9ddbf2799f37f65f51f471bf5e9ddc13b951fdd735fafd3dde9f1fd65b3e3b79f79615f99177f8d5db7f5a3576f3ddf3371ff53b5bd1b6557cd2b9d69f7b5f9ffd3154dbbed6bfb0f779b51fbd5d96f7739b53769c5d767eb797dd597ab25dbd93d53fb475ffd37b5c7b1bf3d1fdbf34d976ff51d9dad57e733f7cd317bfb8593cddbb7677b9d4b1dbf5d2bf3d13795cdff7375e19f55f9df2bddd39f05f97d65f78d77df7f51bd63a97f5d2d9bb94bb1e7af1b5d75f7ad93ff5b777dc9c7332f3dd1e375f7eb655b5da7f9df67975fbf7741bddf456d57fbc7975bcfd95d3773eb979fcdd5ff59f53bfd7d336d65bddb3fdddb2f53d1e7d749f535dfaf7b4d9f9577e5f3df1dfb5965d9e56f376f1fb7f5c7d775af9169f5df47a5b9d3f5ddcdaf57793fb9cff713dd6ddbed77b55765db7b6773eb5fb5cd35bd69d7977f0dd77b6dd96fcd1fd73df3e1fffd6917f35595935fef356def9b437d9fd1bd73dfa777f95fb9eda75bcf5d976bcfdf57e5397d6fd3d5af9d7f3db76fad77d58db96b67fbef351ffb35dde33f575bd57bcbc7fbc5ad9d7b779f670fdbd3a775d9cf97cf75f96bb59f6d4d73f5d5b3cbe719ffa57bcf17f57b3f73599d377d7f95f5fd99db17df7b3dd3f5b73dd9573bd7f59b573db5fd5dd37397b9597f53df379f5bb5b77bbdd35dbdb37d77d7df75fffffffffe
    0x1ae09d1a0d201d33591d7fdf5ee488b87271aaaf4f7808415356a29f074e7de3a31d9921541e39f80480dfe767a9a3bb60001e2975d367e48fa9e462d7d16058b9e3f7fde84054ef1d403a8298242af24fd29858739aae39d4501c8b062876e8a1ed37daa000
    (by decide +kernel)
  have h7 := advance h6 4000 1600 38796
    0x1000020000400008000100002000040000800010100200014000081001000120000410008001100002100040010800011000200104000090001001020000500008010100003000040100800010000201004000180001010020001400008100100012000041000800110000210004001080001100020010400009000100102000050000801010000300004010080001000020100400018000101002000140000810010001200004100080011000021000400108000110002001040000900010010200005000080101000030000401008000100002010040001800010100200014000081001000120000410008001100002100040010800011000200104000090001001020000500008010100003000040100800010000201004000180001010020001400008100100012040041020800110000218044005180003500021010404809010500142200150100c0109100034400403008005100012810040401900210500301014084081051000160000510008409101016114052110811051010b0011440109121101512001158005805011002341015111090d0111142110471101810114118311014150093101001524011d1110c50111431314014011198541114131012500419001114902110451050b111101017111850100c51115310301534101184115850135021564018901108d13015171026904111105a509041115a542531103491550599d0301411061219545158011388153051149161f4101124130d10d05c19104315133100145094d1185450133114513419091d1051659355121094059351169051605119143519143040355a509554111493501455107c139101106c10147905925514115b20954455185331d04135101c9513c151525063104954951d0c11503431510611199194541192011452114db141141038351c41519459305256151351009cc01191503416753010d104510c17105545124a70111154b111949154e1101135525910514119161904112112d55025905034901710d0595439514512053118541495c915131126554170109815554111b37104105094931944125531505f1c1019501070b517005494113191421450512d1a1115155832114c5512d110905532d11444315d309159413c5814167185525015139804d1811d1251701421141d1d149158113256055347109d51051018f651155510c83d105017120178d05944910496361125114390915d1456591573542850211599715494d130931154130b1114d4015a5815107120b55434559824904513d05a53104d1513119c3140549119b51055741251a950591c515303966411145814d31115507224315914189d51194131161544169114995006119075365910516910f0580517099611543593425c5011389055b41139541641f1935110140b1c915505595833501125106d1094d1415391163355409358151d5c343d01141658f4315015529105d0401d913116523174155908940c1511533112417019108595057490572150c55512191e105055133847114111f1d4349111b4565104b748105c500d1a5110f47501d7191491197110c373105914986519925034514c349395651452b2911944525b95115c65320c351051d091715c12543453991e115931136815d61100da5034f51a05315135d8511194197512550713cd1410986f914154917924171155311994d045b1125214960510d358cc115974103521145c3090d11d1313549758129d00355a5131904514729814714953965161194c16955104b2503c111d94169931125051d2299d121104916a35141465d04b10905f101670951b594111c031955c14929538565127190856105931b34054f01105d315957158221249355d591895413112702455195191d4b51053349273401a5d15115c2512153110f230d141161691e49549505318353641159a5198121c54b31906505479905115906916d75005b7081c521331d940359c19651311b4115d7010d33512551290795093584413393034552510ca95d151015250b455185c9d0175917130b4451cd21914914e131359271c415591513c5214353199259048735850d5960910175604b11c1410d9a1115130963d1452511dd3d9411124359753149451711a1b84514d5038502156403491150997d0161118265205791459149149757215543149f49115251a5330d4550817191417790117e431d0585591b3141354345b0955141d719846119295043251d7d15844d41835515112f4493d13508d135d12925061d1455c9215a0527154355a149145351e5e31945154db310591583454953517c950927103161c54191d40914535315274d4019096589553485752152d50415891395c161134d15d72145ab51051119b4711561564b30d5450d03158691694595112d875531d04328575955094997134535104755818505d25d26711945166971094111b6cd0c1315c5c35d251791a5484158b56951327905470d03905571d1cb17d151244f51ad1d097451472183d5549105df833144115b6b510d352759158051a1537505774950d1c92d5d5137c7210506d914d95975129721394575d93345835135c14d4615ad3512431bc345511219e58509d53151e5714195841f18875507534d0e139161c56134955925ca9115254b355341359f45519c616093150d23dd2053d123954dd585690333557471095d9505b7815331d281444719bd115d411f3f2515475081493d961364516d03dc493911c57583051153d1c5b54907391571585930b5491767510587cd8150d167c35115c8752c531b150529709545719267949113498357845b1d655609a1155d11f1e91d135d0715d972910d6503d130e545655e19943b59053347215d495dd5014553712755090c958d398243519375a51a5545a159b5105d6545c313944d3613d9c5431d61d17165b941148793e9435104974d575471291b4539912544e71145f159b0d143252e49178d4915561d6e110d5195c525515177c071c08f5915154f05330525d04bd19139151231bc414d69168935416591965508b751558b0b06155123785915c58d31c25525339d5718017789435d951d35c3116565695411c9ad065510936361d3558d015925f07531156b5586415303d79511d944db4125055130dd050d169b14f54903d3056593695191514e731d25630d891559f11a4135e7055d9659c5952907569321d1c515d42b340351450b6d2511576581d71481d1615331c6170959184d25534d15b001ccc351b5b11977570923d54d1e91510d52f514754d619519751953f5d443311f1b15914d7193ed6150d15c93250716516551c985154d31375335960d845f11c793494471913d5241749579191e5d07d31f171143699541559d3121d3516d751d9513c5251a4792954d45b31914115d2574b127154991d1f101571525571948dd4525187b34d51111b65df4516b4592456999555393412d1315ad55c912750937504951974da7531154b1cb45d055a1595d159e191453734d134d1495a165956135d3313d5617049f49111c45e5334731f04550939985155d6251416514c95cd14139f255251909c79313b5535171d00b4c573d153179291755259b715195478512d1247b095116c935154d179aa54113d167f10d64511d21dd4315b50b17175185935d49522d75d1413d9055785331d5150996914731325714d34941df510735392551c5215dc9319551071b1555954b40998165b25574f1718556591d934d0156452b1143d5d5610db751b5d14974171b731045919b8d0d521364915d37199925555313956950d3594533ad0435417d9b4dd49751215a55a4555d1d30c131d36d5194215793111751db25514d2d5c5b119941651617c4118dc1915167117375d30d08175d153359475325b1105174b3811553196cf74903142d351fd111d74530335b45dd590499d721514137952d5592f11d130d5f120561934f55d119a4735185354bf0155d25164d12d1514993b50453793354d1619d4915924705575525b94945d12125bc5538d58505d719171149c712dd35314559b169341715e751195097cdb551633d971f015a77c4d50bc5951135d1637994695e1bd10d934d223315659fc1d49b5133769954352911554923fb47159481d2d7516513192c5bc53f145b30916d45b715c49d697193073d51d735da69051719b5536f4133c5b114cd7695114f125926559907fc0d35b15191fa1545531355f1c91d913967586914d54f39925595174f2191c1e99d4197b23130d35f05358d16194d7312d770d1a965937585b9d9655143a51759919641695b3d0d51494bb17525d65535f101d1de5b56334d151a9d2d1d6173950d245793655149a2559975194b1d936713331944931dc53075215b5b5dd6cd1813d1a5172dc5154961f94315911bad7651365d495b98c92753553390d764fb511f391b70d749319dc954f76185125d8c511f5d9385e55559b9d3750c377917955981978537374350bbc1455f19b55999651c6d7531cb57d3070a9355c595b92613552d71453e971995d255a57b4d617841fd9b4b1594f376573505978d1055d321127d949d6165d7d32c115d67d29561976f17bc515d5b1dc5334955f18da5b071b1f5593b571b145549cb96453351e17dd74166d3d1b5f90f4c354f31194571973d755af54491e94d94df2753c351d56b91d75925370d5c196de3955316b71529f2d18cdd497513f5331fd515942bdfd31b15d55b66792df51549f8954d0972d747335dc3914de5395935dda940775d3751cde513b52dd24970dd334d5a71a4556f61351d3dd14353977721d757cfb92d45db5d695a459c97d93d727177130dc7541f6391d3b5b4d5245319afb559521f7525da4f19b5c155db3956373971d4c53d1def95967d01fb57a55349e5b7053519db3ad54907561bdc91ed71730565b951559f459cd3b325536b43d54d7d546b15df3589567d65b3597d10d7b3db5155be8d15775d259f5d4213cd75b5c176d57963d219155d0b57b0c7a51747bd9711f8d371a7511d6cdb15a1366d319d43edd65514b1cb57d17d251f7977d46330d79dd575c96913572bdc51569f5b05db5524f519c55eadf5d35919f6ad0653b15d9349ec5177777447b2955971575b8f13cd731cd761f14d35f45d295bd1e51f2b5713c56592ef51952d55f3130cb55de15f1d251f6999f4416b731d1d912d45f5c5379a5374d7b31d56ddb49979651a5d657147f1958184d71be7d1ed49154d3f135513b7654d76d9c499dd47b3553153c91db52933df790577cfc4f30ff1dd53349f593dda574715597d90e56db3f5119c616ad315755799e5d365a1755b15f54795525db4171967f9252d91d533d4b92cd75d55fb49771f8f651b4150ddc967723525750d79d6cf711b41979e05e4f3594db14b56319db5d445f3b539955ed945d36f7d10957d9b6b5d945b20d33f95975bd015f5219b45bd97456fd75705f99de77345273d4951d65955d79527316d67d19da558d338d755b15e193e134b4957eda39d595595671473576d794d541f5d3190f3b597650573b9f4d74b47161def554939ddc93c735137333dc2d955e5b34715df116bf3515435ab7d146d3d9b4d71de0b47d351859d597173877d564d1295fd23d21d0731e943d94d6517d335fd8b04d77b95155945fb07715661d8b529ad53352dd7596b965db7d14735b645185b1955f709f711f56558e9d5f70973d353651b0dc5959f61b1511f9571e65f710597dd58714d2d1a4775d761f1dfd1c4b93971f04f23d55b179e419957dd27d50d7e95d52f787937d547657719dcbb49c17225351bc7dd9575055359ad511bec15edb1346135d7ad49d75956931b5597d5637943319c1d74fbd5955bcf64913567954977d57b2d5b198d37cd771347b9135dd79651c0f7553db51b645d65739f4930b5d11d5277255159c1db8f251153b1d765e0d79d5d196d4bb35569b14f54f72925fe51e55349d7f49d3513693dd68f1e53176591e9e65d15a5d351189d4b37535f25ff0f41b0d571d96d5596d13ed7d51717295513cda1574718bd39d5f759a437596b5655a7d5db99d44d277335853f0d5c93477d11db34d56549de79b7514b6f1307a197c571950d8e535b67717955954d353ec1579f55e1529774d79975d8f529d9c935f62b10577187d70d7515276f914b3edf157dd215b5b55df198d5e533459795c96df73b07131d6271cf255459fc957133db554c71eb4f9395659b7571f46924df197d174f713bc5255869d19d6b257217365389e5944d3b554f5d96fd225351e5b11dee3d15a5dc5350d70d1dd2d95d137dd3322d6dd54715b6d5b1d713a5374958bf45731e5d3697054bf3d905599967d2a57117d9779d6105f31f0dd95bd09157e5177374d541995e5d96d37b419645a5b16955ff135cd3f93d5dcd47d7bd3313cd11d79f255619c6bd4975511f2d794117f55954d37dc5331d4b1bc567d3591d95f5b553f12d350d55d04fb1d76f93944364db959dd35962511f259cef14b5532fdbd5449f097397f52535713dde0d89575b1573c9d5574569b9517b956d87d61126d14d59358f355f4171be7d515bd9e5912fc711df31d2475697a9d1f65dad933d6f32456f91d1b59d7dac7353555d4b7b9f653713e514b7e341df1934f33f61d855a71d5b3d954129d755f753bb64d19d6fb075f4dfa957571bd43dcd45332db5915b53d7636e7351af55c9e0d56fb956d9179f351ddad774b34d47b815697b653194dd1f53f70fb34d775507ed9b4b94f55931733b4c15c9d712d5699bc715f43568db59671b797c57a7a595eb9595cb45737f871b69ed958d351b5d79dcc19a775d17f35d53b3cd291d4df6b701b552d3ad7339751e3d35d9c35d9607c45f3175b56f4c91fd77545b18957d317f71851b4fe9d2cd75f1e3159eb9335759c75d0bf431c5a5f65536f5d1cddb5127975be3d1076df7495b9c6955579d3db38d54bb67a5385db4dd5383f65dbd1d4d6517d5ab116753d5f95dd3bd25f1d9703f2d751e63d1bfd505d231cff3694d515729d76d95961b3bdb59bd137f4e31d571bb4d75fd11677a9dc4b7d95350cf2f1b75719c49e4d39b05713df5d5e5e535f91d97614b5a558cb74d45b937a71f5379f70534d79b9d956b435b2d2752e374d5c5fd569974d9096f374f73915b979745ccf37365bd0dcc331f315bd935d5299d52d95573ef731d8de5b7453795f32a5fd50f5f1971b555b17a4f14fd8b41d371b6919bf5522d799d4919f6472dd715c71579ea934d2d7453bad57f21d63d573779459af5715b43f59fd3047b7525f31b665dcf3999d9f19725e773134ed14d4793b525f3c797b64dd67b59fd370d51d5dd6f99615d95f9a9f653a4955bd75e4fa5936f1d9dd957d33165b97d6071852d9d5d52d7415957bda41f79c1b1cfb5f15bb5d73186f7db3553c94f5b4d27b877789d1d17f253bcd94b61d6cdf51be715d66f29533d47d38b579f55e35c6974b74f19d3d937375d4f9345e1bdd3b5de3b6553191dbfe97c51ef35d74d59df6373f33f849779ebd9c57d174b37b655c1d3d7a5710b579b2f659edd32df894d7eb915f1ede3d25f275bc1fdd5c32d5719adff6b42dd7d319c6f1db78f19da51759b09d536d527f1753794e99c5753bf974de0578f65d34fbdb5712f5a9b94971f55bb6d21fb5d5d97315ad3f92d15bd67d78fb3d64bb4d549857eb535b1dd79b74d675bd131f4c523ff99773b594d9bc73f34cbd49723a5d25965572bd756adb9b747719f6d0d775dc7d15977b37f3d7359309dcdfb535bbd538d47f4e56599fb17de1b64fb5be5f50d76b3556f9a67ba95b96dd7158cfb5b79589de5176975bce1b5d37d551f8b42f1473598dbb7d75129d77dbc3de9c7129733d14d79b7294c5ff175fb49fe1d9db5327591d75dafd25f4db309ff957da55d4b1fd66953d3f3e7d3cd74bb95e199c374b73f35d3952695697b197d655f7f999567e0f79ba55339fcd3d533b65954df4d0bf67526bd3947d7cd3dd9d135d43b877f5b15f95b69132db59ec57597e16d7a59ae731d4396df3b314dddbf6d6ef771f591bb4457fd23d0ef3cd58b355273e59f5d65b90d7d9b5317b55328db1d75b729f3d9476b56cd1597a14fd3f1f733596d7f8771fd4db59659b753570db3cde2d5ddad9a57b0fd69255f7b54b3c95193c7651b6b5fbf0d0ddb57a753edcf378df1d541bbb74f5f5319479d6f6730dd3d5bc3d1de593073ddc5fb3def954f69d96b349795e1d67b3c551b5f52e5279fd53196bde4fb5595bbdd74f79d373ecb5e9569a1779d85730b65d35da71d7d37d7831cd7d97fb95d57b32521b4517b9d4ddddb1335f5cbe71c6f357b4935d67f2cdfb9d797596699f569714d36d7391bfed5ad7b0fe51f15e3b35375d4b9add3398d95ed72774f65bb4598b56f79f359fe1b596bd5d5a3974d95b6c701db5d6f3339749b9d359b7371fd4945f6dfd4b17be317cd3d5747799f61a7573ba5ff6d43f57d3598cb7d97455bdad1e5b3ad6dd21d33d1d3bb9d09fe5753e5b34f6ad14f77b37f15b5ddf9735d473f29d1f345b99bdd17b76559d75d25d51bff5b87a1ddc931fd692d53d7779b5d75998f27bb5737dd536b57799d33c96dbf65ed135bd5d71badd373a5759d7f178df99d7137b73d0ff3d557f5cb6d195d655f41d595cb377b7d8593ed45f1e7f3d34fdd9f3d21f3552fb55dd71b55a9b35731b72be5df33dfd359f1d1ad25d7eb31977d795b1f05335fcf9d7527d9597dd7f523d7d9bdb34fc7770d6599e9f5b7c915739177d969e3b59d77d35b13d7e5bd57196db7b9dd9d5727d15bf5972f95f3d1f51b2f451b4579b1cf3d97b93f53798fd56b7335cdf5176f31f7696fd7798f3b9b71d3c5657f591dff5545d377b715c96f93a575fd7bb9d5eb1d5f1db5b76967138dbf17c353bd5b37f39df5f71d43bd5d7933e935d7c5addbf365db494753372dd5c5b19f297ddf718db74d7bd13f679b475dbd51abdf59e5770f59dbcf35177d7797a9d1dbdbe55919f57797259ddfbfd55b0f5395e5d56debb16f275bf979d7ed3dd79d15776bf39b4f21794f55bf59a7d755aff18b6f17cdb3db5375d71d0d7f315db9eb7d139df5dbf1ddb76d73d35b8fd35f49937de1955bb597773df35bb73df9559fd533b34d719dad4dfb957791d9677bed6d57cb33d547a1f79fef7729e591773d1bfd37f7d16bdf5ff5316dd5bf957bd36b7997af275f7da5d9db6b552fbd337795dfe53d533bef9b5b47bd5de1d9fd1fb74b1dfb55e5571ddf9bafe5d17b7fbd3937d3bb1ff74df3bdcdb53bc759d571e3db5b0d9f1f65fdcfe31dcb55f77bd3f3f57d11e95d938fe5ff5335f7ad87d779b7bb4df9534d2f7779d3d7672dffb925dbabf797df35bbc9ddbf2799f37f65f51f471bf5e9ddc13b951fdd735fafd3dde9f1fd65b3e3b79f79615f99177f8d5db7f5a3576f3ddf3371ff53b5bd1b6557cd2b9d69f7b5f9ffd3154dbbed6bfb0f779b51fbd5d96f7739b53769c5d767eb797dd597ab25dbd93d53fb475ffd37b5c7b1bf3d1fdbf34d976ff51d9dad57e733f7cd317bfb8593cddbb7677b9d4b1dbf5d2bf3d13795cdff7375e19f55f9df2bddd39f05f97d65f78d77df7f51bd63a97f5d2d9bf94fb1e7af1b5d75f7ed97ff5b777dc9c7336f3dd1e375f7eb655b5da7f9df67975fbf7741bddf456d57fbc7975bcfd95d3773eb979fcdd5ff59f53bfd7d336d65bddb3fdddb2f53d1e7d749f535dfaf7b4d9f9577e5f3df1dfb5965d9e56f376f1fb7f5c7d775af9169f5df47a5b9d3f5ddcdaf57793fb9cff713dd6ddbed77b55765db7b6773eb5fb5cd35bd69d7977f0dd77b6dd96fcd1fd73df3e1fffd6917f35595935fef356def9b437d9ff1bd73dfa777f95fb9eda75bcf5d976bcfdf57e5397d6fd3d5af9d7f3db76fad77d58db96b67fbef351ffb35dde33f575bd57bcbc7fbc5ad9d7b779f670fdbd3a775d9cf97cf75f96bb59f6d4d73f5d5b3cbe719ffa57bcf17f57b3f73599d377d7f95f5fd99db17df7b3dd3f5b73dd9573bd7f59b573db5fd5dd37397b9597f53df379f5bb5b77bbdd35dbdb37d77d7df75fffffffffe
    0x1e1072fd59ed627fef0f42da02922ba180633ed0cde4b04887d8d14c87c2fd5d660c9c0ab6fcce8077ef640c7226fb143288bcb9f336cc212f4607fcb71564beecf69d1acbce26ec871863e1e3ad596e86d3a499201d90ee1fc9d0c637f94c095113b7daa000
    (by decide +kernel)
  have h8 := advance h7 4000 1600 64011
    0x10000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000090001001020000500008010100003000040100800010000201004000180001010020001400008100100012000041000800110000210004001080001100020010400009000100102000050000801010000300004010080001000020100400018000101002000140000810010401200204100180411080031040400538000110002019441014950012110611405011881115501030211451108511181412151150425810110110349415104091403111521014411818101551003310140510c014911143d01154711d001310113c501515099016510413503050940d104114907150141055931914104611115a145851111151a4150454119121d0401310114c131d14115142300955105590905135525005710118d55101187014561101935014115a1510d15118553111253410154491c910111c17164351125900511895b111441450b1115154124918d0540d1315161271019540549419345013147158311840155a513094455097910413153210d1411058141175013651341118c4d1151592523450011d1219d4516151161c2594511091532c1150341d1103904c31505515928154505016b10854101921194530741914125195975000178015d3511c507131103d0415091090547112431410550499509511506453053114d81014491f531145114836911015305574905180501c5433511152401d195915952114565024d10115149b159140111a7145121134915c04109d35105352114970145885130151f05025d1409412113816515451191e104511127030944514d11114b552701051155a4915145125121c1451914091c137145474113910915814315815161581105310d319455011bc115174102875145111d24518101204974116195021144934901d3050d475331186100151995a54151534321d0511589050f80513411054f128911114537921945515985e141243513251c4590c5591112510543311910c54191e915053560835135154b141945019e4311710125d3158585d1651109370149550059291315153111269141c51151b4870105505b1d714d055229051d513195215403532581c5001999150245310765011c9944910917705565514b15810911e151c71301c417152983511451592d011144056db3144105c34351904714d159152b1161116121584d1415d10117512613014595c905995131702505231995415951930d5550431e8145251031ac454151914931154355134188595105911b2611153100c970911957407555a3590511c105ab41154651a01719054f091151c12d324114513141855505911d37121745014b191949150711a5114560d181a5105136854359111d54034903325505117d9581510443d16575011c130915cc61111f0105d21114b1434554d925894511007932115505038d089545139143744319710151843109551043e1435531120d0cc5110d81712211610506d910914511521b05354145994135195175240501c3dd15d1510713c14315491495290d3051344159a1101d55034391c24148111395832544155921905914412b191451251f81075101218345159491345b1547314950314d454b5110b54125931187051125d2c10951491d0661250371551549c49115150057301155050859d581517116252513c111d1c10f511965130912154971394115934581f05104f34505d311290d415314291447510d834135118335c141549971a1141524031f1110c501135b171415409179a551516531813581499413514d06110459450b911905257131c54120d55915315303d3450518411d870175025574118945108d93015171526b04111505a549041115a542731103591550dd9d03014112616195451588113c9153053149165f4101924131d50d07c1910431513b101155094d318545413311c513419091d305165d3551290940593511690516451191c3519143040355a50d554119493511455127c139501106c10147905927514115b2095c475195331d24135161c951bc951525063304954d51d0c9350353159061119b594541992011452116db149541038b51c4151945b305256151359009cd03191703496753012d104510c17125565164a70991154b31194b15ce1501135d25911d1411b16190411291ad55035905034901750d259d439594512073118541495c91513112655697010d83555c111b371041250949719441a5531505f1cb019505270b5970855941133914214d0512d1a1115155832114c7512d190905532d31644315d309159613c5814967185525015139804d1813d1251709421141f1d149158113256255347109d51051218f6511d5510c83d105017920178d25944910c96361125114390915d14565915735c2850213599715494d130931154130b1114d4215a5815907120b75434559824904533d05a53904d1513119c3148549119b51055749251a952591c515b03966431145814d31115537224315954189d7119413196154416911599580611d075365910d16910f65805170996115435d3425cd011389255b41139541741f1935150940b1c935505595c33501125106d1094d141539116335d409758351d5d34bd01145658f4315815529125d0401d913116523174155908940c351157319241711b1085954d7490573150c55596191e125155133847514131f1d4349111b4565104b748105c506d1a5510f47541d71d1491197150c3f3145914b86519925c34554c7693956514d2b2d11964565b95195c65320e351151d091715c12743453991e155d31136815d61580da5074f51a15315935dc511394197512d50753cd3410986f994154917b24571155b519d4d065b112561c960550d358cd1159f4507521345c3090d91d1717569759529d80355a5131d055147e9814714b53975561994c56957104b2503c511d941699311250d1d26d9d321154916a35141467d04b1094df105670b51b5d4119c075955e14939538d651671d2856105939b34454f21145d315957158227249355d5918954133127524559951d1d4b5105334da73441e5f15115c2592157110f270d1411e1695e4d749515718b5364115ba5598121c54b71906505579d0d115d46936d75005bf0c1c521371d940359c19655331b4155d7810d7351255139079d0935844333930745d2514ca97d1510152d4b455187c9d1175997134f4471cd71914914e53137d271c415d91553c5214357199a59448737850d5960d10175646b11d1410d9a1515130963d145a511dd3df411124759753549471715a1b8c554d503a50215644b4915549b7d01611182656057b14591491c9757215743159f49915251a5330d5550897195417790117e439d05c5593b3151354b45b4955341d71984e119695063251d7d1d844d41835515112fc493d13528d135d12925061d1655c9215a8527554375a159145b51e5e31b45154db390595583654953517c950d27123161c54191d44914735315274d401d096789553485f52152d5241599139dc165134f15d72145ab51451139b4711569564f30d7450d031586916945b5113d875d31d4432a57595509c997534535105755898505d25f26711945966971096111b6cd0c1315c5c35d251791a5484158b56951327905470d03905571d1cb17d151244f51ad1d097451472183d5549105df833144115b6b510d352759158051a1537505774950d1c92d5d5137c7210506d914d95975129721394575d93345835135c14d4615ad3512431bc345511219e58509d53151e5714195841f18875507534d0e139161c56134955925ca9115254b355341359f45519c616093150d23dd2053d123954dd585690333557471095d9505b7815331d281444719bd115d411f3f2515475081493d961364516d03dc493911c57583051153d1c5b54907391571585930b5491767510587cd8150d167c35115c8752c531b150529709545719267949113498357845b1d655609a1155d11f1e91d135d0715d972910d6503d130e545655e19943b59053347215d495dd5014553712755090c958d398243519375a51a5545a159b5105d6555c313944d3613d9c5531d61d17165b941149793e9535104974d575471291b4539912544f71145f159b0d143253e49179d4915561d6e110d5195c525515177d871c09f5915154f25331525d04bd191b9151231bc714d6b178935556d91965d48b751579b0b0635512378d915d58db1d25525339d571a017799475d955d3dd3136575695411e9ad965550976361d3758d115925f07739156b55d641531bd79511d944db41a5155134dd050d369b14f54903d30d6793695195514e731d25730d9915d9f13a4535f7457d9659c59529075e9321d3c515d42f3413515d1b6d2591576595f71491f1615331e6970959194d25534f15b201ccd351b5bb19f7571927d54d3eb1510d53f51475cd619519751953f7d44b311f1b1591cd7193ed7150d17cb3250796516559c985154d31375335960d945f1dc793494c75913d5261749579191e5d4fd31f17d143699741759d3321d351ed751d951bc5253a5792974d65b31914515d65f4b127154991d1f123579525571d48dd4d25187b35d51111be5df4516b459247e999555393412d9315ad55cd1275293f504951974daf533154f3cb45d255a1d95d159f199453734d134d34b5a1659d6135d3393d5617649f49135e45e533c731f0c550939d87155d6255416514c95cd94139f25d25390bc79353b55351f1d00b4d573d15b379291755259b717995478552d1247b295116d975154d979aa54513d967f10f64d11da5dd4b35bd0b7f175187935d69d22d75f1c13d98d5785331f5158997916731be5f14d34b41df53b735393571c529ddc9339551879b3555b74b409b816db25574f1f18d56791d935d215667ab1143d5d5692db751bdd14976171b739045d5bb8d0fda1364935d37199925557713d56970d3db4533ad843d417f9b4ddc9753235a5db4d55d1db0c131ff6d7196615793919751fb2d514d2d5e5b119b45e51617ec118dc9915167117375f30d68375d15bb5947532df110d376b3a11553196cffcb03143db59fd131d74539735b67ddd90499d721714b379d2d5596f11d938d5f162571936f55f11ba473518d354bf0555d2d164d12d3594993b58473793f5ed161bf491593e705d77d65b94945d12327bd55b8d58725d7991f114dc71add35b35559b169341f15e7d3595097cfb551633d971f03da77c4d50bc5953935d1637996695e3bd10dd34d22b315e59fd1d59b51b3769954352d1175492bfb47159489d2d7716513196e5bc53f945b3091ed45b717e49d697593073d59df35da79051759b5536f4173c5b114cd7695114f16592655b927fc0d35b15999fa1d55531355f3c91d937967586994d54f3d925595374f2191c5e99d499fb23170d35f0735ad16194d7312d770d1ad659375a5b9db655143a51f59b19e41695b3f0d51497bb17525d65535f781d1de7b56334d179a9d2d1d6173d50d245793755159a27599f5194b1d936793331945931dc5327d21db5f5dd6cd1a13d1a5172dc515ed61f94f55951badf651375f495b98cf2753553794d764fb511f391b70d74d319dc954f7698552dd8c511f5d9385e75559b9d7750cf779179559d1978537374350bfc1455f19b55999651c6d7533cb57d7070ad355cd95b96613552d71653e9719d5d255a5fb4d617945fd9b4b1596f3765735059f8d50d5d721127db49d6165d7d32c11dd67d29d61976f17bc515d5f1dc5334955f18db5b071b1f5593b575b345549cb96453351e97dd74166d3d5b5fb0f4c354f31194571973d755af54491e96d94df2753c351d56b91d75925370d5c1b6de3955316b71529f2d18cdd497513f5331fd515942bdfd31b15d55b66792df51749f8954d0972d747b35dc3914de5395935dda940775d3751cde513b52dd24970df334d5a71a4556f61b51d3dd14353977721d757cfb92d45db5d695a459c97d93d727177130dc7541f6391d3b5b4d5245319afb559521f7525da4f19b5c155db3956373971d4c53d1def95967d01fb57a55349e5b7053519db3ad54907561bdc91ed71730565b951559f459cd3b325536b43d54d7d546b15df3589567d65b3597d10d7b3db5155be8d15775d259f5d4213cd75b5c176d57963d219155d0b57b0c7a51747bd9711f8d371a7511d6cdb15a1366d319d43edd65514b1cb57d17d251f7977d46330d79dd575c96913572bdc51569f5b05db5524f519c55eadf5d35919f6ad0653b15d9349ec5177777447b2955971575b8f13cd731cd761f14d35f45d295bd1e51f2b5713c56592ef51952d55f3130cb55de15f1d251f6999f4416b731d1d912d45f5c5379a5374d7b31d56ddb49979651a5d657147f1958184d71be7d1ed49154d3f135513b7654d76d9c499dd47b3553153c91db52933df790577cfc4f30ff1dd53349f593dda574715597d90e56db3f5119c616ad315755799e5d365a1755b15f54795525db4171967f9252d91d533d4b92cd75d55fb49771f8f651b4150ddc967723525750d79d6cf711b41979e05e4f3594db14b56319db5d445f3b539955ed945d36f7d10957d9b6b5d945b20d33f95975bd015f5219b45bd97456fd75705f99de77345273d4951d65955d79527316d67d19da558d338d755b15e193e134b4957eda39d595595671473576d794d541f5d3190f3b597650573b9f4d74b47161def554939ddc93c735137333dc2d955e5b34715df116bf3515435ab7d146d3d9b4d71de0b47d351859d597173877d564d1295fd23d21d0731e943d94d6517d335fd8b04d77b95155945fb07715661d8b529ad53352dd7596b965db7d14735b645185b1955f709f711f56558e9d5f70973d353651b0dc5959f61b1511f9571e65f710597dd58714d2d1a4775d761f1dfd1c4b93971f04f23d55b179e419957dd27d50d7e95d52f787937d547657719dcbb49c17225351bc7dd9575055359ad511bec15edb1346135d7ad49d75956931b5597d5637943319c1d74fbd5955bcf64913567954977d57b2d5b198d37cd771347b9135dd79651c0f7553db51b645d65739f4930b5d11d5277255159c1db8f251153b1d765e0d79d5d196d4bb35569b14f54f72925fe51e55349d7f49d3513693dd68f1e53176591e9e65d15a5d351189d4b37535f25ff0f41b0d571d96d5596d13ed7d51717295513cda1574718bd39d5f759a437596b5655a7d5db99d44d277335853f0d5c93477d11db34d56549de79b7514b6f1307a197c571950d8e535b67717955954d353ec1579f55e1529774d79975d8f529d9c935f62b10577187d70d7515276f914b3edf157dd215b5b55df198d5e533459795c96df73b07131d6271cf255459fc957133db554c71eb4f9395659b7571f46924df197d174f713bc5255869d19d6b257217365389e5944d3b554f5d96fd225351e5b11dee3d15a5dc5350d70d1dd2d95d137dd3322d6dd54715b6d5b1d713a5374958bf45731e5d3697054bf3d905599967d2a57117d9779d6105f31f0dd95bd09157e5177374d541995e5d96d37b419645a5b16955ff135cd3f93d5dcd47d7bd3313cd11d79f255619c6bd4975511f2d796117f5d954d37dc53b1d4b3bc567d3591f95f5bd53f12d350dd5d04fb1d76f93946364db959dd35962591f25bcef14b5532fdbd54c9f097397f5a535733dde0d89577b1573c9d5574569b9517bb56d87d61126d14d5b358f355f41f1be7f595bd9e5912fc711df31d247569fa9d1f65dad933d6f32456f91d3b59d7dac7353555d4b7b9f653713e514b7e341df1934f33f61d8d5a71d5b3d954129d755f753bb64d19d6fb875f4dfa957571bd43dcd45332db5915b53d7636e7351af55c9e2d56fb956d9179f351ddad774b34d47b815697b653194dd1f53f78fb34d775507ed9b4b94f55931733b4c15c9d712d5699bc715f43568db59671b797c57a7a595eb9595cb45737f871b69ed958d351b5d79dcc19a775d17f35d53b3cd291d4df6b701b552d3ad7339771e3d35d9c35d9607cc5f3175b56f4c91fd77545b18957d317f71851b4fe9d2cd75f1e3159eb9335759c75d0bf431c5a5f65536f5f1cddb5127975be3d1876df7495b9c6955579d3db38d54bb67a5385db4dd5383f65dbd3d4d6517d5ab116753d5f95dd3bd25f1d9723f2d751e63d1bfd50dd231cff3694d515729d76d95961b3bdb59bd137f4e31d571bb4f75fd11677a9dc4b7d95350cf2f1b75719c69e4d39b05713df5d5e5e535f91d97614b5a558cb74d45b937a71f5379f70534d79b9db56b435b2d2752e374d5c5fd569974d9096f374f73915b979745ccf37365bd0dcc331f315bd935d5299d52d9d573ef731d8de5b7473795f32a5fd50f5f1971b555b17a4f14fdab41d371b6919bf552ad799d4919f6472dd715c71579ea934d2d7c53bad57f21d63d573779459af5715b43f59fd3047b7525f31b665dcf3999d9f19725ef73134ed14d6793bd25f3c797b64df67b59fd370d51d5dd6f996b5d97f9a9f653a4955bd75e4fa5936f3d9df957d33165b97d60718d2d9f5d52d7417957bda41f79c1b1cfb5f95bb5d73186f7db3573c94f5b4d27b877789d1d17f253bcd94b63d6cdf51be715d66f29533d47d38b579f55e35c6974b74f19d3d9b7375d4f9345e1bdd3b5de3b6553191dbfe97c51ef35d74d59df6373f33f849779ebd9c57d174b37b655c1d3d7a5710b579b2f659edd32df894d7eb915f1ede3d25f275bc1fdd5c32d5719adff6b42dd7d319c6f1db78f19da51759b09d536d527f1753794e99c5753bf974de0578f65d34fbdb5712f5a9b94971f55bb6d21fb5d5d97315ad3f92d15bd67d78fb3d64bb4d549857eb535b1dd79b74d675bd131f4c523ff99773b594d9bc73f34cbd49723a5d25965572bd756adb9b747719f6d0d775dc7d15977b37f3d7359309dcdfb535bbd538d47f4e56599fb17de1b64fb5be5f50d76b3556f9a67ba95b96dd7158cfb5b79589de5176975bce1b5d37d551f8b42f1473598dbb7d75129d77dbc3de9c7129733d14d79b7294c5ff175fb49fe1d9db5327591d75dafd25f4db309ff957da55d4b1fd66953d3f3e7d3cd74bb95e199c374b73f35d3952695697b197d655f7f999567e0f79ba55339fcd3d533b65954df4d0bf67526bd3947d7cd3dd9d135d43b877f5b15f95b69132db59ec57597e16d7a59ae731d4396df3b314dddbf6d6ef771f591bb4457fd23d0ef3cd58b355273e59f5d65b90d7d9b5317b55328db1d75b729f3d9476b56cd1597a14fd3f1f733596d7f8771fd4db59659b753570db3cde2d5ddad9a57b0fd69255f7b54b3c95193c7651b6b5fbf0d0ddb57a753edcf378df1d541bbb74f5f5319479d6f6730dd3d5bc3d1de593073ddc5fb3def954f69d96b349795e1d67b3c551b5f52e5279fd53196bde4fb5595bbdd74f79d373ecb5e9569a1779d85730b65d35da71d7d37d7831cd7d97fb95d57b32521b4517b9d4ddddb1335f5cbe71c6f357b4935d67f2cdfb9d797596699f569714d36d7391bfed5ad7b0fe51f15e3b35375d4b9add3398d95ed72774f65bb6598b56f79f359fe1b596bd5d5a3d74d95b6c701db5d6f3339749b9db59b7371fd4945f6dff4b17be317cd3d5747799f61a7577ba5ff6d43f57d3598db7d97455bdad1e5b3ad6dd31d33f1d3bb9d09ff5753e5bb4f6bd14f77b37f15b7ddf9735d573f29d1f3c5b99bdd17b76559d77d25d51bff5b87a1ddc931fd692d53d7779b5f75998f27bb5737dd53eb57799d37c96dbf65ed135bd5d71badd373ad759d7f17cdf99d7137b73d0ff3d557f5cb6d995d655f45d595cb377b7d8593ed45f1e7f3db4fdd9f3d61f3552fb75dd71b55b9b35731b7abe5df33dfd359f1d1ad25d7eb31977d795b1f05335fcfdd7527d95b7dd7f523d7d9bdb34fc7770d659de9f5b7c935739177d969e3b59d7fd35b13d7e5bd57196fb7b9dd9d5727d15bf5972f95f3d5f51b2f453b4579b1cf3d97b93f5b798fd56b7335cdf5176f31f7697fd7798f3b9b71d3c5657f591dff7545d377b715c96f93ad75fd7bb9d5eb1d5f1fb5b76967138dbf17c3d3bd5b37f79df5f71d63bd5d7933e935d7c5addbf365db494753372fd5c5b19f397ddf718db74d7bd13f679b475dbd51abdf59e5770f59dbcf35177d7797a9d1dbdbe55919f57797259ddfbfd55b0f5395e5d56debb16f275bf979d7ed3dd79d15776bf39b4f21794f55bf59a7d755aff18b6f17cdb3db5375d71d0d7f315db9eb7d139df5dbf1ddb76d73d35b8fd35f49937de1955bb597773df35bb73df9559fd533b34d719dad4dfb957791d9677bed6d57cb33f547a1f79fef7729e591773d1bfd37f7d16bdf5ff5316dd5bf957bd36b7997af275f7da5d9db6b552fbd337795dfe53d533bef9b5b47bd5de1d9fd1fb74b1dfb55e5571ddf9bafe5d17b7fbd3937d3bb1ff74df3bdcdb53bc759d571e3db5b0d9f1f65fdcfe31dcb55f77bd3f3f57d11e95d938fe5ff5335f7ad87d779b7bb4df9534d2f7779d3d7672dffb925dbabf797df35bbc9ddbf2799f37f65f51f471bf5e9ddc13b951fdd735fafd3dde9f1fd65b3e3b79f79615f99177f8d5db7f5a3576f3ddf3371ff53b5bd1b6557cd2b9d69f7b5f9ffd3154dbbed6bfb0f779b51fbd5d96f7739b53769c5d767eb797dd597ab25dbd93d53fb475ffd37b5c7b1bf3d1fdbf34d976ff51d9dad57e733f7cd317bfb8593cddbb7677b9d4b1dbf5d2bf3d13795cdff7375e19f55f9df2bddd39f05f97d65f78d77df7f51bd63a97f5d2d9bf94fb1e7af1b5d75f7ed97ff5b777dc9c7336f3dd1e375f7eb655b5da7f9df67975fbf7741bddf456d57fbc7975bcfd95d3773eb979fcdd5ff59f53bfd7d336d65bddb3fdddb2f53d1e7d749f535dfaf7b4d9f9577e5f3df1dfb5965d9e56f376f1fb7f5c7d775af9169f5df47a5b9d3f5ddcdaf57793fb9cff713dd6ddbed77b55765db7b6773eb5fb5cd35bd69d7977f0dd77b6dd96fcd1fd73df3e1fffd6917f35595935fef356def9b437d9ff1bd73dfa777f95fb9eda75bcf5d976bcfdf57e5397d6fd3d5af9d7f3db76fad77d58db96b67fbef351ffb35dde33f575bd57bcbc7fbc5ad9d7b779f670fdbd3a775d9cf97cf75f96bb59f6d4d73f5d5b3cbe719ffa57bcf17f57b3f73599d377d7f95f5fd99db17df7b3dd3f5b73dd9573bd7f59b573db5fd5dd37397b9597f53df379f5bb5b77bbdd35dbdb37d77d7df75fffffffffe
    0x23c827481dd7380d349ee29c4c365cc46b8e39c92bc6bf1e0d5fa62ec8202ced00a1b44d2070119b263016ffece41b8426d125aa263a9decde98492ab5ed92e862e35df20bc764f1b7df04dad93051a94ff20213645985d006cd1166ae07f568b913b7daa000
    (by decide +kernel)
  have h9 := advance h8 3236 1600 78988
    0x1000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000010100008010004001002000101000010800001400000300000110000081000040100020010010001008000104000012000001000000900000410000201000100100080010040001020000110000118000005000002100001014010901104500115300010500001185000140110131004115000119100144410102101501045101814110414105251100100501494111051144021114010155108101014d1050310011512505190415050190431050110102158411415011096100511100452c111115014103d1410114411497010041510531490510111109457114010412154581511011d10503411124611550198551190116452551431d00514081718415055493113100435011491d8d110511512350050541c915904113571145330900914505385934054581035934174145528119d14115912105071135c14950110f150447110b51211051a481154594d5211141174209590159151309163101458141b4d11525521104e549191141050f6111145100d31d1501132411c171184955016125825505119905d345071153711409041119956141651311a510551083414d50116c030513107915154915830110555325b141045d1121894134154d1502d145134503108d4581595501713031110505099191550152431553010d855194113965144121815d3110570d035105994143950135125534c1c1015019166141511249611d4115a505048351a5115104138d11444119132945503115854925901535014351c0491019558507116011452191c91415112b105564510917114145a341159001c4c3110523552051190d184910056121171104914111d1d3051155350a2111015975114d151385051053339141454119a495414134093543419102510c131915c1054e115121106554851911c05115330305164101d9411554192507150501c93011c147035150936d019511042b5965114591355b15524101c351ad51014691213584517891011d025f340151431a4d8511413185476451953571090791595518691547414132d104950d8513912107413159391c155505b369005505458343150153371059c509095950453113553514c148915187155166131b01414d11b149054211d431717193410549d5398551005379151741019fc111114b14e16105485125910d35100d5381c35512051e1311d58149651119656441941149b9545305030507d04919915155823520455505b199541143110b41341d01059b1124d15521308105574913816141135907111d04b1552d1053b40111618659d45141cd520121116315d50d1c911975055322116d1508511183d121511504a78105145163594955140914235135730144d1818191551617312543510c014911147d25174751d041b19113c501537099456510493503550942f104114907958145055931934104651915a945851311153a4150c5411d921d2501310314c935d1411d162310955125d909451355a5005710118f55105587034d61101935816115a1512d15918553191253410156491c990111d17164351125d00511895b111441470b111515412c918d1540d1315161671019d40549419347013147158319840155a513294455497910c13153210d161105854117581365134111ac4d11515925a3450111d1239d4516151169c2595511093532c1550341d1103904c31705515d28154d05017b108561019251945387419141251b5975040178095d3511c507331103d0415091090547112631410550499d09511506453053114d8101c491f531145314836d11015b05575905182501c5433511952401d1959359521545650a4d10115149b159144111a7945121134917c0410dd3510d352114970165885170151f85025d14094321138565154d1191f10451312703494451cd11114b552701051555a4995145125121e1451954091c93714547411391091581431d815171581125310d719455811bc115174302875545111d24519101206974116195029144934901d3050d475331186100151995a54151534321d0511589050f80513411054f128911114537921945515985e141243513251c4590c5591112510543311910c54191e915053560835135154b141945019e4311710125d3158585d1651109370149550059291315153111269141c51151b4870105505b1d714d055229051d513195215403532581c5001999150245310765011c9944910917705565514b15810911e151c71301c417152983511451592d011144056db3144105c34351904714d159152b1161116121584d1415d10117512613014595c905995131702505231995415951930d5550431e8145251031ac454151914931154355134188595105911b2611153100c970911957407555a3590511c105ab41154651a01719054f091151c12d324114513141855505911d37121745014b191949150711a5114560d181a5105136854359111d54034903325505117d9581510443d16575011c130915cc61111f0105d21114b1434554d925894511007932115505038d089545139143744319710151843109551043e1435531120d0cc5110d81712211610506d910914511521b05354145994135195175240501c3dd15d1510713c16315491495290d3251344159a1101d75034391c24148131395832d44155921905914c12b191651251f89075111218345159491345b1547314950314d655b5110b54525931187051925d2c12951491d8661250771551549c49115354057309155050a59d581597117252513c151d1c10f531965130d12154971394115934581f25114f34d05d711290d415394291447510d835935118335c141549971a1161564031f1110c521135f179415419379a551596531813581499497514d061104594d0bd11925257131c54124d75915315b03d3456518411d970175025574118945108db3015171d26b14131505a549041115a5427311c3591552dd9d03094512616195451588117c9353053149165f4521924131d50d07c3d10431593b1011750d4d318545413311c553499091d325165d35d1290943593511694516453191c3519147040355a50d5d41194935114551a7c139561106c10947905927514115b2195c475195331d24135161c951fc951525163304954d51d0c9350353159061119b595541992015452316db1495c103cb51e4151945bb05256153359109cd83195703696753012d104510c371255651e4a74991354b31194b15ce1503135d25919d1451b16190511299ad55035b05034901f50d659d639594512873158543495d9151b1126556b7011d835d5c151b3710412509c971d441a5531505f9cb059507270b5970855941133914314d0d12d5a1135155832194c7512d390915532d31644317d309159693c5c1496718552509513d844f1813d125970d421161f1d1491d8117256255357509d5105121af6511d5594c87d107017920578d25d44930c973611a5514390b55d14565915775c2a50217599f154d4d130d311541f0b1514d6215b5c15907160b7743455982cd04533d65a53904d9513559c3148549119b5145576d251a956d91c515b239674311c5854d31315537224f159541cbd7119413996154416915599588611d075765910d56910f65807170d9611d475d3427cd01138da55b4153b541741f1935550942b5c93550d595c33521125146d9094d141739516335d409758371d5d34fd81145658f43158155a9525d0425d913116d23174557908940c3d1157319245711b10c5954d74b0573150cd5596191e12515513bc47514173f1d4349d11b4565b04b74810dc506d3a7510f47549d71d9493197150c3f3165914b86519925c3c554c7693956514f2b2d11964565b95995c65330e351153d091715c1274345b991e155d31136835d61580da5074f59a15315935dc511394197516d50753cd3410987f994154b17b24575155b519d4d06db112561c960550d35ccd1159fc507521b45c3092f91d1717769759d29d80355b5931f057147f9814734b539f5561995c56957124b2503c519db4169d311251f1d26d9f3211549d6a35165c67d04b1094df10f670b59b5d411dc0f5957e15939538d6596f1d2c56505939b34454f21145d33595f15866724935fd5938954133127f24559955d1d4b7185334da73441edf35115c25d2157110f271d1413e1e95e6d74951571ab5364915ba5598921c54b71906507579d0d195d4693fd75025ff0c1c521771d9583d9c19e55331b4177d7830d7751355139079d0935844333b32745d2514ca97d9d90152d4b455187c9f1175d97134fcc71cd75914914e53137d371c415d915d3c561c3571b9a5b449737a50dd960d90575647b31d1412d9a15155b0963d1c5a511df3df41112475975b54967171da1b8e554d50ba522156c4b4915569bfd036111827560d7b1c5914d1c9757297743159f49915279a5330d5550897397417791117e439f05c55d3f3151354b45b5955341df19a4e159695063251dfd1d864d41835517152fc497f13528d935d1293d061d1675c9215acd275553f5a159955b51e5e31b45354db391595d836d4953517c952d27123161d54991d4c914735715274f601d09678955348df52152d524159b339dc175534f15d7a945af51451139b6731569564f38d74d0dc31596936945b5113d875db1d443ae57595529c997534535125f5589854dd25f26f1194596697109e171b6cd0c9315e5c35d251793a548415cb769513a7b05471d13905571d1cb17d551244ff1ad1d0974514f2b83d554d505df833944115b7b510db5a759158051a17375a5774951d1c92d5f5977c7250706d91cdb5975129721396575d93365835135c14d661dad3512431bc34f551219f58d09d5b351e57541b5843f18c7550753cd0e139161c56136975925de9915354bb55341359f4551bc616093550db3dda053d163954df797690333557471895d9505b7915331d2a1455719fd195d419f7f25154750914b3d961364d16d03dc493911f57593053153d1cdf54907799571da5930b559177751a597cd8550d967f35915d9752c731b151769709545f392679591134993d7845b1d655609a9155d11f1e91d1b7d0715d972930f6593d130f54565de1b943f59053367215d495dd5114d53792755090cd78d3992d3519375a51a5547b159b5345d6555cb33944d3613d9c5731d63d17165b941949793e9535504974d77d475291b4539992564f75145f17bb0d14b753e49179d4915571d6e112f5195c525d1517fd871c0df5935174f25331525d04bd191b9151231bc734d6b178935556d91965d48b751579b0b2635512378d915d58db1d25525339d571a017799475d955d3dd3136575695411e9ad965550976361d37d8d115925f07739176b55d641531bd79591d944db41a5155134dd050d369b14f54903d30d6793695197514e731d25730d9995d9f13a4535f7457d9659c59529075e9b21d3c515d42f3413515d1b6d2591576595f71491f1615331e6970959194d25534f15b201ccd351b5bb19f7571927d54d3eb1510d53f51475cd619519751953f7d44b311f1b1591cd7193ed7150d17cb3250796516559c985154d31375335960d945f1dc793494c75913d5261749579191e5d4fd31f17d143699741759d3329d351ef751d959bc5253a57929f4d65b3191451dd65f4b127154991d1f3235795a5571d68dd4d2d187b37d51111be5df4716b459a47e99b555393c12d9335ad55cd12752b3f5049d1974daf53315cf3cb47d255a1d95d15bf19945b734d134d34b5a1659d6135d3393d5617649f49935e45e533c739f0c552939d87955d627541651cc95cdb4139f2dd25392bc7935bb55353f1d00bcd573d35b379291755279b717995478572d1247b295116d97515cd979aa54513d967f10f64d11da5dd4b35bd0b7f175187935d69d22d75f1c13d98d5785331f5158997916731be5f14d34b41df53b735393571c529ddc9339551879b3555b74b409b816db25574f1f18d56791d935d215667ab1143d5d5692db751bdd14976171b739045d5bb8d0fda1364935d37199925557713d56970d3db4533ad843d417f9b4ddc9753235a5db4d55d1db0c131ff6d7196615793919751fb2d514d2d5e5b119b45e51617ec118dc9915167117375f30d68375d15bb5947532df110d376b3a11553196cffcb03143db59fd131d74539735b67ddd90499d721714b379d2d5596f11d938d5f162571936f55f11ba473518d354bf0555d2d164d12d3594993b58473793f5ed161bf491593e705d77d65b94945d12327bd55b8d58725d7991f114dc71add35b35559b169341f15e7d3595097cfb551633d971f03da77c4d50bc5953935d1637996695e3bd10dd34d22b315e59fd1d59b51b3769954352d1175492bfb47159489d2d7716513196e5bc53f945b3091ed45b717e49d697593073d59df35da79051759b5536f4173c5b114cd7695114f16592655b927fc0d35b15999fa1d55531355f3c91d937967586994d54f3d925595374f2191c5e99d499fb23170d35f0735ad16194d7312d770d1ad659375a5b9db655143a51f59b19e41695b3f0d51497bb17525d65535f781d1de7b56334d179a9d2d1d6173d50d245793755159a27599f5194b1d936793331945931dc5327d21db5f5dd6cd1a53d1a5172dc515ed61f94f55951badf651375f495b98cf2753553794d764fb511f391b70d74d319dc954f7698552dd8c511f5d9385e75559b9d7750cf779179559d1978537374350bfc1455f19b55999651c6d7533cb57d7070ad355cd95b96613552d71653e9719d5d255a5fb4d617945fd9b4b1596f3765735059f8d50d5d721127db49d6165d7d32c11dd67d29d61976f17bc515d5f1dc5334955f18db5b071b1f5593b575b345549cb96453351e97dd74166d3d5b5fb0f4c354f31194571973d755af54491e96d94df2753c351d56b91d75925370d5c1b6de3955316b71529f2d18cdd497513f5331fd515942bdfd31b15d55b66792df51749f8954d0972d747b35dc3914de5395935dda940775d3751cde513b52dd24970df334d5a71a4556f61b51d3dd14353977721d757cfb92d45db5d695a459c97d93d727177130dc7541f6391d3b5b4d5245319afb559521f7525da4f19b5c155db3956373971d4c53d1def95967d01fb57a55349e5b7053519db3ad54907561bdc91ed71730565b951559f459cd3b325536b43d54d7d546b15df3589567d65b3597d10d7b3db5155be8d15775d259f5d4213cd75b5c176d57963d219155d0b57b0c7a51747bd9711f8d371a7511d6cdb15a1366d319d43edd65514b1cb57d17d251f7977d46330d79dd575c96913572bdc51569f5b05db5524f519c55eadf5d35919f6ad0653b15d9349ec5177777447b2955971575b8f13cd731cd761f14d35f45d295bd1e51f2b5713c56592ef51952d55f3130cb55de15f1d251f6999f4416b731d1d912d45f5c5379a5374d7b31d56ddb49979651a5d657147f1958184d71be7d1ed49154d3f135513b7654d76d9c499dd47b3553153c91db52933df790577cfc4f30ff1dd53349f593dda574715597d90e56db3f5119c616ad315755799e5d365a1755b15f54795525db4171967f9252d91d533d4b92cd75d55fb49771f8f651b4150ddc967723525750d79d6cf711b41979e05e4f3594db14b56319db5d445f3b539955ed945d36f7d10957d9b6b5d945b20d33f95975bd015f5219b45bd97456fd75705f99de77345273d4951d65955d79527316d67d19da558d338d755b15e193e134b4957eda39d595595671473576d794d541f5d3190f3b597650573b9f4d74b47161def554939ddc93c735137333dc2d955e5b34715df116bf3515435ab7d146d3d9b4d71de0b47d351859d597173877d564d1295fd23d21d0731e943d94d6517d335fd8b04d77b95155945fb07715661d8b529ad53352dd7596b965db7d14735b645185b1955f709f711f56558e9d5f70973d353651b0dc5959f61b1531f9571e65f710597dd58714d2d1a4775d761f1dfd1c4b93971f0cf23d55b179e419957dd27d50d7e95d52f787937d547657719dcbb49c17225351bc7dd9575055359ad511bee15edb1346135d7ad49d75956931b5597d5637943319c1d74fbd5955bcf64913567954b77d57b2d5b198d37cd771347b9135dd79671c0f7553db51b645de5739f4930b5d11d5277255159c1db8f251953b1d765e0d79d5d396d4bb35569b14f54f72925fe51e55349d7f49d3513693dd68f1e53176591e9e65d15a5d351189d4b37535fa5ff0f41b0d571d96f5596d13ed7d51717295513cda1574718bd39d5f759a437596b56d5a7d5db99d44d277335853f0d5c93477d19db34d56549de79b7714b6f1307a197c571950d8e535b67717957954d353ec1579f55e9529774d79975d8f529d9c935f62b10577187d70d7515276f914b3edf157dd215b5b55df198d5e533459795e96df73b07131d6271cf255459fc957133db554c71eb4f9395659b7571f46924df197d374f713bc5255869d19d6b257217365389e7944d3b554f5d96fd2a5351e5b11dee3d15a5dc5350d70d1dd2d9dd137dd3322d6dd54715b6d5b1d713a5374958bf45731e5db697274bf3d90559b967d2a57117d9779d6105f31f0dd95bd29157ed1f7374d541995e5f96f37b419665a5b1e955ff135cdbf93d7dcd47d7bd3313cd19d79f2d5619c6bd4b75511f2d796117f5d954d37dc53b1d4b3bc567d35b1f95f5bd53f12d350dd5d04fb1d76f93946364db959dd35962599f25bcef14b5532fdbd54c9f097397f5a53d733dde0d89577b1573c9d5574569b9517bb56d87d61126d14d5b358f355f41f1be7f595bd9e5912fc711df31d247569fa9d1f65dad933d6f32456f91d3b59d7dac7353555d4b7b9f653713e514b7e341df1934f33f61d8d5a71d5b3d954129d755f753bb64d19d6fb875f4dfa957571bd43dcd45332db5915b53d7636e7351af55c9e2d56fb956d9179f351ddad774b34d47b815697b653194dd1f53f78fb34d775507ed9b4b94f55931733b4c15c9d712d5699bc715f43568db59671b797c57a7a595eb9595cb45737f871b69ed958d351b5d79dcc19a775d17f35d53b3cd291d4df6b701b552d3ad7339771e3d35d9c35d9607cc5f3175b56f4c91fd77545b18957d317f71851b4fe9d2cd75f1e3159eb9335759c75d0bf431c5a5f65536f5f1cddb5127975be3d1876df7495b9c6955579d3db38d54bb67a5385db4dd5383f65dbd3d4d6517d5ab116753d5f95dd3bd25f1d9723f2d751e63d1bfd50dd231cff3694d515729d76d95961b3bdb59bd137f4e31d571bb4f75fd11677a9dc4b7d95350cf2f1b75719c69e4d39b05713df5d5e5e535f91d97614b5a558cb74d45b937a71f5379f70534d79b9db56b435b2d2752e374d5c5fd569974d9096f374f73915b979745ccf37365bd0dcc331f315bd935d5299d52d9d573ef731d8de5b7473795f32a5fd50f5f1971b555b17a4f14fdab41d371b6919bf552ad799d4919f6472dd715c71579ea934d2d7c53bad57f21d63d573779459af5715b4bf59fd304fb7525f31b665fcf3999d9f1972def73134ed14d6793bd25f3c797b64df67b59fd370d51d5dd6f996b5d97f9a9f653a4955bd75e4fa5936f3d9df957d33165b97d60718d2d9f5d52d7417957bda41f79c1b1cfb5f95bb5d73186f7db3573c94f5b4d27b877789d1d17f253bcd94b63d6cdf51be715d66f29533d47d38b579f55e35c6974b74f19d3d9b7375d4f9345e1bdd3b5de3b6553191dbfe97c51ef35d74d59df6373f33f849779ebd9c57d174b37b655c1d3d7a5710b579b2f659edd32df894d7eb915f1ede3d25f275bc1fdd5c32d5719adff6b42dd7d319c6f1db78f19da51759b09d536d527f1753794e99c5753bf974de0578f65d34fbdb5712f5a9b94971f55bb6d21fb5d5d97315ad3f92d15bd67d78fb3d64bb4d549857eb535b1dd79b74d675bd131f4c523ff99773b594d9bc73f34cbd49723a5d25965572bd756adb9b747719f6d0d775dc7d15977b37f3d7359309dcdfb535bbd538d47f4e56599fb17de1b64fb5be5f50d76b3556f9a67ba95b96dd7158cfb5b79589de5176975bce1b5d37d551f8b42f1473598dbb7d75129d77dbc3de9c7129733d14d79b7294c5ff175fb49fe1d9db5327591d75dafd25f4db309ff957da55d4b1fd66953d3f3e7d3cd74bbb5e199c375b73f35d39d2695697b597d655f7f999567e0f79ba55339fcd3d533b65954df4d2bf67526bd3947d7cd3dd9d135d47b877f5b17f95b69133db59ec57597e16d7a5dae731d43b6df3b314dddbf6d6eff71f591bb4457fd23d2ef3cd58b355273e59fdd65b90d7d9b5317b57328db1d75b729f3d94f6b56cd15d7a14fd3f3f733596d7f8771fd4db59659b757570db3cde2d5ddad9b57b0fd692d5f7b54b3c95193c7671b6b5fbf1d0ddb57a7d3edcf378df1d541bbb74f5f5319479d6f6738dd3d5bc3d1de593073ddc5fb3dff954f69d9eb349795e5d67b3c553b5f52e5279fd53196bde4fb5595fbdd74f79f373ecb5e9569a1779d85730b65d75da71d7d37d7831cd7d97fb95d5fb32521b4517b9d4ddfdb1335f5dbe71c6f35fb4935d67f2cdfb9d7b7596699f569714d36df391bfed5ed7b0fe51f15e3b35375d4b9add3b98d95ed76774f65bb6598b56f79f359fe1b596bd5d5a3d74d95b6c701db5d6f3339749b9db59b7371fd4945f6dff4b17be317cd3d5747799f61a7577ba5ff6d43f57d3598db7d97455bdbd1e5b3ad6dd31d33f1d3bb9d09ff5753e5bb4f6bd14f77b37f15b7ddf9735d573f29d1f3c5b99bdd17b76559d77d25d51bff5b87a1ddc931fd692d53d7779b5f75998f27bb5737dd53eb57799d37c96dbf65ed135bd5d71badd373ad759d7f17cdf99d7137b73d0ff3d557f5cb6d995d655f45d595cb377b7d8593ed45f1e7f3db4fdd9f3d61f3552fb75dd71b55b9b35731b7abe5df33dfd359f1d1ad25d7eb31977d795b1f05335fcfdd7527d95b7dd7f523d7d9bdb34fc7770d659de9f5b7c935739177d969e3b59d7fd35b13d7e5bd57196fb7b9dd9d5727d15bf5972f95f3d5f51b2f453b4579b1cf3d97b93f5b798fd56b7335cdf5176f31f7697fd7798f3b9b71d3c5657f591dff7545d377b715c96f93ad75fd7bb9d5eb1d5f1fb5b76967138dbf17c3d3bd5b37f79df5f71d63bd5d7933e935d7c5addbf365db494753372fd5c5b19f397ddf718db74d7bd13f679b475dbd51abdf59e5770f59dbcf35177d7797a9d1dbdbe55919f57797259ddfbfd55b0f5395e5d56debb16f275bf979d7ed3dd79d15776bf39b4f21794f55bf59a7d755aff18b6f17cdb3db5375d71d0d7f315db9eb7d139df5dbf1ddb76d73d35b8fd35f49937de1955bb597773df35bb73df9559fd533b34d719dad4dfb957791d9677bed6f57cb33f547a1f79fef7729e591773d1bfd37f7d16bdf5ff5316dd5bf957bd36b7997af275f7da5d9db6b552fbd337795dfe53d533bef9b5b47bd5de1d9fd1fb74b1dfb55e5571ddf9bafe5d17b7fbd3937d3bb1ff74df3bdcdb53bc759d571e3db5b0d9f1f65fdcfe31dcb55f77bd3f3f57d11e95d938fe5ff5335f7ad87d779b7bb4df9534d2f7779d3d7672dffb925dbabf797df35bbc9ddbf2799f37f65f51f471bf5e9ddc13b951fdd735fafd3dde9f1fd65b3e3b79f79615f99177f8d5db7f5a3576f3ddf3371ff53b5bd1b6557cd2b9d69f7b5f9ffd3154dbbed6bfb0f779b51fbd5d96f7739b53769c5d767eb797dd597ab25dbd93d53fb475ffd37b5c7b1bf3d1fdbf34d976ff51d9dad57e733f7cd317bfb8593cddbb7677b9d4b1dbf5d2bf3d13795cdff7375e19f55f9df2bddd39f05f97d65f78d77df7f51bd63a97f5d2d9bf94fb1e7af1b5d75f7ed97ff5b777dc9c7336f3dd1e375f7eb655b5da7f9df67975fbf7741bddf456d57fbc7975bcfd95d3773eb979fcdd5ff59f53bfd7d336d65bddb3fdddb2f53d1e7d749f535dfaf7b4d9f9577e5f3df1dfb5965d9e56f376f1fb7f5c7d775af9169f5df47a5b9d3f5ddcdaf57793fb9cff713dd6ddbed77b55765db7b6773eb5fb5cd35bd69d7977f0dd77b6dd96fcd1fd73df3e1fffd6917f35595935fef356def9b437d9ff1bd73dfa777f95fb9eda75bcf5d976bcfdf57e5397d6fd3d5af9d7f3db76fad77d58db96b67fbef351ffb35dde33f575bd57bcbc7fbc5ad9d7b779f670fdbd3a775d9cf97cf75f96bb59f6d4d73f5d5b3cbe719ffa57bcf17f57b3f73599d377d7f95f5fd99db17df7b3dd3f5b73dd9573bd7f59b573db5fd5dd37397b9597f53df379f5bb5b77bbdd35dbdb37d77d7df75fffffffffe
    0x2871e99abe33cc533b558676d0515304ea0fc491da163112088ec8ece3256b4ccabfeb9661ce4993d78266b93826e32af3bd7d71d975c0d5741a91e96d907ec6ed25ba115e51e3b3cb9b8a88482a1913c2daa1e09081f812a25e0169ac789aeda913b7daa000
    (by decide +kernel)
  exact before h9 41 (by decide) (by decide +kernel) i hit

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row23 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 29)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 23 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 29) :
    j+1 < 10^7 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 23 29 7 499 64 1 [] [
    (499,0), (598,0), (0,0), (688,0), (895,0),
    (0,0), (679,0), (688,0), (0,0), (4990,0),
    (2299,0), (0,0), (598,0), (868,0), (0,0),
    (688,0), (697,0), (0,0), (589,0), (5980,0),
    (0,0), (2398,0), (598,0), (0,0), (1975,0),
    (598,0), (0,0), (868,0), (1885,0), (0,0),
    (589,0), (1696,0), (0,0), (1768,0), (2695,0),
    (0,0), (2479,0), (1786,0), (0,0), (6880,0),
    (697,0), (0,0), (688,0), (2596,0), (0,0),
    (598,0), (1786,0), (0,0), (2695,0), (8950,0),
    (0,0), (1768,0), (1696,0), (0,0), (2695,0),
    (4648,0), (0,0), (2668,0), (2596,0), (0,0),
    (976,0), (868,0), (0,0), (1984,0)]
    (by decide +kernel) (by decide) j last miss

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row37 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 41)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 37 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 41) :
    j+1 < 10^8 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 37 41 8 9999 51 3 [] [
    (9999,0), (19998,0), (9999,0), (29988,0), (49995,0),
    (19998,0), (29799,0), (39888,0), (9999,0), (99990,0),
    (9999,0), (29988,0), (28899,0), (29988,0), (49995,0),
    (39888,0), (27999,0), (19998,0), (28899,0), (199980,0),
    (29799,0), (19998,0), (46989,0), (39888,0), (69975,0),
    (57798,0), (19899,0), (29988,0), (38889,0), (99990,0),
    (39897,0), (57888,0), (9999,0), (29988,0), (68985,0),
    (29988,0), (67599,0), (38988,0), (28899,0), (299880,0),
    (29889,0), (29988,0), (29799,0), (39996,0), (49995,0),
    (58788,0), (47799,0), (39888,0), (29988,0), (499950,0),
    (27999,0), (58968,0), (68688,67999), (28998,0), (49995,0),
    (48888,0), (28899,0), (56898,0), (57879,0), (199980,0),
    (27999,0), (47988,0), (29799,0), (67968,0), (78975,0),
    (19998,0), (19899,0), (29988,0), (46989,0), (297990,0),
    (38979,0), (39888,0), (59787,0)]
    (by decide +kernel) (by decide) j last miss

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row43 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 47)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 43 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 47) :
    j+1 < 10^9 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 43 47 9 69999 82 1 [] [
    (69999,0), (79998,0), (69999,0), (89988,0), (199995,0),
    (79998,0), (79989,0), (99888,0), (0,0), (699990,0),
    (339999,0), (89988,0), (79989,0), (88998,0), (199995,0),
    (99888,0), (78999,0), (0,0), (89889,0), (799980,0),
    (79989,0), (349998,0), (189888,0), (99888,0), (399975,0),
    (88998,0), (0,0), (197988,0), (99789,0), (699990,0),
    (96999,0), (189888,0), (339999,0), (198798,0), (299985,0),
    (0,0), (89799,0), (99978,0), (79989,0), (899880,0),
    (189789,0), (88998,0), (189888,0), (369996,0), (0,0),
    (189888,0), (99969,0), (99888,0), (178899,0), (1999950,0),
    (78999,0), (99996,0), (98898,0), (0,0), (379995,0),
    (279888,0), (89889,0), (169998,0), (287979,0), (799980,0),
    (179889,0), (286998,0), (0,0), (189888,0), (397995,0),
    (349998,0), (79998,0), (279888,0), (189888,0), (799890,0),
    (99897,0), (0,0), (98988,0), (556998,0), (399975,0),
    (289788,0), (359898,0), (88998,0), (188889,0), (998880,0),
    (0,0), (289788,0)]
    (by decide +kernel) (by decide) j last miss

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row47 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 53)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 47 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 53) :
    j+1 < 10^10 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 47 53 10 199999 91 1 [] [
    (199999,0), (299998,0), (0,0), (399988,0), (599995,0),
    (0,0), (389998,0), (499888,0), (0,0), (1999990,0),
    (559999,0), (0,0), (388999,0), (389998,0), (0,0),
    (499888,0), (469999,0), (0,0), (389899,0), (2999980,0),
    (0,0), (569998,0), (299989,0), (0,0), (799975,0),
    (499798,0), (0,0), (498988,0), (399997,0), (0,0),
    (579979,0), (589888,0), (0,0), (497998,0), (699895,0),
    (0,0), (1369999,0), (399988,0), (0,0), (3999880,0),
    (587899,0), (0,0), (499789,0), (589996,0), (0,0),
    (589996,0), (499798,0), (0,0), (399889,0), (5999950,0),
    (0,0), (589888,0), (498889,0), (0,0), (599995,0),
    (769888,0), (0,0), (488998,0), (398899,0), (0,0),
    (299998,0), (596998,0), (0,0), (589888,0), (699985,0),
    (0,0), (488899,0), (599896,0), (0,0), (3899980,0),
    (498988,0), (0,0), (668899,0), (2369998,0), (0,0),
    (399988,0), (589897,0), (0,0), (399898,0), (4998880,0),
    (0,0), (687898,0), (479989,0), (0,0), (887995,0),
    (579898,0), (0,0), (599896,0), (389998,0), (0,0),
    (599599,0)]
    (by decide +kernel) (by decide) j last miss

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row53 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 59)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 53 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 59) :
    j+1 < 10^10 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 53 59 10 799999 91 1 [] [
    (799999,0), (899998,0), (0,0), (999988,0), (2999995,0),
    (0,0), (899899,0), (1999888,0), (0,0), (7999990,0),
    (889999,0), (0,0), (899899,0), (998998,0), (0,0),
    (1999888,0), (979999,0), (0,0), (999799,0), (8999980,0),
    (0,0), (899998,0), (989989,0), (0,0), (4999975,0),
    (998998,0), (0,0), (1989988,0), (899899,0), (0,0),
    (899899,0), (2989888,0), (0,0), (1899988,0), (3998995,0),
    (0,0), (3589999,0), (1999978,0), (0,0), (9999880,0),
    (2887999,0), (0,0), (989989,0), (999988,0), (0,0),
    (2899978,0), (1988899,0), (0,0), (1888999,0), (29999950,0),
    (0,0), (1989988,0), (999898,0), (0,0), (3899995,0),
    (3898888,0), (0,0), (2898898,0), (1998979,0), (0,0),
    (2888899,0), (1898998,0), (0,0), (2989888,0), (3998995,0),
    (0,0), (2699899,0), (1899988,0), (0,0), (8998990,0),
    (998899,0), (0,0), (1899898,0), (4589998,0), (0,0),
    (3899788,0), (899899,0), (0,0), (1997989,0), (19998880,0),
    (0,0), (2987998,0), (1998889,0), (0,0), (3998995,0),
    (1998898,0), (0,0), (1999888,0), (2898997,0), (0,0),
    (899899,0)]
    (by decide +kernel) (by decide) j last miss

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row59 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 61)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 59 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 61) :
    j+1 < 10^11 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([
      (3,6999999), (6,7999998), (12,8999988), (15,19999995), (19,6999999),
      (21,8899989), (24,9999888), (30,69999990), (33,33999999), (37,9879999),
      (39,8799999), (42,9899988), (46,7999998), (48,9999888), (51,8799999),
      (57,6999999), (58,7999998), (60,79999980)] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 59 61 11 4999999 65 3 [
    (3,6999999), (6,7999998), (12,8999988), (15,19999995), (19,6999999),
    (21,8899989), (24,9999888), (30,69999990), (33,33999999), (37,9879999),
    (39,8799999), (42,9899988), (46,7999998), (48,9999888), (51,8799999),
    (57,6999999), (58,7999998), (60,79999980)] [
    (4999999,0), (5999998,0), (0,6999999), (6999988,0), (8999995,0),
    (0,7999998), (5899999,0), (7999888,0), (0,0), (49999990,0),
    (22999999,0), (0,8999988), (6979999,0), (6899998,0), (0,19999995),
    (7999888,0), (6997999,0), (0,0), (7799899,6999999), (59999980,0),
    (0,8899989), (23999998,0), (6999889,0), (0,9999888), (19999975,0),
    (7979998,0), (0,0), (8898988,0), (6989899,0), (0,69999990),
    (7979989,0), (8989888,0), (0,33999999), (6999988,0), (9899995,0),
    (0,0), (15799999,9879999), (7999798,0), (0,8799999), (69999880,0),
    (5999899,0), (0,9899988), (7799899,0), (25999996,0), (0,0),
    (8998888,7999998), (6999898,0), (0,9999888), (6989899,0), (89999950,0),
    (0,8799999), (7999888,0), (7699999,0), (0,0), (26999995,0),
    (9799888,0), (0,6999999), (8988898,7999998), (7989898,0), (0,79999980),
    (5999899,0), (7999798,0), (0,0), (8989888,0), (17999995,0),
    (0,34999998), (8789998,0), (6999988,0), (0,7999998), (58999990,0),
    (6898999,0), (0,0), (6997999,0), (16799998,0), (0,39999975),
    (8989888,0), (23999899,0), (0,9799998), (8799889,0), (79998880,0),
    (0,0), (9789898,0), (7999789,0), (0,9899988), (26999995,0),
    (7999978,0), (0,7999998), (26999896,0), (8998879,0), (0,0),
    (7997899,0), (8998888,0), (0,8999889), (6999898,0), (9999985,0),
    (0,19989888), (6899998,0), (8898988,0), (0,0), (499999900,0)]
    (by decide +kernel) (by decide) j last miss

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row61 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 67)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 61 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 67) :
    j+1 < 10^11 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 61 67 11 6999999 100 1 [] [
    (6999999,0), (7999998,0), (6999999,0), (8999988,0), (19999995,0),
    (7999998,0), (8899989,0), (9999888,0), (0,0), (69999990,0),
    (33999999,0), (8999988,0), (8799999,0), (9899988,0), (19999995,0),
    (9999888,0), (8799999,0), (0,0), (6999999,0), (79999980,0),
    (8899989,0), (34999998,0), (7999998,0), (9999888,0), (39999975,0),
    (9799998,0), (0,0), (9899988,0), (7999998,0), (69999990,0),
    (8999889,0), (19989888,0), (33999999,0), (9898998,0), (29989995,0),
    (0,0), (9879999,0), (9899988,0), (8799999,0), (89999880,0),
    (19779999,0), (9899988,0), (9989889,0), (36999996,0), (0,0),
    (7999998,0), (8999889,0), (9999888,0), (8998899,0), (199999950,0),
    (8799999,0), (19799988,0), (9978999,0), (0,0), (37999995,0),
    (19998888,0), (6999999,0), (7999998,0), (9999969,0), (79999980,0),
    (17989998,0), (9998988,0), (0,0), (19989888,0), (29998995,0),
    (34999998,0), (9888999,0), (18899988,0), (7999998,0), (88999890,0),
    (8999889,0), (0,0), (9999978,0), (57499998,0), (39999975,0),
    (9899988,0), (36989799,0), (9799998,0), (9999978,0), (99998880,0),
    (0,0), (19879998,0), (9897999,0), (9899988,0), (29999985,0),
    (19899798,0), (7999998,0), (37999896,0), (18999987,0), (0,0),
    (8998899,0), (19999788,0), (8999889,0), (29888898,0), (38989995,0),
    (19989888,0), (18969999,0), (19899978,0), (0,0), (699999900,0)]
    (by decide +kernel) (by decide) j last miss

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row67 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 71)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 67 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 71) :
    j+1 < 10^12 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 67 71 12 39999999 109 1 [] [
    (39999999,0), (49999998,0), (39999999,0), (59999988,0), (79999995,0),
    (49999998,0), (58999899,0), (69999888,0), (0,0), (399999990,0),
    (66999999,0), (59999988,0), (39999999,0), (59999898,0), (79999995,0),
    (69999888,0), (59799999,0), (0,0), (59899989,0), (499999980,0),
    (58999899,0), (67999998,0), (58999899,0), (69999888,0), (99999975,0),
    (69898998,0), (0,0), (69999888,0), (59999898,0), (399999990,0),
    (59899998,0), (79989888,0), (66999999,0), (69899988,0), (88999995,0),
    (0,0), (78699999,0), (59998998,0), (39999999,0), (599999880,0),
    (68979999,0), (59999898,0), (59899989,0), (69999996,0), (0,0),
    (69899898,0), (49989999,0), (69999888,0), (67989999,0), (799999950,0),
    (59799999,0), (79898988,0), (68999799,0), (0,0), (169999995,0),
    (69999888,0), (59899989,0), (59999898,0), (68989998,0), (499999980,0),
    (69988899,0), (59899998,0), (0,0), (79989888,0), (98989995,0),
    (67999998,0), (69987999,0), (69899988,0), (58999899,0), (589998990,0),
    (69899997,0), (0,0), (69799899,0), (79699998,0), (99999975,0),
    (87989988,0), (67989999,0), (69898998,0), (68989989,0), (699998880,0),
    (0,0), (87898998,0), (77899899,0), (69999888,0), (89899995,0),
    (79898988,0), (59999898,0), (78999888,0), (69898998,0), (0,0),
    (79896999,0), (88999788,0), (59899998,0), (79998888,0), (99979995,0),
    (79989888,0), (68989989,0), (78899898,0), (0,0), (3999999900,0),
    (69699999,0), (69899988,0), (78989979,0), (88989888,0), (88999995,0),
    (69899898,0), (67999998,0), (0,0), (76999998,0)]
    (by decide +kernel) (by decide) j last miss

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row71 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 73)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 71 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 73) :
    j+1 < 10^12 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([
      (3,99999999), (6,199999998), (9,99999999), (12,299999988), (15,499999995),
      (18,199999998), (21,189999999), (24,399999888), (27,189999999), (30,999999990),
      (33,99999999), (36,299999988), (39,199899999), (42,299989998), (45,499999995),
      (48,399999888), (49,189999999), (51,199998999), (54,298999998), (57,298999998),
      (60,1999999980), (63,189999999), (66,199999998), (69,279999999), (72,399999888)] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 71 73 12 79999999 72 3 [
    (3,99999999), (6,199999998), (9,99999999), (12,299999988), (15,499999995),
    (18,199999998), (21,189999999), (24,399999888), (27,189999999), (30,999999990),
    (33,99999999), (36,299999988), (39,199899999), (42,299989998), (45,499999995),
    (48,399999888), (49,189999999), (51,199998999), (54,298999998), (57,298999998),
    (60,1999999980), (63,189999999), (66,199999998), (69,279999999), (72,399999888)] [
    (79999999,0), (89999998,0), (0,99999999), (99999988,0), (299999995,0),
    (0,199999998), (89899999,0), (199999888,0), (0,99999999), (799999990,0),
    (88999999,0), (0,299999988), (99799999,0), (189998998,0), (0,499999995),
    (199999888,0), (89999989,0), (0,199999998), (89999998,0), (899999980,0),
    (0,189999999), (89999998,0), (89999989,0), (0,399999888), (499999975,0),
    (199898998,0), (0,189999999), (199998988,0), (99998989,0), (0,999999990),
    (179989999,0), (299989888,0), (0,99999999), (99998998,0), (389999995,0),
    (0,299999988), (259999999,0), (89999998,0), (0,199899999), (999999880,0),
    (278899999,0), (0,299989998), (89999989,0), (99999988,0), (0,499999995),
    (189998998,0), (88999999,0), (0,399999888), (199897999,189999999), (2999999950,0),
    (0,199998999), (289999996,0), (89999989,0), (0,298999998), (389999995,0),
    (299998888,0), (0,298999998), (199979998,0), (189998998,0), (0,1999999980),
    (188999899,0), (199988998,0), (0,189999999), (299989888,0), (489899995,0),
    (0,199999998), (98998999,0), (289998988,0), (0,279999999), (898999990,0),
    (99979999,0), (0,399999888), (89998999,0), (593999998,0), (0,699999975),
    (199899988,0), (99998899,0), (0,299998998), (189999898,0), (1999998880,0),
    (0,189999999), (278999998,0), (199988998,0), (0,389999988), (498999895,0),
    (299899888,289999998), (0,299799999), (199999888,0), (289898899,288999999), (0,999999990),
    (99998899,0), (199999996,0), (0,298998999), (279989998,0), (399989995,0),
    (0,499989888), (179989999,0), (199998988,0), (0,99999999), (7999999900,0),
    (89899999,0), (0,389899998), (189989989,0), (389999896,0), (0,689998995),
    (199989988,0), (189898999,0), (0,389999988), (99998998,0)]
    (by decide +kernel) (by decide) j last miss

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row73 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 79)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 73 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 79) :
    j+1 < 10^13 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 73 79 13 99999999 118 1 [] [
    (99999999,0), (199999998,0), (99999999,0), (299999988,0), (499999995,0),
    (199999998,0), (189999999,0), (399999888,0), (99999999,0), (999999990,0),
    (99999999,0), (299999988,0), (199899999,0), (299989998,0), (499999995,0),
    (399999888,0), (199998999,0), (199999998,0), (298999998,0), (1999999980,0),
    (189999999,0), (199999998,0), (279999999,0), (399999888,0), (699999975,0),
    (299998998,0), (189999999,0), (389999988,0), (299799999,0), (999999990,0),
    (298998999,0), (499989888,0), (99999999,0), (389899998,0), (689998995,0),
    (299999988,0), (666999999,0), (298999998,0), (199899999,0), (2999999880,0),
    (298989999,0), (299989998,0), (289999998,0), (399999996,0), (499999995,0),
    (399899988,0), (199999899,0), (399999888,0), (189999999,0), (4999999950,0),
    (199998999,0), (479999988,0), (199999899,0), (298999998,0), (499999995,0),
    (489999888,0), (298999998,0), (489979998,0), (199989999,0), (1999999980,0),
    (289899999,0), (489999888,0), (189999999,0), (499989888,0), (589999995,0),
    (199999998,0), (389979999,0), (579899988,0), (279999999,0), (1899999990,0),
    (299998998,0), (399999888,0), (99999999,0), (667999998,0), (699999975,0),
    (498999888,0), (298989999,0), (299998998,0), (389989899,0), (3999998880,0),
    (189999999,0), (479899998,0), (389998989,0), (389999988,0), (599899995,0),
    (289999998,0), (299799999,0), (499999896,0), (288999999,0), (999999990,0),
    (598869999,0), (399899988,0), (298998999,0), (398899998,0), (779989995,0),
    (499989888,0), (399888999,0), (379999998,0), (99999999,0), (9999999900,0),
    (99999999,0), (389899998,0), (289999899,0), (499999968,0), (689998995,0),
    (399999798,0), (388999998,0), (389999988,0), (399989997,0), (999999990,0),
    (666999999,0), (489999888,0), (199989999,0), (298999998,0), (689989995,0),
    (499999788,0), (199899999,0), (399979998,0)]
    (by decide +kernel) (by decide) j last miss

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row79 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 83)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 79 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 83) :
    j+1 < 10^13 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 79 83 13 699999999 118 1 [] [
    (699999999,0), (799999998,0), (699999999,0), (899999988,0), (1999999995,0),
    (799999998,0), (798999999,0), (999999888,0), (0,0), (6999999990,0),
    (3399999999,0), (899999988,0), (897999999,0), (799999998,0), (1999999995,0),
    (999999888,0), (898999899,0), (0,0), (979989999,0), (7999999980,0),
    (798999999,0), (3499999998,0), (898998999,0), (999999888,0), (3999999975,0),
    (898999998,0), (0,0), (998999988,0), (699999999,0), (6999999990,0),
    (799989999,0), (1999989888,0), (3399999999,0), (899899998,0), (1999999995,0),
    (0,0), (888999999,0), (998999898,0), (897999999,0), (8999999880,0),
    (897999999,0), (799999998,0), (789999999,0), (3699999996,0), (0,0),
    (999999888,0), (699999999,0), (999999888,0), (989998989,0), (19999999950,0),
    (898999899,0), (1899989988,0), (899998989,0), (0,0), (3799999995,0),
    (1999899888,0), (979989999,0), (999799998,0), (799999998,0), (7999999980,0),
    (989999988,0), (989899998,0), (0,0), (1999989888,0), (3998989995,0),
    (3499999998,0), (799999899,0), (1989998988,0), (898998999,0), (7989999990,0),
    (988899999,0), (0,0), (997899999,0), (889999998,0), (3999999975,0),
    (999989988,0), (3599979999,0), (898999998,0), (799999899,0), (9999998880,0),
    (0,0), (2779999998,0), (799999899,0), (998999988,0), (2899999995,0),
    (999899898,0), (699999999,0), (3799999896,0), (1899989889,0), (0,0),
    (899988999,0), (999999888,0), (799989999,0), (899999898,0), (2998999995,0),
    (1999989888,0), (987999999,0), (999898998,0), (0,0), (69999999900,0),
    (4947999999,0), (899899998,0), (899999889,0), (1999989888,0), (1999999995,0),
    (979999998,0), (899999898,0), (0,0), (998898999,0), (33999999990,0),
    (888999999,0), (1999899888,0), (799999998,0), (998999898,0), (3999899985,0),
    (2799999996,0), (0,0), (799999998,0)]
    (by decide +kernel) (by decide) j last miss

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row83 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 89)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 83 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 89) :
    j+1 < 10^14 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 83 89 14 1999999999 127 1 [] [
    (1999999999,0), (2999999998,0), (0,0), (3999999988,0), (5999999995,0),
    (0,0), (2989999999,0), (4999999888,0), (0,0), (19999999990,0),
    (5599999999,0), (0,0), (2899999999,0), (3998999998,0), (0,0),
    (4999999888,0), (3979999999,0), (0,0), (2989999999,0), (29999999980,0),
    (0,0), (5699999998,0), (3899999899,0), (0,0), (7999999975,0),
    (4889999998,0), (0,0), (4999989988,0), (2999989999,0), (0,0),
    (1999999999,0), (5999989888,0), (0,0), (3998999998,0), (6899999995,0),
    (0,0), (4699999999,0), (4999979998,0), (0,0), (39999999880,0),
    (4989799999,0), (0,0), (3799999999,0), (5899999996,0), (0,0),
    (4999899988,0), (2999999989,0), (0,0), (3989998999,0), (59999999950,0),
    (0,0), (4899999988,0), (4888999999,0), (0,0), (5999999995,0),
    (5998999888,0), (0,0), (4989999898,0), (4889899999,0), (0,0),
    (4898998999,0), (4898999998,0), (0,0), (5999989888,0), (6998999995,0),
    (0,0), (3998999989,0), (4999899988,0), (0,0), (29899999990,0),
    (3899899999,0), (0,0), (4999978999,0), (5699999998,0), (0,0),
    (5899899988,0), (5698999999,0), (0,0), (4799998999,0), (49999998880,0),
    (0,0), (4989899998,0), (4999799899,0), (0,0), (6999999985,0),
    (4899999898,0), (0,0), (5999999896,0), (4989899899,0), (0,0),
    (5988799999,0), (4999899988,0), (0,0), (5799998998,0), (7989999985,0),
    (0,0), (4989899899,0), (4999989988,0), (0,0), (199999999900,0),
    (6967999999,0), (0,0), (3998998999,0), (4999999888,0), (0,0),
    (4998989998,0), (4899899899,0), (0,0), (4888999999,0), (55999999990,0),
    (0,0), (5998999888,0), (2998999999,0), (0,0), (5999999995,0),
    (5899999888,0), (0,0), (4988999998,0), (3998999998,0), (0,0),
    (5699999998,0), (4998999898,0), (0,0), (5899998988,0), (8999999875,0),
    (0,0), (4899999979,0)]
    (by decide +kernel) (by decide) j last miss

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row89 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 97)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 89 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 97) :
    j+1 < 10^15 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([
      (3,69999999999), (6,79999999998), (12,89999999988), (15,199999999995), (21,79989999999),
      (24,99999999888), (30,699999999990), (33,339999999999), (39,79989999999), (42,88999999998),
      (48,99999999888), (51,79999999899), (57,88999999899), (60,799999999980), (66,349999999998),
      (69,88999999899), (75,399999999975), (78,88999999998), (84,189998999988), (87,78999999999)] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 89 97 15 7999999999 92 3 [
    (3,69999999999), (6,79999999998), (12,89999999988), (15,199999999995), (21,79989999999),
    (24,99999999888), (30,699999999990), (33,339999999999), (39,79989999999), (42,88999999998),
    (48,99999999888), (51,79999999899), (57,88999999899), (60,799999999980), (66,349999999998),
    (69,88999999899), (75,399999999975), (78,88999999998), (84,189998999988), (87,78999999999)] [
    (7999999999,0), (8999999998,0), (0,69999999999), (9999999988,0), (29999999995,0),
    (0,79999999998), (8999989999,0), (19999999888,0), (0,0), (79999999990,0),
    (8899999999,0), (0,89999999988), (8999989999,0), (9899999998,0), (0,199999999995),
    (19999999888,0), (9997999999,0), (0,0), (9899999989,0), (89999999980,0),
    (0,79989999999), (8999999998,0), (8999989999,0), (0,99999999888), (49999999975,0),
    (9998999998,0), (0,0), (19989999988,0), (9979999999,0), (0,699999999990),
    (9997999999,0), (29999989888,0), (0,339999999999), (19989998998,0), (29999999995,0),
    (0,0), (26899999999,0), (18899999998,0), (0,79989999999), (99999999880,0),
    (19798999999,0), (0,88999999998), (8999989999,0), (9999999988,0), (0,0),
    (9989999998,0), (9999889999,0), (0,99999999888), (9999799999,0), (299999999950,0),
    (0,79999999899), (29898999988,0), (9989999998,0), (0,0), (38999999995,0),
    (29999899888,0), (0,88999999899), (19899998998,0), (9898999999,0), (0,799999999980),
    (18989998999,0), (19899899998,0), (0,0), (29999989888,0), (49898999995,0),
    (0,349999999998), (9899999998,0), (19998999988,0), (0,88999999899), (89999899990,0),
    (9799999999,0), (0,0), (9999989899,0), (27899999998,0), (0,399999999975),
    (19999989988,0), (8999989999,0), (0,88999999998), (18989899999,0), (199999998880,0),
    (0,0), (29798999998,0), (8989999999,0), (0,189998999988), (48999999895,0),
    (29899799998,0), (0,78999999999), (19999999888,0), (9998899999,0), (0,0),
    (8999989999,0), (18999999988,0), (0,79999998999), (19899998998,0), (39999998995,0),
    (0,199999989888), (28899998998,0), (19979999998,0), (0,0), (799999999900,0),
    (9997999999,0), (0,89899999998), (19999979989,0), (29998999888,0), (0,299989999995),
    (9989999998,0), (9999979999,0), (0,0), (19988999989,0), (88999999990,0),
    (0,89799999999), (29999899888,0), (18999799999,0), (0,89999899998), (49999899985,0),
    (28989999988,0), (0,0), (27998999998,0), (9999988999,0), (0,899999999880),
    (8899999999,0), (19899999988,0), (0,99789999999), (28999989988,0), (59999999875,0),
    (0,0), (19989999898,0), (29999989888,0), (0,79999998999), (89999899990,0),
    (9899999989,0), (0,369999999996), (18989899999,0), (9899999998,0), (0,0),
    (39799999888,0)]
    (by decide +kernel) (by decide) j last miss

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row97 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 101)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 97 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 101) :
    j+1 < 10^16 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 97 101 16 69999999999 145 1 [] [
    (69999999999,0), (79999999998,0), (69999999999,0), (89999999988,0), (199999999995,0),
    (79999999998,0), (79989999999,0), (99999999888,0), (0,0), (699999999990,0),
    (339999999999,0), (89999999988,0), (79989999999,0), (88999999998,0), (199999999995,0),
    (99999999888,0), (79999999899,0), (0,0), (88999999899,0), (799999999980,0),
    (79989999999,0), (349999999998,0), (88999999899,0), (99999999888,0), (399999999975,0),
    (88999999998,0), (0,0), (189998999988,0), (78999999999,0), (699999999990,0),
    (79999998999,0), (199999989888,0), (339999999999,0), (89899999998,0), (299989999995,0),
    (0,0), (89799999999,0), (89999899998,0), (79989999999,0), (899999999880,0),
    (99789999999,0), (88999999998,0), (79999998999,0), (369999999996,0), (0,0),
    (99899989998,0), (97989999999,0), (99999999888,0), (79999999989,0), (1999999999950,0),
    (79999999899,0), (99999999996,0), (79989999999,0), (0,0), (379999999995,0),
    (199989999888,0), (88999999899,0), (189989899998,0), (88899999999,0), (799999999980,0),
    (88989999999,0), (99999999888,0), (0,0), (199999989888,0), (397999999995,0),
    (349999999998,0), (79989999999,0), (189998999988,0), (88999999899,0), (799899999990,0),
    (89899998999,0), (0,0), (89889999999,0), (556999999998,0), (399999999975,0),
    (198899999988,0), (359898999999,0), (88999999998,0), (89999997999,0), (999999998880,0),
    (0,0), (179899999998,0), (89997999999,0), (189998999988,0), (299999989995,0),
    (179999899998,0), (78999999999,0), (379999999896,0), (98998899999,0), (0,0),
    (79989999999,0), (179999999988,0), (79999998999,0), (99999889998,0), (298999999995,0),
    (199999989888,0), (79999999899,0), (99898999998,0), (0,0), (6999999999900,0),
    (393999999999,0), (89899999998,0), (89899999899,0), (289998999888,0), (299989999995,0),
    (99998998998,0), (78999999999,0), (0,0), (79989999999,0), (3399999999990,0),
    (89799999999,0), (199989999888,0), (99899889999,0), (89999899998,0), (399998999895,0),
    (199799999988,0), (0,0), (99899998998,0), (99999988998,0), (899999999880,0),
    (349998999999,0), (98999999898,0), (99789999999,0), (99999999888,0), (499999999875,0),
    (0,0), (89899989999,0), (199999989888,0), (79999998999,0), (799899999990,0),
    (89979999999,0), (369999999996,0), (89998998999,0), (99999989988,0), (0,0),
    (289999998888,0), (189899799999,0), (99899989998,0), (99898999899,0), (889999999980,0),
    (97989999999,0), (199988989998,0), (369798999999,0), (0,0), (398999998995,0)]
    (by decide +kernel) (by decide) j last miss

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row101 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 103)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 101 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 103) :
    j+1 < 10^16 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([
      (3,399999999999), (6,499999999998), (12,599999999988), (15,799999999995), (21,499989999999),
      (24,699999999888), (30,3999999999990), (33,669999999999), (37,777999999999), (39,599898999999),
      (42,689998999998), (48,699999999888), (51,499999998999), (57,499999998999), (60,4999999999980),
      (62,499999999998), (66,679999999998), (69,598999899999), (74,778999999998), (75,999999999975),
      (78,599899999998), (84,699899999988), (87,598998999999), (93,499999999998), (96,799999989888),
      (102,599899999998)] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 101 103 16 199999999999 104 3 [
    (3,399999999999), (6,499999999998), (12,599999999988), (15,799999999995), (21,499989999999),
    (24,699999999888), (30,3999999999990), (33,669999999999), (37,777999999999), (39,599898999999),
    (42,689998999998), (48,699999999888), (51,499999998999), (57,499999998999), (60,4999999999980),
    (62,499999999998), (66,679999999998), (69,598999899999), (74,778999999998), (75,999999999975),
    (78,599899999998), (84,699899999988), (87,598998999999), (93,499999999998), (96,799999989888),
    (102,599899999998)] [
    (199999999999,0), (299999999998,0), (0,399999999999), (399999999988,0), (599999999995,0),
    (0,499999999998), (389998999999,0), (499999999888,0), (0,0), (1999999999990,0),
    (559999999999,0), (0,599999999988), (388999999999,0), (389999999998,0), (0,799999999995),
    (499999999888,0), (389998999999,0), (0,0), (299999899999,0), (2999999999980,0),
    (0,499989999999), (569999999998,0), (299999899999,0), (0,699999999888), (799999999975,0),
    (399998999998,0), (0,0), (498999999988,0), (389999999998,0), (0,3999999999990),
    (299999899999,0), (599999989888,0), (0,669999999999), (399999999988,0), (699899999995,0),
    (0,0), (1369999999999,777999999999), (498999998998,0), (0,599898999999), (3999999999880,0),
    (497899999999,0), (0,689998999998), (299999999998,0), (589999999996,0), (0,0),
    (498999899998,0), (399899998999,0), (0,699999999888), (399999989998,0), (5999999999950,0),
    (0,499999998999), (589899999988,0), (389999999998,0), (0,0), (599999999995,0),
    (599899999888,0), (0,499999998999), (389999999998,0), (299999999899,0), (0,4999999999980),
    (389999989999,0), (589989899998,499999999998), (0,0), (599999989888,0), (699989999995,0),
    (0,679999999998), (389998999999,0), (399999999988,0), (0,598999899999), (3899989999990,0),
    (398999989999,0), (0,0), (499998889999,0), (2369999999998,778999999998), (0,999999999975),
    (589999989988,0), (589897999999,0), (0,599899999998), (489979999999,0), (4999999998880,0),
    (0,0), (699779999998,0), (379999999999,0), (0,699899999988), (699899999995,0),
    (299999999998,0), (0,598998999999), (599999999896,0), (399898999999,0), (0,0),
    (599599999999,0), (499998999988,0), (0,499999999998), (588899999998,0), (699899999995,0),
    (0,799999989888), (399999989989,0), (399999989998,0), (0,0), (19999999999900,0),
    (595999999999,0), (0,599899999998), (489989999998,0), (589999999888,0), (0,799999999995),
    (389999999998,0), (488999999899,399999999999), (0,0), (498899998999,0), (5599999999990,0),
    (0,777999999999), (599899999888,0), (399899999989,0), (0,599999989998), (699999998995,0),
    (599999899996,0), (0,0), (399999899998,0), (389998999999,0), (0,5999999999880),
    (569999989999,0), (589999899988,0), (0,698799999999), (599979999988,0), (899999999875,0),
    (0,0), (299999899999,0), (599999989888,0), (0,579999999999), (3889999999990,0),
    (389999998999,0), (0,699999999996), (397999999999,0), (589989999898,0), (0,0),
    (689998999888,0), (588999979999,0), (0,699998999898), (497999989999,0), (3899999999980,0),
    (0,599899999989), (589999799998,0), (569998999999,0), (0,0), (798998999995,0)]
    (by decide +kernel) (by decide) j last miss

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row103 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 107)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 103 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 107) :
    j+1 < 10^16 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 103 107 16 399999999999 145 1 [] [
    (399999999999,0), (499999999998,0), (399999999999,0), (599999999988,0), (799999999995,0),
    (499999999998,0), (499989999999,0), (699999999888,0), (0,0), (3999999999990,0),
    (669999999999,0), (599999999988,0), (599898999999,0), (689998999998,0), (799999999995,0),
    (699999999888,0), (499999998999,0), (0,0), (499999998999,0), (4999999999980,0),
    (499989999999,0), (679999999998,0), (598999899999,0), (699999999888,0), (999999999975,0),
    (599899999998,0), (0,0), (699899999988,0), (598998999999,0), (3999999999990,0),
    (499999999998,0), (799999989888,0), (669999999999,0), (599899999998,0), (799999999995,0),
    (0,0), (777999999999,0), (599999989998,0), (599898999999,0), (5999999999880,0),
    (698799999999,0), (689998999998,0), (579999999999,0), (699999999996,0), (0,0),
    (699998999898,0), (599899999989,0), (699999999888,0), (499989999999,0), (7999999999950,0),
    (499999998999,0), (689999999988,0), (589999989999,0), (0,0), (1699999999995,0),
    (699999999888,0), (499999998999,0), (599999999988,0), (499999999989,0), (4999999999980,0),
    (689989998999,0), (499999999998,0), (0,0), (799999989888,0), (998989999995,0),
    (679999999998,0), (499999999989,0), (699998999988,0), (598999899999,0), (4999899999990,0),
    (689979999999,0), (0,0), (678999999999,0), (778999999998,0), (999999999975,0),
    (789989999988,0), (689997999999,0), (599899999998,0), (599999989899,0), (6999999998880,0),
    (0,0), (789979999998,0), (589989999999,0), (699899999988,0), (899989999995,0),
    (699989998998,0), (598998999999,0), (789999999888,0), (699998998899,0), (0,0),
    (699699999999,0), (798998999988,0), (499999999998,0), (599999989998,0), (989999998995,0),
    (799999989888,0), (689899999998,0), (698999998998,0), (0,0), (39999999999900,0),
    (696999999999,0), (599899999998,0), (698999999898,0), (799999999968,0), (799999999995,0),
    (698989999998,0), (399999999999,0), (0,0), (689999899899,0), (6699999999990,0),
    (777999999999,0), (699999999888,0), (779899989999,0), (599999989998,0), (998999998995,0),
    (599999999988,0), (0,0), (789989899998,0), (689997999999,0), (5999999999880,0),
    (689999999898,0), (699999998898,0), (698799999999,0), (799898999988,0), (1999999999875,0),
    (0,0), (499999999998,0), (799999989888,0), (579999999999,0), (5998989999990,0),
    (689989998999,0), (699999999996,0), (679999899999,0), (798998998998,0), (0,0),
    (799999998888,0), (698799999999,0), (699998999898,0), (787999998999,0), (6899989999980,0),
    (599899999989,0), (698998999998,0), (699699999999,0), (0,0), (899999999895,0)]
    (by decide +kernel) (by decide) j last miss

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row107 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 109)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 107 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 109) :
    j+1 < 10^17 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([
      (3,999999999999), (6,1999999999998), (9,999999999999), (12,2999999999988), (15,4999999999995),
      (18,1999999999998), (21,999999999999), (24,3999999999888), (27,999999999999), (30,9999999999990),
      (33,999999999999), (36,2999999999988), (37,999999999999), (39,999999999999), (42,1999999999998),
      (45,4999999999995), (48,3999999999888), (51,2899999999998), (54,1999999999998), (57,2899999989999),
      (60,19999999999980), (63,999999999999), (66,1999999999998), (69,1999899999999), (72,3999999999888),
      (74,1999999999998), (75,6999999999975), (78,1999999999998), (81,1999998999999), (84,3998999999988),
      (87,1999999999989), (90,9999999999990), (93,1999999999899), (96,4999999989888), (99,999999999999),
      (102,2899999999998), (105,4999999999995), (108,3899999999988)] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 107 109 17 799999999999 110 9 [
    (3,999999999999), (6,1999999999998), (9,999999999999), (12,2999999999988), (15,4999999999995),
    (18,1999999999998), (21,999999999999), (24,3999999999888), (27,999999999999), (30,9999999999990),
    (33,999999999999), (36,2999999999988), (37,999999999999), (39,999999999999), (42,1999999999998),
    (45,4999999999995), (48,3999999999888), (51,2899999999998), (54,1999999999998), (57,2899999989999),
    (60,19999999999980), (63,999999999999), (66,1999999999998), (69,1999899999999), (72,3999999999888),
    (74,1999999999998), (75,6999999999975), (78,1999999999998), (81,1999998999999), (84,3998999999988),
    (87,1999999999989), (90,9999999999990), (93,1999999999899), (96,4999999989888), (99,999999999999),
    (102,2899999999998), (105,4999999999995), (108,3899999999988)] [
    (799999999999,0), (899999999998,0), (0,999999999999), (999999999988,0), (2999999999995,0),
    (0,1999999999998), (899899999999,0), (1999999999888,0), (0,999999999999), (7999999999990,0),
    (889999999999,0), (0,2999999999988), (899899999999,0), (998999999998,0), (0,4999999999995),
    (1999999999888,0), (899998999999,0), (0,1999999999998), (899998999999,0), (8999999999980,0),
    (0,999999999999), (899999999998,0), (989999899999,0), (0,3999999999888), (4999999999975,0),
    (998999999998,0), (0,999999999999), (1989999999988,0), (899989999999,0), (0,9999999999990),
    (998999989999,0), (2999999989888,0), (0,999999999999), (1899999989998,0), (3998999999995,0),
    (0,2999999999988), (3589999999999,999999999999), (999999999898,0), (0,999999999999), (9999999999880,0),
    (989899999999,0), (0,1999999999998), (999989999899,0), (999999999988,0), (0,4999999999995),
    (999999998998,0), (989999999989,0), (0,3999999999888), (989989999999,0), (29999999999950,0),
    (0,2899999999998), (1989999999988,0), (899899999999,0), (0,1999999999998), (3899999999995,0),
    (2999989999888,0), (0,2899999989999), (998999999998,0), (1799899999999,0), (0,19999999999980),
    (899999999899,0), (999998999998,0), (0,999999999999), (2999999989888,0), (3998999999995,0),
    (0,1999999999998), (1989998998999,0), (1999999998988,0), (0,1999899999999), (8998999999990,0),
    (899999999998,0), (0,3999999999888), (999999979999,0), (4589999999998,1999999999998), (0,6999999999975),
    (2799999999988,0), (899899999999,0), (0,1999999999998), (899989999999,0), (19999999998880,0),
    (0,1999998999999), (999899999998,0), (1898899999999,0), (0,3998999999988), (2999999999995,0),
    (1899999899998,0), (0,1999999999989), (1999999999888,0), (899989999999,0), (0,9999999999990),
    (899899999999,0), (1999989999988,0), (0,1999999999899), (1998899999998,0), (4998999998995,0),
    (0,4999999989888), (1979999999998,0), (998999999998,0), (0,999999999999), (79999999999900,0),
    (898999999999,0), (0,2899999999998), (999999999889,0), (3899999999896,0), (0,4999999999995),
    (1979999999998,0), (999999899899,0), (0,3899999999988), (1988999999998,0), (8899999999990,0),
    (0,999999999999), (2999989999888,0), (999997999999,0), (0,3899999998998), (4999998999895,0),
    (2899989999988,0), (0,999999999999), (1998999999988,0), (989999999989,0), (0,29999999999880),
    (988999999999,0), (1989999999898,0), (0,2998899999999), (2999999998996,0), (5999999999875,0),
    (0,1999999999998), (999998999998,0), (2999999989888,0), (0,1998999999999), (8998999999990,0),
    (799999999999,0), (0,3999999999996), (1899899999998,0), (1998999999898,0), (0,4999999999995),
    (3899989999888,0), (999999979999,0), (0,2999989999998), (1999889999899,0), (9989999999980,0),
    (0,2989899999999), (899999999998,0), (899899999999,0), (0,3999999999888), (3999989999995,0),
    (2889999899998,0), (0,2998989999999), (4599999999988,3999999999996), (989999999998,0), (0,49999999999950),
    (899899999999,0), (3998999998888,0), (0,2899999999998), (998999999998,0)]
    (by decide +kernel) (by decide) j last miss

set_option synthInstance.maxSize 600 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma row109 (j : ℕ) (last : (Nat.digits 10 (a (j+2))).sum + 1 = 113)
    (miss : ∀ i ≤ j, (Nat.digits 10 (a (i+1))).sum + 1 ≠ 109 ∧
      (Nat.digits 10 (a (i+1))).sum + 1 ≠ 113) :
    j+1 < 10^17 ∧ ∃ z, ((Nat.digits 10 (a (j+1))).sum+1, z) ∈ ([] : List (ℕ × ℕ)) ∧
      a (j+2) ≤ z := by
  exact window 109 113 17 999999999999 154 1 [] [
    (999999999999,0), (1999999999998,0), (999999999999,0), (2999999999988,0), (4999999999995,0),
    (1999999999998,0), (999999999999,0), (3999999999888,0), (999999999999,0), (9999999999990,0),
    (999999999999,0), (2999999999988,0), (999999999999,0), (1999999999998,0), (4999999999995,0),
    (3999999999888,0), (2899999999998,0), (1999999999998,0), (2899999989999,0), (19999999999980,0),
    (999999999999,0), (1999999999998,0), (1999899999999,0), (3999999999888,0), (6999999999975,0),
    (1999999999998,0), (999999999999,0), (3998999999988,0), (1999999999989,0), (9999999999990,0),
    (1999999999899,0), (4999999989888,0), (999999999999,0), (2899999999998,0), (4999999999995,0),
    (2999999999988,0), (999999999999,0), (3899999998998,0), (999999999999,0), (29999999999880,0),
    (2998899999999,0), (1999999999998,0), (1998999999999,0), (3999999999996,0), (4999999999995,0),
    (2999989999998,0), (2989899999999,0), (3999999999888,0), (2998989999999,0), (49999999999950,0),
    (2899999999998,0), (3999999999996,0), (2999999998998,0), (1999999999998,0), (4999999999995,0),
    (4899999999888,0), (2899999989999,0), (3898999999998,0), (2999998998999,0), (19999999999980,0),
    (2999998998999,0), (2999999999988,0), (999999999999,0), (4999999989888,0), (4999999999995,0),
    (1999999999998,0), (2899999899999,0), (3999999899988,0), (1999899999999,0), (9999999999990,0),
    (2998899999999,0), (3999999999888,0), (3889999899999,0), (1999999999998,0), (6999999999975,0),
    (4889999999988,0), (999999999999,0), (1999999999998,0), (2889999999999,0), (39999999998880,0),
    (1999998999999,0), (5997799999998,0), (2999998998999,0), (3998999999988,0), (5999989999995,0),
    (3899999989998,0), (1999999999989,0), (4999999999896,0), (3989989899999,0), (9999999999990,0),
    (999999999999,0), (4899999999888,0), (1999999999899,0), (3899999999988,0), (5998999999995,0),
    (4999999989888,0), (2989999999899,0), (3889999999998,0), (999999999999,0), (99999999999900,0),
    (999999999999,0), (2899999999998,0), (3989899899999,0), (4999989999888,0), (4999999999995,0),
    (2999999998998,0), (3799999899999,0), (3899999999988,0), (3799999999989,0), (9999999999990,0),
    (999999999999,0), (4899999999888,0), (3898899999999,0), (3899999998998,0), (6899999989995,0),
    (4989999989988,0), (999999999999,0), (3998999899998,0), (3897999999999,0), (29999999999880,0),
    (1999999999899,0), (3999989899998,0), (2998899999999,0), (2999999999988,0), (7999999999875,0),
    (1999999999998,0), (2999999999988,0), (4999999989888,0), (1998999999999,0), (9999999999990,0),
    (2999999999898,0), (3999999999996,0), (2899999989999,0), (3998999999988,0), (4999999999995,0),
    (4999999989888,0), (2999988999999,0), (2999989999998,0), (3998899998999,0), (19999999999980,0),
    (2989899999999,0), (3999999989988,0), (999999999999,0), (3999999999888,0), (6899989999995,0),
    (4997998999998,0), (2998989999999,0), (3999999999996,0), (1999899999999,0), (49999999999950,0),
    (3999899799999,0), (4998999999888,0), (2899999999998,0), (1999999999998,0)]
    (by decide +kernel) (by decide) j last miss

def H1 : Prop :=
  ∀ p q j : ℕ,
    let D := fun i => (Nat.digits 10 (a (i+1))).sum + 1
    let y := a (j+2)
    ((p = 59 ∧ q = 61 ∧ j+1 < 10^11 ∧
        ∃ z, (D j,z) ∈ [
          (3,6999999), (6,7999998), (12,8999988), (15,19999995), (19,6999999),
          (21,8899989), (24,9999888), (30,69999990), (33,33999999), (37,9879999),
          (39,8799999), (42,9899988), (46,7999998), (48,9999888), (51,8799999),
          (57,6999999), (58,7999998), (60,79999980)] ∧ y ≤ z) ∨
      (p = 71 ∧ q = 73 ∧ j+1 < 10^12 ∧
        ∃ z, (D j,z) ∈ [
          (3,99999999), (6,199999998), (9,99999999), (12,299999988), (15,499999995),
          (18,199999998), (21,189999999), (24,399999888), (27,189999999), (30,999999990),
          (33,99999999), (36,299999988), (39,199899999), (42,299989998), (45,499999995),
          (48,399999888), (49,189999999), (51,199998999), (54,298999998), (57,298999998),
          (60,1999999980), (63,189999999), (66,199999998), (69,279999999), (72,399999888)] ∧ y ≤ z)) →
    D (j+1) = q → (∀ i ≤ j, D i ≠ q) →
    (∀ u, 0 < u → u < y → D j ∣ u →
      (Nat.digits 10 u).sum+1 ≠ p ∧ (Nat.digits 10 u).sum+1 ≠ q) →
    ∃ i ≤ j, D i = p

def H2 : Prop :=
  ∀ p q j : ℕ,
    let D := fun i => (Nat.digits 10 (a (i+1))).sum + 1
    let y := a (j+2)
    ((p = 89 ∧ q = 97 ∧ j+1 < 10^15 ∧
        ∃ z, (D j,z) ∈ [
          (3,69999999999), (6,79999999998), (12,89999999988), (15,199999999995), (21,79989999999),
          (24,99999999888), (30,699999999990), (33,339999999999), (39,79989999999), (42,88999999998),
          (48,99999999888), (51,79999999899), (57,88999999899), (60,799999999980), (66,349999999998),
          (69,88999999899), (75,399999999975), (78,88999999998), (84,189998999988), (87,78999999999)] ∧ y ≤ z)) →
    D (j+1) = q → (∀ i ≤ j, D i ≠ q) →
    (∀ u, 0 < u → u < y → D j ∣ u →
      (Nat.digits 10 u).sum+1 ≠ p ∧ (Nat.digits 10 u).sum+1 ≠ q) →
    ∃ i ≤ j, D i = p

def H3 : Prop :=
  ∀ p q j : ℕ,
    let D := fun i => (Nat.digits 10 (a (i+1))).sum + 1
    let y := a (j+2)
    ((p = 101 ∧ q = 103 ∧ j+1 < 10^16 ∧
        ∃ z, (D j,z) ∈ [
          (3,399999999999), (6,499999999998), (12,599999999988), (15,799999999995), (21,499989999999),
          (24,699999999888), (30,3999999999990), (33,669999999999), (37,777999999999), (39,599898999999),
          (42,689998999998), (48,699999999888), (51,499999998999), (57,499999998999), (60,4999999999980),
          (62,499999999998), (66,679999999998), (69,598999899999), (74,778999999998), (75,999999999975),
          (78,599899999998), (84,699899999988), (87,598998999999), (93,499999999998), (96,799999989888),
          (102,599899999998)] ∧ y ≤ z)) →
    D (j+1) = q → (∀ i ≤ j, D i ≠ q) →
    (∀ u, 0 < u → u < y → D j ∣ u →
      (Nat.digits 10 u).sum+1 ≠ p ∧ (Nat.digits 10 u).sum+1 ≠ q) →
    ∃ i ≤ j, D i = p

def H4 : Prop :=
  ∀ p q j : ℕ,
    let D := fun i => (Nat.digits 10 (a (i+1))).sum + 1
    let y := a (j+2)
    ((p = 107 ∧ q = 109 ∧ j+1 < 10^17 ∧
        ∃ z, (D j,z) ∈ [
          (3,999999999999), (6,1999999999998), (9,999999999999), (12,2999999999988), (15,4999999999995),
          (18,1999999999998), (21,999999999999), (24,3999999999888), (27,999999999999), (30,9999999999990),
          (33,999999999999), (36,2999999999988), (37,999999999999), (39,999999999999), (42,1999999999998),
          (45,4999999999995), (48,3999999999888), (51,2899999999998), (54,1999999999998), (57,2899999989999),
          (60,19999999999980), (63,999999999999), (66,1999999999998), (69,1999899999999), (72,3999999999888),
          (74,1999999999998), (75,6999999999975), (78,1999999999998), (81,1999998999999), (84,3998999999988),
          (87,1999999999989), (90,9999999999990), (93,1999999999899), (96,4999999989888), (99,999999999999),
          (102,2899999999998), (105,4999999999995), (108,3899999999988)] ∧ y ≤ z)) →
    D (j+1) = q → (∀ i ≤ j, D i ≠ q) →
    (∀ u, 0 < u → u < y → D j ∣ u →
      (Nat.digits 10 u).sum+1 ≠ p ∧ (Nat.digits 10 u).sum+1 ≠ q) →
    ∃ i ≤ j, D i = p

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 p q i _ lo hp hq h top gap last first
  cases i with
  | zero =>
    have hx : a 1 = 1 := x0
    rw [hx] at last
    have two : (Nat.digits 10 1).sum + 1 = 2 := by decide
    omega
  | succ j =>
    let D := fun i => (Nat.digits 10 (a (i+1))).sum + 1
    change D (j+1) = q at last
    have first' (i : ℕ) (hi : i ≤ j) : D i ≠ q := first i (Nat.lt_succ_of_le hi)
    by_contra bad
    have failure : ¬ ∃ i ≤ j, D i = p := by
      rintro ⟨i, hi, eq⟩
      exact bad ⟨i, Nat.lt_succ_of_le hi, eq⟩
    have miss (i : ℕ) (hi : i ≤ j) : D i ≠ p ∧ D i ≠ q :=
      ⟨fun e => failure ⟨i, hi, e⟩, first' i hi⟩
    have minimal (u : ℕ) (hu : 0 < u) (lt : u < a (j+2)) (dvd : D j ∣ u) :
        (Nat.digits 10 u).sum+1 ≠ p ∧ (Nat.digits 10 u).sum+1 ≠ q := by
      by_cases used : ∃ i ≤ j, a (i+1) = u
      · obtain ⟨i, hi, rfl⟩ := used
        exact miss i hi
      exact False.elim ((Nat.not_le_of_lt lt)
        (greedyLe (k := j) ⟨hu, fun i hi eq => used ⟨i, hi, eq⟩, dvd⟩))
    rcases small_pairs p q lo hp hq h top gap with
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · obtain ⟨_, z, hz, _⟩ := row23 j last miss
      exact List.not_mem_nil hz
    · obtain ⟨i, hi, eq⟩ := first29 (j+1) last
      exact failure ⟨i, Nat.le_of_lt_succ hi, eq⟩
    · obtain ⟨i, hi, eq⟩ := first31 (j+1) last
      exact failure ⟨i, Nat.le_of_lt_succ hi, eq⟩
    · obtain ⟨_, z, hz, _⟩ := row37 j last miss
      exact List.not_mem_nil hz
    · obtain ⟨i, hi, eq⟩ := first41 (j+1) last
      exact failure ⟨i, Nat.le_of_lt_succ hi, eq⟩
    · obtain ⟨_, z, hz, _⟩ := row43 j last miss
      exact List.not_mem_nil hz
    · obtain ⟨_, z, hz, _⟩ := row47 j last miss
      exact List.not_mem_nil hz
    · obtain ⟨_, z, hz, _⟩ := row53 j last miss
      exact List.not_mem_nil hz
    · exact failure (h1 59 61 j (Or.inl ⟨rfl, rfl, row59 j last miss⟩) last first' minimal)
    · obtain ⟨_, z, hz, _⟩ := row61 j last miss
      exact List.not_mem_nil hz
    · obtain ⟨_, z, hz, _⟩ := row67 j last miss
      exact List.not_mem_nil hz
    · exact failure (h1 71 73 j (Or.inr ⟨rfl, rfl, row71 j last miss⟩) last first' minimal)
    · obtain ⟨_, z, hz, _⟩ := row73 j last miss
      exact List.not_mem_nil hz
    · obtain ⟨_, z, hz, _⟩ := row79 j last miss
      exact List.not_mem_nil hz
    · obtain ⟨_, z, hz, _⟩ := row83 j last miss
      exact List.not_mem_nil hz
    · exact failure (h2 89 97 j ⟨rfl, rfl, row89 j last miss⟩ last first' minimal)
    · obtain ⟨_, z, hz, _⟩ := row97 j last miss
      exact List.not_mem_nil hz
    · exact failure (h3 101 103 j ⟨rfl, rfl, row101 j last miss⟩ last first' minimal)
    · obtain ⟨_, z, hz, _⟩ := row103 j last miss
      exact List.not_mem_nil hz
    · exact failure (h4 107 109 j ⟨rfl, rfl, row107 j last miss⟩ last first' minimal)
    · obtain ⟨_, z, hz, _⟩ := row109 j last miss
      exact List.not_mem_nil hz

end OMA.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
