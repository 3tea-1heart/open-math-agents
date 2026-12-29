import OMAReductions.R_arxiv_1807_00908_R1
import Mathlib

-- Reduction arxiv-1807.00908.R1.H1.R2 of step arxiv-1807.00908.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_arxiv_1807_00908_R1_H1_R2

open OMA.S_arxiv_1807_00908

-- Group an odd step with the two halvings that it forces. For either
-- sign count visits with value greater than 1, ignoring the unit cycle.
-- If both counts are at most 13*t in 50*t grouped steps, there is a
-- strict descent within 150*t original steps. Indeed, before descent an
-- odd step grows by at most 11/6 and an even step halves the value.
--
-- The filter takes one block long enough to include the start. The proof
-- of block_certificate bounds the fraction that fails this first test
-- by 2*(99/100)^t, using exact sums on arithmetic progressions. Each
-- occurrence contributes 39 to a product and each other step 37.
-- This gives a finite-block estimate, without any independence assumption
-- on the digits of an individual orbit. The remaining hypotheses concern
-- the two signs separately on those exceptional inputs. The positive
-- sign only needs a subsequence. Both statements are open here.
--
-- Smaller predecessors suffice on a further ten classes modulo 49.
-- The lemma unbounded_run also shows why taking a fixed number of
-- extra steps for every input cannot settle the question.

-- On starts passing the exceptional-set filter, the positive-sign
-- count is low on arbitrarily long prefixes of length a multiple of 50.
def H1 : Prop :=
  let g := fun x : ℕ =>
    if x % 4 = 1 then (7*x+1)/4 else if x % 4 = 3 then (7*x-1)/4 else x/2
  let h := fun s k x : ℕ => ∑ i ∈ Finset.range k,
    if 1 < g^[i] x ∧ g^[i] x % 4 = s then 1 else 0
  ∀ n : ℕ, n % 128 ∈ ({3,11,19,27,35,43,67,75,83,91,99,107} : Finset ℕ) →
    ¬(n%7 = 5 ∨ n%49 = 9 ∨ n%49 = 29 ∨ n%49 = 41) →
    let r := Nat.log (4^50) n + 1
    (13*r < h 1 (50*r) n ∨ 13*r < h 3 (50*r) n) →
    ∀ M : ℕ, ∃ t ≥ M, h 1 (50*t) n ≤ 13*t

-- The negative-sign count is low on all sufficiently long such prefixes.
def H2 : Prop :=
  let g := fun x : ℕ =>
    if x % 4 = 1 then (7*x+1)/4 else if x % 4 = 3 then (7*x-1)/4 else x/2
  let h := fun s k x : ℕ => ∑ i ∈ Finset.range k,
    if 1 < g^[i] x ∧ g^[i] x % 4 = s then 1 else 0
  ∀ n : ℕ, n % 128 ∈ ({3,11,19,27,35,43,67,75,83,91,99,107} : Finset ℕ) →
    ¬(n%7 = 5 ∨ n%49 = 9 ∨ n%49 = 29 ∨ n%49 = 41) →
    let r := Nat.log (4^50) n + 1
    (13*r < h 1 (50*r) n ∨ 13*r < h 3 (50*r) n) →
    ∃ M : ℕ, ∀ t ≥ M, h 3 (50*t) n ≤ 13*t

section Signed

variable (g : ℕ → ℕ)
  (rule : ∀ n, g n =
    if n % 4 = 1 then (7*n+1)/4 else if n % 4 = 3 then (7*n-1)/4 else n/2)
  (h : ℕ → ℕ → ℕ → ℕ)
  (base : ∀ s x, h s 0 x = 0)
  (recH : ∀ s k x, h s (k+1) x =
    (if 1 < x ∧ x % 4 = s then 1 else 0) + h s k (g x))

include rule in
theorem group_step (x : ℕ) :
    g x = f x ∨ g x = f^[3] x := by
  rw [rule]
  by_cases he : x % 2 = 0
  · left
    unfold f
    split_ifs <;> omega
  · right
    change _ = f (f (f x))
    have half : ∀ y, y % 2 = 0 → f y = y / 2 := by
      intro y hy
      unfold f
      split_ifs <;> omega
    rw [half (f (f x)), half (f x)]
    all_goals simp only [f]; split_ifs <;> omega

include rule in
theorem group_path (x k : ℕ) :
    ∃ i ≤ 3*k, f^[i] x = g^[k] x := by
  induction k with
  | zero => exact ⟨0, by decide, rfl⟩
  | succ k ih =>
    obtain ⟨i,hi,e⟩ := ih
    rw [Function.iterate_succ_apply', ← e]
    rcases group_step g rule (f^[i] x) with a | a
    · exact ⟨1+i,by omega,by rw [Function.iterate_add_apply,a]; rfl⟩
    · exact ⟨3+i,by omega,by rw [Function.iterate_add_apply,a]⟩

include rule base recH in
theorem growth (x k : ℕ) (stay : ∀ i ≤ k, 3 ≤ g^[i] x) :
    let d := h 1 k x + h 3 k x
    2^k * 3^d * g^[k] x ≤ 11^d * x := by
  induction k generalizing x with
  | zero => simp [base]
  | succ k ih =>
    have large : 3 ≤ x := stay 0 (by omega)
    have up := ih (g x) (by
      intro j hj
      rw [← Function.iterate_succ_apply]
      exact stay _ (by omega))
    let d := h 1 k (g x) + h 3 k (g x)
    change 2^k * 3^d * g^[k] (g x) ≤ 11^d * g x at up
    dsimp only
    rw [Function.iterate_succ_apply]
    by_cases even : x % 2 = 0
    · have count : h 1 (k+1) x + h 3 (k+1) x = d := by
        unfold d
        rw [recH, recH, if_neg (by omega), if_neg (by omega)]
        omega
      have shrink : 2 * g x ≤ x := by rw [rule]; split_ifs <;> omega
      rw [count, pow_succ]
      calc
        _ = 2 * (2^k * 3^d * g^[k] (g x)) := by ring
        _ ≤ 2 * (11^d * g x) := Nat.mul_le_mul_left _ up
        _ = 11^d * (2 * g x) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ shrink
    · have count : h 1 (k+1) x + h 3 (k+1) x = d + 1 := by
        unfold d
        rw [recH, recH]
        split_ifs <;> omega
      have expand : 6 * g x ≤ 11 * x := by rw [rule]; split_ifs <;> omega
      rw [count, pow_succ, pow_succ, pow_succ]
      calc
        _ = 6 * (2^k * 3^d * g^[k] (g x)) := by ring
        _ ≤ 6 * (11^d * g x) := Nat.mul_le_mul_left _ up
        _ = 11^d * (6 * g x) := by ring
        _ ≤ 11^d * (11 * x) := Nat.mul_le_mul_left _ expand
        _ = _ := by ring


theorem under_budget (t d : ℕ) (pos : 0 < t) (cap : d ≤ 26*t) :
    11^d < 2^(50*t)*3^d := by
  have full : 11^(26*t) < 2^(50*t)*3^(26*t) := by
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) pos.ne'
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le cap
  rw [ha, pow_add, pow_add, ← mul_assoc] at full
  apply Nat.lt_of_mul_lt_mul_right (a := 3^a)
  exact lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ 11) a)) full

include rule base recH in
theorem signed_drop (x t : ℕ) (large : 3 ≤ x) (pos : 0 < t)
    (plus : h 1 (50*t) x ≤ 13*t) (minus : h 3 (50*t) x ≤ 13*t) :
    ∃ j ≤ 150*t, f^[j] x < x := by
  by_contra! fail
  have stay : ∀ i ≤ 50*t, x ≤ g^[i] x := by
    intro i hi
    obtain ⟨j,b,r⟩ := group_path g rule x i
    rw [← r]
    exact fail j (by omega)
  let d := h 1 (50*t) x + h 3 (50*t) x
  have lt := under_budget t d pos (by unfold d; omega)
  have bound := growth g rule h base recH x (50*t) (fun i hi => large.trans (stay i hi))
  exact (Nat.not_lt_of_ge bound) (lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right lt (by omega : 0 < x))
    (Nat.mul_le_mul_left _ (stay _ le_rfl)))

theorem parity_split (L : ℕ) (F : ℕ → ℕ) :
    (∑ q ∈ Finset.range (2*L), F q) =
    (∑ q ∈ Finset.range L, F (2*q)) + ∑ q ∈ Finset.range L, F (2*q+1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    omega

include base recH in
theorem hits_le (s k x : ℕ) : h s k x ≤ k := by
  induction k generalizing x with
  | zero => simp [base]
  | succ k ih =>
    rw [recH]
    have := ih (g x)
    split <;> omega

variable (W : ℕ → ℕ → ℕ → ℕ)
  (weight : ∀ s k x, W s k x = 39^(h s k x) * 37^(k-h s k x))

include base recH weight in
theorem weight_step (s k x : ℕ) :
    W s (k+1) x ≤ (if x%4 = s then 39 else 37) * W s k (g x) := by
  rw [weight,weight,recH]
  have bound := hits_le g h base recH s k (g x)
  split
  next hit =>
    rw [if_pos hit.2, show k+1-(1+h s k (g x)) = k-h s k (g x) by omega, pow_add]
    ring_nf
    exact le_rfl
  next miss =>
    rw [zero_add, show k+1-h s k (g x) = k-h s k (g x)+1 by omega, pow_succ]
    calc
      _ = 37 * (39^h s k (g x) * 37^(k-h s k (g x))) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by split <;> decide)


-- The moment is bounded over every full block of an odd-step progression.
-- Its two even residue classes contribute 74 and its odd classes 39 + 37.
section Block

variable (s k : ℕ) (sign : s = 1 ∨ s = 3)
  (prev : ∀ a b : ℕ, a%2 = 1 →
    (∑ q ∈ Finset.range (4^k), W s k (a*q+b)) ≤ 150^k)
  (ws : ∀ x : ℕ, W s (k+1) x ≤ (if x%4 = s then 39 else 37) * W s k (g x))

include rule sign prev ws in
theorem even_lane (a b : ℕ) (ha : a%2 = 1) (hb : b%2 = 0) :
    (∑ q ∈ Finset.range (2*4^k), W s (k+1) (2*a*q+b)) ≤ 74*150^k := by
  have point (q : ℕ) : W s (k+1) (2*a*q+b) ≤ 37 * W s k (a*q+b/2) := by
    have eq : g (2*a*q+b) = a*q+b/2 := by
      rw [rule, mul_assoc]
      split_ifs <;> omega
    have t := ws (2*a*q+b)
    rw [eq,if_neg (by rw [mul_assoc]; omega)] at t
    exact t
  have both : (∑ q ∈ Finset.range (2*4^k), W s k (a*q+b/2)) ≤ 2*150^k := by
    rw [two_mul, Finset.sum_range_add, two_mul]
    apply Nat.add_le_add (prev _ _ ha)
    convert prev a (a*4^k+b/2) ha using 1
    apply Finset.sum_congr rfl
    intro q _
    ring_nf
  calc
    _ ≤ ∑ q ∈ Finset.range (2*4^k), 37 * W s k (a*q+b/2) :=
      Finset.sum_le_sum (fun q _ => point q)
    _ = 37 * (∑ q ∈ Finset.range (2*4^k), W s k (a*q+b/2)) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := by omega

include rule prev ws in
theorem odd_quarter (a b : ℕ) (ha : a%2 = 1) (hb : b%2 = 1) :
    (∑ q ∈ Finset.range (4^k), W s (k+1) (4*a*q+b)) ≤
      (if b%4 = s then 39 else 37) * 150^k := by
  let c : ℕ := if b%4 = s then 39 else 37
  have point (q : ℕ) : W s (k+1) (4*a*q+b) ≤ c * W s k (7*a*q+g b) := by
    have eq : g (4*a*q+b) = 7*a*q+g b := by
      rw [rule,rule,mul_assoc,mul_assoc]
      split_ifs <;> omega
    have t := ws (4*a*q+b)
    rw [eq, show (4*a*q+b)%4 = b%4 by rw [mul_assoc]; omega] at t
    exact t
  calc
    _ ≤ ∑ q ∈ Finset.range (4^k), c * W s k (7*a*q+g b) :=
      Finset.sum_le_sum (fun q _ => point q)
    _ = c * (∑ q ∈ Finset.range (4^k), W s k (7*a*q+g b)) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (prev _ _ (by omega))

include rule sign prev ws in
theorem odd_lane (a b : ℕ) (ha : a%2 = 1) (hb : b%2 = 1) :
    (∑ q ∈ Finset.range (2*4^k), W s (k+1) (2*a*q+b)) ≤ 76*150^k := by
  rw [parity_split]
  simp only [show ∀ q, 2*a*(2*q)+b = 4*a*q+b by intro q; ring,
    show ∀ q, 2*a*(2*q+1)+b = 4*a*q+(2*a+b) by intro q; ring]
  have l := odd_quarter g rule W s k prev ws a b ha hb
  have r := odd_quarter g rule W s k prev ws a (2*a+b) ha (by omega)
  split_ifs at l r <;> omega

end Block

include rule base recH weight in
theorem uniform_moment (s k : ℕ) (sign : s = 1 ∨ s = 3) :
    ∀ a b : ℕ, a%2 = 1 → (∑ q ∈ Finset.range (4^k), W s k (a*q+b)) ≤ 150^k := by
  induction k with
  | zero =>
    intro a b ha
    simp [weight,base]
  | succ k ih =>
    intro a b ha
    rw [show 4^(k+1) = 2*(2*4^k) by ring, parity_split]
    simp only [show ∀ q, a*(2*q)+b = 2*a*q+b by intro q; ring,
      show ∀ q, a*(2*q+1)+b = 2*a*q+(a+b) by intro q; ring]
    have ws := weight_step g h base recH W weight s k
    have e := even_lane g rule W s k sign ih ws a
    have o := odd_lane g rule W s k sign ih ws a
    rw [pow_succ]
    by_cases be : b%2 = 0
    · have left := e b ha be
      have right := o (a+b) ha (by omega)
      omega
    · have left := o b ha (by omega)
      have right := e (a+b) ha (by omega)
      omega


include base recH weight in
theorem price (s t x : ℕ) (excess : 13*t < h s (50*t) x) :
    (39^13 * 37^37)^t ≤ W s (50*t) x := by
  have bound := hits_le g h base recH s (50*t) x
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le excess.le
  have parts : 37*t = d + (50*t - h s (50*t) x) := by omega
  rw [weight, mul_pow, ← pow_mul, ← pow_mul, parts, pow_add]
  rw [eq]
  rw [pow_add, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) d))

include rule base recH weight in
theorem rare (a b t : ℕ) (ha : a%2 = 1) :
    ((Finset.range (4^(50*t))).filter (fun q =>
      13*t < h 1 (50*t) (a*q+b) ∨ 13*t < h 3 (50*t) (a*q+b))).card *
      (39^13 * 37^37)^t ≤ 2 * (150^50)^t := by
  let F := fun q => W 1 (50*t) (a*q+b) + W 3 (50*t) (a*q+b)
  let U := Finset.range (4^(50*t))
  let E := U.filter fun q =>
    13*t < h 1 (50*t) (a*q+b) ∨ 13*t < h 3 (50*t) (a*q+b)
  have point (q) (hq : q ∈ E) : (39^13 * 37^37)^t ≤ F q := by
    rcases (Finset.mem_filter.mp hq).2 with left | right
    · exact le_trans (price g h base recH W weight 1 t _ left) (Nat.le_add_right ..)
    · exact le_trans (price g h base recH W weight 3 t _ right) (Nat.le_add_left ..)
  calc
    _ = ∑ _q ∈ E, (39^13 * 37^37)^t := by simp [E,U]
    _ ≤ ∑ q ∈ E, F q := Finset.sum_le_sum point
    _ ≤ ∑ q ∈ U, F q := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ _ := by
      unfold F U
      rw [Finset.sum_add_distrib, two_mul, ← pow_mul]
      exact Nat.add_le_add
        (uniform_moment g rule h base recH W weight 1 _ (Or.inl rfl) a b ha)
        (uniform_moment g rule h base recH W weight 3 _ (Or.inr rfl) a b ha)

end Signed


theorem fraction_bound (m t : ℕ)
    (cost : m * (39^13 * 37^37)^t ≤ 2 * (150^50)^t) :
    100^t * m ≤ 2 * 99^t * 4^(50*t) := by
  have gap : (100 : ℕ)*150^50 ≤ 99*4^50*(39^13*37^37) := by decide
  have sub := Nat.pow_le_pow_left gap t
  rw [mul_pow, mul_pow, mul_pow 99, ← pow_mul 4] at sub
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ((39:ℕ)^13*37^37)^t by positivity)
  calc
    _ = 100^t * (m * (39^13 * 37^37)^t) := by rw [mul_assoc]
    _ ≤ 100^t * (2 * (150^50)^t) := Nat.mul_le_mul_left _ cost
    _ = 2 * (100^t * (150^50)^t) := by ring
    _ ≤ _ := by
      rw [mul_assoc 2 (99^t), mul_assoc 2]
      exact Nat.mul_le_mul_left _ sub

-- All but an exponentially small fraction of any odd-step progression
-- in a block of length 4^(50*t) pass the signed test and descend.
theorem block_certificate (a b t : ℕ) (ha : a%2 = 1) (ht : 0 < t) :
  let g := fun x : ℕ =>
    if x % 4 = 1 then (7*x+1)/4 else if x % 4 = 3 then (7*x-1)/4 else x/2
  let h := fun s k x : ℕ => ∑ i ∈ Finset.range k,
    if 1 < g^[i] x ∧ g^[i] x % 4 = s then 1 else 0
  let E := (Finset.range (4^(50*t))).filter fun q =>
    13*t < h 1 (50*t) (a*q+b) ∨ 13*t < h 3 (50*t) (a*q+b)
  100^t * E.card ≤ 2 * 99^t * 4^(50*t) ∧
    ∀ q < 4^(50*t), 3 ≤ a*q+b → q ∉ E → ∃ j ≤ 150*t, f^[j] (a*q+b) < a*q+b := by
  intro g h E
  have rule : ∀ x, g x =
      if x % 4 = 1 then (7*x+1)/4 else if x % 4 = 3 then (7*x-1)/4 else x/2 :=
    fun _ => rfl
  have base : ∀ s x, h s 0 x = 0 := by simp [h]
  have recH : ∀ s k x, h s (k+1) x =
      (if 1 < x ∧ x % 4 = s then 1 else 0) + h s k (g x) := by
    intro s k x
    dsimp only [h]
    rw [Finset.sum_range_succ', add_comm]
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply]
    rfl
  constructor
  · apply fraction_bound
    exact rare g rule h base recH
      (fun s k x => 39^(h s k x) * 37^(k-h s k x)) (fun _ _ _ => rfl) a b t ha
  · intro q hq large good
    have ok : ¬(13*t < h 1 (50*t) (a*q+b) ∨ 13*t < h 3 (50*t) (a*q+b)) :=
      fun bad => good (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,bad⟩)
    exact signed_drop g rule h base recH _ t large ht (by omega) (by omega)

-- A fixed bound on the stopping time cannot work, even within class 43.
theorem minus_run (k x q : ℕ) (eq : 3*x = 4^k*q+1) :
    ∀ j ≤ 3*k, x ≤ f^[j] x := by
  induction k generalizing x q with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rw [pow_succ', mul_assoc] at eq
    have step : f x = 7*x-1 := by
      unfold f
      split_ifs <;> omega
    have two : f^[2] x = (7*x-1)/2 := by
      change f (f x) = _
      rw [step]
      unfold f
      split_ifs <;> omega
    have three : f^[3] x = (7*x-1)/4 := by
      change f (f^[2] x) = _
      rw [two]
      unfold f
      split_ifs <;> omega
    have next : 3 * f^[3] x = 4^k * (7*q) + 1 := by
      rw [three, mul_left_comm (4^k) 7]
      omega
    intro j hj
    by_cases h : 3 ≤ j
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h
      rw [hu, add_comm, Function.iterate_add_apply]
      exact le_trans (by rw [three]; omega) (ih _ _ next u (by omega))
    · interval_cases j
      · exact le_rfl
      · change x ≤ f x
        omega
      · omega

theorem unbounded_run (k : ℕ) :
    ∃ x : ℕ, x % 128 = 43 ∧ ∀ j ≤ 3*k, x ≤ f^[j] x := by
  have witness : ∃ x : ℕ, x%128 = 43 ∧ 3*x = 4^k*128+1 := by
    induction k with
    | zero => exact ⟨43, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨x,hx,v⟩ := ih
      rw [pow_succ', mul_assoc]
      exact ⟨4*x-1,by omega,by omega⟩
  obtain ⟨x,hx,v⟩ := witness
  exact ⟨x,hx,minus_run k x 128 v⟩


-- Related inverse edges occur in @lettucrisp's root reduction R2.
-- For strict descent one must also preserve the old threshold until
-- the path joins the new input. These predecessors remain in H1.
theorem transport_drop (b x y : ℕ) (large : b ≤ x) (step : f x = y)
    (d : ∃ j, f^[j] x < b) : ∃ j, f^[j] y < b := by
  obtain ⟨_ | j, hj⟩ := d
  · exact False.elim ((Nat.not_lt_of_le large) hj)
  · rw [Function.iterate_succ_apply,step] at hj
    exact ⟨j,hj⟩

theorem halve_drop (b x : ℕ) (large : b ≤ x)
    (d : ∃ j, f^[j] (2*x) < b) : ∃ j, f^[j] x < b :=
  transport_drop b (2*x) x (by omega) (by unfold f; split_ifs <;> omega) d

theorem quarter_drop (b x y : ℕ) (large : b ≤ x) (dst : b ≤ y) (step : f x = 4*y)
    (d : ∃ j, f^[j] x < b) : ∃ j, f^[j] y < b := by
  rw [show 4*y = 2*(2*y) by omega] at step
  exact halve_drop b y dst (halve_drop b (2*y) (by omega)
    (transport_drop b x _ large step d))

theorem previous (n : ℕ) (low : n%8 = 3)
    (back : n%7 = 5 ∨ n%49 = 9 ∨ n%49 = 29 ∨ n%49 = 41) :
    ∃ m < n, m%128 ∈ ({3,11,19,27,35,43,67,75,83,91,99,107} : Finset ℕ) ∧
      ((∃ j, f^[j] m < m) → ∃ j, f^[j] n < m) := by
  rcases back with v | v | v | v
  · obtain ⟨t,rfl⟩ : ∃ t, n = 56*t+19 := ⟨n/56, by omega⟩
    refine ⟨32*t+11,by omega,?_,quarter_drop _ _ _ le_rfl (by omega) ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · unfold f
      split_ifs <;> omega
  · obtain ⟨t,rfl⟩ : ∃ t, n = 392*t+107 := ⟨n/392, by omega⟩
    refine ⟨128*t+35, by omega, ?_, ?_⟩
    · rw [show (128*t+35)%128 = 35 by omega]
      decide
    intro d
    have a := quarter_drop _ _ (224*t+61) le_rfl (by omega)
      (by unfold f; split_ifs <;> omega) d
    exact quarter_drop _ _ _ (by omega) (by omega) (by unfold f; split_ifs <;> omega) a
  · obtain ⟨t,rfl⟩ : ∃ t, n = 392*t+323 := ⟨n/392, by omega⟩
    refine ⟨256*t+211, by omega, ?_, ?_⟩
    · rw [show (256*t+211)%128 = 83 by omega]
      decide
    intro d
    have a := quarter_drop _ _ (448*t+369) le_rfl (by omega)
      (by unfold f; split_ifs <;> omega) d
    apply halve_drop _ _ (by omega)
    exact quarter_drop _ _ _ (by omega) (by omega) (by unfold f; split_ifs <;> omega) a
  · obtain ⟨t,rfl⟩ : ∃ t, n = 392*t+139 := ⟨n/392, by omega⟩
    refine ⟨256*t+91, by omega, ?_, ?_⟩
    · rw [show (256*t+91)%128 = 91 by omega]
      decide
    intro d
    have a := quarter_drop _ _ (448*t+159) le_rfl (by omega)
      (by unfold f; split_ifs <;> omega) d
    apply halve_drop _ _ (by omega)
    exact quarter_drop _ _ _ (by omega) (by omega) (by unfold f; split_ifs <;> omega) a

theorem main : H1 → H2 → OMA.R_arxiv_1807_00908_R1.H1 := by
  intro plus minus n
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro residue
  by_cases back : n%7 = 5 ∨ n%49 = 9 ∨ n%49 = 29 ∨ n%49 = 41
  · have low : n%8 = 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at residue
      omega
    obtain ⟨m,smaller,ok,transfer⟩ := previous n low back
    obtain ⟨j,drop⟩ := transfer (ih m smaller ok)
    exact ⟨j,drop.trans smaller⟩
  let g := fun x : ℕ =>
    if x % 4 = 1 then (7*x+1)/4 else if x % 4 = 3 then (7*x-1)/4 else x/2
  let h := fun s k x : ℕ => ∑ i ∈ Finset.range k,
    if 1 < g^[i] x ∧ g^[i] x % 4 = s then 1 else 0
  have large : 3 ≤ n := by
    by_contra! hlt
    interval_cases n <;> revert residue <;> decide
  let r := Nat.log (4^50) n + 1
  have inside (t : ℕ) (ht : r ≤ t) : n < 4^(50*t) := by
    rw [pow_mul]
    exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 4^50) n)
      (Nat.pow_le_pow_right (by positivity) ht)
  have finish (t : ℕ) (ht : r ≤ t) (p : h 1 (50*t) n ≤ 13*t)
      (m : h 3 (50*t) n ≤ 13*t) : ∃ k : ℕ, f^[k] n < n := by
    have pos : 0 < t := Nat.lt_of_lt_of_le (Nat.succ_pos _) ht
    have result := (block_certificate 1 0 t rfl pos).2 n (inside t ht)
      (by simpa using large)
    have out : n ∉ (Finset.range (4^(50*t))).filter (fun q =>
        13*t < h 1 (50*t) (1*q+0) ∨ 13*t < h 3 (50*t) (1*q+0)) := by
      intro hin
      have bad := (Finset.mem_filter.mp hin).2
      simp only [one_mul, add_zero] at bad
      omega
    obtain ⟨j,_,drop⟩ := result out
    exact ⟨j,by simpa using drop⟩
  by_cases bad : 13*r < h 1 (50*r) n ∨ 13*r < h 3 (50*r) n
  · obtain ⟨M,b⟩ := minus n residue back bad
    obtain ⟨t,ht,a⟩ := plus n residue back bad (max r M)
    exact finish t ((le_max_left ..).trans ht) a (b t ((le_max_right ..).trans ht))
  · exact finish r le_rfl (by omega) (by omega)

end OMA.R_arxiv_1807_00908_R1_H1_R2
