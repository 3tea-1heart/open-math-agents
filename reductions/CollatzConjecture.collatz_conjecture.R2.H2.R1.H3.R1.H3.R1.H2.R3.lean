import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1

-- Reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H2.R3 of step CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H2
-- Credit: @winsid96

/-!
For T the shortcut map, a failed weighted-ratio test imposes two
restrictions. Write o(k,x) for the number of odd inputs in k shortcuts.

* A loop of length p with a odd steps must satisfy
  3^a < 2^p ≤ (3001/1000)^a. Thus 19a < 12p and 29p < 46a.
  The determinant is one, so (p,a) = u(46,29)+v(19,12) with u,v positive.
  H1 asks for the ratio test on just these accessible loops.
* At every scale m > 0, and for every N ≥ 1472m, the first N shortcut
  states must give more than N²/199^m ordered pairs of positions
  in the same residue class modulo 256^m, counting the diagonal.
  H2 asks for a single scale and prefix with at most that many pairs
  along an injective orbit.

For the second assertion, a missed test at N shortcuts means more than
29N/46 odd inputs. Thus the first N overlapping windows of length 8m
have at least 5m odd inputs on average. Weight a word with s odd inputs
by w(s) = 9^s · 7^(8m−s). An integer tangent inequality bounds the sum of
the weights below by N w(5m). Over a full residue system the squares of
the weights sum to 130^(8m). Cauchy-Schwarz and 130^8 < 199·9^10·7^6
give the collision bound without an independence assumption.

The counting lemmas apply to every seed. Both remaining hypotheses
retain the parent's residue restrictions.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H2_R3

open Finset Function
open CollatzConjecture

def H1 : Prop :=
  ∀ n : ℕ, 50000 ≤ n →
    n % 1024 ∈ ([27, 63, 231, 255, 479, 511, 539, 667, 671, 679, 743, 751, 763, 859, 1007] : List ℕ) →
    n % 8192 ∉ ([231, 255, 539, 679, 1087, 1563, 1703, 1787, 2031, 2075, 2587, 2907, 3135, 3551, 3835, 4079, 4159, 4327, 4859, 4955, 5103, 5183, 5787, 5799, 5871, 5883, 5979, 6127, 6375, 6683, 6815, 7003, 7399, 7847, 7911] : List ℕ) →
    n % 32768 ∉ ([1775, 2279, 2303, 2719, 2727, 2799, 3303, 3611, 3743, 5599, 5631, 6907, 9051, 9959, 10075, 11943, 12543, 12827, 12967, 13567, 13851, 14399, 15343, 15839, 16027, 16123, 16863, 17147, 20199, 20507, 21223, 23615, 24303, 24559, 24639, 25247, 25583, 25831, 26267, 27291, 30747, 31771, 32603] : List ℕ) →
    n % 65536 ∉ ([479, 859, 1535, 2791, 3815, 4635, 4775, 5375, 5863, 6207, 7231, 7835, 7931, 8671, 8863, 9199, 10907, 11247, 12007, 12799, 13339, 14363, 15423, 16411, 17055, 17127, 17135, 17391, 18159, 19099, 19111, 19687, 20127, 20207, 21735, 22015, 22555, 26343, 26351, 26459, 27303, 27675, 27879, 27903, 28319, 28327, 28507, 28927, 30207, 30235, 30975, 31199, 31471, 31727, 32223, 32283, 33531, 34271, 34535, 34651, 35579, 36519, 36891, 37119, 37607, 38427, 39919, 40415, 40687, 40943, 41023, 41627, 41723, 42215, 42239, 42651, 43071, 44699, 45083, 45535, 45799, 48155, 48879, 48987, 49135, 49215, 50407, 50843, 50847, 51431, 51455, 51871, 51951, 52735, 52763, 53919, 54751, 55963, 56059, 56347, 57179, 58203, 59623, 59647, 60063, 60143, 60955, 61979, 62119, 62719, 62943, 63551, 64167, 64251, 65179, 65183, 65275] : List ℕ) →
    n % 3 ≠ 2 →
    let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
    ∀ j u v : ℕ, 0 < u → 0 < v →
    let p := 46*u+19*v
    let a := 29*u+12*v
    let x := T^[j] n
    T^[p] x = x → (∑ i ∈ range p, T^[i] x % 2) = a → 3^a < 2^p →
    3001^a < 2^p*1000^a

def H2 : Prop :=
  ∀ n : ℕ, 50000 ≤ n →
    n % 1024 ∈ ([27, 63, 231, 255, 479, 511, 539, 667, 671, 679, 743, 751, 763, 859, 1007] : List ℕ) →
    n % 8192 ∉ ([231, 255, 539, 679, 1087, 1563, 1703, 1787, 2031, 2075, 2587, 2907, 3135, 3551, 3835, 4079, 4159, 4327, 4859, 4955, 5103, 5183, 5787, 5799, 5871, 5883, 5979, 6127, 6375, 6683, 6815, 7003, 7399, 7847, 7911] : List ℕ) →
    n % 32768 ∉ ([1775, 2279, 2303, 2719, 2727, 2799, 3303, 3611, 3743, 5599, 5631, 6907, 9051, 9959, 10075, 11943, 12543, 12827, 12967, 13567, 13851, 14399, 15343, 15839, 16027, 16123, 16863, 17147, 20199, 20507, 21223, 23615, 24303, 24559, 24639, 25247, 25583, 25831, 26267, 27291, 30747, 31771, 32603] : List ℕ) →
    n % 65536 ∉ ([479, 859, 1535, 2791, 3815, 4635, 4775, 5375, 5863, 6207, 7231, 7835, 7931, 8671, 8863, 9199, 10907, 11247, 12007, 12799, 13339, 14363, 15423, 16411, 17055, 17127, 17135, 17391, 18159, 19099, 19111, 19687, 20127, 20207, 21735, 22015, 22555, 26343, 26351, 26459, 27303, 27675, 27879, 27903, 28319, 28327, 28507, 28927, 30207, 30235, 30975, 31199, 31471, 31727, 32223, 32283, 33531, 34271, 34535, 34651, 35579, 36519, 36891, 37119, 37607, 38427, 39919, 40415, 40687, 40943, 41023, 41627, 41723, 42215, 42239, 42651, 43071, 44699, 45083, 45535, 45799, 48155, 48879, 48987, 49135, 49215, 50407, 50843, 50847, 51431, 51455, 51871, 51951, 52735, 52763, 53919, 54751, 55963, 56059, 56347, 57179, 58203, 59623, 59647, 60063, 60143, 60955, 61979, 62119, 62719, 62943, 63551, 64167, 64251, 65179, 65183, 65275] : List ℕ) →
    n % 3 ≠ 2 →
    let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
    Injective (fun i : ℕ => T^[i] n) →
    ∃ m N : ℕ, 0 < m ∧ 1472*m ≤ N ∧
      199^m *
        (∑ r ∈ range (2^(8*m)), ((range N).filter fun i => T^[i] n % 2^(8*m) = r).card ^ 2)
        ≤ N^2

section

variable (T : ℕ → ℕ) (o : ℕ → ℕ → ℕ)
    (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (ho : ∀ k x, o k x = ∑ i ∈ range k, T^[i] x % 2)

include ho in
lemma count_succ (k x : ℕ) : o (k+1) x = o k x + T^[k] x % 2 := by
  rw [ho, ho, sum_range_succ]

include ho in
lemma count_le (k x : ℕ) : o k x ≤ k := by
  induction k with
  | zero => simp [ho]
  | succ k ih =>
    rw [count_succ T o ho]
    omega

include ho in
lemma count_add (k j x : ℕ) : o (k+j) x = o k x + o j (T^[k] x) := by
  simp only [ho, sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm k i, iterate_add_apply]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/CollatzConjecture.collatz_conjecture.R1.H1.R3.H1.lean#L26-L70 (via LTS Wiki)
-- Adapted from ShortcutPacking.shift by @0m0l.
include ho hT in
lemma shift (k x b : ℕ) :
    o k (x + 2^k*b) = o k x ∧
    T^[k] (x + 2^k*b) = T^[k] x + 3^o k x*b := by
  induction k generalizing b with
  | zero => simp [ho]
  | succ k ih =>
    rw [pow_succ 2, mul_assoc, count_succ T o ho, count_succ T o ho,
        iterate_succ_apply', iterate_succ_apply', (ih (2*b)).1, (ih (2*b)).2,
        ← mul_assoc, mul_right_comm (3^o k x) 2 b]
    generalize T^[k] x = y
    generalize o k x = v
    have hp : (y + 3^v*b*2) % 2 = y % 2 := by omega
    rw [hp]
    refine ⟨rfl, ?_⟩
    rw [hT, hT, hp]
    split
    · rename_i h
      rw [h, add_zero]
      omega
    · rw [show y % 2 = 1 by omega, pow_succ, mul_right_comm (3^v) 3 b]
      omega

end

section

variable (T : ℕ → ℕ) (o : ℕ → ℕ → ℕ)
    (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (ho : ∀ k x, o k x = ∑ i ∈ range k, T^[i] x % 2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/CollatzConjecture.collatz_conjecture.R1.H1.R3.H1.lean#L26-L70 (via LTS Wiki)
-- The two weights are now integers 81 and 49, the squares of 9 and 7.
include hT ho in
lemma weight_pair (k x : ℕ) :
    81^o (k+1) x * 49^(k+1-o (k+1) x) +
    81^o (k+1) (x+2^k) * 49^(k+1-o (k+1) (x+2^k)) =
    (130 : ℕ) * (81^o k x * 49^(k-o k x)) := by
  have hs := shift T o hT ho k x 1
  simp only [mul_one] at hs
  have hodd : 3^o k x % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have hle := count_le T o ho k x
  have sub : k+1-o k x = k-o k x + 1 := by omega
  simp only [count_succ T o ho, hs.1, hs.2]
  rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with h | h
  · rw [h, show (T^[k] x + 3^o k x) % 2 = 1 by omega]
    simp only [Nat.add_zero, Nat.add_sub_add_right, sub, pow_succ]
    ring
  · rw [h, show (T^[k] x + 3^o k x) % 2 = 0 by omega]
    simp only [Nat.add_zero, Nat.add_sub_add_right, sub, pow_succ]
    ring

include hT ho in
lemma total_weight (k : ℕ) :
    ∑ x ∈ range (2^k), (81^o k x * 49^(k-o k x) : ℕ) = 130^k := by
  induction k with
  | zero => simp [ho]
  | succ k ih =>
    rw [pow_succ 2, mul_two, sum_range_add]
    simp_rw [add_comm (2^k)]
    rw [← sum_add_distrib]
    simp_rw [weight_pair T o hT ho]
    rw [← mul_sum, ih, pow_succ, mul_comm]

include hT ho in
lemma count_mod (k x : ℕ) : o k (x % 2^k) = o k x := by
  have h := shift T o hT ho k (x%2^k) (x/2^k)
  rw [Nat.mod_add_div] at h
  exact h.1.symm

include ho in
lemma overlap (n N L : ℕ) : L * o N n ≤
    (∑ i ∈ range N, o L (T^[i] n)) + L^2 := by
  have swap : (∑ i ∈ range N, o L (T^[i] n)) =
      ∑ j ∈ range L, o N (T^[j] n) := by
    simp only [ho, ← iterate_add_apply]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [Nat.add_comm]
  rw [swap, pow_two]
  calc
    L * o N n = ∑ _ ∈ range L, o N n := by simp
    _ ≤ ∑ j ∈ range L, (o N (T^[j] n) + L) := by
      apply sum_le_sum
      intro j hj
      have h := count_add T o ho j N n
      rw [Nat.add_comm j, count_add T o ho N j n] at h
      have := count_le T o ho j n
      have := mem_range.mp hj
      omega
    _ = _ := by simp [sum_add_distrib]

end

section

lemma tangent (w : ℕ → ℕ) (L : ℕ) (recw : ∀ i < L, 7*w (i+1) = 9*w i)
    (j s : ℕ) (hj : j ≤ L) (hs : s ≤ L) :
    (7+2*s)*w j ≤ 7*w s+2*j*w j := by
  have mono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ L) : w a ≤ w b := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b h ih => linarith only [ih (by omega), recw b hb, Nat.zero_le (w b)]
  rcases le_total j s with h | h
  · induction s, h using Nat.le_induction with
    | base => exact (Nat.add_mul 7 (2*j) (w j)).le
    | succ i hi ih =>
      linarith only [ih (by omega), recw i hs, mono j i hi (by omega)]
  · clear hs
    induction h using Nat.decreasingInduction with
    | self => exact (Nat.add_mul 7 (2*j) (w j)).le
    | of_succ i hi ih =>
      linarith only [ih, recw i (by omega), mono i j (by omega) hj]

lemma mean_weight (w f : ℕ → ℕ) (L j N : ℕ)
    (recw : ∀ i < L, 7*w (i+1) = 9*w i) (hj : j ≤ L)
    (hf : ∀ i, f i ≤ L) (hs : N*j ≤ ∑ i ∈ range N, f i) :
    N*w j ≤ ∑ i ∈ range N, w (f i) := by
  have hh : (∑ i ∈ range N, (7+2*f i)*w j) ≤
      ∑ i ∈ range N, (7*w (f i)+2*j*w j) :=
    sum_le_sum fun i _ => tangent w L recw j (f i) hj (hf i)
  rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum] at hh
  simp only [sum_const, card_range, smul_eq_mul] at hh
  linarith only [hh, Nat.mul_le_mul_right (w j) hs]

lemma weight_recurrence (L i : ℕ) (hi : i < L) :
    7 * (9^(i+1) * 7^(L-(i+1))) = 9 * (9^i * 7^(L-i)) := by
  rw [show L-i = L-(i+1)+1 by omega, pow_succ, pow_succ]
  ring

end

section

variable (T : ℕ → ℕ) (o : ℕ → ℕ → ℕ)
    (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (ho : ∀ k x, o k x = ∑ i ∈ range k, T^[i] x % 2)

include hT ho in
lemma weighted_collisions {L j N : ℕ} (hj : j ≤ L) (f : ℕ → ℕ)
    (hs : N*j ≤ ∑ i ∈ range N, o L (f i)) :
    N^2 * (9^j * 7^(L-j))^2 ≤
      (∑ r ∈ range (2^L), ((range N).filter fun i => f i % 2^L = r).card ^ 2) * 130^L := by
  let w := fun s : ℕ => 9^s * 7^(L-s)
  let g := fun i => f i % 2^L
  let c := fun r => ((range N).filter fun i => g i = r).card
  let W := fun r => w (o L r)
  have hw : ∑ r ∈ range (2^L), W r ^ 2 = 130^L := by
    apply Eq.trans _ (total_weight T o hT ho L)
    apply sum_congr rfl
    intro r _
    dsimp only [W, w]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (o L r) 2,
      Nat.mul_comm (L-o L r) 2, pow_mul, pow_mul]
    rfl
  have hm (i : ℕ) (_ : i ∈ range N) : g i ∈ range (2^L) :=
    mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have hlow : N*w j ≤ ∑ r ∈ range (2^L), c r * W r := by
    have hs' : N*j ≤ ∑ i ∈ range N, o L (g i) := by
      simp only [g, count_mod T o hT ho]
      exact hs
    have hmean := mean_weight w (fun i => o L (g i)) L j N (weight_recurrence L)
      hj (fun _ => count_le T o ho _ _) hs'
    have he := sum_fiberwise_of_maps_to' hm W
    simp only [sum_const, smul_eq_mul] at he
    exact hmean.trans he.ge
  have cauchy := sum_mul_sq_le_sq_mul_sq (range (2^L)) c W
  rw [hw] at cauchy
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left hlow 2).trans cauchy

end

section

variable (T : ℕ → ℕ) (o : ℕ → ℕ → ℕ)
    (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (ho : ∀ k x, o k x = ∑ i ∈ range k, T^[i] x % 2)

lemma rate {m N C : ℕ} (hm : 0 < m) (hN : 0 < N)
    (h : N^2 * (9^(5*m) * 7^(8*m-5*m))^2 ≤ C * 130^(8*m)) :
    N^2 < 199^m * C := by
  let D : ℕ := (9^5 * 7^3)^2
  have he : (9^(5*m) * 7^(8*m-5*m) : ℕ)^2 = D^m := by
    rw [show 8*m-5*m = 3*m by omega, pow_mul, pow_mul, ← mul_pow,
      ← pow_mul, Nat.mul_comm m 2, pow_mul]
  rw [he, pow_mul] at h
  have hd : 130^8 < 199*D := by unfold D; decide
  have large : (130^8)^m < 199^m * D^m := by
    rw [← mul_pow]
    exact Nat.pow_lt_pow_left hd hm.ne'
  have hh : N^2 * (130^8)^m < 199^m*C * (130^8)^m := calc
    _ < N^2 * (199^m*D^m) := Nat.mul_lt_mul_of_pos_left large (Nat.pow_pos hN)
    _ = 199^m * (N^2*D^m) := by ring
    _ ≤ 199^m * (C*(130^8)^m) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_right hh

include hT ho in
lemma collisions {m N n : ℕ} (hm : 0 < m) (hN : 1472*m ≤ N)
    (hhigh : 29*N < 46*o N n) :
    N^2 < 199^m *
      ∑ r ∈ range (2^(8*m)), ((range N).filter fun i => T^[i] n % 2^(8*m) = r).card ^ 2 := by
  have hl := overlap T o ho n N (8*m)
  have hs : N*(5*m) ≤ ∑ i ∈ range N, o (8*m) (T^[i] n) := by
    linarith only [hl, Nat.mul_lt_mul_of_pos_left hhigh hm, Nat.mul_le_mul_left m hN]
  exact rate hm (by omega)
    (weighted_collisions T o hT ho (show 5*m ≤ 8*m by omega) (fun i => T^[i] n) hs)

end

section

variable (T : ℕ → ℕ) (o : ℕ → ℕ → ℕ)
    (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (ho : ∀ k x, o k x = ∑ i ∈ range k, T^[i] x % 2)

-- The accelerated step does one halving and either zero or one odd step.
lemma add_move (C : ℕ → ℕ) (n j b : ℕ) :
    ((range (j+1)).filter fun i => C^[i] n % 2 = b).card =
    ((range j).filter fun i => C^[i] n % 2 = b).card +
      if C^[j] n % 2 = b then 1 else 0 := by
  simp only [card_filter, sum_range_succ]

include hT ho in
lemma original_counts (C : ℕ → ℕ)
    (hC : ∀ x, C x = if x % 2 = 0 then x / 2 else 3*x+1)
    (n k : ℕ) : ∃ j : ℕ, C^[j] n = T^[k] n ∧
    ((range j).filter fun i => C^[i] n % 2 = 0).card = k ∧
    ((range j).filter fun i => C^[i] n % 2 = 1).card = o k n := by
  induction k with
  | zero => exact ⟨0, by simp [ho]⟩
  | succ k ih =>
    obtain ⟨j, hj, he, hv⟩ := ih
    rw [iterate_succ_apply', count_succ T o ho, hT]
    rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with h | h
    · refine ⟨j+1, ?_, ?_, ?_⟩
      · simp only [iterate_succ_apply', hj, hC, h, if_true]
      · simp only [add_move, hj, he, h, if_true]
      · simp [add_move, hj, hv, h]
    · have a : C^[j+1] n = 3*T^[k] n+1 := by
        rw [iterate_succ_apply', hj, hC, if_neg (by omega)]
      have b : C^[j+1] n % 2 = 0 := by omega
      refine ⟨j+1+1, ?_, ?_, ?_⟩
      · rw [iterate_succ_apply', hC, if_pos b, a, if_neg (by omega)]
      · rw [add_move, add_move, b, hj, h, he]; simp
      · rw [add_move, add_move, b, hj, h, hv]; simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f8133a52ae1264e0ca207f7615249a788915640f/reductions/CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R1.lean#L59-L82 (via LTS Wiki)
-- Adapt the powering argument of @aaddbda to the closer rational bound 29/46.
lemma ratio_floor {p a : ℕ} (hp : 0 < p) (h : 2^p*1000^a ≤ 3001^a) :
    29*p < 46*a := by
  have ha : a ≠ 0 := by
    intro e
    rw [e, pow_zero, pow_zero, mul_one] at h
    exact h.not_gt (Nat.one_lt_pow hp.ne' (by decide))
  by_contra hn
  have hh : (3001^a : ℕ)^29 < (2^p*1000^a)^29 := by
    calc
      (3001^a : ℕ)^29 = (3001^29)^a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm a]
      _ < (2^46*1000^29)^a := Nat.pow_lt_pow_left (by decide) ha
      _ = 2^(46*a)*1000^(29*a) := by rw [mul_pow, pow_mul, pow_mul]
      _ ≤ 2^(29*p)*1000^(29*a) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = (2^p*1000^a)^29 := by
        rw [Nat.mul_comm 29 p, Nat.mul_comm 29 a, pow_mul, pow_mul, mul_pow]
  exact hh.not_ge (Nat.pow_le_pow_left h _)

lemma cycle_coordinates {p a : ℕ} (hp : 0 < p) (lo : 3^a < 2^p)
    (hi : 2^p*1000^a ≤ 3001^a) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ p = 46*u+19*v ∧ a = 29*u+12*v := by
  have h1 := ratio_floor hp hi
  have h2 : 19*a < 12*p := by
    have hh : (2 : ℕ)^(19*a) < 2^(12*p) := by
      calc
        (2 : ℕ)^(19*a) ≤ (3^12)^a := by
          rw [pow_mul]
          exact Nat.pow_le_pow_left (by decide) _
        _ = (3^a)^12 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 12]
        _ < (2^p)^12 := Nat.pow_lt_pow_left lo (by decide)
        _ = 2^(12*p) := by rw [Nat.mul_comm 12, pow_mul]
    by_contra h
    exact hh.not_ge (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨12*p-19*a, 46*a-29*p, by omega, by omega, by omega, by omega⟩

lemma overtake {x y : ℕ} (h : x < y) (hx : 0 < x) (M : ℕ) :
    ∃ k : ℕ, M*x^k < y^k := by
  have lower (k : ℕ) : (x+k)*x^k ≤ x*y^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ = x*((x+k)*x^k+x^k) := by rw [pow_succ]; ring
        _ ≤ x*(x*y^k+y^k) := Nat.mul_le_mul_left _ (Nat.add_le_add ih (Nat.pow_le_pow_left h.le _))
        _ = x*((x+1)*y^k) := by ring
        _ ≤ x*y^(k+1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
  refine ⟨x*M, ?_⟩
  by_contra hn
  have hle := (lower (x*M)).trans (Nat.mul_le_mul_left x (le_of_not_gt hn))
  rw [← Nat.mul_assoc] at hle
  have := Nat.le_of_mul_le_mul_right hle (Nat.pow_pos hx)
  omega

include ho in
lemma loop_counts {p x : ℕ} (h : T^[p] x = x) (k : ℕ) :
    o (p*k) x = o p x * k := by
  induction k with
  | zero => simp [ho]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, count_add T o ho, h, ih, Nat.mul_succ, Nat.add_comm]

include ho in
lemma repeat_bound {n j p : ℕ} (h : T^[p] (T^[j] n) = T^[j] n)
    (bad : ∀ k, 2^k * 1000^o k n ≤ 3001^o k n) :
    2^p * 1000^o p (T^[j] n) ≤ 3001^o p (T^[j] n) := by
  by_contra hn
  have hx : 0 < 3001^o p (T^[j] n) := Nat.pow_pos (by decide)
  obtain ⟨k, hk⟩ := overtake (lt_of_not_ge hn) hx (3001^o j n)
  have hh := bad (j+p*k)
  rw [count_add T o ho, loop_counts T o ho h k, pow_add, pow_add, pow_add,
    pow_mul, pow_mul, pow_mul] at hh
  rw [mul_pow] at hk
  have hp : 0 < 2^j * 1000^o j n :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  apply hk.not_ge
  apply le_trans _ hh
  calc
    _ ≤ (2^j * 1000^o j n) * ((2^p)^k * (1000^o p (T^[j] n))^k) :=
      Nat.le_mul_of_pos_left _ hp
    _ = _ := by ring

include hT ho in
lemma lower_endpoint (x k : ℕ) :
    3^o k x*x + (if o k x = 0 then 0 else 1) ≤ 2^k*T^[k] x := by
  induction k with
  | zero => simp [ho]
  | succ k ih =>
    rw [count_succ T o ho, iterate_succ_apply', hT, pow_succ 2, Nat.mul_assoc]
    by_cases h : T^[k] x % 2 = 0
    · rw [if_pos h, h, add_zero, show 2*(T^[k] x / 2) = T^[k] x by omega]
      exact ih
    · have he : T^[k] x % 2 = 1 := by omega
      rw [if_neg h, he, pow_succ, show 2*((3*T^[k] x + 1)/2) = 3*T^[k] x + 1 by omega,
        if_neg (by omega)]
      have ha : 3^o k x*x ≤ 2^k*T^[k] x := by omega
      linarith only [ha, show 1 ≤ 2^k from Nat.pow_pos (by decide)]

include hT ho in
lemma strict_loop {x p : ℕ} (hp : 0 < p) (h : T^[p] x = x) :
    3^o p x < 2^p := by
  by_cases he : o p x = 0
  · rw [he, pow_zero]
    exact Nat.one_lt_pow hp.ne' (by decide)
  have he' := lower_endpoint T o hT ho x p
  rw [h, if_neg he] at he'
  by_contra hn
  have := Nat.mul_le_mul_right x (le_of_not_gt hn)
  omega

end

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 n hn h10 h13 h15 h16 h3
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
  let o := fun k x : ℕ => ∑ i ∈ range k, T^[i] x % 2
  have hT (x : ℕ) : T x = if x % 2 = 0 then x / 2 else (3*x+1)/2 := rfl
  have ho (k x : ℕ) : o k x = ∑ i ∈ range k, T^[i] x % 2 := rfl
  have hC (x : ℕ) : collatzStep x = if x % 2 = 0 then x / 2 else 3*x+1 := by
    simp only [collatzStep, Nat.even_iff]
  by_contra h
  have bad (k : ℕ) : 2^k*1000^o k n ≤ 3001^o k n := by
    obtain ⟨j, _, he, ha⟩ := original_counts T o hT ho collatzStep hC n k
    by_contra hn'
    apply h
    refine ⟨j, ?_⟩
    dsimp only
    rw [he, ha]
    exact lt_of_not_ge hn'
  have no_loop (j p : ℕ) (hp : 0 < p) (eq : T^[p] (T^[j] n) = T^[j] n) : False := by
    have hi := repeat_bound T o ho eq bad
    have lo := strict_loop T o hT ho hp eq
    obtain ⟨u, v, hu, hv, he, ha⟩ := cycle_coordinates hp lo hi
    have hh := h1 n hn h10 h13 h15 h16 h3 j u v hu hv
    change T^[46*u+19*v] (T^[j] n) = T^[j] n →
      o (46*u+19*v) (T^[j] n) = 29*u+12*v → 3^(29*u+12*v) < 2^(46*u+19*v) →
      3001^(29*u+12*v) < 2^(46*u+19*v)*1000^(29*u+12*v) at hh
    rw [← he, ← ha] at hh
    exact hi.not_gt (hh eq rfl lo)
  have inj : Injective (fun i : ℕ => T^[i] n) := by
    intro i j eq
    change T^[i] n = T^[j] n at eq
    rcases lt_trichotomy i j with hlt | e | hlt
    · exfalso
      apply no_loop i (j-i) (by omega)
      rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, eq]
    · exact e
    · exfalso
      apply no_loop j (i-j) (by omega)
      rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, eq]
  obtain ⟨m, N, hm, hN, hsmall⟩ := h2 n hn h10 h13 h15 h16 h3 inj
  have hlarge := ratio_floor (show 0 < N by omega) (bad N)
  exact (collisions T o hT ho hm hN hlarge).not_ge hsmall

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H2_R3
