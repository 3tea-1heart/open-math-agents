import OMAStatements.S_oeis_a320227_c2

-- Credit: @Cameron-Lyons
-- Source: https://oeis.org/A320227 (Michel Lagneau)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/928c488af256bff18035ac19d84a183525709ff8/proofs/oeis-a320227.R1.H2.lean
-- The earlier proof by @Cameron-Lyons gave the trajectory classification
-- and the even rows. Here we use it to handle the corrected odd range
-- q >= 13 as well. For q = 13 + 2*j the last two starts are 8*seed j
-- and 8*seed j + 2. The case q = 11 has no such conclusion.

/-!
The finite tails with zero or one odd entry have explicit forms. Once
two odd entries have occurred, each doubling contributes at least one
coprime pair. The first two odd entries give a sharp initial estimate
for this induction. Equality at the top is attained by two explicit
families of finite paths.

Thanks to @saphitv for the statement, finiteness and finite checks,
@happyc0der for the two-odd count in the discussion of score 11,
and @green1052 for the reduction.
-/

open OMA.S_oeis_a320227_c2

namespace A320227Pairs

private def powers : ℕ → List ℕ
  | 0 => []
  | k + 1 => 2 ^ (k + 1) :: powers k

private def column (m : ℕ) : ℕ → List ℕ
  | 0 => [m]
  | b + 1 => 2 ^ (b + 1) * m :: column m b

private def hits (n : ℕ) (xs : List ℕ) : ℕ :=
  xs.countP (fun t => decide (n.Coprime t))

private lemma score_cons (n : ℕ) (xs : List ℕ) :
    pairCount (n :: xs) = hits n xs + pairCount xs := by
  rw [pairCount]
  rfl

private lemma hits_join (n : ℕ) (xs ys : List ℕ) :
    hits n (xs ++ ys) = hits n xs + hits n ys :=
  List.countP_append

private lemma hits_yes {n m : ℕ} (h : n.Coprime m) (xs : List ℕ) :
    hits n (m :: xs) = hits n xs + 1 := by
  simp [hits, List.countP_cons, h]

private lemma hits_no {n m : ℕ} (h : ¬n.Coprime m) (xs : List ℕ) :
    hits n (m :: xs) = hits n xs := by
  simp [hits, h]

private lemma hits_powers_odd {n : ℕ} (ho : Odd n) (k : ℕ) :
    hits n (powers k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [powers, hits_yes ((Nat.coprime_two_right.mpr ho).pow_right _), ih]

private lemma hits_powers_even {n : ℕ} (he : 2 ∣ n) (k : ℕ) :
    hits n (powers k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [powers, hits_no (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
      he (dvd_pow_self 2 (Nat.succ_ne_zero k))), ih]

private lemma score_powers (k : ℕ) : pairCount (powers k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [powers, score_cons, hits_powers_even (dvd_pow_self 2 (Nat.succ_ne_zero k)), ih]

private lemma in_column (m b : ℕ) : m ∈ column m b := by
  induction b with
  | zero => exact List.mem_singleton_self m
  | succ b ih => exact List.mem_cons_of_mem _ ih

private lemma hits_column_self {m n : ℕ} (hm : 1 < m) (hd : m ∣ n) (b : ℕ) :
    hits n (column m b) = 0 := by
  induction b with
  | zero =>
    rw [column, hits_no (Nat.not_coprime_of_dvd_of_dvd hm hd (dvd_refl m))]
    rfl
  | succ b ih =>
    rw [column, hits_no (Nat.not_coprime_of_dvd_of_dvd hm hd (dvd_mul_left m _)), ih]

private lemma hits_column_odd {n m : ℕ} (ho : Odd n) (hc : n.Coprime m) (b : ℕ) :
    hits n (column m b) = b + 1 := by
  induction b with
  | zero =>
    rw [column, hits_yes hc]
    rfl
  | succ b ih =>
    rw [column, hits_yes (((Nat.coprime_two_right.mpr ho).pow_right _).mul_right hc), ih]

private lemma hits_column_even {n m : ℕ} (he : 2 ∣ n) (hc : n.Coprime m) (b : ℕ) :
    hits n (column m b) = 1 := by
  induction b with
  | zero =>
    rw [column, hits_yes hc]
    rfl
  | succ b ih =>
    rw [column, hits_no (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
      he (dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero b)) m)), ih]

private lemma score_one {m : ℕ} (ho : Odd m) (hm : 1 < m) (b k : ℕ) :
    pairCount (column m b ++ powers k) = k := by
  induction b with
  | zero =>
    rw [column, List.singleton_append, score_cons, hits_powers_odd ho, score_powers,
      Nat.add_zero]
  | succ b ih =>
    rw [column, List.cons_append, score_cons, hits_join,
      hits_column_self hm (dvd_mul_left m _),
      hits_powers_even (dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero b)) m),
      ih, Nat.zero_add]

private lemma score_two {n m : ℕ} (hn : 1 < n) (ho : Odd n) (hm : 1 < m)
    (hp : Odd m) (hc : n.Coprime m) (a b k : ℕ) :
    pairCount (column n a ++ (column m b ++ powers k)) = 2 * k + b + 1 + a := by
  induction a with
  | zero =>
    rw [column, List.singleton_append, score_cons, hits_join,
      hits_column_odd ho hc, hits_powers_odd ho, score_one hp hm]
    omega
  | succ a ih =>
    have hd : 2 ∣ 2 ^ (a + 1) * n :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero a)) n
    have hu := ((Nat.coprime_two_left.mpr hp).pow_left (a + 1)).mul_left hc
    rw [column, List.cons_append, score_cons, hits_join, hits_column_self hn (dvd_mul_left n _),
      hits_join, hits_column_even hd hu, hits_powers_even hd, ih]
    omega

private lemma step_coprime (n : ℕ) : n.Coprime (3 * n + 1) := by
  rw [Nat.add_comm, Nat.coprime_add_mul_right_right]
  exact Nat.coprime_one_right _

-- The odd predecessors of powers of two times five.
private def seed : ℕ → ℕ
  | 0 => 3
  | j + 1 => 4 * seed j + 1

private lemma seed_gt (j : ℕ) : 1 < seed j := by
  induction j with
  | zero => decide
  | succ j ih => rw [seed]; omega

private lemma seed_odd (j : ℕ) : Odd (seed j) := by
  cases j with
  | zero => exact ⟨1, rfl⟩
  | succ j => rw [seed, Nat.odd_iff]; omega

private lemma seed_eq (j : ℕ) : 3 * seed j + 1 = 2 ^ (2 * j + 1) * 5 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [seed, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega, pow_add]
    norm_num
    omega

private lemma power_path (k : ℕ) : Trajectory (2 ^ k) (powers k) := by
  induction k with
  | zero => exact Trajectory.one
  | succ k ih =>
    rw [powers, pow_succ']
    exact Trajectory.double ih

private lemma column_path {n : ℕ} {xs : List ℕ} (h : Trajectory n (n :: xs)) (a : ℕ) :
    Trajectory (2 ^ a * n) (column n a ++ xs) := by
  induction a with
  | zero =>
    rw [column, List.singleton_append, pow_zero, one_mul]
    exact h
  | succ a ih =>
    rw [column, List.cons_append, pow_succ', mul_assoc]
    exact Trajectory.double ih

private lemma top_fiber (j a : ℕ) : 2 ^ a * seed j ∈ fiber (10 + 2 * j + a) := by
  have hp : Odd 5 := ⟨2, rfl⟩
  have h5 : Trajectory 5 (5 :: powers 4) :=
    Trajectory.odd (by decide) hp (power_path 4)
  have ht : Trajectory (3 * seed j + 1) (column 5 (2 * j + 1) ++ powers 4) := by
    rw [seed_eq]
    exact column_path h5 _
  have hc : (seed j).Coprime 5 := by
    have h := step_coprime (seed j)
    rw [seed_eq] at h
    exact h.of_dvd_right (dvd_mul_left _ _)
  refine ⟨_, column_path (Trajectory.odd (seed_gt j) (seed_odd j) ht) a, ?_⟩
  rw [score_two (seed_gt j) (seed_odd j) (by decide) hp hc]
  omega

private lemma power_mod (j : ℕ) : 2 ^ (2 * j) % 3 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, Nat.mul_mod, ih]
    rfl

private lemma tail_parity {m k : ℕ} (hm : 1 < m) (h : 3 * m + 1 = 2 ^ k) :
    4 ≤ k ∧ Even k := by
  constructor
  · by_contra! hc
    interval_cases k <;> norm_num at h <;> omega
  · rcases Nat.even_or_odd k with he | ⟨j, rfl⟩
    · exact he
    · have hu : 2 ^ (2 * j + 1) % 3 = 2 := by
        rw [pow_succ, Nat.mul_mod, power_mod]
      rw [← h] at hu
      omega

private lemma seed_only {n b : ℕ} (h : 3 * n + 1 = 2 ^ b * 5) :
    ∃ j, b = 2 * j + 1 ∧ n = seed j := by
  rcases Nat.even_or_odd b with ⟨j, hj⟩ | ⟨j, rfl⟩
  · rw [show b = 2 * j by omega] at h
    have hu := power_mod j
    omega
  · rw [← seed_eq j] at h
    exact ⟨j, rfl, by omega⟩

-- Within a factor of two of the outer bound the entire list is explicit.
private def rim (q n : ℕ) : Prop :=
  ∃ j a : ℕ, q = 10 + 2 * j + a ∧ n = 2 ^ a * seed j

private def region (q n : ℕ) : Prop :=
  rim q n ∨ (12 ≤ q ∧ 6 * n < 5 * 2 ^ (q - 9))

private lemma rim_eq {q n : ℕ} (h : rim q n) :
    ∃ a : ℕ, a + 10 ≤ q ∧ 3 * n + 2 ^ a = 5 * 2 ^ (q - 9) := by
  rcases h with ⟨j, a, rfl, rfl⟩
  refine ⟨a, by omega, ?_⟩
  rw [show 10 + 2 * j + a - 9 = a + (2 * j + 1) by omega, pow_add]
  calc
    _ = 2 ^ a * (3 * seed j + 1) := by ring
    _ = _ := by rw [seed_eq]; ring

private lemma limit {q n : ℕ} (h : region q n) :
    10 ≤ q ∧ 3 * n < 5 * 2 ^ (q - 9) := by
  rcases h with hh | ⟨hq, hn⟩
  · obtain ⟨a, ha, he⟩ := rim_eq hh
    have hp := Nat.one_le_pow a 2 (by decide)
    omega
  · omega

private lemma grow {q r n : ℕ} (h : region q n) (hr : q < r) :
    region r (2 * n) := by
  obtain ⟨hq, hu⟩ := limit h
  by_cases hs : r = q + 1
  · subst r
    rcases h with ⟨j, a, ht, hn⟩ | ⟨hl, hb⟩
    · left
      exact ⟨j, a + 1, by omega, by rw [pow_succ', mul_assoc, hn]⟩
    · right
      rw [show q + 1 - 9 = q - 9 + 1 by omega, pow_succ]
      omega
  · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show q - 9 + 2 ≤ r - 9 by omega)
    rw [pow_add] at hp
    norm_num at hp
    right
    omega

private lemma shrink {q r n : ℕ} (h : region q (3 * n + 1)) (hr : q ≤ r)
    (hn : 1 < n) : region r n := by
  obtain ⟨hq, hu⟩ := limit h
  right
  constructor
  · by_contra! hl
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show q - 9 ≤ 2 by omega)
    norm_num at hp
    omega
  · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show q - 9 ≤ r - 9 by omega)
    omega

private lemma enter {n m k b : ℕ} (hh : 3 * n + 1 = 2 ^ b * m)
    (ht : 3 * m + 1 = 2 ^ k) (hk : 4 ≤ k) (he : Even k) :
    region (2 * k + b + 1) n := by
  by_cases h : k = 4
  · subst k
    norm_num at ht
    have hm : m = 5 := by omega
    rw [hm] at hh
    obtain ⟨j, hj, rfl⟩ := seed_only hh
    left
    exact ⟨j, 0, by omega, by rw [pow_zero, one_mul]⟩
  · rw [Nat.even_iff] at he
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 2 * k - 8 + 2 by omega)
    rw [pow_add] at hp
    norm_num at hp
    have hsmall : 2 * m ≤ 5 * 2 ^ (2 * k - 8) := by omega
    have hmul := Nat.mul_le_mul_left (2 ^ b) hsmall
    right
    refine ⟨by omega, ?_⟩
    rw [show 2 * k + b + 1 - 9 = b + (2 * k - 8) by omega, pow_add]
    calc
      _ < 2 ^ b * (2 * m) := by rw [mul_left_comm]; omega
      _ ≤ _ := by rw [mul_left_comm 5]; exact hmul

-- In the last case we remember both an odd term coprime to the start
-- and an odd term dividing it. Each survives the appropriate next step.
private def many (n : ℕ) (xs : List ℕ) : Prop :=
  region (pairCount xs) n ∧
  (∃ w ∈ xs, Odd w ∧ n.Coprime w) ∧ (∃ m ∈ xs, Odd m ∧ m ∣ n)

private lemma many_double {n : ℕ} {xs : List ℕ} (h : many n xs) :
    many (2 * n) (2 * n :: xs) := by
  obtain ⟨hr, ⟨w, hw, ho, hc⟩, ⟨m, hm, hp, hd⟩⟩ := h
  have hu := (Nat.coprime_two_left.mpr ho).mul_left hc
  have hy : 0 < hits (2 * n) xs :=
    List.countP_pos_iff.mpr ⟨w, hw, decide_eq_true hu⟩
  refine ⟨grow hr ?_, ⟨w, List.mem_cons_of_mem _ hw, ho, hu⟩,
    m, List.mem_cons_of_mem _ hm, hp, dvd_mul_of_dvd_right hd _⟩
  rw [score_cons]
  omega

private lemma many_odd {n : ℕ} {xs : List ℕ} (hn : 1 < n) (ho : Odd n)
    (h : many (3 * n + 1) xs) : many n (n :: xs) := by
  obtain ⟨hr, _, ⟨m, hm, hp, hd⟩⟩ := h
  refine ⟨shrink hr ?_ hn, ⟨m, List.mem_cons_of_mem _ hm, hp,
    (step_coprime n).of_dvd_right hd⟩, n, List.mem_cons_self, ho, dvd_refl n⟩
  rw [score_cons]
  omega

private lemma classify {n : ℕ} {xs : List ℕ} (h : Trajectory n xs) :
    (∃ k, n = 2 ^ k ∧ xs = powers k) ∨
    (∃ m b k, n = 2 ^ b * m ∧ xs = column m b ++ powers k ∧
      Odd m ∧ 1 < m ∧ 3 * m + 1 = 2 ^ k ∧ 4 ≤ k ∧ Even k) ∨
    many n xs := by
  induction h with
  | one => exact Or.inl ⟨0, rfl, rfl⟩
  | @double n xs _ ih =>
    rcases ih with ⟨k, rfl, rfl⟩ | ⟨m, b, k, rfl, rfl, ho, hm, ht, hk, he⟩ | h
    · exact Or.inl ⟨k + 1, by rw [pow_succ'], by rw [powers, pow_succ']⟩
    · right
      left
      refine ⟨m, b + 1, k, ?_, ?_, ho, hm, ht, hk, he⟩
      · rw [pow_succ', mul_assoc]
      · rw [column, List.cons_append, pow_succ', mul_assoc]
    · exact Or.inr (Or.inr (many_double h))
  | @odd n xs hn ho _ ih =>
    right
    rcases ih with ⟨k, ht, rfl⟩ | ⟨m, b, k, hh, rfl, hp, hm, ht, hk, he⟩ | h
    · left
      exact ⟨n, 0, k, by rw [pow_zero, one_mul], rfl, ho, hn, ht, tail_parity hn ht⟩
    · have hc : n.Coprime m := by
        have hd := step_coprime n
        rw [hh] at hd
        exact hd.of_dvd_right (dvd_mul_left _ _)
      right
      refine ⟨?_, ⟨m, List.mem_cons_of_mem _ (List.mem_append_left _ (in_column m b)), hp, hc⟩,
        n, List.mem_cons_self, ho, dvd_refl n⟩
      change region (pairCount (column n 0 ++ (column m b ++ powers k))) n
      rw [score_two hn ho hm hp hc, Nat.add_zero]
      exact enter hh ht hk he
    · exact Or.inr (many_odd hn ho h)

private lemma even_power {q : ℕ} (h : Even q) : 4 ^ (q / 2) = 2 ^ q := by
  rw [Nat.even_iff] at h
  rw [show 4 = (2 : ℕ) ^ 2 by decide, ← pow_mul, show 2 * (q / 2) = q by omega]

private lemma alternatives {q n : ℕ} (hq : 0 < q) (hf : n ∈ fiber q) :
    (Even q ∧ n ∈ evenFamily q) ∨ region q n := by
  obtain ⟨xs, h, rfl⟩ := hf
  rcases classify h with ⟨k, rfl, rfl⟩ | ⟨m, b, k, rfl, rfl, ho, hm, ht, _, he⟩ | h'
  · rw [score_powers] at hq
    omega
  · rw [score_one ho hm]
    left
    refine ⟨he, b, ?_⟩
    rw [even_power he, show (2 ^ k - 1) / 3 = m by omega, mul_comm]
  · exact Or.inr h'.1

private lemma apart {q n : ℕ} (he : Even q) (h : region q n) : n ∉ evenFamily q := by
  obtain ⟨hq, hn⟩ := limit h
  rintro ⟨b, hb⟩
  rw [even_power he] at hb
  have hp : 2 ^ q = 512 * 2 ^ (q - 9) := by
    calc
      _ = 2 ^ (9 + (q - 9)) := by rw [Nat.add_sub_of_le (by omega : 9 ≤ q)]
      _ = _ := by rw [pow_add]; rfl
  have hle := Nat.mul_le_mul_left ((2 ^ q - 1) / 3) (Nat.one_le_pow b 2 (by decide))
  rw [Nat.mul_one, ← hb] at hle
  have := Nat.one_le_pow (q - 9) 2 (by decide)
  omega

private lemma even_row (j : ℕ) :
    (fiber (12 + 2 * j) \ evenFamily (12 + 2 * j)).Finite ∧
    lastGap (fiber (12 + 2 * j) \ evenFamily (12 + 2 * j)) 1 := by
  have he : Even (12 + 2 * j) := by rw [Nat.even_iff]; omega
  have hu : ∀ n ∈ fiber (12 + 2 * j) \ evenFamily (12 + 2 * j), n ≤ seed (j + 1) := by
    rintro n ⟨hf, hn⟩
    have hh := (alternatives (by omega) hf).resolve_left (fun h => hn h.2)
    have hb := (limit hh).2
    have hx := seed_eq (j + 1)
    rw [show 12 + 2 * j - 9 = 2 * (j + 1) + 1 by omega] at hb
    omega
  have ht {n : ℕ} (h : rim (12 + 2 * j) n) :
      n ∈ fiber (12 + 2 * j) \ evenFamily (12 + 2 * j) := by
    refine ⟨?_, apart he (.inl h)⟩
    obtain ⟨i, a, ha, rfl⟩ := h
    rw [ha]
    exact top_fiber i a
  refine ⟨(Set.finite_Iic _).subset (fun n hn => hu n hn), 4 * seed j,
    ht ⟨j, 2, by omega, rfl⟩, ht ⟨j + 1, 0, by omega, ?_⟩, ?_⟩
  · rw [seed, pow_zero, one_mul]
  · intro n hn
    have hh := hu n hn
    rw [seed] at hh
    omega

-- For odd q there is a gap of two. A start on the explicit boundary
-- must be even because its initial doubling exponent is odd. Every
-- other start is below half the boundary estimate, so none can lie
-- between 8 * seed j and 2 * seed (j+1).
private lemma odd_row (j : ℕ) :
    (fiber (13 + 2 * j)).Finite ∧ lastGap (fiber (13 + 2 * j)) 2 := by
  have hr {n : ℕ} (hf : n ∈ fiber (13 + 2 * j)) : region (13 + 2 * j) n := by
    refine (alternatives (by omega) hf).resolve_left ?_
    rintro ⟨he, _⟩
    rw [Nat.even_iff] at he
    omega
  have hx : 5 * 2 ^ (13 + 2 * j - 9) = 6 * seed (j + 1) + 2 := by
    rw [show 13 + 2 * j - 9 = (2 * (j + 1) + 1) + 1 by omega, pow_succ]
    have h := seed_eq (j+1)
    omega
  have hu : ∀ n ∈ fiber (13 + 2 * j), n ≤ 2 * seed (j + 1) := by
    intro n hn
    have := (limit (hr hn)).2
    omega
  refine ⟨(Set.finite_Iic _).subset (fun n hn => hu n hn), 8 * seed j, ?_, ?_, ?_⟩
  · have hi := top_fiber j 3
    rw [show 10 + 2 * j + 3 = 13 + 2 * j by omega] at hi
    exact hi
  · have hi := top_fiber (j+1) 1
    rw [show 10 + 2 * (j + 1) + 1 = 13 + 2 * j by omega, pow_one, seed] at hi
    rwa [show 8 * seed j + 2 = 2 * (4 * seed j + 1) by omega]
  · intro n hn
    have hb := hu n hn
    rw [seed] at hx hb
    rcases hr hn with ⟨k, a, ha, he⟩ | ⟨_, hl⟩
    · have h2 : 2 ∣ n := by
        rw [he]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) _
      omega
    · omega

end A320227Pairs

-- In fact the statements about the sets of certified finite paths hold
-- unconditionally. No assertion of convergence for arbitrary starts is used.
theorem OMA.solution : type_of% @OMA.S_oeis_a320227_c2.main := by
  intro _
  constructor
  · intro q hq he
    rw [Nat.even_iff] at he
    obtain ⟨j, rfl⟩ : ∃ j, q = 12 + 2 * j := ⟨(q - 12) / 2, by omega⟩
    exact A320227Pairs.even_row j
  · intro q hq ho
    rw [Nat.odd_iff] at ho
    obtain ⟨j, rfl⟩ : ∃ j, q = 13 + 2 * j := ⟨(q - 13) / 2, by omega⟩
    exact A320227Pairs.odd_row j
