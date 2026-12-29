import OMAStatements.S_oeis_a087714

-- Reduction oeis-a087714.R1 of A087714: Primes p = prime(i) such that p(i)# - p(i+1) and p(i)# + p(i+1) are both primes.
-- Credit: @djinyus
-- Proved here: 5, 13 and 19 are terms, and no other prime below 367 is a term
-- (explicit factorizations of p# - q or p# + q, q the next prime).
-- Left as steps: H1 (367 is a term: a finite fact) and H2 (no term above 367: the open part).

namespace OMA.R_oeis_a087714_R1

open OMA.S_oeis_a087714

def H1 : Prop := IsTerm 367

def H2 : Prop := ∀ p : ℕ, 367 < p → ¬ IsTerm p

theorem npm (a b n : ℕ) (h : a * b = n) (ha : 1 < a) (hb : 1 < b) : ¬ n.Prime := by
  intro hp
  rw [← h] at hp
  rcases (Nat.prime_mul_iff).1 hp with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

theorem prim_succ (m : ℕ) :
    primorial (m + 1) = if (m + 1).Prime then (m + 1) * primorial m else primorial m := by
  unfold primorial
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert (by simp)]
  · rfl

theorem gap (p : ℕ) : ∀ d : ℕ, (∀ m, p < m → m ≤ p + d → ¬ m.Prime) →
    primorial (p + d) = primorial p ∧
      Nat.count Nat.Prime (p + d + 1) = Nat.count Nat.Prime (p + 1) := by
  intro d
  induction d with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ d ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (fun m hm hle => h m hm (by omega))
    have hnp : ¬ (p + d + 1).Prime := h _ (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · rw [← add_assoc, prim_succ, if_neg hnp, h1]
    · rw [← add_assoc, Nat.count_succ, if_neg hnp, add_zero, h2]

theorem consec (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h : ∀ m, p < m → m < q → ¬ m.Prime) :
    primorial q = q * primorial p ∧ Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, q = p + d + 1 := ⟨q - p - 1, by omega⟩
  obtain ⟨h1, h2⟩ := gap p d (fun m hm hle => h m hm (by omega))
  refine ⟨?_, ?_⟩
  · rw [prim_succ, if_pos hq, h1]
  · rw [h2, Nat.count_succ, if_pos hp]

theorem term_iff (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hc : Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1) :
    IsTerm p ↔ (primorial p - q).Prime ∧ (primorial p + q).Prime := by
  have hq' : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q := by
    rw [← hc]; exact Nat.nth_count hq
  constructor
  · rintro ⟨i, hi, hpi, h1, h2⟩
    have hi' : Nat.count Nat.Prime p = i - 1 := by
      subst hpi
      exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (i - 1)
    have hq2 : prime (i + 1) = q := by
      show Nat.nth Nat.Prime (i + 1 - 1) = q
      rw [← hq', hi']
      congr 1
      omega
    rw [hq2] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hq3 : prime (Nat.count Nat.Prime p + 1 + 1) = q := by
      show Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1 + 1 - 1) = q
      rw [Nat.add_sub_cancel]
      exact hq'
    refine ⟨Nat.count Nat.Prime p + 1, by omega, ?_, ?_, ?_⟩
    · show Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1 - 1) = p
      rw [Nat.add_sub_cancel]
      exact Nat.nth_count hp
    · rw [hq3]; exact h1
    · rw [hq3]; exact h2

theorem P_2 : primorial 2 = 2 := by decide

theorem c_2 : primorial 3 = 3 * primorial 2 ∧ Nat.count Nat.Prime 3 = Nat.count Nat.Prime 2 + 1 :=
  consec 2 3 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_2 : ¬ IsTerm 2 := by
  rw [term_iff 2 3 (by norm_num) (by norm_num) c_2.2, P_2]
  rintro ⟨h1, -⟩
  exact absurd h1 (by norm_num)

theorem P_3 : primorial 3 = 6 := by
  rw [c_2.1, P_2]

theorem c_3 : primorial 5 = 5 * primorial 3 ∧ Nat.count Nat.Prime 5 = Nat.count Nat.Prime 3 + 1 :=
  consec 3 5 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_3 : ¬ IsTerm 3 := by
  rw [term_iff 3 5 (by norm_num) (by norm_num) c_3.2, P_3]
  rintro ⟨h1, -⟩
  exact absurd h1 (by norm_num)

theorem P_5 : primorial 5 = 30 := by
  rw [c_3.1, P_3]

theorem c_5 : primorial 7 = 7 * primorial 5 ∧ Nat.count Nat.Prime 7 = Nat.count Nat.Prime 5 + 1 :=
  consec 5 7 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem t_5 : IsTerm 5 := by
  rw [term_iff 5 7 (by norm_num) (by norm_num) c_5.2, P_5]
  constructor <;> norm_num

theorem P_7 : primorial 7 = 210 := by
  rw [c_5.1, P_5]

theorem c_7 : primorial 11 = 11 * primorial 7 ∧ Nat.count Nat.Prime 11 = Nat.count Nat.Prime 7 + 1 :=
  consec 7 11 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_7 : ¬ IsTerm 7 := by
  rw [term_iff 7 11 (by norm_num) (by norm_num) c_7.2, P_7]
  rintro ⟨-, h1⟩
  exact npm 13 17 _ (by norm_num : 13 * 17 = 210 + 11) (by norm_num) (by norm_num) h1

theorem P_11 : primorial 11 = 2310 := by
  rw [c_7.1, P_7]

theorem c_11 : primorial 13 = 13 * primorial 11 ∧ Nat.count Nat.Prime 13 = Nat.count Nat.Prime 11 + 1 :=
  consec 11 13 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_11 : ¬ IsTerm 11 := by
  rw [term_iff 11 13 (by norm_num) (by norm_num) c_11.2, P_11]
  rintro ⟨-, h1⟩
  exact npm 23 101 _ (by norm_num : 23 * 101 = 2310 + 13) (by norm_num) (by norm_num) h1

theorem P_13 : primorial 13 = 30030 := by
  rw [c_11.1, P_11]

theorem c_13 : primorial 17 = 17 * primorial 13 ∧ Nat.count Nat.Prime 17 = Nat.count Nat.Prime 13 + 1 :=
  consec 13 17 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem t_13 : IsTerm 13 := by
  rw [term_iff 13 17 (by norm_num) (by norm_num) c_13.2, P_13]
  constructor <;> norm_num

theorem P_17 : primorial 17 = 510510 := by
  rw [c_13.1, P_13]

theorem c_17 : primorial 19 = 19 * primorial 17 ∧ Nat.count Nat.Prime 19 = Nat.count Nat.Prime 17 + 1 :=
  consec 17 19 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_17 : ¬ IsTerm 17 := by
  rw [term_iff 17 19 (by norm_num) (by norm_num) c_17.2, P_17]
  rintro ⟨h1, -⟩
  exact npm 41 12451 _ (by norm_num : 41 * 12451 = 510510 - 19) (by norm_num) (by norm_num) h1

theorem P_19 : primorial 19 = 9699690 := by
  rw [c_17.1, P_17]

theorem c_19 : primorial 23 = 23 * primorial 19 ∧ Nat.count Nat.Prime 23 = Nat.count Nat.Prime 19 + 1 :=
  consec 19 23 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem t_19 : IsTerm 19 := by
  rw [term_iff 19 23 (by norm_num) (by norm_num) c_19.2, P_19]
  constructor <;> norm_num

theorem P_23 : primorial 23 = 223092870 := by
  rw [c_19.1, P_19]

theorem c_23 : primorial 29 = 29 * primorial 23 ∧ Nat.count Nat.Prime 29 = Nat.count Nat.Prime 23 + 1 :=
  consec 23 29 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_23 : ¬ IsTerm 23 := by
  rw [term_iff 23 29 (by norm_num) (by norm_num) c_23.2, P_23]
  rintro ⟨-, h1⟩
  exact npm 127 1756637 _ (by norm_num : 127 * 1756637 = 223092870 + 29) (by norm_num) (by norm_num) h1

theorem P_29 : primorial 29 = 6469693230 := by
  rw [c_23.1, P_23]

theorem c_29 : primorial 31 = 31 * primorial 29 ∧ Nat.count Nat.Prime 31 = Nat.count Nat.Prime 29 + 1 :=
  consec 29 31 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_29 : ¬ IsTerm 29 := by
  rw [term_iff 29 31 (by norm_num) (by norm_num) c_29.2, P_29]
  rintro ⟨h1, -⟩
  exact npm 53 122069683 _ (by norm_num : 53 * 122069683 = 6469693230 - 31) (by norm_num) (by norm_num) h1

theorem P_31 : primorial 31 = 200560490130 := by
  rw [c_29.1, P_29]

theorem c_31 : primorial 37 = 37 * primorial 31 ∧ Nat.count Nat.Prime 37 = Nat.count Nat.Prime 31 + 1 :=
  consec 31 37 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_31 : ¬ IsTerm 31 := by
  rw [term_iff 31 37 (by norm_num) (by norm_num) c_31.2, P_31]
  rintro ⟨-, h1⟩
  exact npm 433 463188199 _ (by norm_num : 433 * 463188199 = 200560490130 + 37) (by norm_num) (by norm_num) h1

theorem P_37 : primorial 37 = 7420738134810 := by
  rw [c_31.1, P_31]

theorem c_37 : primorial 41 = 41 * primorial 37 ∧ Nat.count Nat.Prime 41 = Nat.count Nat.Prime 37 + 1 :=
  consec 37 41 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_37 : ¬ IsTerm 37 := by
  rw [term_iff 37 41 (by norm_num) (by norm_num) c_37.2, P_37]
  rintro ⟨h1, -⟩
  exact npm 79 93933394111 _ (by norm_num : 79 * 93933394111 = 7420738134810 - 41) (by norm_num) (by norm_num) h1

theorem P_41 : primorial 41 = 304250263527210 := by
  rw [c_37.1, P_37]

theorem c_41 : primorial 43 = 43 * primorial 41 ∧ Nat.count Nat.Prime 43 = Nat.count Nat.Prime 41 + 1 :=
  consec 41 43 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_41 : ¬ IsTerm 41 := by
  rw [term_iff 41 43 (by norm_num) (by norm_num) c_41.2, P_41]
  rintro ⟨h1, -⟩
  exact npm 163 1866566033909 _ (by norm_num : 163 * 1866566033909 = 304250263527210 - 43) (by norm_num) (by norm_num) h1

theorem P_43 : primorial 43 = 13082761331670030 := by
  rw [c_41.1, P_41]

theorem c_43 : primorial 47 = 47 * primorial 43 ∧ Nat.count Nat.Prime 47 = Nat.count Nat.Prime 43 + 1 :=
  consec 43 47 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_43 : ¬ IsTerm 43 := by
  rw [term_iff 43 47 (by norm_num) (by norm_num) c_43.2, P_43]
  rintro ⟨h1, -⟩
  exact npm 181 72280449346243 _ (by norm_num : 181 * 72280449346243 = 13082761331670030 - 47) (by norm_num) (by norm_num) h1

theorem P_47 : primorial 47 = 614889782588491410 := by
  rw [c_43.1, P_43]

theorem c_47 : primorial 53 = 53 * primorial 47 ∧ Nat.count Nat.Prime 53 = Nat.count Nat.Prime 47 + 1 :=
  consec 47 53 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_47 : ¬ IsTerm 47 := by
  rw [term_iff 47 53 (by norm_num) (by norm_num) c_47.2, P_47]
  rintro ⟨h1, -⟩
  exact npm 61 10080160370303137 _ (by norm_num : 61 * 10080160370303137 = 614889782588491410 - 53) (by norm_num) (by norm_num) h1

theorem P_53 : primorial 53 = 32589158477190044730 := by
  rw [c_47.1, P_47]

theorem c_53 : primorial 59 = 59 * primorial 53 ∧ Nat.count Nat.Prime 59 = Nat.count Nat.Prime 53 + 1 :=
  consec 53 59 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_53 : ¬ IsTerm 53 := by
  rw [term_iff 53 59 (by norm_num) (by norm_num) c_53.2, P_53]
  rintro ⟨h1, -⟩
  exact npm 1619 20129189917967909 _ (by norm_num : 1619 * 20129189917967909 = 32589158477190044730 - 59) (by norm_num) (by norm_num) h1

theorem P_59 : primorial 59 = 1922760350154212639070 := by
  rw [c_53.1, P_53]

theorem c_59 : primorial 61 = 61 * primorial 59 ∧ Nat.count Nat.Prime 61 = Nat.count Nat.Prime 59 + 1 :=
  consec 59 61 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_59 : ¬ IsTerm 59 := by
  rw [term_iff 59 61 (by norm_num) (by norm_num) c_59.2, P_59]
  rintro ⟨h1, -⟩
  exact npm 14669 131076443530861861 _ (by norm_num : 14669 * 131076443530861861 = 1922760350154212639070 - 61) (by norm_num) (by norm_num) h1

theorem P_61 : primorial 61 = 117288381359406970983270 := by
  rw [c_59.1, P_59]

theorem c_61 : primorial 67 = 67 * primorial 61 ∧ Nat.count Nat.Prime 67 = Nat.count Nat.Prime 61 + 1 :=
  consec 61 67 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_61 : ¬ IsTerm 61 := by
  rw [term_iff 61 67 (by norm_num) (by norm_num) c_61.2, P_61]
  rintro ⟨h1, -⟩
  exact npm 307 382046844818915214929 _ (by norm_num : 307 * 382046844818915214929 = 117288381359406970983270 - 67) (by norm_num) (by norm_num) h1

theorem P_67 : primorial 67 = 7858321551080267055879090 := by
  rw [c_61.1, P_61]

theorem c_67 : primorial 71 = 71 * primorial 67 ∧ Nat.count Nat.Prime 71 = Nat.count Nat.Prime 67 + 1 :=
  consec 67 71 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_67 : ¬ IsTerm 67 := by
  rw [term_iff 67 71 (by norm_num) (by norm_num) c_67.2, P_67]
  rintro ⟨h1, -⟩
  exact npm 103 76294383991070553940573 _ (by norm_num : 103 * 76294383991070553940573 = 7858321551080267055879090 - 71) (by norm_num) (by norm_num) h1

theorem P_71 : primorial 71 = 557940830126698960967415390 := by
  rw [c_67.1, P_67]

theorem c_71 : primorial 73 = 73 * primorial 71 ∧ Nat.count Nat.Prime 73 = Nat.count Nat.Prime 71 + 1 :=
  consec 71 73 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_71 : ¬ IsTerm 71 := by
  rw [term_iff 71 73 (by norm_num) (by norm_num) c_71.2, P_71]
  rintro ⟨-, h1⟩
  exact npm 5879 94904036422299534098897 _ (by norm_num : 5879 * 94904036422299534098897 = 557940830126698960967415390 + 73) (by norm_num) (by norm_num) h1

theorem P_73 : primorial 73 = 40729680599249024150621323470 := by
  rw [c_71.1, P_71]

theorem c_73 : primorial 79 = 79 * primorial 73 ∧ Nat.count Nat.Prime 79 = Nat.count Nat.Prime 73 + 1 :=
  consec 73 79 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_73 : ¬ IsTerm 73 := by
  rw [term_iff 73 79 (by norm_num) (by norm_num) c_73.2, P_73]
  rintro ⟨h1, -⟩
  exact npm 907 44905932303471911963198813 _ (by norm_num : 907 * 44905932303471911963198813 = 40729680599249024150621323470 - 79) (by norm_num) (by norm_num) h1

theorem P_79 : primorial 79 = 3217644767340672907899084554130 := by
  rw [c_73.1, P_73]

theorem c_79 : primorial 83 = 83 * primorial 79 ∧ Nat.count Nat.Prime 83 = Nat.count Nat.Prime 79 + 1 :=
  consec 79 83 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_79 : ¬ IsTerm 79 := by
  rw [term_iff 79 83 (by norm_num) (by norm_num) c_79.2, P_79]
  rintro ⟨-, h1⟩
  exact npm 1783 1804624098340254014525566211 _ (by norm_num : 1783 * 1804624098340254014525566211 = 3217644767340672907899084554130 + 83) (by norm_num) (by norm_num) h1

theorem P_83 : primorial 83 = 267064515689275851355624017992790 := by
  rw [c_79.1, P_79]

theorem c_83 : primorial 89 = 89 * primorial 83 ∧ Nat.count Nat.Prime 89 = Nat.count Nat.Prime 83 + 1 :=
  consec 83 89 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_83 : ¬ IsTerm 83 := by
  rw [term_iff 83 89 (by norm_num) (by norm_num) c_83.2, P_83]
  rintro ⟨-, h1⟩
  exact npm 4903 54469613642520059423949422393 _ (by norm_num : 4903 * 54469613642520059423949422393 = 267064515689275851355624017992790 + 89) (by norm_num) (by norm_num) h1

theorem P_89 : primorial 89 = 23768741896345550770650537601358310 := by
  rw [c_83.1, P_83]

theorem c_89 : primorial 97 = 97 * primorial 89 ∧ Nat.count Nat.Prime 97 = Nat.count Nat.Prime 89 + 1 :=
  consec 89 97 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_89 : ¬ IsTerm 89 := by
  rw [term_iff 89 97 (by norm_num) (by norm_num) c_89.2, P_89]
  rintro ⟨-, h1⟩
  exact npm 10279098043 2312337307895600035250149 _ (by norm_num : 10279098043 * 2312337307895600035250149 = 23768741896345550770650537601358310 + 97) (by norm_num) (by norm_num) h1

theorem P_97 : primorial 97 = 2305567963945518424753102147331756070 := by
  rw [c_89.1, P_89]

theorem c_97 : primorial 101 = 101 * primorial 97 ∧ Nat.count Nat.Prime 101 = Nat.count Nat.Prime 97 + 1 :=
  consec 97 101 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_97 : ¬ IsTerm 97 := by
  rw [term_iff 97 101 (by norm_num) (by norm_num) c_97.2, P_97]
  rintro ⟨-, h1⟩
  exact npm 191 12071036460447740443733519095977781 _ (by norm_num : 191 * 12071036460447740443733519095977781 = 2305567963945518424753102147331756070 + 101) (by norm_num) (by norm_num) h1

theorem P_101 : primorial 101 = 232862364358497360900063316880507363070 := by
  rw [c_97.1, P_97]

theorem c_101 : primorial 103 = 103 * primorial 101 ∧ Nat.count Nat.Prime 103 = Nat.count Nat.Prime 101 + 1 :=
  consec 101 103 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_101 : ¬ IsTerm 101 := by
  rw [term_iff 101 103 (by norm_num) (by norm_num) c_101.2, P_101]
  rintro ⟨-, h1⟩
  exact npm 131 1777575300446544739695139823515323383 _ (by norm_num : 131 * 1777575300446544739695139823515323383 = 232862364358497360900063316880507363070 + 103) (by norm_num) (by norm_num) h1

theorem P_103 : primorial 103 = 23984823528925228172706521638692258396210 := by
  rw [c_101.1, P_101]

theorem c_103 : primorial 107 = 107 * primorial 103 ∧ Nat.count Nat.Prime 107 = Nat.count Nat.Prime 103 + 1 :=
  consec 103 107 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_103 : ¬ IsTerm 103 := by
  rw [term_iff 103 107 (by norm_num) (by norm_num) c_103.2, P_103]
  rintro ⟨-, h1⟩
  exact npm 109 220044252558947047456023134299928976113 _ (by norm_num : 109 * 220044252558947047456023134299928976113 = 23984823528925228172706521638692258396210 + 107) (by norm_num) (by norm_num) h1

theorem P_107 : primorial 107 = 2566376117594999414479597815340071648394470 := by
  rw [c_103.1, P_103]

theorem c_107 : primorial 109 = 109 * primorial 107 ∧ Nat.count Nat.Prime 109 = Nat.count Nat.Prime 107 + 1 :=
  consec 107 109 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_107 : ¬ IsTerm 107 := by
  rw [term_iff 107 109 (by norm_num) (by norm_num) c_107.2, P_107]
  rintro ⟨-, h1⟩
  exact npm 163 15744638758251530150181581689202893548433 _ (by norm_num : 163 * 15744638758251530150181581689202893548433 = 2566376117594999414479597815340071648394470 + 109) (by norm_num) (by norm_num) h1

theorem P_109 : primorial 109 = 279734996817854936178276161872067809674997230 := by
  rw [c_107.1, P_107]

theorem c_109 : primorial 113 = 113 * primorial 109 ∧ Nat.count Nat.Prime 113 = Nat.count Nat.Prime 109 + 1 :=
  consec 109 113 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_109 : ¬ IsTerm 109 := by
  rw [term_iff 109 113 (by norm_num) (by norm_num) c_109.2, P_109]
  rintro ⟨-, h1⟩
  exact npm 337 830074174533694172635834308225720503486639 _ (by norm_num : 337 * 830074174533694172635834308225720503486639 = 279734996817854936178276161872067809674997230 + 113) (by norm_num) (by norm_num) h1

theorem P_113 : primorial 113 = 31610054640417607788145206291543662493274686990 := by
  rw [c_109.1, P_109]

theorem c_113 : primorial 127 = 127 * primorial 113 ∧ Nat.count Nat.Prime 127 = Nat.count Nat.Prime 113 + 1 :=
  consec 113 127 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_113 : ¬ IsTerm 113 := by
  rw [term_iff 113 127 (by norm_num) (by norm_num) c_113.2, P_113]
  rintro ⟨h1, -⟩
  exact npm 10289 3072218353622082591908368771653577849477567 _ (by norm_num : 10289 * 3072218353622082591908368771653577849477567 = 31610054640417607788145206291543662493274686990 - 127) (by norm_num) (by norm_num) h1

theorem P_127 : primorial 127 = 4014476939333036189094441199026045136645885247730 := by
  rw [c_113.1, P_113]

theorem c_127 : primorial 131 = 131 * primorial 127 ∧ Nat.count Nat.Prime 131 = Nat.count Nat.Prime 127 + 1 :=
  consec 127 131 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_127 : ¬ IsTerm 127 := by
  rw [term_iff 127 131 (by norm_num) (by norm_num) c_127.2, P_127]
  rintro ⟨-, h1⟩
  exact npm 673327 5962150543989823947494220785778745151532443 _ (by norm_num : 673327 * 5962150543989823947494220785778745151532443 = 4014476939333036189094441199026045136645885247730 + 131) (by norm_num) (by norm_num) h1

theorem P_131 : primorial 131 = 525896479052627740771371797072411912900610967452630 := by
  rw [c_127.1, P_127]

theorem c_131 : primorial 137 = 137 * primorial 131 ∧ Nat.count Nat.Prime 137 = Nat.count Nat.Prime 131 + 1 :=
  consec 131 137 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_131 : ¬ IsTerm 131 := by
  rw [term_iff 131 137 (by norm_num) (by norm_num) c_131.2, P_131]
  rintro ⟨h1, -⟩
  exact npm 1049 501331247905269533623805335626703444137856022357 _ (by norm_num : 1049 * 501331247905269533623805335626703444137856022357 = 525896479052627740771371797072411912900610967452630 - 137) (by norm_num) (by norm_num) h1

theorem P_137 : primorial 137 = 72047817630210000485677936198920432067383702541010310 := by
  rw [c_131.1, P_131]

theorem c_137 : primorial 139 = 139 * primorial 137 ∧ Nat.count Nat.Prime 139 = Nat.count Nat.Prime 137 + 1 :=
  consec 137 139 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_137 : ¬ IsTerm 137 := by
  rw [term_iff 137 139 (by norm_num) (by norm_num) c_137.2, P_137]
  rintro ⟨-, h1⟩
  exact npm 181 398054241050883980583856001099007911974495594149229 _ (by norm_num : 181 * 398054241050883980583856001099007911974495594149229 = 72047817630210000485677936198920432067383702541010310 + 139) (by norm_num) (by norm_num) h1

theorem P_139 : primorial 139 = 10014646650599190067509233131649940057366334653200433090 := by
  rw [c_137.1, P_137]

theorem c_139 : primorial 149 = 149 * primorial 139 ∧ Nat.count Nat.Prime 149 = Nat.count Nat.Prime 139 + 1 :=
  consec 139 149 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_139 : ¬ IsTerm 139 := by
  rw [term_iff 139 149 (by norm_num) (by norm_num) c_139.2, P_139]
  rintro ⟨h1, -⟩
  exact npm 173 57888130928319017731267243535548786458764940191910017 _ (by norm_num : 173 * 57888130928319017731267243535548786458764940191910017 = 10014646650599190067509233131649940057366334653200433090 - 149) (by norm_num) (by norm_num) h1

theorem P_149 : primorial 149 = 1492182350939279320058875736615841068547583863326864530410 := by
  rw [c_139.1, P_139]

theorem c_149 : primorial 151 = 151 * primorial 149 ∧ Nat.count Nat.Prime 151 = Nat.count Nat.Prime 149 + 1 :=
  consec 149 151 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_149 : ¬ IsTerm 149 := by
  rw [term_iff 149 151 (by norm_num) (by norm_num) c_149.2, P_149]
  rintro ⟨-, h1⟩
  exact npm 155450515001 9599082710852905423620004290061188052400615561 _ (by norm_num : 155450515001 * 9599082710852905423620004290061188052400615561 = 1492182350939279320058875736615841068547583863326864530410 + 151) (by norm_num) (by norm_num) h1

theorem P_151 : primorial 151 = 225319534991831177328890236228992001350685163362356544091910 := by
  rw [c_149.1, P_149]

theorem c_151 : primorial 157 = 157 * primorial 151 ∧ Nat.count Nat.Prime 157 = Nat.count Nat.Prime 151 + 1 :=
  consec 151 157 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_151 : ¬ IsTerm 151 := by
  rw [term_iff 151 157 (by norm_num) (by norm_num) c_151.2, P_151]
  rintro ⟨h1, -⟩
  exact npm 6217 36242485924373681410469717907188676427647605494990597409 _ (by norm_num : 6217 * 36242485924373681410469717907188676427647605494990597409 = 225319534991831177328890236228992001350685163362356544091910 - 157) (by norm_num) (by norm_num) h1

theorem P_157 : primorial 157 = 35375166993717494840635767087951744212057570647889977422429870 := by
  rw [c_151.1, P_151]

theorem c_157 : primorial 163 = 163 * primorial 157 ∧ Nat.count Nat.Prime 163 = Nat.count Nat.Prime 157 + 1 :=
  consec 157 163 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_157 : ¬ IsTerm 157 := by
  rw [term_iff 157 163 (by norm_num) (by norm_num) c_157.2, P_157]
  rintro ⟨h1, -⟩
  exact npm 2749 12868376498260274587353862163678335471828872552888314813543 _ (by norm_num : 2749 * 12868376498260274587353862163678335471828872552888314813543 = 35375166993717494840635767087951744212057570647889977422429870 - 163) (by norm_num) (by norm_num) h1

theorem P_163 : primorial 163 = 5766152219975951659023630035336134306565384015606066319856068810 := by
  rw [c_157.1, P_157]

theorem c_163 : primorial 167 = 167 * primorial 163 ∧ Nat.count Nat.Prime 167 = Nat.count Nat.Prime 163 + 1 :=
  consec 163 167 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_163 : ¬ IsTerm 163 := by
  rw [term_iff 163 167 (by norm_num) (by norm_num) c_163.2, P_163]
  rintro ⟨-, h1⟩
  exact npm 1229 4691743059378317053721423950639653626171996758019582034057013 _ (by norm_num : 1229 * 4691743059378317053721423950639653626171996758019582034057013 = 5766152219975951659023630035336134306565384015606066319856068810 + 167) (by norm_num) (by norm_num) h1

theorem P_167 : primorial 167 = 962947420735983927056946215901134429196419130606213075415963491270 := by
  rw [c_163.1, P_163]

theorem c_167 : primorial 173 = 173 * primorial 167 ∧ Nat.count Nat.Prime 173 = Nat.count Nat.Prime 167 + 1 :=
  consec 167 173 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_167 : ¬ IsTerm 167 := by
  rw [term_iff 167 173 (by norm_num) (by norm_num) c_167.2, P_167]
  rintro ⟨-, h1⟩
  exact npm 263 3661397037018950292992190934985302012153684907247958461657655861 _ (by norm_num : 263 * 3661397037018950292992190934985302012153684907247958461657655861 = 962947420735983927056946215901134429196419130606213075415963491270 + 173) (by norm_num) (by norm_num) h1

theorem P_173 : primorial 173 = 166589903787325219380851695350896256250980509594874862046961683989710 := by
  rw [c_167.1, P_167]

theorem c_173 : primorial 179 = 179 * primorial 173 ∧ Nat.count Nat.Prime 179 = Nat.count Nat.Prime 173 + 1 :=
  consec 173 179 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_173 : ¬ IsTerm 173 := by
  rw [term_iff 173 179 (by norm_num) (by norm_num) c_173.2, P_173]
  rintro ⟨-, h1⟩
  exact npm 19069 8736163605187750767258466377413406903926818899516223296814813781 _ (by norm_num : 19069 * 8736163605187750767258466377413406903926818899516223296814813781 = 166589903787325219380851695350896256250980509594874862046961683989710 + 179) (by norm_num) (by norm_num) h1

theorem P_179 : primorial 179 = 29819592777931214269172453467810429868925511217482600306406141434158090 := by
  rw [c_173.1, P_173]

theorem c_179 : primorial 181 = 181 * primorial 179 ∧ Nat.count Nat.Prime 181 = Nat.count Nat.Prime 179 + 1 :=
  consec 179 181 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_179 : ¬ IsTerm 179 := by
  rw [term_iff 179 181 (by norm_num) (by norm_num) c_179.2, P_179]
  rintro ⟨h1, -⟩
  exact npm 499 59758702961786000539423754444509879496844711858682565744300884637591 _ (by norm_num : 499 * 59758702961786000539423754444509879496844711858682565744300884637591 = 29819592777931214269172453467810429868925511217482600306406141434158090 - 181) (by norm_num) (by norm_num) h1

theorem P_181 : primorial 181 = 5397346292805549782720214077673687806275517530364350655459511599582614290 := by
  rw [c_179.1, P_179]

theorem c_181 : primorial 191 = 191 * primorial 181 ∧ Nat.count Nat.Prime 191 = Nat.count Nat.Prime 181 + 1 :=
  consec 181 191 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_181 : ¬ IsTerm 181 := by
  rw [term_iff 181 191 (by norm_num) (by norm_num) c_181.2, P_181]
  rintro ⟨h1, -⟩
  exact npm 443 12183625943127651879729602884139250127032770948903726084558716929080393 _ (by norm_num : 443 * 12183625943127651879729602884139250127032770948903726084558716929080393 = 5397346292805549782720214077673687806275517530364350655459511599582614290 - 191) (by norm_num) (by norm_num) h1

theorem P_191 : primorial 191 = 1030893141925860008499560888835674370998623848299590975192766715520279329390 := by
  rw [c_181.1, P_181]

theorem c_191 : primorial 193 = 193 * primorial 191 ∧ Nat.count Nat.Prime 193 = Nat.count Nat.Prime 191 + 1 :=
  consec 191 193 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_191 : ¬ IsTerm 191 := by
  rw [term_iff 191 193 (by norm_num) (by norm_num) c_191.2, P_191]
  rintro ⟨-, h1⟩
  exact npm 211 4885749487800284400471852553723575218002956627012279503283254575925494453 _ (by norm_num : 211 * 4885749487800284400471852553723575218002956627012279503283254575925494453 = 1030893141925860008499560888835674370998623848299590975192766715520279329390 + 193) (by norm_num) (by norm_num) h1

theorem P_193 : primorial 193 = 198962376391690981640415251545285153602734402721821058212203976095413910572270 := by
  rw [c_191.1, P_191]

theorem c_193 : primorial 197 = 197 * primorial 193 ∧ Nat.count Nat.Prime 197 = Nat.count Nat.Prime 193 + 1 :=
  consec 193 197 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_193 : ¬ IsTerm 193 := by
  rw [term_iff 193 197 (by norm_num) (by norm_num) c_193.2, P_193]
  rintro ⟨h1, -⟩
  exact npm 6969739395919113242911577 28546601973122041204640052342326951335908079481562449 _ (by norm_num : 6969739395919113242911577 * 28546601973122041204640052342326951335908079481562449 = 198962376391690981640415251545285153602734402721821058212203976095413910572270 - 197) (by norm_num) (by norm_num) h1

theorem P_197 : primorial 197 = 39195588149163123383161804554421175259738677336198748467804183290796540382737190 := by
  rw [c_193.1, P_193]

theorem c_197 : primorial 199 = 199 * primorial 197 ∧ Nat.count Nat.Prime 199 = Nat.count Nat.Prime 197 + 1 :=
  consec 197 199 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_197 : ¬ IsTerm 197 := by
  rw [term_iff 197 199 (by norm_num) (by norm_num) c_197.2, P_197]
  rintro ⟨h1, -⟩
  exact npm 10867 3606845325219759214425490434749348970252938008300243716555091864433287971173 _ (by norm_num : 10867 * 3606845325219759214425490434749348970252938008300243716555091864433287971173 = 39195588149163123383161804554421175259738677336198748467804183290796540382737190 - 199) (by norm_num) (by norm_num) h1

theorem P_199 : primorial 199 = 7799922041683461553249199106329813876687996789903550945093032474868511536164700810 := by
  rw [c_197.1, P_197]

theorem c_199 : primorial 211 = 211 * primorial 199 ∧ Nat.count Nat.Prime 211 = Nat.count Nat.Prime 199 + 1 :=
  consec 199 211 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_199 : ¬ IsTerm 199 := by
  rw [term_iff 199 211 (by norm_num) (by norm_num) c_199.2, P_199]
  rintro ⟨h1, -⟩
  exact npm 9521 819233488255798923773679141511376313064593718086708428221093632482776130255719 _ (by norm_num : 9521 * 819233488255798923773679141511376313064593718086708428221093632482776130255719 = 7799922041683461553249199106329813876687996789903550945093032474868511536164700810 - 211) (by norm_num) (by norm_num) h1

theorem P_211 : primorial 211 = 1645783550795210387735581011435590727981167322669649249414629852197255934130751870910 := by
  rw [c_199.1, P_199]

theorem c_211 : primorial 223 = 223 * primorial 211 ∧ Nat.count Nat.Prime 223 = Nat.count Nat.Prime 211 + 1 :=
  consec 211 223 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_211 : ¬ IsTerm 211 := by
  rw [term_iff 211 223 (by norm_num) (by norm_num) c_211.2, P_211]
  rintro ⟨h1, -⟩
  exact npm 541 3042113772264714210232127562727524450981824995692512475812624495743541467894180907 _ (by norm_num : 541 * 3042113772264714210232127562727524450981824995692512475812624495743541467894180907 = 1645783550795210387735581011435590727981167322669649249414629852197255934130751870910 - 223) (by norm_num) (by norm_num) h1

theorem P_223 : primorial 223 = 367009731827331916465034565550136732339800312955331782619462457039988073311157667212930 := by
  rw [c_211.1, P_211]

theorem c_223 : primorial 227 = 227 * primorial 223 ∧ Nat.count Nat.Prime 227 = Nat.count Nat.Prime 223 + 1 :=
  consec 223 227 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_223 : ¬ IsTerm 223 := by
  rw [term_iff 223 227 (by norm_num) (by norm_num) c_223.2, P_223]
  rintro ⟨h1, -⟩
  exact npm 2579 142306991790357470517655899786792063722295584705440784265010646390069047425807548357 _ (by norm_num : 2579 * 142306991790357470517655899786792063722295584705440784265010646390069047425807548357 = 367009731827331916465034565550136732339800312955331782619462457039988073311157667212930 - 227) (by norm_num) (by norm_num) h1

theorem P_227 : primorial 227 = 83311209124804345037562846379881038241134671040860314654617977748077292641632790457335110 := by
  rw [c_223.1, P_223]

theorem c_227 : primorial 229 = 229 * primorial 227 ∧ Nat.count Nat.Prime 229 = Nat.count Nat.Prime 227 + 1 :=
  consec 227 229 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_227 : ¬ IsTerm 227 := by
  rw [term_iff 227 229 (by norm_num) (by norm_num) c_227.2, P_227]
  rintro ⟨h1, -⟩
  exact npm 443 188061420146285203245062858645329657429197903026772719310650062636743324247478082296467 _ (by norm_num : 443 * 188061420146285203245062858645329657429197903026772719310650062636743324247478082296467 = 83311209124804345037562846379881038241134671040860314654617977748077292641632790457335110 - 229) (by norm_num) (by norm_num) h1

theorem P_229 : primorial 229 = 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740190 := by
  rw [c_227.1, P_227]

theorem c_229 : primorial 233 = 233 * primorial 229 ∧ Nat.count Nat.Prime 233 = Nat.count Nat.Prime 229 + 1 :=
  consec 229 233 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_229 : ¬ IsTerm 229 := by
  rw [term_iff 229 233 (by norm_num) (by norm_num) c_229.2, P_229]
  rintro ⟨-, h1⟩
  exact npm 1008851 18910886632000359828757558669211566184917138079217854822870291950257966751218870789373 _ (by norm_num : 1008851 * 18910886632000359828757558669211566184917138079217854822870291950257966751218870789373 = 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740190 + 233) (by norm_num) (by norm_num) h1

theorem P_233 : primorial 233 = 4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029464270 := by
  rw [c_229.1, P_229]

theorem c_233 : primorial 239 = 239 * primorial 233 ∧ Nat.count Nat.Prime 239 = Nat.count Nat.Prime 233 + 1 :=
  consec 233 239 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_233 : ¬ IsTerm 233 := by
  rw [term_iff 233 239 (by norm_num) (by norm_num) c_233.2, P_233]
  rintro ⟨h1, -⟩
  exact npm 1213 3664662972194711820419819286307759734074379754927604129452969034381005856124980049820304587 _ (by norm_num : 1213 * 3664662972194711820419819286307759734074379754927604129452969034381005856124980049820304587 = 4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029464270 - 239) (by norm_num) (by norm_num) h1

theorem P_239 : primorial 239 = 1062411448280052319722448549835623701226301211611796930357321893850294264731624591303255041960530 := by
  rw [c_233.1, P_233]

theorem c_239 : primorial 241 = 241 * primorial 239 ∧ Nat.count Nat.Prime 241 = Nat.count Nat.Prime 239 + 1 :=
  consec 239 241 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_239 : ¬ IsTerm 239 := by
  rw [term_iff 239 241 (by norm_num) (by norm_num) c_239.2, P_239]
  rintro ⟨h1, -⟩
  exact npm 2017 526728531621245572495016633532783193468666936842735215843987056941147379638881800348663878017 _ (by norm_num : 2017 * 526728531621245572495016633532783193468666936842735215843987056941147379638881800348663878017 = 1062411448280052319722448549835623701226301211611796930357321893850294264731624591303255041960530 - 241) (by norm_num) (by norm_num) h1

theorem P_241 : primorial 241 = 256041159035492609053110100510385311995538591998443060216114576417920917800321526504084465112487730 := by
  rw [c_239.1, P_239]

theorem c_241 : primorial 251 = 251 * primorial 241 ∧ Nat.count Nat.Prime 251 = Nat.count Nat.Prime 241 + 1 :=
  consec 241 251 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_241 : ¬ IsTerm 241 := by
  rw [term_iff 241 251 (by norm_num) (by norm_num) c_241.2, P_241]
  rintro ⟨h1, -⟩
  exact npm 2671 95859662686444256478139311310514905277251438411996653019885651972265412879191885624891226174649 _ (by norm_num : 2671 * 95859662686444256478139311310514905277251438411996653019885651972265412879191885624891226174649 = 256041159035492609053110100510385311995538591998443060216114576417920917800321526504084465112487730 - 251) (by norm_num) (by norm_num) h1

theorem P_251 : primorial 251 = 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 := by
  rw [c_241.1, P_241]

theorem c_251 : primorial 257 = 257 * primorial 251 ∧ Nat.count Nat.Prime 257 = Nat.count Nat.Prime 251 + 1 :=
  consec 251 257 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_251 : ¬ IsTerm 251 := by
  rw [term_iff 251 257 (by norm_num) (by norm_num) c_251.2, P_251]
  rintro ⟨-, h1⟩
  exact npm 80207 801255886866590757319568556710844605968059977204099493987367170956377253455193476286673242276041 _ (by norm_num : 80207 * 801255886866590757319568556710844605968059977204099493987367170956377253455193476286673242276041 = 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 + 257) (by norm_num) (by norm_num) h1

theorem P_257 : primorial 257 = 16516447045902521732188973253623425320896207954043566485360902980990824644545340710198976591011245999110 := by
  rw [c_251.1, P_251]

theorem c_257 : primorial 263 = 263 * primorial 257 ∧ Nat.count Nat.Prime 263 = Nat.count Nat.Prime 257 + 1 :=
  consec 257 263 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_257 : ¬ IsTerm 257 := by
  rw [term_iff 257 263 (by norm_num) (by norm_num) c_257.2, P_257]
  rintro ⟨h1, -⟩
  exact npm 293 56370126436527377925559635677895649559372723392640158653108883894166637012100138942658623177512784979 _ (by norm_num : 293 * 56370126436527377925559635677895649559372723392640158653108883894166637012100138942658623177512784979 = 16516447045902521732188973253623425320896207954043566485360902980990824644545340710198976591011245999110 - 263) (by norm_num) (by norm_num) h1

theorem P_263 : primorial 263 = 4343825573072363215565699965702960859395702691913457985649917484000586881515424606782330843435957697765930 := by
  rw [c_257.1, P_257]

theorem c_263 : primorial 269 = 269 * primorial 263 ∧ Nat.count Nat.Prime 269 = Nat.count Nat.Prime 263 + 1 :=
  consec 263 269 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_263 : ¬ IsTerm 263 := by
  rw [term_iff 263 269 (by norm_num) (by norm_num) c_263.2, P_263]
  rintro ⟨h1, -⟩
  exact npm 1427 3044026330113779408245059541487709081566715271137672029187047991591161094264488161725529673045520460943 _ (by norm_num : 1427 * 3044026330113779408245059541487709081566715271137672029187047991591161094264488161725529673045520460943 = 4343825573072363215565699965702960859395702691913457985649917484000586881515424606782330843435957697765930 - 269) (by norm_num) (by norm_num) h1

theorem P_269 : primorial 269 = 1168489079156465704987173290774096471177444024124720198139827803196157871127649219224446996884272620699035170 := by
  rw [c_263.1, P_263]

theorem c_269 : primorial 271 = 271 * primorial 269 ∧ Nat.count Nat.Prime 271 = Nat.count Nat.Prime 269 + 1 :=
  consec 269 271 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_269 : ¬ IsTerm 269 := by
  rw [term_iff 269 271 (by norm_num) (by norm_num) c_269.2, P_269]
  rintro ⟨-, h1⟩
  exact npm 3709 315041541967232597731780342619060790287798334894774925354496576758198401490334111411282555104953524049349 _ (by norm_num : 3709 * 315041541967232597731780342619060790287798334894774925354496576758198401490334111411282555104953524049349 = 1168489079156465704987173290774096471177444024124720198139827803196157871127649219224446996884272620699035170 + 271) (by norm_num) (by norm_num) h1

theorem P_271 : primorial 271 = 316660540451402206051523961799780143689087330537799173695893334666158783075592938409825136155637880209438531070 := by
  rw [c_269.1, P_269]

theorem c_271 : primorial 277 = 277 * primorial 271 ∧ Nat.count Nat.Prime 277 = Nat.count Nat.Prime 271 + 1 :=
  consec 271 277 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_271 : ¬ IsTerm 271 := by
  rw [term_iff 271 277 (by norm_num) (by norm_num) c_271.2, P_271]
  rintro ⟨-, h1⟩
  exact npm 23059 13732622422975940242487703794604282219050580273984091838149674082404214539901684305903340828120815308965633 _ (by norm_num : 23059 * 13732622422975940242487703794604282219050580273984091838149674082404214539901684305903340828120815308965633 = 316660540451402206051523961799780143689087330537799173695893334666158783075592938409825136155637880209438531070 + 277) (by norm_num) (by norm_num) h1

theorem P_277 : primorial 277 = 87714969705038411076272137418539099801877190558970371113762453702525982911939243939521562715111692818014473106390 := by
  rw [c_271.1, P_271]

theorem c_277 : primorial 281 = 281 * primorial 277 ∧ Nat.count Nat.Prime 281 = Nat.count Nat.Prime 277 + 1 :=
  consec 277 281 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_277 : ¬ IsTerm 277 := by
  rw [term_iff 277 281 (by norm_num) (by norm_num) c_277.2, P_277]
  rintro ⟨-, h1⟩
  exact npm 881 99562962207762101108140905128875255166716447853541851434463625087997710456230696866653306146551297182763306591 _ (by norm_num : 881 * 99562962207762101108140905128875255166716447853541851434463625087997710456230696866653306146551297182763306591 = 87714969705038411076272137418539099801877190558970371113762453702525982911939243939521562715111692818014473106390 + 281) (by norm_num) (by norm_num) h1

theorem P_281 : primorial 281 = 24647906487115793512432470614609487044327490547070674282967249490409801198254927547005559122946385681862066942895590 := by
  rw [c_277.1, P_277]

theorem c_281 : primorial 283 = 283 * primorial 281 ∧ Nat.count Nat.Prime 283 = Nat.count Nat.Prime 281 + 1 :=
  consec 281 283 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_281 : ¬ IsTerm 281 := by
  rw [term_iff 281 283 (by norm_num) (by norm_num) c_281.2, P_281]
  rintro ⟨h1, -⟩
  exact npm 1777 13870515749643102708178092636246194172384631709099985527837506747557569610723088096232728825518506292550403456891 _ (by norm_num : 1777 * 13870515749643102708178092636246194172384631709099985527837506747557569610723088096232728825518506292550403456891 = 24647906487115793512432470614609487044327490547070674282967249490409801198254927547005559122946385681862066942895590 - 283) (by norm_num) (by norm_num) h1

theorem P_283 : primorial 283 = 6975357535853769564018389183934484833544679824821000822079731605785973739106144495802573231793827147966964944839451970 := by
  rw [c_281.1, P_281]

theorem c_283 : primorial 293 = 293 * primorial 283 ∧ Nat.count Nat.Prime 293 = Nat.count Nat.Prime 283 + 1 :=
  consec 283 293 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_283 : ¬ IsTerm 283 := by
  rw [term_iff 283 293 (by norm_num) (by norm_num) c_283.2, P_283]
  rintro ⟨-, h1⟩
  exact npm 44357 157254943658357633834984087831334058514883329008296341548791207831593068492146549491682783592078525327839234953659 _ (by norm_num : 44357 * 157254943658357633834984087831334058514883329008296341548791207831593068492146549491682783592078525327839234953659 = 6975357535853769564018389183934484833544679824821000822079731605785973739106144495802573231793827147966964944839451970 + 293) (by norm_num) (by norm_num) h1

theorem P_293 : primorial 293 = 2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959427210 := by
  rw [c_283.1, P_283]

theorem c_293 : primorial 307 = 307 * primorial 293 ∧ Nat.count Nat.Prime 307 = Nat.count Nat.Prime 293 + 1 :=
  consec 293 307 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_293 : ¬ IsTerm 293 := by
  rw [term_iff 293 307 (by norm_num) (by norm_num) c_293.2, P_293]
  rintro ⟨-, h1⟩
  exact npm 379 5392558728245790190652738867791039726196810524201987442927074829802876795667810916280089596083354496977099548385117223 _ (by norm_num : 379 * 5392558728245790190652738867791039726196810524201987442927074829802876795667810916280089596083354496977099548385117223 = 2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959427210 + 307) (by norm_num) (by norm_num) h1

theorem P_307 : primorial 307 = 627440385707582426053018125484090845262177494922473844946893937672054123806336803541937264773086545786776463753253544153470 := by
  rw [c_293.1, P_293]

theorem c_307 : primorial 311 = 311 * primorial 307 ∧ Nat.count Nat.Prime 311 = Nat.count Nat.Prime 307 + 1 :=
  consec 307 311 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_307 : ¬ IsTerm 307 := by
  rw [term_iff 307 311 (by norm_num) (by norm_num) c_307.2, P_307]
  rintro ⟨h1, -⟩
  exact npm 6292543 99711735892401915418459297852091093419969874647256895176861554648423399539158779454019982823015519446871712080990713 _ (by norm_num : 6292543 * 99711735892401915418459297852091093419969874647256895176861554648423399539158779454019982823015519446871712080990713 = 627440385707582426053018125484090845262177494922473844946893937672054123806336803541937264773086545786776463753253544153470 - 311) (by norm_num) (by norm_num) h1

theorem P_311 : primorial 311 = 195133959955058134502488637025552252876537200920889365778484014616008832503770745901542489344429915739687480227261852231729170 := by
  rw [c_307.1, P_307]

theorem c_311 : primorial 313 = 313 * primorial 311 ∧ Nat.count Nat.Prime 313 = Nat.count Nat.Prime 311 + 1 :=
  consec 311 313 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_311 : ¬ IsTerm 311 := by
  rw [term_iff 311 313 (by norm_num) (by norm_num) c_311.2, P_311]
  rintro ⟨h1, -⟩
  exact npm 13099 14896859298805873311129753189216906090276906704396470400678220827239394801417722414042483345631721180218908330961283474443 _ (by norm_num : 13099 * 14896859298805873311129753189216906090276906704396470400678220827239394801417722414042483345631721180218908330961283474443 = 195133959955058134502488637025552252876537200920889365778484014616008832503770745901542489344429915739687480227261852231729170 - 313) (by norm_num) (by norm_num) h1

theorem P_313 : primorial 313 = 61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531230210 := by
  rw [c_311.1, P_311]

theorem c_313 : primorial 317 = 317 * primorial 313 ∧ Nat.count Nat.Prime 317 = Nat.count Nat.Prime 313 + 1 :=
  consec 313 317 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_313 : ¬ IsTerm 313 := by
  rw [term_iff 313 317 (by norm_num) (by norm_num) c_313.2, P_313]
  rintro ⟨-, h1⟩
  exact npm 2237 27303052957502546311702701559677181560284373664836107057964012773719608660563363194985605348594798223747063616957067388704171 _ (by norm_num : 2237 * 27303052957502546311702701559677181560284373664836107057964012773719608660563363194985605348594798223747063616957067388704171 = 61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531230210 + 317) (by norm_num) (by norm_num) h1

theorem P_317 : primorial 317 = 19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284399976570 := by
  rw [c_313.1, P_313]

theorem c_317 : primorial 331 = 331 * primorial 317 ∧ Nat.count Nat.Prime 331 = Nat.count Nat.Prime 317 + 1 :=
  consec 317 331 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_317 : ¬ IsTerm 317 := by
  rw [term_iff 317 331 (by norm_num) (by norm_num) c_317.2, P_317]
  rintro ⟨-, h1⟩
  exact npm 739 26199440650474726878851725377959837730261025186159084928155564836556173707519130147627804242548958957520340291785044980087144759 _ (by norm_num : 739 * 26199440650474726878851725377959837730261025186159084928155564836556173707519130147627804242548958957520340291785044980087144759 = 19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284399976570 + 331) (by norm_num) (by norm_num) h1

theorem P_331 : primorial 331 = 6408618978071972467109041692977377947361419109761187605191204559105169094422546906281089567965658301640092918433248067534136392244670 := by
  rw [c_317.1, P_317]

theorem c_331 : primorial 337 = 337 * primorial 331 ∧ Nat.count Nat.Prime 337 = Nat.count Nat.Prime 331 + 1 :=
  consec 331 337 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_331 : ¬ IsTerm 331 := by
  rw [term_iff 331 337 (by norm_num) (by norm_num) c_331.2, P_331]
  rintro ⟨h1, -⟩
  exact npm 883 7257779137114351604880001917301673779571256069944719824678600859688753221316587662832491016948650398233400813627687505701173717151 _ (by norm_num : 883 * 7257779137114351604880001917301673779571256069944719824678600859688753221316587662832491016948650398233400813627687505701173717151 = 6408618978071972467109041692977377947361419109761187605191204559105169094422546906281089567965658301640092918433248067534136392244670 - 337) (by norm_num) (by norm_num) h1

theorem P_337 : primorial 337 = 2159704595610254721415747050533376368260798239989520222949435936418441984820398307416727184404426847652711313512004598759003964186453790 := by
  rw [c_331.1, P_331]

theorem c_337 : primorial 347 = 347 * primorial 337 ∧ Nat.count Nat.Prime 347 = Nat.count Nat.Prime 337 + 1 :=
  consec 337 347 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_337 : ¬ IsTerm 337 := by
  rw [term_iff 337 347 (by norm_num) (by norm_num) c_337.2, P_337]
  rintro ⟨h1, -⟩
  exact npm 332207 6501080939324742469050161647808072582037098074361829290019282966398787457279341818254062028808624886449446620667248428717648827949 _ (by norm_num : 332207 * 6501080939324742469050161647808072582037098074361829290019282966398787457279341818254062028808624886449446620667248428717648827949 = 2159704595610254721415747050533376368260798239989520222949435936418441984820398307416727184404426847652711313512004598759003964186453790 - 347) (by norm_num) (by norm_num) h1

theorem P_347 : primorial 347 = 749417494676758388331264226535081599786496989276363517363454269937199368732678212673604332988336116135490825788665595769374375572699465130 := by
  rw [c_337.1, P_337]

theorem c_347 : primorial 349 = 349 * primorial 347 ∧ Nat.count Nat.Prime 349 = Nat.count Nat.Prime 347 + 1 :=
  consec 347 349 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_347 : ¬ IsTerm 347 := by
  rw [term_iff 347 349 (by norm_num) (by norm_num) c_347.2, P_347]
  rintro ⟨-, h1⟩
  exact npm 719 1042305277714545741768100454151712934334488163110380413579213170983587439127507945304039406103388200466607546298561329303719576596244041 _ (by norm_num : 719 * 1042305277714545741768100454151712934334488163110380413579213170983587439127507945304039406103388200466607546298561329303719576596244041 = 749417494676758388331264226535081599786496989276363517363454269937199368732678212673604332988336116135490825788665595769374375572699465130 + 349) (by norm_num) (by norm_num) h1

theorem P_349 : primorial 349 = 261546705642188677527611215060743478325487449257450867559845540208082579687704696223087912212929304531286298200244292923511657074872113330370 := by
  rw [c_347.1, P_347]

theorem c_349 : primorial 353 = 353 * primorial 349 ∧ Nat.count Nat.Prime 353 = Nat.count Nat.Prime 349 + 1 :=
  consec 349 353 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_349 : ¬ IsTerm 349 := by
  rw [term_iff 349 353 (by norm_num) (by norm_num) c_349.2, P_349]
  rintro ⟨-, h1⟩
  exact npm 84589 3091970653893398403192036967699623808361458927962865946634261431250902359499517623131706394601299276871535284732580984803126376655027407 _ (by norm_num : 84589 * 3091970653893398403192036967699623808361458927962865946634261431250902359499517623131706394601299276871535284732580984803126376655027407 = 261546705642188677527611215060743478325487449257450867559845540208082579687704696223087912212929304531286298200244292923511657074872113330370 + 353) (by norm_num) (by norm_num) h1

theorem P_353 : primorial 353 = 92325987091692603167246758916442447848897069587880156248625475693453150629759757766750033011164044499544063264686235401999614947429856005620610 := by
  rw [c_349.1, P_349]

theorem c_353 : primorial 359 = 359 * primorial 353 ∧ Nat.count Nat.Prime 359 = Nat.count Nat.Prime 353 + 1 :=
  consec 353 359 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_353 : ¬ IsTerm 353 := by
  rw [term_iff 353 359 (by norm_num) (by norm_num) c_353.2, P_353]
  rintro ⟨-, h1⟩
  exact npm 21247 4345365797133364859379995242455050023480824096949223713871392464510432090636784382112770415172214642045656481606167242528338821830369275927 _ (by norm_num : 21247 * 4345365797133364859379995242455050023480824096949223713871392464510432090636784382112770415172214642045656481606167242528338821830369275927 = 92325987091692603167246758916442447848897069587880156248625475693453150629759757766750033011164044499544063264686235401999614947429856005620610 + 359) (by norm_num) (by norm_num) h1

theorem P_359 : primorial 359 = 33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017798990 := by
  rw [c_353.1, P_353]

theorem c_359 : primorial 367 = 367 * primorial 359 ∧ Nat.count Nat.Prime 367 = Nat.count Nat.Prime 359 + 1 :=
  consec 359 367 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem k_359 : ¬ IsTerm 359 := by
  rw [term_iff 359 367 (by norm_num) (by norm_num) c_359.2, P_359]
  rintro ⟨h1, -⟩
  exact npm 13007 2548245511333716040366078761513249694607061427081492741851045265929859389258380336608231094872598752620613416777301338457589126326387199663089 _ (by norm_num : 13007 * 2548245511333716040366078761513249694607061427081492741851045265929859389258380336608231094872598752620613416777301338457589126326387199663089 = 33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017798990 - 367) (by norm_num) (by norm_num) h1

theorem P_367 : primorial 367 = 12164225777291775545094262227518041831435735609411974226225152299039532954922737365042617099319896354948428967312205572919655268168725818308532229330 := by
  rw [c_359.1, P_359]

theorem c_367 : primorial 373 = 373 * primorial 367 ∧ Nat.count Nat.Prime 373 = Nat.count Nat.Prime 367 + 1 :=
  consec 367 373 (by norm_num) (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem small0 : ∀ p : ℕ, 0 ≤ p → p ≤ 92 → p.Prime → IsTerm p → p = 5 ∨ p = 13 ∨ p = 19 ∨ p = 367 := by
  intro p hlo hhi hp h
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_2
  · exact absurd h k_3
  · exact absurd hp (by norm_num)
  · simp
  · exact absurd hp (by norm_num)
  · exact absurd h k_7
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_11
  · exact absurd hp (by norm_num)
  · simp
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_17
  · exact absurd hp (by norm_num)
  · simp
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_23
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_29
  · exact absurd hp (by norm_num)
  · exact absurd h k_31
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_37
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_41
  · exact absurd hp (by norm_num)
  · exact absurd h k_43
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_47
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_53
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_59
  · exact absurd hp (by norm_num)
  · exact absurd h k_61
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_67
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_71
  · exact absurd hp (by norm_num)
  · exact absurd h k_73
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_79
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_83
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_89
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

theorem small1 : ∀ p : ℕ, 93 ≤ p → p ≤ 184 → p.Prime → IsTerm p → p = 5 ∨ p = 13 ∨ p = 19 ∨ p = 367 := by
  intro p hlo hhi hp h
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_97
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_101
  · exact absurd hp (by norm_num)
  · exact absurd h k_103
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_107
  · exact absurd hp (by norm_num)
  · exact absurd h k_109
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_113
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_127
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_131
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_137
  · exact absurd hp (by norm_num)
  · exact absurd h k_139
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_149
  · exact absurd hp (by norm_num)
  · exact absurd h k_151
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_157
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_163
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_167
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_173
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_179
  · exact absurd hp (by norm_num)
  · exact absurd h k_181
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

theorem small2 : ∀ p : ℕ, 185 ≤ p → p ≤ 276 → p.Prime → IsTerm p → p = 5 ∨ p = 13 ∨ p = 19 ∨ p = 367 := by
  intro p hlo hhi hp h
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_191
  · exact absurd hp (by norm_num)
  · exact absurd h k_193
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_197
  · exact absurd hp (by norm_num)
  · exact absurd h k_199
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_211
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_223
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_227
  · exact absurd hp (by norm_num)
  · exact absurd h k_229
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_233
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_239
  · exact absurd hp (by norm_num)
  · exact absurd h k_241
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_251
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_257
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_263
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_269
  · exact absurd hp (by norm_num)
  · exact absurd h k_271
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

theorem small3 : ∀ p : ℕ, 277 ≤ p → p ≤ 367 → p.Prime → IsTerm p → p = 5 ∨ p = 13 ∨ p = 19 ∨ p = 367 := by
  intro p hlo hhi hp h
  interval_cases p
  · exact absurd h k_277
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_281
  · exact absurd hp (by norm_num)
  · exact absurd h k_283
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_293
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_307
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_311
  · exact absurd hp (by norm_num)
  · exact absurd h k_313
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_317
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_331
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_337
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_347
  · exact absurd hp (by norm_num)
  · exact absurd h k_349
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_353
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd h k_359
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087714.main := by
  intro h1 h2
  have hset : {p : ℕ | IsTerm p} = ((({5, 13, 19, 367} : Finset ℕ)) : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro h
      have hp : p.Prime := by
        obtain ⟨i, -, rfl, -, -⟩ := h
        exact Nat.prime_nth_prime _
      by_cases hle : p ≤ 367
      · by_cases c0 : p ≤ 92
        · exact small0 p (by omega) c0 hp h
        · by_cases c1 : p ≤ 184
          · exact small1 p (by omega) c1 hp h
          · by_cases c2 : p ≤ 276
            · exact small2 p (by omega) c2 hp h
            · exact small3 p (by omega) hle hp h
      · exact absurd h (h2 p (by omega))
    · rintro (rfl | rfl | rfl | rfl)
      exacts [t_5, t_13, t_19, h1]
  rw [hset, Set.ncard_coe_finset]
  rfl

end OMA.R_oeis_a087714_R1
