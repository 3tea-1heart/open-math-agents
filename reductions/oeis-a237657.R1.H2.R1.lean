import OMAReductions.R_oeis_a237657_R1

/-!
Prime ranks and short intervals for A237657, part (ii), first assertion.
Credit: @GearoidDC. Parent split by @eltociear.
Source: https://oeis.org/A237657

Every shift from 1 to π(n) occurs. Chebyshev.pi_ge gives enough room
for a prime within n/(2 log n) for n ≥ 1000. A chain of 318 certified
prime endpoints covers all n below four million. The remaining two
bounds follow on paper from Dusart, Proposition 6.8 (https://arxiv.org/abs/1002.0442).
The cut at log n = 1800 is where the integrated psi estimate in
@Cameron-Lyons's proof of oeis-a240886.R1.H3.R2.H2 becomes available.
The factorial gcd test is inspired by @anywheredoor's primorial test
in OeisA233864.conjecture_1.R2.H1.R1.
-/

namespace OMA.R_oeis_a237657_R1_H2_R1
open Real

def H1 : Prop :=
  ∀ n : ℕ, 4000000 ≤ n → log n < 1800 →
    ∃ q : ℕ, q.Prime ∧ n < q ∧ (q : ℝ) ≤ n + (n : ℝ) / (2 * log n)

def H2 : Prop :=
  ∀ n : ℕ, 4000000 ≤ n → 1800 ≤ log n →
    ∃ q : ℕ, q.Prime ∧ n < q ∧ (q : ℝ) ≤ n + (n : ℝ) / (2 * log n)



theorem rank (n k : ℕ) (hk : 0 < k) (hle : k ≤ n.primeCounting) :
    ∃ p ≤ n, Nat.Prime p ∧ Nat.primeCounting p = k := by
  let p := Nat.nth Nat.Prime (k-1)
  have hp : p.Prime := Nat.prime_nth_prime _
  have hr : p.primeCounting' = k-1 := Nat.primeCounting'_nth_eq _
  have hn : p ≤ n := by
    by_contra! h
    have := Nat.monotone_primeCounting' (show n+1 ≤ p by omega)
    rw [Nat.primeCounting_eq_primeCounting'_succ] at hle
    omega
  refine ⟨p, hn, hp, ?_⟩
  have he : p.primeCounting = p.primeCounting' + 1 := by
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_succ, if_pos hp]
  omega

theorem lower (n : ℕ) (hn : 1000 ≤ n) :
    (n : ℝ) ≤ 2 * log n * n.primeCounting := by
  have h : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have ll : 0 < log n := Real.log_pos (by linarith)
  have h100 := Real.log_le_log (by norm_num : (0:ℝ)<100) (by norm_num : (100:ℝ) ≤ 2^7)
  rw [Real.log_pow] at h100
  have hd := Real.log_le_sub_one_of_pos (show (0:ℝ) < (n+1 : ℝ)/100 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at hd
  have hb := (div_le_iff₀ ll).mp (Chebyshev.pi_ge n)
  norm_num at h100
  nlinarith [Real.log_two_lt_d9, mul_lt_mul_of_pos_left Real.log_two_gt_d9 (show (0:ℝ)<n by linarith)]

theorem width (n : ℕ) (hn : 1000 ≤ n) (hu : n < 4000000) :
    n ≤ 32 * n.primeCounting := by
  have h := Real.log_le_log (show (0:ℝ) < n by positivity)
    (show (n:ℝ) ≤ 2 ^ 22 by exact_mod_cast (show n ≤ 2 ^ 22 by omega))
  rw [Real.log_pow] at h
  norm_num at h
  have hl : 2 * log n ≤ 32 := by linarith [Real.log_two_lt_d9]
  have hw := (lower n hn).trans (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n.primeCounting))
  exact_mod_cast hw

theorem fact_test (b d : ℕ) (_hl : d < b) (hu : b < (d+1)^2)
    (hg : b.Coprime d.factorial) (hb : 2 ≤ b) : b.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hb, ?_⟩
  intro i hi hs hd
  have hs' : b.sqrt < d + 1 := Nat.sqrt_lt'.2 hu
  have hh := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < i) (by omega : i ≤ d))
  rw [show b.gcd d.factorial = 1 from hg] at hh
  have := Nat.dvd_one.mp hh
  omega
theorem chain (xs : List ℕ) (n : ℕ) (hn : 2 ≤ n) (hu : n < 4000000) :
    let step := fun (s : ℕ × ℕ) (b : ℕ) =>
      let d := if b ≤ 2000 then b.sqrt else 2000
      if s.1 < b ∧ d < b ∧ b < (d+1)^2 ∧ b.Coprime d.factorial ∧
          (b ≤ s.1 + s.2 ∨ (1000 ≤ s.1 ∧ 32*(b-s.1) ≤ s.1)) then (b,s.2+1)
      else (0,0)
    n < (xs.foldl step (2,1)).1 →
    ∃ q : ℕ, q.Prime ∧ n < q ∧ q ≤ n + n.primeCounting := by
  intro step
  have aux : ∀ (ys : List ℕ) (a i : ℕ), a ≤ n → i ≤ a.primeCounting →
      n < (ys.foldl step (a,i)).1 →
      ∃ q : ℕ, q.Prime ∧ n < q ∧ q ≤ n + n.primeCounting := by
    intro ys
    induction ys with
    | nil => intro a i ha _ h; exact False.elim ((not_lt_of_ge ha) h)
    | cons b ys ih =>
      intro a i ha hi h
      rw [List.foldl_cons] at h
      let d := if b ≤ 2000 then b.sqrt else 2000
      have he : step (a,i) b =
          if a < b ∧ d < b ∧ b < (d+1)^2 ∧ b.Coprime d.factorial ∧
              (b ≤ a + i ∨ (1000 ≤ a ∧ 32*(b-a) ≤ a)) then (b,i+1)
          else (0,0) := rfl
      rw [he] at h
      split at h
      · rename_i ht
        obtain ⟨hab, hd, hd', hg, hw⟩ := ht
        by_cases hb : 2 ≤ b
        · have hp := fact_test b d hd hd' hg hb
          by_cases hbn : b ≤ n
          · apply ih b (i+1) hbn _ h
            have hh := Nat.monotone_primeCounting' (show a+1 ≤ b by omega)
            rw [Nat.primeCounting_eq_primeCounting'_succ] at hi
            have : b.primeCounting = b.primeCounting' + 1 := by
              unfold Nat.primeCounting Nat.primeCounting'
              rw [Nat.count_succ, if_pos hp]
            omega
          · refine ⟨b,hp,by omega,?_⟩
            have hm := Nat.monotone_primeCounting ha
            rcases hw with hw|⟨hs,hw⟩
            · omega
            · have := width a hs (by omega)
              omega
        · have : a = 0 := by omega
          subst a
          simp at hi
          omega
      · exact ih 0 0 (by omega) (by omega) h
  exact aux xs 2 1 hn (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem cover (n : ℕ) (hn : 2 ≤ n) (hu : n < 4000000) :
    ∃ q : ℕ, q.Prime ∧ n < q ∧ q ≤ n + n.primeCounting := by
  apply chain [3, 5, 7, 11, 13, 19, 23, 31, 37, 47, 53, 61, 73, 83, 97, 113, 127, 139, 157, 173, 193, 211, 233, 257, 281, 307, 331, 359, 383, 409, 439, 467, 499, 523, 557, 593, 619, 653, 691, 727, 761, 797, 839, 883, 919, 953, 997, 1039, 1087, 1129, 1171, 1223, 1259, 1307, 1361, 1409, 1459, 1511, 1567, 1627, 1669, 1723, 1783, 1847, 1907, 1973, 2039, 2099, 2161, 2221, 2287, 2357, 2423, 2477, 2551, 2621, 2699, 2777, 2861, 2939, 3023, 3109, 3203, 3301, 3391, 3491, 3593, 3701, 3803, 3919, 4027, 4139, 4261, 4391, 4523, 4663, 4801, 4951, 5101, 5237, 5399, 5563, 5717, 5881, 6053, 6229, 6421, 6619, 6823, 7027, 7243, 7459, 7691, 7927, 8171, 8423, 8681, 8951, 9227, 9511, 9803, 10103, 10399, 10723, 11057, 11399, 11743, 12109, 12487, 12853, 13249, 13649, 14071, 14503, 14951, 15413, 15889, 16381, 16889, 17401, 17939, 18493, 19069, 19661, 20269, 20899, 21529, 22193, 22877, 23581, 24317, 25073, 25849, 26647, 27479, 28319, 29201, 30113, 31051, 32009, 32999, 34019, 35081, 36161, 37277, 38431, 39631, 40867, 42139, 43451, 44797, 46187, 47629, 49117, 50651, 52223, 53849, 55529, 57259, 59029, 60869, 62761, 64717, 66739, 68821, 70969, 73181, 75437, 77783, 80209, 82699, 85259, 87917, 90659, 93491, 96401, 99409, 102503, 105701, 109001, 112403, 115903, 119513, 123239, 127081, 131041, 135131, 139343, 143687, 148171, 152791, 157561, 162473, 167543, 172759, 178151, 183713, 189439, 195353, 201451, 207743, 214219, 220907, 227797, 234907, 242243, 249811, 257611, 265621, 273919, 282461, 291287, 300367, 309737, 319411, 329387, 339679, 350293, 361237, 372523, 384157, 396157, 408533, 421279, 434437, 448013, 462013, 476429, 491299, 506647, 522479, 538801, 555637, 572993, 590899, 609361, 628399, 648029, 668273, 689141, 710663, 732863, 755759, 779357, 803687, 828797, 854683, 881369, 908911, 937253, 966527, 996703, 1027841, 1059941, 1093063, 1127221, 1162423, 1198727, 1236173, 1274803, 1314613, 1355693, 1398053, 1441729, 1486781, 1533239, 1581131, 1630501, 1681423, 1733929, 1788103, 1843981, 1901597, 1961021, 2022301, 2085493, 2150663, 2217863, 2287171, 2358637, 2432321, 2508313, 2586673, 2667503, 2750861, 2836817, 2925467, 3016879, 3111151, 3208367, 3308623, 3412009, 3518633, 3628571, 3741961, 3858889, 3979463, 4003999] n hn hu
  dsimp only
  apply lt_of_lt_of_le hu
  decide +kernel
theorem from_gap (n : ℕ) (_hn : 1 < n)
    (gap : ∃ q : ℕ, q.Prime ∧ n < q ∧ q ≤ n + n.primeCounting) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n + p.primeCounting).Prime := by
  obtain ⟨q,hq,h,hh⟩ := gap
  obtain ⟨p,hp,hpr,he⟩ := rank n (q-n) (by omega) (by omega)
  exact ⟨p,hpr,hp,by rwa [he,Nat.add_sub_of_le h.le]⟩

theorem finite_rank (n : ℕ) (hn : 1 < n) (hu : n < 4000000) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n + p.primeCounting).Prime :=
  from_gap n hn (cover n hn hu)

theorem main : H1 → H2 → OMA.R_oeis_a237657_R1.H2 := by
  intro small large n hn
  by_cases hu : n < 4000000
  · exact finite_rank n hn hu
  have he : 4000000 ≤ n := by omega
  obtain ⟨q,hq,hlt,hq'⟩ := (lt_or_ge (log n) 1800).elim (small n he) (large n he)
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have hd : (n:ℝ) / (2 * log n) ≤ n.primeCounting := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact lower n (by omega)
  apply from_gap n hn
  exact ⟨q,hq,hlt,by exact_mod_cast (hq'.trans (add_le_add_right hd (n:ℝ)))⟩

end OMA.R_oeis_a237657_R1_H2_R1
