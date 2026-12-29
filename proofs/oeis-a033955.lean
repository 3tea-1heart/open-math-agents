import OMAStatements.S_oeis_a033955
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Real Finset

lemma many (p : ℕ) (hp : 1024 ≤ p) : 3*p.sqrt+2 < p.primesLE.card := by
  let u := p.sqrt
  have h : 32 ≤ u := Nat.le_sqrt.mpr hp
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hx : (32:ℝ) ≤ u := by exact_mod_cast h
  have lo : (u:ℝ)*u ≤ p := by exact_mod_cast Nat.sqrt_le p
  have hi : (p:ℝ)+1 ≤ ((u:ℝ)+1)^2 := by
    rw [sq]
    exact_mod_cast (show p+1 ≤ (u+1)*(u+1) from Nat.lt_succ_sqrt p)
  have b : log (p+1:ℝ) ≤ ((u:ℝ)+81)/16 := by
    refine (log_le_log (by positivity) hi).trans ?_
    have e := log_le_sub_one_of_pos (show 0 < ((u:ℝ)+1)/32 by positivity)
    rw [log_div (by positivity) (by norm_num),
      show log 32=5*log 2 by rw [show (32:ℝ)=2^5 by norm_num,log_pow]; norm_num] at e
    rw [log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have a : log p ≤ ((u:ℝ)+81)/16 :=
    (log_le_log (by positivity) (by linarith)).trans b
  have e : (3*(u:ℝ)+2)*log p < (p:ℝ)*log 2-log (p+1:ℝ) := by
    have l : (69:ℝ)/100 ≤ log 2 := by linarith [log_two_gt_d9]
    nlinarith only [hx,lo,b,sq_nonneg ((u:ℝ)-32),
      mul_le_mul_of_nonneg_left a (show 0 ≤ 3*(u:ℝ)+2 by positivity),
      mul_le_mul_of_nonneg_left l (Nat.cast_nonneg p)]
  have d := lt_of_mul_lt_mul_right
    (e.trans_le ((Chebyshev.psi_ge p).trans (Chebyshev.psi_le_primeCounting_mul_log p)))
    (log_nonneg (by exact_mod_cast (show 1≤p by omega)))
  rw [Nat.primesLE_card_eq_primeCounting]
  exact_mod_cast d

lemma large (p : ℕ) (hp : 1024 ≤ p) : p < ∑ q ∈ p.primesLE, p%q := by
  let u := p.sqrt
  let S := p.primesLE \ u.primesLE
  let B := S.filter fun q => p%q ≤ u
  have spec {q} (hq : q ∈ S) : q.Prime ∧ u < q ∧ q ≤ p := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hq
    obtain ⟨c,d⟩ := Nat.mem_primesLE.mp a
    exact ⟨d,lt_of_not_ge fun h => b (Nat.mem_primesLE.mpr ⟨h,d⟩),c⟩
  have sq : p < (u+1)*(u+1) := Nat.lt_succ_sqrt p
  -- Equal remainders would force the product of two large primes
  -- to divide the same positive number at most p.
  have small : B.card ≤ u+1 := by
    rw [← card_range (u+1)]
    apply card_le_card_of_injOn (p % ·)
    · exact fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
    intro q hq r hr e
    obtain ⟨a,c,g⟩ := spec (mem_filter.mp hq).1
    obtain ⟨b,d,_⟩ := spec (mem_filter.mp hr).1
    by_contra ne
    have dv : q*r ∣ p-p%q := (Nat.coprime_primes a b |>.mpr ne).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_sub_mod _) (by rw [show p%q=p%r from e]; exact Nat.dvd_sub_mod _)
    have pos := Nat.sub_pos_of_lt ((Nat.mod_lt p a.pos).trans_le g)
    exact (sq.trans_le (Nat.mul_le_mul c d)).not_ge ((Nat.le_of_dvd pos dv).trans (Nat.sub_le _ _))
  have cnt : u+1 ≤ (S \ B).card := by
    have a : u.primesLE.card ≤ u+1 := by
      rw [Nat.primesLE_eq_filter_range]
      exact (card_filter_le _ _).trans_eq (card_range _)
    have b : p.primesLE.card-u.primesLE.card ≤ S.card := le_card_sdiff _ _
    have c : 3*u+2 < p.primesLE.card := many p hp
    have := le_card_sdiff B S
    omega
  calc
    p < (u+1)*(u+1) := sq
    _ ≤ (S \ B).card*(u+1) := Nat.mul_le_mul_right _ cnt
    _ = ∑ _q ∈ S \ B, (u+1) := by simp
    _ ≤ ∑ q ∈ S \ B, p%q := by
      apply sum_le_sum
      intro q h
      obtain ⟨a,b⟩ := mem_sdiff.mp h
      exact lt_of_not_ge fun e => b (mem_filter.mpr ⟨a,e⟩)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans sdiff_subset) (fun _ _ _ => Nat.zero_le _)

theorem prime_remainders_nth (n : ℕ) :
    (∑ q ∈ (Nat.nth Nat.Prime n).primesLE, Nat.nth Nat.Prime n % q) =
      ∑ k ∈ Finset.range n, Nat.nth Nat.Prime n % Nat.nth Nat.Prime k := by
  let f : ℕ ↪ ℕ := ⟨Nat.nth Nat.Prime, (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective⟩
  have hmap : (Finset.range (n + 1)).map f = (f n).primesLE := by
    ext q
    simp only [Finset.mem_map, Finset.mem_range, Nat.mem_primesLE]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega),
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k⟩
    · rintro ⟨hq, hprime⟩
      refine ⟨Nat.count Nat.Prime q, ?_, Nat.nth_count hprime⟩
      have he : f (Nat.count Nat.Prime q) = q := Nat.nth_count hprime
      have hk := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).le_iff_le.mp
        (show f (Nat.count Nat.Prime q) ≤ f n by rwa [he])
      omega
  change (∑ q ∈ (f n).primesLE, f n % q) = ∑ k ∈ Finset.range n, f n % f k
  rw [← hmap, Finset.sum_map, Finset.sum_range_succ, Nat.mod_self, add_zero]

namespace PrimeRemainderBlocks

def valid (lo : ℕ) : List (ℕ × List ℕ) → ℕ → Bool
  | [], hi => decide (hi < lo)
  | (u, qs) :: tl, hi =>
    (decide (qs.toFinset.card = 5) &&
      qs.all (fun q => decide (q.Prime ∧ u < 2*q ∧ 4*q ≤ 3*lo))) &&
      valid (u+1) tl hi

theorem blockBound (lo u p : ℕ) (qs : Finset ℕ)
    (hcard : qs.card = 5)
    (hqs : ∀ q ∈ qs, q.Prime ∧ u < 2*q ∧ 4*q ≤ 3*lo)
    (hlo : lo ≤ p) (hup : p ≤ u) (hp : 0 < p) :
    p < ∑ q ∈ p.primesLE, p % q := by
  have hsub : qs ⊆ p.primesLE := by
    intro q hq
    have h := hqs q hq
    exact Nat.mem_primesLE.mpr ⟨by omega, h.1⟩
  have hmod (q : ℕ) (hq : q ∈ qs) : p ≤ 4 * (p % q) := by
    have h := hqs q hq
    have hqle : q ≤ p := by omega
    have hs : p - q < q := by omega
    rw [Nat.mod_eq_sub_mod hqle, Nat.mod_eq_of_lt hs]
    omega
  have hsum : 5*p ≤ 4 * ∑ q ∈ qs, p % q := by
    rw [Finset.mul_sum]
    simpa [hcard] using Finset.sum_le_sum hmod
  have hlt : p < ∑ q ∈ qs, p % q := by omega
  exact hlt.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))

theorem valid_sound (lo hi : ℕ) (bs : List (ℕ × List ℕ))
    (h : valid lo bs hi = true) (p : ℕ) (hp : 0 < p) (hlo : lo ≤ p) (hhi : p ≤ hi) :
    p < ∑ q ∈ p.primesLE, p % q := by
  induction bs generalizing lo with
  | nil => simp [valid] at h; omega
  | cons block bs ih =>
    obtain ⟨u, qs⟩ := block
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hu : p ≤ u
    · apply blockBound lo u p qs.toFinset h.1.1 _ hlo hu hp
      intro q hq
      have hq' := List.mem_toFinset.mp hq
      exact of_decide_eq_true (List.all_eq_true.mp h.1.2 q hq')
    · exact ih (u+1) h.2 (by omega)

def blocks : List (ℕ × List ℕ) := [
  (105,[53,59,61,67,71]),
  (121,[61,67,71,73,79]),
  (141,[71,73,79,83,89]),
  (165,[83,89,97,101,103]),
  (201,[101,103,107,109,113]),
  (261,[131,137,139,149,151]),
  (345,[173,179,181,191,193]),
  (465,[233,239,241,251,257]),
  (633,[317,331,337,347,349]),
  (897,[449,457,461,463,467]),
  (1293,[647,653,659,661,673])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
theorem checked : valid 95 blocks 1023 = true := by decide +kernel

end PrimeRemainderBlocks

open PrimeRemainderBlocks in
theorem OMA.solution : type_of% @OMA.S_oeis_a033955.main := by
  intro n hn
  rw [← prime_remainders_nth]
  let p := Nat.nth Nat.Prime n
  change p < ∑ q ∈ p.primesLE, p % q
  have hprime : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hcnt : Nat.count Nat.Prime 17 = 6 := by decide +kernel
  have h17 : Nat.nth Nat.Prime 6 = 17 := by
    simpa only [hcnt] using Nat.nth_count (show Nat.Prime 17 by decide +kernel)
  have hp17 : 17 ≤ p := h17 ▸ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  by_cases h : 1024 ≤ p
  · exact large p h
  by_cases l : 95 ≤ p
  · exact valid_sound 95 1023 blocks checked p hprime.pos l (by omega)
  exact (by decide +kernel : ∀ x < 95, 17 ≤ x → x.Prime → x < ∑ q ∈ x.primesLE, x%q)
    p (by omega) hp17 hprime
