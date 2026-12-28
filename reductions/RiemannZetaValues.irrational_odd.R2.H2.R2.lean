import OMAReductions.R_RiemannZetaValues_irrational_odd_R2
import Mathlib

-- Reduction RiemannZetaValues.irrational_odd.R2.H2.R2 of step RiemannZetaValues.irrational_odd.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_RiemannZetaValues_irrational_odd_R2_H2_R2

/-!
## Odd gaps and a sparse cosine test for harmonic truncations

Write A_m for the order 2n+1 partial sum and x_m = m A_m. We give two
finite tests on this diagonal sequence. Each asks for witnesses on selected
blocks. The two tests may use completely different block sizes.

If p/q lies in a late harmonic interval, nesting forces every x_m on
[N,4N] to lie within 1/N below mp/q. For odd q this gives at least
N floor(N/q) close pairs modulo one, by using odd multiples of q as gaps.
For even q and odd p, every cosine at frequency q/2 exceeds 1/2 when
N > 3q. The same obstruction works after multiplying p and q by any odd
integer, so we only test frequencies 2^v times a product of consecutive
odd numbers starting at 1. Cancelling a common factor of two is justified
by induction on q. The last step combines finitely many eventual bounds.

These tests separate two different obstructions. For a rational progression
with even reduced denominator, odd gaps stay away from integers. With odd
reduced denominator, translation by that denominator reverses the sign of
the cosine. Neither test in isolation excludes both kinds of progression.
Both estimates for the actual harmonic sequence remain open here.

The finite cutoff argument also appears in the earlier Euler and Farey
reduction R1. Here we work throughout with nested rational intervals,
without introducing the limit of the series.
-/

open Filter Finset

open scoped Classical

/-- Odd-gap pairs within 1/N of agreement modulo one have arbitrarily small density. -/
def H1 : Prop := ∀ n : ℕ, 0 < n →
  let x := fun m : ℕ => (m : ℚ) * ∑ k ∈ Finset.range m, (1 : ℚ) / ((k : ℚ) + 1) ^ (2*n+1)
  ∀ D : ℕ, ∃ N : ℕ, D < N ∧
    D * ((Finset.range N ×ˢ Finset.range N).filter fun u =>
      ∃ z : ℤ, |x (N + u.1 + (2*u.2+1)) - x (N + u.1) - z| ≤ 1 / (N : ℚ)).card < N*N

/-- At each fixed power of two, arbitrarily long odd products admit a block with cosine mean at most one half. -/
def H2 : Prop := ∀ n : ℕ, 0 < n →
  let x := fun m : ℕ => (m : ℚ) * ∑ k ∈ Finset.range m, (1 : ℚ) / ((k : ℚ) + 1) ^ (2*n+1)
  ∀ v L : ℕ, ∃ R N : ℕ, L < R ∧
    let h := 2^v * ∏ j ∈ Finset.range R, (2*j+1)
    3*(2*h) < N ∧
    (∑ i ∈ Finset.range N, Real.cos (Real.pi * (2*(h:ℝ)*(x (N+i):ℝ) - ((N+i:ℕ):ℝ)))) ≤
      (N:ℝ) / 2

/-- Odd denominators force at least one close pair per two q candidate gaps, on average. -/
lemma many_pairs (x : ℕ → ℚ) (N q : ℕ) (p : ℤ) (hq : 0 < q) (ho : Odd q)
    (hN : q ≤ N) (hb : ∀ m : ℕ, N ≤ m → m ≤ 4*N →
      0 < m * ((p:ℚ) / q) - x m ∧ m * ((p:ℚ) / q) - x m ≤ 1 / (N:ℚ)) :
    N*N ≤ (2*q) * ((range N ×ˢ range N).filter fun u =>
      ∃ z : ℤ, |x (N + u.1 + (2*u.2+1)) - x (N + u.1) - z| ≤ 1 / (N : ℚ)).card := by
  obtain ⟨r, hr⟩ := ho
  have hq' : (q:ℚ) ≠ 0 := by positivity
  have hk : N ≤ (2*q) * (N/q) := by
    have hmod := Nat.mod_add_div N q
    have hrm := Nat.mod_lt N hq
    have hlo := Nat.mul_le_mul_left q (show 1 ≤ N/q from (Nat.le_div_iff_mul_le hq).mpr (by simpa))
    rw [mul_assoc]
    omega
  calc
    N*N ≤ N * (2*q*(N/q)) := Nat.mul_le_mul_left N hk
    _ = 2*q * (range N ×ˢ range (N/q)).card := by rw [card_product, card_range, card_range]; ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply Finset.card_le_card_of_injOn (fun u => (u.1, q*u.2+r))
      · rintro ⟨i,t⟩ hit
        obtain ⟨hi,ht⟩ := mem_product.mp hit
        replace hi := mem_range.mp hi
        replace ht := mem_range.mp ht
        have hd : q*t+r < N := by
          have h := Nat.mul_le_mul_left q (show t+1 ≤ N/q from ht)
          rw [mul_add, mul_one] at h
          have hu := Nat.div_mul_le_self N q
          rw [mul_comm] at hu
          omega
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hd⟩, ?_⟩
        refine ⟨((2*t+1:ℕ):ℤ)*p, ?_⟩
        have h1 := hb (N+i) (by omega) (by omega)
        have h2 := hb (N+i+(2*(q*t+r)+1)) (by omega) (by omega)
        have hgap : 2*(q*t+r)+1 = (2*t+1)*q := by rw [hr]; ring
        have he : ((N+i+(2*(q*t+r)+1):ℕ):ℚ) * ((p:ℚ)/q) =
            ((N+i:ℕ):ℚ) * ((p:ℚ)/q) + ((((2*t+1:ℕ):ℤ)*p:ℤ):ℚ) := by
          rw [hgap]
          push_cast
          field_simp
        rw [he] at h2
        apply abs_le.mpr
        constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
      · rintro ⟨i,t⟩ _ ⟨j,s⟩ _ he
        simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at he
        exact Prod.ext he.1 (Nat.eq_of_mul_eq_mul_left hq he.2)

private lemma large_cosines (x : ℕ → ℚ) (N h : ℕ) (p : ℤ) (hh : 0 < h) (hp : Odd p)
    (hN : 3*(2*h) < N) (hb : ∀ m : ℕ, N ≤ m → m ≤ 4*N →
      0 < m * ((p:ℚ) / ((2*h:ℕ):ℚ)) - x m ∧
      m * ((p:ℚ) / ((2*h:ℕ):ℚ)) - x m ≤ 1 / (N:ℚ)) :
    (N:ℝ) / 2 < ∑ i ∈ range N,
      Real.cos (Real.pi * (2*(h:ℝ)*(x (N+i):ℝ) - ((N+i:ℕ):ℝ))) := by
  have hn : 0 < N := by omega
  have hq : (0:ℝ) < 2*h := by positivity
  have hn' : 3 * (2*(h:ℝ)) < N := by exact_mod_cast hN
  have hc : (2*(h:ℝ))*(1/N) < 1/3 := by
    rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc
    (N:ℝ) / 2 = ∑ _i ∈ range N, (1:ℝ)/2 := by simp; ring
    _ < _ := by
      apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne')
      intro i hi
      replace hi := mem_range.mp hi
      let m := N+i
      obtain ⟨hl,hu⟩ := hb m (by dsimp [m]; omega) (by dsimp [m]; omega)
      let d := (m:ℝ) * ((p:ℝ) / (2*h)) - x m
      have hd : 0 < d := by dsimp [d]; exact_mod_cast hl
      have hd' : d ≤ 1 / (N:ℝ) := by
        have ha := (Rat.cast_le (K := ℝ)).mpr hu
        push_cast at ha
        exact ha
      have hlt := (mul_le_mul_of_nonneg_left hd' hq.le).trans_lt hc
      obtain ⟨k,hk⟩ := hp
      have hid : Real.pi * (2*(h:ℝ)*(x m:ℝ) - m) =
          -(Real.pi * (2*h*d)) + ((k * (m:ℤ) : ℤ):ℝ) * (2*Real.pi) := by
        dsimp [d]
        rw [hk]
        push_cast
        field_simp
        ring
      change 1/2 < Real.cos (Real.pi * (2*(h:ℝ)*(x m:ℝ) - m))
      rw [hid, Real.cos_add_int_mul_two_pi, Real.cos_neg, ← Real.cos_pi_div_three]
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ?_
      linarith [mul_lt_mul_of_pos_left hlt Real.pi_pos]

private lemma nested (n : ℕ) (hn : 0 < n)
    (A : ℕ → ℚ) (ha : ∀ m : ℕ, A (m+1) = A m + 1/((m:ℚ)+1)^(2*n+1))
    (B : ℕ → ℚ) (hb : ∀ m : ℕ, B m = A m + 1/((m:ℚ)*(m+1)^(2*n-1)))
    {m M : ℕ} (hm : 0 < m) (hle : m ≤ M) : A m ≤ A M ∧ B M ≤ B m := by
  induction M, hle using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ k hk ih =>
    have h : (0:ℚ) < k := by exact_mod_cast hm.trans_le hk
    constructor
    · rw [ha]; exact ih.1.trans (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ ih.2
    rw [hb,hb,ha]
    push_cast
    have ht : 1 / (((k:ℚ)+1) * (k+1+1)^(2*n-1)) ≤
        1 / (((k:ℚ)+1) * (k+1)^(2*n-1)) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    have hp : 1 / ((k:ℚ)+1)^(2*n+1) + 1 / (((k:ℚ)+1) * (k+1)^(2*n-1)) ≤
        1 / ((k:ℚ) * (k+1)^(2*n-1)) := by
      rw [show 2*n+1 = 2 + (2*n-1) by omega, pow_add]
      field_simp
      linarith
    linarith only [ht,hp]

private lemma near_progression (n : ℕ) (hn : 0 < n)
    (A : ℕ → ℚ) (ha : ∀ m : ℕ, A (m+1) = A m + 1/((m:ℚ)+1)^(2*n+1))
    (B : ℕ → ℚ) (hb : ∀ m : ℕ, B m = A m + 1/((m:ℚ)*(m+1)^(2*n-1)))
    {q N M : ℕ} (p : ℤ) (hq : 0 < q) (hN : 0 < N) (hM : 4*N ≤ M)
    (hl : q*A M < (p:ℚ)) (hu : (p:ℚ) ≤ q*B M) (m : ℕ) (hm : N ≤ m) (hm' : m ≤ 4*N) :
    0 < (m:ℚ) * ((p:ℚ) / q) - m*A m ∧ (m:ℚ) * ((p:ℚ) / q) - m*A m ≤ 1 / N := by
  have hq' : (0:ℚ) < q := by positivity
  have hm0 := hN.trans_le hm
  have hm1 : (0:ℚ) < m := by positivity
  obtain ⟨hal,hbu⟩ := nested n hn A ha B hb hm0 (hm'.trans hM)
  have hl' : A M < (p:ℚ) / q := (lt_div_iff₀ hq').mpr (by rwa [mul_comm])
  have hu' : (p:ℚ) / q ≤ B M := (div_le_iff₀ hq').mpr (by rwa [mul_comm])
  constructor
  · exact sub_pos.mpr (mul_lt_mul_of_pos_left (hal.trans_lt hl') hm1)
  · have ht : (N:ℚ) ≤ (m+1:ℚ)^(2*n-1) := by
      have hmn : (N:ℚ) ≤ m := by exact_mod_cast hm
      exact (show (N:ℚ) ≤ m+1 by linarith).trans
        (le_self_pow₀ (by linarith) (by omega))
    calc
      _ ≤ (m:ℚ) * B m - m*A m :=
        sub_le_sub (mul_le_mul_of_nonneg_left (hu'.trans hbu) hm1.le) le_rfl
      _ = 1 / ((m:ℚ)+1)^(2*n-1) := by rw [hb]; field_simp; ring
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) ht

private lemma odd_product (R : ℕ) : Odd (∏ j ∈ range R, (2*j+1)) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [prod_range_succ]
    exact ih.mul ⟨R,rfl⟩

private lemma sparse_frequency (twists : H2) (n : ℕ) (hn : 0 < n) (h : ℕ) (hh : 0 < h) :
    let x := fun m : ℕ => (m : ℚ) * ∑ k ∈ range m, (1 : ℚ) / ((k : ℚ) + 1) ^ (2*n+1)
    ∃ t N : ℕ, Odd t ∧ 3*(2*(h*t)) < N ∧
      (∑ i ∈ range N, Real.cos (Real.pi * (2*((h*t:ℕ):ℝ)*(x (N+i):ℝ) - ((N+i:ℕ):ℝ)))) ≤
        (N:ℝ) / 2 := by
  intro x
  obtain ⟨v,r,hr,eq⟩ := Nat.exists_eq_two_pow_mul_odd hh.ne'
  obtain ⟨k,hk⟩ := hr
  obtain ⟨R,N,hR,hgood⟩ := twists n hn v k
  have hd : r ∣ ∏ j ∈ range R, (2*j+1) := by
    rw [hk]
    exact Finset.dvd_prod_of_mem (fun j => 2*j+1) (mem_range.mpr hR)
  obtain ⟨t,ht⟩ := hd
  have ho := odd_product R
  rw [ht] at ho
  refine ⟨t,N,(Nat.odd_mul.mp ho).2,?_⟩
  rw [eq,mul_assoc,← ht]
  exact hgood

private lemma avoid_grid (pairs : H1) (twists : H2) (n : ℕ) (hn : 0 < n) (q : ℕ) (hq : 0 < q) :
    let A := fun m : ℕ => ∑ k ∈ range m, (1:ℚ) / ((k:ℚ)+1)^(2*n+1)
    let B := fun m : ℕ => A m + 1/((m:ℚ)*(m+1)^(2*n-1))
    ∀ᶠ M : ℕ in atTop, ∀ p : ℤ, q*A M < (p:ℚ) → ¬ (p:ℚ) ≤ q*B M := by
  intro A B
  let x := fun m : ℕ => (m:ℚ)*A m
  have ha (m : ℕ) : A (m+1) = A m + 1/((m:ℚ)+1)^(2*n+1) := sum_range_succ _ m
  have hb (m : ℕ) : B m = A m + 1/((m:ℚ)*(m+1)^(2*n-1)) := rfl
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rcases Nat.even_or_odd q with he | ho
    · obtain ⟨h,hh⟩ := he
      have eq : q = 2*h := by omega
      have hpos : 0 < h := by omega
      obtain ⟨t,N,ht,hN,hcos⟩ := sparse_frequency twists n hn h hpos
      filter_upwards [ih h (by omega) hpos, eventually_ge_atTop (4*N)] with M prev hM
      intro p hl hu
      rcases Int.even_or_odd p with ⟨k,hk⟩ | hp
      · rw [eq,hk] at hl hu
        push_cast at hl hu
        exact prev k (by linarith only [hl]) (by linarith only [hu])
      · have ht' := ht.pos
        have htp : (0:ℚ) < t := by positivity
        have hp' : Odd (p*t : ℤ) := hp.mul ht.natCast
        have hl' : ((2*(h*t):ℕ):ℚ) * A M < ((p*t:ℤ):ℚ) := by
          rw [eq] at hl
          push_cast at hl ⊢
          linarith only [mul_lt_mul_of_pos_right hl htp]
        have hu' : ((p*t:ℤ):ℚ) ≤ ((2*(h*t):ℕ):ℚ) * B M := by
          rw [eq] at hu
          push_cast at hu ⊢
          linarith only [mul_le_mul_of_nonneg_right hu htp.le]
        have hs := near_progression n hn A ha B hb (p*t) (by positivity) (by omega) hM hl' hu'
        exact (not_lt_of_ge hcos) (large_cosines x N (h*t) (p*t) (by positivity) hp' hN hs)
    · obtain ⟨N,hN,hpairs⟩ := pairs n hn (2*q)
      filter_upwards [eventually_ge_atTop (4*N)] with M hM
      intro p hl hu
      have hs := near_progression n hn A ha B hb p hq (by omega) hM hl hu
      exact (not_lt_of_ge (many_pairs x N q p hq ho (by omega) hs)) hpairs

theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R2.H2 := by
  intro pairs twists q hq
  let A := fun n M : ℕ => ∑ k ∈ range M, (1:ℚ) / ((k:ℚ)+1)^(2*n+1)
  let B := fun n M : ℕ => A n M + 1/((M:ℚ)*(M+1)^(2*n-1))
  have hall : ∀ᶠ M : ℕ in atTop, ∀ n ∈ range (q+1), 0 < n →
      (q:ℚ)*B n M < (⌊(q:ℚ)*A n M⌋:ℚ)+1 := by
    refine (range (q+1)).eventually_all.mpr ?_
    intro n _
    by_cases hn : 0 < n
    · filter_upwards [avoid_grid pairs twists n hn q hq] with M hM
      intro _
      have hl : (q:ℚ)*A n M < ((⌊(q:ℚ)*A n M⌋+1:ℤ):ℚ) := by
        push_cast
        exact Int.lt_floor_add_one _
      have hu := lt_of_not_ge (hM _ hl)
      push_cast at hu
      exact hu
    · exact Eventually.of_forall fun _ h => False.elim (hn h)
  obtain ⟨M,hM,good⟩ := ((eventually_gt_atTop (0:ℕ)).and hall).exists
  refine ⟨M,hM,fun n hn hadm => good n (mem_range.mpr ?_) hn⟩
  have ht := Nat.lt_two_pow_self (n := 2*n-1)
  omega
end OMA.R_RiemannZetaValues_irrational_odd_R2_H2_R2
