import OMAStatements.S_oeis_a117846
import Mathlib

-- Reduction oeis-a117846.R3. Count finite inverse images of eventual differences.
-- Credit: @dchaplinsky
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a117846_R3


open OMA.S_oeis_a117846 Finset
open scoped Classical

-- Source: https://oeis.org/A117846
-- Source: https://github.com/Kodaxadev/cloitre-recurrence/
-- The latter gives a finite bound on possible seeds. Here we tighten
-- the bound and give an explicit O(d log(d+2)) test for membership.
-- Credit: @pankajarm (oeis-a117846 note 2917153) for the tail criterion.
theorem strict_barrier (s : ℕ → ℕ) (h : ∀ i ≥ 1, s (i+1) = s i + s i % i)
    {c N : ℕ} (hN : 2*c < N) (high : c*(N+1) < s N) :
    ∀ i ≥ N, c*(i+1) < s i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact high
  | succ i hi ih =>
    rw [h i (by omega)]
    by_cases large : (c+1)*i ≤ s i
    · nlinarith [Nat.zero_le (s i % i)]
    · have hdiv : s i / i < c+1 :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < i)).mpr (lt_of_not_ge large)
      have bound := Nat.mul_le_mul_left i (Nat.le_of_lt_succ hdiv)
      nlinarith only [ih, bound, Nat.div_add_mod (s i) i]

theorem tail_line (s : ℕ → ℕ) (h : ∀ i ≥ 1, s (i+1) = s i + s i % i)
    {c M : ℕ} (hM : 1 ≤ M) (hc : ∀ i ≥ M, s (i+1) = s i + c) :
    ∀ i ≥ M, s i = c*(i+1) := by
  intro i hi
  have line (k : ℕ) : s (i+k) = s i + k*c := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, hc (i+k) (by omega), ih, Nat.succ_mul, Nat.add_assoc]
  let k := s i + c*(i+1) + 1
  let j := i+k
  have mod : s j % j = c :=
    Nat.add_left_cancel ((h j (by omega)).symm.trans (hc j (by omega)))
  have cj : c < j := mod ▸ Nat.mod_lt (s j) (by omega : 0 < j)
  have both : s i + k*c ≡ c*(i+1) + k*c [MOD j] := by
    calc
      s i + k*c ≡ c [MOD j] := by
        rw [← line, Nat.ModEq, Nat.mod_eq_of_lt cj]
        exact mod
      _ ≡ c + j*c [MOD j] := (Nat.add_modEq_left_iff.mpr (dvd_mul_right j c)).symm
      _ = c*(i+1) + k*c := by unfold j; ring
  exact (both.add_right_cancel' _).eq_of_lt_of_lt (by omega) (by omega)

theorem strongest (s : ℕ → ℕ) (h : ∀ i ≥ 1, s (i+1) = s i + s i % i)
    (d : ℕ) (hmax : s (2*d+1) ≤ 2*d*(d+1)) :
    45*s 1+6*d*(d/6)+5*d*(d/5)+10*d*(d/4) ≤ 90*d*(d+1) := by
  have mono (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : s i ≤ s j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => rw [h j (by omega)]; omega
  by_contra! large
  -- With a seed this large the quotient is at least 14d/15 throughout.
  -- If the current remainder is small, the next one wraps around.
  have pair (k G : ℕ) (pos : 1 ≤ k) (hi : k ≤ 2*d) (cap : G ≤ 21*d)
      (gap : G + 45*(s k / k) ≤ 45*(k+1)) : 45*s k + G ≤ 45*s (k+2) := by
    let q := s k / k
    let r := s k % k
    change G + 45*q ≤ 45*(k+1) at gap
    have div : r + k*q = s k := Nat.mod_add_div _ _
    have rem : r < k := Nat.mod_lt _ pos
    have low : 14*d ≤ 15*q := by
      by_contra! small
      have bound : s k < 2*d*(q+1) :=
        lt_of_lt_of_le (show s k < k*(q+1) by nlinarith) (Nat.mul_le_mul_right _ hi)
      nlinarith only [large, mono 1 k le_rfl pos, bound, Nat.mul_le_mul_left d small.le,
        Nat.mul_le_mul_left d (show 6*(d/6) ≤ d by omega),
        Nat.mul_le_mul_left d (show 5*(d/5) ≤ d by omega),
        Nat.mul_le_mul_left d (show 4*(d/4) ≤ d by omega)]
    have step : s (k+1) = s k + r := h k pos
    rw [h (k+1) (by omega)]
    by_cases hr : q ≤ 2*r
    · omega
    have eq : s (k+1) + (k+1) = (k+1+2*r-q) + (k+1)*q := by
      rw [Nat.add_mul, one_mul]
      omega
    have next : s (k+1) % (k+1) = k+1+2*r-q := by
      calc
        _ = (s (k+1)+(k+1)) % (k+1) := (Nat.add_mod_right _ _).symm
        _ = _ := by
          rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : k+1+2*r-q < k+1)]
    omega
  -- Pair j starts at 2d+1-2j. Sum the gains for A < j ≤ B.
  have segment (A B G : ℕ) (le : A ≤ B) (hb : B ≤ d/4) (cap : G ≤ 21*d)
      (gap : ∀ k, 2*d+1 ≤ 2*B+k → k+2*A ≤ 2*d → G + 45*(s k / k) ≤ 45*(k+1)) :
      45*s (2*d+1-2*B) + G*B ≤ 45*s (2*d+1-2*A) + G*A := by
    have part (j : ℕ) (la : A ≤ j) (ub : j ≤ B) :
        45*s (2*d+1-2*j) + G*j ≤ 45*s (2*d+1-2*A) + G*A := by
      induction j, la using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        let k := 2*d+1-2*(j+1)
        have gain := pair k G (by unfold k; omega) (by unfold k; omega) cap
          (gap k (by unfold k; omega) (by unfold k; omega))
        have prev := ih (by omega)
        rw [show 2*d+1-2*j = k+2 by unfold k; omega] at prev
        rw [Nat.mul_succ G j]
        unfold k at gain prev
        omega
    exact part B le le_rfl
  have first := segment 0 (d/6) (21*d) (by omega) (by omega) le_rfl (by
    intro k lo hi
    have low : 5*d+3 ≤ 3*k := by omega
    have bound := (mono k (2*d+1) (by omega) (by omega)).trans hmax
    have high : 5*(s k / k) ≤ 6*d+5 := by
      by_contra! big
      nlinarith only [bound, Nat.mul_div_le (s k) k, Nat.mul_le_mul_right (s k / k) low,
        Nat.mul_le_mul_left d big.le, big]
    omega)
  have second := segment (d/6) (d/5) (15*d) (by omega) (by omega) (by omega) (by
    intro k lo hi
    have low : 8*d+5 ≤ 5*k := by omega
    have bound := (mono k (2*d+1) (by omega) (by omega)).trans hmax
    have high : 4*(s k / k) ≤ 5*d+4 := by
      by_contra! big
      nlinarith only [bound, Nat.mul_div_le (s k) k, Nat.mul_le_mul_right (s k / k) low,
        Nat.mul_le_mul_left d big.le, big]
    omega)
  -- The gains from the first two intervals tighten the bound for the third.
  have reserve : 45*s (2*d+1-2*(d/5)) ≤ 86*d*d+111*d := by
    simp only [mul_zero, tsub_zero, add_zero] at first
    nlinarith only [hmax, first, second, Nat.zero_le d,
      Nat.mul_le_mul_left d (show d ≤ 6*(d/6)+5 by omega),
      Nat.mul_le_mul_left d (show d ≤ 5*(d/5)+4 by omega)]
  have third := segment (d/5) (d/4) (10*d) (by omega) le_rfl (by omega) (by
    intro k lo hi
    have low : 3*d+2 ≤ 2*k := by omega
    have bound := mono k (2*d+1-2*(d/5)) (by omega) (by omega)
    have high : 18*(s k / k) ≤ 23*d+36 := by
      by_contra! big
      nlinarith only [reserve, bound, Nat.mul_div_le (s k) k, Nat.mul_le_mul_right (s k / k) low,
        Nat.mul_le_mul_left d big.le, big, Nat.zero_le d]
    omega)
  have start := mono 1 (2*d+1-2*(d/4)) le_rfl (by omega)
  simp only [mul_zero, tsub_zero, add_zero] at first
  nlinarith only [large, hmax, start, first, second, third]

-- Credit: @RoaringRagnar (oeis-a094405 desk notes 2556858, 2556863), @bdharris26 (desk note 1558540)
-- Source: https://lefttosolve.com/p/oeis-a094405
-- A094405. Quantitative version of the barrier strategy in
-- @bdharris26, desk note 1558540. s n is the sum before term n.

private lemma band {n x q : ℕ} (a : q*n ≤ x) (b : x < (q+1)*n) :
    x + x%n + q*n = 2*x := by
  have he : x / n = q := Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using a)
    (by simpa [Nat.mul_comm] using b)
  have := Nat.mod_add_div x n
  rw [he, Nat.mul_comm n q] at this
  omega

private lemma advance {n c x y : ℕ} (h : 8*c+8 ≤ n)
    (r : y = x + x%n) (lo : c*(n+1) ≤ x) :
    (y + c*n = 2*x ∨ (4*c+3)*(n+2) ≤ 4*y) ∧
    ((4*c+3)*(n+1) ≤ 4*x → (c+1)*(n+2) ≤ y ∨ y + (c+1)*n = 2*x) := by
  by_cases a : x < (c+1)*n
  · have eq := band (q:=c) (n:=n) (x:=x) (by nlinarith) a
    exact ⟨Or.inl (by omega), fun _ => Or.inl (by nlinarith)⟩
  by_cases b : x < (c+1+1)*n
  · have eq := band (Nat.le_of_not_gt a) b
    exact ⟨Or.inr (by nlinarith), fun _ => Or.inr (by omega)⟩
  have hy : x ≤ y := by omega
  exact ⟨Or.inr (by nlinarith), fun _ => Or.inl (by nlinarith)⟩

theorem jump {s : ℕ → ℕ} (rec : ∀ i ≥ 2, s (i+1) = s i + s i % i)
    {n c L : ℕ} (hn : 8*c+8 ≤ n) (hl : n+2*L+1 < 2^L)
    (start : c*(n+1) < s n) :
    (c+1)*(n+2*L+1) ≤ s (n+2*L) := by
  have lo (i : ℕ) :
      c*(n+i+1) + 2^i ≤ s (n+i) ∨ (4*c+3)*(n+i+1) ≤ 4*s (n+i) := by
    induction i with
    | zero => left; simpa using Nat.succ_le_of_lt start
    | succ i ih =>
      rw [← Nat.add_assoc n i 1, pow_succ]
      have h := advance (c:=c) (by omega : 8*c+8 ≤ n+i)
        (rec (n+i) (by omega)) (by
          rcases ih with g|g
          · exact (Nat.le_add_right _ _).trans g
          · nlinarith)
      rcases h.1 with h|h
      · rcases ih with g|g
        · left; nlinarith
        · right; nlinarith
      · exact Or.inr h
  have hi (j : ℕ) (hj : j ≤ L) :
      (4*c+3)*(n+L+j+1) ≤ 4*s (n+L+j) := by
    have hh := lo (L+j)
    rw [← Nat.add_assoc n L j] at hh
    have hp : (2:ℕ)^L ≤ 2^(L+j) := Nat.pow_le_pow_right (by decide) (by omega)
    rcases hh with g|g
    · nlinarith
    · exact g
  have endgame (j : ℕ) (hj : j ≤ L) :
      (c+1)*(n+L+j+1) ≤ s (n+L+j) ∨
      s (n+L+j) + 2^j ≤ (c+1)*(n+L+j+1) := by
    induction j with
    | zero => rw [pow_zero]; omega
    | succ j ih =>
      rw [← Nat.add_assoc (n+L) j 1, pow_succ]
      have top := hi j (by omega)
      have h := (advance (c:=c) (by omega : 8*c+8 ≤ n+L+j)
        (rec (n+L+j) (by omega)) (by nlinarith)).2 top
      rcases h with g|g
      · exact Or.inl g
      rcases ih (by omega) with g'|g'
      · left; nlinarith
      · right; nlinarith
  rw [two_mul, ← Nat.add_assoc n L L]
  have z := hi L le_rfl
  rcases endgame L le_rfl with g|g
  · exact g
  · nlinarith

/-- At every endpoint T, either a constant tail has been triggered
or an explicit near-quadratic lower bound holds. -/
theorem envelope {s : ℕ → ℕ} (rec : ∀ i ≥ 2, s (i+1) = s i + s i % i)
    {T C L : ℕ} (size : 8*C + 8 + 2*L*C ≤ T) (exp : T+1 < 2^L) :
    (∃ i c, 2 ≤ i ∧ i ≤ T ∧ c < i ∧ s i = c*(i+1)) ∨ C*(T+1) ≤ s T := by
  by_cases hit : ∃ i c, 2 ≤ i ∧ i ≤ T ∧ c < i ∧ s i = c*(i+1)
  · exact Or.inl hit
  right
  suffices hh : ∀ k ≤ C, ∀ t ≤ T, 8*C+8+2*L*k ≤ t → k*(t+1) ≤ s t by
    exact hh C le_rfl T le_rfl size
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk t ht hsize
    rw [Nat.mul_succ (2*L)] at hsize
    obtain ⟨n,nt⟩ : ∃ n, t = n + 2*L := ⟨t - 2*L, by omega⟩
    subst t
    have low := ih (by omega) n (by omega) (by omega)
    have ne : s n ≠ k*(n+1) := fun h =>
      hit ⟨n,k,by omega,by omega,by omega,h⟩
    exact jump (L:=L) (n:=n) (c:=k) rec (by omega) (by omega) (by omega)

/-- The factor 2^k controls the input size and 2^e controls the coefficient
of the input in the endpoint formula. -/
private lemma time_bound (d k e : ℕ) (hd : d+1 < 2^(k+1)) (hk : k+1 ≤ 2^(e+1)) :
    8*(d+1)+8+2*(k+e+8)*(d+1)+1 < 2^(k+e+8) := by
  rw [pow_succ] at hd hk
  have he : e < 2^e := Nat.lt_two_pow_self
  have coeff : 8+2*(k+e+8) ≤ 28*2^e := by omega
  have small := Nat.mul_le_mul coeff hd.le
  have pos : 1 ≤ 2^k * 2^e := Nat.succ_le_of_lt (by positivity)
  rw [pow_add, pow_add]
  nlinarith only [small, pos]

theorem faster_time (d : ℕ) :
    let L := Nat.log 2 (d+1) + Nat.log 2 (Nat.log 2 (d+1)+1) + 8
    let T := 8*(d+1)+8+2*L*(d+1)
    T+1 < 2^L := by
  dsimp only
  exact time_bound d _ _ (Nat.lt_pow_succ_log_self (by decide) _)
    (Nat.lt_pow_succ_log_self (by decide) _).le

theorem captured (s : ℕ → ℕ) (h : ∀ i ≥ 1, s (i+1) = s i + s i % i)
    {N c : ℕ} (hc : c < N) (hs : s N = c*(N+1)) :
    ∀ i ≥ N, s (i+1) = s i+c := by
  have rem (i : ℕ) (hi : N ≤ i) (eq : s i = c*(i+1)) : s i % i = c := by
    rw [eq, show c*(i+1) = c+i*c by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : c < i)]
  have line (i : ℕ) (hi : N ≤ i) : s i = c*(i+1) := by
    induction i, hi using Nat.le_induction with
    | base => exact hs
    | succ i hi ih =>
      rw [h i (by omega), rem i hi ih, ih, Nat.mul_succ c (i+1)]
  intro i hi
  rw [h i (by omega), rem i hi (line i hi)]

theorem fixed_time (s : ℕ → ℕ) (h : ∀ i ≥ 1, s (i+1) = s i + s i % i)
    {T c L : ℕ} (size : 8*(c+1)+8+2*L*(c+1) ≤ T) (exp : T+1 < 2^L) :
    (∃ M, ∀ i ≥ M, s (i+1) = s i+c) ↔ s T = c*(T+1) := by
  constructor
  · rintro ⟨M, hc⟩
    rcases envelope (s:=s) (fun i hi => h i (by omega)) size exp with
      ⟨j, b, hj, hjT, hb, hit⟩ | high
    · have stay := captured s h hb hit
      have eq : b = c := Nat.add_left_cancel
        ((stay (j+M) (by omega)).symm.trans (hc (j+M) (by omega)))
      subst b
      exact tail_line s h (by omega : 1 ≤ j) stay T hjT
    · have start : c*(T+1) < s T := by nlinarith
      have more := strict_barrier s h (by omega : 2*c < T) start (T+M) (by omega)
      have eq := tail_line s h (by omega : 1 ≤ M+1)
        (fun i hi => hc i (by omega)) (T+M) (by omega)
      exact (more.ne eq.symm).elim
  · exact fun hit => ⟨T, captured s h (by omega : c < T) hit⟩

-- The OEIS entry uses b(1). The formal statement stores this at index zero.
theorem sequence_step (n : ℕ) :
    ∀ i ≥ 1, seqB n (i+1-1) = seqB n (i-1) + seqB n (i-1)%i := by
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1, by omega⟩
  rfl

theorem arith_iff (n d : ℕ) :
    (∃ M, ∀ i ≥ M, seqB n (i+1) = seqB n i+d) ↔
      (∃ M, ∀ i ≥ M, seqB n (i+1-1) = seqB n (i-1)+d) := by
  constructor
  · rintro ⟨M, h⟩
    refine ⟨M+1, ?_⟩
    intro i hi
    obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1, by omega⟩
    exact h j (by omega)
  · rintro ⟨M, h⟩
    exact ⟨M, fun i hi => h (i+1) (by omega)⟩

theorem timed (n d : ℕ) :
    (∃ M, ∀ i ≥ M, seqB n (i+1) = seqB n i+d) ↔
      let L := Nat.log 2 (d+1) + Nat.log 2 (Nat.log 2 (d+1)+1) + 8
      let T := 8*(d+1)+8+2*L*(d+1)
      seqB n (T-1) = d*(T+1) := by
  exact (arith_iff n d).trans (fixed_time (fun i => seqB n (i-1)) (sequence_step n)
    (c:=d) (L:=Nat.log 2 (d+1) + Nat.log 2 (Nat.log 2 (d+1)+1) + 8)
    le_rfl (faster_time d))

theorem below (n d : ℕ) (win : ∃ M, ∀ i ≥ M, seqB n (i+1) = seqB n i+d)
    (N : ℕ) (hN : 2*d < N) : seqB n (N-1) ≤ d*(N+1) := by
  obtain ⟨M, hc⟩ := (arith_iff n d).mp win
  by_contra! high
  have more := strict_barrier (fun i => seqB n (i-1)) (sequence_step n)
    hN high (N+M) (by omega)
  have eq := tail_line (fun i => seqB n (i-1)) (sequence_step n)
    (by omega : 1 ≤ M+1) (fun i hi => hc i (by omega)) (N+M) (by omega)
  exact more.ne eq.symm

theorem seed_cap (n d : ℕ) (win : ∃ M, ∀ i ≥ M, seqB n (i+1) = seqB n i+d) :
    n ≤ d*(d+1) ∧
    45*(2*n-1) + 6*d*(d/6) + 5*d*(d/5) + 10*d*(d/4) ≤ 90*d*(d+1) := by
  have bound := below n d win (2*d+1) (by omega)
  rw [show d*(2*d+1+1) = 2*d*(d+1) by ring] at bound
  have cap := strongest (fun i => seqB n (i-1)) (sequence_step n) d bound
  change 45*(2*n-1) + _ + _ + _ ≤ _ at cap
  refine ⟨?_,cap⟩
  rw [show 90*d*(d+1) = 90*(d*(d+1)) by ring] at cap
  omega

theorem uniq (n a b : ℕ) (ha : ∃ M, ∀ i ≥ M, seqB n (i+1) = seqB n i+a)
    (hb : ∃ M, ∀ i ≥ M, seqB n (i+1) = seqB n i+b) : a = b := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  exact Nat.add_left_cancel ((hA (A+B) (by omega)).symm.trans (hB (A+B) (by omega)))

theorem low_solution (n : ℕ) (hs : seqB n 408 ≤ 41000) (low : seqB n 408%410 = 0) :
    ∃ M, ∀ i ≥ M, seqB n (i+1) = seqB n i + seqB n 408/410 := by
  apply (arith_iff _ _).mpr
  refine ⟨409, captured (fun i => seqB n (i-1)) (sequence_step n)
    (by omega : seqB n 408/410 < 409) ?_⟩
  exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero low)).symm

theorem low_bound (n d : ℕ) (win : ∃ M, ∀ i ≥ M, seqB n (i+1) = seqB n i+d)
    (hd : d ≤ 100) : n ≤ 10100 ∧ seqB n 408 ≤ 41000 := by
  have cap := (seed_cap n d win).1
  have bound := below n d win 409 (by omega)
  exact ⟨cap.trans (Nat.mul_le_mul hd (Nat.succ_le_succ hd)), bound.trans
    (Nat.mul_le_mul_right 410 hd)⟩

theorem count_cover (S D : Finset ℕ) (f : ℕ → Finset ℕ)
    (hs : ∀ d ∈ D, f d ⊆ S)
    (hu : ∀ d ∈ D, ∀ e ∈ D, ∀ n ∈ f d, n ∈ f e → d=e) :
    (∑ d ∈ D, (f d).card) = S.card ↔ ∀ n ∈ S, ∃ d ∈ D, n ∈ f d := by
  have disj : (D : Set ℕ).PairwiseDisjoint f := by
    intro d hd e he ne
    exact disjoint_left.mpr (fun n hn hn' => ne (hu d hd e he n hn hn'))
  have sub : D.biUnion f ⊆ S := by
    intro n hn
    obtain ⟨d,hd,hnd⟩ := mem_biUnion.mp hn
    exact hs d hd hnd
  rw [← card_biUnion disj]
  constructor
  · intro eq n hn
    have cover := eq_of_subset_of_card_le sub eq.ge
    exact mem_biUnion.mp (cover.symm ▸ hn)
  · intro hit
    exact congrArg Finset.card (Subset.antisymm sub (fun n hn => mem_biUnion.mpr (hit n hn)))

theorem prefix_cover (S : Finset ℕ) (f : ℕ → Finset ℕ)
    (hs : ∀ d ≥ 101, f d ⊆ S)
    (hu : ∀ d ≥ 101, ∀ e ≥ 101, ∀ n ∈ f d, n ∈ f e → d=e) :
    (∃ B : ℕ, (∑ d ∈ Icc 101 B, (f d).card) = S.card) ↔
      ∀ n ∈ S, ∃ d ≥ 101, n ∈ f d := by
  have finite_case (B : ℕ) := count_cover S (Icc 101 B) f
    (fun d hd => hs d (mem_Icc.mp hd).1)
    (fun d hd e he => hu d (mem_Icc.mp hd).1 e (mem_Icc.mp he).1)
  constructor
  · rintro ⟨B, eq⟩ n hn
    obtain ⟨d, hd, hnd⟩ := (finite_case B).mp eq n hn
    exact ⟨d, (mem_Icc.mp hd).1, hnd⟩
  · intro hit
    choose! g hg hn using hit
    refine ⟨S.sup g, (finite_case _).mpr ?_⟩
    intro n h
    exact ⟨g n, mem_Icc.mpr ⟨hg n h, Finset.le_sup h⟩, hn n h⟩

-- Each coefficient counts a finite inverse image using a single value of seqB.
-- The two inequalities discard impossible starting indices before iteration.
theorem prefix_iff (small : ∀ n : ℕ, 1 ≤ n → n ≤ 10100 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0)
    (K : ℕ) :
    (∃ B : ℕ, (∑ d ∈ Icc 101 B, (
      let L := Nat.log 2 (d+1) + Nat.log 2 (Nat.log 2 (d+1)+1) + 8
      let T := 8*(d+1)+8+2*L*(d+1)
      (Icc 1 (min K (d*(d+1)))).filter fun n =>
        45*(2*n-1) + 6*d*(d/6) + 5*d*(d/5) + 10*d*(d/4) ≤ 90*d*(d+1) ∧
        seqB n (T-1) = d*(T+1)).card) =
      ((Icc 1 K).filter (fun n => 10100 < n ∨ 41000 < seqB n 408)).card) ↔
    (∀ n : ℕ, 1 ≤ n → n ≤ K → ∃ M d : ℕ, ∀ i ≥ M, seqB n (i+1) = seqB n i+d) := by
  let S := (Icc 1 K).filter (fun n => 10100 < n ∨ 41000 < seqB n 408)
  let f := fun (d : ℕ) =>
      let L := Nat.log 2 (d+1) + Nat.log 2 (Nat.log 2 (d+1)+1) + 8
      let T := 8*(d+1)+8+2*L*(d+1)
      (Icc 1 (min K (d*(d+1)))).filter fun n =>
        45*(2*n-1) + 6*d*(d/6) + 5*d*(d/5) + 10*d*(d/4) ≤ 90*d*(d+1) ∧
        seqB n (T-1) = d*(T+1)
  have spec (n d : ℕ) : n ∈ f d ↔
      1 ≤ n ∧ n ≤ K ∧ ∃ M, ∀ i ≥ M, seqB n (i+1) = seqB n i+d := by
    simp only [f, mem_filter, mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨a,b,_⟩,_,hit⟩
      exact ⟨a,b,(timed n d).mpr hit⟩
    · rintro ⟨a,b,win⟩
      obtain ⟨cap,cut⟩ := seed_cap n d win
      exact ⟨⟨a,b,cap⟩,cut,(timed n d).mp win⟩
  have sub (d : ℕ) (hd : 101 ≤ d) : f d ⊆ S := by
    intro n hn
    obtain ⟨a,b,w⟩ := (spec n d).mp hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b⟩, ?_⟩
    by_contra! h
    have eq := uniq n d _ w (low_solution n h.2 (small n a h.1 h.2))
    omega
  have disj : ∀ d ≥ 101, ∀ e ≥ 101, ∀ n ∈ f d, n ∈ f e → d=e := by
    intro d _ e _ n h g
    exact uniq n d e ((spec n d).mp h).2.2 ((spec n e).mp g).2.2
  refine (prefix_cover S f sub disj).trans ?_
  constructor
  · intro cover n hn hu
    by_cases large : 10100 < n ∨ 41000 < seqB n 408
    · obtain ⟨d,_,hd⟩ := cover n (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,hu⟩,large⟩)
      obtain ⟨M,hM⟩ := ((spec n d).mp hd).2.2
      exact ⟨M,d,hM⟩
    · push Not at large
      obtain ⟨M,hM⟩ := low_solution n large.2 (small n hn large.1 large.2)
      exact ⟨M,_,hM⟩
  · intro all n hn
    obtain ⟨h,large⟩ := mem_filter.mp hn
    obtain ⟨a,b⟩ := mem_Icc.mp h
    obtain ⟨M,d,hM⟩ := all n a b
    refine ⟨d,?_,(spec n d).mpr ⟨a,b,M,hM⟩⟩
    by_contra! hd
    have cap := low_bound n d ⟨M,hM⟩ (by omega)
    omega

-- At i=409 every trajectory still below the 100-line is on an exact line
-- if it started within the only possible seed range for d ≤ 100.
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 10100 → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0

-- Do the counts of the higher finite inverse images exhaust each residual prefix?
def H2 : Prop :=
  ∀ K : ℕ, ∃ B : ℕ, (∑ d ∈ Icc 101 B, (
      let L := Nat.log 2 (d+1) + Nat.log 2 (Nat.log 2 (d+1)+1) + 8
      let T := 8*(d+1)+8+2*L*(d+1)
      (Icc 1 (min K (d*(d+1)))).filter fun n =>
        45*(2*n-1) + 6*d*(d/6) + 5*d*(d/5) + 10*d*(d/4) ≤ 90*d*(d+1) ∧
        seqB n (T-1) = d*(T+1)).card) =
      ((Icc 1 K).filter (fun n => 10100 < n ∨ 41000 < seqB n 408)).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117846.main := by
  intro small mass n hn
  exact (prefix_iff small n).mp (mass n) n hn le_rfl

end OMA.R_oeis_a117846_R3
