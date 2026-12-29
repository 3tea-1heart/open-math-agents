import OMAStatements.S_oeis_a111097
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-! Exact rational comparisons around the maximum-likelihood urn size. -/

section

open OMA.S_oeis_a111097

def cubic (m : ℕ) (x : ℚ) : ℚ :=
  1 - m * x + (m : ℚ) * (m - 1) / 2 * x ^ 2 -
    (m : ℚ) * (m - 1) * (m - 2) / 6 * x ^ 3

def quartic (m : ℕ) (x : ℚ) : ℚ :=
  cubic m x + (m : ℚ) * (m - 1) * (m - 2) * (m - 3) / 24 * x ^ 4

lemma fall3 (m : ℕ) : 0 ≤ (m : ℚ) * (m - 1) * (m - 2) := by
  obtain _|_|m := m <;> norm_num
  ring_nf
  positivity

lemma fall4 (m : ℕ) : 0 ≤ (m : ℚ) * (m - 1) * (m - 2) * (m - 3) := by
  obtain _|_|_|m := m <;> norm_num
  ring_nf
  positivity

lemma truncation (m : ℕ) (x : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    cubic m x ≤ (1 - x) ^ m ∧ (1 - x) ^ m ≤ quartic m x := by
  induction m with
  | zero => simp [cubic, quartic]
  | succ m ih =>
      have hxsub : 0 ≤ 1 - x := sub_nonneg.mpr hx'
      have h3 := mul_nonneg (fall3 m) (pow_nonneg hx 4)
      have h4 := mul_nonneg (fall4 m) (pow_nonneg hx 5)
      simp only [quartic,cubic,Nat.cast_add,Nat.cast_one,pow_succ _ m] at ih ⊢
      constructor
      · linear_combination (1-x)*ih.1 + h3/6
      · linear_combination (1-x)*ih.2 + h4/24

def gap (n : ℕ) (x : ℚ) : ℚ :=
  (n : ℚ) - ∑ k ∈ Finset.range (n + 1), (1 - x) ^ k

lemma gap_eq (n : ℕ) (x : ℚ) :
    x * gap n x = (1 - x) ^ (n + 1) - (1 - n * x) := by
  unfold gap
  linear_combination (geom_sum_mul (1-x) (n+1))

lemma gap_mono {n : ℕ} {x y : ℚ} (hxy : x ≤ y) (hy : y ≤ 1) :
    gap n x ≤ gap n y := by
  unfold gap
  exact sub_le_sub_left (Finset.sum_le_sum fun k _ =>
    pow_le_pow_left₀ (sub_nonneg.mpr hy) (by linarith) k) _

lemma gap_bounds (n : ℕ) {x : ℚ} (hx : 0 < x) (hx' : x ≤ 1) :
    let A : ℚ := n * (n + 1) / 2
    let b : ℚ := (n - 1) / 3
    let C : ℚ := A * b * (n - 2) / 4
    (-1 + A * x - A * b * x ^ 2 ≤ gap n x ∧
      gap n x ≤ -1 + A * x - A * b * x ^ 2 + C * x ^ 3) := by
  dsimp only []
  have ht := truncation (n + 1) x hx.le hx'
  have hgap := gap_eq n x
  simp only [quartic,cubic,Nat.cast_add,Nat.cast_one] at ht
  constructor <;> apply le_of_mul_le_mul_left _ hx
  · linear_combination ht.1 - hgap
  · linear_combination ht.2 + hgap

lemma threshold_signs (n : ℕ) (hn : 2 ≤ n) :
    let A : ℚ := n * (n + 1) / 2
    gap n (1 / (A - ((n : ℚ) - 1) / 3)) < 0 ∧
      0 < gap n (1 / (A - (n : ℚ) / 3)) := by
  obtain ⟨r,rfl⟩ : ∃ r,n=r+2 := ⟨n-2,by omega⟩
  let u : ℚ := r+2
  let A := u*(u+1)/2
  let b := (u-1)/3
  let s := A-b
  let t := A-u/3
  push_cast
  change gap (r+2) (1/s)<0 ∧ 0<gap (r+2) (1/t)
  have hs : 1 ≤ s := by dsimp [s,A,b,u]; nlinarith [show (0:ℚ) ≤ r by positivity,sq_nonneg (r:ℚ)]
  have ht : 1 ≤ t := by dsimp [t,A,u]; nlinarith [show (0:ℚ) ≤ r by positivity,sq_nonneg (r:ℚ)]
  have hs0 : 0<s := by linarith
  have ht0 : 0<t := by linarith
  have bound (v : ℚ) (p : 0<v) (q : 1≤v) :=
    gap_bounds (r+2) (one_div_pos.mpr p) ((div_le_iff₀ p).mpr (by simpa))
  constructor
  · refine lt_of_le_of_lt (bound s hs0 hs).2 ?_
    push_cast
    have h : 0 < b^2*s-A*b*(u-2)/4 := by
      dsimp [s,b,A,u]
      ring_nf
      positivity
    change -1+A*(1/s)-A*b*(1/s)^2+A*b*(u-2)/4*(1/s)^3 < 0
    field_simp
    dsimp [s] at h ⊢
    linarith only [h]
  · refine lt_of_lt_of_le ?_ (bound t ht0 ht).1
    push_cast
    change 0 < -1+A*(1/t)-A*b*(1/t)^2
    field_simp
    dsimp [t,A,u,b]
    nlinarith [show (0:ℚ) ≤ r by positivity,sq_nonneg (r:ℚ)]

def mode (n : ℕ) : ℕ := n * (n + 1) / 2 - 1 - (n - 1) / 3

lemma mode_geometry (n : ℕ) (hn : 2 ≤ n) :
    let A : ℚ := n * (n + 1) / 2
    n ≤ mode n ∧ A - ((n : ℚ) - 1) / 3 ≤ (mode n : ℚ) + 1 ∧
      (mode n : ℚ) ≤ A - (n : ℚ) / 3 := by
  have he := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one n)
  have ht : 4*n ≤ n*(n+1)+2 := by
    obtain _|_|n := n <;> first | omega | nlinarith
  have e : n ≤ mode n ∧ 3*(n*(n+1))+2 ≤ 6*(mode n + 1)+2*n ∧
      6*mode n+2*n ≤ 3*(n*(n+1)) := by unfold mode; omega
  have f := e.2
  qify at f
  exact ⟨e.1,by linarith,by linarith⟩

lemma adjacent_sign (n N : ℕ) (hn : 2 ≤ n) :
    (N < mode n → 0 < gap n (1 / ((N : ℚ) + 1))) ∧
      (mode n ≤ N → gap n (1 / ((N : ℚ) + 1)) < 0) := by
  let A : ℚ := n * (n + 1) / 2
  let s : ℚ := A - ((n : ℚ) - 1) / 3
  let t : ℚ := A - (n : ℚ) / 3
  let w : ℚ := (N : ℚ) + 1
  have hsign := threshold_signs n hn
  have hmode := mode_geometry n hn
  have hw₁ : 1 ≤ w := by dsimp [w]; linarith [Nat.cast_nonneg (α := ℚ) N]
  have hs₁ : 1 ≤ s := by
    have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
    dsimp [s, A]
    nlinarith [sq_nonneg ((n : ℚ) - 2)]
  have hw₀ : 0 < w := by linarith
  have hs₀ : 0 < s := by linarith
  constructor
  · intro h
    have hwt : w ≤ t := le_trans (by dsimp [w]; exact_mod_cast (show N + 1 ≤ mode n by omega)) hmode.2.2
    exact hsign.2.trans_le (gap_mono (one_div_le_one_div_of_le hw₀ hwt) ((div_le_iff₀ hw₀).2 (by simpa using hw₁)))
  · intro h
    have hsw : s ≤ w := hmode.2.1.trans (by dsimp [w]; exact_mod_cast (show mode n + 1 ≤ N + 1 by omega))
    exact (gap_mono (one_div_le_one_div_of_le hs₀ hsw) ((div_le_iff₀ hs₀).2 (by simpa using hs₁))).trans_lt hsign.1

lemma likelihood_pos {n N : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    0 < likelihood n N := by
  unfold likelihood
  have hdesc := Nat.descFactorial_pos.mpr hN
  have hN0 : 0 < N := hn.trans_le hN
  positivity

lemma likelihood_step (n N : ℕ) (hn : 0 < n) (hN : n ≤ N) :
    let x : ℚ := 1 / ((N : ℚ) + 1)
    let d : ℚ := 1 - n * x
    0 < x ∧ 0 < d ∧
      likelihood n (N + 1) - likelihood n N = (likelihood n N / d) * (x * gap n x) := by
  let w : ℚ := N+1
  let x := 1/w
  let d := 1-n*x
  change 0<x ∧ 0<d ∧ likelihood n (N+1)-likelihood n N = likelihood n N/d*(x*gap n x)
  have hN0 : 0<N := by omega
  have hw : 0<w := by unfold w; positivity
  have hw' : 0<w-n := by rw [sub_pos]; unfold w; exact_mod_cast (by omega : n<N+1)
  have hd : d=(w-n)/w := by unfold d x; field_simp
  have hp : 0<d := by rw [hd]; exact div_pos hw' hw
  refine ⟨one_div_pos.mpr hw,hp,?_⟩
  have hfac := congrArg (fun z : ℕ => (z:ℚ)) (Nat.succ_descFactorial N n)
  push_cast [Nat.cast_sub (by omega : n≤N+1)] at hfac
  have base : 1-x=N/w := by unfold x w; field_simp; ring
  rw [gap_eq,mul_sub,div_mul_cancel₀ _ hp.ne',base,div_pow,hd]
  congr 1
  unfold w at hw'
  unfold likelihood w
  push_cast
  field_simp
  linear_combination hfac

lemma monotone_steps (n N : ℕ) (hn : 2 ≤ n) (hN : n ≤ N) :
    (N < mode n → likelihood n N < likelihood n (N + 1)) ∧
      (mode n ≤ N → likelihood n (N + 1) < likelihood n N) := by
  have hn0 : 0 < n := by omega
  have hL := likelihood_pos hn0 hN
  obtain ⟨hx, hd, hstep⟩ := likelihood_step n N hn0 hN
  obtain ⟨hup, hdown⟩ := adjacent_sign n N hn
  constructor
  · intro h
    apply sub_pos.mp
    rw [hstep]
    exact mul_pos (div_pos hL hd) (mul_pos hx (hup h))
  · intro h
    apply sub_neg.mp
    rw [hstep]
    exact mul_neg_of_pos_of_neg (div_pos hL hd) (mul_neg_of_pos_of_neg hx (hdown h))

lemma unique_mode (n : ℕ) (hn : 2 ≤ n) (N : ℕ) (hN : N ≠ mode n) :
    likelihood n N < likelihood n (mode n) := by
  have hM := (mode_geometry n hn).1
  have hn0 : 0 < n := by omega
  by_cases hlow : N < n
  · have hzero := Nat.descFactorial_of_lt hlow
    simp only [likelihood, hzero, Nat.cast_zero, mul_zero, zero_div]
    exact likelihood_pos hn0 hM
  have hge : n ≤ N := by omega
  by_cases hlt : N < mode n
  · have hmono : StrictMonoOn (likelihood n) (Set.Icc n (mode n)) :=
      strictMonoOn_of_lt_succ Set.ordConnected_Icc fun k _ hk hk' => by
        have hk'': k + 1 ≤ mode n := hk'.2
        exact (monotone_steps n k hn hk.1).1 (by omega)
    exact hmono ⟨hge, hlt.le⟩ ⟨hM, le_rfl⟩ hlt
  · have hgt : mode n < N := by omega
    have hanti : StrictAntiOn (likelihood n) (Set.Ici (mode n)) :=
      strictAntiOn_of_succ_lt Set.ordConnected_Ici fun k _ hk _ =>
        (monotone_steps n k hn (hM.trans hk)).2 hk
    exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt

lemma a_of_unique {n z : ℕ} (hn : 0 < n) (hz : 0 < z)
    (hmax : ∀ N : ℕ, 0 < N → N ≠ z → likelihood n N < likelihood n z) : a n = z := by
  have hset : {N : ℕ | 0 < N ∧ ∀ K : ℕ, 0 < K → likelihood n K ≤ likelihood n N} = {z} := by
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hne
      exact (not_lt_of_ge (h.2 z hz)) (hmax N h.1 hne)
    · intro h
      subst N
      refine ⟨hz, fun K hK => ?_⟩
      by_cases h : K = z
      · subst K
        rfl
      · exact (hmax K hK h).le
  simp [a, hn.ne', hset]

lemma a_one : a 1 = 1 := by
  apply a_of_unique (by decide) (by decide)
  intro N hN hne
  have h : (1 : ℚ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℚ) < N := by linarith
  have hprob : likelihood 1 N = 1 / (N : ℚ) := by
    norm_num [likelihood, Nat.descFactorial_one, pow_two]
  have hone : likelihood 1 1 = 1 := by norm_num [likelihood]
  rw [hprob, hone]
  exact (div_lt_iff₀ hN0).2 (by simpa using h)

lemma a_formula (n : ℕ) (hn : 2 ≤ n) :
    a n = n * (n + 1) / 2 - 1 - (n - 1) / 3 := by
  change a n = mode n
  have hM := (mode_geometry n hn).1
  exact a_of_unique (by omega) (by omega) fun N _ => unique_mode n hn N

def tri (n : ℕ) : ℕ := n * (n + 1) / 2

lemma tri_step (n : ℕ) : tri (n + 1) = tri n + n + 1 := by
  unfold tri
  rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring]
  omega

lemma le_tri (n : ℕ) : n ≤ tri n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tri_step]
    omega

lemma second_diff (h1 : a 1 = 1)
    (h : ∀ n : ℕ, 2 ≤ n → a n = n*(n+1)/2 - 1 - (n-1)/3)
    (n : ℕ) (hn : 0 < n) :
    (a (n + 2) : ℤ) - 2 * (a (n + 1) : ℤ) + (a n : ℤ) = secondDifferenceValue n := by
  by_cases hsmall : n = 1
  · subst n
    norm_num [h1, h 2 (by omega), h 3 (by omega), secondDifferenceValue]
  have := le_tri n
  have v (j : ℕ) (hj : 2 ≤ j) : a j = tri j - 1 - (j-1)/3 := h j hj
  rw [v _ (by omega),v _ (by omega),v _ (by omega),tri_step (n+1),tri_step n]
  simp only [secondDifferenceValue,if_neg hsmall]
  split_ifs <;> omega

open PowerSeries in
lemma series (h1 : a 1 = 1)
    (h : ∀ n : ℕ, 2 ≤ n → a n = n*(n+1)/2 - 1 - (n-1)/3) :
    (1 - X)^3 * (1 + X + X^2) * mk (fun n => (a n : ℤ)) =
      (X * (1 + 2*X^2 - X^3 + 2*X^4 - X^5) : ℤ⟦X⟧) := by
  have h0 : a 0 = 0 := by simp [a]
  ext (_|_|_|_|_|_|_|k) <;>
    simp [pow_succ,mul_add,mul_sub,sub_mul,mul_assoc,coeff_succ_X_mul,
      coeff_X,coeff_C_mul,← map_ofNat (C : ℤ →+* _),-eq_intCast]
  all_goals try (norm_num [h0,h1,h];done)
  have e := second_diff h1 h (k+5) (by omega)
  have f := second_diff h1 h (k+2) (by omega)
  simp only [secondDifferenceValue,Nat.add_assoc,Nat.reduceAdd] at e f ⊢
  split_ifs at e f <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a111097.main :=
  ⟨a_one,a_formula,second_diff a_one a_formula,series a_one a_formula⟩

end
