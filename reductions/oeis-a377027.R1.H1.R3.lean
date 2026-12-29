import OMAReductions.R_oeis_a377027_R1

-- Reduction oeis-a377027.R1.H1.R3 of step oeis-a377027.R1.H1
-- Credit: @flash631

namespace OMA.R_oeis_a377027_R1_H1_R3

open Finset OMA.S_oeis_a377027

/-- If the ones end, the twos end. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsA377027 a →
  (∃ B, ∀ n, B < n → a n ≠ 1) → ∃ B, ∀ n, B < n → a n ≠ 2

/-- After the last 1 and 2, there is a fixed visit threshold K for which
the number of labels reaching K visits has lower density zero. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA377027 a →
  (∀ m, 1 ≤ m → m ≤ 2 → ∃ B, ∀ n, B < n → a n ≠ m) →
  ∃ K : ℕ, 2 ≤ K ∧ ∀ c B : ℕ, ∃ N ≥ B,
    c * ((((Icc 1 N).image a).filter fun x => K ≤ count a N x).card + 1) < N

open Finset

namespace AXMean

lemma choose_primes (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ B < ∑ p ∈ S, (1 : ℝ) / p := by
  by_contra! h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c := B)
  · intro p
    exact Set.indicator_nonneg (fun i _ ↦ by positivity) p
  intro S
  specialize h (S.filter Nat.Prime) (fun p hp ↦ (mem_filter.mp hp).2)
  simpa only [sum_filter, Set.indicator, Set.mem_ofPred_eq] using h

lemma count (p N : ℕ) :
    (∑ i ∈ Icc 1 N, if p ∣ i then (1 : ℝ) else 0) = ↑(N / p) := by
  rw [sum_boole, ← Nat.card_multiples' N p]
  congr 2
  ext i
  simp only [mem_filter, mem_Icc, mem_range]
  omega

lemma lower (p N : ℕ) (hp : Nat.Prime p) :
    (N : ℝ) * (1 / p) - 1 ≤ ∑ i ∈ Icc 1 N, if p ∣ i then (1 : ℝ) else 0 := by
  rw [count, mul_one_div, sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr hp.pos)]
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self (N / p))).le

lemma pair (p q N : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (∑ i ∈ Icc 1 N, (if p ∣ i then (1 : ℝ) else 0) * (if q ∣ i then (1 : ℝ) else 0)) ≤
      N * ((1 : ℝ) / p) * (1 / q) + (if p = q then N * ((1 : ℝ) / p) else 0) := by
  by_cases h : p = q
  · subst q
    have he : ∀ i : ℕ, (if p ∣ i then (1 : ℝ) else 0) * (if p ∣ i then (1 : ℝ) else 0) =
        (if p ∣ i then (1 : ℝ) else 0) := by
      intro i
      by_cases hi : p ∣ i <;> simp [hi]
    simp_rw [he]
    rw [count, if_true]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [mul_one_div]
    exact Nat.cast_div_le
  have hc := (Nat.coprime_primes hp hq).mpr h
  have he : ∀ i : ℕ, (if p ∣ i then (1 : ℝ) else 0) * (if q ∣ i then (1 : ℝ) else 0) =
      (if p * q ∣ i then (1 : ℝ) else 0) := by
    intro i
    have hd : p * q ∣ i ↔ p ∣ i ∧ q ∣ i :=
      ⟨fun h' ↦ ⟨dvd_of_mul_right_dvd h', dvd_of_mul_left_dvd h'⟩,
       fun h' ↦ hc.mul_dvd_of_dvd_of_dvd h'.1 h'.2⟩
    by_cases hi : p ∣ i <;> simp [hd, hi]
  simp_rw [he]
  rw [count, if_neg h, add_zero, mul_one_div, mul_one_div, div_div, ← Nat.cast_mul]
  exact Nat.cast_div_le

lemma second (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (N : ℕ) :
    (∑ i ∈ Icc 1 N, (∑ p ∈ S, if p ∣ i then (1 : ℝ) else 0)^2) ≤
      N * (∑ p ∈ S, (1 : ℝ) / p)^2 + N * (∑ p ∈ S, (1 : ℝ) / p) := by
  simp_rw [pow_two, sum_mul_sum]
  rw [sum_comm]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [sum_comm]
  have h := sum_le_sum (s := S) (fun q hq ↦ pair p q N (hS p hp) (hS q hq))
  simpa only [sum_add_distrib, sum_ite_eq, if_pos hp, mul_assoc] using h

lemma val_bound (p N : ℕ) (hp : Nat.Prime p) :
    (∑ i ∈ Icc 1 N, (padicValNat p i : ℝ)) ≤
      N * (1 / (p : ℝ) + 2 * (1 / (p : ℝ)^2)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hf : ∑ i ∈ Icc 1 N, padicValNat p i = padicValNat p N.factorial := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega), ih, Nat.factorial_succ,
        padicValNat.mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n), add_comm]
  have hu : (p - 1) * padicValNat p N.factorial ≤ N := by
    rw [sub_one_mul_padicValNat_factorial]
    exact Nat.sub_le _ _
  have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₁ : 0 < (p : ℝ) - 1 := by linarith
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [← Nat.cast_sum, hf]
  calc
    _ ≤ (N : ℝ) * (1 / (p - 1 : ℝ)) := by
        rw [mul_one_div, le_div_iff₀ h₁, mul_comm, ← Nat.cast_one (R := ℝ),
          ← Nat.cast_sub hp.one_lt.le]
        exact_mod_cast hu
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
        field_simp
        linarith

lemma pointwise (k x y μ : ℝ) (hk : 0 ≤ k) (h : x ≤ y) :
    k * |y - μ| ≤ (x^2 + (μ^2 + k^2)) / 2 + k*y - (k+μ)*x := by
  rcases le_total μ y with hy | hy
  · rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    nlinarith only [sq_nonneg (x - μ - k)]
  · rw [abs_of_nonpos (sub_nonpos.mpr hy)]
    nlinarith only [sq_nonneg (x - μ + k), mul_le_mul_of_nonneg_left h hk]

lemma divide_sum (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp only [div_eq_mul_inv, sum_mul]

lemma mean_bound (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (N : ℕ)
    (k μ M : ℝ) (hk : 0 ≤ k) (hμ : 0 < μ) (he : μ = ∑ p ∈ S, (1 : ℝ) / p)
    (hM : (∑ p ∈ S, 1 / (p : ℝ)^2) ≤ M) (hB : k^2 + 4*k*M ≤ μ) :
    k * (∑ i ∈ Icc 1 N, |(∑ p ∈ S, (padicValNat p i : ℝ)) - μ|) ≤
      N * μ + (k + μ) * S.card := by
  let X (i : ℕ) := ∑ p ∈ S, if p ∣ i then (1 : ℝ) else 0
  let Y (i : ℕ) := ∑ p ∈ S, (padicValNat p i : ℝ)
  have hl : N * μ - S.card ≤ ∑ i ∈ Icc 1 N, X i := by
    unfold X
    rw [sum_comm, he]
    have h := sum_le_sum (s := S) (fun p hp ↦ lower p N (hS p hp))
    simpa only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] using h
  have hs : (∑ i ∈ Icc 1 N, (X i)^2) ≤ N * μ^2 + N * μ := by
    rw [he]
    exact second S hS N
  have hu : (∑ i ∈ Icc 1 N, Y i) ≤ N * (μ + 2*M) := by
    unfold Y
    rw [sum_comm, he]
    refine (sum_le_sum fun p hp ↦ val_bound p N (hS p hp)).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left hM (by norm_num)) _) (by positivity)
  have hxy (i : ℕ) (hi : i ∈ Icc 1 N) : X i ≤ Y i := by
    refine sum_le_sum fun p hp ↦ ?_
    let _ : Fact p.Prime := ⟨hS p hp⟩
    by_cases hd : p ∣ i
    · rw [if_pos hd]
      exact_mod_cast one_le_padicValNat_of_dvd (p := p) (Nat.ne_of_gt (mem_Icc.mp hi).1) hd
    · rw [if_neg hd]
      exact Nat.cast_nonneg _
  have hw := sum_le_sum (s := Icc 1 N)
    (fun i hi ↦ pointwise k (X i) (Y i) μ hk (hxy i hi))
  simp only [sum_sub_distrib, sum_add_distrib, ← divide_sum, ← mul_sum, sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hw
  refine hw.trans ?_
  linarith only [hs, mul_le_mul_of_nonneg_left hl (add_nonneg hk hμ.le),
    mul_le_mul_of_nonneg_left hu hk, mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) N)]

theorem exists_weight (K : ℕ) (hK : 1 ≤ K) :
    ∃ (w : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ n, 0 ≤ w n) ∧
      (∀ x y : ℕ, 0 < x → 0 < y → w (x*y) = w x + w y) ∧
      ∀ N : ℕ, (K : ℝ) * (∑ i ∈ Icc 1 N, |w i - 1|) ≤ (N : ℝ) + C := by
  let M := ∑' n : ℕ, 1 / (n : ℝ)^2
  have hM : 0 ≤ M := tsum_nonneg fun _ ↦ by positivity
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  obtain ⟨S, hS, hB⟩ := choose_primes ((K : ℝ)^2 + 4*K*M)
  let μ := ∑ p ∈ S, (1 : ℝ) / p
  have hμ : 0 < μ := lt_trans (by positivity) hB
  let Y (i : ℕ) := ∑ p ∈ S, (padicValNat p i : ℝ)
  refine ⟨fun i ↦ Y i / μ, ((K : ℝ) + μ) * S.card / μ, by positivity, ?_, ?_, ?_⟩
  · intro n
    unfold Y
    positivity
  · intro x y hx hy
    unfold Y
    rw [← add_div, ← sum_add_distrib]
    refine congrArg (· / μ) (sum_congr rfl fun p hp ↦ ?_)
    let _ : Fact p.Prime := ⟨hS p hp⟩
    rw [padicValNat.mul hx.ne' hy.ne', Nat.cast_add]
  · intro N
    have hm : (∑ p ∈ S, 1 / (p : ℝ)^2) ≤ M :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).sum_le_tsum S
        (fun _ _ ↦ by positivity)
    have hw := mean_bound S hS N K μ M hk.le hμ rfl hm hB.le
    have he (i : ℕ) : |Y i / μ - 1| = |Y i - μ| / μ := by
      rw [div_sub_one hμ.ne', abs_div, abs_of_pos hμ]
    simp_rw [he]
    rw [← divide_sum, ← mul_div_assoc, div_le_iff₀ hμ, add_mul, div_mul_cancel₀ _ hμ.ne']
    exact hw

end AXMean

namespace AXPack
open Finset OMA.S_oeis_a377027

-- Parent reduction and count/term lemmas by @vick33.
open OMA.R_oeis_a377027_R1 (count_le count_mono count_pos count_succ term_bounds)

namespace A377027Collision

variable {a : ℕ → ℕ} {T N u v w k n : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)
-- Rank and sending lemmas follow @MonMothma1ABY (oeis-a377027.R1.H2.R2).

lemma rank (hk : 1 ≤ k) (h : k ≤ count a N u) :
    ∃ i, 1 ≤ i ∧ i ≤ N ∧ a i = u ∧ count a i u = k := by
  induction N with
  | zero => simp [count] at h; omega
  | succ N ih =>
    by_cases hN : k ≤ count a N u
    · obtain ⟨i, hi, hi', h1, h2⟩ := ih hN
      exact ⟨i, hi, by omega, h1, h2⟩
    have hs := count_succ a N u
    by_cases e : a (N+1) = u
    · rw [if_pos e] at hs
      exact ⟨N+1, by omega, le_rfl, e, by omega⟩
    · rw [if_neg e] at hs
      omega

/-- A proper divisor `u` of `w` with enough visits sends one arrival to `w`. -/
lemma send (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i)
    (hw : T < w) (hu : u < w) (hd : u ∣ w) (hr : w ≤ count a n u * u) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = u ∧ a (i+1) = w := by
  obtain ⟨k, rfl⟩ := hd
  have hp : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at hu)
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp at hu
  rw [mul_comm u k] at hr hw ⊢
  obtain ⟨i, hi, hiN, he, hc⟩ := rank (by omega : 1 ≤ k)
    (Nat.le_of_mul_le_mul_right hr hp)
  have hi' : count a i (a i) = k := by rw [he, hc]
  have hi'' := hs i hi (by omega) (by rwa [hi', he])
  have ht := (ha.2 (i+1) (by omega)).2.1
  rw [Nat.add_sub_cancel, hi', he] at ht
  rw [hi', he] at hi''
  exact ⟨i, hi, hiN, he, ht hk (by omega)⟩

/-- Distinct sources give distinct arrivals. -/
lemma arrivals (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i)
    (hw : T < w) (S : Finset ℕ)
    (hS : ∀ x ∈ S, x < w ∧ x ∣ w ∧ w ≤ count a n x * x) :
    #S ≤ count a (n+1) w := by
  apply card_le_card_of_surjOn (fun i => a (i-1))
  intro x hx
  obtain ⟨hlt, hd, hr⟩ := hS x (mem_coe.mp hx)
  obtain ⟨i, hi, hiN, he, he'⟩ := send ha hs hw hlt hd hr
  exact ⟨i+1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, he'⟩, by simpa⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)

/-- Step 2, induction: multiples of `B * (r+1)!` below both budgets are
visited `r+2` times by position `N+r+1`. -/
lemma multi (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i)
    {B : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hne : u ≠ v)
    (hBu : 2 * u ≤ B) (hBv : 2 * v ≤ B) (hTB : T < B) (du : u ∣ B) (dv : v ∣ B)
    (r : ℕ) : ∀ w, 0 < w → B * (r+1).factorial ∣ w →
      w ≤ u * count a N u → w ≤ v * count a N v → r + 2 ≤ count a (N+r+1) w := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro w hw hd hMu hMv
  have hBw : B ∣ w := (dvd_mul_right B _).trans hd
  have hBle : B ≤ w := Nat.le_of_dvd hw hBw
  have key : ∀ t, t < r → (t+2) ∣ w ∧ B ∣ w/(t+2) ∧ 0 < w/(t+2) ∧
      t + 2 ≤ count a (N+t+1) (w/(t+2)) := by
    intro t ht
    have dj : (t+2) * (B * (t+1).factorial) ∣ w := by
      have e : (t+2) * (B * (t+1).factorial) = B * (t+2).factorial := by
        rw [Nat.factorial_succ (t+1)]; ring
      rw [e]
      exact (Nat.mul_dvd_mul_left B (Nat.factorial_dvd_factorial (by omega))).trans hd
    have hj : (t+2) ∣ w := (dvd_mul_right _ _).trans dj
    have hjd : B * (t+1).factorial ∣ w/(t+2) := Nat.dvd_div_of_mul_dvd dj
    have hp : 0 < w/(t+2) := Nat.div_pos (Nat.le_of_dvd hw hj) (by omega)
    have hle : w/(t+2) ≤ w := Nat.div_le_self _ _
    exact ⟨hj, (dvd_mul_right B _).trans hjd, hp,
      ih t ht _ hp hjd (hle.trans hMu) (hle.trans hMv)⟩
  let g : ℕ → ℕ := fun t => w/(t+2)
  have hinj : Set.InjOn g ↑(range r) := by
    intro s hs' t ht' he
    have hs'' := key s (mem_range.mp (mem_coe.mp hs'))
    have ht'' := key t (mem_range.mp (mem_coe.mp ht'))
    have es := Nat.mul_div_cancel' hs''.1
    have et := Nat.mul_div_cancel' ht''.1
    change w/(s+2) = w/(t+2) at he
    rw [he] at es
    have := Nat.eq_of_mul_eq_mul_right ht''.2.2.1 (es.trans et.symm)
    omega
  have hbig : ∀ x ∈ (range r).image g, B ≤ x := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    have h := key t (mem_range.mp ht)
    exact Nat.le_of_dvd h.2.2.1 h.2.1
  have hcard : #(insert u (insert v ((range r).image g))) = r + 2 := by
    have hu' : u ∉ insert v ((range r).image g) := by
      intro h
      rcases mem_insert.mp h with h | h
      · exact hne h
      · have := hbig u h; omega
    have hv' : v ∉ (range r).image g := by
      intro h; have := hbig v h; omega
    rw [card_insert_of_notMem hu', card_insert_of_notMem hv',
      card_image_of_injOn hinj, card_range]
  rw [← hcard]
  apply arrivals ha hs (by omega : T < w)
  intro x hx
  rcases mem_insert.mp hx with h | hx
  · rw [h]
    refine ⟨by omega, du.trans hBw, ?_⟩
    calc w ≤ u * count a N u := hMu
      _ = count a N u * u := Nat.mul_comm _ _
      _ ≤ count a (N+r) u * u := Nat.mul_le_mul_right _ (count_mono (by omega))
  rcases mem_insert.mp hx with h | hx
  · rw [h]
    refine ⟨by omega, dv.trans hBw, ?_⟩
    calc w ≤ v * count a N v := hMv
      _ = count a N v * v := Nat.mul_comm _ _
      _ ≤ count a (N+r) v * v := Nat.mul_le_mul_right _ (count_mono (by omega))
  · obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    have h := key t (mem_range.mp ht)
    have htr := mem_range.mp ht
    refine ⟨Nat.div_lt_self hw (by omega), Nat.div_dvd_of_dvd h.1, ?_⟩
    calc w = (t+2) * (w/(t+2)) := (Nat.mul_div_cancel' h.1).symm
      _ ≤ count a (N+t+1) (w/(t+2)) * (w/(t+2)) := Nat.mul_le_mul_right _ h.2.2.2
      _ ≤ count a (N+r) (w/(t+2)) * (w/(t+2)) :=
          Nat.mul_le_mul_right _ (count_mono (by omega))

/-- Step 2 with an abstract spacing `B`. -/
theorem core (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i)
    {B : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hne : u ≠ v)
    (hBu : 2 * u ≤ B) (hBv : 2 * v ≤ B) (hTB : T < B) (du : u ∣ B) (dv : v ∣ B)
    (hk : 2 ≤ k) :
    k * min (u * count a N u) (v * count a N v) + 1 ≤
      N + k + k * (B * (k-1).factorial) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  rw [show r + 2 - 1 = r + 1 from rfl]
  have hMu := min_le_left (u * count a N u) (v * count a N v)
  have hMv := min_le_right (u * count a N u) (v * count a N v)
  generalize min (u * count a N u) (v * count a N v) = M at hMu hMv ⊢
  have hF := Nat.factorial_pos (r+1)
  obtain ⟨G, hGe⟩ : ∃ G, G = B * (r+1).factorial := ⟨_, rfl⟩
  have hBG : B ≤ G := by rw [hGe]; exact Nat.le_mul_of_pos_right B hF
  have hd0 : ∀ q, B * (r+1).factorial ∣ q * G := fun q => by
    rw [← hGe]; exact dvd_mul_left _ _
  rw [← hGe]
  have hG : 0 < G := by omega
  have hlt : M < M/G*G + G := Nat.lt_div_mul_add hG
  by_cases hp : 0 < M/G*G
  · have hle : M/G*G ≤ M := Nat.div_mul_le_self M G
    have hc := multi ha hs hu hv hne hBu hBv hTB du dv r _ hp (hd0 _)
      (hle.trans hMu) (hle.trans hMv)
    obtain ⟨i, hi, hiN, he, hec⟩ := rank (by omega : 1 ≤ r + 2) hc
    have hGle : G ≤ M/G*G := Nat.le_of_dvd hp (dvd_mul_left G _)
    have hmul : M/G*G ≤ (r+2) * (M/G*G) := Nat.le_mul_of_pos_left _ (by omega)
    have hprod := hs i hi (by rw [he, hec]; omega) (by rw [he, hec]; omega)
    rw [he, hec] at hprod
    have h3 := Nat.mul_le_mul_left (r+2) (show M + 1 ≤ M/G*G + G by omega)
    rw [Nat.mul_add, Nat.mul_add] at h3
    omega
  · have h3 := Nat.mul_le_mul_left (r+2) (show M + 1 ≤ G by omega)
    rw [Nat.mul_add] at h3
    omega

end A377027Collision

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)

/-- Codex's exact statement. -/
theorem a377027_pairwise_collision
    (a : ℕ → ℕ) (ha : IsA377027 a)
    (T N u v k : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hne : u ≠ v) (hk : 2 ≤ k)
    (safe : ∀ i : ℕ, 1 ≤ i → 2 ≤ count a i (a i) →
      T < count a i (a i) * a i → count a i (a i) * a i ≤ i) :
    k * min (u * count a N u) (v * count a N v) ≤
      N + k + k * ((T + 2) * Nat.lcm u v * Nat.factorial (k - 1)) := by
  have hLpos : 0 < Nat.lcm u v := Nat.lcm_pos (by omega) (by omega)
  have hLu : u ≤ Nat.lcm u v := Nat.le_of_dvd hLpos (Nat.dvd_lcm_left u v)
  have hLv : v ≤ Nat.lcm u v := Nat.le_of_dvd hLpos (Nat.dvd_lcm_right u v)
  have h1 : (T + 2) * 1 ≤ (T + 2) * Nat.lcm u v := Nat.mul_le_mul_left _ hLpos
  have h2 : 2 * Nat.lcm u v ≤ (T + 2) * Nat.lcm u v := Nat.mul_le_mul_right _ (by omega)
  have := A377027Collision.core (N := N) ha safe (B := (T + 2) * Nat.lcm u v) hu hv hne
    (by omega) (by omega) (by omega)
    ((Nat.dvd_lcm_left u v).trans (dvd_mul_left _ _))
    ((Nat.dvd_lcm_right u v).trans (dvd_mul_left _ _)) hk
  omega


namespace A377027Smooth

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)

lemma card_multiples (N x : ℕ) : #{n ∈ Icc 1 N | x ∣ n} = N / x := by
  have h : Icc 1 N = Ioc 0 N := by
    ext a
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [h]
  exact Nat.Ioc_filter_dvd_card_eq_div N x

open Classical in
theorem bad_count (K m0 N : ℕ) (hm0 : 1 ≤ m0) :
    m0 * #{n ∈ Icc 1 N | ¬ (∀ p, p.Prime → p < K → ∀ j, p ^ j ∣ n → p ^ j ≤ m0)} ≤ K * N := by
  set S := {n ∈ Icc 1 N | ¬ (∀ p, p.Prime → p < K → ∀ j, p ^ j ∣ n → p ^ j ≤ m0)} with hS
  set F := (range K).filter Nat.Prime with hF
  have hsub : S ⊆ F.biUnion (fun p => {n ∈ Icc 1 N | p ^ (Nat.log p m0 + 1) ∣ n}) := by
    intro n hn
    rw [hS, mem_filter] at hn
    obtain ⟨hnI, hneg⟩ := hn
    by_contra hcon
    apply hneg
    intro p hp hpK j hj
    by_contra hgt
    apply hcon
    have hjge : Nat.log p m0 + 1 ≤ j := by
      by_contra hlt
      have hjle : j ≤ Nat.log p m0 := by omega
      have h1 : p ^ j ≤ p ^ Nat.log p m0 := Nat.pow_le_pow_right hp.pos hjle
      have h2 : p ^ Nat.log p m0 ≤ m0 := Nat.pow_log_le_self p (by omega)
      exact hgt (h1.trans h2)
    refine mem_biUnion.mpr ⟨p, ?_, ?_⟩
    · rw [hF, mem_filter, mem_range]
      exact ⟨hpK, hp⟩
    · exact mem_filter.mpr ⟨hnI, (pow_dvd_pow p hjge).trans hj⟩
  have h1 : #S ≤ #F * (N / m0) := by
    calc #S ≤ #(F.biUnion (fun p => {n ∈ Icc 1 N | p ^ (Nat.log p m0 + 1) ∣ n})) :=
          card_le_card hsub
      _ ≤ ∑ p ∈ F, #{n ∈ Icc 1 N | p ^ (Nat.log p m0 + 1) ∣ n} := card_biUnion_le
      _ = ∑ p ∈ F, N / p ^ (Nat.log p m0 + 1) := by simp only [card_multiples]
      _ ≤ ∑ _p ∈ F, N / m0 := by
          apply sum_le_sum
          intro p hp
          rw [hF, mem_filter] at hp
          have hlt : m0 < p ^ (Nat.log p m0 + 1) := Nat.lt_pow_succ_log_self hp.2.one_lt m0
          exact Nat.div_le_div_left hlt.le (by omega)
      _ = #F * (N / m0) := by rw [sum_const, smul_eq_mul]
  have h2 : #F ≤ K := by
    have := card_filter_le (range K) Nat.Prime
    rw [card_range] at this
    exact this
  calc m0 * #S ≤ m0 * (K * (N / m0)) :=
        Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_right _ h2))
    _ = K * (m0 * (N / m0)) := by ring
    _ ≤ K * N := Nat.mul_le_mul_left _ (Nat.mul_div_le N m0)

theorem smooth_dvd_le (K m0 d n : ℕ) (hm0 : 1 ≤ m0) (hn : 1 ≤ n) (hd : d ∣ n)
    (hs : ∀ p, p.Prime → p ∣ d → p < K)
    (hg : ∀ p, p.Prime → p < K → ∀ j, p ^ j ∣ n → p ^ j ≤ m0) : d ≤ m0 ^ K := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hd
    omega
  have hsub : d.primeFactors ⊆ range K := by
    intro p hp
    exact mem_range.mpr
      (hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  have hprod : d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
    rw [← Nat.support_factorization]
    exact (Nat.prod_factorization_pow_eq_self hd0).symm
  have hcard : #d.primeFactors ≤ K := by
    have := card_le_card hsub
    rwa [card_range] at this
  calc d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := hprod
    _ ≤ m0 ^ #d.primeFactors := by
        apply Finset.prod_le_pow_card
        intro p hp
        exact hg p (Nat.prime_of_mem_primeFactors hp)
          (hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)) _
          ((Nat.ordProj_dvd d p).trans hd)
    _ ≤ m0 ^ K := Nat.pow_le_pow_right hm0 hcard

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)

theorem disjoint_multiples (E : Finset ℕ) (z : ℕ → ℕ) (Q : ℕ)
    (_hz : ∀ x ∈ E, 1 ≤ z x)
    (hdis : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∀ m, 1 ≤ m → m ≤ Q → z x ∣ m → ¬ z y ∣ m) :
    ∑ x ∈ E, Q / z x ≤ Q := by
  have hdisj : ∀ x ∈ E, ∀ y ∈ E, x ≠ y →
      Disjoint {n ∈ Icc 1 Q | z x ∣ n} {n ∈ Icc 1 Q | z y ∣ n} := by
    intro x hx y hy hxy
    rw [Finset.disjoint_left]
    intro m hm hm'
    simp only [mem_filter, mem_Icc] at hm hm'
    exact hdis x hx y hy hxy m hm.1.1 hm.1.2 hm.2 hm'.2
  calc ∑ x ∈ E, Q / z x = ∑ x ∈ E, #{n ∈ Icc 1 Q | z x ∣ n} := by
        simp only [card_multiples]
    _ = #(E.biUnion fun x => {n ∈ Icc 1 Q | z x ∣ n}) :=
        (card_biUnion (fun x hx y hy hxy => hdisj x hx y hy hxy)).symm
    _ ≤ #(Icc 1 Q) := by
        apply card_le_card
        intro m hm
        obtain ⟨x, _, h⟩ := mem_biUnion.mp hm
        exact (mem_filter.mp h).1
    _ = Q := by simp

end A377027Smooth

namespace A377027Anc

variable {a : ℕ → ℕ} {i : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)

theorem rules (ha : IsA377027 a) (hi : 1 ≤ i) :
    (count a i (a i) = 1 → a (i+1) = a (a i)) ∧
    (2 ≤ count a i (a i) → count a i (a i) * a i ≤ i →
      a (i+1) = count a i (a i) * a i) ∧
    (2 ≤ count a i (a i) → i < count a i (a i) * a i → a (i+1) = 1) := by
  simpa only [Nat.add_sub_cancel, Nat.lt_succ_iff, Nat.succ_le_iff] using
    ha.2 (i+1) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)

theorem count_eq_of_none {x n v : ℕ} (hx : x ≤ n)
    (h : ∀ z, x < z → z ≤ n → a z ≠ v) : count a n v = count a x v := by
  unfold count
  congr 1
  ext z
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, e⟩
    refine ⟨⟨h1, ?_⟩, e⟩
    by_contra hz
    exact h z (by omega) h2 e
  · rintro ⟨⟨h1, h2⟩, e⟩
    exact ⟨⟨h1, by omega⟩, e⟩

/-! ## Component 3D lemmas -/

theorem safe_of_no_ones (ha : IsA377027 a) (B1 : ℕ) (h : ∀ n, B1 < n → a n ≠ 1) :
    (∀ i, 1 ≤ i → 2 ≤ count a i (a i) → B1 * B1 < count a i (a i) * a i → count a i (a i) * a i ≤ i) ∧
    (∀ i, B1 < i → 2 ≤ count a i (a i) → count a i (a i) * a i ≤ i) := by
  have key : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → i < count a i (a i) * a i → i + 1 ≤ B1 := by
    intro i hi h2 hlt
    by_contra hc
    exact h (i+1) (by omega) ((rules ha hi).2.2 h2 hlt)
  refine ⟨?_, ?_⟩
  · intro i hi h2 hB
    by_contra hc
    have hk := key i hi h2 (by omega)
    have h1 := count_le a i (a i)
    have h3 := (term_bounds ha i hi).2.1
    have h4 : count a i (a i) * a i ≤ i * i := Nat.mul_le_mul h1 h3
    have h5 : i * i ≤ B1 * B1 := Nat.mul_le_mul (by omega) (by omega)
    omega
  · intro i hi h2
    by_contra hc
    have hk := key i (by omega) h2 (by omega)
    omega

theorem ancestry (ha : IsA377027 a) (K N : ℕ) (_hK : 2 ≤ K) :
    ∀ n, 1 ≤ n → n ≤ N →
      (∀ p, p.Prime → p ∣ a n → p < K) ∨
      ∃ d k x, a n = d * (k * x) ∧ (∀ p, p.Prime → p ∣ d → p < K) ∧ K ≤ k ∧
        k ≤ count a N x ∧ 1 ≤ x ∧ 1 ≤ d := by
  have one_ok : ∀ p : ℕ, p.Prime → p ∣ 1 → p < K := by
    intro p hp hd
    have := hp.two_le
    have := Nat.le_of_dvd one_pos hd
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn hnN
  by_cases h1 : n = 1
  · left
    rw [h1, ha.1]
    exact one_ok
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  have hi : 1 ≤ i := by omega
  have hr := rules ha hi
  obtain ⟨hp, hl, _⟩ := term_bounds ha i hi
  have hk := count_pos (a := a) hi
  by_cases k1 : count a i (a i) = 1
  · rw [hr.1 k1]
    exact ih (a i) (by omega) hp (by omega)
  by_cases kp : count a i (a i) * a i ≤ i
  · rw [hr.2.1 (by omega) kp]
    have hkN : count a i (a i) ≤ count a N (a i) := count_mono (by omega)
    by_cases hKk : K ≤ count a i (a i)
    · right
      exact ⟨1, count a i (a i), a i, (Nat.one_mul _).symm, one_ok, hKk, hkN, hp, le_rfl⟩
    · have hsmall : ∀ p : ℕ, p.Prime → p ∣ count a i (a i) → p < K := by
        intro p _ hd
        have := Nat.le_of_dvd hk hd
        omega
      rcases ih i (by omega) hi (by omega) with hx | ⟨d, k, x, e, hd, hKk', hkc, hx1, hd1⟩
      · left
        intro p hpp hdv
        rcases (Nat.Prime.dvd_mul hpp).mp hdv with h | h
        · exact hsmall p hpp h
        · exact hx p hpp h
      · right
        refine ⟨count a i (a i) * d, k, x, ?_, ?_, hKk', hkc, hx1, Nat.mul_pos hk hd1⟩
        · rw [Nat.mul_assoc, ← e]
        · intro p hpp hdv
          rcases (Nat.Prime.dvd_mul hpp).mp hdv with h | h
          · exact hsmall p hpp h
          · exact hd p hpp h
  · left
    rw [hr.2.2 (by omega) (by omega)]
    exact one_ok

theorem uniform_lifetime (b : ℕ) (hfin : ∀ m, 1 ≤ m → m ≤ b → ∃ B, ∀ n, B < n → a n ≠ m) :
    ∃ Bm, 1 ≤ Bm ∧ ∀ d, 1 ≤ d → d ≤ b → ∀ N, count a N d ≤ Bm := by
  have key : ∃ B, ∀ d, 1 ≤ d → d ≤ b → ∀ n, B < n → a n ≠ d := by
    induction b with
    | zero => exact ⟨0, fun d h1 h2 => by exfalso; omega⟩
    | succ b ih =>
      obtain ⟨B, hB⟩ := ih (fun m hm hu => hfin m hm (by omega))
      obtain ⟨B', hB'⟩ := hfin (b+1) (by omega) (by omega)
      refine ⟨max B B', fun d h1 h2 n hn => ?_⟩
      have m1 := le_max_left B B'
      have m2 := le_max_right B B'
      by_cases hd : d ≤ b
      · exact hB d h1 hd n (by omega)
      · have hdb : d = b + 1 := by omega
        rw [hdb]
        exact hB' n (by omega)
  obtain ⟨B, hB⟩ := key
  refine ⟨B + 1, by omega, fun d h1 h2 N => ?_⟩
  by_cases hN : B ≤ N
  · rw [count_eq_of_none hN (fun z hz _ => hB d h1 h2 z hz)]
    have := count_le a B d
    omega
  · have := count_le a N d
    omega

theorem bounded_divisor (ha : IsA377027 a) (b Bm : ℕ) (hb : 1 ≤ b)
    (hBm : ∀ d, 1 ≤ d → d ≤ b → ∀ N, count a N d ≤ Bm) :
    ∀ n, 1 ≤ n → b < a n → ∃ s, b < s ∧ s ≤ b * Bm ∧ s ∣ a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn hbn
  by_cases h1 : n = 1
  · rw [h1, ha.1] at hbn
    omega
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  have hi : 1 ≤ i := by omega
  have hr := rules ha hi
  obtain ⟨hp, hl, _⟩ := term_bounds ha i hi
  have hk := count_pos (a := a) hi
  by_cases k1 : count a i (a i) = 1
  · rw [hr.1 k1] at hbn ⊢
    exact ih (a i) (by omega) hp hbn
  by_cases kp : count a i (a i) * a i ≤ i
  · have e := hr.2.1 (by omega) kp
    rw [e] at hbn ⊢
    by_cases hx : b < a i
    · obtain ⟨s, s1, s2, s3⟩ := ih i (by omega) hi hx
      exact ⟨s, s1, s2, Dvd.dvd.mul_left s3 _⟩
    · refine ⟨_, hbn, ?_, dvd_rfl⟩
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) (hBm (a i) hp (by omega) i)
  · rw [hr.2.2 (by omega) (by omega)] at hbn
    omega

end A377027Anc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)

theorem div_scale (Q' Q R z : ℕ) (hz : 1 ≤ z) (h : Q' < R * (Q + 1)) :
    Q' / z ≤ R * (Q / z) + R := by
  have h1 : Q < z * (Q / z + 1) := Nat.lt_mul_div_succ Q (by omega)
  have h2 : R * (Q + 1) ≤ R * (z * (Q / z + 1)) := Nat.mul_le_mul_left R (by omega)
  have h3 : R * (z * (Q / z + 1)) = (R * (Q / z) + R) * z := by ring
  have h4 : (R * (Q / z) + R) * z < (R * (Q / z) + R + 1) * z :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h5 : Q' / z < R * (Q / z) + R + 1 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < z)).mpr (by omega)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)

-- Packing argument adapted from the C3D paper proof by Codex and the Lean formalization
-- by Claude, submitted by @lindsaya.

theorem pack {a : ℕ → ℕ} (ha : IsA377027 a)
    (hf : ∀ m, 1 ≤ m → m ≤ 2 → ∃ B, ∀ n, B < n → a n ≠ m)
    (K A : ℕ) (hK : 2 ≤ K) (hA : 1 ≤ A) :
    ∃ B C L : ℕ, 1 ≤ L ∧ ∀ N : ℕ, B ≤ N →
      ∃ E : Finset ℕ,
        (∀ x ∈ E, 1 ≤ x) ∧
        (∀ x ∈ (Icc 1 N).image a, K ≤ count a N x → N < L * (x * count a N x) → x ∈ E) ∧
        L ≥ A ∧
        A * (((Icc 1 N).image a).filter fun y => ¬ ∃ x ∈ E, x ∣ y).card ≤ N ∧
        3 * (∑ x ∈ E, N / x) ≤ N + C * (((Icc 1 N).image a).filter fun x => K ≤ count a N x).card := by
  classical
  obtain ⟨B1, hB1⟩ := hf 1 le_rfl (by omega)
  obtain ⟨safeC, _⟩ := A377027Anc.safe_of_no_ones ha B1 hB1
  obtain ⟨Bm, hBm1, hBm⟩ := A377027Anc.uniform_lifetime 2 hf
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * A := ⟨_, rfl⟩
  have hDpos : 0 < D := by omega
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = D * K := ⟨_, rfl⟩
  have hm0pos : 1 ≤ m0 := by
    rw [hm0]
    exact Nat.mul_pos hDpos (by omega)
  obtain ⟨M, hM⟩ : ∃ M, M = m0 ^ K := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.one_le_pow _ _ hm0pos
  obtain ⟨L, hL⟩ : ∃ L, L = D * M := ⟨_, rfl⟩
  have hAL : A ≤ L := by
    rw [hL]
    exact (show A ≤ D by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * L := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = B1 * B1 := ⟨_, rfl⟩
  obtain ⟨F0, hF0⟩ : ∃ F0, F0 = k * ((T + 2) * (k - 1).factorial) := ⟨_, rfl⟩
  have hF0pos : 0 < F0 := by
    rw [hF0]
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.factorial_pos _))
  obtain ⟨H, hH⟩ : ∃ H, H = 2 * Bm := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * F0 * (H * H) := ⟨_, rfl⟩
  have hRpos : 0 < R := by
    rw [hR]
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  refine ⟨L + L * H + 2 * k, 3 * R, L, by omega, ?_⟩
  intro N hN
  have himg : ∀ y ∈ (Icc 1 N).image a, ∃ n, 1 ≤ n ∧ n ≤ N ∧ a n = y ∧ 1 ≤ y ∧ y ≤ N := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
    have := term_bounds ha n hn1
    exact ⟨n, hn1, hn2, rfl, by omega, by omega⟩
  obtain ⟨BadS, hBadS, hBadmem⟩ : ∃ S : Finset ℕ, m0 * #S ≤ K * N ∧
      ∀ n, n ∈ Icc 1 N → ¬ (∀ p, p.Prime → p < K → ∀ j, p ^ j ∣ n → p ^ j ≤ m0) → n ∈ S :=
    ⟨_, A377027Smooth.bad_count K m0 N hm0pos, fun n hn hg => mem_filter.mpr ⟨hn, hg⟩⟩
  have hbad : D * #BadS ≤ N := by
    have h1 : K * (D * #BadS) ≤ K * N := by
      have : K * (D * #BadS) = m0 * #BadS := by rw [hm0]; ring
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  obtain ⟨G, hG⟩ : ∃ G, G = ((Icc 1 N).image a).filter (fun y =>
      (∀ p, p.Prime → p < K → ∀ j, p ^ j ∣ y → p ^ j ≤ m0) ∧ N < D * y) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ((Icc 1 N).image a).filter (fun x =>
      K ≤ count a N x ∧ N < L * (x * count a N x)) := ⟨_, rfl⟩
  have hcov : ∀ y ∈ G, ∃ x ∈ E, x ∣ y := by
    intro y hy
    rw [hG] at hy
    obtain ⟨hyi, hg, hl⟩ := mem_filter.mp hy
    obtain ⟨n, hn1, hn2, rfl, hy1, hy2⟩ := himg y hyi
    rcases A377027Anc.ancestry ha K N hK n hn1 hn2 with hs | ⟨d, k', x, e, hd, hKk, hkc, hx1, hd1⟩
    · have hsmall : a n ≤ M := by
        rw [hM]
        exact A377027Smooth.smooth_dvd_le K m0 (a n) (a n) hm0pos hy1 dvd_rfl hs hg
      have hle : D * a n ≤ L := by
        rw [hL]
        exact Nat.mul_le_mul_left D hsmall
      omega
    · have hdd : d ∣ a n := ⟨k' * x, e⟩
      have hdM : d ≤ M := by
        rw [hM]; exact A377027Smooth.smooth_dvd_le K m0 d (a n) hm0pos hy1 hdd hd hg
      refine ⟨x, ?_, ⟨d * k', by rw [e]; ring⟩⟩
      rw [hE]
      refine mem_filter.mpr ⟨?_, by omega, ?_⟩
      · have hpos : 0 < count a N x := by omega
        obtain ⟨i, hi⟩ := card_pos.mp hpos
        obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
        exact mem_image.mpr ⟨i, hi1, hi2⟩
      · have h1 : k' * x ≤ x * count a N x := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left x hkc
        have h2 : d * (k' * x) ≤ M * (x * count a N x) := Nat.mul_le_mul hdM h1
        refine hl.trans_le ?_
        rw [e, hL, Nat.mul_assoc]
        exact Nat.mul_le_mul_left D h2
  have huncov : A * #{y ∈ (Icc 1 N).image a | ¬ ∃ x ∈ E, x ∣ y} ≤ N := by
    let U := ((Icc 1 N).image a).filter (fun y => ¬ ∃ x ∈ E, x ∣ y)
    change A * #U ≤ N
    have hsub : U ⊆ BadS ∪ Icc 1 (N / D) := by
      intro y hy
      obtain ⟨hyi, hyu⟩ := mem_filter.mp hy
      obtain ⟨n, hn1, hn2, _, hy1, hy2⟩ := himg y hyi
      by_cases hg : ∀ p, p.Prime → p < K → ∀ j, p ^ j ∣ y → p ^ j ≤ m0
      · apply mem_union_right
        refine mem_Icc.mpr ⟨hy1, (Nat.le_div_iff_mul_le hDpos).2 ?_⟩
        rw [Nat.mul_comm]
        apply Nat.le_of_not_gt
        intro hl
        apply hyu
        apply hcov y
        rw [hG]
        exact mem_filter.mpr ⟨hyi, hg, hl⟩
      · exact mem_union_left _ (hBadmem y (mem_Icc.mpr ⟨hy1, hy2⟩) hg)
    have hcard : #U ≤ #BadS + N / D := by
      calc
        #U ≤ #(BadS ∪ Icc 1 (N / D)) := card_le_card hsub
        _ ≤ #BadS + #(Icc 1 (N / D)) := card_union_le _ _
        _ = #BadS + N / D := by simp
    have hcard' : D * #U ≤ D * #BadS + D * (N / D) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left D hcard
    have hscale : D * #U = 4 * (A * #U) := by rw [hD]; ring
    have hsmall : D * (N / D) ≤ N := Nat.mul_div_le _ _
    omega
  have hs : ∀ x ∈ E, ∃ s, 2 < s ∧ s ≤ H ∧ s ∣ x ∧ 1 ≤ x := by
    intro x hx
    rw [hE] at hx
    obtain ⟨hxi, hxK, hxl⟩ := mem_filter.mp hx
    obtain ⟨n, hn1, hn2, rfl, hx1, hx2⟩ := himg x hxi
    have hb : 2 < a n := by
      by_contra hcon
      have h1 := hBm (a n) hx1 (by omega) N
      have h2 : a n * count a N (a n) ≤ 2 * Bm := Nat.mul_le_mul (by omega) h1
      have h3 : L * (a n * count a N (a n)) ≤ L * H :=
        Nat.mul_le_mul_left L (by omega)
      omega
    obtain ⟨s, hs1, hs2, hs3⟩ := A377027Anc.bounded_divisor ha 2 Bm (by norm_num) hBm n hn1 hb
    exact ⟨s, hs1, by omega, hs3, hx1⟩
  choose! s hs using hs
  have hxz : ∀ x ∈ E, s x * (x / s x) = x := fun x hx => Nat.mul_div_cancel' (hs x hx).2.2.1
  have hz : ∀ x ∈ E, 1 ≤ x / s x := by
    intro x hx
    have h1 := hxz x hx
    have h2 := (hs x hx).2.2.2
    by_contra hcon
    have : x / s x = 0 := Nat.lt_one_iff.mp (not_le.mp hcon)
    rw [this] at h1
    omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = N / 3 / R := ⟨_, rfl⟩
  have hRQ : R * Q ≤ N / 3 := by
    rw [hQ, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  -- pairwise disjointness from the collision bound
  have hdis : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∀ m, 1 ≤ m → m ≤ Q →
      x / s x ∣ m → ¬ y / s y ∣ m := by
    intro x hx y hy hne m hm1 hmQ hdx hdy
    have hx' := hx
    have hy' := hy
    rw [hE] at hx' hy'
    obtain ⟨-, -, hxl⟩ := mem_filter.mp hx'
    obtain ⟨-, -, hyl⟩ := mem_filter.mp hy'
    obtain ⟨hsx1, hsx2, hsx3, hx1⟩ := hs x hx
    obtain ⟨hsy1, hsy2, hsy3, hy1⟩ := hs y hy
    have hcol := a377027_pairwise_collision a ha T N x y k hx1 hy1 hne (by omega)
      (by rw [hT]; exact safeC)
    have hmin : N + 1 ≤ L * min (x * count a N x) (y * count a N y) := by
      rcases le_total (x * count a N x) (y * count a N y) with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega
    have hkmin : k * min (x * count a N x) (y * count a N y) =
        2 * (L * min (x * count a N x) (y * count a N y)) := by rw [hk]; ring
    have hrw : k * ((T + 2) * Nat.lcm x y * (k - 1).factorial) = F0 * Nat.lcm x y := by
      rw [hF0]; ring
    rw [hkmin, hrw] at hcol
    have hlow : N < 2 * F0 * Nat.lcm x y := by
      have : 2 * F0 * Nat.lcm x y = 2 * (F0 * Nat.lcm x y) := by ring
      omega
    -- lcm divides s x * s y * m
    have hxd : x ∣ s x * s y * m := by
      obtain ⟨t, ht⟩ := hdx
      refine ⟨s y * t, ?_⟩
      have := hxz x hx
      calc s x * s y * m = s x * s y * (x / s x * t) := by rw [ht]
        _ = (s x * (x / s x)) * (s y * t) := by ring
        _ = x * (s y * t) := by rw [this]
    have hyd : y ∣ s x * s y * m := by
      obtain ⟨t, ht⟩ := hdy
      refine ⟨s x * t, ?_⟩
      have := hxz y hy
      calc s x * s y * m = s x * s y * (y / s y * t) := by rw [ht]
        _ = (s y * (y / s y)) * (s x * t) := by ring
        _ = y * (s x * t) := by rw [this]
    have hpos : 0 < s x * s y * m :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hle : Nat.lcm x y ≤ s x * s y * m := Nat.le_of_dvd hpos (Nat.lcm_dvd hxd hyd)
    have hle2 : s x * s y * m ≤ H * H * Q :=
      Nat.mul_le_mul (Nat.mul_le_mul hsx2 hsy2) hmQ
    have hle3 : 2 * F0 * Nat.lcm x y ≤ 2 * F0 * (H * H * Q) :=
      Nat.mul_le_mul_left _ (hle.trans hle2)
    have hle4 : 2 * F0 * (H * H * Q) = R * Q := by rw [hR]; ring
    have : N / 3 ≤ N := Nat.div_le_self _ _
    omega
  have hdisj := A377027Smooth.disjoint_multiples E (fun x => x / s x) Q hz hdis
  -- compare the two sums
  have hterm : ∀ x ∈ E, N / x ≤ R * (Q / (x / s x)) + R := by
    intro x hx
    obtain ⟨hsx1, hsx2, hsx3, hx1⟩ := hs x hx
    have hzx := hz x hx
    have h1 : 3 * (x / s x) ≤ x := by
      have h := hxz x hx
      have : 3 * (x / s x) ≤ s x * (x / s x) := Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : N / x ≤ N / (3 * (x / s x)) := Nat.div_le_div_left h1 (by omega)
    have h3 : N / 3 / (x / s x) = N / (3 * (x / s x)) := Nat.div_div_eq_div_mul _ _ _
    have h4 : N / 3 < R * (Q + 1) := by
      rw [hQ]; exact Nat.lt_mul_div_succ _ hRpos
    have h5 := div_scale (N / 3) Q R (x / s x) hzx h4
    omega
  have hsum : ∑ x ∈ E, N / x ≤ R * (∑ x ∈ E, Q / (x / s x)) + #E * R := by
    calc ∑ x ∈ E, N / x ≤ ∑ x ∈ E, (R * (Q / (x / s x)) + R) := sum_le_sum hterm
      _ = R * (∑ x ∈ E, Q / (x / s x)) + #E * R := by
        rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
  have hsum2 : R * (∑ x ∈ E, Q / (x / s x)) ≤ R * Q := Nat.mul_le_mul_left R hdisj
  have hEle : #E ≤ #{x ∈ (Icc 1 N).image a | K ≤ count a N x} := by
    apply card_le_card
    intro x hx
    rw [hE] at hx
    obtain ⟨h1, h2, -⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h1, h2⟩
  refine ⟨E, ?_, ?_, hAL, huncov, ?_⟩
  · exact fun x hx => (hs x hx).2.2.2
  · intro x hxi hxK hxl
    rw [hE]
    exact mem_filter.mpr ⟨hxi, hxK, hxl⟩
  · have hle : ∑ x ∈ E, N / x ≤ N / 3 + #E * R := by omega
    have hfrequent := Nat.mul_le_mul_left (3 * R) hEle
    have hdiv : 3 * (N / 3) ≤ N := Nat.mul_div_le _ _
    have hscaled := Nat.mul_le_mul_left 3 hle
    rw [Nat.mul_add] at hscaled
    rw [show 3 * (#E * R) = 3 * R * #E by ring] at hscaled
    omega

end AXPack

namespace AXEnergy
open Finset OMA.S_oeis_a377027
open scoped Classical
-- Parent reduction and count/term lemmas by @vick33.
open OMA.R_oeis_a377027_R1 (count_le count_mono count_pos count_succ count_reaches term_bounds)

variable {a : ℕ → ℕ} {i j k v N : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)
-- Occurrence-rank helpers derive from the merged R2 and R1.H1.R1 reductions; see @czm111111, @vick33.

theorem rk_step (a : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    count a i (a i) = count a (i-1) (a i) + 1 := by
  have h := count_succ a (i-1) (a i)
  rw [Nat.sub_add_cancel hi, if_pos rfl] at h
  exact h

theorem rk_lt (hi : 1 ≤ i) (hij : i < j) (e : a i = a j) :
    count a i (a i) < count a j (a j) := by
  rw [rk_step a (by omega : 1 ≤ j), e]
  exact Nat.lt_succ_of_le (count_mono (by omega))

/-- A source and its occurrence rank determine the time uniquely. -/
theorem rk_unique (hi : 1 ≤ i) (hj : 1 ≤ j) (e : a i = a j)
    (r : count a i (a i) = count a j (a j)) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((rk_lt hi h e).ne r)
  · exact h
  · exact False.elim ((rk_lt hj h e.symm).ne r.symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)

theorem rk_bounded (hk : 1 ≤ k) (h : k ≤ count a N v) :
    ∃ i ∈ Icc 1 N, a i = v ∧ count a i (a i) = k := by
  obtain ⟨i, ⟨hi, hiv⟩, r⟩ := count_reaches hk ⟨N, h⟩
  have e : a i = v := hiv
  have hi' : 1 ≤ i := hi
  have lt : i ≤ N := by
    by_contra! hn
    have h' := count_mono (a := a) (v := v) (show N ≤ i-1 by omega)
    have q := rk_step a hi'
    rw [e] at q
    omega
  exact ⟨i, mem_Icc.mpr ⟨hi', lt⟩, e, by rw [e, r]⟩

theorem rules (ha : IsA377027 a) (hi : 1 ≤ i) :
    (count a i (a i) = 1 → a (i+1) = a (a i)) ∧
    (2 ≤ count a i (a i) → count a i (a i) * a i ≤ i →
      a (i+1) = count a i (a i) * a i) ∧
    (2 ≤ count a i (a i) → i < count a i (a i) * a i → a (i+1) = 1) := by
  simpa only [Nat.add_sub_cancel, Nat.lt_succ_iff, Nat.succ_le_iff] using
    ha.2 (i+1) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)

theorem seen_succ (a : ℕ → ℕ) (N : ℕ) : ((Icc 1 (N+1)).image a) = insert (a (N+1)) (((Icc 1 N).image a)) := by

  have hI : Icc 1 (N+1) = insert (N+1) (Icc 1 N) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  rw [hI, image_insert]

theorem mem_seen_iff (a : ℕ → ℕ) (N v : ℕ) : v ∈ ((Icc 1 N).image a) ↔ 0 < count a N v := by
  unfold count
  rw [card_pos]
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := mem_image.mp h
    exact ⟨i, mem_filter.mpr ⟨hi, e⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨h1, h2⟩ := mem_filter.mp hi
    exact mem_image.mpr ⟨i, h1, h2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)
-- Two-prime valuation argument by Claude, following Codex.

theorem g_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : (padicValNat 2 (x*y) + padicValNat 3 (x*y)) = (padicValNat 2 x + padicValNat 3 x) + (padicValNat 2 y + padicValNat 3 y) := by
  rw [padicValNat.mul hx hy, padicValNat.mul hx hy]
  omega

theorem g_one : (padicValNat 2 1 + padicValNat 3 1) = 0 := by simp

theorem e_le (k : ℕ) (hk : k ≠ 0) :
    (if 2 ∣ k then 1 else 0) + (if 4 ∣ k then 1 else 0) +
      (if 3 ∣ k then 1 else 0) ≤ (padicValNat 2 k + padicValNat 3 k) := by
  have a1 : 2 ∣ k → 1 ≤ padicValNat 2 k := fun h =>
    (padicValNat_dvd_iff_le hk).mp (by rw [pow_one]; exact h)
  have a2 : 4 ∣ k → 2 ≤ padicValNat 2 k := fun h =>
    (padicValNat_dvd_iff_le hk).mp (by
      rw [show (2:ℕ)^2 = 4 by norm_num]; exact h)
  have a3 : 3 ∣ k → 1 ≤ padicValNat 3 k := fun h =>
    (padicValNat_dvd_iff_le hk).mp (by rw [pow_one]; exact h)
  split_ifs <;> omega

theorem floors_le (c : ℕ) : c/2 + c/4 + c/3 ≤ ∑ k ∈ Icc 1 c, (padicValNat 2 k + padicValNat 3 k) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ c + 1)]
    have h := e_le (c+1) (by omega)
    simp only [Nat.succ_div]
    omega

/-- Amortised gain: the ranks `1..c` of one label carry weight at least `c - 1`. -/
theorem amort (c : ℕ) : c ≤ 1 + ∑ k ∈ Icc 1 c, (padicValNat 2 k + padicValNat 3 k) := by
  have := floors_le c
  omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)

theorem rank_image (a : ℕ → ℕ) (N x : ℕ) :
    ((Icc 1 N).filter (fun i => a i = x)).image (fun i => count a i (a i)) =
      Icc 1 (count a N x) := by
  ext k
  simp only [mem_image, mem_filter, mem_Icc]
  constructor
  · rintro ⟨i, ⟨⟨h1, h2⟩, e⟩, rfl⟩
    refine ⟨count_pos h1, ?_⟩
    rw [e]
    exact count_mono h2
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi, e, r⟩ := rk_bounded h1 h2
    exact ⟨i, ⟨mem_Icc.mp hi, e⟩, r⟩

theorem label_sum (a : ℕ → ℕ) (N x : ℕ) :
    ∑ i ∈ (Icc 1 N).filter (fun i => a i = x), (padicValNat 2 (count a i (a i)) + padicValNat 3 (count a i (a i))) =
      ∑ k ∈ Icc 1 (count a N x), (padicValNat 2 k + padicValNat 3 k) := by
  rw [← rank_image a N x, sum_image]
  intro i hi j hj h
  obtain ⟨hi1, hie⟩ := mem_filter.mp (mem_coe.mp hi)
  obtain ⟨hj1, hje⟩ := mem_filter.mp (mem_coe.mp hj)
  exact rk_unique (mem_Icc.mp hi1).1 (mem_Icc.mp hj1).1 (hie.trans hje.symm) h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)

theorem sum_val_factorial (p : ℕ) [Fact p.Prime] (M : ℕ) :
    ∑ y ∈ Icc 1 M, padicValNat p y = padicValNat p M.factorial := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero M)]
    omega

theorem sum_val_le (p : ℕ) [Fact p.Prime] (M : ℕ) :
    (p - 1) * ∑ y ∈ Icc 1 M, padicValNat p y ≤ M := by
  rw [sum_val_factorial, sub_one_mul_padicValNat_factorial]
  omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)

theorem weight_le_log {x : ℕ} (hx : x ≠ 0) :
    padicValNat 2 x + padicValNat 3 x ≤ Nat.log 2 x := by
  have hd : 2 ^ padicValNat 2 x * 3 ^ padicValNat 3 x ∣ x :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.Coprime.pow _ _ (by norm_num)) pow_padicValNat_dvd pow_padicValNat_dvd
  have h1 : 2 ^ padicValNat 2 x * 2 ^ padicValNat 3 x ≤ x :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _))
      (Nat.le_of_dvd (by omega) hd)
  rw [← pow_add] at h1
  exact Nat.le_log_of_pow_le (by norm_num) h1


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)

lemma card_multiples (N x : ℕ) : #{n ∈ Icc 1 N | x ∣ n} = N / x := by
  have h : Icc 1 N = Ioc 0 N := by
    ext a
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [h]
  exact Nat.Ioc_filter_dvd_card_eq_div N x


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)

lemma pow_aux (m : ℕ) : 2000 * m + 1 ≤ 2 ^ m + 40000 := by
  rcases Nat.lt_or_ge m 20 with h | h
  · have : 0 ≤ 2 ^ m := Nat.zero_le _
    linarith
  · have key : ∀ k, 20 ≤ k → 2000 * k + 1 ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        rw [pow_succ]
        linarith
    linarith [key m h]

theorem log_small (N : ℕ) : 2000 * Nat.log 2 (N + 1) ≤ N + 40000 := by
  have h := Nat.pow_log_le_self 2 (Nat.succ_ne_zero N)
  have h2 := pow_aux (Nat.log 2 (N + 1))
  simp only [Nat.succ_eq_add_one] at h
  linarith

theorem cover_count (E G : Finset ℕ) (N : ℕ) (hG : G ⊆ Icc 1 N)
    (hcov : ∀ y ∈ G, ∃ x ∈ E, x ∣ y) : #G ≤ ∑ x ∈ E, N / x := by
  have hsub : G ⊆ E.biUnion (fun x => {n ∈ Icc 1 N | x ∣ n}) := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hcov y hy
    exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hG hy, hxy⟩⟩
  calc #G ≤ #(E.biUnion (fun x => {n ∈ Icc 1 N | x ∣ n})) := card_le_card hsub
    _ ≤ ∑ x ∈ E, #{n ∈ Icc 1 N | x ∣ n} := card_biUnion_le
    _ = ∑ x ∈ E, N / x := by simp only [card_multiples]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)
-- Covered-label energy estimate adapts the C3D valuation argument by Codex and Claude, submitted by @lindsaya.

private theorem w_zero {E : Finset ℕ} {n : ℕ} (h : ¬ (fun (E : Finset ℕ) (n : ℕ) => ∃ x ∈ E, x ∣ n) E n) : (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E n = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro x hx
  rw [if_neg (fun hd => h ⟨x, hx, hd⟩)]

private theorem w_le {E : Finset ℕ} {n : ℕ} (hn : 0 < n) : (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E n ≤ (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) n := by
  apply Finset.sup_le
  intro x hx
  split_ifs with hd
  · have he : x * (n / x) = n := Nat.mul_div_cancel' hd
    have hx0 : x ≠ 0 := by rintro rfl; simp at he; omega
    have hy0 : n / x ≠ 0 := by intro h; rw [h, Nat.mul_zero] at he; omega
    have hmul := g_mul hx0 hy0
    rw [he] at hmul
    change (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) n = (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) x + (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x) at hmul
    omega
  · exact Nat.zero_le _

private theorem w_product {E : Finset ℕ} {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hcov : (fun (E : Finset ℕ) (n : ℕ) => ∃ x ∈ E, x ∣ n) E n) : (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E n + (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) r ≤ (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E (r * n) := by
  have one_term : ∀ x ∈ E, x ∣ n → (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x) + (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) r ≤ (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E (r * n) := by
    intro x hx hd
    have he : x * (n / x) = n := Nat.mul_div_cancel' hd
    have hx0 : 0 < x := by by_contra! h; interval_cases x; simp at he; omega
    have hy0 : n / x ≠ 0 := by intro h; rw [h, Nat.mul_zero] at he; omega
    have hmd : x ∣ r * n := Dvd.dvd.mul_left hd _
    have hdiv : (r * n) / x = r * (n / x) := by
      apply Nat.eq_of_mul_eq_mul_left hx0
      rw [Nat.mul_div_cancel' hmd]
      calc
        r * n = r * (x * (n / x)) := congrArg (r * ·) he.symm
        _ = x * (r * (n / x)) := by ring
    have hsup : (if x ∣ r * n then (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) ((r * n) / x) else 0) ≤ (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E (r * n) :=
      Finset.le_sup (f := fun y => if y ∣ r * n then (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) ((r * n) / y) else 0) hx
    have hw : (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (r * (n / x)) = (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) r + (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x) := g_mul (by omega) hy0
    rw [if_pos hmd, hdiv, hw] at hsup
    omega
  have hrle : (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) r ≤ (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E (r * n) := by
    obtain ⟨x, hx, hd⟩ := hcov
    have := one_term x hx hd
    omega
  have hwle : (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E n ≤ (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E (r * n) - (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) r := by
    apply Finset.sup_le
    intro x hx
    split_ifs with hd
    · have := one_term x hx hd
      omega
    · exact Nat.zero_le _
  omega

private theorem energy_step (ha : IsA377027 a) (E : Finset ℕ) (n : ℕ) :
    (fun (a : ℕ → ℕ) (E : Finset ℕ) (i : ℕ) => ite ((fun (E : Finset ℕ) (n : ℕ) => ∃ x ∈ E, x ∣ n) E (a i)) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (count a i (a i))) 0) a E (n + 1) + (∑ x ∈ (Icc 1 n).image a, (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E x) + (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E (a (n + 1)) ≤
      (∑ x ∈ (Icc 1 (n + 1)).image a, (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E x) + (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E (a (n + 2)) +
        (fun (a : ℕ → ℕ) (E : Finset ℕ) (i : ℕ) => ite (2 ≤ count a i (a i) ∧ i < count a i (a i) * a i) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (count a i (a i)) + (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E (a i)) 0) a E (n + 1) := by
  have hc : count a (n + 1) (a (n + 1)) = count a n (a (n + 1)) + 1 := by
    simpa using count_succ a n (a (n + 1))
  have hr := rules ha (show 1 ≤ n + 1 by omega)
  have hpos := (term_bounds ha (n + 1) (by omega)).1
  change (if (fun (E : Finset ℕ) (n : ℕ) => ∃ x ∈ E, x ∣ n) E (a (n + 1)) then (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (count a (n + 1) (a (n + 1))) else 0) +
      (∑ x ∈ (Icc 1 n).image a, (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E x) + (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E (a (n + 1)) ≤
      (∑ x ∈ (Icc 1 (n + 1)).image a, (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E x) + (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E (a (n + 2)) +
        (if 2 ≤ count a (n + 1) (a (n + 1)) ∧ n + 1 < count a (n + 1) (a (n + 1)) * a (n + 1)
          then (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (count a (n + 1) (a (n + 1))) + (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E (a (n + 1)) else 0)
  rw [seen_succ]
  by_cases hm : a (n + 1) ∈ (Icc 1 n).image a
  · have hk : 2 ≤ count a (n + 1) (a (n + 1)) := by
      have := (mem_seen_iff a n _).mp hm
      omega
    rw [insert_eq_of_mem hm]
    by_cases hreset : n + 1 < count a (n + 1) (a (n + 1)) * a (n + 1)
    · have hreset' : 2 ≤ count a (n + 1) (a (n + 1)) ∧
          n + 1 < count a (n + 1) (a (n + 1)) * a (n + 1) := ⟨hk, hreset⟩
      rw [if_pos hreset']
      split_ifs <;> omega
    · have hreset' : ¬ (2 ≤ count a (n + 1) (a (n + 1)) ∧
          n + 1 < count a (n + 1) (a (n + 1)) * a (n + 1)) := fun h => hreset h.2
      rw [if_neg hreset']
      by_cases hp : (fun (E : Finset ℕ) (n : ℕ) => ∃ x ∈ E, x ∣ n) E (a (n + 1))
      · have hprod : a (n + 2) = count a (n + 1) (a (n + 1)) * a (n + 1) :=
          hr.2.1 hk (by omega)
        rw [if_pos hp, hprod]
        have := w_product hpos (show 0 < count a (n + 1) (a (n + 1)) by omega) hp
        omega
      · rw [if_neg hp]
        have := w_zero hp
        omega
  · have h1 : count a (n + 1) (a (n + 1)) = 1 := by
      have : ¬ 0 < count a n (a (n + 1)) := fun h => hm ((mem_seen_iff a n _).mpr h)
      omega
    have hreset' : ¬ (2 ≤ count a (n + 1) (a (n + 1)) ∧
        n + 1 < count a (n + 1) (a (n + 1)) * a (n + 1)) := by
      intro h
      have := h.1
      omega
    rw [if_neg hreset', sum_insert hm, h1, show (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) 1 = 0 from g_one]
    split_ifs <;> omega

private theorem energy_telescope (ha : IsA377027 a) (E : Finset ℕ) (N : ℕ) :
    (∑ i ∈ Icc 1 N, (fun (a : ℕ → ℕ) (E : Finset ℕ) (i : ℕ) => ite ((fun (E : Finset ℕ) (n : ℕ) => ∃ x ∈ E, x ∣ n) E (a i)) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (count a i (a i))) 0) a E i) ≤
      (∑ x ∈ (Icc 1 N).image a, (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E x) + (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E (a (N + 1)) +
        ∑ i ∈ Icc 1 N, (fun (a : ℕ → ℕ) (E : Finset ℕ) (i : ℕ) => ite (2 ≤ count a i (a i) ∧ i < count a i (a i) * a i) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (count a i (a i)) + (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E (a i)) 0) a E i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1), sum_Icc_succ_top (by omega : 1 ≤ N + 1),
      show N + 1 + 1 = N + 2 from rfl]
    have := energy_step ha E N
    omega

private theorem amortised_cover (a : ℕ → ℕ) (E : Finset ℕ) (N : ℕ) :
    ∃ S V : Finset ℕ, S = (Icc 1 N).filter (fun i => (fun (E : Finset ℕ) (n : ℕ) => ∃ x ∈ E, x ∣ n) E (a i)) ∧ V = S.image a ∧
      #S ≤ #V + ∑ i ∈ Icc 1 N, (fun (a : ℕ → ℕ) (E : Finset ℕ) (i : ℕ) => ite ((fun (E : Finset ℕ) (n : ℕ) => ∃ x ∈ E, x ∣ n) E (a i)) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (count a i (a i))) 0) a E i := by
  let S := (Icc 1 N).filter (fun i => (fun (E : Finset ℕ) (n : ℕ) => ∃ x ∈ E, x ∣ n) E (a i))
  let V := S.image a
  refine ⟨S, V, rfl, rfl, ?_⟩
  have hS : (∑ i ∈ Icc 1 N, (fun (a : ℕ → ℕ) (E : Finset ℕ) (i : ℕ) => ite ((fun (E : Finset ℕ) (n : ℕ) => ∃ x ∈ E, x ∣ n) E (a i)) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (count a i (a i))) 0) a E i) = ∑ i ∈ S, (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (count a i (a i)) := by
    exact (sum_filter _ _).symm
  have hcard : #S = ∑ x ∈ V, #(S.filter (fun i => a i = x)) :=
    card_eq_sum_card_image a S
  have hfiber : ∀ x ∈ V, S.filter (fun i => a i = x) = (Icc 1 N).filter (fun i => a i = x) := by
    intro x hx
    obtain ⟨i, hi, he⟩ := mem_image.mp hx
    have hcov : (fun (E : Finset ℕ) (n : ℕ) => ∃ x ∈ E, x ∣ n) E x := he ▸ (mem_filter.mp hi).2
    ext j
    simp only [S, mem_filter]
    constructor
    · exact fun hj => ⟨hj.1.1, hj.2⟩
    · exact fun hj => ⟨⟨hj.1, hj.2 ▸ hcov⟩, hj.2⟩
  have hle : ∑ x ∈ V, #(S.filter (fun i => a i = x)) ≤
      ∑ x ∈ V, (1 + ∑ i ∈ S.filter (fun i => a i = x), (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (count a i (a i))) := by
    apply sum_le_sum
    intro x hx
    rw [hfiber x hx, label_sum]
    exact amort _
  have hsum : (∑ x ∈ V, ∑ i ∈ S.filter (fun i => a i = x), (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (count a i (a i))) =
      ∑ i ∈ S, (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (count a i (a i)) :=
    sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem a hi) _
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hsum, ← hS] at hle
  omega

private theorem quotient_sum (N x : ℕ) (hx : 0 < x) :
    (∑ n ∈ Icc 1 N, (if x ∣ n then (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x) else 0)) = ∑ y ∈ Icc 1 (N / x), (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) y := by
  rw [← sum_filter]
  have he : (Icc 1 N).filter (fun n => x ∣ n) = (Icc 1 (N / x)).image (fun y => x * y) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hn, ⟨y, rfl⟩⟩ := mem_filter.mp hn
      obtain ⟨h1, h2⟩ := mem_Icc.mp hn
      refine mem_image.mpr ⟨y, mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hx).mpr ?_⟩, rfl⟩
      · by_contra! h
        interval_cases y
        simp at h1
      · simpa [Nat.mul_comm] using h2
    · intro hn
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hn
      obtain ⟨h1, h2⟩ := mem_Icc.mp hy
      have hxy : x * y ≤ x * (N / x) := Nat.mul_le_mul_left x h2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hx h1, hxy.trans (Nat.mul_div_le N x)⟩,
        dvd_mul_right _ _⟩
  rw [he, sum_image (fun y hy y' hy' h => Nat.eq_of_mul_eq_mul_left hx h)]
  apply sum_congr rfl
  intro y hy
  rw [Nat.mul_div_cancel_left _ hx]

private theorem valuation_budget (ha : IsA377027 a) (N : ℕ) (E : Finset ℕ)
    (hE : ∀ x ∈ E, 1 ≤ x) :
    2 * (∑ v ∈ (Icc 1 N).image a, (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E v) ≤ 3 * ∑ x ∈ E, N / x := by
  have hsub : (Icc 1 N).image a ⊆ Icc 1 N := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨hi1, hiN⟩ := mem_Icc.mp hi
    obtain ⟨hp, hl, _⟩ := term_bounds ha i hi1
    exact mem_Icc.mpr ⟨hp, hl.trans hiN⟩
  have hW : ∀ n, (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E n ≤ ∑ x ∈ E, (if x ∣ n then (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x) else 0) := by
    intro n
    apply Finset.sup_le
    intro x hx
    exact single_le_sum (fun y _ => Nat.zero_le (if y ∣ n then (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / y) else 0)) hx
  calc
    _ ≤ 2 * (∑ n ∈ Icc 1 N, (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E n) :=
      Nat.mul_le_mul_left _ (sum_le_sum_of_subset hsub)
    _ ≤ 2 * (∑ n ∈ Icc 1 N, ∑ x ∈ E, (if x ∣ n then (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x) else 0)) :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun _ _ => hW _))
    _ = ∑ x ∈ E, 2 * ∑ n ∈ Icc 1 N, (if x ∣ n then (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x) else 0) := by
      rw [sum_comm, mul_sum]
    _ ≤ ∑ x ∈ E, 3 * (N / x) := by
      apply sum_le_sum
      intro x hx
      rw [quotient_sum N x (hE x hx), show (∑ y ∈ Icc 1 (N / x), (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) y) =
        (∑ y ∈ Icc 1 (N / x), padicValNat 2 y) + (∑ y ∈ Icc 1 (N / x), padicValNat 3 y) from
        sum_add_distrib]
      have h2 := sum_val_le 2 (N / x)
      have h3 := sum_val_le 3 (N / x)
      norm_num at h2 h3
      omega
    _ = _ := (mul_sum ..).symm

private theorem reset_budget (ha : IsA377027 a) (B N : ℕ) (hB : ∀ i, B < i → a i ≠ 1)
    (E : Finset ℕ) : (∑ i ∈ Icc 1 N, (fun (a : ℕ → ℕ) (E : Finset ℕ) (i : ℕ) => ite (2 ≤ count a i (a i) ∧ i < count a i (a i) * a i) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (count a i (a i)) + (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E (a i)) 0) a E i) ≤ B * (2 * B) := by
  have hterm : ∀ i ∈ Icc 1 N, (fun (a : ℕ → ℕ) (E : Finset ℕ) (i : ℕ) => ite (2 ≤ count a i (a i) ∧ i < count a i (a i) * a i) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (count a i (a i)) + (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E (a i)) 0) a E i ≤ (if i ≤ B then 2 * B else 0) := by
    intro i hi
    have hi1 := (mem_Icc.mp hi).1
    change (if 2 ≤ count a i (a i) ∧ i < count a i (a i) * a i
      then (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (count a i (a i)) + (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E (a i) else 0) ≤ if i ≤ B then 2 * B else 0
    split_ifs with hr hb hb
    · have hpos := (term_bounds ha i hi1).1
      have hcount := count_le a i (a i)
      have hi' := (term_bounds ha i hi1).2.1
      have hg1 := weight_le_log (show count a i (a i) ≠ 0 by have := hr.1; omega)
      have hg2 := weight_le_log hpos.ne'
      have hw := w_le (E := E) hpos
      have hl1 := Nat.log_le_self 2 (count a i (a i))
      have hl2 := Nat.log_le_self 2 (a i)
      change (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (count a i (a i)) ≤ Nat.log 2 (count a i (a i)) at hg1
      change (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (a i) ≤ Nat.log 2 (a i) at hg2
      omega
    · exact False.elim (hB (i + 1) (by omega) ((rules ha hi1).2.2 hr.1 hr.2))
    · exact Nat.zero_le _
    · exact le_rfl
  calc
    _ ≤ ∑ i ∈ Icc 1 N, (if i ≤ B then 2 * B else 0) := sum_le_sum hterm
    _ = #{i ∈ Icc 1 N | i ≤ B} * (2 * B) := by
      rw [← sum_filter, sum_const, smul_eq_mul]
    _ ≤ B * (2 * B) := by
      apply Nat.mul_le_mul_right
      calc
        _ ≤ #(Icc 1 B) := by
          apply card_le_card
          intro i hi
          obtain ⟨hiI, hiB⟩ := mem_filter.mp hi
          exact mem_Icc.mpr ⟨(mem_Icc.mp hiI).1, hiB⟩
        _ = B := by simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)

theorem energy {a : ℕ → ℕ} (ha : IsA377027 a)
    (h : ∃ B, ∀ n, B < n → a n ≠ 1) :
    ∃ B C : ℕ, ∀ N : ℕ, B ≤ N → ∀ E : Finset ℕ, (∀ x ∈ E, 1 ≤ x) →
      2 * N ≤ 5 * (∑ x ∈ E, N / x) +
        2 * ((Icc 1 N).filter fun i => ¬ ∃ x ∈ E, x ∣ a i).card + N / 50 + C := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, 2 * (B * (2 * B)) + 800, ?_⟩
  intro N _ E hE
  obtain ⟨S, V, hS, hV, hcount⟩ := amortised_cover a E N
  have hpart : #S + #{i ∈ Icc 1 N | ¬ (fun (E : Finset ℕ) (n : ℕ) => ∃ x ∈ E, x ∣ n) E (a i)} = N := by
    let U := (Icc 1 N).filter (fun i => ¬ (fun (E : Finset ℕ) (n : ℕ) => ∃ x ∈ E, x ∣ n) E (a i))
    change #S + #U = N
    have hdis : Disjoint S U := by
      rw [disjoint_left]
      intro i hiS hiU
      rw [hS] at hiS
      exact (mem_filter.mp hiU).2 (mem_filter.mp hiS).2
    have hunion : S ∪ U = Icc 1 N := by
      rw [hS]
      ext i
      simp only [U, mem_union, mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hi
        by_cases hc : (fun (E : Finset ℕ) (n : ℕ) => ∃ x ∈ E, x ∣ n) E (a i)
        · exact Or.inl ⟨hi, hc⟩
        · exact Or.inr ⟨hi, hc⟩
    rw [← card_union_of_disjoint hdis, hunion]
    simp
  have hcover : #V ≤ ∑ x ∈ E, N / x := by
    apply cover_count E V N
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (hV ▸ hx)
      rw [hS] at hi
      obtain ⟨hi1, hiN⟩ := mem_Icc.mp (mem_filter.mp hi).1
      obtain ⟨hp, hl, _⟩ := term_bounds ha i hi1
      exact mem_Icc.mpr ⟨hp, hl.trans hiN⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (hV ▸ hx)
      rw [hS] at hi
      exact (mem_filter.mp hi).2
  have hval := valuation_budget ha N E hE
  have htel := energy_telescope ha E N
  have hreset := reset_budget ha B N hB E
  obtain ⟨hapos, hale, _⟩ := term_bounds ha (N + 1) (by omega)
  have hlast := w_le (E := E) hapos
  have hlog : (fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (a (N + 1)) ≤ Nat.log 2 (a (N + 1)) := weight_le_log hapos.ne'
  have hmon := Nat.log_mono_right (b := 2) hale
  have hsmall := log_small N
  have hrem : 2 * (fun (E : Finset ℕ) (n : ℕ) => Finset.sup E (fun x => ite (x ∣ n) ((fun n : ℕ => padicValNat 2 n + padicValNat 3 n) (n / x)) 0)) E (a (N + 1)) ≤ N / 50 + 800 := by omega
  change #S + #{i ∈ Icc 1 N | ¬ ∃ x ∈ E, x ∣ a i} = N at hpart
  omega

end AXEnergy

namespace AXMiss

open Finset OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1

private theorem low_card {a : ℕ → ℕ} {N K : ℕ} {U V : Finset ℕ}
    (hU : U ⊆ Icc 1 N) (hV : ∀ i ∈ U, a i ∈ V)
    (hlow : ∀ i ∈ U, count a N (a i) < K) : U.card ≤ K * V.card := by
  classical
  rw [card_eq_sum_card_fiberwise hV]
  calc
    _ ≤ ∑ x ∈ V, K := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hw : (U.filter fun i => a i = x).Nonempty
      · obtain ⟨i, hi⟩ := hw
        obtain ⟨hi, hix⟩ := mem_filter.mp hi
        refine le_trans (card_le_card ?_) (Nat.le_of_lt (hix ▸ hlow i hi))
        intro j hj
        obtain ⟨hj, hjx⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hU hj, hjx⟩
      · rw [not_nonempty_iff_eq_empty.mp hw, card_empty]
        exact Nat.zero_le _
    _ = _ := by simp [Nat.mul_comm]

private theorem eq_novel {a : ℕ → ℕ} {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hni : count a i (a i) = 1) (hnj : count a j (a j) = 1)
    (hv : a i = a j) : i = j := by
  have eq_of_earlier {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (he : a u = a v)
      (hn : count a v (a v) = 1) : u = v := by
    obtain ⟨t, ht⟩ := card_eq_one.mp hn
    have hu' : u ∈ (Icc 1 v).filter (fun k => a k = a v) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hu, huv⟩, he⟩
    have hv' : v ∈ (Icc 1 v).filter (fun k => a k = a v) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hu.trans huv, le_rfl⟩, rfl⟩
    rw [ht, mem_singleton] at hu' hv'
    exact hu'.trans hv'.symm
  rcases le_total i j with hij | hji
  · exact eq_of_earlier hi hij hv hnj
  · exact (eq_of_earlier hj hji hv.symm hni).symm

theorem missed {a : ℕ → ℕ} (ha : IsA377027 a)
    (h : ∃ B, ∀ n, B < n → a n ≠ 1) (K : ℕ) (hK : 2 ≤ K) :
    ∃ C : ℕ, ∀ N L : ℕ, 100 * K ≤ L →
    ∀ E : Finset ℕ,
    (∀ x ∈ (Icc 1 N).image a, K ≤ count a N x → N < L * (x * count a N x) → x ∈ E) →
    100 * K * (((Icc 1 N).image a).filter fun y => ¬ ∃ x ∈ E, x ∣ y).card ≤ N →
    let S := (Icc 1 N).image a
    let D := S.filter fun x => K ≤ count a N x
    let H := (Icc 1 N).filter fun i => K ≤ count a N (a i)
    let J := S.filter fun i => K ≤ count a N (a i)
    100 * ((Icc 1 N).filter fun i => ¬ ∃ x ∈ E, x ∣ a i).card + 100 * J.card ≤
      100 * H.card + 3 * N + C * (D.card + 1) := by
  classical
  obtain ⟨B, hB⟩ := h
  refine ⟨100 * (B + 1), ?_⟩
  intro N L hL E hE hsmall S D H J
  have hLpos : 0 < L := (Nat.mul_pos (by omega) ((show 0 < 2 by omega).trans_le hK)).trans_le hL
  let U := (Icc 1 N).filter fun i => ¬ ∃ x ∈ E, x ∣ a i
  let V := S.filter fun y => ¬ ∃ x ∈ E, x ∣ y
  let UL := U.filter fun i => count a N (a i) < K
  let F := H.filter fun i => count a i (a i) = 1
  let G := U.filter fun i => K ≤ count a N (a i) ∧ B < i ∧ 2 ≤ count a i (a i)
  let W := (Icc 1 N).filter fun i => count a i (a i) = 1 ∧ a i ∈ J
  let Q := (Icc 1 N).filter fun i => a i ≤ N / L ∧ count a N (a i) < K

  have hUL : UL.card ≤ K * V.card := by
    apply low_card (a := a) (N := N)
    · intro i hi
      exact (mem_filter.mp (mem_filter.mp hi).1).1
    · intro i hi
      obtain ⟨hi, hu⟩ := mem_filter.mp (mem_filter.mp hi).1
      exact mem_filter.mpr ⟨mem_image_of_mem a hi, hu⟩
    · intro i hi
      exact (mem_filter.mp hi).2
  have hULN : 100 * UL.card ≤ N := by
    exact (Nat.mul_le_mul_left 100 hUL).trans (by simpa only [Nat.mul_assoc] using hsmall)
  have hF : F.card ≤ D.card := by
    have hinj : Set.InjOn a (↑F : Set ℕ) := by
      intro i hi j hj hij
      obtain ⟨hi, hni⟩ := mem_filter.mp (show i ∈ F from hi)
      obtain ⟨hj, hnj⟩ := mem_filter.mp (show j ∈ F from hj)
      exact eq_novel (mem_Icc.mp (mem_filter.mp hi).1).1
        (mem_Icc.mp (mem_filter.mp hj).1).1 hni hnj hij
    rw [← card_image_iff.mpr hinj]
    apply card_le_card
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hi, hhi⟩ := mem_filter.mp (mem_filter.mp hi).1
    exact mem_filter.mpr ⟨mem_image_of_mem a hi, hhi⟩
  have hU : U.card ≤ UL.card + D.card + B + G.card := by
    have hsub : U ⊆ UL ∪ F ∪ Icc 1 B ∪ G := by
      intro i hi
      obtain ⟨hiI, _⟩ := mem_filter.mp hi
      simp only [mem_union]
      by_cases hlo : count a N (a i) < K
      · exact Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨hi, hlo⟩)))
      have hhi := le_of_not_gt hlo
      by_cases hni : count a i (a i) = 1
      · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hiI, hhi⟩, hni⟩)))
      by_cases he : i ≤ B
      · exact Or.inl (Or.inr (mem_Icc.mpr ⟨(mem_Icc.mp hiI).1, he⟩))
      have hp := count_pos (a := a) (mem_Icc.mp hiI).1
      exact Or.inr (mem_filter.mpr ⟨hi, hhi, by omega, by omega⟩)
    have hUF := card_union_le UL F
    have hUB := card_union_le (UL ∪ F) (Icc 1 B)
    have hUG := card_union_le (UL ∪ F ∪ Icc 1 B) G
    have h := card_le_card hsub
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hUB
    omega

  have hJ : J.card ≤ W.card := by
    refine (card_le_card (show J ⊆ W.image a from ?_)).trans card_image_le
    intro x hx
    obtain ⟨u, hu, hux⟩ := mem_image.mp (mem_filter.mp hx).1
    have hex : ∃ i, 1 ≤ i ∧ a i = x := ⟨u, (mem_Icc.mp hu).1, hux⟩
    let i := Nat.find hex
    have hi : 1 ≤ i ∧ a i = x := Nat.find_spec hex
    have hiN : i ≤ N := (Nat.find_min' hex ⟨(mem_Icc.mp hu).1, hux⟩).trans (mem_Icc.mp hu).2
    have hni : count a i x = 1 :=
      count_first hi (fun t ht => Nat.find_min hex ht)
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨hi.1, hiN⟩,
      by simpa only [hi.2] using hni, by simpa only [hi.2] using hx⟩, hi.2⟩

  have hQ : Q.card ≤ K * (N / L) := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
      (low_card (U := Q) (V := Icc 1 (N / L))
        (fun _ hi => (mem_filter.mp hi).1)
        (fun i hi => mem_Icc.mpr ⟨(term_bounds ha i (mem_Icc.mp (mem_filter.mp hi).1).1).1,
          (mem_filter.mp hi).2.1⟩)
        (fun _ hi => (mem_filter.mp hi).2.2))
  have hQN : 100 * Q.card ≤ N := by
    calc
      100 * Q.card ≤ (100 * K) * (N / L) := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 100 hQ
      _ ≤ L * (N / L) := Nat.mul_le_mul_right _ hL
      _ ≤ N := Nat.mul_div_le N L

  -- The two successor families have disjoint sets of predecessors.
  have hdisj : Disjoint W G := by
    apply Finset.disjoint_left.mpr
    intro i hiW hiG
    have hni := (mem_filter.mp hiW).2.1
    have hni' := (mem_filter.mp hiG).2.2.2
    omega
  have hsucc : (W ∪ G).image (fun i => i + 1) ⊆ H ∪ Q ∪ {N + 1} := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have hiI : i ∈ Icc 1 N := by
      rcases mem_union.mp hi with hiW | hiG
      · exact (mem_filter.mp hiW).1
      · exact (mem_filter.mp (mem_filter.mp hiG).1).1
    obtain ⟨hi1, hiN⟩ := mem_Icc.mp hiI
    by_cases hlast : i + 1 = N + 1
    · exact mem_union.mpr (Or.inr (mem_singleton.mpr hlast))
    have hsI : i + 1 ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨hnov, hprod, hreset⟩ := ha.2 (i + 1) (by omega)
    rw [Nat.add_sub_cancel] at hnov hprod hreset
    refine mem_union.mpr (Or.inl ?_)
    rcases mem_union.mp hi with hiW | hiG
    · obtain ⟨_, hni, hji⟩ := mem_filter.mp hiW
      exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hsI,
        (hnov hni).symm ▸ (mem_filter.mp hji).2⟩))
    obtain ⟨hu, hhigh, hlate, hni⟩ := mem_filter.mp hiG
    by_cases hshi : K ≤ count a N (a (i + 1))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hsI, hshi⟩))
    have hlt : count a i (a i) * a i < i + 1 := by
      by_contra! hge
      exact hB (i + 1) (by omega) (hreset hni hge)
    have hvalue := hprod hni hlt
    have hprodN : L * (a i * count a N (a i)) ≤ N := by
      apply le_of_not_gt
      intro hgt
      have hmem := hE (a i) (mem_image_of_mem a hiI) hhigh hgt
      exact (mem_filter.mp hu).2 ⟨a i, hmem, dvd_rfl⟩
    have hlim : a i * count a N (a i) ≤ N / L :=
      (Nat.le_div_iff_mul_le hLpos).mpr (by simpa [Nat.mul_comm] using hprodN)
    have hvlim : a (i + 1) ≤ N / L := by
      rw [hvalue, Nat.mul_comm]
      exact (Nat.mul_le_mul_left _ (count_mono (a := a) hiN)).trans hlim
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hsI, hvlim, lt_of_not_ge hshi⟩))

  have hJG : J.card + G.card ≤ H.card + Q.card + 1 := by
    have hcard : ((W ∪ G).image (fun i => i + 1)).card = (W ∪ G).card :=
      card_image_iff.mpr (fun _ _ _ _ he => by omega)
    have hu := card_le_card hsucc
    rw [hcard, card_union_of_disjoint hdisj] at hu
    have hHQ := card_union_le H Q
    have hHQlast := card_union_le (H ∪ Q) ({N + 1} : Finset ℕ)
    rw [card_singleton] at hHQlast
    omega
  have hcharge : 100 * (D.card + B + 1) ≤ (100 * (B + 1)) * (D.card + 1) := by
    have hd := Nat.mul_le_mul_right D.card (show 1 ≤ B + 1 by omega)
    rw [Nat.one_mul] at hd
    rw [Nat.mul_assoc, Nat.mul_add (B + 1), Nat.mul_one]
    exact Nat.mul_le_mul_left _ (by omega)
  change 100 * U.card + 100 * J.card ≤
    100 * H.card + 3 * N + (100 * (B + 1)) * (D.card + 1)
  omega

end AXMiss

namespace AXFlow
open Finset OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fddab921f3f693efb3d6735a920905b89161b70/reductions/oeis-a377027.R1.H1.R2.lean (via LTS Wiki)
-- Membership and rank facts from @lindsaya, using the count lemmas of @vick33.
variable {a : ℕ → ℕ} {i j : ℕ}

theorem rk_step (a : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    count a i (a i) = count a (i-1) (a i) + 1 := by
  have h := count_succ a (i-1) (a i)
  rw [Nat.sub_add_cancel hi, if_pos rfl] at h
  exact h

theorem rk_lt (hi : 1 ≤ i) (hij : i < j) (e : a i = a j) :
    count a i (a i) < count a j (a j) := by
  rw [rk_step a (by omega : 1 ≤ j), e]
  exact Nat.lt_succ_of_le (count_mono (by omega))

/-- A source and its occurrence rank determine the time uniquely. -/
theorem rk_unique (hi : 1 ≤ i) (hj : 1 ≤ j) (e : a i = a j)
    (r : count a i (a i) = count a j (a j)) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((rk_lt hi h e).ne r)
  · exact h
  · exact False.elim ((rk_lt hj h e.symm).ne r.symm)

theorem seen_succ (a : ℕ → ℕ) (N : ℕ) : ((Icc 1 (N+1)).image a) = insert (a (N+1)) (((Icc 1 N).image a)) := by

  have hI : Icc 1 (N+1) = insert (N+1) (Icc 1 N) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  rw [hI, image_insert]

theorem mem_seen_iff (a : ℕ → ℕ) (N v : ℕ) : v ∈ ((Icc 1 N).image a) ↔ 0 < count a N v := by
  unfold count
  rw [card_pos]
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := mem_image.mp h
    exact ⟨i, mem_filter.mpr ⟨hi, e⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨h1, h2⟩ := mem_filter.mp hi
    exact mem_image.mpr ⟨i, h1, h2⟩

/-- The signed cost stabilizes as soon as the resets stop. -/
lemma transfer (ha : IsA377027 a) (h : ∃ B, ∀ n, B < n → a n ≠ 1)
    (w : ℕ → ℝ) (hw : ∀ x y : ℕ, 0 < x → 0 < y → w (x*y) = w x + w y) :
    ∃ B : ℕ, ∃ R : ℝ, ∀ N : ℕ, B ≤ N →
      (∑ i ∈ Icc 1 N, w (count a i (a i))) + (∑ i ∈ (Icc 1 N).image a, w (a i)) =
        (∑ i ∈ (Icc 1 N).image a, w i) + w (a (N+1)) + R := by
  obtain ⟨B,hB⟩ := h
  have w1 : w 1 = 0 := by
    have he := hw 1 1 (by decide) (by decide)
    rw [one_mul] at he
    linarith
  refine ⟨B, (∑ i ∈ Icc 1 B, w (count a i (a i))) + (∑ i ∈ (Icc 1 B).image a, w (a i)) -
    ((∑ i ∈ (Icc 1 B).image a, w i) + w (a (B+1))), ?_⟩
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => ring
  | succ n hn ih =>
    have hI : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    have hr := ha.2 (n+1+1) (by omega)
    rw [Nat.add_sub_cancel] at hr
    have hc := rk_step a (i := n+1) (by omega)
    rw [Nat.add_sub_cancel] at hc
    rw [seen_succ a n, hI, sum_insert (by simp)]
    by_cases hv : a (n+1) ∈ (Icc 1 n).image a
    · have hp := (mem_seen_iff _ _ _).mp hv
      have hk : 2 ≤ count a (n+1) (a (n+1)) := by omega
      have hl : count a (n+1) (a (n+1)) * a (n+1) < n+1+1 :=
        lt_of_not_ge (fun hge => hB _ (by omega) (hr.2.2 hk hge))
      rw [insert_eq_of_mem hv, hr.2.1 hk hl, hw _ _ (by omega)
        (term_bounds ha (n+1) (by omega)).1]
      linarith
    · have hk : count a (n+1) (a (n+1)) = 1 := by
        have := mt (mem_seen_iff _ _ _).mpr hv
        omega
      rw [sum_insert hv, sum_insert hv, hr.1 hk, hk, w1]
      linarith

end AXFlow

namespace AXFlow
open Finset OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1

variable {a : ℕ → ℕ}

lemma seen_in_range (ha : IsA377027 a) (N : ℕ) :
    (Icc 1 N).image a ⊆ Icc 1 N := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  exact mem_Icc.mpr ⟨(term_bounds ha i hl).1, (term_bounds ha i hl).2.1.trans hu⟩

lemma rank_cost (a : ℕ → ℕ) (K N : ℕ) (w : ℕ → ℝ) (C : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ n : ℕ, 1000 * (∑ k ∈ Icc 1 n, |w k - 1|) ≤ n + C) :
    let S := (Icc 1 N).image a
    let D := S.filter fun x => K ≤ count a N x
    let H := (Icc 1 N).filter fun i => K ≤ count a N (a i)
    1000 * (H.card : ℝ) ≤
      1000 * (∑ i ∈ Icc 1 N, w (count a i (a i))) + N + D.card * C := by
  intro S D H
  let r := fun i => count a i (a i)
  have hh : ∀ i ∈ H, a i ∈ D := by
    intro i hi
    obtain ⟨hi, hk⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_image_of_mem a hi, hk⟩
  have per (x : ℕ) :
      1000 * (∑ i ∈ H.filter (fun i => a i = x), |w (r i) - 1|) ≤ count a N x + C := by
    let F := H.filter fun i => a i = x
    have mem (i : ℕ) (hi : i ∈ F) : i ∈ Icc 1 N ∧ a i = x :=
      ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    have inj : Set.InjOn r (F : Set ℕ) := by
      intro i hi j hj e
      obtain ⟨hit,hei⟩ := mem i hi
      obtain ⟨hjt,hej⟩ := mem j hj
      exact rk_unique (mem_Icc.mp hit).1 (mem_Icc.mp hjt).1 (hei.trans hej.symm) e
    have sub : F.image r ⊆ Icc 1 (count a N x) := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      obtain ⟨hit,hei⟩ := mem i hi
      obtain ⟨hil,hiu⟩ := mem_Icc.mp hit
      refine mem_Icc.mpr ⟨count_pos hil, ?_⟩
      dsimp [r]
      rw [hei]
      exact count_mono hiu
    have key := sum_le_sum_of_subset_of_nonneg sub
      (f := fun j => |w j - 1|) (fun _ _ _ => abs_nonneg _)
    rw [sum_image inj] at key
    exact (mul_le_mul_of_nonneg_left key (by norm_num : (0:ℝ) ≤ 1000)).trans (hb _)
  have su := sum_le_sum (s := D) (fun x _ => per x)
  rw [← mul_sum, sum_fiberwise_of_maps_to hh, sum_add_distrib, sum_const, nsmul_eq_mul] at su
  have cn : ∑ x ∈ D, (count a N x : ℝ) ≤ N := by
    have sa : ∑ x ∈ S, count a N x = N := by
      have e := card_eq_sum_card_image a (Icc 1 N)
      simpa [S, count, Nat.card_Icc] using e.symm
    have ss : ∑ x ∈ D, count a N x ≤ N := by
      calc
        _ ≤ ∑ x ∈ S, count a N x := sum_le_sum_of_subset (filter_subset _ _)
        _ = N := sa
    exact_mod_cast ss
  have ld : ∑ _i ∈ H, (1:ℝ) ≤ (∑ i ∈ H, (w (r i) + |w (r i) - 1|)) := by
    refine sum_le_sum (fun i _ => ?_)
    linarith only [neg_le_abs (w (r i)-1)]
  rw [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib] at ld
  have lo : ∑ i ∈ H, w (r i) ≤ ∑ i ∈ Icc 1 N, w (r i) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hw _)
  change 1000 * (H.card : ℝ) ≤ 1000 * (∑ i ∈ Icc 1 N, w (r i)) + N + D.card * C
  linarith only [su, cn, ld, lo]

end AXFlow

namespace AXFlow
open Finset OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1

lemma copies_cost {a : ℕ → ℕ} (ha : IsA377027 a) (K N : ℕ) (w : ℕ → ℝ) (C : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hb : 1000 * K * (∑ k ∈ Icc 1 N, |w k - 1|) ≤ (N:ℝ) + C) :
    let S := (Icc 1 N).image a
    let J := S.filter fun i => K ≤ count a N (a i)
    1000 * (S.card : ℝ) ≤
      1000 * (∑ i ∈ S, w (a i)) + 1000 * J.card + N + C := by
  intro S J
  let L := S.filter fun i => ¬ K ≤ count a N (a i)
  have sub : L ⊆ S := filter_subset _ _
  have m : ∀ i ∈ L, a i ∈ Icc 1 N := by
    intro i hi
    have hj := seen_in_range ha N (sub hi)
    exact seen_in_range ha N (mem_image_of_mem a hj)
  have per (x : ℕ) :
      (∑ i ∈ L.filter (fun i => a i = x), |w (a i) - 1|) ≤ K * |w x - 1| := by
    let F := L.filter fun i => a i = x
    have hFk : F.card ≤ K := by
      by_cases h : K ≤ count a N x
      · have e : F = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro i hi
          obtain ⟨hil,he⟩ := mem_filter.mp hi
          exact (mem_filter.mp hil).2 (by rw [he]; exact h)
        simp [e]
      · have hsub : F ⊆ (Icc 1 N).filter (fun i => a i = x) := by
          intro i hi
          obtain ⟨hi,e⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨seen_in_range ha N (sub hi),e⟩
        exact (card_le_card hsub).trans (Nat.le_of_lt (lt_of_not_ge h))
    calc
      _ = ∑ _i ∈ F, |w x - 1| := by
        refine sum_congr rfl (fun i hi => ?_)
        rw [(mem_filter.mp hi).2]
      _ = (F.card:ℝ) * |w x - 1| := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hFk) (abs_nonneg _)
  have ps := sum_le_sum (s := Icc 1 N) (fun x _ => per x)
  rw [sum_fiberwise_of_maps_to m, ← mul_sum] at ps
  have ub := (mul_le_mul_of_nonneg_left ps (by norm_num : (0:ℝ) ≤ 1000))
  rw [← mul_assoc] at ub
  have lo : (∑ i ∈ L, w (a i)) ≤ ∑ i ∈ S, w (a i) :=
    sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hw _)
  have ld : ∑ _i ∈ L, (1:ℝ) ≤ ∑ i ∈ L, (w (a i) + |w (a i) - 1|) := by
    refine sum_le_sum (fun i _ => ?_)
    linarith only [neg_le_abs (w (a i)-1)]
  rw [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib] at ld
  have hj : (J.card:ℝ) + L.card = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) (fun i => K ≤ count a N (a i))
  linarith only [hj, ld, lo, ub, hb]

end AXFlow

namespace AXFlow
open Finset OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1

lemma seen_cost {a : ℕ → ℕ} (ha : IsA377027 a) (N : ℕ) (w : ℕ → ℝ) (C : ℝ)
    (hb : ∀ n : ℕ, 1000 * (∑ k ∈ Icc 1 n, |w k - 1|) ≤ (n:ℝ) + C) :
    let S := (Icc 1 N).image a
    1000 * (∑ i ∈ S, w i) + 1000 * w (a (N+1)) ≤ 1000 * S.card + 2 * N + 2 * C + 1001 := by
  intro S
  have ub : (∑ i ∈ S, w i) ≤ ∑ i ∈ S, ((1 : ℝ) + |w i - 1|) := by
    refine sum_le_sum (fun i _ => ?_)
    linarith only [le_abs_self (w i - 1)]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at ub
  have le : (∑ i ∈ S, |w i - 1|) ≤ ∑ i ∈ Icc 1 N, |w i - 1| :=
    sum_le_sum_of_subset_of_nonneg (seen_in_range ha N) (fun _ _ _ => abs_nonneg _)
  have mem : a (N+1) ∈ Icc 1 (N+1) := by
    obtain ⟨hl,hu,_⟩ := term_bounds ha (N+1) (by omega)
    exact mem_Icc.mpr ⟨hl,hu⟩
  have en : |w (a (N+1)) - 1| ≤ ∑ i ∈ Icc 1 (N+1), |w i - 1| :=
    single_le_sum (f := fun i => |w i - 1|) (fun _ _ => abs_nonneg _) mem
  have he := hb (N+1)
  push_cast at he
  linarith only [ub, le, en, he, hb N, le_abs_self (w (a (N+1)) - 1)]

/-- High-count visits without a copy by the next position are scarce whenever
the number of labels reaching the threshold is small. -/
theorem unpaired {a : ℕ → ℕ} (ha : IsA377027 a)
    (h : ∃ B, ∀ n, B < n → a n ≠ 1) (K : ℕ) (hK : 2 ≤ K) :
    ∃ B C : ℕ, ∀ N ≥ B,
      let S := (Icc 1 N).image a
      let D := S.filter fun x => K ≤ count a N x
      let H := (Icc 1 N).filter fun i => K ≤ count a N (a i)
      let J := S.filter fun i => K ≤ count a N (a i)
      100 * H.card ≤ 100 * J.card + N + C * (D.card + 1) := by
  obtain ⟨w,C,hC,hw,hm,hb⟩ := AXMean.exists_weight (1000*K) (by omega)
  obtain ⟨B,R,eq⟩ := transfer ha h w hm
  push_cast at hb
  have cheap (n : ℕ) : 1000 * (∑ k ∈ Icc 1 n, |w k - 1|) ≤ (n:ℝ) + C := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => abs_nonneg _)) (hb n)
    have hk : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    linarith only [hk]
  obtain ⟨F,hF⟩ := exists_nat_gt (3 * C + 1001 + 1000 * |R|)
  refine ⟨B,F,?_⟩
  intro N hn S D H J
  have bd : (D.card:ℝ) * C ≤ F * (D.card:ℝ) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg R]) (Nat.cast_nonneg _)
  have hr : 1000 * (H.card:ℝ) ≤ 1000 * (J.card:ℝ) + 4 * N + (F:ℝ) * (D.card + 1 : ℝ) := by
    have hi := rank_cost a K N w C hw cheap
    have hj := copies_cost ha K N w C hw (hb N)
    have he := seen_cost ha N w C cheap
    linarith only [eq N hn, hi, hj, he, hF, le_abs_self R, bd]
  have hu : 1000 * H.card ≤ 1000 * J.card + 4 * N + F * (D.card + 1) := by
    exact_mod_cast hr
  omega

end AXFlow

namespace AXDensity
open Finset OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1

/-- If neither 1 nor 2 recurs, then for each fixed K ≥ 2 the labels
reaching at least K visits have positive lower density relative to prefix length. -/
theorem crowding {a : ℕ → ℕ} (ha : IsA377027 a)
    (hf : ∀ m, 1 ≤ m → m ≤ 2 → ∃ B, ∀ n, B < n → a n ≠ m)
    (K : ℕ) (hK : 2 ≤ K) :
    ∃ B C : ℕ, ∀ N : ℕ, B ≤ N →
      N ≤ C * ((((Icc 1 N).image a).filter fun x => K ≤ count a N x).card + 1) := by
  have h1 := hf 1 le_rfl (by decide)
  obtain ⟨B,P,L,_,hp⟩ := AXPack.pack ha hf K (100*K) hK (by omega)
  obtain ⟨M,hm⟩ := AXMiss.missed ha h1 K hK
  obtain ⟨B',F,hf'⟩ := AXFlow.unpaired ha h1 K hK
  obtain ⟨B'',G,hg⟩ := AXEnergy.energy ha h1
  refine ⟨B+B'+B'',1000*(P+M+F+G+1),?_⟩
  intro N hn
  obtain ⟨E,he,hmem,hl,hu,hp'⟩ := hp N (by omega)
  have hmiss := hm N L hl E hmem hu
  have hcopy := hf' N (by omega)
  have henergy := hg N (by omega) E he
  let D := (((Icc 1 N).image a).filter fun x => K ≤ count a N x).card
  have pp : P * D ≤ P * (D+1) := Nat.mul_le_mul_left P (by omega)
  have gg : G ≤ G * (D+1) := Nat.le_mul_of_pos_right G (Nat.succ_pos _)
  change N ≤ 1000*(P+M+F+G+1) * (D+1)
  rw [Nat.mul_assoc, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, one_mul]
  unfold D at pp gg ⊢
  omega

end AXDensity

theorem main : H1 → H2 → OMA.R_oeis_a377027_R1.H1 := by
  intro h1 h2 a ha
  by_contra hf0
  obtain ⟨B₀, hB⟩ := (Set.not_infinite.mp hf0).bddAbove
  have one : ∃ B, ∀ n, B < n → a n ≠ 1 := by
    refine ⟨B₀, ?_⟩
    intro n hn he
    exact (not_le.mpr hn) (hB (show n ∈ {i : ℕ | 1 ≤ i ∧ a i = 1} from ⟨by omega, he⟩))
  have hf : ∀ m, 1 ≤ m → m ≤ 2 → ∃ B, ∀ n, B < n → a n ≠ m := by
    intro m hm hu
    rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
    · exact one
    · exact h1 a ha one
  obtain ⟨K, hK, hsparse⟩ := h2 a ha hf
  obtain ⟨B, C, h⟩ := AXDensity.crowding ha hf K hK
  obtain ⟨N, hn, hs⟩ := hsparse C B
  exact (Nat.not_le.mpr hs) (h N hn)

end OMA.R_oeis_a377027_R1_H1_R3
