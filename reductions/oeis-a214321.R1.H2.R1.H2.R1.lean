import OMAReductions.R_oeis_a214321_R1_H2_R1

-- Reduction oeis-a214321.R1.H2.R1.H2.R1 of step oeis-a214321.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a214321_R1_H2_R1_H2_R1

open OMA.S_oeis_a214321

-- The first hypothesis sees only residues modulo 4096 factorial.
-- The second counts bits only at exceptional common divisors.
def H1 : Prop :=
  let M := Nat.factorial 4096
  let d := fun i => min 4096 (Nat.gcd (a i % M) (Nat.gcd (a (i+2) % M) M))
  let R := fun i : ℕ =>
    let s : ℚ := d i
    let t : ℚ := d (i-2)
    min (19/13) (min (13/28 + 1/s) ((19+28*t/s)/(19*t+13)))
  let S := fun i => Nat.log 2 ⌊(4096 * R i)^128⌋₊
  ∀ k : ℕ, 5 ≤ k → ∀ m : ℕ, 2048 ≤ m → m < 4096 →
    1540 * (m*2^k) ≤ ∑ i ∈ Finset.range (m*2^k), S i

def H2 : Prop :=
  let g := fun i => Nat.gcd (a i) (a (i+2))
  let q := fun i => if 4096 < g i then Nat.log 2 (g i) + 1 else 0
  ∀ k : ℕ, 17 ≤ k → 96 * (∑ i ∈ Finset.range (2^k), q i) ≤ 2^k


lemma ratio_forces_value {x z u v : ℕ}
    (hx : 0 < x) (hu : 0 < u) (hc : u.Coprime v)
    (he : x * v = z * u) : (z+x) / z.gcd x = u+v := by
  have hd : u ∣ x := hc.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_left u z)
  obtain ⟨d, hd⟩ := hd
  have hp : 0 < d := by
    by_contra! h
    have hzero : d = 0 := by omega
    simp [hzero] at hd
    omega
  have hz : z = v * d := Nat.mul_right_cancel hu (by rw [← he, hd]; ring)
  rw [hd, hz, Nat.gcd_mul_right, hc.symm.gcd_eq_one, one_mul, ← Nat.add_mul,
    Nat.mul_div_cancel _ hp, Nat.add_comm]

lemma paid_step {x z : ℕ} : (z+x) / z.gcd x * z.gcd x = z+x := by
  exact Nat.div_mul_cancel (dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))

lemma gcd_residues (x z m : ℕ) :
    Nat.gcd (x % m) (Nat.gcd (z % m) m) = Nat.gcd (Nat.gcd x z) m := by
  have hs (y : ℕ) : Nat.gcd (y%m) m = Nat.gcd y m :=
    (Nat.gcd_rec m y).symm.trans (Nat.gcd_comm ..)
  rw [hs, Nat.gcd_comm z m, ← Nat.gcd_assoc, hs, Nat.gcd_assoc, Nat.gcd_comm m z,
    ← Nat.gcd_assoc]

lemma clipping {x z B : ℕ} (hx : 0 < x) (hB : 0 < B) :
    let M := Nat.factorial B
    let g := Nat.gcd x z
    let d := min B (Nat.gcd (x%M) (Nat.gcd (z%M) M))
    let q := if B < g then Nat.log 2 g + 1 else 0
    0 < d ∧ d ≤ B ∧ g ≤ d * 2^q := by
  dsimp only
  rw [gcd_residues]
  have hg : 0 < x.gcd z := Nat.gcd_pos_of_pos_left _ hx
  have hd : 0 < min B ((x.gcd z).gcd B.factorial) :=
    lt_min hB (Nat.gcd_pos_of_pos_left _ hg)
  refine ⟨hd, min_le_left _ _, ?_⟩
  split
  · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans
      (Nat.le_mul_of_pos_left _ hd)
  · rename_i h
    have hle := le_of_not_gt h
    rw [Nat.gcd_eq_left (Nat.dvd_factorial hg hle), min_eq_right hle, pow_zero, mul_one]

-- Rescaling by the sum of exceptional bit lengths keeps each loss local.
lemma scale_step (a d q : ℕ → ℕ)
    (h : ∀ i, a (i+2) + a i ≤ a (i+3) * (d i * 2 ^ q i)) :
    let C := fun i => ∑ j ∈ Finset.range (i-2), q j
    let X := fun i => a i * 2 ^ C i
    ∀ i, X i + X (i+2) ≤ d i * X (i+3) := by
  intro C X i
  have he : C (i+3) = C (i+2) + q i := by
    simp only [C, show i+3-2 = i+1 by omega, Nat.add_sub_cancel, Finset.sum_range_succ]
  have hl : C i ≤ C (i+2) := Finset.sum_le_sum_of_subset
    (Finset.range_mono (by omega))
  dsimp only [X]
  calc
    _ ≤ a i * 2^C (i+2) + a (i+2)*2^C (i+2) := Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl)) _
    _ = (a (i+2)+a i)*2^C (i+2) := by ring
    _ ≤ a (i+3)*(d i*2^q i)*2^C (i+2) := Nat.mul_le_mul_right _ (h i)
    _ = _ := by rw [he, pow_add]; ring


-- The preceding recurrence gives x ≤ h*y. Compare 19*x+13*y+28*z
-- before and after one transition, using this extra constraint.
lemma linear_bound {x y z w h d r : ℚ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hd : 0 < d)
    (he : x + z ≤ d * w)
    (hh : x ≤ h * y)
    (h₁ : r ≤ 19 / 13)
    (h₂ : r ≤ 13 / 28 + 1 / d)
    (h₃ : r ≤ (19 + 28 * h / d) / (19 * h + 13))
    (hp : 0 ≤ h) :
    r * (19*x + 13*y + 28*z) ≤ 19*y + 13*z + 28*w := by
  have h₄ : 13*r ≤ 19 := by linarith
  have h₅ : 28*r ≤ 13+28/d := by
    rw [show (28:ℚ)/d = 28*(1/d) by ring]
    linarith
  have h₆ : (19*r-28/d)*x ≤ (19-13*r)*y := by
    by_cases hxpos : 19*r ≤ 28/d
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx).trans
        (mul_nonneg (by linarith) hy)
    have h₇ : (19*r-28/d)*h ≤ 19-13*r := by
      have ht := (le_div_iff₀ (by positivity : (0:ℚ) < 19*h+13)).mp h₃
      rw [mul_div_right_comm] at ht
      linarith
    calc
      _ ≤ (19*r-28/d)*(h*y) := mul_le_mul_of_nonneg_left hh (by linarith)
      _ = (19*r-28/d)*h*y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₇ hy
  have h₇ : 28/d * (x+z) ≤ 28*w := by
    calc
      _ ≤ 28/d * (d*w) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 28*w := by field_simp
  linarith [mul_le_mul_of_nonneg_right h₅ hz]

lemma rate_floor {d h : ℚ} (hd : 0 < d) (hb : d ≤ 4096) (hh : 0 ≤ h) :
    1 ≤ 4096 * min (19/13) (min (13/28 + 1/d) ((19+28*h/d)/(19*h+13))) := by
  have h₁ : 1/4096 ≤ 1/d := one_div_le_one_div_of_le hd hb
  have h₂ : 28*h/4096 ≤ 28*h/d := div_le_div_of_nonneg_left (by positivity) hd hb
  rw [← div_le_iff₀' (by norm_num : (0:ℚ) < 4096)]
  exact le_min (by norm_num) (le_min (by linarith) ((le_div_iff₀ (by positivity)).mpr
    (by linarith)))

lemma one_score {r : ℚ} {x y : ℕ} (k : ℕ) (hr : 1 ≤ 4096*r)
    (he : r*x ≤ y) :
    2^Nat.log 2 ⌊(4096*r)^k⌋₊ * x^k ≤ 4096^k * y^k := by
  have hw : 1 ≤ (4096*r)^k := one_le_pow₀ hr
  have hs : (2:ℚ)^Nat.log 2 ⌊(4096*r)^k⌋₊ ≤ (4096*r)^k := by
    apply le_trans _ (Nat.floor_le (by linarith))
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hw).ne'
  have he' : 4096*r*(x:ℚ) ≤ 4096*y := by linarith
  have hr' : 0 < r := by linarith
  have ht : (2:ℚ)^Nat.log 2 ⌊(4096*r)^k⌋₊ * x^k ≤ 4096^k * (y:ℚ)^k := by
    calc
      _ ≤ (4096*r)^k * (x:ℚ)^k := mul_le_mul_of_nonneg_right hs (by positivity)
      _ ≤ _ := by
        rw [← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) he' _
  exact_mod_cast ht

lemma lag_control {X d : ℕ → ℕ}
    (hd : ∀ i, 0 < d i)
    (hX : ∀ i, X i + X (i+2) ≤ d i * X (i+3))
    (h₀ : X 0 = 1) (h₁ : X 1 = 1) (h₂ : X 2 = 1) (i : ℕ) :
    X i ≤ d (i-2)*X (i+1) := by
  match i with
  | 0 => simpa [h₀, h₁] using Nat.succ_le_of_lt (hd 0)
  | 1 => simpa [h₁, h₂] using Nat.succ_le_of_lt (hd 0)
  | n+2 =>
    rw [Nat.add_sub_cancel]
    exact (Nat.le_add_left ..).trans (hX n)

lemma weighted_step (X d : ℕ → ℕ)
    (hd : ∀ i, 0 < d i ∧ d i ≤ 4096)
    (hx : ∀ i, X i + X (i+2) ≤ d i * X (i+3))
    (hlag : ∀ i, X i ≤ d (i-2)*X (i+1)) :
    let R := fun i : ℕ =>
    let s : ℚ := d i
    let t : ℚ := d (i-2)
    min (19/13) (min (13/28 + 1/s) ((19+28*t/s)/(19*t+13)))
    let W := fun i => 19*X i + 13*X (i+1) + 28*X (i+2)
    ∀ i, 2^Nat.log 2 ⌊(4096*R i)^128⌋₊ * W i^128 ≤ 4096^128 * W (i+1)^128 := by
  intro R W i
  have dpos : 0 < (d i:ℚ) := by exact_mod_cast (hd i).1
  have hbound : (d i:ℚ) ≤ 4096 := by exact_mod_cast (hd i).2
  have tpos : 0 ≤ (d (i-2):ℚ) := by positivity
  have hr : 1 ≤ 4096*R i := rate_floor dpos hbound tpos
  apply one_score 128 hr
  dsimp only [W]
  push_cast
  apply linear_bound (by positivity) (by positivity) (by positivity) dpos
    _ _ (min_le_left ..) ((min_le_right ..).trans (min_le_left ..))
    ((min_le_right ..).trans (min_le_right ..)) tpos
  · exact_mod_cast hx i
  · exact_mod_cast hlag i

lemma score_sum (W S : ℕ → ℕ) (k : ℕ) (h₀ : 1 ≤ W 0)
    (hst : ∀ i, 2^S i * W i^k ≤ 4096^k * W (i+1)^k) (n : ℕ) :
    2^(∑ i ∈ Finset.range n, S i) ≤ 2^(12*k*n) * W n^k := by
  induction n with
  | zero => simpa using Nat.pow_le_pow_left h₀ k
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_add, Nat.mul_succ, pow_add]
    have hp : 2^(12*k) = 4096^k := by rw [pow_mul]; rfl
    rw [hp]
    calc
      _ ≤ (2^(12*k*n) * W n^k) * 2^S n := Nat.mul_le_mul_right _ ih
      _ = 2^(12*k*n) * (2^S n * W n^k) := by ac_rfl
      _ ≤ 2^(12*k*n) * (4096^k * W (n+1)^k) := Nat.mul_le_mul_left _ (hst n)
      _ = _ := by ac_rfl

lemma terminal_bound {X d : ℕ → ℕ}
    (hd : ∀ i, d i ≤ 4096)
    (hx : ∀ i, X i + X (i+2) ≤ d i * X (i+3))
    (hlag : ∀ i, X i ≤ d (i-2)*X (i+1)) (n : ℕ) :
    19*X n + 13*X (n+1) + 28*X (n+2) ≤ 2^28 * X (n+3) := by
  have e₁ := (hx n).trans (Nat.mul_le_mul_right _ (hd n))
  have e₂ := (hlag (n+1)).trans (Nat.mul_le_mul_right _ (hd _))
  change X (n+1) ≤ 4096 * X (n+2) at e₂
  norm_num
  omega

lemma growth_gap {n w b s c : ℕ} (hn : 65536 ≤ n)
    (hs : 1539*n ≤ s) (hc : 48*c ≤ n+1)
    (h₁ : 2^s ≤ 2^(12*128*n) * w^128)
    (h₂ : w ≤ 2^28 * (b * 2^c)) : 933 < b := by
  by_contra! hb
  have h₃ : w ≤ 2^(28+10+c) := by
    rw [pow_add, pow_add, Nat.mul_assoc]
    exact h₂.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
  have h₄ := h₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₃ 128))
  rw [← pow_mul, ← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h₄
  omega

lemma sparse_prefix_bounds (S q : ℕ → ℕ)
    (hs : ∀ k : ℕ, 5 ≤ k → ∀ m : ℕ, 2048 ≤ m → m < 4096 →
      1540 * (m*2^k) ≤ ∑ i ∈ Finset.range (m*2^k), S i)
    (hq : ∀ k : ℕ, 17 ≤ k → 96 * (∑ i ∈ Finset.range (2^k), q i) ≤ 2^k)
    (n : ℕ) (hn : 65536 ≤ n) :
    1539*n ≤ (∑ i ∈ Finset.range n, S i) ∧
      48 * (∑ i ∈ Finset.range (n+1), q i) ≤ n+1 := by
  let k := Nat.log 2 n - 11
  have hlog : 16 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have hk : 5 ≤ k := by unfold k; omega
  have hlow : 2048*2^k ≤ n := by
    have h := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    rw [show Nat.log 2 n = 11+k by unfold k; omega, pow_add] at h
    exact h
  have hhi : n < 4096*2^k := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [show (Nat.log 2 n).succ = 12+k by unfold k; omega, pow_add] at h
    exact h
  have hp : 0 < 2^k := by positivity
  constructor
  · have h₁ := hs k hk (n/2^k) ((Nat.le_div_iff_mul_le hp).mpr hlow)
      ((Nat.div_lt_iff_lt_mul hp).mpr hhi)
    have h₂ : n < n/2^k*2^k+2^k := Nat.lt_div_mul_add hp
    have h₃ := Nat.div_mul_le_self n (2^k)
    exact le_trans (by omega) (h₁.trans (Finset.sum_le_sum_of_subset (Finset.range_mono h₃)))
  · have h₁ := hq (12+k) (by omega)
    rw [pow_add, show (2:ℕ)^12 = 4096 by decide] at h₁
    have h₂ : (∑ i ∈ Finset.range (n+1), q i) ≤
        (∑ i ∈ Finset.range (4096*2^k), q i) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hhi)
    omega

-- Force each computed term before passing it to the next iteration.
set_option maxRecDepth 75536 in
set_option maxHeartbeats 2000000 in
lemma checked_window (n : ℕ) (hn : 10000 ≤ n) (hn' : n < 65536) :
    933 < a (n+3) := by
  let scan := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ => true) (fun k recFn x y z =>
      let test := fun t => decide (933 < t ∨ 55536 ≤ k) && recFn y z t
      Nat.casesOn (motive := fun _ => Bool) ((z+x)/Nat.gcd z x)
        (test 0) (fun j => test j.succ))
  have hs (m j : ℕ) : scan m (a j) (a (j+1)) (a (j+2)) = true →
      ∀ i < m, m ≤ i+55536 → 933 < a (j+i+3) := by
    induction m generalizing j with
    | zero => intro _ i hi; omega
    | succ m ih =>
      intro ht i hi hn
      have hcases (t : ℕ) (f : ℕ → Bool) :
          Nat.casesOn (motive := fun _ => Bool) t (f 0) (fun j => f j.succ) = f t := by
        cases t <;> rfl
      let f := fun t => decide (933 < t ∨ 55536 ≤ m) &&
        scan m (a (j+1)) (a (j+2)) t
      change Nat.casesOn (motive := fun _ => Bool) (a (j+3)) (f 0)
        (fun k => f k.succ) = true at ht
      rw [hcases] at ht
      change (decide (933 < a (j+3) ∨ 55536 ≤ m) &&
        scan m (a (j+1)) (a (j+2)) (a (j+3))) = true at ht
      obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp ht
      cases i with
      | zero =>
        exact (of_decide_eq_true hh).resolve_right (by omega)
      | succ i =>
        rw [show j+i.succ+3 = j+1+i+3 by omega]
        exact ih (j+1) ht i (by omega) (by omega)
  have htest : scan 65536 1 1 1 = true := by decide +kernel
  simpa only [Nat.zero_add] using hs 65536 0 htest n hn' (by omega)

lemma scale_to_gap (a d q : ℕ → ℕ)
    (h₀ : a 0 = 1) (h₁ : a 1 = 1) (h₂ : a 2 = 1)
    (hd : ∀ i, 0 < d i ∧ d i ≤ 4096)
    (h : ∀ i, a (i+2)+a i ≤ a (i+3)*(d i*2^q i)) (n : ℕ) (hn : 65536 ≤ n) :
    let R := fun i : ℕ =>
    let s : ℚ := d i
    let t : ℚ := d (i-2)
    min (19/13) (min (13/28 + 1/s) ((19+28*t/s)/(19*t+13)))
    let S := fun i => Nat.log 2 ⌊(4096 * R i)^128⌋₊
    1539*n ≤ (∑ i ∈ Finset.range n, S i) →
    48 * (∑ i ∈ Finset.range (n+1), q i) ≤ n+1 → 933 < a (n+3) := by
  intro R S hscore hcost
  let C := fun i => ∑ j ∈ Finset.range (i-2), q j
  let X := fun i => a i * 2 ^ C i
  let W := fun i => 19*X i + 13*X (i+1) + 28*X (i+2)
  have hX : ∀ i, X i + X (i+2) ≤ d i * X (i+3) := scale_step a d q h
  have hx₀ : X 0 = 1 := by simp [X, C, h₀]
  have hx₁ : X 1 = 1 := by simp [X, C, h₁]
  have hx₂ : X 2 = 1 := by simp [X, C, h₂]
  have hlag := lag_control (fun i => (hd i).1) hX hx₀ hx₁ hx₂
  have hweighted := weighted_step X d hd hX hlag
  have hw : 1 ≤ W 0 := by simp [W, hx₀, hx₁, hx₂]
  have hinc := score_sum W S 128 hw hweighted n
  have hterm := terminal_bound (fun i => (hd i).2) hX hlag n
  apply growth_gap hn hscore hcost hinc
  dsimp only [X, C] at hterm
  rw [show n + 3 - 2 = n+1 by omega] at hterm
  exact hterm

theorem main : H1 → H2 → OMA.R_oeis_a214321_R1_H2_R1.H2 := by
  intro h1 h2 j hj _ i _ u v hc hu _ _ _ hv _ he
  have hs : a (j+i+3) = u+v := ratio_forces_value (OMA.R_oeis_a214321_R1.all_pos (j+i)).1 hu hc he
  by_cases hsmall : j+i < 65536
  · have hlarge := checked_window (j+i) (by omega) hsmall
    omega
  let M := Nat.factorial 4096
  let d := fun i => min 4096 (Nat.gcd (a i % M) (Nat.gcd (a (i+2) % M) M))
  let g := fun i => Nat.gcd (a i) (a (i+2))
  let q := fun i => if 4096 < g i then Nat.log 2 (g i) + 1 else 0
  let R := fun i : ℕ =>
    let s : ℚ := d i
    let t : ℚ := d (i-2)
    min (19/13) (min (13/28 + 1/s) ((19+28*t/s)/(19*t+13)))
  let S := fun i => Nat.log 2 ⌊(4096 * R i)^128⌋₊
  have pos (n : ℕ) := (OMA.R_oeis_a214321_R1.all_pos n).1
  have hclip : ∀ n, 0 < d n ∧ d n ≤ 4096 ∧ g n ≤ d n * 2 ^ q n :=
    fun n => clipping (z := a (n+2)) (pos n) (by decide)
  have hstep : ∀ n, a (n+2)+a n ≤ a (n+3)*(d n*2^q n) := by
    intro n
    have eq : a (n+3) * g n = a (n+2) + a n := by
      dsimp only [g]
      rw [Nat.gcd_comm]
      exact paid_step
    exact eq.ge.trans (Nat.mul_le_mul_left _ (hclip n).2.2)
  obtain ⟨h₁, h₂⟩ := sparse_prefix_bounds S q h1 h2 (j+i) (by omega)
  have hg := scale_to_gap a d q rfl rfl rfl
    (fun n => ⟨(hclip n).1, (hclip n).2.1⟩) hstep (j+i) (by omega)
    h₁ h₂
  omega

end OMA.R_oeis_a214321_R1_H2_R1_H2_R1
