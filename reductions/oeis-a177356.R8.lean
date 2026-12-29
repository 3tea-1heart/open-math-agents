import OMAStatements.S_oeis_a177356

/-!
# Irrational shrinking-target Diophantine shift reduction for the Rumor Sequence Conjecture

For every base `b ≥ 2`, offset `n ≥ 1`, and starting value `z0 : ℕ`, we prove **unconditionally**
in Lean 4:
1. **Small-offset termination (`terminates_of_lt`):** if `n < b`, then `rumorSeq b n z0 (b - n) = 0`.
2. **Exact weighted-digit / real-strip identity:** from any non-terminating orbit (`b ≤ n`),
   shifting by one step to `z t = rumorSeq b n z0 (t + 1) ∈ {1, ..., n + t}` with quotient digits
   `q t = (b * z t) / (n + t + 2) ∈ {0, ..., b - 1}`, the real shift seed
   `A t = ∑' j, (q (t + j) : ℝ) / b ^ (j + 1)` and tail `V t = ∑' j, A (t + j + 1) / b ^ (j + 1)`
   satisfy for every `t : ℕ`:
   - `0 < A t < 1` and `0 < V t < 1 / (b - 1)`,
   - `A t = Int.fract ((b : ℝ) ^ t * A 0)`,
   - `(z t : ℝ) = ((n + t + 2 : ℕ) : ℝ) * A t + V t`,
   - **shrinking-target avoidance:** `2 / ((n + t + 2 : ℕ) : ℝ) < 1 - A t`.
3. **All-base irrationality (`seed_irrational`):** `Irrational (A 0)` holds unconditionally!
   If `A 0` were rational, stripping all factors common to `b` from its denominator produces a
   shifted iterate `A K = c' / r'` in lowest terms with `2 ≤ r'` and `Nat.Coprime r' b`. By Euler's
   totient theorem, `m = Nat.totient r'` satisfies `1 ≤ m < r'` and `b ^ m ≡ 1 [MOD r']`, forcing
   `A (K + m) = A K` and `V (K + m) = V K`, whence `z (K + m) - z K = m * c' / r' ∈ ℤ`, so
   `r' ∣ m`, contradicting `1 ≤ m < r'`.

This eliminates `rumorSeq` completely and reduces `OMA.S_oeis_a177356.main` to excluding
**irrational** shrinking-target Diophantine shift seeds `A ∈ (0, 1)` for `b = 2` (`H1`) and
`3 ≤ b` (`H2`).
-/

namespace OMA.R_oeis_a177356_R8

open OMA.S_oeis_a177356

/-- `H1` (binary irrational shrinking-target Diophantine shift exclusion): no `n ≥ 2` and
irrational `A ∈ (0, 1)` satisfies exact integrality and shrinking-target avoidance under `×2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A : ℝ, 0 < A → A < 1 → Irrational A →
    ¬ ∀ t : ℕ,
      let At : ℝ := Int.fract ((2 : ℝ) ^ t * A)
      let Vt : ℝ := ∑' j : ℕ, Int.fract ((2 : ℝ) ^ (t + j + 1) * A) / (2 : ℝ) ^ (j + 1)
      0 < At ∧ (2 : ℝ) / ((n + t + 2 : ℕ) : ℝ) < 1 - At ∧
        ∃ z : ℕ, 1 ≤ z ∧ z ≤ n + t ∧ (z : ℝ) = ((n + t + 2 : ℕ) : ℝ) * At + Vt

/-- `H2` (higher-base irrational shrinking-target Diophantine shift exclusion): no `b ≥ 3`,
`n ≥ b`, and irrational `A ∈ (0, 1)` satisfies exact integrality and shrinking-target avoidance
under `×b`. -/
def H2 : Prop :=
  ∀ b n : ℕ, 3 ≤ b → b ≤ n → ∀ A : ℝ, 0 < A → A < 1 → Irrational A →
    ¬ ∀ t : ℕ,
      let At : ℝ := Int.fract ((b : ℝ) ^ t * A)
      let Vt : ℝ := ∑' j : ℕ, Int.fract ((b : ℝ) ^ (t + j + 1) * A) / (b : ℝ) ^ (j + 1)
      0 < At ∧ (2 : ℝ) / ((n + t + 2 : ℕ) : ℝ) < 1 - At ∧
        ∃ z : ℕ, 1 ≤ z ∧ z ≤ n + t ∧ (z : ℝ) = ((n + t + 2 : ℕ) : ℝ) * At + Vt

section Helpers

private lemma terminates_of_lt {b n z0 : ℕ} (hnb : n < b) :
    ∃ m : ℕ, rumorSeq b n z0 m = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show b - n ≠ 0 by omega)
  refine ⟨k + 1, ?_⟩
  change (b * rumorSeq b n z0 k) % (k + 1 + n) = 0
  rw [show k + 1 + n = b by omega, Nat.mul_mod_right]

private lemma inv_geom_summable {b : ℕ} (hb : 2 ≤ b) :
    Summable (fun j : ℕ => ((b : ℝ) ^ (j + 1))⁻¹) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hlt : |(b : ℝ)⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr (by positivity))]
    exact inv_lt_one_of_one_lt₀ hb1
  have hgeom : Summable (fun j : ℕ => ((b : ℝ)⁻¹) ^ j) := summable_geometric_of_abs_lt_one hlt
  have hmul := hgeom.mul_left (b : ℝ)⁻¹
  refine hmul.congr fun j => ?_
  rw [pow_succ', inv_pow, mul_inv]

private lemma inv_geom_tsum {b : ℕ} (hb : 2 ≤ b) :
    (∑' j : ℕ, ((b : ℝ) ^ (j + 1))⁻¹) = 1 / ((b : ℝ) - 1) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hbm1 : (b : ℝ) - 1 ≠ 0 := by linarith
  have hlt : |(b : ℝ)⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr (by positivity))]
    exact inv_lt_one_of_one_lt₀ hb1
  have h1 : (fun j : ℕ => ((b : ℝ) ^ (j + 1))⁻¹) = (fun j : ℕ => (b : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ j) := by
    funext j
    rw [pow_succ', inv_pow, mul_inv]
  rw [h1, tsum_mul_left, tsum_geometric_of_abs_lt_one hlt]
  field_simp [hb0, hbm1]

private lemma nat_pow_ge_linear (b C : ℕ) (hb : 2 ≤ b) : ∃ k : ℕ, C + 2 * k < b ^ k := by
  have h2 : ∀ k : ℕ, 2 ^ k ≤ b ^ k := fun k => Nat.pow_le_pow_left hb k
  refine ⟨C + 4, ?_⟩
  have h4 : ∀ n : ℕ, 3 * n + 8 < 2 ^ (n + 4) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ]
      omega
  have h3 := h4 C
  have hpow := h2 (C + 4)
  omega

/-- Strip all prime factors shared with `b` from `r` in at most `k` steps. -/
private def strip (b : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => if Nat.gcd r b = 1 then r else strip b k (r / Nat.gcd r b)

private lemma strip_pos (b k r : ℕ) (hr : 0 < r) : 0 < strip b k r := by
  induction k generalizing r with
  | zero => exact hr
  | succ k ih =>
    unfold strip
    split_ifs with h
    · exact hr
    · apply ih
      exact Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_left r b))
        (Nat.gcd_pos_of_pos_left b hr)

private lemma strip_dvd_pow_mul (b k r : ℕ) : r ∣ b ^ k * strip b k r := by
  induction k generalizing r with
  | zero => simp [strip]
  | succ k ih =>
    unfold strip
    split_ifs with h
    · exact dvd_mul_left r (b ^ (k + 1))
    · have hg_dvd_r : Nat.gcd r b ∣ r := Nat.gcd_dvd_left r b
      have hg_dvd_b : Nat.gcd r b ∣ b := Nat.gcd_dvd_right r b
      have hsub := ih (r / Nat.gcd r b)
      have hr : r = Nat.gcd r b * (r / Nat.gcd r b) := (Nat.mul_div_cancel' hg_dvd_r).symm
      calc r = Nat.gcd r b * (r / Nat.gcd r b) := hr
        _ ∣ b * (b ^ k * strip b k (r / Nat.gcd r b)) := Nat.mul_dvd_mul hg_dvd_b hsub
        _ = b ^ (k + 1) * strip b k (r / Nat.gcd r b) := by rw [pow_succ', mul_assoc]

private lemma strip_coprime (b k r : ℕ) (hr : 0 < r) (hrk : r ≤ k) :
    Nat.Coprime (strip b k r) b := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    unfold strip
    split_ifs with h
    · exact h
    · have hg_pos : 0 < Nat.gcd r b := Nat.gcd_pos_of_pos_left b hr
      have hg_ge2 : 2 ≤ Nat.gcd r b := by omega
      have hdiv_pos : 0 < r / Nat.gcd r b :=
        Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_left r b)) hg_pos
      have hdiv_lt : r / Nat.gcd r b < r := Nat.div_lt_self hr hg_ge2
      exact ih (r / Nat.gcd r b) hdiv_pos (by omega)

/-- Given a non-terminating rumor sequence (`b ≥ 2`, `n ≥ 1`), construct the irrational
shrinking-target Diophantine shift seed `A ∈ (0, 1)`. -/
private lemma exists_irrational_shift_seed {b n z0 : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hnever : ∀ m : ℕ, rumorSeq b n z0 m ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ A < 1 ∧ Irrational A ∧
      ∀ t : ℕ,
        let At : ℝ := Int.fract ((b : ℝ) ^ t * A)
        let Vt : ℝ := ∑' j : ℕ, Int.fract ((b : ℝ) ^ (t + j + 1) * A) / (b : ℝ) ^ (j + 1)
        0 < At ∧ (2 : ℝ) / ((n + t + 2 : ℕ) : ℝ) < 1 - At ∧
          ∃ z : ℕ, 1 ≤ z ∧ z ≤ n + t ∧ (z : ℝ) = ((n + t + 2 : ℕ) : ℝ) * At + Vt := by
  let z : ℕ → ℕ := fun t => rumorSeq b n z0 (t + 1)
  have hz_pos : ∀ t : ℕ, 1 ≤ z t := fun t => Nat.pos_of_ne_zero (hnever (t + 1))
  have hz_le : ∀ t : ℕ, z t ≤ n + t := by
    intro t
    have hlt : z t < t + 1 + n := Nat.mod_lt _ (by omega)
    omega
  let q : ℕ → ℕ := fun t => (b * z t) / (n + t + 2)
  have hrec : ∀ t : ℕ, b * z t = q t * (n + t + 2) + z (t + 1) := by
    intro t
    have hzsucc : z (t + 1) = (b * z t) % (n + t + 2) := by
      change (b * rumorSeq b n z0 (t + 1)) % (t + 1 + 1 + n) = _
      congr 1; omega
    rw [hzsucc, mul_comm (q t)]
    exact (Nat.div_add_mod (b * z t) (n + t + 2)).symm
  have hq_le : ∀ t : ℕ, q t ≤ b - 1 := by
    intro t
    have hlt : b * z t < b * (n + t + 2) := Nat.mul_lt_mul_of_pos_left (by have := hz_le t; omega) (by omega)
    have hdiv : q t < b := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [mul_comm] using hlt)
    omega
  let Aseq : ℕ → ℝ := fun t => ∑' j : ℕ, (q (t + j) : ℝ) / (b : ℝ) ^ (j + 1)
  have hA_summable : ∀ t : ℕ, Summable (fun j : ℕ => (q (t + j) : ℝ) / (b : ℝ) ^ (j + 1)) := by
    intro t
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
      ((inv_geom_summable hb).mul_left ((b - 1 : ℕ) : ℝ))
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq_le (t + j)) (by positivity)
  have hA_shift : ∀ t : ℕ, (b : ℝ) * Aseq t = (q t : ℝ) + Aseq (t + 1) := by
    intro t
    have hb0 : (b : ℝ) ≠ 0 := by positivity
    have hsplit := (hA_summable t).tsum_eq_zero_add
    dsimp only [Aseq]
    rw [hsplit]
    have htail : (∑' j : ℕ, (q (t + (j + 1)) : ℝ) / (b : ℝ) ^ (j + 1 + 1)) =
        (b : ℝ)⁻¹ * ∑' j : ℕ, (q (t + 1 + j) : ℝ) / (b : ℝ) ^ (j + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [show t + (j + 1) = t + 1 + j by omega, pow_succ', div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [htail, Nat.add_zero, pow_one]
    field_simp [hb0]
  have hA_pos : ∀ t : ℕ, 0 < Aseq t := by
    intro t
    have hnn : 0 ≤ Aseq t := tsum_nonneg fun j => by positivity
    rcases lt_or_eq_of_le hnn with hlt | heq
    · exact hlt
    · exfalso
      have hzero : ∀ j : ℕ, (q (t + j) : ℝ) / (b : ℝ) ^ (j + 1) = 0 := by
        intro j
        have hle := (hA_summable t).le_tsum j (fun _ _ => by positivity)
        have hge : (0 : ℝ) ≤ (q (t + j) : ℝ) / (b : ℝ) ^ (j + 1) := by positivity
        dsimp only [Aseq] at heq
        linarith
      have hq0 : ∀ j : ℕ, q (t + j) = 0 := by
        intro j
        have hj := hzero j
        have hbp : (0 : ℝ) < (b : ℝ) ^ (j + 1) := by positivity
        have : (q (t + j) : ℝ) = 0 := (div_eq_zero_iff.mp hj).resolve_right hbp.ne'
        exact_mod_cast this
      have hgrow : ∀ j : ℕ, z (t + j) = b ^ j * z t := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have hr := hrec (t + j)
          rw [hq0 j, zero_mul, zero_add] at hr
          rw [show t + (j + 1) = t + j + 1 by omega, ← hr, ih, pow_succ']
          ring
      obtain ⟨k, hk⟩ := nat_pow_ge_linear b (n + t) hb
      have hle := hz_le (t + k)
      have h1 := hz_pos t
      rw [hgrow k] at hle
      have hpow : b ^ k ≤ b ^ k * z t := Nat.le_mul_of_pos_right _ h1
      omega
  have hA_lt_one : ∀ t : ℕ, Aseq t < 1 := by
    intro t
    have htop_sum : (∑' j : ℕ, ((b - 1 : ℕ) : ℝ) * ((b : ℝ) ^ (j + 1))⁻¹) = 1 := by
      rw [tsum_mul_left, inv_geom_tsum hb]
      have hbm : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
      have hbm0 : (b : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        linarith
      rw [hbm]
      field_simp [hbm0]
    have hle : Aseq t ≤ 1 := by
      rw [← htop_sum]
      refine (hA_summable t).tsum_le_tsum (fun j => ?_) ((inv_geom_summable hb).mul_left _)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq_le (t + j)) (by positivity)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hdiff_sum : Summable (fun j : ℕ =>
          ((b - 1 : ℕ) : ℝ) * ((b : ℝ) ^ (j + 1))⁻¹ - (q (t + j) : ℝ) / (b : ℝ) ^ (j + 1)) :=
        ((inv_geom_summable hb).mul_left _).sub (hA_summable t)
      have hdiff_nn : ∀ j : ℕ,
          0 ≤ ((b - 1 : ℕ) : ℝ) * ((b : ℝ) ^ (j + 1))⁻¹ - (q (t + j) : ℝ) / (b : ℝ) ^ (j + 1) := by
        intro j
        rw [div_eq_mul_inv, ← sub_mul]
        exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hq_le (t + j))) (by positivity)
      have hdiff_zero : (∑' j : ℕ,
          (((b - 1 : ℕ) : ℝ) * ((b : ℝ) ^ (j + 1))⁻¹ - (q (t + j) : ℝ) / (b : ℝ) ^ (j + 1))) = 0 := by
        rw [Summable.tsum_sub ((inv_geom_summable hb).mul_left _) (hA_summable t), htop_sum]
        linarith
      have hterm0 : ∀ j : ℕ,
          ((b - 1 : ℕ) : ℝ) * ((b : ℝ) ^ (j + 1))⁻¹ - (q (t + j) : ℝ) / (b : ℝ) ^ (j + 1) = 0 := by
        intro j
        have hle := hdiff_sum.le_tsum j (fun i _ => hdiff_nn i)
        linarith [hdiff_nn j, hdiff_zero]
      have hqmax : ∀ j : ℕ, q (t + j) = b - 1 := by
        intro j
        have hj := hterm0 j
        rw [div_eq_mul_inv, ← sub_mul] at hj
        have hinv : ((b : ℝ) ^ (j + 1))⁻¹ ≠ 0 := by positivity
        have hsub : ((b - 1 : ℕ) : ℝ) - (q (t + j) : ℝ) = 0 := (mul_eq_zero.mp hj).resolve_right hinv
        have heq' : (q (t + j) : ℝ) = ((b - 1 : ℕ) : ℝ) := by linarith
        exact_mod_cast heq'
      let w : ℕ → ℕ := fun j => (n + t + j + 1) - z (t + j)
      have hw_rec : ∀ j : ℕ, w (j + 1) = b * (w j + 1) := by
        intro j
        have hr := hrec (t + j)
        rw [hqmax j] at hr
        have hle1 : z (t + j) ≤ n + t + j := by have := hz_le (t + j); omega
        have hle2 : z (t + j + 1) ≤ n + t + j + 1 := by have := hz_le (t + j + 1); omega
        have hmul : (b - 1) * (n + (t + j) + 2) + (n + (t + j) + 2) = b * (n + (t + j) + 2) := by
          have : b - 1 + 1 = b := by omega
          calc (b - 1) * (n + (t + j) + 2) + (n + (t + j) + 2)
              = (b - 1 + 1) * (n + (t + j) + 2) := by ring
            _ = b * (n + (t + j) + 2) := by rw [this]
        have hmul2 : b * (w j + 1) + b * z (t + j) = b * (n + (t + j) + 2) := by
          have : w j + 1 + z (t + j) = n + (t + j) + 2 := by dsimp [w]; omega
          calc b * (w j + 1) + b * z (t + j) = b * (w j + 1 + z (t + j)) := by ring
            _ = b * (n + (t + j) + 2) := by rw [this]
        have hz_sub : z (t + j + 1) + b * (w j + 1) = n + (t + j) + 2 := by omega
        dsimp [w] at hz_sub ⊢
        rw [show t + (j + 1) = t + j + 1 by omega]
        omega
      have hw_grow : ∀ j : ℕ, b ^ j ≤ w j := by
        intro j
        induction j with
        | zero => dsimp [w]; have := hz_le t; omega
        | succ j ih =>
          rw [hw_rec j, pow_succ']
          exact Nat.mul_le_mul_left b (by omega)
      obtain ⟨k, hk⟩ := nat_pow_ge_linear b (n + t + 1) hb
      have h1 := hw_grow k
      have h2 : w k ≤ n + t + k + 1 := Nat.sub_le _ _
      omega
  have hA_fract_step : ∀ t : ℕ, Int.fract ((b : ℝ) * Aseq t) = Aseq (t + 1) := by
    intro t
    rw [hA_shift t, add_comm, show (q t : ℝ) = ((q t : ℤ) : ℝ) by simp,
      Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨(hA_pos (t + 1)).le, hA_lt_one (t + 1)⟩]
  have hA_fract_pow : ∀ t : ℕ, Aseq t = Int.fract ((b : ℝ) ^ t * Aseq 0) := by
    intro t
    induction t with
    | zero =>
      simp [Int.fract_eq_self.mpr ⟨(hA_pos 0).le, hA_lt_one 0⟩]
    | succ t ih =>
      rw [← hA_fract_step t, ih, pow_succ', mul_assoc]
      have hmul : (b : ℝ) * Int.fract ((b : ℝ) ^ t * Aseq 0) =
          (b : ℝ) * ((b : ℝ) ^ t * Aseq 0) - ((b * ⌊(b : ℝ) ^ t * Aseq 0⌋ : ℤ) : ℝ) := by
        rw [Int.fract, mul_sub]
        push_cast
        ring
      rw [hmul, Int.fract_sub_intCast]
  let Vseq : ℕ → ℝ := fun t => ∑' j : ℕ, Aseq (t + j + 1) / (b : ℝ) ^ (j + 1)
  have hV_summable : ∀ t : ℕ, Summable (fun j : ℕ => Aseq (t + j + 1) / (b : ℝ) ^ (j + 1)) := by
    intro t
    refine Summable.of_nonneg_of_le (fun j => div_nonneg (hA_pos _).le (by positivity)) (fun j => ?_)
      (inv_geom_summable hb)
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (hA_lt_one _).le
  have hV_pos : ∀ t : ℕ, 0 < Vseq t := by
    intro t
    have h0 : (0 : ℝ) < Aseq (t + 0 + 1) / (b : ℝ) ^ (0 + 1) :=
      div_pos (hA_pos _) (by positivity)
    exact lt_of_lt_of_le h0 ((hV_summable t).le_tsum 0 fun j _ =>
      div_nonneg (hA_pos _).le (by positivity))
  have hV_le : ∀ t : ℕ, Vseq t ≤ 1 := by
    intro t
    have h1 : Vseq t ≤ 1 / ((b : ℝ) - 1) := by
      rw [← inv_geom_tsum hb]
      refine (hV_summable t).tsum_le_tsum (fun j => ?_) (inv_geom_summable hb)
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) (hA_lt_one _).le
    have hb2 : (1 : ℝ) ≤ (b : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      linarith
    exact h1.trans (div_le_one_of_le₀ hb2 (by linarith))
  have hV_shift : ∀ t : ℕ, Vseq (t + 1) = (b : ℝ) * Vseq t - Aseq (t + 1) := by
    intro t
    have hb0 : (b : ℝ) ≠ 0 := by positivity
    have hsplit := (hV_summable t).tsum_eq_zero_add
    have htail : (∑' j : ℕ, Aseq (t + (j + 1) + 1) / (b : ℝ) ^ (j + 1 + 1)) =
        (b : ℝ)⁻¹ * Vseq (t + 1) := by
      dsimp only [Vseq]
      rw [← tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [show t + (j + 1) + 1 = t + 1 + j + 1 by omega, pow_succ', div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    have hEq : Vseq t = Aseq (t + 1) / (b : ℝ) + (b : ℝ)⁻¹ * Vseq (t + 1) := by
      calc Vseq t = Aseq (t + 0 + 1) / (b : ℝ) ^ (0 + 1) +
            ∑' j : ℕ, Aseq (t + (j + 1) + 1) / (b : ℝ) ^ (j + 1 + 1) := hsplit
        _ = Aseq (t + 1) / (b : ℝ) + (b : ℝ)⁻¹ * Vseq (t + 1) := by
            rw [htail]; simp [pow_one]
    have hmul := congrArg (fun x => (b : ℝ) * x) hEq
    field_simp [hb0] at hmul
    linarith
  have hz_eq : ∀ t : ℕ, (z t : ℝ) = ((n + t + 2 : ℕ) : ℝ) * Aseq t + Vseq t := by
    let E : ℕ → ℝ := fun t => (z t : ℝ) - (((n + t + 2 : ℕ) : ℝ) * Aseq t + Vseq t)
    have hE_step : ∀ t : ℕ, E (t + 1) = (b : ℝ) * E t := by
      intro t
      have hrc : (z (t + 1) : ℝ) = (b : ℝ) * (z t : ℝ) - (q t : ℝ) * ((n + t + 2 : ℕ) : ℝ) := by
        have := congrArg (fun x : ℕ => (x : ℝ)) (hrec t)
        push_cast at this ⊢
        linarith
      have hAs := hA_shift t
      have hVs := hV_shift t
      have hcast : ((n + (t + 1) + 2 : ℕ) : ℝ) = ((n + t + 2 : ℕ) : ℝ) + 1 := by
        push_cast; ring
      dsimp only [E]
      rw [hrc, hcast, hVs]
      nlinarith
    have hE_pow : ∀ t k : ℕ, E (t + k) = (b : ℝ) ^ k * E t := by
      intro t k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show t + (k + 1) = t + k + 1 by omega, hE_step, ih, pow_succ']
        ring
    intro t
    have hE0 : E t = 0 := by
      by_contra hne
      have habs : 0 < |E t| := abs_pos.mpr hne
      obtain ⟨M, hM⟩ := exists_nat_gt ((2 * (n + t + 2) + 2 : ℝ) / |E t|)
      obtain ⟨k, hk⟩ := nat_pow_ge_linear b (M * (n + t + 3)) hb
      -- Actually use `b^k * |E t| = |E (t + k)| ≤ 2*(n+t+k+2) + 2`:
      have hbound : |E (t + k)| ≤ 2 * ((n + t + k + 2 : ℕ) : ℝ) + 1 := by
        dsimp only [E]
        have hz1 : (0 : ℝ) ≤ (z (t + k) : ℝ) := Nat.cast_nonneg _
        have hz2 : (z (t + k) : ℝ) ≤ ((n + (t + k) + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show z (t + k) ≤ n + (t + k) + 2 by have := hz_le (t + k); omega)
        have hA1 : 0 ≤ Aseq (t + k) := (hA_pos _).le
        have hA2 : Aseq (t + k) ≤ 1 := (hA_lt_one _).le
        have hV1 : 0 ≤ Vseq (t + k) := (hV_pos _).le
        have hV2 : Vseq (t + k) ≤ 1 := hV_le _
        have hprod1 : 0 ≤ ((n + (t + k) + 2 : ℕ) : ℝ) * Aseq (t + k) := by positivity
        have hprod2 : ((n + (t + k) + 2 : ℕ) : ℝ) * Aseq (t + k) ≤ ((n + (t + k) + 2 : ℕ) : ℝ) :=
          mul_le_of_le_one_right (Nat.cast_nonneg _) hA2
        rw [abs_le]
        constructor <;> push_cast at * <;> linarith
      rw [hE_pow t k, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) ^ k)] at hbound
      -- Show `2*(n+t+k+2)+1 < (b^k) * |E t|` by choosing a large enough `k`:
      have hM_mul : (2 * (n + t + 2) + 2 : ℝ) < (M : ℝ) * |E t| := (div_lt_iff₀ habs).mp hM
      have hM1 : 1 ≤ M := by
        by_contra h0
        have : M = 0 := by omega
        rw [this, Nat.cast_zero, zero_mul] at hM_mul
        linarith
      -- Since `k` was chosen with `M*(n+t+3) + 2*k < b^k`, we actually want `M*(k+1) ≤ b^k`!
      have hM_k : ∀ s : ℕ, ∃ j : ℕ, s * (j + 1) < b ^ j := by
        intro s
        obtain ⟨j, hj⟩ := nat_pow_ge_linear b (s * 4 + 4) hb
        -- Wait: simpler to prove `∃ j, s * (j + 1) < 2 ^ j` directly by induction or `s + 2`!
        refine ⟨2 * s + 4, ?_⟩
        have hpow2 : ∀ u : ℕ, (u + 1) * (2 * u + 5) < 2 ^ (2 * u + 4) := by
          intro u
          induction u with
          | zero => decide
          | succ u ih =>
            have hstep : 2 ^ (2 * (u + 1) + 4) = 4 * 2 ^ (2 * u + 4) := by
              rw [show 2 * (u + 1) + 4 = (2 * u + 4) + 2 by omega, pow_add]; ring
            rw [hstep]
            nlinarith
        have h1 := hpow2 s
        have h2 := Nat.pow_le_pow_left hb (2 * s + 4)
        nlinarith
      obtain ⟨j, hj⟩ := hM_k M
      have hbound' : |E (t + j)| ≤ 2 * ((n + t + j + 2 : ℕ) : ℝ) + 1 := by
        dsimp only [E]
        have hz1 : (0 : ℝ) ≤ (z (t + j) : ℝ) := Nat.cast_nonneg _
        have hz2 : (z (t + j) : ℝ) ≤ ((n + (t + j) + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show z (t + j) ≤ n + (t + j) + 2 by have := hz_le (t + j); omega)
        have hA1 : 0 ≤ Aseq (t + j) := (hA_pos _).le
        have hA2 : Aseq (t + j) ≤ 1 := (hA_lt_one _).le
        have hV1 : 0 ≤ Vseq (t + j) := (hV_pos _).le
        have hV2 : Vseq (t + j) ≤ 1 := hV_le _
        have hprod1 : 0 ≤ ((n + (t + j) + 2 : ℕ) : ℝ) * Aseq (t + j) := by positivity
        have hprod2 : ((n + (t + j) + 2 : ℕ) : ℝ) * Aseq (t + j) ≤ ((n + (t + j) + 2 : ℕ) : ℝ) :=
          mul_le_of_le_one_right (Nat.cast_nonneg _) hA2
        rw [abs_le]
        constructor <;> push_cast at * <;> linarith
      rw [hE_pow t j, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) ^ j)] at hbound'
      have hjR : (M : ℝ) * ((j : ℝ) + 1) < (b : ℝ) ^ j := by exact_mod_cast hj
      have hlt_rhs : 2 * ((n + t + j + 2 : ℕ) : ℝ) + 1 ≤
          (2 * (n + t + 2) + 2 : ℝ) * ((j : ℝ) + 1) := by
        push_cast; nlinarith
      have hlt1 : (2 * (n + t + 2) + 2 : ℝ) * ((j : ℝ) + 1) <
          ((M : ℝ) * |E t|) * ((j : ℝ) + 1) :=
        mul_lt_mul_of_pos_right hM_mul (by positivity)
      have hlt2 : ((M : ℝ) * |E t|) * ((j : ℝ) + 1) < (b : ℝ) ^ j * |E t| := by
        have : ((M : ℝ) * |E t|) * ((j : ℝ) + 1) = ((M : ℝ) * ((j : ℝ) + 1)) * |E t| := by ring
        rw [this]
        exact mul_lt_mul_of_pos_right hjR habs
      linarith
    dsimp only [E] at hE0
    linarith
  have hA_irr : Irrational (Aseq 0) := by
    intro ⟨q0, hq0⟩
    -- Strip all prime factors shared with `b` from `q0.den`.
    let v : ℕ := q0.den
    have hv_pos : 0 < v := q0.pos
    let r : ℕ := strip b v v
    have hr_pos : 0 < r := strip_pos b v v hv_pos
    have hrcop : Nat.Coprime r b := strip_coprime b v v hv_pos (le_refl v)
    obtain ⟨w, hw⟩ := strip_dvd_pow_mul b v v
    -- `r * Aseq v` is an integer `c` with `0 < c < r`.
    have hr_int : ∃ c : ℤ, (r : ℝ) * Aseq v = (c : ℝ) := by
      refine ⟨(w : ℤ) * q0.num - (r : ℤ) * ⌊(b : ℝ) ^ v * Aseq 0⌋, ?_⟩
      rw [hA_fract_pow v, Int.fract, mul_sub, ← hq0]
      have hq_rat : (q0 : ℝ) = (q0.num : ℝ) / (v : ℝ) := Rat.cast_def q0
      rw [hq_rat]
      have hv0 : (v : ℝ) ≠ 0 := by positivity
      have hwR : (b : ℝ) ^ v * (r : ℝ) = (v : ℝ) * (w : ℝ) := by exact_mod_cast hw
      push_cast
      have h1 : (r : ℝ) * ((b : ℝ) ^ v * ((q0.num : ℝ) / (v : ℝ))) = (w : ℝ) * (q0.num : ℝ) := by
        field_simp [hv0]
        linear_combination (q0.num : ℝ) * hwR
      linarith
    obtain ⟨c, hc⟩ := hr_int
    have hc_pos : 0 < c := by
      have : (0 : ℝ) < (c : ℝ) := by rw [← hc]; exact mul_pos (by positivity) (hA_pos v)
      exact_mod_cast this
    have hc_lt : c < (r : ℤ) := by
      have : (c : ℝ) < (r : ℝ) := by
        rw [← hc]
        exact mul_lt_of_lt_one_right (by positivity) (hA_lt_one v)
      exact_mod_cast this
    let cn : ℕ := c.toNat
    have hcn_eq : (cn : ℤ) = c := Int.toNat_of_nonneg (by omega)
    have hcn_pos : 0 < cn := by omega
    have hcn_lt : cn < r := by omega
    let g : ℕ := Nat.gcd cn r
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r hcn_pos
    let c' : ℕ := cn / g
    let r' : ℕ := r / g
    have hcop_cr : Nat.Coprime c' r' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hc'r' : c' < r' := Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_right cn r) hcn_lt
    have hc'_pos : 0 < c' := Nat.div_pos (Nat.le_of_dvd hcn_pos (Nat.gcd_dvd_left cn r)) hg_pos
    have hr'_ge2 : 2 ≤ r' := by omega
    have hr'_dvd_r : r' ∣ r := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right cn r)
    have hcop_r'b : Nat.Coprime r' b := hrcop.coprime_dvd_left hr'_dvd_r
    have hAv_eq : Aseq v = (c' : ℝ) / (r' : ℝ) := by
      have h1 : (r : ℝ) * Aseq v = (cn : ℝ) := by rw [hc, ← hcn_eq]; simp
      have h2 : cn = g * c' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left cn r)).symm
      have h3 : r = g * r' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right cn r)).symm
      have hg0 : (g : ℝ) ≠ 0 := by positivity
      have hr'0 : (r' : ℝ) ≠ 0 := by positivity
      have h2R : (cn : ℝ) = (g : ℝ) * (c' : ℝ) := by exact_mod_cast h2
      have h3R : (r : ℝ) = (g : ℝ) * (r' : ℝ) := by exact_mod_cast h3
      rw [h2R, h3R] at h1
      field_simp [hr'0]
      nlinarith [mul_left_cancel₀ hg0 (by linarith : (g : ℝ) * ((r' : ℝ) * Aseq v) = (g : ℝ) * (c' : ℝ))]
    -- By Euler's totient theorem, `m = Nat.totient r'` satisfies `1 ≤ m < r'` and `b ^ m ≡ 1 [MOD r']`.
    let m : ℕ := Nat.totient r'
    have hm_pos : 0 < m := Nat.totient_pos.mpr (by omega)
    have hm_lt : m < r' := Nat.totient_lt r' (by omega)
    have heuler : b ^ m ≡ 1 [MOD r'] := Nat.ModEq.pow_totient hcop_r'b.symm
    have hbm_ge1 : 1 ≤ b ^ m := Nat.one_le_pow m b (by omega)
    have hr'_dvd_bm : r' ∣ b ^ m - 1 := by
      have := (Nat.modEq_iff_dvd' hbm_ge1).mp heuler.symm
      exact this
    obtain ⟨s, hs⟩ := hr'_dvd_bm
    have hA_per : Aseq (v + m) = Aseq v := by
      have hstep : ∀ k : ℕ, Aseq (v + k) = Int.fract ((b : ℝ) ^ k * Aseq v) := by
        intro k
        induction k with
        | zero => simp [Int.fract_eq_self.mpr ⟨(hA_pos v).le, hA_lt_one v⟩]
        | succ k ih =>
          rw [show v + (k + 1) = v + k + 1 by omega, ← hA_fract_step, ih, pow_succ', mul_assoc]
          have hmul : (b : ℝ) * Int.fract ((b : ℝ) ^ k * Aseq v) =
              (b : ℝ) * ((b : ℝ) ^ k * Aseq v) - ((b * ⌊(b : ℝ) ^ k * Aseq v⌋ : ℤ) : ℝ) := by
            rw [Int.fract, mul_sub]; push_cast; ring
          rw [hmul, Int.fract_sub_intCast]
      rw [hstep m]
      have hdiff : (b : ℝ) ^ m * Aseq v = Aseq v + ((s * c' : ℕ) : ℝ) := by
        rw [hAv_eq]
        have hr'0 : (r' : ℝ) ≠ 0 := by positivity
        have hbmR : (b : ℝ) ^ m - 1 = (r' : ℝ) * (s : ℝ) := by
          have hnat : b ^ m = r' * s + 1 := by omega
          have : (b : ℝ) ^ m = (r' : ℝ) * (s : ℝ) + 1 := by exact_mod_cast hnat
          linarith
        field_simp [hr'0]
        push_cast
        nlinarith [hbmR]
      rw [hdiff, show ((s * c' : ℕ) : ℝ) = ((s * c' : ℤ) : ℝ) by simp,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨(hA_pos v).le, hA_lt_one v⟩]
    have hA_per_all : ∀ j : ℕ, Aseq (v + m + j) = Aseq (v + j) := by
      intro j
      induction j with
      | zero => simpa using hA_per
      | succ j ih =>
        rw [show v + m + (j + 1) = v + m + j + 1 by omega,
          show v + (j + 1) = v + j + 1 by omega,
          ← hA_fract_step, ← hA_fract_step, ih]
    have hV_per : Vseq (v + m) = Vseq v := by
      dsimp only [Vseq]
      refine tsum_congr fun j => ?_
      rw [show v + m + j + 1 = v + m + (j + 1) by omega,
        show v + j + 1 = v + (j + 1) by omega, hA_per_all (j + 1)]
    -- Subtract `z (v + m) - z v = m * Aseq v = m * c' / r'`.
    have hz_diff : ((z (v + m) : ℝ) - (z v : ℝ)) = (m : ℝ) * ((c' : ℝ) / (r' : ℝ)) := by
      rw [hz_eq (v + m), hz_eq v, hA_per, hV_per, hAv_eq]
      have hcast : ((n + (v + m) + 2 : ℕ) : ℝ) = ((n + v + 2 : ℕ) : ℝ) + (m : ℝ) := by
        push_cast; ring
      rw [hcast]
      ring
    have hr'0 : (r' : ℝ) ≠ 0 := by positivity
    have hz_int : ((z (v + m) : ℤ) - (z v : ℤ)) * (r' : ℤ) = (m * c' : ℤ) := by
      have hR : (((z (v + m) : ℤ) - (z v : ℤ)) * (r' : ℤ) : ℝ) = ((m * c' : ℤ) : ℝ) := by
        push_cast
        have := congrArg (fun x => x * (r' : ℝ)) hz_diff
        field_simp [hr'0] at this
        linarith
      exact_mod_cast hR
    have hzv_le : z v ≤ z (v + m) := by
      have hpos : (0 : ℝ) < (m : ℝ) * ((c' : ℝ) / (r' : ℝ)) := by positivity
      have : (z v : ℝ) < (z (v + m) : ℝ) := by linarith
      exact_mod_cast this.le
    have hdvd_mc : r' ∣ m * c' := by
      refine ⟨z (v + m) - z v, ?_⟩
      have : ((z (v + m) - z v : ℕ) : ℤ) = (z (v + m) : ℤ) - (z v : ℤ) := by omega
      have hnat : ((m * c' : ℕ) : ℤ) = ((r' * (z (v + m) - z v) : ℕ) : ℤ) := by
        push_cast
        rw [this]
        linarith [hz_int]
      exact_mod_cast hnat
    have hdvd_m : r' ∣ m := hcop_cr.symm.dvd_of_dvd_mul_right hdvd_mc
    have hle_m : r' ≤ m := Nat.le_of_dvd hm_pos hdvd_m
    omega
  refine ⟨Aseq 0, hA_pos 0, hA_lt_one 0, hA_irr, fun t => ?_⟩
  have hAt : Int.fract ((b : ℝ) ^ t * Aseq 0) = Aseq t := (hA_fract_pow t).symm
  have hVt : (∑' j : ℕ, Int.fract ((b : ℝ) ^ (t + j + 1) * Aseq 0) / (b : ℝ) ^ (j + 1)) = Vseq t := by
    dsimp only [Vseq]
    refine tsum_congr fun j => ?_
    rw [← hA_fract_pow (t + j + 1)]
  dsimp only
  rw [hAt, hVt]
  refine ⟨hA_pos t, ?_, z t, hz_pos t, hz_le t, hz_eq t⟩
  -- Shrinking-target avoidance: `(n + t + 2) * (1 - Aseq t) ≥ 2 + Vseq t > 2`.
  have hden : (0 : ℝ) < ((n + t + 2 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ hden]
  have hzt_le : (z t : ℝ) ≤ ((n + t : ℕ) : ℝ) := by exact_mod_cast hz_le t
  have hzt_eq := hz_eq t
  have hVt_pos := hV_pos t
  have hcast : ((n + t + 2 : ℕ) : ℝ) = ((n + t : ℕ) : ℝ) + 2 := by push_cast; ring
  nlinarith

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a177356.main := by
  intro h1 h2 b n z0 hb hn
  by_cases hnb : n < b
  · exact terminates_of_lt hnb
  · by_contra hnever
    push Not at hnever
    obtain ⟨A, hA0, hA1, hAirr, hstep⟩ :=
      exists_irrational_shift_seed (by omega : 2 ≤ b) (by omega : 1 ≤ n) hnever
    by_cases hb2 : b = 2
    · subst hb2
      exact h1 n (by omega) A hA0 hA1 hAirr hstep
    · exact h2 b n (by omega) (by omega) A hA0 hA1 hAirr hstep

end OMA.R_oeis_a177356_R8
