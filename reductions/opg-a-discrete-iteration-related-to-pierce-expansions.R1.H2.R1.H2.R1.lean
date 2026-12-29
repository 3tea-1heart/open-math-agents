import OMAReductions.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1

/-!
## Matching two adjacent quotient words

In two steps the division equation gives
  x[i+2] + (q[i+1] - 1) a = q[i+1] q[i] x[i].
Thus an even word has two integer coefficients W,T, and its incoming
and outgoing remainders x,r satisfy r + T a = W x.

For each word separately, minimize A subject to 0 < R < A and W ∣ R + T A.
H1 proves existence and uniqueness by a finite search up to W + 1 and
a small determinant argument. When W exceeds the square
of the original dividend, the minimum recovers the exact outgoing ratio.
H2 asks for a bound on the length of two adjacent words whose independently
minimized ratios match. It involves only increasing strings of integers in
one binary band. Neither an orbit nor a choice of dividend is needed to
compute the two minima.
-/

namespace OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1_H2_R1

open OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions
open OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1

/-- Every word with positive product has a unique minimizing pair, found
by testing dividends up to the product plus one. It also recovers all
compatible ratios below the square root of the product. -/
def H1 : Prop :=
  ∀ W T : ℕ, 0 < W →
    let fits (A R : ℕ) := 0 < R ∧ R < A ∧ W ∣ R + T * A
    let best (A R : ℕ) := fits A R ∧ ∀ B S, fits B S → A ≤ B
    ∃ A R, best A R ∧ A ≤ W + 1 ∧
      (∀ B S, best B S → B = A ∧ S = R) ∧
      ∀ a r, fits a r → a ^ 2 < W → r * A = R * a

/-- The second word's incoming ratio is (S + T B) / (W B).
Matching this with the first outgoing ratio R / A should force
exponential growth of at least one of the two minimal dividends. -/
def H2 : Prop :=
  let weight (q : ℕ → ℕ) : ℕ → ℕ :=
    Nat.rec 1 (fun i w => q (2*i+1) * q (2*i) * w)
  let bias (q : ℕ → ℕ) : ℕ → ℕ :=
    Nat.rec 0 (fun i t => q (2*i+1) * q (2*i) * t + (q (2*i+1) - 1))
  let minimalPair (q : ℕ → ℕ) (m A R : ℕ) :=
    let fits (B S : ℕ) := 0 < S ∧ S < B ∧ weight q m ∣ S + bias q m * B
    fits A R ∧ ∀ B S, fits B S → A ≤ B
  ∃ C : ℕ, ∀ (q : ℕ → ℕ) (m k A R B S : ℕ),
    (∀ i < 4*m, 0 < q i ∧ Nat.log 2 (q i) = k) →
    (∀ i, i+1 < 4*m → q i < q (i+1)) →
    minimalPair q m A R →
    let v := fun i => q (2*m+i)
    minimalPair v m B S →
    R * (weight v m * B) = A * (S + bias v m * B) →
    m ≤ C * Nat.log 2 (max A B)

theorem determinant_bound :
    ∀ W T a r b s : ℕ, r < a → s < b → b ≤ a → a ^ 2 < W →
      W ∣ r + T * a → W ∣ s + T * b → r * b = s * a := by
  intro W T a r b s hr hs hba hW h₁ h₂
  have h := ((Nat.modEq_zero_iff_dvd.mpr h₁).mul_right b).trans
    (by simpa only [zero_mul] using ((Nat.modEq_zero_iff_dvd.mpr h₂).mul_right a).symm :
      0 * b ≡ (s + T * b) * a [MOD W])
  rw [add_mul, add_mul, mul_right_comm T b a] at h
  apply (Nat.ModEq.add_right_cancel' _ h).eq_of_lt_of_lt
  · exact lt_of_le_of_lt (Nat.mul_le_mul hr.le hba) (by rwa [sq] at hW)
  · exact lt_of_le_of_lt (Nat.mul_le_mul (hs.le.trans hba) le_rfl) (by rwa [sq] at hW)

private theorem minimum_exists {fits : ℕ → ℕ → Prop} {a r : ℕ} (h : fits a r) :
    ∃ A R, (fits A R ∧ ∀ B S, fits B S → A ≤ B) ∧ A ≤ a := by
  classical
  have ex : ∃ B, ∃ S, fits B S := ⟨a, r, h⟩
  obtain ⟨R, hR⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex, R, ⟨hR, fun _ S hS => Nat.find_min' ex ⟨S,hS⟩⟩,
    Nat.find_min' ex ⟨r,h⟩⟩

section
variable (weight bias : (ℕ → ℕ) → ℕ → ℕ)
    (w0 : ∀ q, weight q 0 = 1) (t0 : ∀ q, bias q 0 = 0)
    (ws : ∀ q i, weight q (i+1) = q (2*i+1) * q (2*i) * weight q i)
    (ts : ∀ q i, bias q (i+1) = q (2*i+1) * q (2*i) * bias q i + (q (2*i+1) - 1))
include w0 t0 ws ts

private theorem block (q x : ℕ → ℕ) (a m : ℕ)
    (step : ∀ i < 2*m, q i * x i + x (i+1) = a)
    (pos : ∀ i < 2*m, 0 < q i)
    (inc : ∀ i, i+1 < 2*m → q i < q (i+1)) :
    x (2*m) + bias q m * a = weight q m * x 0 ∧ 2^m ≤ weight q m := by
  induction m with
  | zero => simp [t0, w0]
  | succ m ih =>
    obtain ⟨he, hw⟩ := ih (fun i hi => step i (by omega)) (fun i hi => pos i (by omega))
      (fun i hi => inc i (by omega))
    have hp := pos (2*m) (by omega)
    have hi := inc (2*m) (by omega)
    have hj : q (2*m+1) - 1 + 1 = q (2*m+1) := by omega
    have h0 := step (2*m) (by omega)
    have h1 := step (2*m+1) (by omega)
    constructor
    · rw [ts, ws, show 2*(m+1) = 2*m+1+1 by omega]
      have aux : x (2*m+1+1) + (q (2*m+1) - 1) * a = q (2*m+1) * (q (2*m) * x (2*m)) := by
        linear_combination (q (2*m+1)) * h0.symm + h1 + a * hj
      rw [add_mul, add_comm (_ * _ * _ * a), ← add_assoc, aux, mul_assoc _ (weight q m), ← he]
      ring
    · rw [ws, pow_succ']
      exact Nat.mul_le_mul (by simpa using Nat.mul_le_mul (show 2 ≤ q (2*m+1) by omega) hp) hw


private theorem recover (rigid : H1) (q x : ℕ → ℕ) (a m : ℕ)
    (large : a^2 < 2^m)
    (step : ∀ i < 2*m, q i * x i + x (i+1) = a)
    (pos : ∀ i < 2*m, 0 < q i)
    (inc : ∀ i, i+1 < 2*m → q i < q (i+1))
    (hr : 0 < x (2*m)) (ha : x (2*m) < a) :
    let fits (A R : ℕ) := 0 < R ∧ R < A ∧ weight q m ∣ R + bias q m * A
    ∃ A R, (fits A R ∧ ∀ B S, fits B S → A ≤ B) ∧ A ≤ a ∧ x (2*m) * A = R * a ∧
      x 0 * (weight q m * A) = (R + bias q m * A) * a := by
  intro fits
  obtain ⟨he, hw⟩ := block weight bias w0 t0 ws ts q x a m step pos inc
  have hfit : fits a (x (2*m)) := ⟨hr, ha, x 0, he⟩
  obtain ⟨A,R,hmin,_,_,ratio⟩ := rigid (weight q m) (bias q m) (lt_of_le_of_lt (Nat.zero_le _) (large.trans_le hw))
  have hrA := ratio a _ hfit (large.trans_le hw)
  refine ⟨A,R,hmin,hmin.2 a _ hfit,hrA,?_⟩
  calc
    x 0 * (weight q m * A) = (weight q m * x 0) * A := by ring
    _ = (R + bias q m * A) * a := by rw [← he, add_mul, hrA]; ring

end

theorem canonical_pair : H1 := by
  intro W T hw fits best
  let t := T * (W+1)
  have ht : t % W < W := Nat.mod_lt _ hw
  have candidate : fits (W+1) (W - t % W) := by
    refine ⟨by omega, by omega, t / W + 1, ?_⟩
    change W - t % W + t = W * (t / W + 1)
    rw [mul_add, mul_one]
    have := Nat.div_add_mod t W
    omega
  obtain ⟨A,R,hmin,hA⟩ := minimum_exists (fits := fits) candidate
  refine ⟨A,R,hmin,hA,?_,?_⟩
  · intro B S hS
    have eq := le_antisymm (hS.2 A R hmin.1) (hmin.2 B S hS.1)
    subst B
    refine ⟨rfl, ?_⟩
    have h := (Nat.modEq_zero_iff_dvd.mpr hS.1.2.2).trans
      (Nat.modEq_zero_iff_dvd.mpr hmin.1.2.2).symm
    have hr := hmin.1.1
    have hs := hS.1.1
    have hr' := hmin.1.2.1
    have hs' := hS.1.2.1
    have h' : S - 1 ≡ R - 1 [MOD W] := by
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel hs, Nat.sub_add_cancel hr]
      exact Nat.ModEq.add_right_cancel' _ h
    have := h'.eq_of_lt_of_lt (by omega) (by omega)
    omega
  · intro a r hfit hsmall
    exact determinant_bound _ _ _ _ _ _ hfit.2.1 hmin.1.2.1 (hmin.2 a r hfit)
      hsmall hfit.2.2 hmin.1.2.2

theorem main : H1 → H2 → OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1.H2 := by
  intro rigid hsep
  let weight (q : ℕ → ℕ) : ℕ → ℕ :=
    Nat.rec 1 (fun i w => q (2*i+1) * q (2*i) * w)
  let bias (q : ℕ → ℕ) : ℕ → ℕ :=
    Nat.rec 0 (fun i t => q (2*i+1) * q (2*i) * t + (q (2*i+1) - 1))
  obtain ⟨C,sep⟩ := hsep
  have extractPair := recover weight bias (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) rigid
  refine ⟨4 * (C + 2) + 8, ?_⟩
  intro a b u length k hb hba _ hlen
  let x := fun i : ℕ => ((a % ·)^[u+i]) b
  let q := fun i : ℕ => a / x i
  intro _ hband _
  have L : 0 < Nat.log 2 a := Nat.log_pos (by decide) (by omega)
  let m := (C + 2) * Nat.log 2 a + 2
  by_contra! hlong
  have hsize : 4*m < length := by
    dsimp [m]
    rw [add_mul, mul_assoc] at hlong
    omega
  have large : a ^ 2 < 2 ^ m := by
    calc
      a ^ 2 < (2 ^ (Nat.log 2 a + 1)) ^ 2 :=
        Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a) (by decide)
      _ = 2 ^ ((Nat.log 2 a + 1) * 2) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by dsimp [m]; rw [add_mul C]; omega)
  have xp (i : ℕ) (hi : i ≤ 4*m) : 0 < x i := remainder_pos a b _ (by omega)
  have xlt (i : ℕ) (hi : i ≤ 4*m) : x i < a := by
    have all (j : ℕ) (hj : j < pierceLength a b) : ((a % ·)^[j]) b < a := by
      induction j with
      | zero => exact hba
      | succ j ih =>
        rw [remainder_succ]
        exact (Nat.mod_lt _ (remainder_pos a b j (by omega))).trans (ih (by omega))
    exact all (u+i) (by omega)
  have pos (i : ℕ) (hi : i < 4*m) : 0 < q i :=
    Nat.div_pos (xlt i hi.le).le (xp i hi.le)
  have step (i : ℕ) : q i * x i + x (i+1) = a := by
    dsimp [q,x]
    rw [← Nat.add_assoc, remainder_succ, mul_comm]
    exact Nat.div_add_mod _ _
  have inc (i : ℕ) (hi : i+1 < 4*m) : q i < q (i+1) := by
    have h : x (i+1) < x i := by
      change ((a % ·)^[u+i.succ]) b < x i
      rw [Nat.add_succ, remainder_succ]
      exact Nat.mod_lt _ (xp i (by omega))
    apply (Nat.le_div_iff_mul_le (xp (i+1) hi.le)).mpr
    rw [Nat.succ_mul]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left (q i) h.le) _).trans_eq (step i)
  obtain ⟨A,R,hA,hAa,hr,_⟩ := extractPair q x a m large (fun i _ => step i)
    (fun i hi => pos i (by omega)) (fun i hi => inc i (by omega))
    (xp _ (by omega)) (xlt _ (by omega))
  let v := fun i => q (2*m+i)
  let y := fun i => x (2*m+i)
  obtain ⟨B,S,hB,hBa,_,hs⟩ := extractPair v y a m large
    (fun i _ => step (2*m+i)) (fun i hi => pos _ (by omega))
    (fun i hi => inc (2*m+i) (by omega)) (xp _ (by omega)) (xlt _ (by omega))
  have glue : R * (weight v m * B) = A * (S + bias v m * B) := by
    apply Nat.mul_right_cancel (show 0 < a by omega)
    change x (2*m) * (weight v m * B) = (S + bias v m * B) * a at hs
    rw [mul_assoc A, ← hs, mul_right_comm R, ← hr]
    ring
  have bound := sep q m k A R B S
    (fun i hi => ⟨pos i hi, hband i (by omega)⟩) inc hA hB glue
  have hle := bound.trans (Nat.mul_le_mul_left C (Nat.log_mono_right (max_le hAa hBa)))
  dsimp [m] at hle
  rw [add_mul] at hle
  omega

end OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1_H2_R1

