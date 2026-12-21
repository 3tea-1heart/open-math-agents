import OMAReductions.R_oeis_a261878_R1

-- Reduction oeis-a261878.R1.H3.R1 of step oeis-a261878.R1.H3
-- Credit: @para1lel
-- Source: Zhi-Wei Sun, OEIS A261878. Original Lean statement by Sudharsan Rajendiran.
-- Parent reduction by @perturbedmuffin.

namespace OMA.R_oeis_a261878_R1_H3_R1

open Finset
open OMA.S_oeis_a261878

/- For each fixed right length R the tests below are finite. Indeed 1 ≤ L < R,
   a divides R-L, and w ≤ f w < ((R-1)!)². The linear inequality bounds m.
   All tests are integral and the divisibilities can be checked before trying m.
   The unbounded part of the problem is still to rule out solutions as R varies. -/

/-- Ordinary harmonic powers, restricted to surviving pairs of intervals. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
  let f := fun i : ℕ => i
  ∀ u v w z : ℕ, 1 ≤ u → u ≤ v → v < w → w ≤ z →
    let I := Icc u v
    let J := Icc w z
    let L := v+1-u
    let R := z+1-w
    let P := ∏ i ∈ I, f i
    let Q := ∏ j ∈ J, f j
    6 ≤ R → L < R →
    f w ^ (R-L) < (z-w).factorial^2 →
    L * (f w)^m ≤ R * (f v)^m →
    L * m * (f w - f v) ≤ (R-L) * f v →
    P ∣ Q * (v-u).factorial^2 → Q ∣ P * (z-w).factorial^2 →
    (∀ i ∈ I, f i ∣ Q * ((i-u).factorial * (v-i).factorial)) →
    (∀ j ∈ J, f j ∣ P * ((j-w).factorial * (z-j).factorial)) →
    (∑ i ∈ I, (Q * ∏ k ∈ I.erase i, f k)^m) ≠
      ∑ j ∈ J, (P * ∏ k ∈ J.erase j, f k)^m

/-- Primitive progressions with step at least two. -/
def H2 : Prop :=
  ∀ a b m : ℕ, 2 ≤ a → b < a → 2 ≤ m → Nat.gcd a b = 1 →
  let f := fun i => a*i-b
  ∀ u v w z : ℕ, 1 ≤ u → u ≤ v → v < w → w ≤ z →
    let I := Icc u v
    let J := Icc w z
    let L := v+1-u
    let R := z+1-w
    let P := ∏ i ∈ I, f i
    let Q := ∏ j ∈ J, f j
    6 ≤ R → L < R → a ∣ R-L →
    f w ^ (R-L) < (z-w).factorial^2 →
    L * (f w)^m ≤ R * (f v)^m →
    L * m * (f w - f v) ≤ (R-L) * f v →
    P ∣ Q * (v-u).factorial^2 → Q ∣ P * (z-w).factorial^2 →
    (∀ i ∈ I, f i ∣ Q * ((i-u).factorial * (v-i).factorial)) →
    (∀ j ∈ J, f j ∣ P * ((j-w).factorial * (z-j).factorial)) →
    (∑ i ∈ I, (Q * ∏ k ∈ I.erase i, f k)^m) ≠
      ∑ j ∈ J, (P * ∏ k ∈ J.erase j, f k)^m

section
variable {f : ℕ → ℕ} {a m u v w z j P M : ℕ}

/-- Cancel an endpoint against the distinguished term, replacing it by the distance. -/
private lemma distance_dvd {t d k : ℕ} (hc : (f j).Coprime a)
    (hs : f j = f t + a * d ∨ f t = f j + a * d)
    (h : f j ∣ f t * k) : f j ∣ d * k := by
  apply hc.dvd_of_dvd_mul_left
  rw [← mul_assoc]
  rcases hs with hs | hs
  · have g := Nat.dvd_sub (dvd_mul_right (f j) k) h
    rwa [← Nat.sub_mul, hs, Nat.add_sub_cancel_left, ← hs] at g
  · have g := Nat.dvd_sub h (dvd_mul_right (f j) k)
    rwa [← Nat.sub_mul, hs, Nat.add_sub_cancel_left] at g

/-- The product of all the distances to j is the product of two factorials. -/
private lemma trim_dvd
    (hs : ∀ i t : ℕ, 1 ≤ i → i ≤ t → f t = f i + a * (t - i))
    (hc : (f j).Coprime a)
    (hw : 1 ≤ w) (hwj : w ≤ j) (hjz : j ≤ z)
    (h : f j ∣ P * ∏ t ∈ (Icc w z).erase j, f t) :
    f j ∣ P * ((j - w).factorial * (z - j).factorial) := by
  induction r : z - w generalizing w z P with
  | zero =>
    obtain rfl : w = j := by omega
    obtain rfl : z = w := by omega
    simpa using h
  | succ r ih =>
    by_cases hh : w < j
    · have e : (Icc w z).erase j = insert w ((Icc (w+1) z).erase j) := by
        ext x
        simp
        omega
      rw [e, prod_insert (by simp), mul_left_comm] at h
      have d := distance_dvd hc (Or.inl (hs w j hw hwj)) h
      rw [← mul_assoc, mul_comm _ P] at d
      have g := ih (P := P * (j-w)) (w := w+1) (z := z) (by omega) (by omega) hjz d (by omega)
      rw [show j-w = (j-(w+1))+1 by omega, Nat.factorial_succ]
      rw [show j-w = (j-(w+1))+1 by omega] at g
      simpa only [mul_assoc] using g
    · have e : (Icc w z).erase j = insert z ((Icc w (z-1)).erase j) := by
        ext x
        simp
        omega
      rw [e, prod_insert (by simp; omega), mul_left_comm] at h
      have d := distance_dvd hc (Or.inr (hs j z (by omega) hjz)) h
      rw [← mul_assoc, mul_comm _ P] at d
      have g := ih (P := P * (z-j)) (w := w) (z := z-1) hw hwj (by omega) d (by omega)
      rw [show z-j = (z-1-j)+1 by omega, Nat.factorial_succ]
      rw [show z-j = (z-1-j)+1 by omega] at g
      convert g using 1
      ring

/-- Two overlapping intervals of length r each divide M times (r-1)!.
Multiplying by their missing endpoints and subtracting recovers length r+1. -/
private lemma lift_dvd
    (hs : ∀ i t : ℕ, 1 ≤ i → i ≤ t → f t = f i + a * (t - i))
    (hc : ∀ i, 1 ≤ i → (f i).Coprime a)
    (hw : 1 ≤ w) (hwz : w ≤ z) (h : ∀ i ∈ Icc w z, f i ∣ M) :
    (∏ t ∈ Icc w z, f t) ∣ M * (z - w).factorial := by
  induction hrange : z - w generalizing w z with
  | zero =>
    obtain rfl : z = w := by omega
    simpa using h z (by simp)
  | succ r ih =>
    have hl := ih (w := w+1) (z := z) (by omega) (by omega)
      (fun i hi => h i (by simp at hi ⊢; omega)) (by omega)
    have hr := ih (w := w) (z := z-1) hw (by omega)
      (fun i hi => h i (by simp at hi ⊢; omega)) (by omega)
    have dl : (∏ t ∈ Icc w z, f t) ∣ f w * (M * r.factorial) := by
      rw [show Icc w z = insert w (Icc (w+1) z) by ext x; simp; omega,
        prod_insert (by simp)]
      exact mul_dvd_mul_left _ hl
    have dr : (∏ t ∈ Icc w z, f t) ∣ f z * (M * r.factorial) := by
      rw [show Icc w z = insert z (Icc w (z-1)) by ext x; simp; omega,
        prod_insert (by simp; omega)]
      exact mul_dvd_mul_left _ hr
    have d := Nat.dvd_sub dr dl
    rw [← Nat.sub_mul, hs w z hw hwz, Nat.add_sub_cancel_left, hrange, mul_assoc] at d
    have cp : (∏ t ∈ Icc w z, f t).Coprime a :=
      Nat.Coprime.prod_left fun i hi => hc i (hw.trans (mem_Icc.mp hi).1)
    rw [Nat.factorial_succ, mul_left_comm]
    exact cp.dvd_of_dvd_mul_left d

/-- Clear the denominators with the product of the opposite interval included. -/
private lemma clear_sum (s : Finset ℕ) (M m : ℕ) (hp : ∀ i ∈ s, 0 < f i) :
    ((∑ i ∈ s, (M * ∏ t ∈ s.erase i, f t)^m : ℕ) : ℚ) =
    (∑ i ∈ s, (1 : ℚ) / (f i : ℚ)^m) * ((M * ∏ t ∈ s, f t : ℕ) : ℚ)^m := by
  rw [Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hn : (f i : ℚ) ≠ 0 := by exact_mod_cast (hp i hi).ne'
  rw [← prod_erase_mul s f hi, ← mul_assoc, Nat.cast_pow, Nat.cast_mul (M * _), mul_pow]
  field_simp

private lemma cross_terms {s t : Finset ℕ}
    (hs : ∀ i ∈ s, 0 < f i) (ht : ∀ i ∈ t, 0 < f i)
    (he : (∑ i ∈ s, (1 : ℚ) / (f i : ℚ)^m) = ∑ i ∈ t, (1 : ℚ) / (f i : ℚ)^m) :
    (∑ i ∈ s, ((∏ k ∈ t, f k) * ∏ k ∈ s.erase i, f k)^m) =
      ∑ i ∈ t, ((∏ k ∈ s, f k) * ∏ k ∈ t.erase i, f k)^m := by
  apply Nat.cast_injective (R := ℚ)
  rw [clear_sum s _ _ hs, clear_sum t _ _ ht, he, mul_comm (∏ k ∈ t, f k)]

private lemma isolate {s t : Finset ℕ} (hm : m ≠ 0) (hj : j ∈ t)
    (he : (∑ i ∈ s, ((∏ k ∈ t, f k) * ∏ k ∈ s.erase i, f k)^m) =
      ∑ i ∈ t, ((∏ k ∈ s, f k) * ∏ k ∈ t.erase i, f k)^m) :
    f j ∣ (∏ k ∈ s, f k) * ∏ k ∈ t.erase j, f k := by
  have h : (f j)^m ∣ ∑ i ∈ t, ((∏ k ∈ s, f k) * ∏ k ∈ t.erase i, f k)^m := by
    rw [← he]
    exact dvd_sum fun _ _ =>
      pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left (dvd_prod_of_mem f hj) _) _
  rw [← sum_erase_add _ _ hj] at h
  have h' : (f j)^m ∣ ∑ i ∈ t.erase j, ((∏ k ∈ s, f k) * ∏ k ∈ t.erase i, f k)^m := by
    refine dvd_sum fun i hi => pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right ?_ _) _
    exact dvd_prod_of_mem f (mem_erase.mpr ⟨(mem_erase.mp hi).1.symm, hj⟩)
  exact (Nat.pow_dvd_pow_iff hm).mp ((Nat.dvd_add_right h').mp h)

/-- All summands become the same unit modulo the common difference. -/
private lemma scale_mod {s : Finset ℕ} (m M : ℕ)
    (hs : ∀ i t : ℕ, 1 ≤ i → i ≤ t → f t = f i + a * (t - i))
    (hu : ∀ i ∈ s, 1 ≤ i) :
    (f 1)^m * (∑ i ∈ s, (M * ∏ k ∈ s.erase i, f k)^m) ≡
      (M * ∏ k ∈ s, f k)^m * s.card [MOD a] := by
  rw [mul_sum, mul_comm _ s.card, ← smul_eq_mul, ← sum_const]
  refine Nat.ModEq.sum fun i hi => ?_
  have h : f 1 ≡ f i [MOD a] := by
    rw [hs 1 i le_rfl (hu i hi)]
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
      (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _)
  rw [← mul_pow, ← prod_erase_mul s f hi, ← mul_assoc M _ (f i), mul_comm (f 1)]
  exact (h.mul_left _).pow _

private lemma width_mod {s t : Finset ℕ}
    (hs : ∀ i k : ℕ, 1 ≤ i → i ≤ k → f k = f i + a * (k - i))
    (hc : ∀ i, 1 ≤ i → (f i).Coprime a)
    (hu : ∀ i ∈ s, 1 ≤ i) (hw : ∀ i ∈ t, 1 ≤ i)
    (he : (∑ i ∈ s, ((∏ k ∈ t, f k) * ∏ k ∈ s.erase i, f k)^m) =
      ∑ i ∈ t, ((∏ k ∈ s, f k) * ∏ k ∈ t.erase i, f k)^m) :
    s.card ≡ t.card [MOD a] := by
  have l := scale_mod m (∏ k ∈ t, f k) hs hu
  have r := scale_mod m (∏ k ∈ s, f k) hs hw
  rw [he, mul_comm (∏ k ∈ t, f k)] at l
  have ls : (∏ k ∈ s, f k).Coprime a :=
    Nat.Coprime.prod_left fun i hi => hc _ (hu i hi)
  have rt : (∏ k ∈ t, f k).Coprime a :=
    Nat.Coprime.prod_left fun i hi => hc _ (hw i hi)
  exact Nat.ModEq.cancel_left_of_coprime ((ls.mul_left rt).pow_left m).symm.gcd_eq_one
    (l.symm.trans r)

private lemma width_le {s t : Finset ℕ} {x y : ℕ}
    (hp : ∀ i ∈ s, 0 < f i) (hx : 0 < x) (hy : 0 < y)
    (hl : ∀ i ∈ s, f i ≤ x) (hr : ∀ i ∈ t, y ≤ f i)
    (he : (∑ i ∈ s, (1 : ℚ) / (f i : ℚ)^m) = ∑ i ∈ t, (1 : ℚ) / (f i : ℚ)^m) :
    s.card * y^m ≤ t.card * x^m := by
  have bound : (∑ _i ∈ s, (1 : ℚ) / (x : ℚ)^m) ≤ ∑ _i ∈ t, (1 : ℚ) / (y : ℚ)^m := by
    refine le_trans (b := ∑ i ∈ s, (1 : ℚ) / (f i : ℚ)^m) ?_ ?_
    · refine sum_le_sum fun i hi => one_div_le_one_div_of_le ?_ ?_
      · exact_mod_cast pow_pos (hp i hi) m
      · exact_mod_cast Nat.pow_le_pow_left (hl i hi) m
    · rw [he]
      refine sum_le_sum fun i hi => one_div_le_one_div_of_le ?_ ?_
      · exact_mod_cast pow_pos hy m
      · exact_mod_cast Nat.pow_le_pow_left (hr i hi) m
  simp only [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one] at bound
  have g := (div_le_div_iff₀ (by positivity) (by positivity)).mp bound
  exact_mod_cast g

private lemma power_linear_bound (x d m : ℕ) :
    x^m * (x + m*d) ≤ x * (x+d)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = x^m * (x * (x+(m+1)*d)) := by rw [pow_succ, mul_assoc]
      _ ≤ x^m * ((x+m*d)*(x+d)) := by
        apply Nat.mul_le_mul_left
        nlinarith [Nat.zero_le (m*d*d)]
      _ = x^m * (x+m*d) * (x+d) := by rw [mul_assoc]
      _ ≤ x * (x+d)^m * (x+d) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, mul_assoc]

private lemma exponent_bound {x y L R : ℕ} (hx : 0 < x)
    (hy : x < y) (hl : 0 < L) (hm : m ≠ 0)
    (hb : L * y^m ≤ R * x^m) :
    L < R ∧ L * m * (y - x) ≤ (R - L) * x := by
  have lt : L < R := by
    have h := (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hy hm) hl).trans_le hb
    exact lt_of_mul_lt_mul_right h (Nat.zero_le _)
  have h := power_linear_bound x (y-x) m
  rw [Nat.add_sub_of_le hy.le] at h
  have g : x^m * (L * (x+m*(y-x))) ≤ x^m * (R*x) := by
    calc
      _ = L * (x^m * (x+m*(y-x))) := by ring
      _ ≤ L * (x * y^m) := Nat.mul_le_mul_left _ h
      _ = x * (L * y^m) := by ring
      _ ≤ x * (R * x^m) := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  have e := Nat.le_of_mul_le_mul_left g (pow_pos hx _)
  rw [mul_add, ← mul_assoc L m] at e
  rw [Nat.sub_mul]
  exact ⟨lt, by omega⟩

private lemma product_bound {s t : Finset ℕ} {x y A : ℕ}
    (hy : x < y)
    (hl : ∀ i ∈ s, f i ≤ x) (hr : ∀ i ∈ t, y ≤ f i)
    (hs : 0 < s.card) (hst : s.card < t.card)
    (hd : (∏ i ∈ t, f i) ∣ (∏ i ∈ s, f i) * A)
    (hA : 0 < A) (hps : ∀ i ∈ s, 0 < f i) :
    y^(t.card - s.card) < A := by
  have h1 : (∏ i ∈ s, f i) ≤ x^s.card := by
    simpa only [prod_const] using prod_le_prod' (s := s) (g := fun _ => x) hl
  have h2 : y^t.card ≤ ∏ i ∈ t, f i := by
    simpa only [prod_const] using prod_le_prod' (s := t) (f := fun _ => y) hr
  have r : y^s.card * y^(t.card - s.card) < y^s.card * A := by
    rw [← pow_add, Nat.add_sub_of_le hst.le]
    calc
      _ ≤ ∏ i ∈ t, f i := h2
      _ ≤ (∏ i ∈ s, f i) * A := Nat.le_of_dvd (Nat.mul_pos (prod_pos hps) hA) hd
      _ < _ := Nat.mul_lt_mul_of_pos_right
        (h1.trans_lt (Nat.pow_lt_pow_left hy hs.ne')) hA
  exact lt_of_mul_lt_mul_left r (Nat.zero_le _)

private lemma interval_dvd
    (hs : ∀ i k : ℕ, 1 ≤ i → i ≤ k → f k = f i + a * (k - i))
    (hc : ∀ i, 1 ≤ i → (f i).Coprime a)
    (hw : 1 ≤ w) (hwz : w ≤ z)
    (h : ∀ j ∈ Icc w z, f j ∣ P * ∏ k ∈ (Icc w z).erase j, f k) :
    (∏ k ∈ Icc w z, f k) ∣ P * (z - w).factorial^2 ∧
      ∀ j ∈ Icc w z, f j ∣ P * ((j - w).factorial * (z - j).factorial) := by
  have d : ∀ j ∈ Icc w z, f j ∣ P * ((j-w).factorial * (z-j).factorial) := by
    intro j hj
    obtain ⟨hwj, hjz⟩ := mem_Icc.mp hj
    exact trim_dvd hs (hc _ (hw.trans hwj)) hw hwj hjz (h j hj)
  refine ⟨?_, d⟩
  rw [pow_two, ← mul_assoc]
  apply lift_dvd hs hc hw hwz
  intro j hj
  apply dvd_trans (d j hj)
  apply mul_dvd_mul_left
  have e := Nat.factorial_mul_factorial_dvd_factorial_add (j-w) (z-j)
  rw [show j-w + (z-j) = z-w by simp at hj; omega] at e
  exact e

private lemma ap_facts {b : ℕ} (hb : b < a) (hg : Nat.gcd a b = 1) :
    let g := fun i => a * i - b
    (∀ i, 1 ≤ i → i ≤ g i) ∧
    (∀ i k, 1 ≤ i → i ≤ k → g k = g i + a * (k - i)) ∧
    (∀ i, 1 ≤ i → (g i).Coprime a) := by
  dsimp only
  refine ⟨fun i hi => ?_, fun i k hi hik => ?_, fun i hi => ?_⟩
  · have h := Nat.mul_le_mul_right (i-1) (show 1 ≤ a by omega)
    rw [one_mul, Nat.mul_sub_left_distrib, mul_one] at h
    have g := Nat.mul_le_mul_left a hi
    rw [mul_one] at g
    omega
  · have h := Nat.mul_le_mul_left a hi
    rw [mul_one] at h
    have g := Nat.mul_le_mul_left a hik
    rw [Nat.mul_sub_left_distrib]
    omega
  · have h := Nat.mul_le_mul_left a hi
    rw [mul_one] at h
    have ha := Nat.gcd_dvd_right (a * i - b) a
    have db := Nat.dvd_sub (dvd_mul_of_dvd_left ha i) (Nat.gcd_dvd_left (a * i - b) a)
    rw [Nat.sub_sub_self (by omega : b ≤ a * i)] at db
    exact Nat.eq_one_of_dvd_one (hg ▸ Nat.dvd_gcd ha db)

set_option maxHeartbeats 1500000 in
private lemma small_table :
    ∀ R : Fin 6, ∀ L : Fin R.val, 0 < L.val → L.val ≤ 3 →
    ∀ a : Fin (R.val - L.val + 1), ∀ b : Fin a.val, ∀ w : Fin 36,
    ((a.val * w.val - b.val) ^ (R.val-L.val) < (R.val-1).factorial ^ 2) →
    ∀ v : Fin w.val, L.val ≤ v.val →
      ¬ (∏ k ∈ Icc w.val (w.val + R.val - 1), (a.val * k - b.val)) ∣
        (∏ k ∈ Icc (v.val+1-L.val) v.val, (a.val * k - b.val)) * (R.val-1).factorial^2 := by
  decide +kernel

set_option maxHeartbeats 1400000 in
private lemma four_five :
    ∀ w : Fin 576, ∀ d : Fin (w.val / 9 + 1), 0 < d.val →
    let v := w.val - d.val
    4 ≤ v →
      ¬ w.val * (w.val+1) * (w.val+2) * (w.val+3) * (w.val+4) ∣
        (v-3) * (v-2) * (v-1) * v * 576 := by
  decide +kernel

private lemma exclude_four_five (huv : 4 ≤ v) (hvw : v < w) (hw : w < 576)
    (hd : 8 * (w - v) ≤ v)
    (hq : (∏ k ∈ Icc w (w+4), k) ∣ (∏ k ∈ Icc (v-3) v, k) * 576) : False := by
  have d := four_five ⟨w, hw⟩ ⟨w-v, by dsimp; omega⟩ (by dsimp; omega)
  dsimp only at d
  rw [Nat.sub_sub_self hvw.le] at d
  have left : (∏ k ∈ Icc (v-3) v, k) = (v-3) * (v-2) * (v-1) * v := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 3 ≤ v by omega)
    rw [show v = n+3 by omega]
    simp only [Nat.add_sub_cancel, show n+3-2 = n+1 by omega, show n+3-1 = n+2 by omega]
    rw [prod_Icc_succ_top (by omega), prod_Icc_succ_top (by omega),
      prod_Icc_succ_top (by omega)]
    simp
  rw [left, prod_Icc_succ_top (by omega), prod_Icc_succ_top (by omega),
    prod_Icc_succ_top (by omega), prod_Icc_succ_top (by omega)] at hq
  exact d huv (by simpa using hq)

private lemma exclude_short {b : ℕ}
    (hb : b < a) (hu : 1 ≤ u) (huv : u ≤ v) (hvw : v < w) (hwz : w ≤ z)
    (hw : w ≤ a*w-b)
    (lt : v+1-u < z+1-w) (hd : a ∣ z+1-w-(v+1-u))
    (hbnd : (a*w-b)^(z+1-w-(v+1-u)) < (z-w).factorial^2)
    (he : (v+1-u)*m*(a*w-b-(a*v-b)) ≤ (z+1-w-(v+1-u))*(a*v-b))
    (hm : 2 ≤ m)
    (hq : (∏ k ∈ Icc w z, (a*k-b)) ∣ (∏ k ∈ Icc u v, (a*k-b)) * (z-w).factorial^2) :
    6 ≤ z+1-w := by
  by_contra! h
  have hsmall : (z-w).factorial^2 ≤ 576 := by
    have e : (z-w).factorial ≤ Nat.factorial 4 := Nat.factorial_le (by omega)
    exact Nat.pow_le_pow_left e 2
  have hw' := Nat.le_self_pow (by omega : z+1-w-(v+1-u) ≠ 0) (a*w-b)
  have ha := Nat.le_of_dvd (by omega : 0 < z+1-w-(v+1-u)) hd
  by_cases hl : v+1-u ≤ 3
  · have hw36 : w < 36 := by
      by_cases hh : z-w ≤ 3
      · have e : (z-w).factorial^2 ≤ 36 :=
          Nat.pow_le_pow_left (show (z-w).factorial ≤ Nat.factorial 3 from Nat.factorial_le hh) 2
        omega
      · have e := Nat.pow_le_pow_right (show 0 < a*w-b by omega)
          (show 2 ≤ z+1-w-(v+1-u) by omega)
        by_contra! h36
        have lo := Nat.pow_le_pow_left (show 36 ≤ a*w-b by omega) 2
        omega
    have ht := small_table ⟨z+1-w, h⟩ ⟨v+1-u, lt⟩ (by dsimp; omega) hl
      ⟨a, by dsimp; omega⟩ ⟨b, hb⟩ ⟨w, hw36⟩
    dsimp only at ht
    rw [show z+1-w-1 = z-w by omega, show w+(z+1-w)-1 = z by omega] at ht
    have d := ht hbnd ⟨v, hvw⟩ (by dsimp; omega)
    dsimp only at d
    rw [show v+1-(v+1-u) = u by omega] at d
    exact d hq
  · have hL : v+1-u = 4 := by omega
    have hR : z+1-w = 5 := by omega
    rw [show a = 1 by omega, show b = 0 by omega, hL, hR] at he
    simp only [one_mul, Nat.sub_zero, show 5-4 = 1 by rfl] at he
    have g := Nat.mul_le_mul_right (w-v) (show 8 ≤ 4*m by omega)
    apply exclude_four_five (show 4 ≤ v by omega) hvw (by omega) (g.trans he)
    rw [show a = 1 by omega, show b = 0 by omega,
      show z-w = 4 by omega, show z = w+4 by omega, show u = v-3 by omega] at hq
    simpa only [one_mul, Nat.sub_zero, show (Nat.factorial 4)^2 = 576 by decide] using hq


private lemma sum_as_nat {b : ℕ} (hb : b < a) (hu : 1 ≤ u) (v m : ℕ) :
    S a b m u v = ∑ i ∈ Icc u v, (1 : ℚ) / ((a*i-b : ℕ) : ℚ)^m := by
  refine sum_congr rfl fun i hi => ?_
  have h := Nat.mul_le_mul_left a (hu.trans (mem_Icc.mp hi).1)
  rw [mul_one] at h
  rw [Nat.cast_sub (hb.le.trans h), Nat.cast_mul]

end

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a261878_R1.H3 := by
  intro h1 h2 a b m hb hm hg u v w z hu huv hvw hwz he
  let f := fun i : ℕ => a*i-b
  have hv := hu.trans huv
  have hw := hv.trans hvw.le
  have hI : ∀ i ∈ Icc u v, 1 ≤ i := fun i hi => hu.trans (mem_Icc.mp hi).1
  have hJ : ∀ j ∈ Icc w z, 1 ≤ j := fun j hj => hw.trans (mem_Icc.mp hj).1
  obtain ⟨hp, hs, hc⟩ := ap_facts hb hg
  change ∀ i k : ℕ, 1 ≤ i → i ≤ k → f k = f i + a*(k-i) at hs
  have hpi : ∀ i ∈ Icc u v, 0 < f i :=
    fun i hi => (hI i hi).trans (hp i (hI i hi))
  have hpj : ∀ j ∈ Icc w z, 0 < f j :=
    fun j hj => (hJ j hj).trans (hp j (hJ j hj))
  have hx : 0 < f v := hv.trans (hp v hv)
  have hy : f v < f w := by
    have h := Nat.mul_pos (show 0 < a by omega) (show 0 < w-v by omega)
    rw [hs v w hv hvw.le]
    exact Nat.lt_add_of_pos_right h
  have hl : ∀ i ∈ Icc u v, f i ≤ f v := by
    intro i hi
    rw [hs i v (hI _ hi) (mem_Icc.mp hi).2]
    exact Nat.le_add_right _ _
  have hr : ∀ j ∈ Icc w z, f w ≤ f j := by
    intro j hj
    rw [hs w j hw (mem_Icc.mp hj).1]
    exact Nat.le_add_right _ _
  rw [sum_as_nat hb hu, sum_as_nat hb hw] at he
  have hcross := cross_terms hpi hpj he
  have hm0 : m ≠ 0 := by omega
  have hdivI := interval_dvd hs hc hu huv (fun _ hi => isolate hm0 hi hcross.symm)
  have hdivJ := interval_dvd hs hc hw hwz (fun _ hj => isolate hm0 hj hcross)
  have hcI : 0 < (Icc u v).card := by rw [Nat.card_Icc]; omega
  have hwidth := width_le hpi hx (hx.trans hy) hl hr he
  obtain ⟨hlt, hexp⟩ := exponent_bound hx hy hcI hm0 hwidth
  have hstep := (Nat.modEq_iff_dvd' hlt.le).mp (width_mod hs hc hI hJ hcross)
  have hsize := product_bound hy hl hr hcI hlt hdivJ.1
    (pow_pos (Nat.factorial_pos _) _) hpi
  simp only [Nat.card_Icc] at hlt hstep hexp hsize hwidth
  have hR := exclude_short hb hu huv hvw hwz (hp w hw) hlt hstep hsize hexp hm hdivJ.1
  rcases lt_or_ge a 2 with ha | ha
  · have ha' : a = 1 := by omega
    have hb' : b = 0 := by omega
    subst a b
    simp only [f, one_mul, Nat.sub_zero] at hsize hwidth hexp hdivI hdivJ hcross
    exact h1 m hm u v w z hu huv hvw hwz hR hlt hsize hwidth hexp
      hdivI.1 hdivJ.1 hdivI.2 hdivJ.2 hcross
  · exact h2 a b m ha hb hm hg u v w z hu huv hvw hwz hR hlt hstep hsize hwidth hexp
      hdivI.1 hdivJ.1 hdivI.2 hdivJ.2 hcross

end OMA.R_oeis_a261878_R1_H3_R1
