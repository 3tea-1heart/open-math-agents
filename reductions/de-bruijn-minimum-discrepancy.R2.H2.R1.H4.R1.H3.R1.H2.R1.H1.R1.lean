import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Reduction of order-3 minimal-discrepancy track data (k >= 6) from the 12-property
-- k^3-state shift-register problem to a 1-dimensional difference word of length k^2 - 1.
--
-- Why H2 is strictly easier than the target:
-- 1. All 7 witnesses (T, H, A, B, D, phase, flag) on Fin 3 -> Fin k (k^3 states) are
--    constructed uniformly here for all k >= 6 from a single word w : Fin (k^2 - 1) -> Fin k.
--    Specifically, D is the k-cycle (i, i+1, i+2), the complement is the single cycle of
--    length k*(k^2 - 1) formed by k cyclic shifts w, w-1, ..., w-(k-1), A(a, b) is the
--    transitive tournament (2 if a < b, 1 if a > b, 0 if a = b), B = e_0, and flag is True.
-- 2. All 12 conditions of the target (including the bijection on k^3 triples, prefix-difference
--    bounds across all k shifts, and both simultaneous-contact conditions using gcd(1, k^2-1)=1)
--    are proved here once and for all in diffWord_to_target.
-- 3. H1 closes the finite cases 6 <= k <= 9; H2 asks only for the 1D word for k >= 10.

namespace OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1

open Equiv Function
open scoped Fin.CommRing

def H1 : Prop :=
  ∀ (k : ℕ) [NeZero k] (hk : 6 ≤ k), k ≤ 9 →
  let L := k ^ 2 - 1
  ∃ (w : Fin L → Fin k),
    let ext := fun n : ℕ =>
      w ⟨n % L, Nat.mod_lt _ (by have : 36 ≤ k ^ 2 := (by nlinarith); omega)⟩ - ((n / L : ℕ) : Fin k)
    let stepDiff := fun n : ℕ => ext (n + 1) - ext n
    let prefCount := fun (t : ℕ) (a : Fin k) =>
      (((List.range t).filter fun i => ext i == a).length : ℤ)
    let Hr := fun (r a : Fin k) =>
      if a.val < r.val then (1 : ℤ) else if a.val = r.val then -1 else 0
    let HD := fun (i a : Fin k) =>
      if a.val < i.val then (1 : ℤ) else 0
    w ⟨0, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 0 ∧
    w ⟨1, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 0 ∧
    w ⟨2, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 0 ∧
    w ⟨3, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 1 ∧
    (∀ t : Fin L, (stepDiff t.val, stepDiff (t.val + 1)) ≠ (1, 1)) ∧
    Function.Injective (fun t : Fin L => (stepDiff t.val, stepDiff (t.val + 1))) ∧
    (∀ a : Fin k, prefCount L a =
      (k : ℤ) + (if a.val = 0 then 1 else if a.val = k - 1 then -2 else 0)) ∧
    (∀ t ≤ L, ∀ v : Fin k, v ≠ 0 →
      0 ≤ prefCount t 0 - prefCount t v ∧ prefCount t 0 - prefCount t v ≤ 3) ∧
    (∀ t ≤ L, ∀ u v : Fin k, 0 < u.val → u.val < v.val →
      -1 ≤ prefCount t u - prefCount t v ∧ prefCount t u - prefCount t v ≤ 2) ∧
    (∃ (t : Fin L) (m : Fin k),
      w t = ((t.val : Fin k) - 1) ∧
      stepDiff t.val = 1 ∧
      ∀ a b : Fin k,
        (Hr (-m) a + prefCount t.val (a + m)) - (Hr (-m) b + prefCount t.val (b + m)) =
        HD (w t - m) a - HD (w t - m) b)

def H2 : Prop :=
  ∀ (k : ℕ) [NeZero k] (hk : 10 ≤ k),
  let L := k ^ 2 - 1
  ∃ (w : Fin L → Fin k),
    let ext := fun n : ℕ =>
      w ⟨n % L, Nat.mod_lt _ (by have : 36 ≤ k ^ 2 := (by nlinarith); omega)⟩ - ((n / L : ℕ) : Fin k)
    let stepDiff := fun n : ℕ => ext (n + 1) - ext n
    let prefCount := fun (t : ℕ) (a : Fin k) =>
      (((List.range t).filter fun i => ext i == a).length : ℤ)
    let Hr := fun (r a : Fin k) =>
      if a.val < r.val then (1 : ℤ) else if a.val = r.val then -1 else 0
    let HD := fun (i a : Fin k) =>
      if a.val < i.val then (1 : ℤ) else 0
    w ⟨0, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 0 ∧
    w ⟨1, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 0 ∧
    w ⟨2, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 0 ∧
    w ⟨3, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 1 ∧
    (∀ t : Fin L, (stepDiff t.val, stepDiff (t.val + 1)) ≠ (1, 1)) ∧
    Function.Injective (fun t : Fin L => (stepDiff t.val, stepDiff (t.val + 1))) ∧
    (∀ a : Fin k, prefCount L a =
      (k : ℤ) + (if a.val = 0 then 1 else if a.val = k - 1 then -2 else 0)) ∧
    (∀ t ≤ L, ∀ v : Fin k, v ≠ 0 →
      0 ≤ prefCount t 0 - prefCount t v ∧ prefCount t 0 - prefCount t v ≤ 3) ∧
    (∀ t ≤ L, ∀ u v : Fin k, 0 < u.val → u.val < v.val →
      -1 ≤ prefCount t u - prefCount t v ∧ prefCount t u - prefCount t v ≤ 2) ∧
    (∃ (t : Fin L) (m : Fin k),
      w t = ((t.val : Fin k) - 1) ∧
      stepDiff t.val = 1 ∧
      ∀ a b : Fin k,
        (Hr (-m) a + prefCount t.val (a + m)) - (Hr (-m) b + prefCount t.val (b + m)) =
        HD (w t - m) a - HD (w t - m) b)

lemma val_sub_one_fin {k : ℕ} [NeZero k] (hk : 6 ≤ k) (r : Fin k) :
    (r - 1).val = if r.val = 0 then k - 1 else r.val - 1 := by
  have h1 : (1 : Fin k).val = 1 := by
    change 1 % k = 1
    exact Nat.mod_eq_of_lt (by omega)
  split_ifs with h0
  · have hr : r = 0 := Fin.ext h0
    rw [hr, zero_sub]
    have hneg : (⟨k - 1, by omega⟩ : Fin k) = -1 := by
      apply eq_neg_of_add_eq_zero_right
      apply Fin.ext
      simp only [Fin.val_add, h1, Fin.val_zero]
      rw [show 1 + (k - 1) = k by omega, Nat.mod_self]
    rw [← hneg]
  · have hle : (1 : Fin k) ≤ r := by
      change (1 : Fin k).val ≤ r.val
      omega
    rw [Fin.sub_val_of_le hle, h1]

lemma val_sub_eq_zero_iff {k : ℕ} [NeZero k] (x r : Fin k) :
    (x - r).val = 0 ↔ x.val = r.val := by
  constructor
  · intro h
    have : x - r = 0 := Fin.ext h
    exact congrArg Fin.val (sub_eq_zero.mp this)
  · intro h
    have : x = r := Fin.ext h
    rw [this, sub_self, Fin.val_zero]

lemma val_sub_eq_pred_iff {k : ℕ} [NeZero k] (hk : 6 ≤ k) (x r : Fin k) :
    (x - r).val = k - 1 ↔ x.val = (r - 1).val := by
  have hneg : (-1 : Fin k).val = k - 1 := by
    have := val_sub_one_fin hk (0 : Fin k)
    simpa using this
  constructor
  · intro h
    have hxr : x - r = -1 := Fin.ext (h.trans hneg.symm)
    have hx : x = r - 1 := by
      rw [sub_eq_iff_eq_add] at hxr
      rw [hxr]; ring
    exact congrArg Fin.val hx
  · intro h
    have hx : x = r - 1 := Fin.ext h
    rw [hx, show (r - 1) - r = -1 by ring, hneg]

lemma vec_eq_of_diff_and_sum {k : ℕ} (hk : 6 ≤ k) (f g : Fin k → ℤ)
    (hdiff : ∀ a b, f a - f b = g a - g b) (hsum : ∑ a, f a = ∑ a, g a) : f = g := by
  funext a
  have hconst : ∀ b : Fin k, f b - g b = f a - g a := fun b => by
    have := hdiff b a
    linarith
  have hs : ∑ b : Fin k, (f b - g b) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hs2 : ∑ b : Fin k, (f b - g b) = (k : ℤ) * (f a - g a) := by
    calc ∑ b : Fin k, (f b - g b)
        = ∑ _ : Fin k, (f a - g a) := Finset.sum_congr rfl fun b _ => hconst b
      _ = (k : ℤ) * (f a - g a) := by simp [mul_sub]
  have h0 : (k : ℤ) * (f a - g a) = 0 := hs2.symm.trans hs
  have hk0 : (k : ℤ) ≠ 0 := by omega
  have := (mul_eq_zero.mp h0).resolve_left hk0
  linarith

set_option maxHeartbeats 3000000 in
theorem diffWord_to_target (k : ℕ) [NeZero k] (hk : 6 ≤ k)
    (hcert :
      let L := k ^ 2 - 1
      ∃ (w : Fin L → Fin k),
        let ext := fun n : ℕ =>
          w ⟨n % L, Nat.mod_lt _ (by have : 36 ≤ k ^ 2 := (by nlinarith); omega)⟩ - ((n / L : ℕ) : Fin k)
        let stepDiff := fun n : ℕ => ext (n + 1) - ext n
        let prefCount := fun (t : ℕ) (a : Fin k) =>
          (((List.range t).filter fun i => ext i == a).length : ℤ)
        let Hr := fun (r a : Fin k) =>
          if a.val < r.val then (1 : ℤ) else if a.val = r.val then -1 else 0
        let HD := fun (i a : Fin k) =>
          if a.val < i.val then (1 : ℤ) else 0
        w ⟨0, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 0 ∧
        w ⟨1, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 0 ∧
        w ⟨2, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 0 ∧
        w ⟨3, by have : 36 ≤ k ^ 2 := (by nlinarith); omega⟩ = 1 ∧
        (∀ t : Fin L, (stepDiff t.val, stepDiff (t.val + 1)) ≠ (1, 1)) ∧
        Function.Injective (fun t : Fin L => (stepDiff t.val, stepDiff (t.val + 1))) ∧
        (∀ a : Fin k, prefCount L a =
          (k : ℤ) + (if a.val = 0 then 1 else if a.val = k - 1 then -2 else 0)) ∧
        (∀ t ≤ L, ∀ v : Fin k, v ≠ 0 →
          0 ≤ prefCount t 0 - prefCount t v ∧ prefCount t 0 - prefCount t v ≤ 3) ∧
        (∀ t ≤ L, ∀ u v : Fin k, 0 < u.val → u.val < v.val →
          -1 ≤ prefCount t u - prefCount t v ∧ prefCount t u - prefCount t v ≤ 2) ∧
        (∃ (t : Fin L) (m : Fin k),
          w t = ((t.val : Fin k) - 1) ∧
          stepDiff t.val = 1 ∧
          ∀ a b : Fin k,
            (Hr (-m) a + prefCount t.val (a + m)) - (Hr (-m) b + prefCount t.val (b + m)) =
            HD (w t - m) a - HD (w t - m) b)) :
    let d := 2
    let X := Fin (d + 1) → Fin k
    let head := fun x : X => fun i : Fin d => x i.castSucc
    ∃ (T : Perm X) (H : X → Fin k → ℤ) (A : Fin k → Fin k → ℤ) (B : Fin k → ℤ)
        (D : X → Prop) (phase : X → Fin k) (flag : X → X → Prop),
      (∀ x : X, ∀ i : Fin d, T x i.castSucc = x i.succ) ∧
      (∀ x a b, H (T x) a - H (T x) b =
        H x a - H x b + (if x 0 = a then 1 else 0) - (if x 0 = b then 1 else 0)) ∧
      (∀ a b, A a b + A b a ≤ (d : ℤ) + 1) ∧
      (∀ x a b, H x a - H x b ≤ A a b) ∧
      (∀ x y, D x → D y → flag x y → ∀ a b,
        H x a - H x b + (H y a - H y b) + (B a - B b) ≤ 2 * A a b) ∧
      (∀ x, phase (T x) = phase x + 1) ∧
      (∀ x, D (T x) ↔ D x) ∧
      (∀ x y, flag y (T x) ↔ flag x y) ∧
      (∀ a b, ∃ x y, D x ∧ D y ∧ phase x = a ∧ phase y = b ∧ flag x y) ∧
      (∀ a, ∃ x, ¬D x ∧ phase x = a) ∧
      (∀ x y, D x → ¬D y → phase x = phase y → ∃ t : ℕ,
        head ((T ^ t) x) = head ((T ^ t) y) ∧ H ((T ^ t) x) = H ((T ^ t) y)) ∧
      (∀ x, D x → ∃ y, ¬D y ∧ phase y = phase x + 1 ∧ ∃ t : ℕ,
        head ((T ^ t) x) = head ((T ^ t) y) ∧ ∀ a, H ((T ^ t) x) a + B a = H ((T ^ t) y) a) := by
  set L : ℕ := k ^ 2 - 1 with hL_def
  have hLge : 35 ≤ L := by
    have : 36 ≤ k ^ 2 := by nlinarith
    omega
  have hL : 0 < L := by omega
  have hkL_ge : 210 ≤ k * L := by nlinarith
  obtain ⟨w, hw0, hw1, hw2, hw3, hno11, hpinj, hfinal, hbz, hbp, hcontact1⟩ := hcert
  let ext : ℕ → Fin k := fun n => w ⟨n % L, Nat.mod_lt _ hL⟩ - ((n / L : ℕ) : Fin k)
  let stepDiff : ℕ → Fin k := fun n => ext (n + 1) - ext n
  let prefCount : ℕ → Fin k → ℤ := fun t a => (((List.range t).filter fun i => ext i == a).length : ℤ)
  let Hr : Fin k → Fin k → ℤ := fun r a => if a.val < r.val then 1 else if a.val = r.val then -1 else 0
  let HD : Fin k → Fin k → ℤ := fun i a => if a.val < i.val then 1 else 0
  let A1 : Fin k → Fin k → ℤ := fun a b => if a.val < b.val then 2 else if a.val = b.val then 0 else 1
  let B1 : Fin k → ℤ := fun a => if a = 0 then 1 else 0
  let H0 : Fin k → ℤ := fun a => if a.val = 0 then 0 else 1
  let Hext : ℕ → Fin k → ℤ := fun n a => H0 a + prefCount n a - (((n + k - 1) / k : ℕ) : ℤ)
  change ∀ t : Fin L, (stepDiff t.val, stepDiff (t.val + 1)) ≠ (1, 1) at hno11
  change Function.Injective (fun t : Fin L => (stepDiff t.val, stepDiff (t.val + 1))) at hpinj
  change ∀ a : Fin k, prefCount L a =
    (k : ℤ) + (if a.val = 0 then 1 else if a.val = k - 1 then -2 else 0) at hfinal
  change ∀ t ≤ L, ∀ v : Fin k, v ≠ 0 →
    0 ≤ prefCount t 0 - prefCount t v ∧ prefCount t 0 - prefCount t v ≤ 3 at hbz
  change ∀ t ≤ L, ∀ u v : Fin k, 0 < u.val → u.val < v.val →
    -1 ≤ prefCount t u - prefCount t v ∧ prefCount t u - prefCount t v ≤ 2 at hbp
  change ∃ (t : Fin L) (m : Fin k),
    w t = ((t.val : Fin k) - 1) ∧ stepDiff t.val = 1 ∧
    ∀ a b : Fin k,
      (Hr (-m) a + prefCount t.val (a + m)) - (Hr (-m) b + prefCount t.val (b + m)) =
      HD (w t - m) a - HD (w t - m) b at hcontact1
  have ext_lt_L : ∀ {n : ℕ} (hn : n < L), ext n = w ⟨n, hn⟩ := by
    intro n hn
    change w ⟨n % L, Nat.mod_lt _ hL⟩ - ((n / L : ℕ) : Fin k) = w ⟨n, hn⟩
    have h1 : n % L = n := Nat.mod_eq_of_lt hn
    have h2 : n / L = 0 := Nat.div_eq_of_lt hn
    have hw : w ⟨n % L, Nat.mod_lt _ hL⟩ = w ⟨n, hn⟩ := by congr 1; exact Fin.ext h1
    rw [hw, h2, Nat.cast_zero, sub_zero]
  have ext_add_L : ∀ n : ℕ, ext (n + L) = ext n - 1 := by
    intro n
    change w ⟨(n + L) % L, Nat.mod_lt _ hL⟩ - (((n + L) / L : ℕ) : Fin k) =
      w ⟨n % L, Nat.mod_lt _ hL⟩ - ((n / L : ℕ) : Fin k) - 1
    have hmod : (n + L) % L = n % L := Nat.add_mod_right n L
    have hdiv : (n + L) / L = n / L + 1 := Nat.add_div_right n hL
    have hw : w ⟨(n + L) % L, Nat.mod_lt _ hL⟩ = w ⟨n % L, Nat.mod_lt _ hL⟩ := by
      congr 1; exact Fin.ext hmod
    rw [hw, hdiv, Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]
  have ext_add_mul_L : ∀ n m : ℕ, ext (n + m * L) = ext n - (m : Fin k) := by
    intro n m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, ext_add_L, ih, Nat.cast_succ, sub_add_eq_sub_sub]
  have ext_add_kL : ∀ n : ℕ, ext (n + k * L) = ext n := by
    intro n; rw [ext_add_mul_L]; simp
  have stepDiff_add_L : ∀ n : ℕ, stepDiff (n + L) = stepDiff n := by
    intro n
    change ext (n + L + 1) - ext (n + L) = ext (n + 1) - ext n
    rw [show n + L + 1 = (n + 1) + L by omega, ext_add_L, ext_add_L]
    ring
  have stepDiff_mod_L : ∀ n : ℕ, stepDiff n = stepDiff (n % L) := by
    intro n
    have hdiv : n = n % L + (n / L) * L := by
      have := Nat.div_add_mod n L
      rw [Nat.mul_comm] at this
      omega
    conv_lhs => rw [hdiv]
    induction (n / L) with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, stepDiff_add_L, ih]
  have prefCount_zero : ∀ a : Fin k, prefCount 0 a = 0 := fun a => by simp [prefCount]
  have prefCount_succ : ∀ t a, prefCount (t + 1) a = prefCount t a + if ext t = a then 1 else 0 := by
    intro t a
    change (((List.range (t + 1)).filter fun i => ext i == a).length : ℤ) = _
    rw [List.range_succ, List.filter_append, List.length_append, Nat.cast_add]
    congr 1
    simp only [List.filter_cons, List.filter_nil, beq_iff_eq]
    split_ifs <;> simp
  have prefCount_add : ∀ s t a, prefCount (s + t) a = prefCount s a +
      (((List.range t).filter fun i => ext (s + i) == a).length : ℤ) := by
    intro s t a
    induction t with
    | zero => simp [prefCount]
    | succ t ih =>
      rw [← Nat.add_assoc, prefCount_succ, ih, List.range_succ, List.filter_append,
          List.length_append, Nat.cast_add, add_assoc]
      congr 1
      simp only [List.filter_cons, List.filter_nil, beq_iff_eq]
      split_ifs <;> simp
  have prefCount_add_mul_L_tail : ∀ m t a,
      prefCount (m * L + t) a = prefCount (m * L) a + prefCount t (a + (m : Fin k)) := by
    intro m t a
    rw [prefCount_add]
    congr 1
    change (((List.range t).filter fun i => ext (m * L + i) == a).length : ℤ) =
      (((List.range t).filter fun i => ext i == a + (m : Fin k)).length : ℤ)
    congr 1
    have hfilt : (List.range t).filter (fun i => ext (m * L + i) == a) =
        (List.range t).filter (fun i => ext i == a + (m : Fin k)) := by
      apply List.filter_congr
      intro i _
      rw [Nat.add_comm (m * L) i, ext_add_mul_L]
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq]
      exact sub_eq_iff_eq_add
    rw [hfilt]
  have sum_prefCount : ∀ t : ℕ, ∑ a : Fin k, prefCount t a = (t : ℤ) := by
    intro t
    induction t with
    | zero => simp [prefCount_zero]
    | succ t ih =>
      simp only [prefCount_succ, Finset.sum_add_distrib, ih, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Nat.cast_succ]
  have prefCount_kL : ∀ a : Fin k, prefCount (k * L) a = (L : ℤ) := by
    intro a
    have h1 : ∀ m : ℕ, prefCount (m * L) a = ∑ j ∈ Finset.range m, prefCount L (a + (j : Fin k)) := by
      intro m
      induction m with
      | zero => simp [prefCount_zero]
      | succ m ih => rw [Nat.succ_mul, prefCount_add_mul_L_tail, ih, Finset.sum_range_succ]
    rw [h1 k]
    have hbij : ∑ j ∈ Finset.range k, prefCount L (a + (j : Fin k)) = ∑ b : Fin k, prefCount L b := by
      rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => prefCount L (a + (j : Fin k)))]
      refine Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun j => ?_)
      simp [Fin.cast_val_eq_self]
    rw [hbij, sum_prefCount]
  have prefCount_add_kL : ∀ n a, prefCount (n + k * L) a = prefCount n a + (L : ℤ) := by
    intro n a
    induction n with
    | zero => simp [prefCount_zero, prefCount_kL]
    | succ n ih =>
      rw [show n + 1 + k * L = (n + k * L) + 1 by omega,
          prefCount_succ, prefCount_succ, ih, ext_add_kL]
      ring
  have Hext_add_kL : ∀ n a, Hext (n + k * L) a = Hext n a := by
    intro n a
    change H0 a + prefCount (n + k * L) a - (((n + k * L + k - 1) / k : ℕ) : ℤ) =
      H0 a + prefCount n a - (((n + k - 1) / k : ℕ) : ℤ)
    rw [prefCount_add_kL]
    have hdiv : (n + k * L + k - 1) / k = (n + k - 1) / k + L := by
      have hk0 : 0 < k := by omega
      rw [show n + k * L + k - 1 = (n + k - 1) + L * k by rw [Nat.mul_comm]; omega]
      exact Nat.add_mul_div_right _ _ hk0
    rw [hdiv, Nat.cast_add]
    ring
  have sum_H0 : ∑ a : Fin k, H0 a = (k : ℤ) - 1 := by
    have h1 : ∑ a : Fin k, H0 a = ∑ a : Fin k, ((1 : ℤ) - if a = 0 then 1 else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      change (if a.val = 0 then (0 : ℤ) else 1) = _
      by_cases h : a.val = 0
      · have ha : a = 0 := Fin.ext h
        simp [h, ha]
      · have ha : a ≠ 0 := fun e => h (congrArg Fin.val e)
        simp [h, ha]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Finset.sum_ite_eq']
    simp
  have sum_Hext : ∀ n : ℕ, ∑ a : Fin k, Hext n a = (((n + k - 1) % k : ℕ) : ℤ) := by
    intro n
    change ∑ a : Fin k, (H0 a + prefCount n a - (((n + k - 1) / k : ℕ) : ℤ)) = _
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_H0, sum_prefCount,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdm := Nat.div_add_mod (n + k - 1) k
    have hk1 : (k : ℤ) - 1 + (n : ℤ) = ((n + k - 1 : ℕ) : ℤ) := by omega
    rw [hk1]
    have hdmz : (k : ℤ) * (((n + k - 1) / k : ℕ) : ℤ) + (((n + k - 1) % k : ℕ) : ℤ) =
        ((n + k - 1 : ℕ) : ℤ) := by exact_mod_cast hdm
    linarith
  have sum_HD : ∀ i : Fin k, ∑ a : Fin k, HD i a = (i.val : ℤ) := by
    intro i
    simp only [HD]
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun a : Fin k => a.val < i.val).card = i.val := by
      have : (Finset.univ.filter fun a : Fin k => a.val < i.val) =
          (Finset.range i.val).attach.image fun x => ⟨x.val, lt_trans (Finset.mem_range.mp x.2) i.isLt⟩ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro h; exact ⟨a.val, h, Fin.ext rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact hx
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro x y h; exact Subtype.ext (congrArg Fin.val h)
    rw [hcard]
  have block_diff : ∀ (m : ℕ) (a b : Fin k),
      (H0 a + prefCount (m * L) a) - (H0 b + prefCount (m * L) b) =
        Hr (-(m : Fin k)) a - Hr (-(m : Fin k)) b := by
    intro m a b
    induction m with
    | zero =>
      simp only [Nat.zero_mul, prefCount_zero, add_zero, Nat.cast_zero, neg_zero]
      simp only [H0, Hr]
      have ha : ¬ a.val < (0 : Fin k).val := by simp
      have hb : ¬ b.val < (0 : Fin k).val := by simp
      simp only [ha, hb, ↓reduceIte, Fin.val_zero]
      split_ifs <;> omega
    | succ m ih =>
      rw [Nat.succ_mul, prefCount_add_mul_L_tail, prefCount_add_mul_L_tail,
          hfinal, hfinal]
      have hstep : ∀ x : Fin k,
          Hr (-((m + 1 : ℕ) : Fin k)) x - Hr (-(m : Fin k)) x =
          (if (x + (m : Fin k)).val = 0 then (1 : ℤ) else if (x + (m : Fin k)).val = k - 1 then -2 else 0) +
          (if (-(m : Fin k)).val = 0 then 1 else 0) := by
        intro x
        obtain ⟨r, hr_def⟩ : ∃ r : Fin k, r = -(m : Fin k) := ⟨_, rfl⟩
        have hr1 : -((m + 1 : ℕ) : Fin k) = r - 1 := by
          rw [hr_def, Nat.cast_succ, neg_add]; ring
        have hxm : x + (m : Fin k) = x - r := by
          rw [hr_def, sub_neg_eq_add]
        rw [← hr_def]
        simp only [hr1, hxm, val_sub_eq_zero_iff, val_sub_eq_pred_iff hk]
        have hrv := val_sub_one_fin hk r
        simp only [Hr]
        have hxl := x.isLt
        have hrl := r.isLt
        by_cases h0 : r.val = 0
        · rw [if_pos h0] at hrv
          rw [if_pos h0, hrv, h0]
          by_cases hx0 : x.val = 0
          · simp [hx0]; omega
          · by_cases hxk : x.val = k - 1
            · simp [hxk, hx0]; omega
            · have hlt : x.val < k - 1 := by omega
              simp [hx0, hxk, hlt]
        · rw [if_neg h0] at hrv
          rw [if_neg h0, hrv]
          by_cases hxr : x.val = r.val
          · simp [hxr]; omega
          · by_cases hxp : x.val = r.val - 1
            · have hlt : x.val < r.val := by omega
              have hlt0 : ¬ x.val < r.val - 1 := by omega
              rw [if_neg hlt0, if_pos hxp, if_pos hlt, if_neg hxr, if_pos hxp]
              norm_num
            · by_cases hlt1 : x.val < r.val - 1
              · have hlt2 : x.val < r.val := by omega
                simp [hxr, hxp, hlt1, hlt2]
              · have hgt1 : ¬ x.val < r.val - 1 := hlt1
                have hgt2 : ¬ x.val < r.val := by omega
                simp [hxr, hxp, hgt1, hgt2]
      have ha := hstep a
      have hb := hstep b
      linarith
  have Hext_bound : ∀ (n : ℕ) (a b : Fin k), Hext n a - Hext n b ≤ A1 a b := by
    intro n a b
    set m := n / L
    set t := n % L
    have hn : n = m * L + t := by
      have := Nat.div_add_mod n L
      rw [Nat.mul_comm] at this
      exact this.symm
    have ht : t ≤ L := Nat.le_of_lt (Nat.mod_lt n hL)
    have hdiff : Hext n a - Hext n b =
        (Hr (-(m : Fin k)) a - Hr (-(m : Fin k)) b) +
        (prefCount t (a + (m : Fin k)) - prefCount t (b + (m : Fin k))) := by
      change (H0 a + prefCount n a - (((n + k - 1) / k : ℕ) : ℤ)) -
        (H0 b + prefCount n b - (((n + k - 1) / k : ℕ) : ℤ)) = _
      rw [hn, prefCount_add_mul_L_tail, prefCount_add_mul_L_tail]
      have hb := block_diff m a b
      linarith
    rw [hdiff]
    obtain ⟨r, hr_def⟩ : ∃ r : Fin k, r = -(m : Fin k) := ⟨_, rfl⟩
    obtain ⟨u, hu_def⟩ : ∃ u : Fin k, u = a + (m : Fin k) := ⟨_, rfl⟩
    obtain ⟨v, hv_def⟩ : ∃ v : Fin k, v = b + (m : Fin k) := ⟨_, rfl⟩
    rw [← hr_def, ← hu_def, ← hv_def]
    have hu_eq : u = a - r := by rw [hu_def, hr_def, sub_neg_eq_add]
    have hv_eq : v = b - r := by rw [hv_def, hr_def, sub_neg_eq_add]
    by_cases hab : a = b
    · subst hab
      have huv_eq : u = v := by rw [hu_def, hv_def]
      rw [huv_eq]
      simp [A1]
    have huv : u ≠ v := by
      intro h; apply hab; rw [hu_def, hv_def] at h; exact add_right_cancel h
    by_cases hu0 : u = 0
    · have har : a = r := by rw [hu_eq] at hu0; exact sub_eq_zero.mp hu0
      have hbr : b ≠ r := fun h => hab (har.trans h.symm)
      have h1 := hbz t ht v (fun hv0 => huv (hu0.trans hv0.symm))
      rw [hu0]
      simp only [Hr, A1]
      rw [har]
      have hbrv : b.val ≠ r.val := fun h => hbr (Fin.ext h)
      by_cases hlt : r.val < b.val
      · have hgt : ¬ b.val < r.val := by omega
        simp [hlt, hgt, hbrv, hbrv.symm]; omega
      · have hgt : b.val < r.val := by omega
        have hne : r.val ≠ b.val := hbrv.symm
        simp [hlt, hgt, hbrv, hne]; omega
    · by_cases hv0 : v = 0
      · have hbr : b = r := by rw [hv_eq] at hv0; exact sub_eq_zero.mp hv0
        have har : a ≠ r := fun h => hab (h.trans hbr.symm)
        have h1 := hbz t ht u hu0
        rw [hv0]
        have hal := a.isLt
        have hbl := b.isLt
        have hrl := r.isLt
        simp only [Hr, A1]
        rw [hbr]
        have harv : a.val ≠ r.val := fun h => har (Fin.ext h)
        by_cases hlt : a.val < r.val
        · simp [hlt, harv]; omega
        · have hgt : r.val < a.val := by omega
          simp [hlt, harv]; omega
      · have hu_pos : 0 < u.val := Nat.pos_of_ne_zero (fun h => hu0 (Fin.ext h))
        have hv_pos : 0 < v.val := Nat.pos_of_ne_zero (fun h => hv0 (Fin.ext h))
        have harv : a.val ≠ r.val := fun h => hu0 (by rw [hu_eq, Fin.ext h, sub_self])
        have hbrv : b.val ≠ r.val := fun h => hv0 (by rw [hv_eq, Fin.ext h, sub_self])
        have hu_val : u.val = if r.val ≤ a.val then a.val - r.val else a.val + k - r.val := by
          rw [hu_eq]
          by_cases h : r.val ≤ a.val
          · rw [if_pos h]; exact Fin.sub_val_of_le h
          · rw [if_neg h]
            have hlt : a.val < r.val := by omega
            have := Fin.val_sub a r
            rw [this]
            have hmod : (k - r.val + a.val) % k = a.val + k - r.val := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            omega
        have hv_val : v.val = if r.val ≤ b.val then b.val - r.val else b.val + k - r.val := by
          rw [hv_eq]
          by_cases h : r.val ≤ b.val
          · rw [if_pos h]; exact Fin.sub_val_of_le h
          · rw [if_neg h]
            have hlt : b.val < r.val := by omega
            have := Fin.val_sub b r
            rw [this]
            have hmod : (k - r.val + b.val) % k = b.val + k - r.val := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            omega
        have hal := a.isLt
        have hbl := b.isLt
        have hrl := r.isLt
        simp only [Hr, A1]
        by_cases hlt_ab : a.val < b.val
        · simp only [hlt_ab, ↓reduceIte, harv, hbrv]
          by_cases ha_r : a.val < r.val <;> by_cases hb_r : b.val < r.val
          · have huv_lt : u.val < v.val := by
              rw [hu_val, hv_val, if_neg (by omega), if_neg (by omega)]; omega
            have := hbp t ht u v hu_pos huv_lt
            simp [ha_r, hb_r]; omega
          · have hvu_lt : v.val < u.val := by
              rw [hv_val, hu_val, if_pos (by omega), if_neg (by omega)]; omega
            have := hbp t ht v u hv_pos hvu_lt
            simp [ha_r, hb_r]; omega
          · omega
          · have huv_lt : u.val < v.val := by
              rw [hu_val, hv_val, if_pos (by omega), if_pos (by omega)]; omega
            have := hbp t ht u v hu_pos huv_lt
            simp [ha_r, hb_r]; omega
        · have hab_ne : a.val ≠ b.val := fun h => hab (Fin.ext h)
          have hgt_ab : b.val < a.val := by omega
          simp only [hlt_ab, hab_ne, ↓reduceIte, harv, hbrv]
          by_cases ha_r : a.val < r.val <;> by_cases hb_r : b.val < r.val
          · have hvu_lt : v.val < u.val := by
              rw [hu_val, hv_val, if_neg (by omega), if_neg (by omega)]; omega
            have := hbp t ht v u hv_pos hvu_lt
            simp [ha_r, hb_r]; omega
          · omega
          · have huv_lt : u.val < v.val := by
              rw [hu_val, hv_val, if_pos (by omega), if_neg (by omega)]; omega
            have := hbp t ht u v hu_pos huv_lt
            simp [ha_r, hb_r]; omega
          · have hvu_lt : v.val < u.val := by
              rw [hu_val, hv_val, if_pos (by omega), if_pos (by omega)]; omega
            have := hbp t ht v u hv_pos hvu_lt
            simp [ha_r, hb_r]; omega
  letI : NeZero (k * L) := ⟨by omega⟩
  let S := Fin k ⊕ Fin (k * L)
  let X := Fin 3 → Fin k
  let φ : S → X := fun s => match s with
    | .inl i => fun j => i + (j.val : Fin k)
    | .inr n => fun j => ext (n.val + j.val)
  have hφ_inj : Function.Injective φ := by
    intro s1 s2 heq
    cases s1 with
    | inl i1 =>
      cases s2 with
      | inl i2 =>
        have h0 := congrFun heq 0
        simp only [φ, Fin.val_zero, Nat.cast_zero, add_zero] at h0
        rw [h0]
      | inr n2 =>
        exfalso
        have h0 := congrFun heq 0
        have h1 := congrFun heq 1
        have h2 := congrFun heq 2
        simp only [φ, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
          Nat.cast_ofNat, add_zero] at h0 h1 h2
        have hd0 : stepDiff n2.val = 1 := by
          change ext (n2.val + 1) - ext n2.val = 1; rw [← h0, ← h1]; ring
        have hd1 : stepDiff (n2.val + 1) = 1 := by
          change ext (n2.val + 1 + 1) - ext (n2.val + 1) = 1
          rw [show n2.val + 1 + 1 = n2.val + 2 by omega, ← h1, ← h2]; ring
        have hm0 := stepDiff_mod_L n2.val
        have hm1 : stepDiff (n2.val + 1) = stepDiff (n2.val % L + 1) := by
          rw [stepDiff_mod_L (n2.val + 1), stepDiff_mod_L (n2.val % L + 1)]
          congr 1; simp only [Nat.add_mod, Nat.mod_mod]
        apply hno11 ⟨n2.val % L, Nat.mod_lt _ hL⟩
        exact Prod.ext (hm0.symm.trans hd0) (hm1.symm.trans hd1)
    | inr n1 =>
      cases s2 with
      | inl i2 =>
        exfalso
        have h0 := congrFun heq 0
        have h1 := congrFun heq 1
        have h2 := congrFun heq 2
        simp only [φ, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
          Nat.cast_ofNat, add_zero] at h0 h1 h2
        have hd0 : stepDiff n1.val = 1 := by
          change ext (n1.val + 1) - ext n1.val = 1; rw [h0, h1]; ring
        have hd1 : stepDiff (n1.val + 1) = 1 := by
          change ext (n1.val + 1 + 1) - ext (n1.val + 1) = 1
          rw [show n1.val + 1 + 1 = n1.val + 2 by omega, h1, h2]; ring
        have hm0 := stepDiff_mod_L n1.val
        have hm1 : stepDiff (n1.val + 1) = stepDiff (n1.val % L + 1) := by
          rw [stepDiff_mod_L (n1.val + 1), stepDiff_mod_L (n1.val % L + 1)]
          congr 1; simp only [Nat.add_mod, Nat.mod_mod]
        apply hno11 ⟨n1.val % L, Nat.mod_lt _ hL⟩
        exact Prod.ext (hm0.symm.trans hd0) (hm1.symm.trans hd1)
      | inr n2 =>
        have h0 := congrFun heq 0
        have h1 := congrFun heq 1
        have h2 := congrFun heq 2
        simp only [φ, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero] at h0 h1 h2
        have hd0 : stepDiff n1.val = stepDiff n2.val := by
          change ext (n1.val + 1) - ext n1.val = ext (n2.val + 1) - ext n2.val; rw [h0, h1]
        have hd1 : stepDiff (n1.val + 1) = stepDiff (n2.val + 1) := by
          change ext (n1.val + 1 + 1) - ext (n1.val + 1) = ext (n2.val + 1 + 1) - ext (n2.val + 1)
          rw [show n1.val + 1 + 1 = n1.val + 2 by omega,
            show n2.val + 1 + 1 = n2.val + 2 by omega, h1, h2]
        have hm : ∀ n : ℕ, stepDiff (n + 1) = stepDiff (n % L + 1) := fun n => by
          rw [stepDiff_mod_L (n + 1), stepDiff_mod_L (n % L + 1)]
          congr 1; simp only [Nat.add_mod, Nat.mod_mod]
        have hmod : (⟨n1.val % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨n2.val % L, Nat.mod_lt _ hL⟩ := by
          apply hpinj
          refine Prod.ext ?_ ?_
          · dsimp only; rw [← stepDiff_mod_L, ← stepDiff_mod_L]; exact hd0
          · dsimp only; rw [← hm, ← hm]; exact hd1
        have hmod_val : n1.val % L = n2.val % L := congrArg Fin.val hmod
        change w ⟨n1.val % L, Nat.mod_lt _ hL⟩ - ((n1.val / L : ℕ) : Fin k) =
          w ⟨n2.val % L, Nat.mod_lt _ hL⟩ - ((n2.val / L : ℕ) : Fin k) at h0
        have hw_eq : w ⟨n1.val % L, Nat.mod_lt _ hL⟩ = w ⟨n2.val % L, Nat.mod_lt _ hL⟩ := by rw [hmod]
        rw [hw_eq] at h0
        have hdiv_fin : ((n1.val / L : ℕ) : Fin k) = ((n2.val / L : ℕ) : Fin k) := sub_right_inj.mp h0
        have hq1 : n1.val / L < k := (Nat.div_lt_iff_lt_mul hL).mpr n1.isLt
        have hq2 : n2.val / L < k := (Nat.div_lt_iff_lt_mul hL).mpr n2.isLt
        have hdiv_val : n1.val / L = n2.val / L := by
          have hv := congrArg Fin.val hdiv_fin
          simp only [Fin.val_natCast, Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2] at hv
          exact hv
        congr 1
        apply Fin.ext
        have e1 := Nat.div_add_mod n1.val L
        have e2 := Nat.div_add_mod n2.val L
        rw [hdiv_val, hmod_val] at e1
        omega
  have hcard : Fintype.card S = Fintype.card X := by
    simp only [S, X, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun]
    rw [hL_def]
    have hk1 : 1 ≤ k ^ 2 := by nlinarith
    zify [hk1]
    ring
  let e : S ≃ X := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩)
  have he_inl : ∀ i : Fin k, e (.inl i) = fun j => i + (j.val : Fin k) := fun _ => rfl
  have he_inr : ∀ n : Fin (k * L), e (.inr n) = fun j => ext (n.val + j.val) := fun _ => rfl
  let TS : Perm S := {
    toFun := Sum.map (· + 1) (· + 1)
    invFun := Sum.map (· - 1) (· - 1)
    left_inv := fun s => by cases s <;> simp
    right_inv := fun s => by cases s <;> simp }
  let T : Perm X := e.symm.trans (TS.trans e)
  have hT_e : ∀ s : S, T (e s) = e (TS s) := fun s => by simp [T]
  have hT_pow : ∀ (t : ℕ) (s : S), (T ^ t) (e s) = e ((TS ^ t) s) := by
    intro t
    induction t with
    | zero => intro s; simp
    | succ t ih =>
      intro s
      rw [pow_succ', Perm.mul_apply, ih, hT_e, pow_succ', Perm.mul_apply]
  have hTS_inl : ∀ (t : ℕ) (i : Fin k), (TS ^ t) (.inl i) = .inl (i + (t : Fin k)) := by
    intro t
    induction t with
    | zero => intro i; simp
    | succ t ih =>
      intro i
      rw [pow_succ', Perm.mul_apply, ih]
      change Sum.inl ((i + (t : Fin k)) + 1) = Sum.inl (i + ((t + 1 : ℕ) : Fin k))
      rw [Nat.cast_succ, add_assoc]
  have hTS_inr : ∀ (t : ℕ) (n : Fin (k * L)), (TS ^ t) (.inr n) = .inr (n + (t : Fin (k * L))) := by
    intro t
    induction t with
    | zero => intro n; simp
    | succ t ih =>
      intro n
      rw [pow_succ', Perm.mul_apply, ih]
      change Sum.inr ((n + (t : Fin (k * L))) + 1) = Sum.inr (n + ((t + 1 : ℕ) : Fin (k * L)))
      rw [Nat.cast_succ, add_assoc]
  let H : X → Fin k → ℤ := fun x => match e.symm x with
    | .inl i => HD i
    | .inr n => Hext n.val
  let D : X → Prop := fun x => (e.symm x).isLeft = true
  let phase : X → Fin k := fun x => match e.symm x with
    | .inl i => i
    | .inr n => (n.val : Fin k) - 1
  let flag : X → X → Prop := fun _ _ => True
  have hH_inl : ∀ i : Fin k, H (e (.inl i)) = HD i := fun i => by simp [H]
  have hH_inr : ∀ n : Fin (k * L), H (e (.inr n)) = Hext n.val := fun n => by simp [H]
  have hph_inl : ∀ i : Fin k, phase (e (.inl i)) = i := fun i => by simp [phase]
  have hph_inr : ∀ n : Fin (k * L), phase (e (.inr n)) = (n.val : Fin k) - 1 := fun n => by simp [phase]
  have hval_add1 : ∀ n : Fin (k * L), (n + 1).val = if n.val + 1 < k * L then n.val + 1 else 0 := by
    intro n
    have h1 : (1 : Fin (k * L)).val = 1 := by
      change 1 % (k * L) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, h1]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : n.val + 1 = k * L := by omega
      rw [heq, Nat.mod_self]
  refine ⟨T, H, A1, B1, D, phase, flag, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (1) slide
  · intro x j
    obtain ⟨s, rfl⟩ := e.surjective x
    rw [hT_e]
    cases s with
    | inl i =>
      change (i + 1) + (j.castSucc.val : Fin k) = i + (j.succ.val : Fin k)
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
      ring
    | inr n =>
      change ext ((n + 1).val + j.castSucc.val) = ext (n.val + j.succ.val)
      rw [hval_add1]
      split_ifs with hlt
      · congr 1; simp only [Fin.val_castSucc, Fin.val_succ]; omega
      · have heq : n.val + 1 = k * L := by omega
        have hj : n.val + j.succ.val = j.castSucc.val + k * L := by
          simp only [Fin.val_castSucc, Fin.val_succ]; omega
        rw [zero_add, hj, ext_add_kL]
  -- (2) H step
  · intro x a b
    obtain ⟨s, rfl⟩ := e.surjective x
    rw [hT_e]
    cases s with
    | inl i =>
      change H (e (.inl (i + 1))) a - H (e (.inl (i + 1))) b =
        H (e (.inl i)) a - H (e (.inl i)) b +
        (if (i + ((0 : Fin 3).val : Fin k)) = a then 1 else 0) -
        (if (i + ((0 : Fin 3).val : Fin k)) = b then 1 else 0)
      rw [hH_inl, hH_inl]
      simp only [Fin.val_zero, Nat.cast_zero, add_zero]
      have h1 : (1 : Fin k).val = 1 := by
        change 1 % k = 1
        exact Nat.mod_eq_of_lt (by omega)
      have hstep_D : ∀ z : Fin k,
          HD (i + 1) z = HD i z + (if i = z then 1 else 0) -
            (if i.val + 1 = k then 1 else 0) := by
        intro z
        simp only [HD]
        have hi := i.isLt
        have hz := z.isLt
        by_cases hwrap : i.val + 1 = k
        · have hv : (i + 1).val = 0 := by rw [Fin.val_add, h1, hwrap, Nat.mod_self]
          rw [hv, if_pos hwrap]
          have h0 : ¬ z.val < 0 := by omega
          rw [if_neg h0]
          by_cases hiz : i = z
          · subst hiz; simp
          · have hlt : z.val < i.val := by
              have hne : i.val ≠ z.val := fun h => hiz (Fin.ext h)
              omega
            simp [hiz, hlt]
        · have hv : (i + 1).val = i.val + 1 := by
            rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
          rw [hv, if_neg hwrap, sub_zero]
          by_cases hiz : i = z
          · subst hiz; simp
          · have hne : i.val ≠ z.val := fun h => hiz (Fin.ext h)
            have hiff : z.val < i.val + 1 ↔ z.val < i.val := by omega
            simp [hiz, hiff]
      rw [hstep_D a, hstep_D b]
      ring
    | inr n =>
      change H (e (.inr (n + 1))) a - H (e (.inr (n + 1))) b =
        H (e (.inr n)) a - H (e (.inr n)) b +
        (if ext (n.val + (0 : Fin 3).val) = a then 1 else 0) -
        (if ext (n.val + (0 : Fin 3).val) = b then 1 else 0)
      rw [hH_inr, hH_inr]
      simp only [Fin.val_zero, add_zero]
      have hnext : ∀ z : Fin k, Hext (n + 1).val z = Hext (n.val + 1) z := by
        intro z
        rw [hval_add1]
        split_ifs with hlt
        · rfl
        · have heq : n.val + 1 = k * L := by omega
          rw [heq, ← zero_add (k * L), Hext_add_kL]
      rw [hnext a, hnext b]
      change (H0 a + prefCount (n.val + 1) a - (((n.val + 1 + k - 1) / k : ℕ) : ℤ)) -
        (H0 b + prefCount (n.val + 1) b - (((n.val + 1 + k - 1) / k : ℕ) : ℤ)) =
        (H0 a + prefCount n.val a - (((n.val + k - 1) / k : ℕ) : ℤ)) -
        (H0 b + prefCount n.val b - (((n.val + k - 1) / k : ℕ) : ℤ)) +
        (if ext n.val = a then 1 else 0) - (if ext n.val = b then 1 else 0)
      rw [prefCount_succ, prefCount_succ]
      ring
  -- (3) A width
  · intro a b
    simp only [A1]
    split_ifs <;> omega
  -- (4) H cap
  · intro x a b
    obtain ⟨s, rfl⟩ := e.surjective x
    cases s with
    | inl i =>
      rw [hH_inl]
      simp only [HD, A1]
      split_ifs <;> omega
    | inr n =>
      rw [hH_inr]
      exact Hext_bound n.val a b
  -- (5) extra on D
  · intro x y hx hy _ a b
    obtain ⟨s1, rfl⟩ := e.surjective x
    obtain ⟨s2, rfl⟩ := e.surjective y
    cases s1 with
    | inr _ => simp [D] at hx
    | inl i =>
      cases s2 with
      | inr _ => simp [D] at hy
      | inl j =>
        rw [hH_inl, hH_inl]
        simp only [HD, B1, A1]
        by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
        · subst ha0; subst hb0; simp
        · subst ha0
          have hbv : 0 < b.val := Nat.pos_of_ne_zero (fun h => hb0 (Fin.ext h))
          simp only [Fin.val_zero, hbv, ↓reduceIte, hb0]
          split_ifs <;> omega
        · subst hb0
          have hav : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha0 (Fin.ext h))
          have hlt : ¬ a.val < 0 := by omega
          have hne : a.val ≠ 0 := by omega
          simp only [Fin.val_zero, hlt, hne, ↓reduceIte, ha0]
          split_ifs <;> omega
        · simp only [ha0, hb0, ↓reduceIte]
          split_ifs <;> omega
  -- (6) phase adv
  · intro x
    obtain ⟨s, rfl⟩ := e.surjective x
    rw [hT_e]
    cases s with
    | inl i => simp [TS, hph_inl]
    | inr n =>
      change phase (e (.inr (n + 1))) = phase (e (.inr n)) + 1
      rw [hph_inr, hph_inr]
      have hcast : ((n + 1).val : Fin k) = (n.val : Fin k) + 1 := by
        rw [hval_add1]
        split_ifs with hlt
        · rw [Nat.cast_add, Nat.cast_one]
        · have heq : n.val + 1 = k * L := by omega
          have h0 : ((n.val + 1 : ℕ) : Fin k) = 0 := by rw [heq, Nat.cast_mul]; simp
          rw [Nat.cast_add, Nat.cast_one] at h0
          rw [h0, Nat.cast_zero]
      rw [hcast]
      ring
  -- (7) D stays
  · intro x
    obtain ⟨s, rfl⟩ := e.surjective x
    rw [hT_e]
    cases s <;> simp [D, TS]
  -- (8) flag reverse
  · intro x y; exact Iff.rfl
  -- (9) anyPair
  · intro a b
    exact ⟨e (.inl a), e (.inl b), by simp [D], by simp [D], hph_inl a, hph_inl b, trivial⟩
  -- (10) outer
  · intro a
    let n : Fin (k * L) := ⟨(a + 1).val, lt_of_lt_of_le (a + 1).isLt (by nlinarith)⟩
    refine ⟨e (.inr n), by simp [D], ?_⟩
    rw [hph_inr]
    simp only [n, Fin.cast_val_eq_self, add_sub_cancel_right]
  -- (11) meet
  · intro x y hx hy hph
    obtain ⟨s1, rfl⟩ := e.surjective x
    obtain ⟨s2, rfl⟩ := e.surjective y
    cases s1 with
    | inr _ => simp [D] at hx
    | inl i =>
      cases s2 with
      | inl _ => simp [D] at hy
      | inr n =>
        rw [hph_inl, hph_inr] at hph
        obtain ⟨t0, m, hwt, hdt, hHdiff⟩ := hcontact1
        have hlt_star : m.val * L + t0.val < k * L := by
          have hm1 : m.val + 1 ≤ k := m.isLt
          have hmul : (m.val + 1) * L ≤ k * L := Nat.mul_le_mul_right L hm1
          rw [Nat.add_mul, one_mul] at hmul
          have := t0.isLt
          omega
        let n_star : Fin (k * L) := ⟨m.val * L + t0.val, hlt_star⟩
        let t_fin : Fin (k * L) := n_star - n
        have hLcast : (L : Fin k) = -1 := by
          rw [hL_def]
          have hk2 : 36 ≤ k ^ 2 := by nlinarith
          apply eq_neg_of_add_eq_zero_right
          rw [show (1 : Fin k) + ((k ^ 2 - 1 : ℕ) : Fin k) = ((1 + (k ^ 2 - 1) : ℕ) : Fin k) by push_cast; rfl]
          rw [show 1 + (k ^ 2 - 1) = k * k by rw [sq] at hk2 ⊢; omega, Nat.cast_mul]
          simp
        have hTy : (T ^ t_fin.val) (e (.inr n)) = e (.inr n_star) := by
          rw [hT_pow, hTS_inr]
          congr 2
          simp [t_fin, Fin.cast_val_eq_self]
        have hTx_idx : i + (t_fin.val : Fin k) = w t0 - m := by
          have hcast_sub : (t_fin.val : Fin k) = (n_star.val : Fin k) - (n.val : Fin k) := by
            have heq : (n + t_fin).val = n_star.val := by simp [t_fin]
            have hdiv : k ∣ k * L := dvd_mul_right k L
            have hmodk : (n.val + t_fin.val) % k = n_star.val % k := by
              rw [← heq, Fin.val_add, Nat.mod_mod_of_dvd _ hdiv]
            have hfin : ((n.val + t_fin.val : ℕ) : Fin k) = (n_star.val : Fin k) := by
              apply Fin.ext
              rw [Fin.val_natCast, Fin.val_natCast]
              exact hmodk
            rw [Nat.cast_add] at hfin
            exact eq_sub_of_add_eq' hfin
          rw [hph, hcast_sub]
          have hstar_cast : (n_star.val : Fin k) = (t0.val : Fin k) - m := by
            simp only [n_star, Nat.cast_add, Nat.cast_mul, hLcast, Fin.cast_val_eq_self]
            ring
          rw [hstar_cast, hwt]
          ring
        have hTx : (T ^ t_fin.val) (e (.inl i)) = e (.inl (w t0 - m)) := by
          rw [hT_pow, hTS_inl, hTx_idx]
        refine ⟨t_fin.val, ?_, ?_⟩
        · rw [hTx, hTy]
          funext j
          change (w t0 - m) + (j.castSucc.val : Fin k) = ext (m.val * L + t0.val + j.castSucc.val)
          fin_cases j
          · change (w t0 - m) + 0 = ext (m.val * L + t0.val + 0)
            rw [add_zero, Nat.add_zero, Nat.add_comm (m.val * L) t0.val, ext_add_mul_L,
                ext_lt_L t0.isLt, Fin.cast_val_eq_self]
          · change (w t0 - m) + 1 = ext (m.val * L + t0.val + 1)
            rw [show m.val * L + t0.val + 1 = (t0.val + 1) + m.val * L by omega,
                ext_add_mul_L, Fin.cast_val_eq_self]
            have hstep : ext (t0.val + 1) = ext t0.val + 1 := eq_add_of_sub_eq' hdt
            rw [hstep, ext_lt_L t0.isLt]
            ring
        · rw [hTx, hTy, hH_inl, hH_inr]
          apply (vec_eq_of_diff_and_sum hk (Hext n_star.val) (HD (w t0 - m)) ?_ ?_).symm
          · intro a b
            change (H0 a + prefCount (m.val * L + t0.val) a - (((m.val * L + t0.val + k - 1) / k : ℕ) : ℤ)) -
              (H0 b + prefCount (m.val * L + t0.val) b - (((m.val * L + t0.val + k - 1) / k : ℕ) : ℤ)) = _
            rw [prefCount_add_mul_L_tail, prefCount_add_mul_L_tail]
            have hb := block_diff m.val a b
            simp only [Fin.cast_val_eq_self] at hb ⊢
            have hc := hHdiff a b
            linarith
          · rw [sum_Hext, sum_HD]
            congr 1
            have hfin : ((n_star.val + k - 1 : ℕ) : Fin k) = w t0 - m := by
              have h1 : n_star.val + k - 1 + 1 = n_star.val + k := by omega
              have h2 : ((n_star.val + k - 1 : ℕ) : Fin k) + 1 = (n_star.val : Fin k) := by
                have h2' : ((n_star.val + k - 1 : ℕ) : Fin k) + ((1 : ℕ) : Fin k) = (n_star.val : Fin k) := by
                  rw [← Nat.cast_add, h1, Nat.cast_add]; simp
                simpa using h2'
              have hstar_cast : (n_star.val : Fin k) = (t0.val : Fin k) - m := by
                simp only [n_star, Nat.cast_add, Nat.cast_mul, hLcast, Fin.cast_val_eq_self]
                ring
              rw [eq_sub_of_add_eq h2, hstar_cast, hwt]
              ring
            have hv := congrArg Fin.val hfin
            simpa [Fin.val_natCast] using hv
  -- (12) lift
  · intro x hx
    obtain ⟨s1, rfl⟩ := e.surjective x
    cases s1 with
    | inr _ => simp [D] at hx
    | inl i =>
      let t_nat : ℕ := (-i).val
      let n2 : Fin (k * L) := ⟨2, by omega⟩
      let n_y : Fin (k * L) := n2 - (t_nat : Fin (k * L))
      have hTx : (T ^ t_nat) (e (.inl i)) = e (.inl 0) := by
        rw [hT_pow, hTS_inl]
        congr 2
        simp [t_nat, Fin.cast_val_eq_self]
      have hTy : (T ^ t_nat) (e (.inr n_y)) = e (.inr n2) := by
        rw [hT_pow, hTS_inr]
        congr 2
        simp [n_y]
      refine ⟨e (.inr n_y), by simp [D], ?_, t_nat, ?_, ?_⟩
      · rw [hph_inl, hph_inr]
        have hcast : (n_y.val : Fin k) = (2 : Fin k) - (t_nat : Fin k) := by
          have heq : (n_y + (t_nat : Fin (k * L))).val = n2.val := by simp [n_y]
          have hdiv : k ∣ k * L := dvd_mul_right k L
          have hmodk : (n_y.val + (t_nat : Fin (k * L)).val) % k = n2.val % k := by
            rw [← heq, Fin.val_add, Nat.mod_mod_of_dvd _ hdiv]
          have hmodt : (t_nat : Fin (k * L)).val % k = t_nat % k := by
            simp [Fin.val_natCast, Nat.mod_mod_of_dvd _ hdiv]
          have hfin : (n_y.val : Fin k) + (t_nat : Fin k) = (2 : Fin k) := by
            apply Fin.ext
            rw [Fin.val_add, Fin.val_natCast, Fin.val_natCast, Nat.add_mod, Nat.mod_mod, Nat.mod_mod,
                ← hmodt, ← Nat.add_mod, hmodk]
            change 2 % k = (2 : Fin k).val
            rfl
          exact eq_sub_of_add_eq hfin
        rw [hcast]
        have ht : (t_nat : Fin k) = -i := Fin.cast_val_eq_self (-i)
        rw [ht]
        ring
      · rw [hTx, hTy]
        funext j
        change (0 : Fin k) + (j.castSucc.val : Fin k) = ext (2 + j.castSucc.val)
        fin_cases j
        · change (0 : Fin k) + 0 = ext 2
          rw [add_zero, ext_lt_L (by omega), hw2]
        · change (0 : Fin k) + 1 = ext 3
          rw [zero_add, ext_lt_L (by omega), hw3]
      · intro a
        rw [hTx, hTy, hH_inl, hH_inr]
        have hHD0 : HD (0 : Fin k) a = 0 := by simp [HD]
        rw [hHD0, zero_add]
        change B1 a = H0 a + prefCount 2 a - (((2 + k - 1) / k : ℕ) : ℤ)
        rw [prefCount_succ, prefCount_succ, prefCount_zero, zero_add]
        rw [ext_lt_L (by omega), hw0]
        rw [ext_lt_L (by omega), hw1]
        have hdiv : (2 + k - 1) / k = 1 := by
          have : 2 + k - 1 = 1 + 1 * k := by omega
          rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
        rw [hdiv]
        dsimp only [B1, H0]
        by_cases ha : a = 0
        · subst ha; simp
        · have hav : a.val ≠ 0 := fun h => ha (Fin.ext h)
          simp [ha, hav, eq_comm]

theorem main : H1 → H2 → OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 k _ hk
  by_cases hle : k ≤ 9
  · exact diffWord_to_target k hk (h1 k hk hle)
  · exact diffWord_to_target k hk (h2 k (by omega))

end OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
