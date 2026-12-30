import OMAStatements.S_oeis_a183910
import Mathlib

/-!
# A183910: nondecreasing arrangements of n+2 numbers in 0..7, each the sum mod 8 of two others

Write N = n + 2. A nondecreasing arrangement s of N numbers in 0..7 is fixed by the numbers
α, β, γ, δ, ε, ζ, η of its entries 0, ..., 6 (the remaining N - (α + β + γ + δ + ε + ζ + η) entries are 7): s is the step
arrangement of these counts. Each number is the sum mod 8 of two others exactly when the
counts satisfy the condition `mc` below (for each present value v, one of the pairs u + w = v
mod 8 is available among the other entries). So a(n) is the number F(N) of count vectors of
sum N satisfying `mc`.

`mc` only looks at min(α, 3) and min(cv, 2) for v ≥ 1. For a condition R that does not
change when a coordinate at or above its threshold K grows by one, moving that coordinate by
one gives F_R(N+1) - F_R(N) = F_{R, c ≤ K}(N+1) - F_{R, c < K}(N). Doing this for the 8
coordinates in turn, the difference of order 8 of F at N is a signed sum of counts of vectors
bounded in every coordinate, which all vanish once N ≥ 10. This is the recurrence for
n ≥ 16; a(0), ..., a(15) are computed by the kernel from the count vectors, which settles
the remaining n > 11 and the g.f.
-/

namespace OMA.P183910

open OMA.S_oeis_a183910 PowerSeries

/-- The value at position p of the step arrangement with the given counts. -/
def sv (α β γ δ ε ζ η p : ℕ) : ℕ :=
  if p < α then 0 else if p < α + β then 1 else if p < α + β + γ then 2 else if p < α + β + γ + δ then 3 else if p < α + β + γ + δ + ε then 4 else if p < α + β + γ + δ + ε + ζ then 5 else if p < α + β + γ + δ + ε + ζ + η then 6 else 7

lemma sv_spec (α β γ δ ε ζ η p : ℕ) :
    (p < α ∧ sv α β γ δ ε ζ η p = 0) ∨
    (α ≤ p ∧ p < α + β ∧ sv α β γ δ ε ζ η p = 1) ∨
    (α + β ≤ p ∧ p < α + β + γ ∧ sv α β γ δ ε ζ η p = 2) ∨
    (α + β + γ ≤ p ∧ p < α + β + γ + δ ∧ sv α β γ δ ε ζ η p = 3) ∨
    (α + β + γ + δ ≤ p ∧ p < α + β + γ + δ + ε ∧ sv α β γ δ ε ζ η p = 4) ∨
    (α + β + γ + δ + ε ≤ p ∧ p < α + β + γ + δ + ε + ζ ∧ sv α β γ δ ε ζ η p = 5) ∨
    (α + β + γ + δ + ε + ζ ≤ p ∧ p < α + β + γ + δ + ε + ζ + η ∧ sv α β γ δ ε ζ η p = 6) ∨
    (α + β + γ + δ + ε + ζ + η ≤ p ∧ sv α β γ δ ε ζ η p = 7) := by
  unfold sv
  split_ifs <;> omega

lemma sv0 (α β γ δ ε ζ η p : ℕ) (h : p < α) :
    sv α β γ δ ε ζ η p = 0 := by
  have := sv_spec α β γ δ ε ζ η p
  omega

lemma sv1 (α β γ δ ε ζ η p : ℕ) (h1 : α ≤ p) (h2 : p < α + β) :
    sv α β γ δ ε ζ η p = 1 := by
  have := sv_spec α β γ δ ε ζ η p
  omega

lemma sv2 (α β γ δ ε ζ η p : ℕ) (h1 : α + β ≤ p) (h2 : p < α + β + γ) :
    sv α β γ δ ε ζ η p = 2 := by
  have := sv_spec α β γ δ ε ζ η p
  omega

lemma sv3 (α β γ δ ε ζ η p : ℕ) (h1 : α + β + γ ≤ p) (h2 : p < α + β + γ + δ) :
    sv α β γ δ ε ζ η p = 3 := by
  have := sv_spec α β γ δ ε ζ η p
  omega

lemma sv4 (α β γ δ ε ζ η p : ℕ) (h1 : α + β + γ + δ ≤ p) (h2 : p < α + β + γ + δ + ε) :
    sv α β γ δ ε ζ η p = 4 := by
  have := sv_spec α β γ δ ε ζ η p
  omega

lemma sv5 (α β γ δ ε ζ η p : ℕ) (h1 : α + β + γ + δ + ε ≤ p) (h2 : p < α + β + γ + δ + ε + ζ) :
    sv α β γ δ ε ζ η p = 5 := by
  have := sv_spec α β γ δ ε ζ η p
  omega

lemma sv6 (α β γ δ ε ζ η p : ℕ) (h1 : α + β + γ + δ + ε + ζ ≤ p) (h2 : p < α + β + γ + δ + ε + ζ + η) :
    sv α β γ δ ε ζ η p = 6 := by
  have := sv_spec α β γ δ ε ζ η p
  omega

lemma sv7 (α β γ δ ε ζ η p : ℕ) (h1 : α + β + γ + δ + ε + ζ + η ≤ p) :
    sv α β γ δ ε ζ η p = 7 := by
  have := sv_spec α β γ δ ε ζ η p
  omega

/-- The step arrangement with the given counts. -/
def st (N α β γ δ ε ζ η : ℕ) : Fin N → Fin 8 := fun i =>
  ⟨sv α β γ δ ε ζ η i.val, by
    have := sv_spec α β γ δ ε ζ η i.val
    omega⟩

lemma st_val (N α β γ δ ε ζ η : ℕ) (i : Fin N) :
    (st N α β γ δ ε ζ η i).val = sv α β γ δ ε ζ η i.val := rfl

/-- A present 0 is the sum mod 8 of two other entries. -/
def k0 (α β γ δ ε ζ η θ : ℕ) : Prop :=
  0 < α → (3 ≤ α ∨ (0 < β ∧ 0 < θ) ∨ (0 < γ ∧ 0 < η) ∨ (0 < δ ∧ 0 < ζ) ∨ 2 ≤ ε)

instance k0Dec (α β γ δ ε ζ η θ : ℕ) : Decidable (k0 α β γ δ ε ζ η θ) := by
  unfold k0
  infer_instance

/-- A present 1 is the sum mod 8 of two other entries. -/
def k1 (α β γ δ ε ζ η θ : ℕ) : Prop :=
  0 < β → ((2 ≤ β ∧ 0 < α) ∨ (0 < γ ∧ 0 < θ) ∨ (0 < δ ∧ 0 < η) ∨ (0 < ε ∧ 0 < ζ))

instance k1Dec (α β γ δ ε ζ η θ : ℕ) : Decidable (k1 α β γ δ ε ζ η θ) := by
  unfold k1
  infer_instance

/-- A present 2 is the sum mod 8 of two other entries. -/
def k2 (α β γ δ ε ζ η θ : ℕ) : Prop :=
  0 < γ → ((2 ≤ γ ∧ 0 < α) ∨ 2 ≤ β ∨ (0 < δ ∧ 0 < θ) ∨ (0 < ε ∧ 0 < η) ∨ 2 ≤ ζ)

instance k2Dec (α β γ δ ε ζ η θ : ℕ) : Decidable (k2 α β γ δ ε ζ η θ) := by
  unfold k2
  infer_instance

/-- A present 3 is the sum mod 8 of two other entries. -/
def k3 (α β γ δ ε ζ η θ : ℕ) : Prop :=
  0 < δ → ((2 ≤ δ ∧ 0 < α) ∨ (0 < β ∧ 0 < γ) ∨ (0 < ε ∧ 0 < θ) ∨ (0 < ζ ∧ 0 < η))

instance k3Dec (α β γ δ ε ζ η θ : ℕ) : Decidable (k3 α β γ δ ε ζ η θ) := by
  unfold k3
  infer_instance

/-- A present 4 is the sum mod 8 of two other entries. -/
def k4 (α β γ δ ε ζ η θ : ℕ) : Prop :=
  0 < ε → ((2 ≤ ε ∧ 0 < α) ∨ (0 < β ∧ 0 < δ) ∨ 2 ≤ γ ∨ (0 < ζ ∧ 0 < θ) ∨ 2 ≤ η)

instance k4Dec (α β γ δ ε ζ η θ : ℕ) : Decidable (k4 α β γ δ ε ζ η θ) := by
  unfold k4
  infer_instance

/-- A present 5 is the sum mod 8 of two other entries. -/
def k5 (α β γ δ ε ζ η θ : ℕ) : Prop :=
  0 < ζ → ((2 ≤ ζ ∧ 0 < α) ∨ (0 < β ∧ 0 < ε) ∨ (0 < γ ∧ 0 < δ) ∨ (0 < η ∧ 0 < θ))

instance k5Dec (α β γ δ ε ζ η θ : ℕ) : Decidable (k5 α β γ δ ε ζ η θ) := by
  unfold k5
  infer_instance

/-- A present 6 is the sum mod 8 of two other entries. -/
def k6 (α β γ δ ε ζ η θ : ℕ) : Prop :=
  0 < η → ((2 ≤ η ∧ 0 < α) ∨ (0 < β ∧ 0 < ζ) ∨ (0 < γ ∧ 0 < ε) ∨ 2 ≤ δ ∨ 2 ≤ θ)

instance k6Dec (α β γ δ ε ζ η θ : ℕ) : Decidable (k6 α β γ δ ε ζ η θ) := by
  unfold k6
  infer_instance

/-- A present 7 is the sum mod 8 of two other entries. -/
def k7 (α β γ δ ε ζ η θ : ℕ) : Prop :=
  0 < θ → ((2 ≤ θ ∧ 0 < α) ∨ (0 < β ∧ 0 < η) ∨ (0 < γ ∧ 0 < ζ) ∨ (0 < δ ∧ 0 < ε))

instance k7Dec (α β γ δ ε ζ η θ : ℕ) : Decidable (k7 α β γ δ ε ζ η θ) := by
  unfold k7
  infer_instance

/-- The condition on the counts of 0, ..., 7. -/
def mc (α β γ δ ε ζ η θ : ℕ) : Prop :=
  k0 α β γ δ ε ζ η θ ∧ k1 α β γ δ ε ζ η θ ∧ k2 α β γ δ ε ζ η θ ∧ k3 α β γ δ ε ζ η θ ∧ k4 α β γ δ ε ζ η θ ∧ k5 α β γ δ ε ζ η θ ∧ k6 α β γ δ ε ζ η θ ∧ k7 α β γ δ ε ζ η θ

instance mcDec (α β γ δ ε ζ η θ : ℕ) : Decidable (mc α β γ δ ε ζ η θ) := by
  unfold mc
  infer_instance

/-- `k0` as a Boolean, for the kernel. -/
def kb0 (α β γ δ ε ζ η θ : ℕ) : Bool :=
  Nat.ble α 0 || (Nat.ble 3 α || (Nat.ble 1 β && Nat.ble 1 θ) || (Nat.ble 1 γ && Nat.ble 1 η) || (Nat.ble 1 δ && Nat.ble 1 ζ) || Nat.ble 2 ε)

lemma kb0_iff (α β γ δ ε ζ η θ : ℕ) : kb0 α β γ δ ε ζ η θ = true ↔ k0 α β γ δ ε ζ η θ := by
  unfold kb0 k0
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k1` as a Boolean, for the kernel. -/
def kb1 (α β γ δ ε ζ η θ : ℕ) : Bool :=
  Nat.ble β 0 || ((Nat.ble 2 β && Nat.ble 1 α) || (Nat.ble 1 γ && Nat.ble 1 θ) || (Nat.ble 1 δ && Nat.ble 1 η) || (Nat.ble 1 ε && Nat.ble 1 ζ))

lemma kb1_iff (α β γ δ ε ζ η θ : ℕ) : kb1 α β γ δ ε ζ η θ = true ↔ k1 α β γ δ ε ζ η θ := by
  unfold kb1 k1
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k2` as a Boolean, for the kernel. -/
def kb2 (α β γ δ ε ζ η θ : ℕ) : Bool :=
  Nat.ble γ 0 || ((Nat.ble 2 γ && Nat.ble 1 α) || Nat.ble 2 β || (Nat.ble 1 δ && Nat.ble 1 θ) || (Nat.ble 1 ε && Nat.ble 1 η) || Nat.ble 2 ζ)

lemma kb2_iff (α β γ δ ε ζ η θ : ℕ) : kb2 α β γ δ ε ζ η θ = true ↔ k2 α β γ δ ε ζ η θ := by
  unfold kb2 k2
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k3` as a Boolean, for the kernel. -/
def kb3 (α β γ δ ε ζ η θ : ℕ) : Bool :=
  Nat.ble δ 0 || ((Nat.ble 2 δ && Nat.ble 1 α) || (Nat.ble 1 β && Nat.ble 1 γ) || (Nat.ble 1 ε && Nat.ble 1 θ) || (Nat.ble 1 ζ && Nat.ble 1 η))

lemma kb3_iff (α β γ δ ε ζ η θ : ℕ) : kb3 α β γ δ ε ζ η θ = true ↔ k3 α β γ δ ε ζ η θ := by
  unfold kb3 k3
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k4` as a Boolean, for the kernel. -/
def kb4 (α β γ δ ε ζ η θ : ℕ) : Bool :=
  Nat.ble ε 0 || ((Nat.ble 2 ε && Nat.ble 1 α) || (Nat.ble 1 β && Nat.ble 1 δ) || Nat.ble 2 γ || (Nat.ble 1 ζ && Nat.ble 1 θ) || Nat.ble 2 η)

lemma kb4_iff (α β γ δ ε ζ η θ : ℕ) : kb4 α β γ δ ε ζ η θ = true ↔ k4 α β γ δ ε ζ η θ := by
  unfold kb4 k4
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k5` as a Boolean, for the kernel. -/
def kb5 (α β γ δ ε ζ η θ : ℕ) : Bool :=
  Nat.ble ζ 0 || ((Nat.ble 2 ζ && Nat.ble 1 α) || (Nat.ble 1 β && Nat.ble 1 ε) || (Nat.ble 1 γ && Nat.ble 1 δ) || (Nat.ble 1 η && Nat.ble 1 θ))

lemma kb5_iff (α β γ δ ε ζ η θ : ℕ) : kb5 α β γ δ ε ζ η θ = true ↔ k5 α β γ δ ε ζ η θ := by
  unfold kb5 k5
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k6` as a Boolean, for the kernel. -/
def kb6 (α β γ δ ε ζ η θ : ℕ) : Bool :=
  Nat.ble η 0 || ((Nat.ble 2 η && Nat.ble 1 α) || (Nat.ble 1 β && Nat.ble 1 ζ) || (Nat.ble 1 γ && Nat.ble 1 ε) || Nat.ble 2 δ || Nat.ble 2 θ)

lemma kb6_iff (α β γ δ ε ζ η θ : ℕ) : kb6 α β γ δ ε ζ η θ = true ↔ k6 α β γ δ ε ζ η θ := by
  unfold kb6 k6
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `k7` as a Boolean, for the kernel. -/
def kb7 (α β γ δ ε ζ η θ : ℕ) : Bool :=
  Nat.ble θ 0 || ((Nat.ble 2 θ && Nat.ble 1 α) || (Nat.ble 1 β && Nat.ble 1 η) || (Nat.ble 1 γ && Nat.ble 1 ζ) || (Nat.ble 1 δ && Nat.ble 1 ε))

lemma kb7_iff (α β γ δ ε ζ η θ : ℕ) : kb7 α β γ δ ε ζ η θ = true ↔ k7 α β γ δ ε ζ η θ := by
  unfold kb7 k7
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- `mc` as a Boolean, for the kernel. -/
def mcb (α β γ δ ε ζ η θ : ℕ) : Bool :=
  kb0 α β γ δ ε ζ η θ && (kb1 α β γ δ ε ζ η θ && (kb2 α β γ δ ε ζ η θ && (kb3 α β γ δ ε ζ η θ && (kb4 α β γ δ ε ζ η θ && (kb5 α β γ δ ε ζ η θ && (kb6 α β γ δ ε ζ η θ && (kb7 α β γ δ ε ζ η θ)))))))

lemma mcb_iff (α β γ δ ε ζ η θ : ℕ) : mcb α β γ δ ε ζ η θ = true ↔ mc α β γ δ ε ζ η θ := by
  unfold mcb mc
  simp only [Bool.and_eq_true, kb0_iff, kb1_iff, kb2_iff, kb3_iff, kb4_iff, kb5_iff, kb6_iff, kb7_iff]

lemma mcb_ite (α β γ δ ε ζ η θ : ℕ) :
    (bif mcb α β γ δ ε ζ η θ then 1 else 0 : ℕ) = if mc α β γ δ ε ζ η θ then 1 else 0 := by
  by_cases h : mc α β γ δ ε ζ η θ
  · simp only [if_pos h, (mcb_iff α β γ δ ε ζ η θ).2 h, cond_true]
  · have hb : mcb α β γ δ ε ζ η θ = false := by
      cases hm : mcb α β γ δ ε ζ η θ
      · rfl
      · exact absurd ((mcb_iff α β γ δ ε ζ η θ).1 hm) h
    simp only [if_neg h, hb, cond_false]

/-- The sum of f over 0, ..., k - 1, by plain recursion, for the kernel. -/
noncomputable def sumTo (f : ℕ → ℕ) (k : ℕ) : ℕ := Nat.rec 0 (fun i acc => acc + f i) k

lemma sumTo_eq (f : ℕ → ℕ) (k : ℕ) : sumTo f k = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero =>
    show (0 : ℕ) = _
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

lemma card_lt (N m : ℕ) (hm : m ≤ N) :
    (Finset.univ.filter (fun j : Fin N => j.val < m)).card = m := by
  rw [← Finset.card_range m]
  apply Finset.card_bij (fun j _ => j.val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simpa using hj
  · intro j1 _ j2 _ h
    exact Fin.ext h
  · intro b hb
    simp only [Finset.mem_range] at hb
    exact ⟨⟨b, by omega⟩, by simp [hb], rfl⟩

/-- The number of entries of s below v. -/
def cnt {N : ℕ} (s : Fin N → Fin 8) (v : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => (s j).val < v)).card

lemma mono_iff {N : ℕ} (s : Fin N → Fin 8) (hs : ∀ i j : Fin N, i ≤ j → s i ≤ s j) (v : ℕ)
    (i : Fin N) : (s i).val < v ↔ i.val < cnt s v := by
  unfold cnt
  have hi := i.is_lt
  constructor
  · intro h
    have hsub : Finset.univ.filter (fun j : Fin N => j.val < i.val + 1) ⊆
        Finset.univ.filter (fun j : Fin N => (s j).val < v) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have := hs j i (by rw [Fin.le_iff_val_le_val]; omega)
      rw [Fin.le_iff_val_le_val] at this
      omega
    have := Finset.card_le_card hsub
    rw [card_lt N (i.val + 1) (by omega)] at this
    omega
  · intro h
    by_contra hc
    have hsub : Finset.univ.filter (fun j : Fin N => (s j).val < v) ⊆
        Finset.univ.filter (fun j : Fin N => j.val < i.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hji
      have := hs i j (by rw [Fin.le_iff_val_le_val]; omega)
      rw [Fin.le_iff_val_le_val] at this
      omega
    have := Finset.card_le_card hsub
    rw [card_lt N i.val (by omega)] at this
    omega

lemma cnt_mono {N : ℕ} (s : Fin N → Fin 8) (v w : ℕ) (h : v ≤ w) : cnt s v ≤ cnt s w := by
  unfold cnt
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

lemma cnt_le {N : ℕ} (s : Fin N → Fin 8) (v : ℕ) : cnt s v ≤ N := by
  unfold cnt
  have h := Finset.card_filter_le Finset.univ (fun j : Fin N => (s j).val < v)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- A nondecreasing arrangement is the step arrangement of its counts. -/
lemma st_eq {N : ℕ} (s : Fin N → Fin 8) (hs : ∀ i j : Fin N, i ≤ j → s i ≤ s j) :
    st N (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4) (cnt s 6 - cnt s 5) (cnt s 7 - cnt s 6) = s := by
  funext i
  have h1 := mono_iff s hs 1 i
  have h2 := mono_iff s hs 2 i
  have h3 := mono_iff s hs 3 i
  have h4 := mono_iff s hs 4 i
  have h5 := mono_iff s hs 5 i
  have h6 := mono_iff s hs 6 i
  have h7 := mono_iff s hs 7 i
  have m1 := cnt_mono s 1 2 (by norm_num)
  have m2 := cnt_mono s 2 3 (by norm_num)
  have m3 := cnt_mono s 3 4 (by norm_num)
  have m4 := cnt_mono s 4 5 (by norm_num)
  have m5 := cnt_mono s 5 6 (by norm_num)
  have m6 := cnt_mono s 6 7 (by norm_num)
  have hlt := (s i).is_lt
  apply Fin.ext
  rw [st_val]
  have := sv_spec (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4) (cnt s 6 - cnt s 5) (cnt s 7 - cnt s 6) i.val
  omega

lemma st_mono (N α β γ δ ε ζ η : ℕ) :
    ∀ i j : Fin N, i ≤ j → st N α β γ δ ε ζ η i ≤ st N α β γ δ ε ζ η j := by
  intro i j hij
  rw [Fin.le_iff_val_le_val] at hij ⊢
  rw [st_val, st_val]
  rcases sv_spec α β γ δ ε ζ η i.val with si | si | si | si | si | si | si | si <;>
  rcases sv_spec α β γ δ ε ζ η j.val with sj | sj | sj | sj | sj | sj | sj | sj <;>
  omega

lemma cnt_st_aux (N α β γ δ ε ζ η v t : ℕ) (ht : t ≤ N)
    (h : ∀ j : Fin N, (st N α β γ δ ε ζ η j).val < v ↔ j.val < t) :
    cnt (st N α β γ δ ε ζ η) v = t := by
  unfold cnt
  rw [Finset.filter_congr (fun j _ => h j)]
  exact card_lt N t ht

lemma card_st (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) :
    cnt (st N α β γ δ ε ζ η) 1 = α ∧
    cnt (st N α β γ δ ε ζ η) 2 = α + β ∧
    cnt (st N α β γ δ ε ζ η) 3 = α + β + γ ∧
    cnt (st N α β γ δ ε ζ η) 4 = α + β + γ + δ ∧
    cnt (st N α β γ δ ε ζ η) 5 = α + β + γ + δ + ε ∧
    cnt (st N α β γ δ ε ζ η) 6 = α + β + γ + δ + ε + ζ ∧
    cnt (st N α β γ δ ε ζ η) 7 = α + β + γ + δ + ε + ζ + η := by
  refine ⟨cnt_st_aux N α β γ δ ε ζ η 1 (α) (by omega) ?_,
    cnt_st_aux N α β γ δ ε ζ η 2 (α + β) (by omega) ?_,
    cnt_st_aux N α β γ δ ε ζ η 3 (α + β + γ) (by omega) ?_,
    cnt_st_aux N α β γ δ ε ζ η 4 (α + β + γ + δ) (by omega) ?_,
    cnt_st_aux N α β γ δ ε ζ η 5 (α + β + γ + δ + ε) (by omega) ?_,
    cnt_st_aux N α β γ δ ε ζ η 6 (α + β + γ + δ + ε + ζ) (by omega) ?_,
    cnt_st_aux N α β γ δ ε ζ η 7 (α + β + γ + δ + ε + ζ + η) (by omega) ?_⟩
  · intro j
    rw [st_val]
    have := sv_spec α β γ δ ε ζ η j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec α β γ δ ε ζ η j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec α β γ δ ε ζ η j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec α β γ δ ε ζ η j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec α β γ δ ε ζ η j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec α β γ δ ε ζ η j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec α β γ δ ε ζ η j.val
    omega

/-- Position i of the step arrangement is the sum mod 8 of two others. -/
abbrev Wit (N α β γ δ ε ζ η : ℕ) (i : Fin N) : Prop :=
  ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
    ((st N α β γ δ ε ζ η i) : ℕ) =
      (((st N α β γ δ ε ζ η j) : ℕ) + ((st N α β γ δ ε ζ η k) : ℕ)) % 8

lemma P_at (N α β γ δ ε ζ η : ℕ)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (p : ℕ) (hp : p < N) :
    ∃ x y : ℕ, x < N ∧ y < N ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y ∧
      sv α β γ δ ε ζ η p = (sv α β γ δ ε ζ η x + sv α β γ δ ε ζ η y) % 8 := by
  obtain ⟨j, k, hj, hk, hjk, he⟩ := h ⟨p, hp⟩
  exact ⟨j.val, k.val, j.is_lt, k.is_lt, fun e => hj (Fin.ext e), fun e => hk (Fin.ext e),
    fun e => hjk (Fin.ext e), he⟩

set_option maxHeartbeats 1000000 in
lemma pm0 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (hp : 0 < α) :
    3 ≤ α ∨ (0 < β ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ (0 < γ ∧ 0 < η) ∨ (0 < δ ∧ 0 < ζ) ∨ 2 ≤ ε := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N α β γ δ ε ζ η h (0) (by omega)
  have e1 := sv0 α β γ δ ε ζ η (0) (by omega)
  rcases sv_spec α β γ δ ε ζ η x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec α β γ δ ε ζ η y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm1 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (hp : 0 < β) :
    (2 ≤ β ∧ 0 < α) ∨ (0 < γ ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ (0 < δ ∧ 0 < η) ∨ (0 < ε ∧ 0 < ζ) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N α β γ δ ε ζ η h (α) (by omega)
  have e1 := sv1 α β γ δ ε ζ η (α) (by omega) (by omega)
  rcases sv_spec α β γ δ ε ζ η x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec α β γ δ ε ζ η y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm2 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (hp : 0 < γ) :
    (2 ≤ γ ∧ 0 < α) ∨ 2 ≤ β ∨ (0 < δ ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ (0 < ε ∧ 0 < η) ∨ 2 ≤ ζ := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N α β γ δ ε ζ η h (α + β) (by omega)
  have e1 := sv2 α β γ δ ε ζ η (α + β) (by omega) (by omega)
  rcases sv_spec α β γ δ ε ζ η x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec α β γ δ ε ζ η y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm3 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (hp : 0 < δ) :
    (2 ≤ δ ∧ 0 < α) ∨ (0 < β ∧ 0 < γ) ∨ (0 < ε ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ (0 < ζ ∧ 0 < η) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N α β γ δ ε ζ η h (α + β + γ) (by omega)
  have e1 := sv3 α β γ δ ε ζ η (α + β + γ) (by omega) (by omega)
  rcases sv_spec α β γ δ ε ζ η x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec α β γ δ ε ζ η y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm4 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (hp : 0 < ε) :
    (2 ≤ ε ∧ 0 < α) ∨ (0 < β ∧ 0 < δ) ∨ 2 ≤ γ ∨ (0 < ζ ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ 2 ≤ η := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N α β γ δ ε ζ η h (α + β + γ + δ) (by omega)
  have e1 := sv4 α β γ δ ε ζ η (α + β + γ + δ) (by omega) (by omega)
  rcases sv_spec α β γ δ ε ζ η x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec α β γ δ ε ζ η y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm5 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (hp : 0 < ζ) :
    (2 ≤ ζ ∧ 0 < α) ∨ (0 < β ∧ 0 < ε) ∨ (0 < γ ∧ 0 < δ) ∨ (0 < η ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N α β γ δ ε ζ η h (α + β + γ + δ + ε) (by omega)
  have e1 := sv5 α β γ δ ε ζ η (α + β + γ + δ + ε) (by omega) (by omega)
  rcases sv_spec α β γ δ ε ζ η x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec α β γ δ ε ζ η y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm6 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (hp : 0 < η) :
    (2 ≤ η ∧ 0 < α) ∨ (0 < β ∧ 0 < ζ) ∨ (0 < γ ∧ 0 < ε) ∨ 2 ≤ δ ∨ 2 ≤ N - (α + β + γ + δ + ε + ζ + η) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N α β γ δ ε ζ η h (α + β + γ + δ + ε + ζ) (by omega)
  have e1 := sv6 α β γ δ ε ζ η (α + β + γ + δ + ε + ζ) (by omega) (by omega)
  rcases sv_spec α β γ δ ε ζ η x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec α β γ δ ε ζ η y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm7 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (hp : 0 < N - (α + β + γ + δ + ε + ζ + η)) :
    (2 ≤ N - (α + β + γ + δ + ε + ζ + η) ∧ 0 < α) ∨ (0 < β ∧ 0 < η) ∨ (0 < γ ∧ 0 < ζ) ∨ (0 < δ ∧ 0 < ε) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N α β γ δ ε ζ η h (α + β + γ + δ + ε + ζ + η) (by omega)
  have e1 := sv7 α β γ δ ε ζ η (α + β + γ + δ + ε + ζ + η) (by omega)
  rcases sv_spec α β γ δ ε ζ η x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec α β γ δ ε ζ η y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

lemma P_imp_mc (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i) :
    mc α β γ δ ε ζ η (N - (α + β + γ + δ + ε + ζ + η)) := by
  unfold mc k0 k1 k2 k3 k4 k5 k6 k7
  exact ⟨fun hp => pm0 N α β γ δ ε ζ η hle h hp,
    fun hp => pm1 N α β γ δ ε ζ η hle h hp,
    fun hp => pm2 N α β γ δ ε ζ η hle h hp,
    fun hp => pm3 N α β γ δ ε ζ η hle h hp,
    fun hp => pm4 N α β γ δ ε ζ η hle h hp,
    fun hp => pm5 N α β γ δ ε ζ η hle h hp,
    fun hp => pm6 N α β γ δ ε ζ η hle h hp,
    fun hp => pm7 N α β γ δ ε ζ η hle h hp⟩

lemma wit {N α β γ δ ε ζ η : ℕ} {i : Fin N} (p q : ℕ)
    (h : p < N ∧ q < N ∧ p ≠ i.val ∧ q ≠ i.val ∧ p ≠ q ∧
      sv α β γ δ ε ζ η i.val = (sv α β γ δ ε ζ η p + sv α β γ δ ε ζ η q) % 8 := by
      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
      simp (disch := omega) only [sv, if_pos, if_neg] <;> decide) :
    Wit N α β γ δ ε ζ η i := by
  obtain ⟨hp,hq,hpi,hqi,hpq,hv⟩ := h
  exact ⟨⟨p,hp⟩, ⟨q,hq⟩, fun e => hpi (congrArg Fin.val e),
    fun e => hqi (congrArg Fin.val e), fun e => hpq (congrArg Fin.val e), hv⟩

set_option maxHeartbeats 2500000 in
lemma blk0 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) (i : Fin N)
    (b1 : i.val < α)
    (hk : 3 ≤ α ∨ (0 < β ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ (0 < γ ∧ 0 < η) ∨ (0 < δ ∧ 0 < ζ) ∨ 2 ≤ ε) :
    Wit N α β γ δ ε ζ η i := by
  have hi := i.is_lt
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val) with h0 | h0 | h0
    · exact wit (1) (2)
    · exact wit (0) (2)
    · exact wit (0) (1)
  · exact wit (α) (α + β + γ + δ + ε + ζ + η)
  · exact wit (α + β) (α + β + γ + δ + ε + ζ)
  · exact wit (α + β + γ) (α + β + γ + δ + ε)
  · exact wit (α + β + γ + δ) (α + β + γ + δ + 1)

set_option maxHeartbeats 2500000 in
lemma blk1 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) (i : Fin N)
    (b0 : α ≤ i.val) (b1 : i.val < α + β)
    (hk : (2 ≤ β ∧ 0 < α) ∨ (0 < γ ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ (0 < δ ∧ 0 < η) ∨ (0 < ε ∧ 0 < ζ)) :
    Wit N α β γ δ ε ζ η i := by
  have hi := i.is_lt
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = α ∨ α < i.val) with h0 | h0
    · exact wit (0) (α + 1)
    · exact wit (0) (α)
  · exact wit (α + β) (α + β + γ + δ + ε + ζ + η)
  · exact wit (α + β + γ) (α + β + γ + δ + ε + ζ)
  · exact wit (α + β + γ + δ) (α + β + γ + δ + ε)

set_option maxHeartbeats 2500000 in
lemma blk2 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) (i : Fin N)
    (b0 : α + β ≤ i.val) (b1 : i.val < α + β + γ)
    (hk : (2 ≤ γ ∧ 0 < α) ∨ 2 ≤ β ∨ (0 < δ ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ (0 < ε ∧ 0 < η) ∨ 2 ≤ ζ) :
    Wit N α β γ δ ε ζ η i := by
  have hi := i.is_lt
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = α + β ∨ α + β < i.val) with h0 | h0
    · exact wit (0) (α + β + 1)
    · exact wit (0) (α + β)
  · exact wit (α) (α + 1)
  · exact wit (α + β + γ) (α + β + γ + δ + ε + ζ + η)
  · exact wit (α + β + γ + δ) (α + β + γ + δ + ε + ζ)
  · exact wit (α + β + γ + δ + ε) (α + β + γ + δ + ε + 1)

set_option maxHeartbeats 2500000 in
lemma blk3 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) (i : Fin N)
    (b0 : α + β + γ ≤ i.val) (b1 : i.val < α + β + γ + δ)
    (hk : (2 ≤ δ ∧ 0 < α) ∨ (0 < β ∧ 0 < γ) ∨ (0 < ε ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ (0 < ζ ∧ 0 < η)) :
    Wit N α β γ δ ε ζ η i := by
  have hi := i.is_lt
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = α + β + γ ∨ α + β + γ < i.val) with h0 | h0
    · exact wit (0) (α + β + γ + 1)
    · exact wit (0) (α + β + γ)
  · exact wit (α) (α + β)
  · exact wit (α + β + γ + δ) (α + β + γ + δ + ε + ζ + η)
  · exact wit (α + β + γ + δ + ε) (α + β + γ + δ + ε + ζ)

set_option maxHeartbeats 2500000 in
lemma blk4 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) (i : Fin N)
    (b0 : α + β + γ + δ ≤ i.val) (b1 : i.val < α + β + γ + δ + ε)
    (hk : (2 ≤ ε ∧ 0 < α) ∨ (0 < β ∧ 0 < δ) ∨ 2 ≤ γ ∨ (0 < ζ ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ 2 ≤ η) :
    Wit N α β γ δ ε ζ η i := by
  have hi := i.is_lt
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = α + β + γ + δ ∨ α + β + γ + δ < i.val) with h0 | h0
    · exact wit (0) (α + β + γ + δ + 1)
    · exact wit (0) (α + β + γ + δ)
  · exact wit (α) (α + β + γ)
  · exact wit (α + β) (α + β + 1)
  · exact wit (α + β + γ + δ + ε) (α + β + γ + δ + ε + ζ + η)
  · exact wit (α + β + γ + δ + ε + ζ) (α + β + γ + δ + ε + ζ + 1)

set_option maxHeartbeats 2500000 in
lemma blk5 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) (i : Fin N)
    (b0 : α + β + γ + δ + ε ≤ i.val) (b1 : i.val < α + β + γ + δ + ε + ζ)
    (hk : (2 ≤ ζ ∧ 0 < α) ∨ (0 < β ∧ 0 < ε) ∨ (0 < γ ∧ 0 < δ) ∨ (0 < η ∧ 0 < N - (α + β + γ + δ + ε + ζ + η))) :
    Wit N α β γ δ ε ζ η i := by
  have hi := i.is_lt
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = α + β + γ + δ + ε ∨ α + β + γ + δ + ε < i.val) with h0 | h0
    · exact wit (0) (α + β + γ + δ + ε + 1)
    · exact wit (0) (α + β + γ + δ + ε)
  · exact wit (α) (α + β + γ + δ)
  · exact wit (α + β) (α + β + γ)
  · exact wit (α + β + γ + δ + ε + ζ) (α + β + γ + δ + ε + ζ + η)

set_option maxHeartbeats 2500000 in
lemma blk6 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) (i : Fin N)
    (b0 : α + β + γ + δ + ε + ζ ≤ i.val) (b1 : i.val < α + β + γ + δ + ε + ζ + η)
    (hk : (2 ≤ η ∧ 0 < α) ∨ (0 < β ∧ 0 < ζ) ∨ (0 < γ ∧ 0 < ε) ∨ 2 ≤ δ ∨ 2 ≤ N - (α + β + γ + δ + ε + ζ + η)) :
    Wit N α β γ δ ε ζ η i := by
  have hi := i.is_lt
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = α + β + γ + δ + ε + ζ ∨ α + β + γ + δ + ε + ζ < i.val) with h0 | h0
    · exact wit (0) (α + β + γ + δ + ε + ζ + 1)
    · exact wit (0) (α + β + γ + δ + ε + ζ)
  · exact wit (α) (α + β + γ + δ + ε)
  · exact wit (α + β) (α + β + γ + δ)
  · exact wit (α + β + γ) (α + β + γ + 1)
  · exact wit (α + β + γ + δ + ε + ζ + η) (α + β + γ + δ + ε + ζ + η + 1)

set_option maxHeartbeats 2500000 in
lemma blk7 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) (i : Fin N)
    (b0 : α + β + γ + δ + ε + ζ + η ≤ i.val)
    (hk : (2 ≤ N - (α + β + γ + δ + ε + ζ + η) ∧ 0 < α) ∨ (0 < β ∧ 0 < η) ∨ (0 < γ ∧ 0 < ζ) ∨ (0 < δ ∧ 0 < ε)) :
    Wit N α β γ δ ε ζ η i := by
  have hi := i.is_lt
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = α + β + γ + δ + ε + ζ + η ∨ α + β + γ + δ + ε + ζ + η < i.val) with h0 | h0
    · exact wit (0) (α + β + γ + δ + ε + ζ + η + 1)
    · exact wit (0) (α + β + γ + δ + ε + ζ + η)
  · exact wit (α) (α + β + γ + δ + ε + ζ)
  · exact wit (α + β) (α + β + γ + δ + ε)
  · exact wit (α + β + γ) (α + β + γ + δ)

lemma mc_imp_P (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (hc : mc α β γ δ ε ζ η (N - (α + β + γ + δ + ε + ζ + η))) : ∀ i : Fin N, Wit N α β γ δ ε ζ η i := by
  intro i
  have hi := i.is_lt
  unfold mc k0 k1 k2 k3 k4 k5 k6 k7 at hc
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := hc
  by_cases h1 : i.val < α
  · exact blk0 N α β γ δ ε ζ η hle i h1 (q0 (by omega))
  · by_cases h2 : i.val < α + β
    · exact blk1 N α β γ δ ε ζ η hle i (by omega) h2 (q1 (by omega))
    · by_cases h3 : i.val < α + β + γ
      · exact blk2 N α β γ δ ε ζ η hle i (by omega) h3 (q2 (by omega))
      · by_cases h4 : i.val < α + β + γ + δ
        · exact blk3 N α β γ δ ε ζ η hle i (by omega) h4 (q3 (by omega))
        · by_cases h5 : i.val < α + β + γ + δ + ε
          · exact blk4 N α β γ δ ε ζ η hle i (by omega) h5 (q4 (by omega))
          · by_cases h6 : i.val < α + β + γ + δ + ε + ζ
            · exact blk5 N α β γ δ ε ζ η hle i (by omega) h6 (q5 (by omega))
            · by_cases h7 : i.val < α + β + γ + δ + ε + ζ + η
              · exact blk6 N α β γ δ ε ζ η hle i (by omega) h7 (q6 (by omega))
              · exact blk7 N α β γ δ ε ζ η hle i (by omega) (q7 (by omega))

section counting

variable (R : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
  [∀ x0 x1 x2 x3 x4 x5 x6 x7, Decidable (R x0 x1 x2 x3 x4 x5 x6 x7)]

/-- The count vectors of sum N satisfying R (the last count is N minus the others). -/
def V (N : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1)).filter
    (fun c => c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2.1 + c.2.2.2.2.2.2 ≤ N ∧
      R c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2.1 + c.2.2.2.2.2.2)))

lemma mem_V (N α β γ δ ε ζ η : ℕ) :
    (α, β, γ, δ, ε, ζ, η) ∈ V R N ↔
      α + β + γ + δ + ε + ζ + η ≤ N ∧ R α β γ δ ε ζ η (N - (α + β + γ + δ + ε + ζ + η)) := by
  simp only [V, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h1, h2⟩

lemma V_split (Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ x0 x1 x2 x3 x4 x5 x6 x7, Decidable (Q x0 x1 x2 x3 x4 x5 x6 x7)] (N : ℕ) :
    (V R N).card = (V (fun x0 x1 x2 x3 x4 x5 x6 x7 => R x0 x1 x2 x3 x4 x5 x6 x7 ∧ Q x0 x1 x2 x3 x4 x5 x6 x7) N).card +
      (V (fun x0 x1 x2 x3 x4 x5 x6 x7 => R x0 x1 x2 x3 x4 x5 x6 x7 ∧ ¬ Q x0 x1 x2 x3 x4 x5 x6 x7) N).card := by
  have h := Finset.card_filter_add_card_filter_not (s := V R N)
    (fun c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      Q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2.1 + c.2.2.2.2.2.2)))
  have e1 : (V R N).filter (fun c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      Q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2.1 + c.2.2.2.2.2.2))) =
      V (fun x0 x1 x2 x3 x4 x5 x6 x7 => R x0 x1 x2 x3 x4 x5 x6 x7 ∧ Q x0 x1 x2 x3 x4 x5 x6 x7) N := by
    ext ⟨α, β, γ, δ, ε, ζ, η⟩
    simp only [Finset.mem_filter, mem_V]
    tauto
  have e2 : (V R N).filter (fun c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      ¬ Q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2.1 + c.2.2.2.2.2.2))) =
      V (fun x0 x1 x2 x3 x4 x5 x6 x7 => R x0 x1 x2 x3 x4 x5 x6 x7 ∧ ¬ Q x0 x1 x2 x3 x4 x5 x6 x7) N := by
    ext ⟨α, β, γ, δ, ε, ζ, η⟩
    simp only [Finset.mem_filter, mem_V]
    tauto
  rw [e1, e2] at h
  omega

abbrev Stable0 (K : ℕ) : Prop :=
  ∀ α β γ δ ε ζ η θ, K ≤ α → (R (α + 1) β γ δ ε ζ η θ ↔ R α β γ δ ε ζ η θ)

abbrev Stable1 (K : ℕ) : Prop :=
  ∀ α β γ δ ε ζ η θ, K ≤ β → (R α (β + 1) γ δ ε ζ η θ ↔ R α β γ δ ε ζ η θ)

abbrev Stable2 (K : ℕ) : Prop :=
  ∀ α β γ δ ε ζ η θ, K ≤ γ → (R α β (γ + 1) δ ε ζ η θ ↔ R α β γ δ ε ζ η θ)

abbrev Stable3 (K : ℕ) : Prop :=
  ∀ α β γ δ ε ζ η θ, K ≤ δ → (R α β γ (δ + 1) ε ζ η θ ↔ R α β γ δ ε ζ η θ)

abbrev Stable4 (K : ℕ) : Prop :=
  ∀ α β γ δ ε ζ η θ, K ≤ ε → (R α β γ δ (ε + 1) ζ η θ ↔ R α β γ δ ε ζ η θ)

abbrev Stable5 (K : ℕ) : Prop :=
  ∀ α β γ δ ε ζ η θ, K ≤ ζ → (R α β γ δ ε (ζ + 1) η θ ↔ R α β γ δ ε ζ η θ)

abbrev Stable6 (K : ℕ) : Prop :=
  ∀ α β γ δ ε ζ η θ, K ≤ η → (R α β γ δ ε ζ (η + 1) θ ↔ R α β γ δ ε ζ η θ)

abbrev Stable7 (K : ℕ) : Prop :=
  ∀ α β γ δ ε ζ η θ, K ≤ θ → (R α β γ δ ε ζ η (θ + 1) ↔ R α β γ δ ε ζ η θ)

lemma shift0 (K : ℕ)
    (hR : Stable0 R K) (N : ℕ) :
    (V R (N + 1)).card + (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ α < K) N).card =
      (V R N).card + (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ α ≤ K) (N + 1)).card := by
  have A := V_split R (fun α _ _ _ _ _ _ _ => α ≤ K) (N + 1)
  have B := V_split R (fun α _ _ _ _ _ _ _ => α < K) N
  try dsimp only at A B
  have C : (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ¬ α ≤ K) (N + 1)).card =
      (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ¬ α < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1 - 1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
      (fun c => (c.1 + 1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ α := by omega
      have e : N + 1 - (α + β + γ + δ + ε + ζ + η) = N - ((α - 1) + β + γ + δ + ε + ζ + η) := by omega
      rw [e] at hr
      have hr2 : R (α - 1 + 1) β γ δ ε ζ η (N - ((α - 1) + β + γ + δ + ε + ζ + η)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N (α - 1) β γ δ ε ζ η).2
        ⟨by omega, (hR (α - 1) β γ δ ε ζ η _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (α + β + γ + δ + ε + ζ + η) = N + 1 - ((α + 1) + β + γ + δ + ε + ζ + η) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) (α + 1) β γ δ ε ζ η).2
        ⟨by omega, (hR α β γ δ ε ζ η _ (by omega)).2 hr, by omega⟩
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (α - 1 + 1, β, γ, δ, ε, ζ, η) = (α, β, γ, δ, ε, ζ, η)
      rw [Nat.sub_add_cancel (show 1 ≤ α by omega)]
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      show (α + 1 - 1, β, γ, δ, ε, ζ, η) = (α, β, γ, δ, ε, ζ, η)
      rw [Nat.add_sub_cancel]
  omega

lemma shift1 (K : ℕ)
    (hR : Stable1 R K) (N : ℕ) :
    (V R (N + 1)).card + (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ β < K) N).card =
      (V R N).card + (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ β ≤ K) (N + 1)).card := by
  have A := V_split R (fun _ β _ _ _ _ _ _ => β ≤ K) (N + 1)
  have B := V_split R (fun _ β _ _ _ _ _ _ => β < K) N
  try dsimp only at A B
  have C : (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ¬ β ≤ K) (N + 1)).card =
      (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ¬ β < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1 - 1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
      (fun c => (c.1, c.2.1 + 1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ β := by omega
      have e : N + 1 - (α + β + γ + δ + ε + ζ + η) = N - (α + (β - 1) + γ + δ + ε + ζ + η) := by omega
      rw [e] at hr
      have hr2 : R α (β - 1 + 1) γ δ ε ζ η (N - (α + (β - 1) + γ + δ + ε + ζ + η)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N α (β - 1) γ δ ε ζ η).2
        ⟨by omega, (hR α (β - 1) γ δ ε ζ η _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (α + β + γ + δ + ε + ζ + η) = N + 1 - (α + (β + 1) + γ + δ + ε + ζ + η) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) α (β + 1) γ δ ε ζ η).2
        ⟨by omega, (hR α β γ δ ε ζ η _ (by omega)).2 hr, by omega⟩
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (α, β - 1 + 1, γ, δ, ε, ζ, η) = (α, β, γ, δ, ε, ζ, η)
      rw [Nat.sub_add_cancel (show 1 ≤ β by omega)]
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      show (α, β + 1 - 1, γ, δ, ε, ζ, η) = (α, β, γ, δ, ε, ζ, η)
      rw [Nat.add_sub_cancel]
  omega

lemma shift2 (K : ℕ)
    (hR : Stable2 R K) (N : ℕ) :
    (V R (N + 1)).card + (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ γ < K) N).card =
      (V R N).card + (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ γ ≤ K) (N + 1)).card := by
  have A := V_split R (fun _ _ γ _ _ _ _ _ => γ ≤ K) (N + 1)
  have B := V_split R (fun _ _ γ _ _ _ _ _ => γ < K) N
  try dsimp only at A B
  have C : (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ¬ γ ≤ K) (N + 1)).card =
      (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ¬ γ < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1 - 1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1 + 1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ γ := by omega
      have e : N + 1 - (α + β + γ + δ + ε + ζ + η) = N - (α + β + (γ - 1) + δ + ε + ζ + η) := by omega
      rw [e] at hr
      have hr2 : R α β (γ - 1 + 1) δ ε ζ η (N - (α + β + (γ - 1) + δ + ε + ζ + η)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N α β (γ - 1) δ ε ζ η).2
        ⟨by omega, (hR α β (γ - 1) δ ε ζ η _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (α + β + γ + δ + ε + ζ + η) = N + 1 - (α + β + (γ + 1) + δ + ε + ζ + η) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) α β (γ + 1) δ ε ζ η).2
        ⟨by omega, (hR α β γ δ ε ζ η _ (by omega)).2 hr, by omega⟩
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (α, β, γ - 1 + 1, δ, ε, ζ, η) = (α, β, γ, δ, ε, ζ, η)
      rw [Nat.sub_add_cancel (show 1 ≤ γ by omega)]
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      show (α, β, γ + 1 - 1, δ, ε, ζ, η) = (α, β, γ, δ, ε, ζ, η)
      rw [Nat.add_sub_cancel]
  omega

lemma shift3 (K : ℕ)
    (hR : Stable3 R K) (N : ℕ) :
    (V R (N + 1)).card + (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ δ < K) N).card =
      (V R N).card + (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ δ ≤ K) (N + 1)).card := by
  have A := V_split R (fun _ _ _ δ _ _ _ _ => δ ≤ K) (N + 1)
  have B := V_split R (fun _ _ _ δ _ _ _ _ => δ < K) N
  try dsimp only at A B
  have C : (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ¬ δ ≤ K) (N + 1)).card =
      (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ¬ δ < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1 - 1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1 + 1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ δ := by omega
      have e : N + 1 - (α + β + γ + δ + ε + ζ + η) = N - (α + β + γ + (δ - 1) + ε + ζ + η) := by omega
      rw [e] at hr
      have hr2 : R α β γ (δ - 1 + 1) ε ζ η (N - (α + β + γ + (δ - 1) + ε + ζ + η)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N α β γ (δ - 1) ε ζ η).2
        ⟨by omega, (hR α β γ (δ - 1) ε ζ η _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (α + β + γ + δ + ε + ζ + η) = N + 1 - (α + β + γ + (δ + 1) + ε + ζ + η) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) α β γ (δ + 1) ε ζ η).2
        ⟨by omega, (hR α β γ δ ε ζ η _ (by omega)).2 hr, by omega⟩
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (α, β, γ, δ - 1 + 1, ε, ζ, η) = (α, β, γ, δ, ε, ζ, η)
      rw [Nat.sub_add_cancel (show 1 ≤ δ by omega)]
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      show (α, β, γ, δ + 1 - 1, ε, ζ, η) = (α, β, γ, δ, ε, ζ, η)
      rw [Nat.add_sub_cancel]
  omega

lemma shift4 (K : ℕ)
    (hR : Stable4 R K) (N : ℕ) :
    (V R (N + 1)).card + (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ε < K) N).card =
      (V R N).card + (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ε ≤ K) (N + 1)).card := by
  have A := V_split R (fun _ _ _ _ ε _ _ _ => ε ≤ K) (N + 1)
  have B := V_split R (fun _ _ _ _ ε _ _ _ => ε < K) N
  try dsimp only at A B
  have C : (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ¬ ε ≤ K) (N + 1)).card =
      (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ¬ ε < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1 - 1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1 + 1, c.2.2.2.2.2.1, c.2.2.2.2.2.2))
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ ε := by omega
      have e : N + 1 - (α + β + γ + δ + ε + ζ + η) = N - (α + β + γ + δ + (ε - 1) + ζ + η) := by omega
      rw [e] at hr
      have hr2 : R α β γ δ (ε - 1 + 1) ζ η (N - (α + β + γ + δ + (ε - 1) + ζ + η)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N α β γ δ (ε - 1) ζ η).2
        ⟨by omega, (hR α β γ δ (ε - 1) ζ η _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (α + β + γ + δ + ε + ζ + η) = N + 1 - (α + β + γ + δ + (ε + 1) + ζ + η) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) α β γ δ (ε + 1) ζ η).2
        ⟨by omega, (hR α β γ δ ε ζ η _ (by omega)).2 hr, by omega⟩
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (α, β, γ, δ, ε - 1 + 1, ζ, η) = (α, β, γ, δ, ε, ζ, η)
      rw [Nat.sub_add_cancel (show 1 ≤ ε by omega)]
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      show (α, β, γ, δ, ε + 1 - 1, ζ, η) = (α, β, γ, δ, ε, ζ, η)
      rw [Nat.add_sub_cancel]
  omega

lemma shift5 (K : ℕ)
    (hR : Stable5 R K) (N : ℕ) :
    (V R (N + 1)).card + (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ζ < K) N).card =
      (V R N).card + (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ζ ≤ K) (N + 1)).card := by
  have A := V_split R (fun _ _ _ _ _ ζ _ _ => ζ ≤ K) (N + 1)
  have B := V_split R (fun _ _ _ _ _ ζ _ _ => ζ < K) N
  try dsimp only at A B
  have C : (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ¬ ζ ≤ K) (N + 1)).card =
      (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ¬ ζ < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1 - 1, c.2.2.2.2.2.2))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1 + 1, c.2.2.2.2.2.2))
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ ζ := by omega
      have e : N + 1 - (α + β + γ + δ + ε + ζ + η) = N - (α + β + γ + δ + ε + (ζ - 1) + η) := by omega
      rw [e] at hr
      have hr2 : R α β γ δ ε (ζ - 1 + 1) η (N - (α + β + γ + δ + ε + (ζ - 1) + η)) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N α β γ δ ε (ζ - 1) η).2
        ⟨by omega, (hR α β γ δ ε (ζ - 1) η _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (α + β + γ + δ + ε + ζ + η) = N + 1 - (α + β + γ + δ + ε + (ζ + 1) + η) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) α β γ δ ε (ζ + 1) η).2
        ⟨by omega, (hR α β γ δ ε ζ η _ (by omega)).2 hr, by omega⟩
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (α, β, γ, δ, ε, ζ - 1 + 1, η) = (α, β, γ, δ, ε, ζ, η)
      rw [Nat.sub_add_cancel (show 1 ≤ ζ by omega)]
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      show (α, β, γ, δ, ε, ζ + 1 - 1, η) = (α, β, γ, δ, ε, ζ, η)
      rw [Nat.add_sub_cancel]
  omega

lemma shift6 (K : ℕ)
    (hR : Stable6 R K) (N : ℕ) :
    (V R (N + 1)).card + (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ η < K) N).card =
      (V R N).card + (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ η ≤ K) (N + 1)).card := by
  have A := V_split R (fun _ _ _ _ _ _ η _ => η ≤ K) (N + 1)
  have B := V_split R (fun _ _ _ _ _ _ η _ => η < K) N
  try dsimp only at A B
  have C : (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ¬ η ≤ K) (N + 1)).card =
      (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ¬ η < K) N).card := by
    apply Finset.card_nbij' (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2 - 1))
      (fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2 + 1))
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have h1 : 1 ≤ η := by omega
      have e : N + 1 - (α + β + γ + δ + ε + ζ + η) = N - (α + β + γ + δ + ε + ζ + (η - 1)) := by omega
      rw [e] at hr
      have hr2 : R α β γ δ ε ζ (η - 1 + 1) (N - (α + β + γ + δ + ε + ζ + (η - 1))) := by
        rw [Nat.sub_add_cancel h1]
        exact hr
      exact (mem_V _ N α β γ δ ε ζ (η - 1)).2
        ⟨by omega, (hR α β γ δ ε ζ (η - 1) _ (by omega)).1 hr2, by omega⟩
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      have e : N - (α + β + γ + δ + ε + ζ + η) = N + 1 - (α + β + γ + δ + ε + ζ + (η + 1)) := by omega
      rw [e] at hr
      exact (mem_V _ (N + 1) α β γ δ ε ζ (η + 1)).2
        ⟨by omega, (hR α β γ δ ε ζ η _ (by omega)).2 hr, by omega⟩
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      rw [Finset.mem_coe, mem_V] at h
      obtain ⟨hle, hr, hk⟩ := h
      show (α, β, γ, δ, ε, ζ, η - 1 + 1) = (α, β, γ, δ, ε, ζ, η)
      rw [Nat.sub_add_cancel (show 1 ≤ η by omega)]
    · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
      show (α, β, γ, δ, ε, ζ, η + 1 - 1) = (α, β, γ, δ, ε, ζ, η)
      rw [Nat.add_sub_cancel]
  omega

lemma shift7 (K : ℕ)
    (hR : Stable7 R K) (N : ℕ) :
    (V R (N + 1)).card + (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ θ < K) N).card =
      (V R N).card + (V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ θ ≤ K) (N + 1)).card := by
  have A := V_split R (fun _ _ _ _ _ _ _ θ => θ ≤ K) (N + 1)
  have B := V_split R (fun _ _ _ _ _ _ _ θ => θ < K) N
  try dsimp only at A B
  have C : V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ¬ θ ≤ K) (N + 1) =
      V (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ¬ θ < K) N := by
    ext ⟨α, β, γ, δ, ε, ζ, η⟩
    rw [mem_V, mem_V]
    constructor
    · rintro ⟨hle, hr, hk⟩
      have e : N + 1 - (α + β + γ + δ + ε + ζ + η) = N - (α + β + γ + δ + ε + ζ + η) + 1 := by omega
      rw [e] at hr
      exact ⟨by omega, (hR α β γ δ ε ζ η _ (by omega)).1 hr, by omega⟩
    · rintro ⟨hle, hr, hk⟩
      have e : N + 1 - (α + β + γ + δ + ε + ζ + η) = N - (α + β + γ + δ + ε + ζ + η) + 1 := by omega
      rw [e]
      exact ⟨by omega, (hR α β γ δ ε ζ η _ (by omega)).2 hr, by omega⟩
  rw [C] at A
  omega

/-- No vector of large sum when every coordinate is bounded. -/
lemma bdd (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ)
    (hb : ∀ α β γ δ ε ζ η θ, R α β γ δ ε ζ η θ →
      α ≤ b0 ∧ β ≤ b1 ∧ γ ≤ b2 ∧ δ ≤ b3 ∧ ε ≤ b4 ∧ ζ ≤ b5 ∧ η ≤ b6 ∧ θ ≤ b7)
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 < N) : (V R N).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
  rw [mem_V] at h
  have := hb _ _ _ _ _ _ _ _ h.2
  omega

lemma lev7 (b0 b1 b2 b3 b4 b5 b6 : ℕ)
    (hb : ∀ α β γ δ ε ζ η θ, R α β γ δ ε ζ η θ → α ≤ b0 ∧ β ≤ b1 ∧ γ ≤ b2 ∧ δ ≤ b3 ∧ ε ≤ b4 ∧ ζ ≤ b5 ∧ η ≤ b6)
    (h7 : Stable7 R 2)
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + b5 + b6 + 2 ≤ N) :
    (V R (N + 1)).card =
      (V R N).card := by
  have s0 := shift7 R 2 h7 N
  have z1 := bdd (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ θ ≤ 2) b0 b1 b2 b3 b4 b5 b6 2
    (fun α β γ δ ε ζ η θ h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (N + 1) (by omega)
  have z2 := bdd (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ θ < 2) b0 b1 b2 b3 b4 b5 b6 1
    (fun α β γ δ ε ζ η θ h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    N (by omega)
  omega

lemma lev6 (b0 b1 b2 b3 b4 b5 : ℕ)
    (hb : ∀ α β γ δ ε ζ η θ, R α β γ δ ε ζ η θ → α ≤ b0 ∧ β ≤ b1 ∧ γ ≤ b2 ∧ δ ≤ b3 ∧ ε ≤ b4 ∧ ζ ≤ b5)
    (h6 : Stable6 R 2)
    (h7 : Stable7 R 2)
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + b5 + 3 ≤ N) :
    (V R (N + 2)).card + (V R N).card =
      2 * (V R (N + 1)).card := by
  have s0 := shift6 R 2 h6 N
  have s1 := shift6 R 2 h6 (N + 1)
  have z1 := lev7 (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ η ≤ 2) b0 b1 b2 b3 b4 b5 2
    (fun α β γ δ ε ζ η θ h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h7 α β γ δ ε ζ η θ h))
    (N + 1) (by omega)
  have z2 := lev7 (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ η < 2) b0 b1 b2 b3 b4 b5 1
    (fun α β γ δ ε ζ η θ h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h7 α β γ δ ε ζ η θ h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 z1
  omega

lemma lev5 (b0 b1 b2 b3 b4 : ℕ)
    (hb : ∀ α β γ δ ε ζ η θ, R α β γ δ ε ζ η θ → α ≤ b0 ∧ β ≤ b1 ∧ γ ≤ b2 ∧ δ ≤ b3 ∧ ε ≤ b4)
    (h5 : Stable5 R 2)
    (h6 : Stable6 R 2)
    (h7 : Stable7 R 2)
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + b4 + 4 ≤ N) :
    (V R (N + 3)).card + 3 * (V R (N + 1)).card =
      3 * (V R (N + 2)).card + (V R N).card := by
  have s0 := shift5 R 2 h5 N
  have s1 := shift5 R 2 h5 (N + 1)
  have s2 := shift5 R 2 h5 (N + 2)
  have z1 := lev6 (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ζ ≤ 2) b0 b1 b2 b3 b4 2
    (fun α β γ δ ε ζ η θ h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h6 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h7 α β γ δ ε ζ η θ h))
    (N + 1) (by omega)
  have z2 := lev6 (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ζ < 2) b0 b1 b2 b3 b4 1
    (fun α β γ δ ε ζ η θ h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h6 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h7 α β γ δ ε ζ η θ h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 z1
  omega

lemma lev4 (b0 b1 b2 b3 : ℕ)
    (hb : ∀ α β γ δ ε ζ η θ, R α β γ δ ε ζ η θ → α ≤ b0 ∧ β ≤ b1 ∧ γ ≤ b2 ∧ δ ≤ b3)
    (h4 : Stable4 R 2)
    (h5 : Stable5 R 2)
    (h6 : Stable6 R 2)
    (h7 : Stable7 R 2)
    (N : ℕ) (hN : b0 + b1 + b2 + b3 + 5 ≤ N) :
    (V R (N + 4)).card + 6 * (V R (N + 2)).card + (V R N).card =
      4 * (V R (N + 3)).card + 4 * (V R (N + 1)).card := by
  have s0 := shift4 R 2 h4 N
  have s1 := shift4 R 2 h4 (N + 1)
  have s2 := shift4 R 2 h4 (N + 2)
  have s3 := shift4 R 2 h4 (N + 3)
  have z1 := lev5 (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ε ≤ 2) b0 b1 b2 b3 2
    (fun α β γ δ ε ζ η θ h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h5 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h6 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h7 α β γ δ ε ζ η θ h))
    (N + 1) (by omega)
  have z2 := lev5 (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ ε < 2) b0 b1 b2 b3 1
    (fun α β γ δ ε ζ η θ h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h5 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h6 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h7 α β γ δ ε ζ η θ h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 z1
  omega

lemma lev3 (b0 b1 b2 : ℕ)
    (hb : ∀ α β γ δ ε ζ η θ, R α β γ δ ε ζ η θ → α ≤ b0 ∧ β ≤ b1 ∧ γ ≤ b2)
    (h3 : Stable3 R 2)
    (h4 : Stable4 R 2)
    (h5 : Stable5 R 2)
    (h6 : Stable6 R 2)
    (h7 : Stable7 R 2)
    (N : ℕ) (hN : b0 + b1 + b2 + 6 ≤ N) :
    (V R (N + 5)).card + 10 * (V R (N + 3)).card + 5 * (V R (N + 1)).card =
      5 * (V R (N + 4)).card + 10 * (V R (N + 2)).card + (V R N).card := by
  have s0 := shift3 R 2 h3 N
  have s1 := shift3 R 2 h3 (N + 1)
  have s2 := shift3 R 2 h3 (N + 2)
  have s3 := shift3 R 2 h3 (N + 3)
  have s4 := shift3 R 2 h3 (N + 4)
  have z1 := lev4 (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ δ ≤ 2) b0 b1 b2 2
    (fun α β γ δ ε ζ η θ h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h4 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h5 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h6 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h7 α β γ δ ε ζ η θ h))
    (N + 1) (by omega)
  have z2 := lev4 (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ δ < 2) b0 b1 b2 1
    (fun α β γ δ ε ζ η θ h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h4 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h5 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h6 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h7 α β γ δ ε ζ η θ h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 z1
  omega

lemma lev2 (b0 b1 : ℕ)
    (hb : ∀ α β γ δ ε ζ η θ, R α β γ δ ε ζ η θ → α ≤ b0 ∧ β ≤ b1)
    (h2 : Stable2 R 2)
    (h3 : Stable3 R 2)
    (h4 : Stable4 R 2)
    (h5 : Stable5 R 2)
    (h6 : Stable6 R 2)
    (h7 : Stable7 R 2)
    (N : ℕ) (hN : b0 + b1 + 7 ≤ N) :
    (V R (N + 6)).card + 15 * (V R (N + 4)).card + 15 * (V R (N + 2)).card + (V R N).card =
      6 * (V R (N + 5)).card + 20 * (V R (N + 3)).card + 6 * (V R (N + 1)).card := by
  have s0 := shift2 R 2 h2 N
  have s1 := shift2 R 2 h2 (N + 1)
  have s2 := shift2 R 2 h2 (N + 2)
  have s3 := shift2 R 2 h2 (N + 3)
  have s4 := shift2 R 2 h2 (N + 4)
  have s5 := shift2 R 2 h2 (N + 5)
  have z1 := lev3 (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ γ ≤ 2) b0 b1 2
    (fun α β γ δ ε ζ η θ h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h3 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h4 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h5 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h6 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h7 α β γ δ ε ζ η θ h))
    (N + 1) (by omega)
  have z2 := lev3 (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ γ < 2) b0 b1 1
    (fun α β γ δ ε ζ η θ h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h3 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h4 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h5 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h6 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h7 α β γ δ ε ζ η θ h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 s5 z1
  omega

lemma lev1 (b0 : ℕ)
    (hb : ∀ α β γ δ ε ζ η θ, R α β γ δ ε ζ η θ → α ≤ b0)
    (h1 : Stable1 R 2)
    (h2 : Stable2 R 2)
    (h3 : Stable3 R 2)
    (h4 : Stable4 R 2)
    (h5 : Stable5 R 2)
    (h6 : Stable6 R 2)
    (h7 : Stable7 R 2)
    (N : ℕ) (hN : b0 + 8 ≤ N) :
    (V R (N + 7)).card + 21 * (V R (N + 5)).card + 35 * (V R (N + 3)).card + 7 * (V R (N + 1)).card =
      7 * (V R (N + 6)).card + 35 * (V R (N + 4)).card + 21 * (V R (N + 2)).card + (V R N).card := by
  have s0 := shift1 R 2 h1 N
  have s1 := shift1 R 2 h1 (N + 1)
  have s2 := shift1 R 2 h1 (N + 2)
  have s3 := shift1 R 2 h1 (N + 3)
  have s4 := shift1 R 2 h1 (N + 4)
  have s5 := shift1 R 2 h1 (N + 5)
  have s6 := shift1 R 2 h1 (N + 6)
  have z1 := lev2 (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ β ≤ 2) b0 2
    (fun α β γ δ ε ζ η θ h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h2 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h3 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h4 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h5 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h6 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h7 α β γ δ ε ζ η θ h))
    (N + 1) (by omega)
  have z2 := lev2 (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ β < 2) b0 1
    (fun α β γ δ ε ζ η θ h => by
      have := hb _ _ _ _ _ _ _ _ h.1
      have := h.2
      omega)
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h2 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h3 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h4 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h5 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h6 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h7 α β γ δ ε ζ η θ h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 s5 s6 z1
  omega

lemma lev0
    (h0 : Stable0 R 3)
    (h1 : Stable1 R 2)
    (h2 : Stable2 R 2)
    (h3 : Stable3 R 2)
    (h4 : Stable4 R 2)
    (h5 : Stable5 R 2)
    (h6 : Stable6 R 2)
    (h7 : Stable7 R 2)
    (N : ℕ) (hN : 10 ≤ N) :
    (V R (N + 8)).card + 28 * (V R (N + 6)).card + 70 * (V R (N + 4)).card + 28 * (V R (N + 2)).card + (V R N).card =
      8 * (V R (N + 7)).card + 56 * (V R (N + 5)).card + 56 * (V R (N + 3)).card + 8 * (V R (N + 1)).card := by
  have s0 := shift0 R 3 h0 N
  have s1 := shift0 R 3 h0 (N + 1)
  have s2 := shift0 R 3 h0 (N + 2)
  have s3 := shift0 R 3 h0 (N + 3)
  have s4 := shift0 R 3 h0 (N + 4)
  have s5 := shift0 R 3 h0 (N + 5)
  have s6 := shift0 R 3 h0 (N + 6)
  have s7 := shift0 R 3 h0 (N + 7)
  have z1 := lev1 (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ α ≤ 3) 3
    (fun α β γ δ ε ζ η θ h => by
      have := h.2
      omega)
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h1 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h2 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h3 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h4 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h5 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h6 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h7 α β γ δ ε ζ η θ h))
    (N + 1) (by omega)
  have z2 := lev1 (fun α β γ δ ε ζ η θ => R α β γ δ ε ζ η θ ∧ α < 3) 2
    (fun α β γ δ ε ζ η θ h => by
      have := h.2
      omega)
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h1 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h2 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h3 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h4 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h5 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h6 α β γ δ ε ζ η θ h))
    (fun α β γ δ ε ζ η θ h => and_congr_left' (h7 α β γ δ ε ζ η θ h))
    N (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 s5 s6 s7 z1
  omega

/-- The same count vectors, listed without waste: each count runs only up to what is left. -/
def W (N : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  Finset.filter
    (fun x : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      R x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2
        (N - (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2.1 + x.2.2.2.2.2.2)))
    (Finset.sigma (Finset.range (N + 1)) fun α =>
      Finset.sigma (Finset.range (N + 1 - (α))) fun β =>
      Finset.sigma (Finset.range (N + 1 - (α + β))) fun γ =>
      Finset.sigma (Finset.range (N + 1 - (α + β + γ))) fun δ =>
      Finset.sigma (Finset.range (N + 1 - (α + β + γ + δ))) fun ε =>
      Finset.sigma (Finset.range (N + 1 - (α + β + γ + δ + ε))) fun ζ =>
      Finset.range (N + 1 - (α + β + γ + δ + ε + ζ)) :
      Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ))

lemma mem_W (N α β γ δ ε ζ η : ℕ) :
    (⟨α, β, γ, δ, ε, ζ, η⟩ : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ W R N ↔
      α + β + γ + δ + ε + ζ + η ≤ N ∧ R α β γ δ ε ζ η (N - (α + β + γ + δ + ε + ζ + η)) := by
  simp only [W, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨by omega, h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

lemma card_V_W (N : ℕ) : (V R N).card = (W R N).card := by
  refine Finset.card_nbij' (s := V R N) (t := W R N)
    (fun c : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      (⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2⟩ : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ))
    (fun x : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
    rw [Finset.mem_coe, mem_V] at h
    exact (mem_W R N α β γ δ ε ζ η).2 h
  · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
    rw [Finset.mem_coe, mem_W] at h
    exact (mem_V R N α β γ δ ε ζ η).2 h
  · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ _
    rfl
  · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ _
    rfl

/-- The number of those count vectors, as nested sums: nothing is listed, and the sums are
cut into named inner blocks so that the kernel can evaluate one block at a time. -/
def cS2 (N α β : ℕ) : ℕ :=
  ∑ γ ∈ Finset.range (N + 1 - (α + β)),
    ∑ δ ∈ Finset.range (N + 1 - (α + β + γ)),
    ∑ ε ∈ Finset.range (N + 1 - (α + β + γ + δ)),
    ∑ ζ ∈ Finset.range (N + 1 - (α + β + γ + δ + ε)),
    ∑ η ∈ Finset.range (N + 1 - (α + β + γ + δ + ε + ζ)),
    if R α β γ δ ε ζ η (N - (α + β + γ + δ + ε + ζ + η)) then 1 else 0

def cS1 (N α : ℕ) : ℕ :=
  ∑ β ∈ Finset.range (N + 1 - (α)), cS2 R N α β

def cF (N : ℕ) : ℕ :=
  ∑ α ∈ Finset.range (N + 1), cS1 R N α

lemma card_W (N : ℕ) : (W R N).card = cF R N := by
  unfold W cF cS1 cS2
  rw [Finset.card_filter]
  simp only [Finset.sum_sigma]

end counting

lemma inv0 : ∀ α β γ δ ε ζ η θ, 3 ≤ α →
    (mc (α + 1) β γ δ ε ζ η θ ↔ mc α β γ δ ε ζ η θ) := by
  intro α β γ δ ε ζ η θ h
  have e1 : 0 < α + 1 ↔ 0 < α := by omega
  have e2 : 3 ≤ α + 1 ↔ 3 ≤ α := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, e1, e2]

lemma inv1 : ∀ α β γ δ ε ζ η θ, 2 ≤ β →
    (mc α (β + 1) γ δ ε ζ η θ ↔ mc α β γ δ ε ζ η θ) := by
  intro α β γ δ ε ζ η θ h
  have e1 : 0 < β + 1 ↔ 0 < β := by omega
  have e2 : 2 ≤ β + 1 ↔ 2 ≤ β := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, e1, e2]

lemma inv2 : ∀ α β γ δ ε ζ η θ, 2 ≤ γ →
    (mc α β (γ + 1) δ ε ζ η θ ↔ mc α β γ δ ε ζ η θ) := by
  intro α β γ δ ε ζ η θ h
  have e1 : 0 < γ + 1 ↔ 0 < γ := by omega
  have e2 : 2 ≤ γ + 1 ↔ 2 ≤ γ := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, e1, e2]

lemma inv3 : ∀ α β γ δ ε ζ η θ, 2 ≤ δ →
    (mc α β γ (δ + 1) ε ζ η θ ↔ mc α β γ δ ε ζ η θ) := by
  intro α β γ δ ε ζ η θ h
  have e1 : 0 < δ + 1 ↔ 0 < δ := by omega
  have e2 : 2 ≤ δ + 1 ↔ 2 ≤ δ := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, e1, e2]

lemma inv4 : ∀ α β γ δ ε ζ η θ, 2 ≤ ε →
    (mc α β γ δ (ε + 1) ζ η θ ↔ mc α β γ δ ε ζ η θ) := by
  intro α β γ δ ε ζ η θ h
  have e1 : 0 < ε + 1 ↔ 0 < ε := by omega
  have e2 : 2 ≤ ε + 1 ↔ 2 ≤ ε := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, e1, e2]

lemma inv5 : ∀ α β γ δ ε ζ η θ, 2 ≤ ζ →
    (mc α β γ δ ε (ζ + 1) η θ ↔ mc α β γ δ ε ζ η θ) := by
  intro α β γ δ ε ζ η θ h
  have e1 : 0 < ζ + 1 ↔ 0 < ζ := by omega
  have e2 : 2 ≤ ζ + 1 ↔ 2 ≤ ζ := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, e1, e2]

lemma inv6 : ∀ α β γ δ ε ζ η θ, 2 ≤ η →
    (mc α β γ δ ε ζ (η + 1) θ ↔ mc α β γ δ ε ζ η θ) := by
  intro α β γ δ ε ζ η θ h
  have e1 : 0 < η + 1 ↔ 0 < η := by omega
  have e2 : 2 ≤ η + 1 ↔ 2 ≤ η := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, e1, e2]

lemma inv7 : ∀ α β γ δ ε ζ η θ, 2 ≤ θ →
    (mc α β γ δ ε ζ η (θ + 1) ↔ mc α β γ δ ε ζ η θ) := by
  intro α β γ δ ε ζ η θ h
  have e1 : 0 < θ + 1 ↔ 0 < θ := by omega
  have e2 : 2 ≤ θ + 1 ↔ 2 ≤ θ := by omega
  simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, e1, e2]

/-- `cS2 mc`, with plain recursion and the Boolean condition. -/
noncomputable def cBS2 (N α β : ℕ) : ℕ :=
  sumTo (fun γ =>
    sumTo (fun δ =>
    sumTo (fun ε =>
    sumTo (fun ζ =>
    sumTo (fun η =>
    bif mcb α β γ δ ε ζ η (N - (α + β + γ + δ + ε + ζ + η)) then 1 else 0) (N + 1 - (α + β + γ + δ + ε + ζ))) (N + 1 - (α + β + γ + δ + ε))) (N + 1 - (α + β + γ + δ))) (N + 1 - (α + β + γ))) (N + 1 - (α + β))

lemma cBS2_eq (N α β : ℕ) : cBS2 N α β = cS2 mc N α β := by
  unfold cBS2 cS2
  simp only [sumTo_eq, mcb_ite]

/-- `cS1 mc`, with plain recursion and the Boolean condition. -/
noncomputable def cBS1 (N α : ℕ) : ℕ :=
  sumTo (fun β => cBS2 N α β) (N + 1 - (α))

lemma cBS1_eq (N α : ℕ) : cBS1 N α = cS1 mc N α := by
  unfold cBS1 cS1
  simp only [sumTo_eq, cBS2_eq]

/-- `cF mc`, with plain recursion and the Boolean condition. -/
noncomputable def cB (N : ℕ) : ℕ :=
  sumTo (fun α => cBS1 N α) (N + 1)

lemma cB_eq (N : ℕ) : cB N = cF mc N := by
  unfold cB cF
  simp only [sumTo_eq, cBS1_eq]

/-- The arrangements correspond to the count vectors satisfying `mc`. -/
lemma a_eq (n : ℕ) : a n = (V mc (n + 2)).card := by
  unfold a
  apply Finset.card_nbij'
    (fun s => (cnt s 1, cnt s 2 - cnt s 1, cnt s 3 - cnt s 2, cnt s 4 - cnt s 3, cnt s 5 - cnt s 4, cnt s 6 - cnt s 5, cnt s 7 - cnt s 6))
    (fun c => st (n + 2) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2)
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨hm, hP⟩ := hs
    have he := st_eq s hm
    have m1 := cnt_mono s 1 2 (by norm_num)
    have m2 := cnt_mono s 2 3 (by norm_num)
    have m3 := cnt_mono s 3 4 (by norm_num)
    have m4 := cnt_mono s 4 5 (by norm_num)
    have m5 := cnt_mono s 5 6 (by norm_num)
    have m6 := cnt_mono s 6 7 (by norm_num)
    have mtop := cnt_le s 7
    have hle : cnt s 1 + (cnt s 2 - cnt s 1) + (cnt s 3 - cnt s 2) + (cnt s 4 - cnt s 3) + (cnt s 5 - cnt s 4) + (cnt s 6 - cnt s 5) + (cnt s 7 - cnt s 6) ≤
        n + 2 := by omega
    refine (mem_V mc (n + 2) (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4) (cnt s 6 - cnt s 5) (cnt s 7 - cnt s 6)).2 ⟨hle, ?_⟩
    apply P_imp_mc (n + 2) _ _ _ _ _ _ _ hle
    unfold Wit
    rw [he]
    exact hP
  · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ hc
    rw [Finset.mem_coe, mem_V] at hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨st_mono _ _ _ _ _ _ _ _, mc_imp_P _ _ _ _ _ _ _ _ hc.1 hc.2⟩
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact st_eq s hs.1
  · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ hc
    rw [Finset.mem_coe, mem_V] at hc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := card_st (n + 2) α β γ δ ε ζ η hc.1
    show (cnt (st (n + 2) α β γ δ ε ζ η) 1,
      cnt (st (n + 2) α β γ δ ε ζ η) 2 - cnt (st (n + 2) α β γ δ ε ζ η) 1,
      cnt (st (n + 2) α β γ δ ε ζ η) 3 - cnt (st (n + 2) α β γ δ ε ζ η) 2,
      cnt (st (n + 2) α β γ δ ε ζ η) 4 - cnt (st (n + 2) α β γ δ ε ζ η) 3,
      cnt (st (n + 2) α β γ δ ε ζ η) 5 - cnt (st (n + 2) α β γ δ ε ζ η) 4,
      cnt (st (n + 2) α β γ δ ε ζ η) 6 - cnt (st (n + 2) α β γ δ ε ζ η) 5,
      cnt (st (n + 2) α β γ δ ε ζ η) 7 - cnt (st (n + 2) α β γ δ ε ζ η) 6) =
      (α, β, γ, δ, ε, ζ, η)
    rw [h1, h2, h3, h4, h5, h6, h7]
    have e1 : α + β - (α) = β := by omega
    have e2 : α + β + γ - (α + β) = γ := by omega
    have e3 : α + β + γ + δ - (α + β + γ) = δ := by omega
    have e4 : α + β + γ + δ + ε - (α + β + γ + δ) = ε := by omega
    have e5 : α + β + γ + δ + ε + ζ - (α + β + γ + δ + ε) = ζ := by omega
    have e6 : α + β + γ + δ + ε + ζ + η - (α + β + γ + δ + ε + ζ) = η := by omega
    rw [e1, e2, e3, e4, e5, e6]

-- The values are stated as definitions on purpose: definitions are checked one after the
-- other, so the kernel holds one of these computations in memory at a time.
-- Separate only the largest initial terms of each row before evaluating the rest.
def tailCount (n a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n+1-a-b), cS2 mc n a (i+b)

def tailEval (n a b x : ℕ)
    (h : sumTo (fun i => cBS2 n a (i+b)) (n+1-a-b) = x := by decide +kernel) :
    tailCount n a b = x := by
  simpa only [sumTo_eq, cBS2_eq, tailCount] using h

def stepCount {n a b y : ℕ} (r : tailCount n a (b+1) = y) (x : ℕ)
    (e : cBS2 n a b = x := by decide +kernel) (hb : a+b ≤ n := by decide) :
    tailCount n a b = y+x := by
  unfold tailCount at *
  rw [show n+1-a-b = n+1-a-(b+1)+1 by omega, Finset.sum_range_succ']
  simp only [Nat.add_assoc, Nat.one_add, Nat.zero_add]
  exact congrArg₂ (· + ·) r ((cBS2_eq n a b).symm.trans e)

def firstCount {n a v : ℕ} (h : tailCount n a 0 = v) : cS1 mc n a = v := by
  simpa only [tailCount, Nat.sub_zero, Nat.add_zero, cS1] using h

def bs1 (a b v : ℕ) (h : cBS1 a b = v := by decide +kernel) :
    cS1 mc a b = v := (cBS1_eq a b).symm.trans h
def bAt (a v : ℕ) (h : cB a = v := by decide +kernel) : cF mc a = v :=
  (cB_eq a).symm.trans h

def w2 := bAt 2 0
def w3 := bAt 3 2
def w4 := bAt 4 5
def w5 := bAt 5 40
def w6 := bAt 6 207
def w7 := bAt 7 778
def w8 := bAt 8 2199
def w9 := bAt 9 5126
def w10 := bAt 10 10501
def w11_0 := bs1 11 0 6638
def w11_1 := bs1 11 1 5946
def w11_2 := bs1 11 2 3373
def w11_3 := bs1 11 3 2045
def w11_4 := bs1 11 4 1002
def w11_5 := bs1 11 5 422
def w11_6 := bs1 11 6 140
def w11_7 := bs1 11 7 43
def w11_8 := bs1 11 8 13
def w11_9 := bs1 11 9 7
def w11_10 := bs1 11 10 0
def w11_11 := bs1 11 11 1
lemma w11 : cF mc 11 = 19630 := by
  simp [cF, Finset.sum_range_succ, w11_0, w11_1, w11_2, w11_3, w11_4, w11_5, w11_6, w11_7, w11_8,
    w11_9, w11_10, w11_11]
def w12_0 := bs1 12 0 11048
def w12_1 := bs1 12 1 9836
def w12_2 := bs1 12 2 5946
def w12_3 := bs1 12 3 3771
def w12_4 := bs1 12 4 2045
def w12_5 := bs1 12 5 1002
def w12_6 := bs1 12 6 422
def w12_7 := bs1 12 7 140
def w12_8 := bs1 12 8 43
def w12_9 := bs1 12 9 13
def w12_10 := bs1 12 10 7
def w12_11 := bs1 12 11 0
def w12_12 := bs1 12 12 1
lemma w12 : cF mc 12 = 34274 := by
  simp [cF, Finset.sum_range_succ, w12_0, w12_1, w12_2, w12_3, w12_4, w12_5, w12_6, w12_7, w12_8,
    w12_9, w12_10, w12_11, w12_12]
def w13_0 := bs1 13 0 17510
def w13_1 := bs1 13 1 15498
def w13_2 := bs1 13 2 9836
def w13_3 := bs1 13 3 6466
def w13_4 := bs1 13 4 3771
def w13_5 := bs1 13 5 2045
def w13_6 := bs1 13 6 1002
def w13_7 := bs1 13 7 422
def w13_8 := bs1 13 8 140
def w13_9 := bs1 13 9 43
def w13_10 := bs1 13 10 13
def w13_11 := bs1 13 11 7
def w13_12 := bs1 13 12 0
def w13_13 := bs1 13 13 1
lemma w13 : cF mc 13 = 56754 := by
  simp [cF, Finset.sum_range_succ, w13_0, w13_1, w13_2, w13_3, w13_4, w13_5, w13_6, w13_7, w13_8,
    w13_9, w13_10, w13_11, w13_12, w13_13]
def t14_0_1 := tailEval 14 0 1 20483
def t14_0_0 := stepCount t14_0_1 6194
def w14_0 := firstCount t14_0_0
def w14_1 := bs1 14 1 23492
def w14_2 := bs1 14 2 15498
def w14_3 := bs1 14 3 10494
def w14_4 := bs1 14 4 6466
def w14_5 := bs1 14 5 3771
def w14_6 := bs1 14 6 2045
def w14_7 := bs1 14 7 1002
def w14_8 := bs1 14 8 422
def w14_9 := bs1 14 9 140
def w14_10 := bs1 14 10 43
def w14_11 := bs1 14 11 13
def w14_12 := bs1 14 12 7
def w14_13 := bs1 14 13 0
def w14_14 := bs1 14 14 1
lemma w14 : cF mc 14 = 90071 := by
  simp [cF, Finset.sum_range_succ, w14_0, w14_1, w14_2, w14_3, w14_4, w14_5, w14_6, w14_7, w14_8,
    w14_9, w14_10, w14_11, w14_12, w14_13, w14_14]

def t15_0_2 := tailEval 15 0 2 20823
def t15_0_1 := stepCount t15_0_2 9680
def t15_0_0 := stepCount t15_0_1 8835
def w15_0 := firstCount t15_0_0
def t15_1_1 := tailEval 15 1 1 24828
def t15_1_0 := stepCount t15_1_1 9670
def w15_1 := firstCount t15_1_0
def w15_2 := bs1 15 2 23492
def w15_3 := bs1 15 3 16310
def w15_4 := bs1 15 4 10494
def w15_5 := bs1 15 5 6466
def w15_6 := bs1 15 6 3771
def w15_7 := bs1 15 7 2045
def w15_8 := bs1 15 8 1002
def w15_9 := bs1 15 9 422
def w15_10 := bs1 15 10 140
def w15_11 := bs1 15 11 43
def w15_12 := bs1 15 12 13
def w15_13 := bs1 15 13 7
def w15_14 := bs1 15 14 0
def w15_15 := bs1 15 15 1
lemma w15 : cF mc 15 = 138042 := by
  simp [cF, Finset.sum_range_succ, w15_0, w15_1, w15_2, w15_3, w15_4, w15_5, w15_6, w15_7, w15_8,
    w15_9, w15_10, w15_11, w15_12, w15_13, w15_14, w15_15]

def t16_0_3 := tailEval 16 0 3 20823
def t16_0_2 := stepCount t16_0_3 10087
def t16_0_1 := stepCount t16_0_2 13252
def t16_0_0 := stepCount t16_0_1 12273
def w16_0 := firstCount t16_0_0
def t16_1_2 := tailEval 16 1 2 25471
def t16_1_1 := stepCount t16_1_2 10609
def t16_1_0 := stepCount t16_1_1 13252
def w16_1 := firstCount t16_1_0
def t16_2_1 := tailEval 16 2 1 24828
def t16_2_0 := stepCount t16_2_1 9670
def w16_2 := firstCount t16_2_0
def w16_3 := bs1 16 3 24474
def w16_4 := bs1 16 4 16310
def w16_5 := bs1 16 5 10494
def w16_6 := bs1 16 6 6466
def w16_7 := bs1 16 7 3771
def w16_8 := bs1 16 8 2045
def w16_9 := bs1 16 9 1002
def w16_10 := bs1 16 10 422
def w16_11 := bs1 16 11 140
def w16_12 := bs1 16 12 43
def w16_13 := bs1 16 13 13
def w16_14 := bs1 16 14 7
def w16_15 := bs1 16 15 0
def w16_16 := bs1 16 16 1
lemma w16 : cF mc 16 = 205453 := by
  simp [cF, Finset.sum_range_succ, w16_0, w16_1, w16_2, w16_3, w16_4, w16_5, w16_6, w16_7, w16_8,
    w16_9, w16_10, w16_11, w16_12, w16_13, w16_14, w16_15, w16_16]

def t17_0_4 := tailEval 17 0 4 20823
def t17_0_3 := stepCount t17_0_4 10087
def t17_0_2 := stepCount t17_0_3 13732
def t17_0_1 := stepCount t17_0_2 17771
def t17_0_0 := stepCount t17_0_1 16668
def w17_0 := firstCount t17_0_0
def t17_1_3 := tailEval 17 1 3 25471
def t17_1_2 := stepCount t17_1_3 11359
def t17_1_1 := stepCount t17_1_2 14350
def t17_1_0 := stepCount t17_1_1 17783
def w17_1 := firstCount t17_1_0
def t17_2_2 := tailEval 17 2 2 25471
def t17_2_1 := stepCount t17_2_2 10609
def t17_2_0 := stepCount t17_2_1 13252
def w17_2 := firstCount t17_2_0
def t17_3_1 := tailEval 17 3 1 25366
def t17_3_0 := stepCount t17_3_1 10300
def w17_3 := firstCount t17_3_0
def w17_4 := bs1 17 4 24474
def w17_5 := bs1 17 5 16310
def w17_6 := bs1 17 6 10494
def w17_7 := bs1 17 7 6466
def w17_8 := bs1 17 8 3771
def w17_9 := bs1 17 9 2045
def w17_10 := bs1 17 10 1002
def w17_11 := bs1 17 11 422
def w17_12 := bs1 17 12 140
def w17_13 := bs1 17 13 43
def w17_14 := bs1 17 14 13
def w17_15 := bs1 17 15 7
def w17_16 := bs1 17 16 0
def w17_17 := bs1 17 17 1
lemma w17 : cF mc 17 = 298230 := by
  simp [cF, Finset.sum_range_succ, w17_0, w17_1, w17_2, w17_3, w17_4, w17_5, w17_6, w17_7, w17_8,
    w17_9, w17_10, w17_11, w17_12, w17_13, w17_14, w17_15, w17_16, w17_17]

lemma a0 : a 0 = 0 :=
  (((a_eq 0).trans (card_V_W mc (0 + 2))).trans (card_W mc (0 + 2))).trans w2
/-- Controls: the entry's first terms a(1), ..., a(15). -/
lemma a1 : a 1 = 2 :=
  (((a_eq 1).trans (card_V_W mc (1 + 2))).trans (card_W mc (1 + 2))).trans w3
lemma a2 : a 2 = 5 :=
  (((a_eq 2).trans (card_V_W mc (2 + 2))).trans (card_W mc (2 + 2))).trans w4
lemma a3 : a 3 = 40 :=
  (((a_eq 3).trans (card_V_W mc (3 + 2))).trans (card_W mc (3 + 2))).trans w5
lemma a4 : a 4 = 207 :=
  (((a_eq 4).trans (card_V_W mc (4 + 2))).trans (card_W mc (4 + 2))).trans w6
lemma a5 : a 5 = 778 :=
  (((a_eq 5).trans (card_V_W mc (5 + 2))).trans (card_W mc (5 + 2))).trans w7
lemma a6 : a 6 = 2199 :=
  (((a_eq 6).trans (card_V_W mc (6 + 2))).trans (card_W mc (6 + 2))).trans w8
lemma a7 : a 7 = 5126 :=
  (((a_eq 7).trans (card_V_W mc (7 + 2))).trans (card_W mc (7 + 2))).trans w9
lemma a8 : a 8 = 10501 :=
  (((a_eq 8).trans (card_V_W mc (8 + 2))).trans (card_W mc (8 + 2))).trans w10
lemma a9 : a 9 = 19630 :=
  (((a_eq 9).trans (card_V_W mc (9 + 2))).trans (card_W mc (9 + 2))).trans w11
lemma a10 : a 10 = 34274 :=
  (((a_eq 10).trans (card_V_W mc (10 + 2))).trans (card_W mc (10 + 2))).trans w12
lemma a11 : a 11 = 56754 :=
  (((a_eq 11).trans (card_V_W mc (11 + 2))).trans (card_W mc (11 + 2))).trans w13
lemma a12 : a 12 = 90071 :=
  (((a_eq 12).trans (card_V_W mc (12 + 2))).trans (card_W mc (12 + 2))).trans w14
lemma a13 : a 13 = 138042 :=
  (((a_eq 13).trans (card_V_W mc (13 + 2))).trans (card_W mc (13 + 2))).trans w15
lemma a14 : a 14 = 205453 :=
  (((a_eq 14).trans (card_V_W mc (14 + 2))).trans (card_W mc (14 + 2))).trans w16
lemma a15 : a 15 = 298230 :=
  (((a_eq 15).trans (card_V_W mc (15 + 2))).trans (card_W mc (15 + 2))).trans w17

lemma rec_big (k : ℕ) :
    a (k + 16) + 28 * a (k + 14) + 70 * a (k + 12) + 28 * a (k + 10) + a (k + 8) =
      8 * a (k + 15) + 56 * a (k + 13) + 56 * a (k + 11) + 8 * a (k + 9) := by
  have h := lev0 mc inv0 inv1 inv2 inv3 inv4 inv5 inv6 inv7 (k + 10) (by omega)
  have e0 := a_eq (k + 8)
  have e1 := a_eq (k + 9)
  have e2 := a_eq (k + 10)
  have e3 := a_eq (k + 11)
  have e4 := a_eq (k + 12)
  have e5 := a_eq (k + 13)
  have e6 := a_eq (k + 14)
  have e7 := a_eq (k + 15)
  have e8 := a_eq (k + 16)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h e0 e1 e2 e3 e4 e5 e6 e7 e8
  omega

lemma recur (n : ℕ) (hn : 11 < n) :
    (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  rcases Nat.lt_or_ge n 16 with h | h
  · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 16 := ⟨n - 16, by omega⟩
    rw [show k + 16 - 1 = k + 15 by omega, show k + 16 - 2 = k + 14 by omega, show k + 16 - 3 = k + 13 by omega, show k + 16 - 4 = k + 12 by omega, show k + 16 - 5 = k + 11 by omega, show k + 16 - 6 = k + 10 by omega, show k + 16 - 7 = k + 9 by omega, show k + 16 - 8 = k + 8 by omega]
    have := rec_big k
    omega

lemma gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 8 : PowerSeries ℤ) =
    X * (2 - 11 * X + 56 * X ^ 2 - 85 * X ^ 3 + 102 * X ^ 4 - 231 * X ^ 5 + 302 * X ^ 6 - 129 * X ^ 7 - 44 * X ^ 8 + 49 * X ^ 9 - 10 * X ^ 10) := by
  have e : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 8 : PowerSeries ℤ) =
      PowerSeries.mk (fun n => (a n : ℤ))
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 8 * X ^ 1
      + PowerSeries.mk (fun n => (a n : ℤ)) * C 28 * X ^ 2
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 56 * X ^ 3
      + PowerSeries.mk (fun n => (a n : ℤ)) * C 70 * X ^ 4
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 56 * X ^ 5
      + PowerSeries.mk (fun n => (a n : ℤ)) * C 28 * X ^ 6
      - PowerSeries.mk (fun n => (a n : ℤ)) * C 8 * X ^ 7
      + PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 8 := by
    simp only [map_ofNat]
    ring
  have hN : (X * (2 - 11 * X + 56 * X ^ 2 - 85 * X ^ 3 + 102 * X ^ 4 - 231 * X ^ 5 + 302 * X ^ 6 - 129 * X ^ 7 - 44 * X ^ 8 + 49 * X ^ 9 - 10 * X ^ 10) :
      PowerSeries ℤ) =
      C 2 * X ^ 1 - C 11 * X ^ 2 + C 56 * X ^ 3 - C 85 * X ^ 4 + C 102 * X ^ 5 - C 231 * X ^ 6 + C 302 * X ^ 7 - C 129 * X ^ 8 - C 44 * X ^ 9 + C 49 * X ^ 10 - C 10 * X ^ 11 := by
    simp only [map_ofNat]
    ring
  rw [e, hN]
  ext m
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_C, coeff_mul_C]
  rcases Nat.lt_or_ge m 12 with hm | hm
  · interval_cases m <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 12 := ⟨m - 12, by omega⟩
    have r := recur (j + 12) (by omega)
    simp only [show 1 ≤ j + 12 by omega,
      show 2 ≤ j + 12 by omega,
      show 3 ≤ j + 12 by omega,
      show 4 ≤ j + 12 by omega,
      show 5 ≤ j + 12 by omega,
      show 6 ≤ j + 12 by omega,
      show 7 ≤ j + 12 by omega,
      show 8 ≤ j + 12 by omega,
      show 9 ≤ j + 12 by omega,
      show 10 ≤ j + 12 by omega,
      show 11 ≤ j + 12 by omega,
      if_true,
      show j + 12 - 1 = j + 11 by omega,
      show j + 12 - 2 = j + 10 by omega,
      show j + 12 - 3 = j + 9 by omega,
      show j + 12 - 4 = j + 8 by omega,
      show j + 12 - 5 = j + 7 by omega,
      show j + 12 - 6 = j + 6 by omega,
      show j + 12 - 7 = j + 5 by omega,
      show j + 12 - 8 = j + 4 by omega,
      show j + 12 - 9 = j + 3 by omega,
      show j + 12 - 10 = j + 2 by omega,
      show j + 12 - 11 = j + 1 by omega] at r ⊢
    simp
    linear_combination r

theorem sol : type_of% @OMA.S_oeis_a183910.main := ⟨gf, recur⟩

end OMA.P183910

theorem OMA.solution : type_of% @OMA.S_oeis_a183910.main := OMA.P183910.sol
