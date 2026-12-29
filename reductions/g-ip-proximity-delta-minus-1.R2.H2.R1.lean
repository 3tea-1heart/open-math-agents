import OMAReductions.R_g_ip_proximity_delta_minus_1_R2
import Mathlib

namespace OMA.R_g_ip_proximity_delta_minus_1_R2_H2_R1

open OMA.S_g_ip_proximity_delta_minus_1

-- An atom of positive cost is enough. The last case also requires a strict maximizer
-- and rules out the direct determinant certificate from every basis.

def H1 : Prop :=
  ∀ (r s : ℕ) (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ),
    r ≤ 1 →
    (∃ e, minor B e ≠ 0) →
    let A := fun x : Fin s → ℤ =>
      ((∀ i, ∑ j, B i j * x j = 0) ∧ (∀ j, 0 ≤ x j) ∧ x ≠ 0 ∧
      ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
        ∀ j, 0 ≤ y j ∧ y j ≤ x j) → y = 0 ∨ y = x)
    ∀ a, A a → 0 < c ⬝ᵥ a →
      ∃ E, c ⬝ᵥ a ≤ |minor (Matrix.of (Fin.cons c (fun i => B i))) E|

def H2 : Prop :=
  ∀ (r s : ℕ) (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ),
    2 ≤ r → s ≤ r + 3 →
    (∃ e, minor B e ≠ 0) →
    let A := fun x : Fin s → ℤ =>
      ((∀ i, ∑ j, B i j * x j = 0) ∧ (∀ j, 0 ≤ x j) ∧ x ≠ 0 ∧
      ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
        ∀ j, 0 ≤ y j ∧ y j ≤ x j) → y = 0 ∨ y = x)
    ∀ a, A a → 0 < c ⬝ᵥ a →
      ∃ E, c ⬝ᵥ a ≤ |minor (Matrix.of (Fin.cons c (fun i => B i))) E|

def H3 : Prop :=
  ∀ (r s : ℕ) (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ),
    2 ≤ r → r + 4 ≤ s →
    (∃ d f : ℤ, ∀ e, minor B e ≠ 0 → |minor B e| = d ∨ |minor B e| = f) →
    (∃ e, minor B e ≠ 0) →
    let A := fun x : Fin s → ℤ =>
      ((∀ i, ∑ j, B i j * x j = 0) ∧ (∀ j, 0 ≤ x j) ∧ x ≠ 0 ∧
      ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
        ∀ j, 0 ≤ y j ∧ y j ≤ x j) → y = 0 ∨ y = x)
    ∀ a, A a → 0 < c ⬝ᵥ a →
      ∃ E, c ⬝ᵥ a ≤ |minor (Matrix.of (Fin.cons c (fun i => B i))) E|

def H4 : Prop :=
  ∀ (r s : ℕ) (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ),
    2 ≤ r → r + 4 ≤ s →
    ¬ (∃ d f : ℤ, ∀ e, minor B e ≠ 0 → |minor B e| = d ∨ |minor B e| = f) →
    (∃ e, minor B e ≠ 0) →
    let A := fun x : Fin s → ℤ =>
      ((∀ i, ∑ j, B i j * x j = 0) ∧ (∀ j, 0 ≤ x j) ∧ x ≠ 0 ∧
      ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
        ∀ j, 0 ≤ y j ∧ y j ≤ x j) → y = 0 ∨ y = x)
    ∀ a, A a → 0 < c ⬝ᵥ a →
      (∀ x, A x → x ≠ a → c ⬝ᵥ x < c ⬝ᵥ a) →
      (∀ e, minor B e ≠ 0 → |minor B e| < ∑ j, if j ∈ Finset.univ.image e then 0 else a j) →
      ∃ E, c ⬝ᵥ a ≤ |minor (Matrix.of (Fin.cons c (fun i => B i))) E|

variable {r s : ℕ}

lemma cost_sub (c a b : Fin s → ℤ) :
    dotProduct c (a - b) = dotProduct c a - dotProduct c b := by
  simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma cost_add (c a b : Fin s → ℤ) :
    dotProduct c (a + b) = dotProduct c a + dotProduct c b := by
  simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma ker_sub {B : Matrix (Fin r) (Fin s) ℤ} {a b : Fin s → ℤ}
    (ha : (∀ i, ∑ j, B i j * a j = 0)) (hb : (∀ i, ∑ j, B i j * b j = 0)) : (∀ i, ∑ j, B i j * (a - b) j = 0) := by
  intro i
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ha i, hb i, sub_self]

lemma ker_add {B : Matrix (Fin r) (Fin s) ℤ} {a b : Fin s → ℤ}
    (ha : (∀ i, ∑ j, B i j * a j = 0)) (hb : (∀ i, ∑ j, B i j * b j = 0)) : (∀ i, ∑ j, B i j * (a + b) j = 0) := by
  intro i
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha i, hb i, add_zero]

-- A positive part of minimum mass is indecomposable even for signed c.
lemma extract {B : Matrix (Fin r) (Fin s) ℤ} {c w : Fin s → ℤ}
    (hw : (∀ i, ∑ j, B i j * w j = 0)) (hn : ∀ j, 0 ≤ w j) (hp : 0 < dotProduct c w) :
    ∃ a : Fin s → ℤ, ((∀ i, ∑ j, B i j * a j = 0) ∧ (∀ j, 0 ≤ a j) ∧ a ≠ 0 ∧
      ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
        ∀ j, 0 ≤ y j ∧ y j ≤ a j) → y = 0 ∨ y = a) ∧
      ((∀ i, ∑ j, B i j * a j = 0) ∧ ∀ j, 0 ≤ a j ∧ a j ≤ w j) ∧ 0 < dotProduct c a := by
  classical
  let P := fun x : Fin s → ℤ => ((∀ i, ∑ j, B i j * x j = 0) ∧ ∀ j, 0 ≤ x j ∧ x j ≤ w j) ∧ 0 < dotProduct c x
  let mass := fun x : Fin s → ℤ => ∑ j, (x j).toNat
  have ex : ∃ x, P x := ⟨w, ⟨hw, fun j => ⟨hn j, le_rfl⟩⟩, hp⟩
  obtain ⟨a, ha, hmin⟩ := OMA.R_g_ip_proximity_delta_minus_1_R2.least_weight P mass ex
  have nz : a ≠ 0 := by
    intro h
    have pos := ha.2
    simp [h, dotProduct] at pos
  have rigid : ∀ x : Fin s → ℤ, ((∀ i, ∑ j, B i j * x j = 0) ∧ ∀ j, 0 ≤ x j ∧ x j ≤ a j) → 0 < dotProduct c x → x = a := by
    intro x hx px
    have low := hmin x ⟨⟨hx.1, fun j =>
      ⟨(hx.2 j).1, (hx.2 j).2.trans (ha.1.2 j).2⟩⟩, px⟩
    funext j
    by_contra ne
    apply not_lt_of_ge low
    unfold mass
    apply Finset.sum_lt_sum
    · intro i _
      have := (hx.2 i).2
      omega
    · refine ⟨j, Finset.mem_univ j, ?_⟩
      have := hx.2 j
      omega
  refine ⟨a, ⟨ha.1.1, fun j => (ha.1.2 j).1, nz, ?_⟩, ha.1, ha.2⟩
  intro x hx
  by_cases pos : 0 < dotProduct c x
  · exact Or.inr (rigid x hx pos)
  have rest : ((∀ i, ∑ j, B i j * (a - x) j = 0) ∧ ∀ j, 0 ≤ (a - x) j ∧ (a - x) j ≤ a j) := by
    refine ⟨ker_sub ha.1.1 hx.1, fun j => ?_⟩
    rw [Pi.sub_apply]
    have := hx.2 j
    omega
  have h := rigid (a - x) rest (by
    rw [cost_sub]
    exact sub_pos.mpr (lt_of_le_of_lt (le_of_not_gt pos) ha.2))
  left
  funext j
  have hj : a j - x j = a j := congrFun h j
  change x j = 0
  omega

-- Build a chain without choosing an ordering of all the atoms of w.
-- Each step costs at most D. The remaining cost stays high enough.
lemma prefixes {B : Matrix (Fin r) (Fin s) ℤ} {c : Fin s → ℤ} {D : ℕ}
    (cap : ∀ a : Fin s → ℤ, ((∀ i, ∑ j, B i j * a j = 0) ∧ (∀ j, 0 ≤ a j) ∧ a ≠ 0 ∧
      ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
        ∀ j, 0 ≤ y j ∧ y j ≤ a j) → y = 0 ∨ y = a) → dotProduct c a ≤ D)
    (n : ℕ) (w : Fin s → ℤ) (hw : (∀ i, ∑ j, B i j * w j = 0)) (hn : ∀ j, 0 ≤ w j)
    (hp : ((n : ℤ) - 1) * D < dotProduct c w) :
    ∃ v : ℕ → Fin s → ℤ,
      (∀ i, i ≤ n → ((∀ l, ∑ j, B l j * v i j = 0) ∧ ∀ j, 0 ≤ v i j ∧ v i j ≤ w j) ∧
        0 ≤ dotProduct c (v i) ∧ dotProduct c (v i) ≤ (n : ℤ) * D) ∧
      ∀ i j, i < j → j ≤ n → (∀ k, v i k ≤ v j k) ∧ dotProduct c (v i) < dotProduct c (v j) := by
  induction n generalizing w with
  | zero =>
    refine ⟨fun _ => 0, ?_, fun i j hij hj => by omega⟩
    intro i _
    exact ⟨⟨by simp, fun j => ⟨le_rfl, hn j⟩⟩, by simp [dotProduct], by simp [dotProduct]⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_sub_cancel_right] at hp
    have pos : 0 < dotProduct c w := lt_of_le_of_lt (by positivity) hp
    obtain ⟨a, atomA, ha, pa⟩ := extract hw hn pos
    have ua := cap a atomA
    have rest : ((n : ℤ) - 1) * D < dotProduct c (w - a) := by
      rw [cost_sub, sub_mul, one_mul]
      omega
    obtain ⟨u, hu, hlt⟩ := ih (w - a) (ker_sub hw ha.1)
      (fun j => sub_nonneg.mpr (ha.2 j).2) rest
    let v : ℕ → Fin s → ℤ
      | 0 => 0
      | i + 1 => a + u i
    refine ⟨v, ?_, ?_⟩
    · rintro (_ | i) hi
      · refine ⟨⟨by simp [v], fun j => ⟨le_rfl, hn j⟩⟩, by simp [v, dotProduct], ?_⟩
        rw [show dotProduct c (v 0) = 0 by simp [v, dotProduct]]
        positivity
      · obtain ⟨hpart, lo, up⟩ := hu i (by omega)
        change ((∀ l, ∑ j, B l j * (a + u i) j = 0) ∧ ∀ j, 0 ≤ (a + u i) j ∧ (a + u i) j ≤ w j) ∧ 0 ≤ dotProduct c (a + u i) ∧
          dotProduct c (a + u i) ≤ ((n.succ : ℕ) : ℤ) * D
        rw [cost_add, Nat.cast_succ, add_mul, one_mul]
        refine ⟨⟨ker_add ha.1 hpart.1, fun j => ?_⟩, by omega, by omega⟩
        have h₁ := ha.2 j
        have h₂ := hpart.2 j
        rw [Pi.sub_apply] at h₂
        rw [Pi.add_apply]
        omega
    · intro i j hij hj
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero =>
          obtain ⟨hpart, lo, _⟩ := hu j (by omega)
          refine ⟨fun k => add_nonneg (ha.2 k).1 (hpart.2 k).1, ?_⟩
          change dotProduct c 0 < dotProduct c (a + u j)
          rw [cost_add, show dotProduct c 0 = 0 by simp [dotProduct]]
          omega
        | succ i =>
          obtain ⟨mono, lt⟩ := hlt i j (by omega) (by omega)
          refine ⟨fun k => add_le_add le_rfl (mono k), ?_⟩
          change dotProduct c (a + u i) < dotProduct c (a + u j)
          rw [cost_add, cost_add]
          omega

lemma residue_pair (g : ℕ) (hg : 0 < g) (p : ℕ → ℤ) :
    ∃ i j : ℕ, i < j ∧ j ≤ g ∧ (g : ℤ) ∣ p j - p i := by
  let f := fun i => p i % (g : ℤ)
  have hgz : (0 : ℤ) < g := by exact_mod_cast hg
  have hc : (Finset.Ico (0 : ℤ) g).card < (Finset.range (g + 1)).card := by
    rw [Int.card_Ico, Finset.card_range]
    omega
  have hf : Set.MapsTo f (Finset.range (g + 1) : Set ℕ) (Finset.Ico (0 : ℤ) g : Set ℤ) :=
    fun i _ => Finset.mem_Ico.mpr
      ⟨Int.emod_nonneg (p i) hgz.ne', Int.emod_lt_of_pos (p i) hgz⟩
  obtain ⟨i, hi, j, hj, ne, eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨i, j, h, by omega, Int.modEq_iff_dvd.mp eq⟩
  · exact ⟨j, i, h, by omega, Int.modEq_iff_dvd.mp eq.symm⟩

lemma aggregate {B : Matrix (Fin r) (Fin s) ℤ} {c : Fin s → ℤ} {g D : ℕ}
    (cap : ∀ a : Fin s → ℤ, ((∀ i, ∑ j, B i j * a j = 0) ∧ (∀ j, 0 ≤ a j) ∧ a ≠ 0 ∧
      ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
        ∀ j, 0 ≤ y j ∧ y j ≤ a j) → y = 0 ∨ y = a) → dotProduct c a ≤ D) (hg : 0 < g)
    (w : Fin s → ℤ) (hw : (∀ i, ∑ j, B i j * w j = 0)) (hn : ∀ j, 0 ≤ w j)
    (hp : ((g : ℤ) - 1) * D < dotProduct c w) :
    ∃ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) ∧ (∀ j, 0 ≤ x j ∧ x j ≤ w j) ∧ (g : ℤ) ∣ dotProduct c x ∧
      0 < dotProduct c x ∧ dotProduct c x ≤ (g : ℤ) * D := by
  obtain ⟨v, hv, hlt⟩ := prefixes cap g w hw hn hp
  obtain ⟨i, j, hij, hj, hd⟩ := residue_pair g hg (fun i => dotProduct c (v i))
  obtain ⟨hpi, li, _⟩ := hv i (by omega)
  obtain ⟨hpj, _, uj⟩ := hv j hj
  obtain ⟨mono, lt⟩ := hlt i j hij hj
  refine ⟨v j - v i, ker_sub hpj.1 hpi.1, ?_, ?_⟩
  · intro k
    exact ⟨sub_nonneg.mpr (mono k), (sub_le_self _ (hpi.2 k).1).trans (hpj.2 k).2⟩
  · rw [cost_sub]
    exact ⟨hd, sub_pos.mpr lt, (sub_le_self _ li).trans uj⟩

-- Dickson finiteness lets us take a maximum-cost atom, breaking ties
-- by the squared Euclidean norm.
lemma finite_atoms (B : Matrix (Fin r) (Fin s) ℤ) :
    {a : Fin s → ℤ | ((∀ i, ∑ j, B i j * a j = 0) ∧ (∀ j, 0 ≤ a j) ∧ a ≠ 0 ∧
      ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
        ∀ j, 0 ≤ y j ∧ y j ≤ a j) → y = 0 ∨ y = a)}.Finite := by
  let coeVec := fun (x : Fin s → ℕ) (i : Fin s) => (x i : ℤ)
  let S : Set (Fin s → ℕ) := {x | ((∀ i, ∑ j, B i j * (coeVec x) j = 0) ∧ (∀ j, 0 ≤ (coeVec x) j) ∧ (coeVec x) ≠ 0 ∧
      ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
        ∀ j, 0 ≤ y j ∧ y j ≤ (coeVec x) j) → y = 0 ∨ y = (coeVec x))}
  have anti : IsAntichain (· ≤ ·) S := by
    intro x hx y hy ne h
    change ((∀ i, ∑ j, B i j * (coeVec x) j = 0) ∧ (∀ j, 0 ≤ (coeVec x) j) ∧ (coeVec x) ≠ 0 ∧
      ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
        ∀ j, 0 ≤ y j ∧ y j ≤ (coeVec x) j) → y = 0 ∨ y = (coeVec x)) at hx
    change ((∀ i, ∑ j, B i j * (coeVec y) j = 0) ∧ (∀ j, 0 ≤ (coeVec y) j) ∧ (coeVec y) ≠ 0 ∧
      ∀ z : Fin s → ℤ, ((∀ i, ∑ j, B i j * z j = 0) ∧
        ∀ j, 0 ≤ z j ∧ z j ≤ (coeVec y) j) → z = 0 ∨ z = (coeVec y)) at hy
    have partX : ((∀ i, ∑ j, B i j * (coeVec x) j = 0) ∧ ∀ j, 0 ≤ (coeVec x) j ∧ (coeVec x) j ≤ (coeVec y) j) := by
      refine ⟨hx.1, fun i => ⟨hx.2.1 i, ?_⟩⟩
      change (x i : ℤ) ≤ (y i : ℤ)
      exact_mod_cast h i
    have eq := (hy.2.2.2 _ partX).resolve_left hx.2.2.1
    apply ne
    funext i
    have hi : (x i : ℤ) = (y i : ℤ) := congrFun eq i
    exact_mod_cast hi
  have sf := WellQuasiOrderedLE.finite_of_isAntichain anti
  apply (sf.image coeVec).subset
  intro a ha
  change ((∀ i, ∑ j, B i j * a j = 0) ∧ (∀ j, 0 ≤ a j) ∧ a ≠ 0 ∧
      ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
        ∀ j, 0 ≤ y j ∧ y j ≤ a j) → y = 0 ∨ y = a) at ha
  let t := fun i => (a i).toNat
  have e : coeVec t = a := funext fun i => Int.toNat_of_nonneg (ha.2.1 i)
  refine ⟨t, ?_, e⟩
  change ((∀ i, ∑ j, B i j * (coeVec t) j = 0) ∧ (∀ j, 0 ≤ (coeVec t) j) ∧ (coeVec t) ≠ 0 ∧
      ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧
        ∀ j, 0 ≤ y j ∧ y j ≤ (coeVec t) j) → y = 0 ∨ y = (coeVec t))
  rwa [e]
lemma norm_eq {x a : Fin s → ℤ}
    (hn : dotProduct x x ≤ dotProduct a a) (ht : dotProduct a x = dotProduct a a) : x = a := by
  have iden : ∑ j, (x j - a j) ^ 2 = dotProduct x x + dotProduct a a - 2 * dotProduct a x := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have nn : 0 ≤ ∑ j, (x j - a j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sum0 : (∑ j, (x j - a j) ^ 2) = 0 := by omega
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at sum0
  funext j
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (sum0 j (Finset.mem_univ _)))

-- Expand along the added column, then sum using the kernel equations.
lemma expansion (B : Matrix (Fin r) (Fin s) ℤ) (c a : Fin s → ℤ)
    (ha : ∀ i, ∑ j, B i j * a j = 0) (e : Fin r → Fin s) :
    minor B e * (c ⬝ᵥ a) =
      ∑ j, a j * minor (Matrix.of (Fin.cons c (fun i => B i))) (Fin.cons j e) := by
  let M : Matrix (Fin (r+1)) (Fin s) ℤ := Matrix.of (Fin.cons c (fun i => B i))
  have col (j : Fin s) : minor M (Fin.cons j e) =
      ∑ i : Fin (r+1), ((-1 : ℤ) ^ i.val * minor (M.submatrix i.succAbove id) e) * M i j := by
    rw [minor, Matrix.det_succ_column_zero]
    apply Finset.sum_congr rfl
    intro i _
    change (-1 : ℤ) ^ i.val * M i j * minor (M.submatrix i.succAbove id) e = _
    ring
  change _ = ∑ j, a j * minor M (Fin.cons j e)
  simp only [col, Finset.mul_sum]
  rw [Finset.sum_comm, Fin.sum_univ_succ]
  have eq (i : Fin (r+1)) (t : ℤ) :
      (∑ j, a j * (t * M i j)) = t * (M i ⬝ᵥ a) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [eq, Fin.val_zero, pow_zero, one_mul]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun i : Fin r =>
    ((-1 : ℤ) ^ i.succ.val * minor (M.submatrix i.succ.succAbove id) e) * (M i.succ ⬝ᵥ a))
    (fun i _ => mul_eq_zero_of_right _ (ha i)), add_zero]
  rfl

lemma repeated (A : Matrix (Fin (r+1)) (Fin s) ℤ) {e : Fin r → Fin s}
    {j : Fin s} (hj : j ∈ Finset.univ.image e) : minor A (Fin.cons j e) = 0 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
  exact Matrix.det_zero_of_column_eq (Fin.succ_ne_zero i) (by intro k; rfl)

lemma linear_minor (B : Matrix (Fin r) (Fin s) ℤ) (u c : Fin s → ℤ) (N : ℤ)
    (E : Fin (r+1) → Fin s) :
    minor (Matrix.of (Fin.cons (fun j => u j + N * c j) (fun i => B i))) E =
      minor (Matrix.of (Fin.cons u (fun i => B i))) E +
      N * minor (Matrix.of (Fin.cons c (fun i => B i))) E := by
  simp only [minor, Matrix.det_succ_row_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let m := minor B (E ∘ i.succAbove)
  change (-1 : ℤ) ^ i.val * (u (E i) + N * c (E i)) * m =
    (-1 : ℤ) ^ i.val * u (E i) * m + N * ((-1 : ℤ) ^ i.val * c (E i) * m)
  ring

lemma basis_bound {B : Matrix (Fin r) (Fin s) ℤ} {e : Fin r → Fin s}
    {c a : Fin s → ℤ} {D : ℕ}
    (hc : ∀ E, |minor (Matrix.of (Fin.cons c (fun i => B i))) E| ≤ D)
    (ha : (∀ i, ∑ j, B i j * a j = 0)) (nn : ∀ j, 0 ≤ a j) :
    |minor B e| * |(c ⬝ᵥ a)| ≤ (∑ j, if j ∈ Finset.univ.image e then 0 else a j) * D := by
  rw [← abs_mul, expansion B c a ha e]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j ∈ Finset.univ.image e
  · rw [if_pos hj, repeated _ hj, mul_zero, abs_zero, zero_mul]
  · rw [if_neg hj, abs_mul, abs_of_nonneg (nn j)]
    exact mul_le_mul_of_nonneg_left (hc _) (nn j)

lemma price_of_basis {B : Matrix (Fin r) (Fin s) ℤ} {e : Fin r → Fin s}
    {c a : Fin s → ℤ} {D : ℕ} (he : minor B e ≠ 0)
    (hc : ∀ E, |minor (Matrix.of (Fin.cons c (fun i => B i))) E| ≤ D)
    (ha : (∀ i, ∑ j, B i j * a j = 0)) (nn : ∀ j, 0 ≤ a j)
    (hle : (∑ j, if j ∈ Finset.univ.image e then 0 else a j) ≤ |minor B e|) :
    |(c ⬝ᵥ a)| ≤ D := by
  apply (mul_le_mul_iff_right₀ (abs_pos.mpr he)).mp
  exact (basis_bound (e := e) hc ha nn).trans
    (mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg D))

-- Strictly separate one maximizer by an integral perturbation.
lemma expose (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ)
    {D : ℕ} (hc : ∀ E, |minor (Matrix.of (Fin.cons c (fun i => B i))) E| ≤ D)
    (S : Set (Fin s → ℤ)) (fs : S.Finite) (a : Fin s → ℤ) (ha : a ∈ S)
    (big : (D : ℤ) < c ⬝ᵥ a) :
    ∃ (d u : Fin s → ℤ) (T : ℕ), u ∈ S ∧
      (∀ x ∈ S, x ≠ u → d ⬝ᵥ x < d ⬝ᵥ u) ∧
      (∀ E, |minor (Matrix.of (Fin.cons d (fun i => B i))) E| ≤ T) ∧
      (T : ℤ) < d ⬝ᵥ u := by
  obtain ⟨u, hu, top, tie⟩ : ∃ u ∈ S, (∀ x ∈ S, c ⬝ᵥ x ≤ c ⬝ᵥ u) ∧
      ∀ x ∈ S, x ≠ u → c ⬝ᵥ x = c ⬝ᵥ u → u ⬝ᵥ x < u ⬝ᵥ u := by
    obtain ⟨w, hw, top⟩ := Set.exists_max_image _ (dotProduct c) fs ⟨a, ha⟩
    let P := {v | v ∈ S ∧ dotProduct c v = dotProduct c w}
    have ft : P.Finite := fs.subset fun _ hx => hx.1
    obtain ⟨u, ⟨hu, ue⟩, hi⟩ := Set.exists_max_image _ (fun v => dotProduct v v) ft ⟨w, hw, rfl⟩
    refine ⟨u, hu, fun x hx => (top x hx).trans ue.ge, ?_⟩
    intro x hx ne eq
    have bound : dotProduct x x ≤ dotProduct u u := hi x ⟨hx, eq.trans ue⟩
    have h : 2 * dotProduct u x ≤ dotProduct u u + dotProduct x x := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (u j - x j)]
    exact lt_of_le_of_ne (by omega) (fun e => ne (norm_eq bound e))

  have bigger := big.trans_le (top a ha)
  obtain ⟨z, _, best⟩ := Set.exists_max_image _ (dotProduct u) fs ⟨u, hu⟩
  have sn : Nonempty (Fin s) := by
    by_contra h
    have := not_nonempty_iff.mp h
    simp [dotProduct] at big
    exact big.not_ge (Int.natCast_nonneg D)
  obtain ⟨G, _, high⟩ := Set.exists_max_image _
    (fun E => |minor (Matrix.of (Fin.cons u (fun i => B i))) E|) Set.finite_univ
    ⟨fun _ => Classical.choice sn, Set.mem_univ _⟩
  let m := |minor (Matrix.of (Fin.cons u (fun i => B i))) G|
  have mn : 0 ≤ m := abs_nonneg _
  let N := m + |dotProduct u z| + 1
  have nbig : m < N := by unfold N; have := abs_nonneg (dotProduct u z); omega
  have more : dotProduct u z < N := by unfold N; have := le_abs_self (dotProduct u z); omega
  have np := mn.trans_lt nbig
  let d := fun j => u j + N * c j
  have val : ∀ v, dotProduct d v = dotProduct u v + N * dotProduct c v := by
    intro v
    simp only [d, dotProduct, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have up : 0 ≤ dotProduct u u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  let T := (m + N * D).toNat
  have te : (T : ℤ) = m + N * D :=
    Int.toNat_of_nonneg (add_nonneg mn (mul_nonneg np.le (Int.natCast_nonneg _)))
  refine ⟨d, u, T, hu, ?_, ?_, ?_⟩
  · intro x hx ne
    rw [val, val]
    rcases (top x hx).eq_or_lt with eq | lt
    · rw [eq]
      have := tie x hx ne eq
      omega
    have bx : dotProduct u x ≤ dotProduct u z := best x hx
    have cmp := mul_le_mul_of_nonneg_left (show dotProduct c x + 1 ≤ dotProduct c u by omega) np.le
    rw [mul_add, mul_one] at cmp
    omega
  · intro E
    have iden : minor (Matrix.of (Fin.cons d (fun i => B i))) E =
        minor (Matrix.of (Fin.cons u (fun i => B i))) E + N * minor (Matrix.of (Fin.cons c (fun i => B i))) E := by
      exact linear_minor B u c N E
    rw [te, iden]
    refine (abs_add_le _ _).trans (add_le_add (high E (Set.mem_univ E)) ?_)
    rw [abs_mul, abs_of_pos np]
    exact mul_le_mul_of_nonneg_left (hc E) np.le
  · have cmp := mul_le_mul_of_nonneg_left (show (D : ℤ) + 1 ≤ dotProduct c u by omega) np.le
    rw [mul_add, mul_one] at cmp
    rw [te, val]
    omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_ip_proximity_delta_minus_1_R2.H2 := by
  intro low narrow few core r s g D B c hg _ hr _ hc
  refine aggregate (B := B) (c := c) (D := D) ?_ hg
  intro a ha
  by_contra! big
  obtain ⟨d, u, T, hu, strict, cap, bad⟩ := expose B c hc _ (finite_atoms B) a ha big
  have pos := (Int.natCast_nonneg T).trans_lt bad
  have impossible : ¬ ∃ E, d ⬝ᵥ u ≤ |minor (Matrix.of (Fin.cons d (fun i => B i))) E| := by
    rintro ⟨E, h⟩
    exact bad.not_ge (h.trans (cap E))
  apply impossible
  by_cases small : r ≤ 1
  · exact low r s B d small hr u hu pos
  have rows : 2 ≤ r := by omega
  by_cases thin : s ≤ r + 3
  · exact narrow r s B d rows thin hr u hu pos
  have wide : r + 4 ≤ s := by omega
  by_cases two : (∃ d f : ℤ, ∀ e, minor B e ≠ 0 → |minor B e| = d ∨ |minor B e| = f)
  · exact few r s B d rows wide two hr u hu pos
  refine core r s B d rows wide two hr u hu pos strict ?_
  intro e he
  by_contra! le
  exact bad.not_ge ((le_abs_self _).trans (price_of_basis he cap hu.1 hu.2.1 le))

end OMA.R_g_ip_proximity_delta_minus_1_R2_H2_R1
