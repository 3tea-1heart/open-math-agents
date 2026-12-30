import OMAStatements.S_oeis_a026135
import Mathlib

open OMA.S_oeis_a026135 Polynomial

/-- Walks of length `n` from `x0` to `y` whose `j`-th step satisfies `R j`. -/
def OMA.a026135_WalkSet {α : Type} (R : ℕ → α → α → Prop) (x0 : α) (n : ℕ) (y : α) : Set (Fin (n + 1) → α) :=
  {s | s 0 = x0 ∧ s (Fin.last n) = y ∧ ∀ i : Fin n, R (i.val + 1) (s i.castSucc) (s i.succ)}

noncomputable def OMA.a026135_walkEquiv {α : Type} (R : ℕ → α → α → Prop) (pred : ℕ → α → Finset α)
    (hpred : ∀ j x y, R j x y ↔ x ∈ pred j y) (x0 : α) (n : ℕ) (y : α) :
    (OMA.a026135_WalkSet R x0 (n + 1) y) ≃ (Σ x : {x // x ∈ pred (n + 1) y}, OMA.a026135_WalkSet R x0 n x.1) where
  toFun s := ⟨⟨s.1 (Fin.last n).castSucc, by
      have h := s.2.2.2 (Fin.last n)
      rw [Fin.succ_last, s.2.2.1] at h
      exact (hpred _ _ _).mp h⟩,
    ⟨Fin.init s.1, by
      refine ⟨?_, rfl, ?_⟩
      · exact s.2.1
      · intro i
        have h := s.2.2.2 i.castSucc
        exact h⟩⟩
  invFun p := ⟨Fin.snoc p.2.1 y, by
      refine ⟨?_, ?_, ?_⟩
      · have : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
        rw [this, Fin.snoc_castSucc]
        exact p.2.2.1
      · exact Fin.snoc_last _ _
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, p.2.2.2.1]
          exact (hpred _ _ _).mpr p.1.2
        · have e : (i'.castSucc).succ = (i'.succ).castSucc := rfl
          rw [e, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact p.2.2.2.2 i'⟩
  left_inv s := by
    apply Subtype.ext
    show Fin.snoc (Fin.init s.1) y = s.1
    have h := Fin.snoc_init_self s.1
    have hy := s.2.2.1
    rw [hy] at h
    exact h
  right_inv p := by
    obtain ⟨⟨x, hx⟩, ⟨s', hs'⟩⟩ := p
    have h1 : (Fin.snoc s' y : Fin (n + 2) → α) (Fin.last n).castSucc = x := by
      rw [Fin.snoc_castSucc]; exact hs'.2.1
    subst h1
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    show Fin.init (Fin.snoc s' y : Fin (n + 2) → α) = s'
    exact Fin.init_snoc _ _

theorem OMA.a026135_walk_count {α : Type} [DecidableEq α] (R : ℕ → α → α → Prop) (pred : ℕ → α → Finset α)
    (hpred : ∀ j x y, R j x y ↔ x ∈ pred j y) (x0 : α) (g : ℕ → α → ℕ)
    (hg0 : ∀ y, g 0 y = if y = x0 then 1 else 0)
    (hg : ∀ n y, g (n + 1) y = ∑ x ∈ pred (n + 1) y, g n x) :
    ∀ n : ℕ, ∀ y : α, Finite (OMA.a026135_WalkSet R x0 n y) ∧ Nat.card (OMA.a026135_WalkSet R x0 n y) = g n y := by
  intro n
  induction n with
  | zero =>
    intro y
    by_cases hy : y = x0
    · have hS : OMA.a026135_WalkSet R x0 0 y = {fun _ => x0} := by
        ext s
        simp only [OMA.a026135_WalkSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h0, _, _⟩
          funext i
          rw [Fin.eq_zero i]; exact h0
        · rintro rfl
          exact ⟨rfl, hy.symm, fun i => i.elim0⟩
      rw [hS, hg0, if_pos hy]
      exact ⟨Finite.of_fintype _, by simp⟩
    · have hS : OMA.a026135_WalkSet R x0 0 y = ∅ := by
        ext s
        simp only [OMA.a026135_WalkSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, h1, _⟩
        apply hy
        rw [← h1, ← h0]
        rfl
      rw [hS, hg0, if_neg hy]
      exact ⟨Finite.of_fintype _, by simp⟩
  | succ n ih =>
    intro y
    have e := OMA.a026135_walkEquiv R pred hpred x0 n y
    have : ∀ x : {x // x ∈ pred (n + 1) y}, Finite (OMA.a026135_WalkSet R x0 n x.1) := fun x => (ih x.1).1
    refine ⟨Finite.of_equiv _ e.symm, ?_⟩
    rw [Nat.card_congr e, Nat.card_sigma, hg]
    rw [← Finset.sum_coe_sort (pred (n + 1) y) (fun x => g n x)]
    apply Finset.sum_congr rfl
    intro x _
    exact (ih x.1).2

def OMA.a026135_g : ℕ → ℤ → ℕ
  | 0, y => if y = 0 then 1 else 0
  | j + 1, y => if j + 1 ≤ 1 then OMA.a026135_g j (y - 1) + OMA.a026135_g j (y + 1)
      else OMA.a026135_g j (y - 1) + OMA.a026135_g j y + OMA.a026135_g j (y + 1)


theorem OMA.a026135_gz : ∀ n : ℕ, ∀ y : ℤ, y < -(n : ℤ) → OMA.a026135_g n y = 0 := by
  intro n
  induction n with
  | zero =>
    intro y hy
    rw [OMA.a026135_g, if_neg (by push_cast at hy; omega)]
  | succ n ih =>
    intro y hy
    push_cast at hy
    rw [OMA.a026135_g, ih (y - 1) (by omega), ih y (by omega), ih (y + 1) (by omega)]
    simp

/-- During the first steps the walk counts are the coefficients of `(1 + x^2)^j`. -/
theorem OMA.a026135_G0 : ∀ j : ℕ, j ≤ 1 → ∀ k : ℕ,
    (OMA.a026135_g j ((k : ℤ) - (j : ℤ)) : ℤ) = ((1 + X ^ 2 : ℤ[X]) ^ j).coeff k := by
  intro j
  induction j with
  | zero =>
    intro _ k
    rw [OMA.a026135_g, pow_zero, coeff_one]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg (by push_cast; omega), if_neg hk]; simp
  | succ j ih =>
    intro hj k
    have e : ((1 + X ^ 2 : ℤ[X]) ^ (j + 1)) = (1 + X ^ 2 : ℤ[X]) ^ j + (1 + X ^ 2 : ℤ[X]) ^ j * X ^ 2 := by
      rw [pow_succ]; ring
    rw [OMA.a026135_g, if_pos hj, e, coeff_add, coeff_mul_X_pow']
    have e1 : ((k : ℤ) - ((j + 1 : ℕ) : ℤ) + 1) = (k : ℤ) - (j : ℤ) := by push_cast; ring
    rw [Nat.cast_add, e1, ih (by omega) k]
    by_cases hk : 2 ≤ k
    · rw [if_pos hk]
      have e2 : ((k : ℤ) - ((j + 1 : ℕ) : ℤ) - 1) = ((k - 2 : ℕ) : ℤ) - (j : ℤ) := by push_cast; omega
      rw [e2, ih (by omega) (k - 2)]
      ring
    · rw [if_neg hk, OMA.a026135_gz j _ (by push_cast; omega)]
      simp

theorem OMA.a026135_G : ∀ m k : ℕ,
    (OMA.a026135_g (m + 1) ((k : ℤ) - ((m + 1 : ℕ) : ℤ)) : ℤ) =
      ((1 + X ^ 2 : ℤ[X]) ^ 1 * (1 + X + X ^ 2) ^ m).coeff k := by
  intro m
  induction m with
  | zero =>
    intro k
    rw [pow_zero, mul_one, Nat.zero_add]
    exact OMA.a026135_G0 1 (le_refl _) k
  | succ m ih =>
    intro k
    have e : ((1 + X ^ 2 : ℤ[X]) ^ 1 * (1 + X + X ^ 2) ^ (m + 1)) =
        (1 + X ^ 2 : ℤ[X]) ^ 1 * (1 + X + X ^ 2) ^ m + (1 + X ^ 2 : ℤ[X]) ^ 1 * (1 + X + X ^ 2) ^ m * X ^ 1
          + (1 + X ^ 2 : ℤ[X]) ^ 1 * (1 + X + X ^ 2) ^ m * X ^ 2 := by
      rw [pow_succ]; ring
    rw [show m + 1 + 1 = (m + 1) + 1 by ring, OMA.a026135_g, if_neg (by omega), e, coeff_add, coeff_add,
      coeff_mul_X_pow', coeff_mul_X_pow']
    have e0 : ((k : ℤ) - ((m + 1 + 1 : ℕ) : ℤ) + 1) = (k : ℤ) - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [Nat.cast_add, Nat.cast_add, e0, ih k]
    by_cases h1 : 1 ≤ k
    · have e1 : ((k : ℤ) - ((m + 1 + 1 : ℕ) : ℤ)) = ((k - 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [if_pos h1, e1, ih (k - 1)]
      by_cases h2 : 2 ≤ k
      · have e2 : (((k - 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) - 1) = ((k - 2 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) := by
          push_cast; omega
        rw [if_pos h2, e2, ih (k - 2)]
        ring
      · rw [if_neg h2, OMA.a026135_gz (m + 1) _ (by push_cast; omega)]
        simp
        ring
    · rw [if_neg h1, if_neg (by omega), OMA.a026135_gz (m + 1) _ (by push_cast; omega),
        OMA.a026135_gz (m + 1) _ (by push_cast; omega)]
      simp



theorem OMA.a026135_gsym : ∀ n : ℕ, ∀ y : ℤ, OMA.a026135_g n (-y) = OMA.a026135_g n y := by
  intro n
  induction n with
  | zero =>
    intro y
    rw [OMA.a026135_g, OMA.a026135_g]
    by_cases hy : y = 0
    · rw [if_pos hy, if_pos (by omega)]
    · rw [if_neg hy, if_neg (by omega)]
  | succ n ih =>
    intro y
    rw [OMA.a026135_g, OMA.a026135_g]
    have e1 : -y - 1 = -(y + 1) := by ring
    have e2 : -y + 1 = -(y - 1) := by ring
    rw [e1, e2, ih (y + 1), ih (y - 1), ih y]
    split_ifs <;> ring

/-- The reflected difference of unrestricted walk counts. -/
def OMA.a026135_F (n : ℕ) (y : ℤ) : ℤ := (OMA.a026135_g n (y - 1) : ℤ) - (OMA.a026135_g n (y + 1 + 2) : ℤ)

theorem OMA.a026135_Fstep (n : ℕ) (y : ℤ) :
    OMA.a026135_F (n + 1) y = if n + 1 ≤ 1 then OMA.a026135_F n (y - 1) + OMA.a026135_F n (y + 1)
      else OMA.a026135_F n (y - 1) + OMA.a026135_F n y + OMA.a026135_F n (y + 1) := by
  unfold OMA.a026135_F
  rw [OMA.a026135_g, OMA.a026135_g]
  rw [show y - 1 - 1 = y - 1 - 1 by ring, show y - 1 + 1 + 2 = y + 1 + 2 - 1 by ring,
    show y + 1 - 1 = y - 1 + 1 by ring, show y + 1 + 1 + 2 = y + 1 + 2 + 1 by ring]
  split_ifs <;> push_cast <;> ring

theorem OMA.a026135_Fneg (n : ℕ) : OMA.a026135_F n (-1) = 0 := by
  unfold OMA.a026135_F
  have e : (-1 : ℤ) - 1 = -(-1 + 1 + 2) := by ring
  rw [e, OMA.a026135_gsym]
  ring

theorem OMA.a026135_Fzero (y : ℕ) : OMA.a026135_F 0 (y : ℤ) = if y = 1 then 1 else 0 := by
  unfold OMA.a026135_F
  rw [OMA.a026135_g, OMA.a026135_g, if_neg (show ¬ ((y : ℤ) + 1 + 2 = 0) by omega)]
  by_cases hy : y = 1
  · rw [if_pos hy, if_pos (show (y : ℤ) - 1 = 0 by omega)]; simp
  · rw [if_neg hy, if_neg (show ¬ ((y : ℤ) - 1 = 0) by omega)]; simp

def OMA.a026135_RN (j : ℕ) (x y : ℕ) : Prop :=
  (j ≤ 1 → |(y : ℤ) - (x : ℤ)| = 1) ∧ (1 < j → |(y : ℤ) - (x : ℤ)| ≤ 1)

def OMA.a026135_predN (j : ℕ) (y : ℕ) : Finset ℕ :=
  if j ≤ 1 then (if y = 0 then {1} else {y - 1, y + 1}) else (if y = 0 then {0, 1} else {y - 1, y, y + 1})

theorem OMA.a026135_hpredN (j x y : ℕ) : OMA.a026135_RN j x y ↔ x ∈ OMA.a026135_predN j y := by
  unfold OMA.a026135_RN OMA.a026135_predN
  by_cases h : j ≤ 1
  · rw [if_pos h]
    by_cases hy : y = 0
    · rw [if_pos hy]
      simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨h1, _⟩
        have h2 := h1 h
        rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h2 with h3 | h3 <;> omega
      · intro h2
        refine ⟨fun _ => ?_, fun h3 => by omega⟩
        rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
        omega
    · rw [if_neg hy]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, _⟩
        have h2 := h1 h
        rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h2 with h3 | h3 <;> omega
      · intro h2
        refine ⟨fun _ => ?_, fun h3 => by omega⟩
        rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
        omega
  · rw [if_neg h]
    by_cases hy : y = 0
    · rw [if_pos hy]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1⟩
        have h2 := abs_le.mp (h1 (by omega))
        omega
      · intro h2
        refine ⟨fun h3 => absurd h3 h, fun _ => ?_⟩
        rw [abs_le]
        omega
    · rw [if_neg hy]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1⟩
        have h2 := abs_le.mp (h1 (by omega))
        omega
      · intro h2
        refine ⟨fun h3 => absurd h3 h, fun _ => ?_⟩
        rw [abs_le]
        omega

def OMA.a026135_gN : ℕ → ℕ → ℕ
  | 0, y => if y = 1 then 1 else 0
  | j + 1, y => if j + 1 ≤ 1 then (if y = 0 then 0 else OMA.a026135_gN j (y - 1)) + OMA.a026135_gN j (y + 1)
      else (if y = 0 then 0 else OMA.a026135_gN j (y - 1)) + OMA.a026135_gN j y + OMA.a026135_gN j (y + 1)

theorem OMA.a026135_hgN (n y : ℕ) :
    OMA.a026135_gN (n + 1) y = ∑ x ∈ OMA.a026135_predN (n + 1) y, OMA.a026135_gN n x := by
  rw [OMA.a026135_gN]
  unfold OMA.a026135_predN
  by_cases h : n + 1 ≤ 1
  · rw [if_pos h, if_pos h]
    by_cases hy : y = 0
    · rw [if_pos hy, if_pos hy, Finset.sum_singleton]
      subst hy
      simp
    · rw [if_neg hy, if_neg hy, Finset.sum_pair (by omega)]
  · rw [if_neg h, if_neg h]
    by_cases hy : y = 0
    · rw [if_pos hy, if_pos hy, Finset.sum_pair (by omega)]
      subst hy
      simp
    · rw [if_neg hy, if_neg hy, Finset.sum_insert (by rw [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_pair (by omega)]
      ring

theorem OMA.a026135_refl : ∀ n y : ℕ, (OMA.a026135_gN n y : ℤ) = OMA.a026135_F n (y : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro y
    rw [OMA.a026135_gN, OMA.a026135_Fzero]
    split_ifs <;> simp
  | succ n ih =>
    intro y
    rw [OMA.a026135_gN, OMA.a026135_Fstep]
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · have e0 : ((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
      have e1 : ((0 : ℕ) : ℤ) + 1 = ((0 + 1 : ℕ) : ℤ) := by norm_num
      rw [e0, e1, OMA.a026135_Fneg, ← ih 0, ← ih (0 + 1)]
      split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
    · obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      have e0 : ((z + 1 : ℕ) : ℤ) - 1 = (z : ℤ) := by push_cast; ring
      have e1 : ((z + 1 : ℕ) : ℤ) + 1 = ((z + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e0, e1, ← ih z, ← ih (z + 1), ← ih (z + 1 + 1)]
      simp only [show ¬ (z + 1 = 0) by omega, if_false, Nat.add_sub_cancel]
      split_ifs <;> first | (exfalso; omega) | (push_cast; ring)


theorem OMA.a026135_bound (n : ℕ) (s : Fin (n + 1) → ℕ) (hs : s ∈ walks n) :
    ∀ k : ℕ, ∀ hk : k < n + 1, s ⟨k, hk⟩ ≤ 1 + k := by
  obtain ⟨h0, h1, h2⟩ := hs
  intro k
  induction k with
  | zero =>
    intro hk
    rw [h0 ⟨0, hk⟩ rfl]
  | succ k ih =>
    intro hk
    have h3 := ih (by omega)
    by_cases hj : k + 1 ≤ 1
    · have h4 := h1 ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl hj
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h4 with h5 | h5 <;> omega
    · have h4 := abs_le.mp (h2 ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl (by simp only []; omega))
      omega

noncomputable def OMA.a026135_freeEquiv (n : ℕ) :
    (walks n) ≃ (Σ y : Fin (n + 1 + 1), OMA.a026135_WalkSet OMA.a026135_RN 1 n y.val) where
  toFun s := ⟨⟨s.1 (Fin.last n), by
      have h := OMA.a026135_bound n s.1 s.2 n (by omega)
      have e : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [e] at h
      omega⟩,
    ⟨s.1, by
      obtain ⟨h0, h1, h2⟩ := s.2
      refine ⟨h0 0 rfl, rfl, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
      · exact h1 i.castSucc i.succ (by simp) (by simpa using hi)
      · exact h2 i.castSucc i.succ (by simp) (by simpa using hi)⟩⟩
  invFun p := ⟨p.2.1, by
      obtain ⟨h0, _, hR⟩ := p.2.2
      refine ⟨fun i hi => ?_, fun i j hij hj => ?_, fun i j hij hj => ?_⟩
      · have e : i = 0 := Fin.ext hi
        rw [e]; exact h0
      · have hi : i.val < n := by have := j.isLt; omega
        have e1 : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
        have e2 : j = (⟨i.val, hi⟩ : Fin n).succ := Fin.ext (by simp [hij])
        rw [e1, e2]
        exact (hR ⟨i.val, hi⟩).1 (by simp only []; omega)
      · have hi : i.val < n := by have := j.isLt; omega
        have e1 : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
        have e2 : j = (⟨i.val, hi⟩ : Fin n).succ := Fin.ext (by simp [hij])
        rw [e1, e2]
        exact (hR ⟨i.val, hi⟩).2 (by simp only []; omega)⟩
  left_inv s := rfl
  right_inv p := by
    obtain ⟨⟨y, hy⟩, ⟨s, hs⟩⟩ := p
    have h1 : s (Fin.last n) = y := hs.2.1
    subst h1
    rfl

theorem OMA.a026135_acount (n : ℕ) : a n = ∑ y ∈ Finset.range (n + 1 + 1), (OMA.a026135_gN n y : ℤ) := by
  unfold a
  have hW := OMA.a026135_walk_count OMA.a026135_RN OMA.a026135_predN OMA.a026135_hpredN 1 OMA.a026135_gN (fun y => by rw [OMA.a026135_gN])
    OMA.a026135_hgN n
  have hfin : ∀ y : Fin (n + 1 + 1), Finite (OMA.a026135_WalkSet OMA.a026135_RN 1 n y.val) := fun y => (hW y.val).1
  rw [← Nat.card_coe_set_eq, Nat.card_congr (OMA.a026135_freeEquiv n), Nat.card_sigma]
  rw [Finset.sum_congr rfl (fun y _ => (hW y.val).2)]
  rw [Fin.sum_univ_eq_sum_range (fun y => OMA.a026135_gN n y) (n + 1 + 1)]
  push_cast
  rfl

theorem OMA.a026135_gzU (n : ℕ) (y : ℤ) (hy : (n : ℤ) < y) : OMA.a026135_g n y = 0 := by
  rw [← OMA.a026135_gsym]
  exact OMA.a026135_gz n (-y) (by omega)

/-- Reflection and telescoping: only a fixed window of end points of the unrestricted walk remains. -/
theorem OMA.a026135_asum (n : ℕ) : a n = ∑ y ∈ Finset.range 4, (OMA.a026135_g n ((y : ℤ) - 1) : ℤ) := by
  rw [OMA.a026135_acount]
  have h1 : ∑ y ∈ Finset.range (n + 1 + 1), (OMA.a026135_gN n y : ℤ) =
      ∑ y ∈ Finset.range (n + 1 + 1), (OMA.a026135_g n ((y : ℤ) - 1) : ℤ)
        - ∑ y ∈ Finset.range (n + 1 + 1), (OMA.a026135_g n ((y : ℤ) + 1 + 2) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [OMA.a026135_refl]
    rfl
  have h2 := Finset.sum_range_add (fun y : ℕ => (OMA.a026135_g n ((y : ℤ) - 1) : ℤ)) (n + 1 + 1) 4
  have h3 := Finset.sum_range_add (fun y : ℕ => (OMA.a026135_g n ((y : ℤ) - 1) : ℤ)) 4 (n + 1 + 1)
  rw [show 4 + (n + 1 + 1) = n + 1 + 1 + 4 by ring] at h3
  have h4 : ∑ x ∈ Finset.range 4, (OMA.a026135_g n (((n + 1 + 1 + x : ℕ) : ℤ) - 1) : ℤ) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [OMA.a026135_gzU n _ (by push_cast; omega)]
    rfl
  have h5 : ∑ x ∈ Finset.range (n + 1 + 1), (OMA.a026135_g n (((4 + x : ℕ) : ℤ) - 1) : ℤ)
      = ∑ y ∈ Finset.range (n + 1 + 1), (OMA.a026135_g n ((y : ℤ) + 1 + 2) : ℤ) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [show (((4 + x : ℕ) : ℤ) - 1) = (x : ℤ) + 1 + 2 by push_cast; ring]
  beta_reduce at h2 h3
  rw [h1]
  linarith

namespace OMA

private noncomputable def P : ℤ[X] := 1 + X + X^2
private noncomputable def F : ℤ[X] := (1+X)^2 * (1+X^2)^2

-- Symmetrize the four adjacent coefficients in the reflection formula.
private lemma middle (m : ℕ) : (F * P^(m+1)).coeff (m+4) = 2*a (m+2) := by
  let Q : ℤ[X] := (1+X^2)^1 * P^(m+1)
  have cq (k : ℕ) : Q.coeff k = a026135_g (m+2) ((k : ℤ) - (m+2)) := by
    simpa [Q, P, add_assoc] using (a026135_G (m+1) k).symm
  have eq : F * P^(m+1) =
      Q + C 2*(X*Q) + C 2*(X^2*Q) + C 2*(X^3*Q) + X^4*Q := by
    simp only [F, Q, map_ofNat]
    ring
  rw [eq, a026135_asum]
  simp only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul, cq,
    Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring_nf
  rw [a026135_gsym _ 2, a026135_gsym _ 1]
  ring

-- The middle coefficient of X H' - d H vanishes at degree d.
-- Here H = (X⁴ - 1) F P^(m+2) and d = m+7.
private lemma certificate (m : ℕ) :
    C ((m : ℤ)+7)*(F*P^(m+4)) + C (-3*(m : ℤ)-18)*(X*(F*P^(m+3))) +
    C (-(m : ℤ)-7)*(X^2*(F*P^(m+2))) + C (3*(m : ℤ)+6)*(X^3*(F*P^(m+1))) =
      X * derivative ((X^4-1)*F*P^(m+2)) - C ((m : ℤ)+7)*((X^4-1)*F*P^(m+2)) := by
  rw [derivative_mul, derivative_pow]
  simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, map_add, map_sub, map_neg,
    map_mul, map_ofNat, pow_succ P (m+3),
    pow_succ P (m+2), pow_succ P (m+1)]
  simp [F, P, derivative_pow]
  ring

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_oeis_a026135.main := by
  intro n hn
  by_cases hn' : 5 ≤ n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn'
    have h := congrArg (fun p : ℤ[X] => p.coeff (m+7)) (certificate m)
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul,
      coeff_derivative] at h
    rw [middle (m+3), middle (m+2), middle (m+1), middle m] at h
    simp only [Nat.reduceSubDiff]
    push_cast at h ⊢
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination h
  · interval_cases n <;> norm_num [a026135_asum, a026135_g, Finset.sum_range_succ]
