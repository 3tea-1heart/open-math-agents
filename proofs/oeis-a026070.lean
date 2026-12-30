import OMAStatements.S_oeis_a026070
import Mathlib

-- Credit: @hermitokatt (Lean proof with Claude Code)

/-!
Proof of R. J. Mathar's recurrence for A026070 (integer walks from 0 to 3, first two steps ±1).

1. Splitting an integer walk at its last step gives the recursions
   `xz (L+1) y = xz L (y-1) + xz L (y+1)` (a `±1` step) and
   `xz (L+1) y = xz L (y-1) + xz L y + xz L (y+1)` (a step in {-1, 0, 1}).
2. Hence, after the first 2 step(s) `±1`, the count is a binomially weighted sum of trinomial
   coefficients `T L d` (with `T (L+1) d = T L (d-1) + T L d + T L (d+1)`).
3. Expanding only the last five steps, symmetry and the row relations
   at displacements 1, 3, 5, 7 and 9 suffice. Their weights are constants.
-/

namespace OMA.A026070Proof

open OMA.S_oeis_a026070

/-- Integer walks on `N` positions from `h` to `y`: steps with index `≤ k` are `±1`, later steps
are in `{-1, 0, 1}`. -/
def Y (k N : ℕ) (h y : ℤ) : Set (Fin N → ℤ) :=
  {s | (∀ i : Fin N, i.val = 0 → s i = h) ∧
       (∀ i : Fin N, i.val = N - 1 → s i = y) ∧
       (∀ i j : Fin N, j.val = i.val + 1 → j.val ≤ k → |s j - s i| = 1) ∧
       (∀ i j : Fin N, j.val = i.val + 1 → k < j.val → |s j - s i| ≤ 1)}

/-- Extend a walk on `L+1` positions by a last value `y`. -/
def ext (L : ℕ) (y : ℤ) (t : Fin (L + 1) → ℤ) : Fin (L + 2) → ℤ :=
  fun i => if h : i.val < L + 1 then t ⟨i.val, h⟩ else y

theorem ext_inj (L : ℕ) (y : ℤ) : Function.Injective (ext L y) := by
  intro t t' h
  funext i
  have := congrFun h ⟨i.val, by omega⟩
  simpa [ext, i.isLt] using this

theorem stepY (k N : ℕ) (h y : ℤ) (s : Fin N → ℤ) (hs : s ∈ Y k N h y) :
    ∀ v (hv : v < N), h - v ≤ s ⟨v, hv⟩ ∧ s ⟨v, hv⟩ ≤ h + v := by
  intro v
  induction v with
  | zero => intro hv; have := hs.1 ⟨0, hv⟩ rfl; omega
  | succ v ih =>
    intro hv
    have e := ih (by omega)
    have d : |s ⟨v + 1, hv⟩ - s ⟨v, by omega⟩| ≤ 1 := by
      by_cases hk : v + 1 ≤ k
      · exact (hs.2.2.1 ⟨v, by omega⟩ ⟨v + 1, hv⟩ rfl hk).le
      · exact hs.2.2.2 ⟨v, by omega⟩ ⟨v + 1, hv⟩ rfl (show k < v + 1 by omega)
    rw [abs_le] at d
    omega

theorem Y_finite (k N : ℕ) (h y : ℤ) : (Y k N h y).Finite := by
  apply (Set.Finite.pi (t := fun _ : Fin N => Set.Icc (h - N) (h + N))
    (fun _ => Set.finite_Icc _ _)).subset
  intro s hs
  simp only [Set.mem_univ_pi, Set.mem_Icc]
  intro i
  have := stepY k N h y s hs i.val i.isLt
  simp only [Fin.eta] at this
  have hi := i.isLt
  omega

theorem Y_one (k : ℕ) (h y : ℤ) : (Y k 1 h y).ncard = if y = h then 1 else 0 := by
  split_ifs with hy
  · have : Y k 1 h y = {fun _ => h} := by
      ext s
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hs; funext i; exact hs.1 i (by have := i.isLt; omega)
      · rintro rfl
        exact ⟨fun _ _ => rfl, fun _ _ => hy.symm,
          fun i j hij _ => absurd hij (by have := j.isLt; omega),
          fun i j hij _ => absurd hij (by have := j.isLt; omega)⟩
    rw [this, Set.ncard_singleton]
  · have : Y k 1 h y = ∅ := by
      ext s
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hs
      exact hy ((hs.2.1 0 (by simp)).symm.trans (hs.1 0 rfl))
    rw [this, Set.ncard_empty]

theorem mem_Y_succ (k L : ℕ) (h y : ℤ) (s : Fin (L + 2) → ℤ) :
    s ∈ Y k (L + 2) h y ↔ ∃ z t, t ∈ Y k (L + 1) h z ∧
      (L + 1 ≤ k → |y - z| = 1) ∧ (k < L + 1 → |y - z| ≤ 1) ∧ ext L y t = s := by
  constructor
  · rintro ⟨h0, hN, h1, h2⟩
    refine ⟨s ⟨L, by omega⟩, fun i => s ⟨i.val, by omega⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i hi; exact h0 _ hi
    · intro i hi; exact congrArg s (Fin.ext (by simp at hi ⊢; omega))
    · intro i j hij hj; exact h1 _ _ hij hj
    · intro i j hij hj; exact h2 _ _ hij hj
    · intro hk
      have e := h1 ⟨L, by omega⟩ ⟨L + 1, by omega⟩ rfl hk
      rwa [hN ⟨L + 1, by omega⟩ (by simp)] at e
    · intro hk
      have e := h2 ⟨L, by omega⟩ ⟨L + 1, by omega⟩ rfl hk
      rwa [hN ⟨L + 1, by omega⟩ (by simp)] at e
    · funext i
      by_cases hi : i.val < L + 1
      · simp [ext, hi]
      · simp only [ext, hi, dite_false]
        exact (hN i (by omega)).symm
  · rintro ⟨z, t, ⟨h0, hN, h1, h2⟩, hz1, hz2, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [ext, show i.val < L + 1 by omega, dite_true]
      exact h0 _ hi
    · intro i hi
      simp only [ext, show ¬ i.val < L + 1 by omega, dite_false]
    · intro i j hij hj
      by_cases hjl : j.val < L + 1
      · simp only [ext, hjl, show i.val < L + 1 by omega, dite_true]
        exact h1 ⟨i.val, by omega⟩ ⟨j.val, hjl⟩ hij hj
      · simp only [ext, hjl, show i.val < L + 1 by omega, dite_true, dite_false]
        rw [hN ⟨i.val, by omega⟩ (by simp; omega)]
        exact hz1 (by omega)
    · intro i j hij hj
      by_cases hjl : j.val < L + 1
      · simp only [ext, hjl, show i.val < L + 1 by omega, dite_true]
        exact h2 ⟨i.val, by omega⟩ ⟨j.val, hjl⟩ hij hj
      · simp only [ext, hjl, show i.val < L + 1 by omega, dite_true, dite_false]
        rw [hN ⟨i.val, by omega⟩ (by simp; omega)]
        exact hz2 (by omega)

theorem Y_M (k L : ℕ) (hk : k < L + 1) (h y : ℤ) :
    Y k (L + 2) h y = ext L y '' Y k (L + 1) h (y - 1) ∪ ext L y '' Y k (L + 1) h y ∪
      ext L y '' Y k (L + 1) h (y + 1) := by
  ext s
  rw [mem_Y_succ]
  constructor
  · rintro ⟨z, t, ht, -, hz, rfl⟩
    have : z = y - 1 ∨ z = y ∨ z = y + 1 := by
      have := hz hk; rw [abs_le] at this; omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨t, ht, rfl⟩)
    · exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
    · exact Or.inr ⟨t, ht, rfl⟩
  · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact ⟨y - 1, t, ht, fun h' => absurd h' (by omega), fun _ => by rw [abs_le]; omega, rfl⟩
    · exact ⟨y, t, ht, fun h' => absurd h' (by omega), fun _ => by rw [abs_le]; omega, rfl⟩
    · exact ⟨y + 1, t, ht, fun h' => absurd h' (by omega), fun _ => by rw [abs_le]; omega, rfl⟩

theorem Y_P (k L : ℕ) (hk : L + 1 ≤ k) (h y : ℤ) :
    Y k (L + 2) h y = ext L y '' Y k (L + 1) h (y - 1) ∪ ext L y '' Y k (L + 1) h (y + 1) := by
  ext s
  rw [mem_Y_succ]
  constructor
  · rintro ⟨z, t, ht, hz, -, rfl⟩
    have : z = y - 1 ∨ z = y + 1 := by
      have := hz hk; rw [abs_eq zero_le_one] at this; omega
    rcases this with rfl | rfl
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr ⟨t, ht, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨y - 1, t, ht, fun _ => by rw [abs_eq zero_le_one]; omega,
        fun h' => absurd h' (by omega), rfl⟩
    · exact ⟨y + 1, t, ht, fun _ => by rw [abs_eq zero_le_one]; omega,
        fun h' => absurd h' (by omega), rfl⟩

theorem disjY (k L : ℕ) (h y z w : ℤ) (hzw : z ≠ w) :
    Disjoint (ext L y '' Y k (L + 1) h z) (ext L y '' Y k (L + 1) h w) := by
  rw [Set.disjoint_left]
  rintro s ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
  have e1 := congrFun e ⟨L, by omega⟩
  simp only [ext, show L < L + 1 by omega, dite_true] at e1
  rw [ht.2.1 ⟨L, by omega⟩ (by simp), ht'.2.1 ⟨L, by omega⟩ (by simp)] at e1
  exact hzw e1.symm

/-- `xz k L h y`: the number of integer walks of length `L` from `h` to `y`. -/
noncomputable def xz (k L : ℕ) (h y : ℤ) : ℕ := (Y k (L + 1) h y).ncard

theorem zlen0 (k : ℕ) (h y : ℤ) : xz k 0 h y = if y = h then 1 else 0 := Y_one k h y

theorem zM (k L : ℕ) (hk : k < L + 1) (h y : ℤ) :
    xz k (L + 1) h y = xz k L h (y - 1) + xz k L h y + xz k L h (y + 1) := by
  unfold xz
  have fA := (Y_finite k (L + 1) h (y - 1)).image (ext L y)
  have fB := (Y_finite k (L + 1) h y).image (ext L y)
  have fC := (Y_finite k (L + 1) h (y + 1)).image (ext L y)
  have dAB := disjY k L h y (y - 1) y (by omega)
  have dAC := disjY k L h y (y - 1) (y + 1) (by omega)
  have dBC := disjY k L h y y (y + 1) (by omega)
  rw [Y_M k L hk h y,
    Set.ncard_union_eq (Set.disjoint_union_left.2 ⟨dAC, dBC⟩) (fA.union fB) fC,
    Set.ncard_union_eq dAB fA fB, Set.ncard_image_of_injective _ (ext_inj _ _),
    Set.ncard_image_of_injective _ (ext_inj _ _), Set.ncard_image_of_injective _ (ext_inj _ _)]

theorem zP (k L : ℕ) (hk : L + 1 ≤ k) (h y : ℤ) :
    xz k (L + 1) h y = xz k L h (y - 1) + xz k L h (y + 1) := by
  unfold xz
  rw [Y_P k L hk h y, Set.ncard_union_eq (disjY k L h y (y - 1) (y + 1) (by omega))
    ((Y_finite _ _ _ _).image _) ((Y_finite _ _ _ _).image _),
    Set.ncard_image_of_injective _ (ext_inj _ _), Set.ncard_image_of_injective _ (ext_inj _ _)]

/-- Trinomial coefficients: `T L d` is the coefficient of `x^d` in `(x⁻¹ + 1 + x)^L`. -/
def T : ℕ → ℤ → ℤ
  | 0, d => if d = 0 then 1 else 0
  | L + 1, d => T L (d - 1) + T L d + T L (d + 1)

theorem T_zero (d : ℤ) : T 0 d = if d = 0 then 1 else 0 := rfl

theorem T_succ (L : ℕ) (d : ℤ) : T (L + 1) d = T L (d - 1) + T L d + T L (d + 1) := rfl

theorem T_succ' (L : ℕ) (d a b : ℤ) (ha : a = d - 1) (hb : b = d + 1) :
    T (L + 1) d = T L a + T L d + T L b := by
  subst ha hb; exact T_succ L d

theorem T_symm (L : ℕ) : ∀ d, T L (-d) = T L d := by
  induction L with
  | zero => intro d; simp [T_zero]
  | succ L ih =>
    intro d
    rw [T_succ, T_succ, show -d - 1 = -(d + 1) by ring, show -d + 1 = -(d - 1) by ring, ih, ih, ih]
    ring

theorem T_symm' (L : ℕ) (d e : ℤ) (h : e = -d) : T L e = T L d := by rw [h, T_symm]

/-- The row relation `(L+d+1) T(L,d+1) + d T(L,d) - (L-d+1) T(L,d-1) = 0`. -/
theorem T_rel (L : ℕ) : ∀ d : ℤ,
    ((L : ℤ) + d + 1) * T L (d + 1) + d * T L d - ((L : ℤ) - d + 1) * T L (d - 1) = 0 := by
  induction L with
  | zero =>
    intro d
    simp only [T_zero]
    split_ifs <;> omega
  | succ L ih =>
    intro d
    have h1 := ih (d + 1)
    have h0 := ih d
    have hm := ih (d - 1)
    rw [T_succ' L (d + 1) d (d + 2) (by ring) (by ring), T_succ' L d (d - 1) (d + 1) rfl rfl,
      T_succ' L (d - 1) (d - 2) d (by ring) (by ring)]
    rw [show d + 1 + 1 = d + 2 by ring, show d + 1 - 1 = d by ring] at h1
    rw [show d - 1 + 1 = d by ring, show d - 1 - 1 = d - 2 by ring] at hm
    push_cast
    linear_combination h1 + h0 + hm

theorem Zb1 (k : ℕ) (hk : 1 ≤ k) : ∀ (y a b : ℤ), a = y - 1 → b = y + 1 →
    (xz k 1 0 y : ℤ) = T 0 a + T 0 b := by
  intro y a b ha hb
  rw [zP k 0 (by omega) 0 y, Nat.cast_add, zlen0, zlen0, T_zero, T_zero]
  split_ifs <;> omega

theorem Zb2 (k : ℕ) (hk : 2 ≤ k) : ∀ (y a c b : ℤ), a = y - 2 → c = y → b = y + 2 →
    (xz k 2 0 y : ℤ) = T 0 a + 2 * T 0 c + T 0 b := by
  intro y a c b ha hc hb
  rw [zP k 1 (by omega) 0 y, Nat.cast_add, Zb1 k (by omega) (y - 1) a c (by omega) (by omega),
    Zb1 k (by omega) (y + 1) c b (by omega) (by omega)]
  ring

/-- After the first two steps `±1`, the walks grow like trinomial rows. -/
theorem ZK (L : ℕ) : ∀ (y a c b : ℤ), a = y - 2 → c = y → b = y + 2 →
    (xz 2 (L + 2) 0 y : ℤ) = T L a + 2 * T L c + T L b := by
  induction L with
  | zero => exact Zb2 2 le_rfl
  | succ L ih =>
    intro y a c b ha hc hb
    show (xz 2 (L + 2 + 1) 0 y : ℤ) = _
    rw [zM 2 (L + 2) (by omega) 0 y, Nat.cast_add, Nat.cast_add,
      ih (y - 1) (a - 1) (c - 1) (b - 1) (by omega) (by omega) (by omega), ih y a c b ha hc hb,
      ih (y + 1) (a + 1) (c + 1) (b + 1) (by omega) (by omega) (by omega),
      T_succ L a, T_succ L c, T_succ L b]
    ring

theorem walks_eq (n : ℕ) : walks n = Y 2 (n + 1) 0 3 := by
  ext s
  constructor
  · rintro ⟨h0, hN, h1, h2⟩
    exact ⟨h0, fun i hi => hN i (by omega), h1, h2⟩
  · rintro ⟨h0, hN, h1, h2⟩
    exact ⟨h0, fun i hi => hN i (by omega), h1, h2⟩

theorem a_closed (L : ℕ) : a (L + 2) = T L 1 + 2 * T L 3 + T L 5 := by
  unfold a
  rw [walks_eq]
  change ((xz 2 (L + 2) 0 3 : ℕ) : ℤ) = _
  exact ZK L 3 1 3 5 (by norm_num) (by norm_num) (by norm_num)

end OMA.A026070Proof

open OMA.S_oeis_a026070 OMA.A026070Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a026070.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 7 ≤ n by omega)
  simp only [Nat.reduceSubDiff]
  rw [a_closed (m+5), a_closed (m+4), a_closed (m+3), a_closed (m+2), a_closed (m+1), a_closed m]
  have r1 := T_rel m 1
  have r3 := T_rel m 3
  have r5 := T_rel m 5
  have r7 := T_rel m 7
  have r9 := T_rel m 9
  norm_num [T_succ, T_symm] at r1 r3 r5 r7 r9 ⊢
  linear_combination 2*r1 + r3 - r5 + r7 + r9
