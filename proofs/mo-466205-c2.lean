import OMAStatements.S_mo_466205_c2
import Mathlib
namespace OMA.P_mo_466205_c2
noncomputable def D (a b c d : ℝ) : ℝ := if a = c then |b - d| else b + |a - c| + d

lemma D_tri {a b c d e f : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hf : 0 ≤ f) :
    D a b e f ≤ D a b c d + D c d e f := by
  unfold D
  have h1 := abs_sub_le a c e
  have h2 := abs_sub_le b d f
  have h3 := abs_nonneg (a - c)
  have h4 := abs_nonneg (c - e)
  have h5 := abs_le.1 (le_refl |b - d|)
  have h6 := abs_le.1 (le_refl |d - f|)
  have h7 : |b - f| ≤ b + f := abs_le.2 ⟨by linarith, by linarith⟩
  split_ifs <;> subst_vars <;> first | linarith | (exfalso; tauto)

lemma D_comm (a b c d : ℝ) : D a b c d = D c d a b := by
  unfold D
  rw [abs_sub_comm b d, abs_sub_comm a c]
  by_cases h : a = c
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

lemma D_zero {a b c d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (h : D a b c d = 0) : a = c ∧ b = d := by
  unfold D at h
  split_ifs at h with h1
  · exact ⟨h1, by linarith [abs_eq_zero.1 h]⟩
  · have := abs_pos.2 (sub_ne_zero.2 h1); linarith

lemma abs_uniq {b d w w' : ℝ} (h1 : |b - w| = |b - w'|) (h2 : |w - d| = |w' - d|)
    (h3 : |b - w| + |w - d| = |b - d|) : w = w' := by
  rcases abs_eq_abs.1 h1 with h | h
  · linarith
  rcases abs_eq_abs.1 h2 with h' | h'
  · linarith
  have e : b = d := by linarith
  subst e
  simp only [sub_self, abs_zero] at h3
  have := abs_nonneg (b - w)
  have := abs_nonneg (w - b)
  have h4 : |b - w| = 0 := by linarith
  have h5 := abs_eq_zero.1 h4
  rw [h1] at h4
  have h6 := abs_eq_zero.1 h4
  linarith

lemma D_uniq {a b c d z w z' w' : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hw : 0 ≤ w) (hw' : 0 ≤ w')
    (h1 : D a b z w = D a b z' w') (h2 : D z w c d = D z' w' c d)
    (h3 : D a b z w + D z w c d = D a b c d) : z = z' ∧ w = w' := by
  have h3' : D a b z' w' + D z' w' c d = D a b c d := by rw [← h1, ← h2]; exact h3
  have low : ∀ {p q r s : ℝ}, p ≠ r → D p q r s = q + |p - r| + s := fun h => by
    unfold D; rw [if_neg h]
  have same : ∀ {p q s : ℝ}, D p q p s = |q - s| := by intros; unfold D; rw [if_pos rfl]
  have up : ∀ {q s : ℝ}, 0 ≤ q → 0 ≤ s → |q - s| ≤ q + s := fun h h' =>
    abs_le.2 ⟨by linarith, by linarith⟩
  -- a point off both verticals lies on the base
  have off : ∀ {z w : ℝ}, 0 ≤ w → a ≠ z → z ≠ c → D a b z w + D z w c d = D a b c d →
      a ≠ c ∧ w = 0 ∧ |a - z| + |z - c| = |a - c| := by
    intro z w hw h h' e
    rw [low h, low h'] at e
    have p1 := abs_pos.2 (sub_ne_zero.2 h)
    have p2 := abs_pos.2 (sub_ne_zero.2 h')
    by_cases hac : a = c
    · subst hac; rw [same] at e; linarith [up hb hd]
    · rw [low hac] at e
      have := abs_sub_le a z c
      exact ⟨hac, by linarith, by linarith⟩
  by_cases hz : z = z'
  · subst hz
    refine ⟨rfl, ?_⟩
    by_cases h : a = z
    · by_cases h' : z = c
      · subst h; subst h'
        rw [same, same] at h1 h2
        rw [same, same, same] at h3
        exact abs_uniq h1 h2 h3
      · rw [low h', low h'] at h2; linarith
    · rw [low h, low h] at h1; linarith
  · exfalso
    by_cases ha : a = z
    · subst ha
      have ha' : a ≠ z' := hz
      have p1 := abs_pos.2 (sub_ne_zero.2 ha')
      by_cases hc' : z' = c
      · subst hc'
        rw [same, low ha'] at h1
        rw [low ha', same] at h2
        linarith [up hb hw, up hw' hd]
      · obtain ⟨hac, w0, e⟩ := off hw' ha' hc' h3'
        rw [same, low ha'] at h1
        rw [low hac, low hc'] at h2
        linarith [up hb hw]
    · by_cases ha' : a = z'
      · subst ha'
        have p1 := abs_pos.2 (sub_ne_zero.2 ha)
        rw [same, low ha] at h1
        by_cases hc : z = c
        · subst hc
          rw [same, low ha] at h2
          linarith [up hb hw', up hw hd]
        · obtain ⟨hac, w0, e⟩ := off hw ha hc h3
          rw [low hac, low hc] at h2
          linarith [up hb hw']
      · by_cases hc : z = c
        · subst hc
          have p1 := abs_pos.2 (sub_ne_zero.2 (Ne.symm hz))
          obtain ⟨-, w0, e⟩ := off hw' ha' (Ne.symm hz) h3'
          rw [low ha, low ha'] at h1
          linarith
        · by_cases hc' : z' = c
          · subst hc'
            have p1 := abs_pos.2 (sub_ne_zero.2 hz)
            obtain ⟨-, w0, e⟩ := off hw ha hc h3
            rw [low ha, low ha'] at h1
            linarith
          · obtain ⟨hac, w0, e⟩ := off hw ha hc h3
            obtain ⟨-, w0', e'⟩ := off hw' ha' hc' h3'
            rw [low ha, low ha'] at h1
            rw [low hc, low hc'] at h2
            rw [w0, w0'] at h1 h2
            have q1 : |a - z| = |a - z'| := by linarith
            have q2 : |z - c| = |z' - c| := by linarith
            exact hz (abs_uniq q1 q2 e)

/-- explicit path -/
noncomputable def P (a b c d t : ℝ) : ℝ × ℝ :=
  if a = c then (a, if b ≤ d then b + t else b - t)
  else if t ≤ b then (a, b - t)
  else if t ≤ b + |a - c| then (if a ≤ c then a + (t - b) else a - (t - b), 0)
  else (c, t - b - |a - c|)

lemma P_iso {a b c d s t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ D a b c d) :
    D (P a b c d s).1 (P a b c d s).2 (P a b c d t).1 (P a b c d t).2 = t - s := by
  have e : |s - t| = t - s := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b ≤ d
    · simp only [P, D, if_true, if_pos hbd]
      rw [← e]; congr 1; ring
    · simp only [P, D, if_true, if_neg hbd]
      rw [← e, abs_sub_comm]; congr 1; ring
  · have hpos := abs_pos.2 (sub_ne_zero.2 hac)
    simp only [D, if_neg hac] at ht
    by_cases s1 : s ≤ b
    · by_cases t1 : t ≤ b
      · simp only [P, D, if_neg hac, if_pos s1, if_pos t1, if_true]
        rw [← e, abs_sub_comm]; congr 1; ring
      · by_cases t2 : t ≤ b + |a - c|
        · by_cases h : a ≤ c
          · simp only [P, D, if_neg hac, if_pos s1, if_neg t1, if_pos t2, if_pos h]
            rw [if_neg (by intro q; apply t1; linarith), abs_of_nonpos (by linarith)]; ring
          · simp only [P, D, if_neg hac, if_pos s1, if_neg t1, if_pos t2, if_neg h]
            rw [if_neg (by intro q; apply t1; linarith), abs_of_nonneg (by linarith)]; ring
        · simp only [P, D, if_neg hac, if_pos s1, if_neg t1, if_neg t2]; ring
    · have t1 : ¬ t ≤ b := by intro q; apply s1; linarith
      by_cases s2 : s ≤ b + |a - c|
      · by_cases t2 : t ≤ b + |a - c|
        · by_cases h : a ≤ c
          · simp only [P, D, if_neg hac, if_neg s1, if_neg t1, if_pos s2, if_pos t2, if_pos h]
            split_ifs with q
            · simp; linarith
            · rw [abs_of_nonpos (by linarith)]; ring
          · simp only [P, D, if_neg hac, if_neg s1, if_neg t1, if_pos s2, if_pos t2, if_neg h]
            split_ifs with q
            · simp; linarith
            · rw [abs_of_nonneg (by linarith)]; ring
        · by_cases h : a ≤ c
          · simp only [P, D, if_neg hac, if_neg s1, if_neg t1, if_pos s2, if_neg t2, if_pos h]
            rw [abs_of_nonpos (by linarith : a - c ≤ 0)] at *
            split_ifs with q
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_nonpos (by linarith)]; ring
          · simp only [P, D, if_neg hac, if_neg s1, if_neg t1, if_pos s2, if_neg t2, if_neg h]
            rw [abs_of_nonneg (by linarith : 0 ≤ a - c)] at *
            split_ifs with q
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith)]; ring
      · have t2 : ¬ t ≤ b + |a - c| := by intro q; apply s2; linarith
        simp only [P, D, if_neg hac, if_neg s1, if_neg t1, if_neg s2, if_neg t2, if_true]
        rw [← e]; congr 1; ring

lemma P_zero {a b c d : ℝ} (hb : 0 ≤ b) : P a b c d 0 = (a, b) := by
  unfold P; simp [hb]

lemma P_end {a b c d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) : P a b c d (D a b c d) = (c, d) := by
  by_cases hac : a = c
  · subst hac
    simp only [P, D, if_true]
    split_ifs with h
    · rw [abs_of_nonpos (by linarith)]; simp
    · rw [abs_of_nonneg (by linarith)]; simp
  · have hpos := abs_pos.2 (sub_ne_zero.2 hac)
    simp only [P, D, if_neg hac]
    rw [if_neg (by linarith)]
    split_ifs with h h'
    · have : d = 0 := by linarith
      rw [abs_of_nonpos (by linarith)]; subst this; simp
    · have : d = 0 := by linarith
      rw [abs_of_nonneg (by linarith)]; subst this; simp
    · have e : b + |a - c| + d - b - |a - c| = d := by ring
      rw [e]

/-- the height of every point of the path is at most that of an endpoint on the same vertical -/
lemma P_mem {a b c d t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (h0 : 0 ≤ t) (ht : t ≤ D a b c d) :
    0 ≤ (P a b c d t).2 ∧ ((P a b c d t).2 = 0 ∨ ((P a b c d t).1 = a ∧ (P a b c d t).2 ≤ b) ∨
      ((P a b c d t).1 = c ∧ (P a b c d t).2 ≤ d)) := by
  by_cases hac : a = c
  · subst hac
    simp only [D, if_true] at ht
    by_cases h : b ≤ d
    · rw [abs_of_nonpos (by linarith)] at ht
      have e : P a b a d t = (a, b + t) := by simp [P, h]
      rw [e]
      exact ⟨show 0 ≤ b + t by linarith, Or.inr (Or.inr ⟨rfl, show b + t ≤ d by linarith⟩)⟩
    · rw [abs_of_nonneg (by linarith)] at ht
      have e : P a b a d t = (a, b - t) := by simp only [P, if_true, if_neg h]
      rw [e]
      exact ⟨show 0 ≤ b - t by linarith, Or.inr (Or.inl ⟨rfl, show b - t ≤ b by linarith⟩)⟩
  · simp only [D, if_neg hac] at ht
    by_cases t1 : t ≤ b
    · have e : P a b c d t = (a, b - t) := by simp only [P, if_neg hac, if_pos t1]
      rw [e]
      exact ⟨show 0 ≤ b - t by linarith, Or.inr (Or.inl ⟨rfl, show b - t ≤ b by linarith⟩)⟩
    · by_cases t2 : t ≤ b + |a - c|
      · have e : (P a b c d t).2 = 0 := by simp only [P, if_neg hac, if_neg t1, if_pos t2]
        exact ⟨e.ge, Or.inl e⟩
      · have e : P a b c d t = (c, t - b - |a - c|) := by
          simp only [P, if_neg hac, if_neg t1, if_neg t2]
        rw [e]
        exact ⟨show 0 ≤ t - b - |a - c| by linarith,
          Or.inr (Or.inr ⟨rfl, show t - b - |a - c| ≤ d by linarith⟩)⟩

/-- the comb: teeth of height `k/n` at `n + k/n²` -/
def X (x y : ℝ) : Prop :=
  y = 0 ∨ ∃ n k : ℕ, 2 ≤ n ∧ k ≤ n ∧ x = n + k / (n : ℝ) ^ 2 ∧ 0 ≤ y ∧ y ≤ k / n

lemma X_nonneg {x y : ℝ} (h : X x y) : 0 ≤ y := by
  rcases h with h | ⟨n, k, -, -, -, h, -⟩
  · exact h.ge
  · exact h

lemma X_down {x y y' : ℝ} (h : X x y) (h0 : 0 ≤ y') (h1 : y' ≤ y) : X x y' := by
  rcases h with h | ⟨n, k, h2, hk, hx, h, h'⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨n, k, h2, hk, hx, h0, h1.trans h'⟩

lemma X_top {n k : ℕ} {y : ℝ} (hn : 2 ≤ n) (hk : k ≤ n) (h : X (n + k / (n : ℝ) ^ 2) y) :
    y ≤ k / n := by
  rcases h with h | ⟨m, j, hm, hj, hx, h, h'⟩
  · rw [h]; positivity
  · have key : ∀ m j : ℕ, 2 ≤ m → j ≤ m → 0 ≤ (j : ℝ) / (m : ℝ) ^ 2 ∧ (j : ℝ) / (m : ℝ) ^ 2 < 1 := by
      intro m j hm hj
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have : (j : ℝ) ≤ m := by exact_mod_cast hj
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one (by positivity)]; nlinarith
    obtain ⟨a1, a2⟩ := key n k hn hk
    obtain ⟨b1, b2⟩ := key m j hm hj
    have e : n = m := by
      have h1 : (n : ℝ) < m + 1 := by linarith
      have h2 : (m : ℝ) < n + 1 := by linarith
      have h1' : n < m + 1 := by exact_mod_cast h1
      have h2' : m < n + 1 := by exact_mod_cast h2
      omega
    subst e
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have : (k : ℝ) = j := by
      have := add_left_cancel hx
      field_simp at this
      exact this
    rw [this]; exact h'

structure M : Type where
  x : ℝ
  y : ℝ
  mem : X x y

lemma M_ext {p q : M} (h1 : p.x = q.x) (h2 : p.y = q.y) : p = q := by
  cases p; cases q; simp at h1 h2; subst h1; subst h2; rfl

noncomputable instance : MetricSpace M where
  dist p q := D p.x p.y q.x q.y
  dist_self p := by simp [D]
  dist_comm p q := D_comm _ _ _ _
  dist_triangle p q r := D_tri (X_nonneg p.mem) (X_nonneg q.mem) (X_nonneg r.mem)
  eq_of_dist_eq_zero {p q} h := by
    obtain ⟨h1, h2⟩ := D_zero (X_nonneg p.mem) (X_nonneg q.mem) h
    exact M_ext h1 h2

lemma dist_def (p q : M) : dist p q = D p.x p.y q.x q.y := rfl

noncomputable def base (t : ℝ) : M := ⟨t, 0, Or.inl rfl⟩

lemma base_iso : Isometry base := by
  refine Isometry.of_dist_eq fun s t => ?_
  rw [dist_def, Real.dist_eq]
  show D s 0 t 0 = |s - t|
  unfold D
  by_cases h : s = t
  · rw [if_pos h, h]; simp
  · rw [if_neg h]; ring

noncomputable def tooth (n k : ℕ) (t : Set.Icc (0 : ℝ) (k / n)) (h : 2 ≤ n ∧ k ≤ n) : M :=
  ⟨n + k / (n : ℝ) ^ 2, t.1, Or.inr ⟨n, k, h.1, h.2, rfl, t.2.1, t.2.2⟩⟩

lemma tooth_iso (n k : ℕ) (h : 2 ≤ n ∧ k ≤ n) : Isometry (fun t => tooth n k t h) := by
  refine Isometry.of_dist_eq fun s t => ?_
  rw [dist_def, Subtype.dist_eq, Real.dist_eq]
  simp [tooth, D]

def T (n k : ℕ) : Set M := {p | ∃ (h : 2 ≤ n ∧ k ≤ n) (t : _), tooth n k t h = p}

lemma T_compact (n k : ℕ) : IsCompact (T n k) := by
  by_cases h : 2 ≤ n ∧ k ≤ n
  · have : T n k = Set.range (fun t => tooth n k t h) := by
      ext p; simp [T, h]
    rw [this]
    exact isCompact_range (tooth_iso n k h).continuous
  · have : T n k = ∅ := by
      ext p; simp only [T, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h', -⟩; exact h h'
    rw [this]; exact isCompact_empty

lemma abs_x_le (p q : M) : |p.x - q.x| ≤ dist p q := by
  have := X_nonneg p.mem
  have := X_nonneg q.mem
  rw [dist_def]; unfold D
  split_ifs with h
  · rw [h]; simp
  · linarith

instance : ProperSpace M := by
  refine ⟨fun c r => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (c.x + r)
  have hc : IsCompact (base '' Set.Icc (c.x - r) (c.x + r) ∪
      ⋃ n ∈ Finset.range N, ⋃ k ∈ Finset.range (n + 1), T n k) := by
    refine (isCompact_Icc.image base_iso.continuous).union ?_
    refine (Finset.range N).isCompact_biUnion fun n _ => ?_
    exact (Finset.range (n + 1)).isCompact_biUnion fun k _ => T_compact n k
  refine hc.of_isClosed_subset Metric.isClosed_closedBall ?_
  intro p hp
  have h1 := abs_le.1 ((abs_x_le p c).trans (Metric.mem_closedBall.1 hp))
  obtain ⟨x, y, hm⟩ := p
  have hm' := hm
  rcases hm' with h | ⟨n, k, hn, hk, hx, h, h'⟩
  · left
    exact ⟨x, ⟨by linarith [h1.1], by linarith [h1.2]⟩, M_ext rfl h.symm⟩
  · right
    simp only [Set.mem_iUnion, Finset.mem_range]
    have : (n : ℝ) < N := by
      have : (0 : ℝ) ≤ k / (n : ℝ) ^ 2 := by positivity
      have := h1.2
      simp only at this
      linarith
    exact ⟨n, by exact_mod_cast this, k, by omega, ⟨hn, hk⟩, ⟨y, h, h'⟩, M_ext hx.symm rfl⟩

noncomputable def path (p q : M) (t : Set.Icc (0 : ℝ) (dist p q)) : M :=
  ⟨(P p.x p.y q.x q.y t.1).1, (P p.x p.y q.x q.y t.1).2, by
    obtain ⟨h0, h | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ :=
      P_mem (X_nonneg p.mem) (X_nonneg q.mem) t.2.1 t.2.2
    · exact Or.inl h
    · rw [h1]; exact X_down p.mem h0 h2
    · rw [h1]; exact X_down q.mem h0 h2⟩

lemma path_iso (p q : M) : Isometry (path p q) := by
  refine Isometry.of_dist_eq fun s t => ?_
  rw [Subtype.dist_eq, Real.dist_eq]
  have key : ∀ s t : Set.Icc (0 : ℝ) (dist p q), s.1 ≤ t.1 →
      dist (path p q s) (path p q t) = t.1 - s.1 := fun s t h =>
    P_iso (X_nonneg p.mem) (X_nonneg q.mem) s.2.1 h t.2.2
  rcases le_total s.1 t.1 with h | h
  · rw [key s t h, abs_of_nonpos (by linarith)]; ring
  · rw [dist_comm, key t s h, abs_of_nonneg (by linarith)]

lemma M_uniq (p q : M) : ∃! γ : Set.Icc (0 : ℝ) (dist p q) → M,
    Isometry γ ∧ γ ⟨0, le_refl 0, dist_nonneg⟩ = p ∧ γ ⟨dist p q, dist_nonneg, le_refl _⟩ = q := by
  have hp := X_nonneg p.mem
  have hq := X_nonneg q.mem
  have A : path p q ⟨0, le_refl 0, dist_nonneg⟩ = p := by
    have := P_zero (a := p.x) (c := q.x) (d := q.y) hp
    exact M_ext (by simp [path, this]) (by simp [path, this])
  have B : path p q ⟨dist p q, dist_nonneg, le_refl _⟩ = q := by
    have := P_end (a := p.x) (c := q.x) hp hq
    exact M_ext (by simp [path, dist_def, this]) (by simp [path, dist_def, this])
  have C : ∀ γ : Set.Icc (0 : ℝ) (dist p q) → M, Isometry γ → γ ⟨0, le_refl 0, dist_nonneg⟩ = p →
      γ ⟨dist p q, dist_nonneg, le_refl _⟩ = q → ∀ t, dist p (γ t) = t.1 ∧ dist (γ t) q = dist p q - t.1 := by
    intro γ h h0 h1 t
    constructor
    · conv_lhs => rw [← h0]
      rw [h.dist_eq, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by simpa using t.2.1)]; simp
    · conv_lhs => rw [← h1]
      rw [h.dist_eq, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by simpa using t.2.2)]; simp
  refine ⟨path p q, ⟨path_iso p q, A, B⟩, ?_⟩
  rintro γ ⟨h, h0, h1⟩
  funext t
  obtain ⟨a1, a2⟩ := C γ h h0 h1 t
  obtain ⟨b1, b2⟩ := C _ (path_iso p q) A B t
  obtain ⟨e1, e2⟩ := D_uniq hp hq (X_nonneg (γ t).mem) (X_nonneg (path p q t).mem)
    (a1.trans b1.symm) (a2.trans b2.symm)
    (show dist p (γ t) + dist (γ t) q = dist p q by rw [a1, a2]; ring)
  exact M_ext e1 e2

lemma no_set (ε : ℝ) (hε : 0 < ε) (S : Set M)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) (hd : ∀ x : M, ∃ y ∈ S, dist x y ≤ 1 - ε) :
    False := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (5 / ε))
  have hn2 : (2 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn5 : 5 < n * ε := by
    have := (le_max_right _ _).trans_lt hn
    rwa [div_lt_iff₀ hε] at this
  have hn2' : 2 ≤ n := by exact_mod_cast hn2.le
  have hn0 : (0 : ℝ) < n := by linarith
  set c : M := base n with hc
  have hne : S.Nonempty := by obtain ⟨y, hy, -⟩ := hd c; exact ⟨y, hy⟩
  set r := Metric.infDist c S with hr
  have hr0 : 0 ≤ r := Metric.infDist_nonneg
  have hr1 : r ≤ 1 - ε := by
    obtain ⟨y, hy, h⟩ := hd c
    exact (Metric.infDist_le_dist_of_mem hy).trans h
  have hi : (0 : ℝ) < 1 / n := by positivity
  obtain ⟨s, hs, hsr⟩ := (Metric.infDist_lt_iff hne).1 (show Metric.infDist c S < r + 1 / n by linarith)
  -- one tooth
  have main : ∀ k : ℕ, (n : ℝ) * (1 - ε - r) + 1 < k → (k : ℝ) < n * (1 - r) - 2 →
      s.x = n + k / (n : ℝ) ^ 2 := by
    intro k h1 h2
    by_contra hx
    have hkn : (k : ℝ) ≤ n := by nlinarith
    have hkn' : k ≤ n := by exact_mod_cast hkn
    have h1' : 1 - ε - r + 1 / n < k / n := by
      rw [lt_div_iff₀ hn0]; field_simp; linarith
    have h2' : (k : ℝ) / n < 1 - r - 2 * (1 / n) := by
      rw [div_lt_iff₀ hn0]; field_simp; linarith
    have hoff : (k : ℝ) / (n : ℝ) ^ 2 ≤ 1 / n := by
      rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
    have hoff0 : (0 : ℝ) ≤ k / (n : ℝ) ^ 2 := by positivity
    have hk0 : (0 : ℝ) ≤ k / n := by positivity
    set f : M := base (n + k / (n : ℝ) ^ 2) with hf
    have hfc : dist c f ≤ 1 / n := by
      rw [hc, hf, base_iso.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    let p : M := ⟨n + k / (n : ℝ) ^ 2, k / n, Or.inr ⟨n, k, hn2', hkn', rfl, hk0, le_refl _⟩⟩
    obtain ⟨s', hs', hps'⟩ := hd p
    have off : ∀ q : M, ∀ w : M, w.x = n + k / (n : ℝ) ^ 2 → q.x ≠ n + k / (n : ℝ) ^ 2 →
        dist w q = w.y + dist f q := by
      intro q w hw hq
      simp only [dist_def, hf, base, D]
      rw [hw, if_neg (Ne.symm hq), if_neg (Ne.symm hq)]; ring
    by_cases hx' : s'.x = n + k / (n : ℝ) ^ 2
    · have t1 := off s s' hx' hx
      have t2 : s'.y ≤ k / n := X_top hn2' hkn' (hx' ▸ s'.mem)
      have t3 := hS s' hs' s hs (by rintro rfl; exact hx hx')
      have t4 := dist_triangle f c s
      rw [dist_comm f c] at t4
      linarith
    · have t1 := off s' p rfl hx'
      have t2 : r ≤ dist c s' := Metric.infDist_le_dist_of_mem hs'
      have t3 := dist_triangle c f s'
      have t4 : p.y = k / n := rfl
      linarith
  have hA : 0 ≤ (n : ℝ) * (1 - ε - r) + 1 := by
    have : 0 ≤ (n : ℝ) * (1 - ε - r) := mul_nonneg hn0.le (by linarith)
    linarith
  set k := ⌊(n : ℝ) * (1 - ε - r) + 1⌋₊ with hk
  have f1 := Nat.lt_floor_add_one ((n : ℝ) * (1 - ε - r) + 1)
  have f2 := Nat.floor_le hA
  rw [← hk] at f1 f2
  have e1 := main (k + 1) (by push_cast; linarith) (by push_cast; nlinarith)
  have e2 := main (k + 2) (by push_cast; linarith) (by push_cast; nlinarith)
  have := e1.symm.trans e2
  have := add_left_cancel this
  field_simp at this
  push_cast at this
  linarith

end OMA.P_mo_466205_c2

theorem OMA.solution : type_of% @OMA.S_mo_466205_c2.main := by
  refine ⟨OMA.P_mo_466205_c2.M, inferInstance, inferInstance, inferInstance,
    OMA.P_mo_466205_c2.M_uniq, ?_⟩
  rintro ⟨ε, hε, S, hS, hd⟩
  exact OMA.P_mo_466205_c2.no_set ε hε S hS hd
