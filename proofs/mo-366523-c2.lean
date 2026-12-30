import OMAStatements.S_mo_366523_c2
open Filter Topology
namespace OMA.P_mo_366523_c2

/-- sequences with finite weighted sum -/
def E : Type := {a : ℕ → ℕ // Summable fun i => (a i : ℝ) / 2 ^ i}
noncomputable def S (a : ℕ → ℕ) (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, (a i : ℝ) / 2 ^ i
noncomputable def s (a : E) : ℝ := ∑' i, (a.1 i : ℝ) / 2 ^ i

lemma s_nonneg (a : E) : 0 ≤ s a := tsum_nonneg fun i => by positivity
lemma S_le (a : E) (N : ℕ) : S a.1 N ≤ s a := a.2.sum_le_tsum _ fun i _ => by positivity
lemma S_tendsto (a : E) : Tendsto (S a.1) atTop (𝓝 (s a)) := a.2.hasSum.tendsto_sum_nat
lemma S_congr {a b : ℕ → ℕ} {N : ℕ} (h : ∀ i < N, a i = b i) : S a N = S b N :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

/-- the space, as a bare type: `none` is the point at infinity -/
def Y : Type := Option E
def inf : Y := (none : Option E)
def pt (a : E) : Y := some a
lemma Y_cases (y : Y) : y = inf ∨ ∃ a, y = pt a := by
  cases y with
  | none => exact Or.inl rfl
  | some a => exact Or.inr ⟨a, rfl⟩
lemma pt_ne (a : E) : pt a ≠ inf := by intro h; cases h
lemma pt_inj {a b : E} (h : pt a = pt b) : a = b := by cases h; rfl

noncomputable def t : Y → ℝ
  | none => 0
  | some a => 1 / (1 + s a)
noncomputable def u (i : ℕ) : Y → ℝ
  | none => 0
  | some a => 1 / (1 + s a) / (1 + a.1 i)
@[simp] lemma t_inf : t inf = 0 := rfl
@[simp] lemma u_inf (i : ℕ) : u i inf = 0 := rfl
@[simp] lemma t_pt (a : E) : t (pt a) = 1 / (1 + s a) := rfl
@[simp] lemma u_pt (i : ℕ) (a : E) : u i (pt a) = 1 / (1 + s a) / (1 + a.1 i) := rfl
lemma t_pos (a : E) : 0 < t (pt a) := by have := s_nonneg a; rw [t_pt]; positivity
lemma t_nonneg (y : Y) : 0 ≤ t y := by
  rcases Y_cases y with rfl | ⟨a, rfl⟩
  · simp
  · exact (t_pos a).le
lemma u_eq (i : ℕ) (a : E) : u i (pt a) = t (pt a) / (1 + a.1 i) := rfl
lemma u_nonneg (i : ℕ) (y : Y) : 0 ≤ u i y := by
  rcases Y_cases y with rfl | ⟨a, rfl⟩
  · simp
  · rw [u_eq]; have := t_pos a; positivity
lemma u_le (i : ℕ) (y : Y) : u i y ≤ t y := by
  rcases Y_cases y with rfl | ⟨a, rfl⟩
  · simp
  · rw [u_eq]; exact div_le_self (t_pos a).le (by linarith [Nat.cast_nonneg (α := ℝ) (a.1 i)])

lemma le_iff (a : E) (C : ℝ) : 1 ≤ t (pt a) * (1 + C) ↔ s a ≤ C := by
  have := s_nonneg a
  rw [t_pt, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith
lemma ge_iff (a : E) (C : ℝ) : t (pt a) * (1 + C) ≤ 1 ↔ C ≤ s a := by
  have := s_nonneg a
  rw [t_pt, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

lemma coord_eq (a : E) (i m : ℕ) : a.1 i = m ↔ u i (pt a) * (1 + m) = t (pt a) := by
  have h := t_pos a
  rw [u_eq, div_mul_eq_mul_div, div_eq_iff (by positivity)]
  constructor
  · intro e; rw [e]
  · intro e
    have := mul_left_cancel₀ h.ne' e
    have : (m : ℝ) = a.1 i := by linarith
    exact_mod_cast this.symm
lemma coord_ne (a : E) (i m : ℕ) :
    a.1 i ≠ m ↔ t (pt a) ≤ (m + 2) * |u i (pt a) * (1 + m) - t (pt a)| := by
  have h := t_pos a
  constructor
  · intro e
    have e1 : u i (pt a) * (1 + m) - t (pt a) = t (pt a) * ((m - a.1 i) / (1 + a.1 i)) := by
      rw [u_eq]; field_simp; ring
    rw [e1, abs_mul, abs_of_pos h, abs_div, abs_of_pos (show (0:ℝ) < 1 + a.1 i by positivity)]
    have e2 : (1:ℝ) ≤ (m + 2) * (|(m:ℝ) - a.1 i| / (1 + a.1 i)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      rcases lt_or_gt_of_ne e with e | e
      · have e' : (a.1 i : ℝ) + 1 ≤ m := by exact_mod_cast e
        rw [abs_of_nonneg (by linarith)]
        nlinarith
      · have e' : (m : ℝ) + 1 ≤ a.1 i := by exact_mod_cast e
        rw [abs_of_nonpos (by linarith)]
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith
  · intro e e'
    rw [(coord_eq a i m).1 e'] at e
    simp at e
    have := s_nonneg a
    rw [t_pt] at h
    simp at h
    linarith

/-! ### closed sets -/
section closed
variable [TopologicalSpace Y] (ht : Continuous t) (hu : ∀ i, Continuous (u i))
include ht hu

lemma closed_basic (C : ℝ) (N : ℕ) (b : ℕ → ℕ) (i m : ℕ) (P : Prop) :
    IsClosed {y | ∃ a, y = pt a ∧ s a ≤ C ∧ (∀ l < N, a.1 l = b l) ∧ (a.1 i = m ↔ P)} := by
  have key : {y | ∃ a, y = pt a ∧ s a ≤ C ∧ (∀ l < N, a.1 l = b l) ∧ (a.1 i = m ↔ P)} =
      {y | 1 ≤ t y * (1 + C)} ∩ ((⋂ l, ⋂ (_ : l < N), {y | u l y * (1 + b l) = t y}) ∩
        {y | (P ∧ u i y * (1 + m) = t y) ∨ (¬ P ∧ t y ≤ (m + 2) * |u i y * (1 + m) - t y|)}) := by
    ext y
    rcases Y_cases y with rfl | ⟨a, rfl⟩
    · simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, t_inf]
      constructor
      · rintro ⟨a, h, -⟩; exact absurd h.symm (pt_ne a)
      · rintro ⟨h, -⟩; norm_num at h
    · simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, le_iff, ← coord_eq,
        ← coord_ne]
      constructor
      · rintro ⟨a', h, h1, h2, h3⟩
        obtain rfl := pt_inj h
        refine ⟨h1, h2, ?_⟩
        by_cases hP : P <;> simp_all
      · rintro ⟨h1, h2, h3⟩
        refine ⟨a, rfl, h1, h2, ?_⟩
        by_cases hP : P <;> simp_all
  rw [key]
  refine (isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_iInter fun l => isClosed_iInter fun _ =>
      isClosed_eq ((hu l).mul continuous_const) ht).inter ?_)
  by_cases hP : P
  · simp only [hP, true_and, not_true, false_and, or_false]
    exact isClosed_eq ((hu i).mul continuous_const) ht
  · simp only [hP, false_and, not_false_eq_true, true_and, false_or]
    exact isClosed_le ht (continuous_const.mul (((hu i).mul continuous_const).sub ht).abs)

omit hu in
lemma closed_ge (C : ℝ) : IsClosed {y | y = inf ∨ ∃ a, y = pt a ∧ C ≤ s a} := by
  have key : {y | y = inf ∨ ∃ a, y = pt a ∧ C ≤ s a} = {y | t y * (1 + C) ≤ 1} := by
    ext y
    rcases Y_cases y with rfl | ⟨a, rfl⟩
    · simp
    · simp only [Set.mem_ofPred_eq, ge_iff]
      constructor
      · rintro (h | ⟨b, h, h'⟩)
        · exact absurd h (pt_ne a)
        · rwa [pt_inj h]
      · intro h; exact Or.inr ⟨a, rfl, h⟩
  rw [key]
  exact isClosed_le (by fun_prop) continuous_const

omit hu in
lemma closed_inf : IsClosed ({inf} : Set Y) := by
  have key : ({inf} : Set Y) = {y | t y = 0} := by
    ext y
    rcases Y_cases y with rfl | ⟨a, rfl⟩
    · simp
    · simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => absurd h (pt_ne a), fun h => absurd h (t_pos a).ne'⟩
  rw [key]; exact isClosed_eq ht continuous_const
end closed

/-! ### the codes -/
abbrev D : Type := Option (ℕ × List ℕ × Bool)
noncomputable def kk (c : ℕ → ℝ) (a : E) : ℕ := sInf {k | s a ≤ c k}
noncomputable def NN (c : ℕ → ℝ) (a : E) : ℕ :=
  sInf {N | kk c a = 0 ∨ c (kk c a - 1) < S a.1 N}
open Classical in
noncomputable def code (c : ℕ → ℝ) (i m : ℕ) : Y → D
  | none => none
  | some a => if ∃ k, s a ≤ c k then
      some (kk c a, (List.range (NN c a)).map a.1, decide (a.1 i = m)) else none

lemma code_inf (c : ℕ → ℝ) (i m : ℕ) : code c i m inf = none := rfl
lemma code_none {c : ℕ → ℝ} {i m : ℕ} {a : E} (h : ¬ ∃ k, s a ≤ c k) :
    code c i m (pt a) = none := if_neg h
lemma code_some {c : ℕ → ℝ} {i m : ℕ} {a : E} (h : ∃ k, s a ≤ c k) :
    code c i m (pt a) = some (kk c a, (List.range (NN c a)).map a.1, decide (a.1 i = m)) :=
  if_pos h

lemma kk_spec {c : ℕ → ℝ} {a : E} (h : ∃ k, s a ≤ c k) : s a ≤ c (kk c a) :=
  Nat.sInf_mem (s := {k | s a ≤ c k}) h
lemma NN_spec {c : ℕ → ℝ} {a : E} (h : ∃ k, s a ≤ c k) :
    kk c a = 0 ∨ c (kk c a - 1) < S a.1 (NN c a) := by
  refine Nat.sInf_mem (s := {N | kk c a = 0 ∨ c (kk c a - 1) < S a.1 N}) ?_
  by_cases h0 : kk c a = 0
  · exact ⟨0, Or.inl h0⟩
  · have : c (kk c a - 1) < s a := by
      by_contra hh
      have := Nat.sInf_le (s := {k | s a ≤ c k}) (not_lt.1 hh)
      change kk c a ≤ _ at this
      omega
    obtain ⟨N, hN⟩ := ((S_tendsto a).eventually (lt_mem_nhds this)).exists
    exact ⟨N, Or.inr hN⟩

lemma fibre {c : ℕ → ℝ} (hc : StrictMono c) (i m : ℕ) {a₀ : E} (h₀ : ∃ k, s a₀ ≤ c k) :
    {y | code c i m y = code c i m (pt a₀)} =
      {y | ∃ a, y = pt a ∧ s a ≤ c (kk c a₀) ∧ (∀ l < NN c a₀, a.1 l = a₀.1 l) ∧
        (a.1 i = m ↔ a₀.1 i = m)} := by
  ext y
  simp only [Set.mem_ofPred_eq]
  rcases Y_cases y with rfl | ⟨a, rfl⟩
  · rw [code_inf, code_some h₀]
    constructor
    · intro h; cases h
    · rintro ⟨a, h, -⟩; exact absurd h.symm (pt_ne a)
  · constructor
    · intro h
      by_cases h1 : ∃ k, s a ≤ c k
      · rw [code_some h₀, code_some h1] at h
        simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_decide] at h
        obtain ⟨e1, e2, e3⟩ := h
        have e4 : NN c a = NN c a₀ := by simpa using congrArg List.length e2
        refine ⟨a, rfl, e1 ▸ kk_spec h1, ?_, e3⟩
        rw [e4] at e2
        intro l hl
        exact List.map_inj_left.1 e2 l (List.mem_range.2 hl)
      · rw [code_some h₀, code_none h1] at h; cases h
    · rintro ⟨a', h, h1, h2, h3⟩
      obtain rfl := pt_inj h
      have hS : ∀ n ≤ NN c a₀, S a.1 n = S a₀.1 n := fun n hn =>
        S_congr fun l hl => h2 l (by omega)
      have hk : kk c a = kk c a₀ := by
        apply le_antisymm (Nat.sInf_le h1)
        rcases NN_spec h₀ with h0 | h0
        · omega
        · by_contra hlt
          change ¬ kk c a₀ ≤ kk c a at hlt
          have e1 := kk_spec ⟨_, h1⟩
          have e2 := hc.monotone (show kk c a ≤ kk c a₀ - 1 by omega)
          rw [← hS _ le_rfl] at h0
          linarith [S_le a (NN c a₀)]
      have hN : NN c a = NN c a₀ := by
        apply le_antisymm
        · refine Nat.sInf_le ?_
          change kk c a = 0 ∨ c (kk c a - 1) < S a.1 _
          rw [hk, hS _ le_rfl]; exact NN_spec h₀
        · by_contra hlt
          have e1 := NN_spec ⟨_, h1⟩
          rw [hk, hS _ (by omega)] at e1
          have := Nat.sInf_le (s := {N | kk c a₀ = 0 ∨ c (kk c a₀ - 1) < S a₀.1 N}) e1
          change NN c a₀ ≤ _ at this
          omega
      rw [code_some h₀, code_some ⟨_, h1⟩, hk, hN]
      simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_decide, true_and]
      exact ⟨List.map_inj_left.2 fun l hl => h2 l (List.mem_range.1 hl), h3⟩

lemma fibre_none (c : ℕ → ℝ) (i m : ℕ) :
    {y | code c i m y = none} = {y | y = inf ∨ ∃ a, y = pt a ∧ ∀ k, c k < s a} := by
  ext y
  rcases Y_cases y with rfl | ⟨a, rfl⟩
  · simp [code_inf]
  · simp only [Set.mem_ofPred_eq]
    by_cases h : ∃ k, s a ≤ c k
    · rw [code_some h]
      refine ⟨fun h => (by cases h), ?_⟩
      rintro (h1 | ⟨b, h1, h2⟩)
      · exact absurd h1 (pt_ne a)
      · obtain ⟨k, hk⟩ := h
        rw [pt_inj h1] at hk
        exact absurd hk (not_le.2 (h2 k))
    · rw [code_none h]
      push Not at h
      exact ⟨fun _ => Or.inr ⟨a, rfl, h⟩, fun _ => rfl⟩

lemma code_closed [TopologicalSpace Y] (ht : Continuous t) (hu : ∀ i, Continuous (u i))
    {c : ℕ → ℝ} (hc : StrictMono c) (i m : ℕ)
    (hn : IsClosed {y | y = inf ∨ ∃ a, y = pt a ∧ ∀ k, c k < s a}) (d : D) :
    IsClosed (code c i m ⁻¹' {d}) := by
  rcases d with _ | d
  · change IsClosed {y | code c i m y = none}
    rwa [fibre_none]
  · by_cases h : ∃ y, code c i m y = some d
    · obtain ⟨y, hy⟩ := h
      rcases Y_cases y with rfl | ⟨a, rfl⟩
      · cases hy
      · by_cases h1 : ∃ k, s a ≤ c k
        · rw [← hy]
          change IsClosed {y | code c i m y = code c i m (pt a)}
          rw [fibre hc i m h1]
          exact closed_basic ht hu _ _ _ _ _ _
        · rw [code_none h1] at hy; cases hy
    · have : code c i m ⁻¹' {some d} = ∅ := by
        ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false]
        exact ⟨fun h' => h ⟨y, h'⟩, False.elim⟩
      rw [this]; exact isClosed_empty

/-- the two families of thresholds -/
noncomputable def cc (q : ℚ) : Bool → ℕ → ℝ
  | false => fun k => q + k
  | true => fun k => q - 1 / (k + 1)
lemma cc_mono (q : ℚ) (b : Bool) : StrictMono (cc q b) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  cases b
  · simp [cc]
  · simp only [cc]
    have : (1:ℝ) / ((n + 1 : ℕ) + 1) < 1 / (n + 1) := by
      apply one_div_lt_one_div_of_lt <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
lemma cc_true (q : ℚ) (x : ℝ) : (∀ k, cc q true k < x) ↔ (q : ℝ) ≤ x := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hlt))
    have := h n
    simp only [cc] at this
    linarith
  · intro h k
    have : (0:ℝ) < 1 / (k + 1) := by positivity
    simp only [cc]; linarith
lemma cc_false (q : ℚ) (x : ℝ) : ¬ (∀ k, cc q false k < x) := by
  intro h
  obtain ⟨n, hn⟩ := exists_nat_gt (x - q)
  have := h n
  simp only [cc] at this
  linarith

lemma code_closed' [TopologicalSpace Y] (ht : Continuous t) (hu : ∀ i, Continuous (u i))
    (q : ℚ) (b : Bool) (i m : ℕ) (d : D) : IsClosed (code (cc q b) i m ⁻¹' {d}) := by
  refine code_closed ht hu (cc_mono q b) i m ?_ d
  cases b
  · simp only [cc_false, and_false, exists_false, or_false]
    exact closed_inf ht
  · simp only [cc_true]
    exact closed_ge ht _

/-! ### a topology for which the codes have closed fibres makes `t` and `u` continuous -/
section inducing
variable [TopologicalSpace Y]
  (H : ∀ (q : ℚ) (b : Bool) (i m : ℕ) (d : D), IsClosed (code (cc q b) i m ⁻¹' {d}))
include H

lemma open_lt (q : ℚ) : IsOpen {y | ∃ a, y = pt a ∧ s a < q} := by
  have := (H q true 0 0 none).isOpen_compl
  convert this using 1
  change _ = {y | code (cc q true) 0 0 y = none}ᶜ
  rw [fibre_none]
  ext y
  simp only [cc_true, Set.mem_compl_iff, Set.mem_ofPred_eq]
  rcases Y_cases y with rfl | ⟨a, rfl⟩
  · simp only [true_or, not_true, iff_false]
    rintro ⟨a, h, -⟩; exact absurd h.symm (pt_ne a)
  · constructor
    · rintro ⟨b, h, h'⟩ (h1 | ⟨b', h1, h2⟩)
      · exact absurd h1 (pt_ne a)
      · rw [← pt_inj h1, pt_inj h] at h2; linarith
    · intro h
      refine ⟨a, rfl, ?_⟩
      by_contra h'
      exact h (Or.inr ⟨a, rfl, not_lt.1 h'⟩)

omit H in
lemma code_zero (q : ℚ) (i m : ℕ) (b : Bool) (a : E) :
    code (cc q false) i m (pt a) = some (0, [], b) ↔ s a ≤ q ∧ decide (a.1 i = m) = b := by
  have hx : ∃ k, s a ≤ cc q false k := by
    by_contra h; push Not at h; exact cc_false q _ h
  have h0 : cc q false 0 = q := by simp [cc]
  rw [code_some hx]
  simp only [Option.some.injEq, Prod.mk.injEq, List.map_eq_nil_iff, List.range_eq_nil]
  constructor
  · rintro ⟨h1, -, h2⟩
    have := kk_spec hx
    rw [h1, h0] at this
    exact ⟨this, h2⟩
  · rintro ⟨h1, h2⟩
    have hk : kk (cc q false) a = 0 := Nat.le_zero.1 (Nat.sInf_le (show s a ≤ cc q false 0 by rw [h0]; exact h1))
    exact ⟨hk, Nat.le_zero.1 (Nat.sInf_le (Or.inl hk)), h2⟩

lemma open_ne (q : ℚ) (i m : ℕ) (b : Bool) :
    IsOpen {y | y = inf ∨ ∃ a, y = pt a ∧ ((q : ℝ) < s a ∨ decide (a.1 i = m) ≠ b)} := by
  have := (H q false i m (some (0, [], b))).isOpen_compl
  convert this using 1
  ext y
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
  rcases Y_cases y with rfl | ⟨a, rfl⟩
  · simp [code_inf]
  · rw [code_zero]
    constructor
    · rintro (h1 | ⟨b', h1, h2⟩)
      · exact absurd h1 (pt_ne a)
      · obtain rfl := pt_inj h1
        rintro ⟨h3, h4⟩
        rcases h2 with h2 | h2
        · linarith
        · exact h2 h4
    · intro h
      refine Or.inr ⟨a, rfl, ?_⟩
      by_contra h'
      push Not at h'
      exact h h'

lemma open_gt (q : ℚ) : IsOpen {y | y = inf ∨ ∃ a, y = pt a ∧ (q : ℝ) < s a} := by
  convert (open_ne H q 0 0 true).inter (open_ne H q 0 0 false) using 1
  ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  rcases Y_cases y with rfl | ⟨a, rfl⟩
  · simp
  · constructor
    · rintro (h1 | ⟨b, h1, h2⟩)
      · exact absurd h1 (pt_ne a)
      · exact ⟨Or.inr ⟨b, h1, Or.inl h2⟩, Or.inr ⟨b, h1, Or.inl h2⟩⟩
    · rintro ⟨h1 | ⟨b, h1, h2⟩, h3 | ⟨b', h3, h4⟩⟩
      · exact Or.inl h1
      · exact Or.inl h1
      · exact Or.inl h3
      · obtain rfl := pt_inj h1
        obtain rfl := pt_inj h3
        refine Or.inr ⟨_, rfl, ?_⟩
        rcases h2 with h2 | h2
        · exact h2
        · rcases h4 with h4 | h4
          · exact h4
          · simp_all

lemma cont_t : Continuous t := by
  refine OrderTopology.continuous_iff.2 fun r => ⟨?_, ?_⟩
  · refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
    change r < t y at hy
    by_cases hr : r < 0
    · exact ⟨Set.univ, fun z _ => lt_of_lt_of_le hr (t_nonneg z), isOpen_univ, trivial⟩
    · push Not at hr
      rcases Y_cases y with rfl | ⟨a, rfl⟩
      · rw [t_inf] at hy; linarith
      · have hs := s_nonneg a
        have : ∃ q : ℚ, s a < q ∧ r * (1 + q) ≤ 1 := by
          rcases hr.eq_or_lt with rfl | hr
          · obtain ⟨q, hq⟩ := exists_rat_gt (s a)
            exact ⟨q, hq, by simp⟩
          · rw [t_pt, lt_div_iff₀ (by positivity)] at hy
            have : s a < 1 / r - 1 := by
              rw [lt_sub_iff_add_lt, lt_div_iff₀ hr]; linarith
            obtain ⟨q, hq, hq'⟩ := exists_rat_btwn this
            refine ⟨q, hq, ?_⟩
            rw [lt_sub_iff_add_lt, lt_div_iff₀ hr] at hq'
            linarith
        obtain ⟨q, hq, hq'⟩ := this
        refine ⟨_, ?_, open_lt H q, ⟨a, rfl, hq⟩⟩
        rintro _ ⟨b, rfl, hb⟩
        have hb' := s_nonneg b
        change r < _
        rw [t_pt, lt_div_iff₀ (by positivity)]
        rcases hr.eq_or_lt with rfl | hr
        · simp
        · nlinarith
  · refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
    change t y < r at hy
    have hr : 0 < r := lt_of_le_of_lt (t_nonneg y) hy
    have key : ∀ q : ℚ, 1 / r - 1 < q →
        {y | y = inf ∨ ∃ a, y = pt a ∧ (q : ℝ) < s a} ⊆ t ⁻¹' Set.Iio r := by
      rintro q hq _ (rfl | ⟨b, rfl, hb⟩)
      · exact hr
      · have hb' := s_nonneg b
        change _ < r
        rw [t_pt, div_lt_iff₀ (by positivity)]
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hr] at hq
        nlinarith
    rcases Y_cases y with rfl | ⟨a, rfl⟩
    · obtain ⟨q, hq⟩ := exists_rat_gt (1 / r - 1)
      exact ⟨_, key q hq, open_gt H q, Or.inl rfl⟩
    · have hs := s_nonneg a
      rw [t_pt, div_lt_iff₀ (by positivity)] at hy
      have : 1 / r - 1 < s a := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hr]; linarith
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn this
      exact ⟨_, key q hq, open_gt H q, Or.inr ⟨a, rfl, hq'⟩⟩

lemma cont_u (i : ℕ) : Continuous (u i) := by
  have ht := cont_t H
  refine continuous_iff_continuousAt.2 fun y => ?_
  rcases Y_cases y with rfl | ⟨a, rfl⟩
  · have h := ht.tendsto inf
    rw [t_inf] at h
    exact squeeze_zero (u_nonneg i) (u_le i) h
  · obtain ⟨q, hq⟩ := exists_rat_gt (s a)
    have ho := (open_lt H q).inter (open_ne H q i (a.1 i) false)
    have hm : pt a ∈ {y | ∃ a, y = pt a ∧ s a < q} ∩
        {y | y = inf ∨ ∃ b, y = pt b ∧ ((q : ℝ) < s b ∨ decide (b.1 i = a.1 i) ≠ false)} :=
      ⟨⟨a, rfl, hq⟩, Or.inr ⟨a, rfl, Or.inr (by simp)⟩⟩
    have hc : ContinuousAt (fun y => t y / (1 + a.1 i)) (pt a) := (ht.div_const _).continuousAt
    refine hc.congr ?_
    filter_upwards [ho.mem_nhds hm]
    rintro _ ⟨⟨b, rfl, h1⟩, h2 | ⟨b', h2, h3⟩⟩
    · exact absurd h2 (pt_ne b)
    · obtain rfl := pt_inj h2
      have : b.1 i = a.1 i := by
        rcases h3 with h3 | h3
        · linarith
        · simpa using h3
      rw [u_eq, this]
end inducing

end OMA.P_mo_366523_c2

namespace OMA.P_mo_366523_c2

/-! ### the topology and the embedding -/
noncomputable def j (y : Y) : ℝ × (ℕ → ℝ) := (t y, fun i => u i y)

lemma j_inj : Function.Injective j := by
  intro y z h
  have h1 : t y = t z := congrArg Prod.fst h
  have h2 : ∀ i, u i y = u i z := fun i => congrFun (congrArg Prod.snd h) i
  rcases Y_cases y with rfl | ⟨a, rfl⟩ <;> rcases Y_cases z with rfl | ⟨b, rfl⟩
  · rfl
  · exact absurd h1 (t_pos b).ne
  · exact absurd h1 (t_pos a).ne'
  · have : a = b := by
      refine Subtype.ext (funext fun i => ?_)
      rw [coord_eq, h1, h2]
      exact (coord_eq b i _).1 rfl
    rw [this]

noncomputable instance topY : TopologicalSpace Y := TopologicalSpace.induced j inferInstance

lemma j_emb : IsEmbedding j := ⟨⟨rfl⟩, j_inj⟩
lemma ht : Continuous t := continuous_fst.comp j_emb.continuous
lemma hu (i : ℕ) : Continuous (u i) :=
  (continuous_apply i).comp (continuous_snd.comp j_emb.continuous)
instance : TopologicalSpace.MetrizableSpace Y := j_emb.metrizableSpace

lemma exists_emb : ∃ F : Y → (ℕ → CofiniteTopology ℕ), IsEmbedding F := by
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℚ × Bool × ℕ × ℕ)
  let F : Y → (ℕ → CofiniteTopology ℕ) := fun y n => CofiniteTopology.of
    (Encodable.encode (code (cc (g n).1 (g n).2.1) (g n).2.2.1 (g n).2.2.2 y))
  have hF : Continuous F := by
    refine continuous_pi fun n => continuous_iff_isClosed.2 fun s hs => ?_
    rcases CofiniteTopology.isClosed_iff.1 hs with rfl | hs
    · simp
    · have h1 : ((fun y => F y n) ⁻¹' s) = ⋃ d ∈ {d : D | CofiniteTopology.of (Encodable.encode d) ∈ s},
          code (cc (g n).1 (g n).2.1) (g n).2.2.1 (g n).2.2.2 ⁻¹' {d} := by
        ext y; simp [F]
      have h2 : {d : D | CofiniteTopology.of (Encodable.encode d) ∈ s}.Finite :=
        hs.preimage ((CofiniteTopology.of.injective.comp Encodable.encode_injective).injOn)
      rw [h1]
      exact h2.isClosed_biUnion fun d _ => code_closed' ht hu _ _ _ _ _
  have hI : IsInducing F := by
    refine ⟨le_antisymm (continuous_iff_le_induced.1 hF) ?_⟩
    have H : ∀ (q : ℚ) (b : Bool) (i m : ℕ) (d : D),
        IsClosed[TopologicalSpace.induced F inferInstance] (code (cc q b) i m ⁻¹' {d}) := by
      intro q b i m d
      obtain ⟨n, hn⟩ := hg (q, b, i, m)
      refine isClosed_induced_iff.2
        ⟨(fun x => x n) ⁻¹' {CofiniteTopology.of (Encodable.encode d)}, ?_, ?_⟩
      · exact (CofiniteTopology.isClosed_iff.2 (Or.inr (Set.finite_singleton _))).preimage
          (continuous_apply n)
      · ext y; simp [F, hn]
    have h1 := @cont_t (TopologicalSpace.induced F inferInstance) H
    have h2 := @cont_u (TopologicalSpace.induced F inferInstance) H
    refine continuous_iff_le_induced.1 ?_
    exact @Continuous.prodMk _ _ _ _ _ (TopologicalSpace.induced F inferInstance) _ _ h1
      (@continuous_pi _ _ _ (TopologicalSpace.induced F inferInstance) _ _ h2)
  exact ⟨F, hI.isEmbedding⟩

/-! ### connectedness -/
lemma tendsto_Y {f : ℕ → Y} {z : Y} (h1 : Tendsto (fun n => t (f n)) atTop (𝓝 (t z)))
    (h2 : ∀ i, Tendsto (fun n => u i (f n)) atTop (𝓝 (u i z))) : Tendsto f atTop (𝓝 z) := by
  rw [j_emb.isInducing.tendsto_nhds_iff]
  exact h1.prodMk_nhds (tendsto_pi_nhds.2 h2)

lemma tendsto_inf {f : ℕ → E} (h : Tendsto (fun n => s (f n)) atTop atTop) :
    Tendsto (fun n => pt (f n)) atTop (𝓝 inf) := by
  have h1 : Tendsto (fun n => t (pt (f n))) atTop (𝓝 0) := by
    simp only [t_pt, one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ h)
  exact tendsto_Y h1 fun i => squeeze_zero (fun n => u_nonneg i _) (fun n => u_le i _) h1

lemma tendsto_pt {f : ℕ → E} {a : E} (h : Tendsto (fun n => s (f n)) atTop (𝓝 (s a)))
    (h' : ∀ i, ∀ᶠ n in atTop, (f n).1 i = a.1 i) :
    Tendsto (fun n => pt (f n)) atTop (𝓝 (pt a)) := by
  have h1 : Tendsto (fun n => t (pt (f n))) atTop (𝓝 (t (pt a))) := by
    simp only [t_pt]
    exact tendsto_const_nhds.div (h.const_add 1) (by linarith [s_nonneg a])
  refine tendsto_Y h1 fun i => ?_
  rw [u_eq]
  refine (h1.div_const _).congr' ?_
  filter_upwards [h' i] with n hn
  rw [u_eq, hn]

lemma bump_hasSum (a : E) (n k : ℕ) :
    HasSum (fun i => ((a.1 i + if i = n then k else 0 : ℕ) : ℝ) / 2 ^ i) (s a + k / 2 ^ n) := by
  have h1 : HasSum (fun i => (if i = n then (k : ℝ) / 2 ^ n else 0)) ((k : ℝ) / 2 ^ n) :=
    hasSum_ite_eq n _
  have h2 : HasSum (fun i => (a.1 i : ℝ) / 2 ^ i) (s a) := a.2.hasSum
  convert h2.add h1 using 2 with i
  by_cases h : i = n
  · subst h; simp [add_div]
  · simp [h]
def bump (a : E) (n k : ℕ) : E := ⟨fun i => a.1 i + if i = n then k else 0, (bump_hasSum a n k).summable⟩
lemma s_bump (a : E) (n k : ℕ) : s (bump a n k) = s a + k / 2 ^ n := (bump_hasSum a n k).tsum_eq
lemma bump_ne (a : E) (n k : ℕ) {i : ℕ} (h : i ≠ n) : (bump a n k).1 i = a.1 i := by
  simp [bump, h]
lemma bump_le (a : E) (n k i : ℕ) : a.1 i ≤ (bump a n k).1 i := by simp [bump]
lemma bump_zero (a : E) (n : ℕ) : bump a n 0 = a := Subtype.ext (by funext i; simp [bump])

lemma step {U : Set Y} (hU : IsClosed U) (hi : inf ∉ U) (a : E) (ha : pt a ∈ U) (n : ℕ) :
    ∃ k, pt (bump a n k) ∈ U ∧ pt (bump a n (k + 1)) ∉ U := by
  by_contra h
  push Not at h
  have h1 : ∀ k, pt (bump a n k) ∈ U := by
    intro k
    induction k with
    | zero => rwa [bump_zero]
    | succ k ih => exact h k ih
  refine hi (hU.mem_of_tendsto (tendsto_inf (f := fun k => bump a n k) ?_) (Eventually.of_forall h1))
  simp only [s_bump]
  exact tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))

lemma clopen_empty {U : Set Y} (hU : IsClopen U) (hi : inf ∉ U) : U = ∅ := by
  by_contra hne
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨a₀, rfl⟩ := (Y_cases y).resolve_left (by rintro rfl; exact hi hy)
  choose k hk hk' using fun (a : {a : E // pt a ∈ U}) (n : ℕ) => step hU.1 hi a.1 a.2 n
  let p : ℕ → {a : E // pt a ∈ U} := fun n =>
    Nat.rec ⟨a₀, hy⟩ (fun n a => ⟨bump a.1 n (k a n), hk a n⟩) n
  have p_succ : ∀ n, (p (n + 1)).1 = bump (p n).1 n (k (p n) n) := fun n => rfl
  let q : ℕ → E := fun n => bump (p n).1 n (k (p n) n + 1)
  have hq : ∀ n, pt (q n) ∉ U := fun n => hk' (p n) n
  have sq : ∀ n, s (q n) = s (p (n + 1)).1 + 1 / 2 ^ n := by
    intro n
    rw [p_succ, s_bump, s_bump]; push_cast; ring
  have mono_s : Monotone fun n => s (p n).1 := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [p_succ, s_bump]
    have : (0:ℝ) ≤ (k (p n) n : ℝ) / 2 ^ n := by positivity
    linarith
  have mono_c : ∀ i, Monotone fun n => (p n).1.1 i := fun i =>
    monotone_nat_of_le_succ fun n => by rw [p_succ]; exact bump_le _ _ _ _
  have stab : ∀ i n, i < n → (p n).1.1 i = (p (i + 1)).1.1 i := by
    intro i n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [p_succ, bump_ne _ _ _ (by omega), ih]
  rcases tendsto_atTop_of_monotone mono_s with h | ⟨M, hM⟩
  · exact hi (hU.1.mem_of_tendsto (tendsto_inf h) (Eventually.of_forall fun n => (p n).2))
  · let P : ℕ → ℕ := fun i => (p (i + 1)).1.1 i
    have SP : ∀ n, S P n = S (p n).1.1 n := fun n => S_congr fun i hi => (stab i n hi).symm
    have hb : ∀ n, S P n ≤ M := fun n => by
      rw [SP]; exact (S_le _ _).trans (mono_s.ge_of_tendsto hM n)
    let a : E := ⟨P, summable_of_sum_range_le (fun i => by positivity) hb⟩
    have hle : ∀ n, s (p n).1 ≤ s a := by
      intro n
      refine (p n).1.2.tsum_le_tsum (fun i => ?_) a.2
      have : (p n).1.1 i ≤ P i := by
        rcases lt_or_ge i n with h | h
        · exact (stab i n h).le
        · exact mono_c i (show n ≤ i + 1 by omega)
      gcongr
    have hs : Tendsto (fun n => s (p n).1) atTop (𝓝 (s a)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (S_tendsto a) tendsto_const_nhds
        (fun n => ?_) hle
      change S P n ≤ _
      rw [SP]; exact S_le _ _
    have hpa : pt a ∈ U := by
      refine hU.1.mem_of_tendsto (tendsto_pt hs fun i => ?_) (Eventually.of_forall fun n => (p n).2)
      filter_upwards [eventually_gt_atTop i] with n hn using stab i n hn
    have hqa : Tendsto (fun n => pt (q n)) atTop (𝓝 (pt a)) := by
      refine tendsto_pt ?_ fun i => ?_
      · simp only [sq]
        have h2 : Tendsto (fun n : ℕ => (1:ℝ) / 2 ^ n) atTop (𝓝 0) := by
          simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
        simpa using (hs.comp (tendsto_add_atTop_nat 1)).add h2
      · filter_upwards [eventually_gt_atTop i] with n hn
        change (bump _ _ _).1 i = _
        rw [bump_ne _ _ _ (by omega)]
        exact stab i n hn
    obtain ⟨n, hn⟩ := (hqa.eventually (hU.2.mem_nhds hpa)).exists
    exact hq n hn

instance : ConnectedSpace Y := by
  have : PreconnectedSpace Y := by
    refine preconnectedSpace_iff_clopen.2 fun U hU => ?_
    by_cases h : inf ∈ U
    · exact Or.inr (Set.compl_empty_iff.1 (clopen_empty hU.compl (by simpa using h)))
    · exact Or.inl (clopen_empty hU h)
  exact { toNonempty := ⟨inf⟩ }

lemma exists_X : ∃ X : Set (ℕ → CofiniteTopology ℕ),
    TopologicalSpace.MetrizableSpace X ∧ X.Nontrivial ∧ IsConnected X := by
  obtain ⟨F, hF⟩ := exists_emb
  have z : E := ⟨fun _ => 0, by simpa using summable_zero⟩
  exact ⟨Set.range F, hF.toHomeomorph.symm.isEmbedding.metrizableSpace,
    ⟨F (pt z), ⟨_, rfl⟩, F inf, ⟨_, rfl⟩, fun h => pt_ne z (hF.injective h)⟩,
    isConnected_range hF.continuous⟩

end OMA.P_mo_366523_c2

theorem OMA.solution : type_of% @OMA.S_mo_366523_c2.main := by
  obtain ⟨X, hm, ⟨a, ha, b, hb, hab⟩, hc⟩ := OMA.P_mo_366523_c2.exists_X
  have hcs : ConnectedSpace X := isConnected_iff_connectedSpace.1 hc
  have hne : (⟨a, ha⟩ : X) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Subtype.val h)
  have p2 : ¬ ∃ U : Set X, IsClopen U ∧ (⟨a, ha⟩ : X) ∈ U ∧ (⟨b, hb⟩ : X) ∉ U := by
    rintro ⟨U, h1, h2, h3⟩
    rcases isClopen_iff.1 h1 with rfl | rfl
    · exact h2
    · exact h3 trivial
  refine ⟨⟨X, hm, ⟨a, ha, b, hb, hab⟩, hc⟩, fun h => ?_, fun h => p2 (h X hm _ _ hne), fun h => ?_⟩
  · have := h X hm
    exact hne (isPreconnected_univ.subsingleton trivial trivial)
  · obtain ⟨U, hU, h1, h2⟩ := (h X hm).mem_nhds_iff.1 (isOpen_compl_singleton.mem_nhds hne)
    exact p2 ⟨U, hU, h1, fun h => h2 h rfl⟩
