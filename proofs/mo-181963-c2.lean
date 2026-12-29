import OMAStatements.S_mo_181963_c2

namespace OMA.P_mo_181963_c2

open Filter Topology

/-! ### The abstract expansion -/

/-- The setting: `D n > 0` decreasing with `D n = A n * D (n+1) + D (n+2)`. -/
structure Sys (D : ℕ → ℝ) (A : ℕ → ℤ) : Prop where
  pos : ∀ n, 0 < D n
  dec : ∀ n, D (n + 1) < D n
  one : ∀ n, 1 ≤ A n
  recu : ∀ n, D n = A n * D (n + 1) + D (n + 2)

lemma Sys.lim {D : ℕ → ℝ} {A : ℕ → ℤ} (h : Sys D A) : Tendsto D atTop (𝓝 0) := by
  have hanti : Antitone D := antitone_nat_of_succ_le fun n => (h.dec n).le
  have hbdd : BddBelow (Set.range D) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (h.pos n).le⟩
  have hL := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ i, D i
  have h0 : 0 ≤ L := ge_of_tendsto' hL fun n => (h.pos n).le
  have h1 : Tendsto (fun n => D (n + 1)) atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).2 hL
  have h2 : Tendsto (fun n => D (n + 2)) atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 2).2 hL
  have h3 : L + L ≤ L := le_of_tendsto_of_tendsto' (h1.add h2) hL fun n => by
    have ha : (1 : ℝ) ≤ A n := by exact_mod_cast h.one n
    have := h.recu n
    nlinarith [h.pos (n + 1)]
  have : L = 0 := by linarith
  rwa [this] at hL

/-- Digits with the previous digit recorded: `p 0 = 1`, `p (n+1) = d n`. -/
def prev (d : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => d n

structure Adm (A : ℕ → ℤ) (d : ℕ → ℤ) : Prop where
  nn : ∀ i, 0 ≤ d i
  le : ∀ i, d i ≤ A i
  car : ∀ i, d i = A i → prev d i = 0
  even : ∀ N, ∃ i, N ≤ i ∧ d (2 * i) ≠ A (2 * i)

/-- A step: the remainder `r` splits into digit `c` and new remainder `r'`. -/
lemma sum_rem (D : ℕ → ℝ) (d : ℕ → ℤ) (β : ℝ) (r : ℕ → ℝ) (h0 : r 0 = β)
    (hs : ∀ n, r n = d n * D (n + 1) - r (n + 1)) (n : ℕ) :
    ∑ i ∈ Finset.range n, (d i : ℝ) * ((-1) ^ i * D (i + 1)) = β - (-1) ^ n * r n := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [Finset.sum_range_succ, ih, hs n, pow_succ]; ring

/-- Closed bounds for the remainders. -/
lemma bounds {D : ℕ → ℝ} {A : ℕ → ℤ} (h : Sys D A) {d : ℕ → ℤ} (hd : Adm A d) {r : ℕ → ℝ}
    (hs : ∀ n, r n = d n * D (n + 1) - r (n + 1)) (hr : Tendsto r atTop (𝓝 0)) (n : ℕ) :
    -D (n + 1) ≤ r n ∧ r n ≤ D n ∧ (prev d n ≠ 0 → r n ≤ D n - D (n + 1)) := by
  have key : ∀ ε > 0, -D (n + 1) - ε ≤ r n ∧ r n ≤ D n + ε ∧
      (prev d n ≠ 0 → r n ≤ D n - D (n + 1) + ε) := by
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hr) ε hε
    have hM := hN (max N n) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_lt] at hM
    have hnM : n ≤ max N n := le_max_right _ _
    generalize max N n = M at hM hnM
    induction hnM using Nat.decreasingInduction with
    | self =>
      have := h.pos M
      have := h.pos (M + 1)
      have := h.dec M
      exact ⟨by linarith, by linarith, fun _ => by linarith⟩
    | of_succ k hk ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      have e := hs k
      have p1 := h.pos (k + 1)
      have p2 := h.pos (k + 2)
      have p3 := h.dec (k + 1)
      have hrec := h.recu k
      have hnn := hd.nn k
      have hle := hd.le k
      have a1 : (1 : ℝ) ≤ A k := by exact_mod_cast h.one k
      have hrec' := h.dec k
      have hle' : (d k : ℝ) ≤ A k := by exact_mod_cast hle
      have hup := mul_le_mul_of_nonneg_right hle' p1.le
      simp only [prev] at i3
      refine ⟨?_, by linarith, fun hp => ?_⟩
      · rcases hnn.eq_or_lt with h0 | h0
        · rw [← h0] at e; push_cast at e; linarith
        · have := i3 h0.ne'
          have h1 : (1 : ℝ) ≤ d k := by exact_mod_cast h0
          have := mul_le_mul_of_nonneg_right h1 p1.le
          linarith
      · have hlt : d k < A k := lt_of_le_of_ne hle fun he => hp (hd.car k he)
        have hlt' : (d k : ℝ) + 1 ≤ A k := by exact_mod_cast hlt
        have := mul_le_mul_of_nonneg_right hlt' p1.le
        linarith
  refine ⟨le_of_forall_pos_le_add fun ε hε => ?_, le_of_forall_pos_le_add fun ε hε => ?_,
    fun hp => le_of_forall_pos_le_add fun ε hε => ?_⟩
  · linarith [(key ε hε).1]
  · exact (key ε hε).2.1
  · exact (key ε hε).2.2 hp

/-- The maximal remainder at an even place forces the forbidden tail. -/
lemma no_max {D : ℕ → ℝ} {A : ℕ → ℤ} (h : Sys D A) {d : ℕ → ℤ} (hd : Adm A d) {r : ℕ → ℝ}
    (hs : ∀ n, r n = d n * D (n + 1) - r (n + 1)) (hr : Tendsto r atTop (𝓝 0)) (m : ℕ) :
    r (2 * m) ≠ D (2 * m) := by
  intro hm
  have step : ∀ k, r (2 * k) = D (2 * k) → d (2 * k) = A (2 * k) ∧
      r (2 * (k + 1)) = D (2 * (k + 1)) := by
    intro k hk
    obtain ⟨b1, -, -⟩ := bounds h hd hs hr (2 * k + 1)
    obtain ⟨-, c2, c3⟩ := bounds h hd hs hr (2 * k + 2)
    have e := hs (2 * k)
    have e' := hs (2 * k + 1)
    have hrec := h.recu (2 * k)
    have p1 := h.pos (2 * k + 1)
    have p2 := h.pos (2 * k + 2)
    have p3 := h.pos (2 * k + 3)
    have hdA : d (2 * k) = A (2 * k) := by
      by_contra hne
      have hlt : d (2 * k) < A (2 * k) := lt_of_le_of_ne (hd.le _) hne
      have hlt' : (d (2 * k) : ℝ) + 1 ≤ A (2 * k) := by exact_mod_cast hlt
      have := mul_le_mul_of_nonneg_right hlt' p1.le
      linarith
    refine ⟨hdA, ?_⟩
    have hr1 : r (2 * k + 1) = -D (2 * k + 2) := by
      rw [hdA] at e; linarith
    show r (2 * k + 2) = D (2 * k + 2)
    have hz : d (2 * k + 1) = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ d (2 * k + 1) := by
        exact_mod_cast lt_of_le_of_ne (hd.nn _) (Ne.symm hne)
      have := mul_le_mul_of_nonneg_right h1 p2.le
      have := c3 (by simpa [prev] using hne)
      simp only [show 2 * k + 1 + 1 = 2 * k + 2 from rfl,
        show 2 * k + 2 + 1 = 2 * k + 3 from rfl] at *
      linarith
    rw [hz] at e'
    push_cast at e'
    simp only [show 2 * k + 1 + 1 = 2 * k + 2 from rfl] at *
    linarith
  have all : ∀ k, m ≤ k → r (2 * k) = D (2 * k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hm
    | succ k _ ih => exact (step k ih).2
  obtain ⟨i, hi, hne⟩ := hd.even m
  exact hne (step i (all i hi)).1

lemma no_min {D : ℕ → ℝ} {A : ℕ → ℤ} (h : Sys D A) {d : ℕ → ℤ} (hd : Adm A d) {r : ℕ → ℝ}
    (hs : ∀ n, r n = d n * D (n + 1) - r (n + 1)) (hr : Tendsto r atTop (𝓝 0)) (m : ℕ) :
    r (2 * m + 1) ≠ -D (2 * m + 2) := by
  intro hm
  have e := hs (2 * m + 1)
  obtain ⟨-, c2, c3⟩ := bounds h hd hs hr (2 * m + 2)
  have p2 := h.pos (2 * m + 2)
  have p3 := h.pos (2 * m + 3)
  simp only [show 2 * m + 1 + 1 = 2 * m + 2 from rfl,
    show 2 * m + 2 + 1 = 2 * m + 3 from rfl] at *
  by_cases hz : d (2 * m + 1) = 0
  · rw [hz] at e
    push_cast at e
    exact no_max h hd hs hr (m + 1) (show r (2 * m + 2) = D (2 * m + 2) by linarith)
  · have h1 : (1 : ℝ) ≤ d (2 * m + 1) := by
      exact_mod_cast lt_of_le_of_ne (hd.nn _) (Ne.symm hz)
    have := mul_le_mul_of_nonneg_right h1 p2.le
    have := c3 (by simpa [prev] using hz)
    linarith

/-- Two different digits at the same place with the same remainder are impossible. -/
lemma no_lt {D : ℕ → ℝ} {A : ℕ → ℤ} (h : Sys D A) {d e : ℕ → ℤ} (hd : Adm A d) (he : Adm A e)
    {r s : ℕ → ℝ} (hr : ∀ n, r n = d n * D (n + 1) - r (n + 1)) (hr0 : Tendsto r atTop (𝓝 0))
    (hs : ∀ n, s n = e n * D (n + 1) - s (n + 1)) (hs0 : Tendsto s atTop (𝓝 0))
    (n : ℕ) (hrs : r n = s n) : ¬ d n < e n := by
  intro hlt
  have hlt' : (d n : ℝ) + 1 ≤ e n := by exact_mod_cast hlt
  have h1 := hr n
  have h2 := hs n
  have p1 := h.pos (n + 1)
  have := mul_le_mul_of_nonneg_right hlt' p1.le
  obtain ⟨b1, -, -⟩ := bounds h hd hr hr0 (n + 1)
  obtain ⟨-, -, c3⟩ := bounds h he hs hs0 (n + 1)
  have hne : e n ≠ 0 := by have := hd.nn n; omega
  have c3 := c3 (by simpa [prev] using hne)
  have q1 : r (n + 1) = -D (n + 2) := by
    simp only [show n + 1 + 1 = n + 2 from rfl] at *
    linarith
  have q2 : s (n + 1) = D (n + 1) - D (n + 2) := by
    simp only [show n + 1 + 1 = n + 2 from rfl] at *
    linarith
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact no_min h hd hr hr0 m q1
  · -- the place `n + 1 = 2 m + 2` is even
    have q2 : s (2 * m + 2) = D (2 * m + 2) - D (2 * m + 3) := q2
    have f := hs (2 * m + 2)
    obtain ⟨g1, -, -⟩ := bounds h he hs hs0 (2 * m + 3)
    have hlt2 : e (2 * m + 2) < A (2 * m + 2) :=
      lt_of_le_of_ne (he.le _) fun hh => hne (by simpa [prev] using he.car _ hh)
    have hlt2' : (e (2 * m + 2) : ℝ) + 1 ≤ A (2 * m + 2) := by exact_mod_cast hlt2
    have p := h.pos (2 * m + 3)
    have := mul_le_mul_of_nonneg_right hlt2' p.le
    have hrec := h.recu (2 * m + 2)
    refine no_min h he hs hs0 (m + 1) ?_
    show s (2 * m + 3) = -D (2 * m + 4)
    simp only [show 2 * m + 2 + 1 = 2 * m + 3 from rfl, show 2 * m + 2 + 2 = 2 * m + 4 from rfl,
      show 2 * m + 3 + 1 = 2 * m + 4 from rfl] at *
    linarith

/-- The half-open range of a remainder at place `i`; `p` is the previous digit. -/
def Ran (D : ℕ → ℝ) (i : ℕ) (p : ℤ) (r : ℝ) : Prop :=
  -D (i + 1) ≤ r ∧ r ≤ D i ∧ (p ≠ 0 → r ≤ D i - D (i + 1)) ∧
  (Even i → r < D i ∧ (p ≠ 0 → r < D i - D (i + 1))) ∧ (¬ Even i → -D (i + 1) < r)

lemma step {D : ℕ → ℝ} {A : ℕ → ℤ} (h : Sys D A) (i : ℕ) (p : ℤ) (r : ℝ) (hr : Ran D i p r) :
    ∃ c : ℤ, 0 ≤ c ∧ c ≤ A i ∧ (c = A i → p = 0) ∧ Ran D (i + 1) c (c * D (i + 1) - r) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  have p1 := h.pos (i + 1)
  have p2 := h.pos (i + 2)
  have d2 := h.dec (i + 1)
  have hrec := h.recu i
  by_cases hi : Even i
  · obtain ⟨h4, h4'⟩ := h4 hi
    have hi' : ¬ Even (i + 1) := by simpa [Nat.even_add_one] using hi
    by_cases hz : r < D (i + 2)
    · refine ⟨0, le_rfl, by linarith [h.one i], fun h0 => by have := h.one i; omega, ?_⟩
      refine ⟨?_, ?_, fun hh => absurd rfl hh, fun hh => absurd hh hi', fun _ => ?_⟩ <;>
        push_cast <;> simp only [show i + 1 + 1 = i + 2 from rfl] at * <;> linarith
    · push Not at hz
      have f1 := Int.floor_le ((r - D (i + 2)) / D (i + 1))
      have f2 := Int.lt_floor_add_one ((r - D (i + 2)) / D (i + 1))
      have f0 : 0 ≤ ⌊(r - D (i + 2)) / D (i + 1)⌋ :=
        Int.floor_nonneg.2 (div_nonneg (by linarith) p1.le)
      generalize ⌊(r - D (i + 2)) / D (i + 1)⌋ = k at *
      rw [le_div_iff₀ p1] at f1
      rw [div_lt_iff₀ p1] at f2
      have u1 : k < A i := by
        have : (k : ℝ) < A i := by
          by_contra hh
          push Not at hh
          have := mul_le_mul_of_nonneg_right hh p1.le
          linarith
        exact_mod_cast this
      refine ⟨k + 1, by omega, by omega, fun he => ?_, ?_⟩
      · by_contra hp
        have h4' := h4' hp
        have he' : (A i : ℝ) = k + 1 := by exact_mod_cast he.symm
        rw [he'] at hrec
        linarith
      · refine ⟨?_, ?_, fun _ => ?_, fun hh => absurd hh hi', fun _ => ?_⟩ <;>
          push_cast <;> simp only [show i + 1 + 1 = i + 2 from rfl] at * <;> linarith
  · have h5 := h5 hi
    have hi' : Even (i + 1) := by simpa [Nat.even_add_one] using hi
    by_cases hz : r ≤ D (i + 2)
    · refine ⟨0, le_rfl, by linarith [h.one i], fun h0 => by have := h.one i; omega, ?_⟩
      refine ⟨?_, ?_, fun hh => absurd rfl hh, fun _ => ⟨?_, fun hh => absurd rfl hh⟩,
        fun hh => absurd hi' hh⟩ <;>
        push_cast <;> simp only [show i + 1 + 1 = i + 2 from rfl] at * <;> linarith
    · push Not at hz
      have f1 := Int.le_ceil ((r - D (i + 2)) / D (i + 1))
      have f2 := Int.ceil_lt_add_one ((r - D (i + 2)) / D (i + 1))
      have f0 : 0 < ⌈(r - D (i + 2)) / D (i + 1)⌉ :=
        Int.ceil_pos.2 (div_pos (by linarith) p1)
      generalize ⌈(r - D (i + 2)) / D (i + 1)⌉ = k at *
      rw [div_le_iff₀ p1] at f1
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ p1] at f2
      have u1 : k - 1 < A i := by
        have : (k : ℝ) - 1 < A i := by
          by_contra hh
          push Not at hh
          have := mul_le_mul_of_nonneg_right hh p1.le
          linarith
        exact_mod_cast this
      refine ⟨k, by omega, by omega, fun he => ?_, ?_⟩
      · by_contra hp
        have h3 := h3 hp
        rw [← he] at hrec
        linarith
      · refine ⟨?_, ?_, fun _ => ?_, fun _ => ⟨?_, fun _ => ?_⟩, fun hh => absurd hi' hh⟩ <;>
          simp only [show i + 1 + 1 = i + 2 from rfl] at * <;> linarith

theorem expansion {D : ℕ → ℝ} {A : ℕ → ℤ} (h : Sys D A) (β : ℝ) (h1 : -D 1 < β)
    (h2 : β < D 0 - D 1) :
    ∃! d : ℕ → ℤ, Adm A d ∧ Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
      (d i : ℝ) * ((-1) ^ i * D (i + 1))) atTop (𝓝 β) := by
  have sgn : ∀ {u : ℕ → ℝ}, Tendsto u atTop (𝓝 0) →
      Tendsto (fun n => (-1 : ℝ) ^ n * u n) atTop (𝓝 0) := by
    intro u hu
    rw [tendsto_zero_iff_abs_tendsto_zero] at hu ⊢
    refine hu.congr fun n => ?_
    simp [abs_mul]
  apply existsUnique_of_exists_of_unique
  · have hst := step h
    choose! F F1 F2 F3 F4 using hst
    let st : ℕ → ℤ × ℝ := fun n => Nat.rec (1, β)
      (fun n q => (F n q.1 q.2, (F n q.1 q.2 : ℝ) * D (n + 1) - q.2)) n
    have st1 : ∀ n, (st (n + 1)).1 = F n (st n).1 (st n).2 := fun n => rfl
    have st2 : ∀ n, (st (n + 1)).2 = (F n (st n).1 (st n).2 : ℝ) * D (n + 1) - (st n).2 :=
      fun n => rfl
    have hR : ∀ n, Ran D n (st n).1 (st n).2 := by
      intro n
      induction n with
      | zero =>
        have := h.pos 1
        refine ⟨h1.le, ?_, fun _ => h2.le, fun _ => ⟨?_, fun _ => h2⟩, fun _ => h1⟩
        · show β ≤ D 0
          linarith
        · show β < D 0
          linarith
      | succ n ih => exact F4 n _ _ ih
    set d : ℕ → ℤ := fun n => (st (n + 1)).1 with hdd
    set r : ℕ → ℝ := fun n => (st n).2 with hrr
    have hs : ∀ n, r n = d n * D (n + 1) - r (n + 1) := by
      intro n
      show (st n).2 = ((st (n + 1)).1 : ℝ) * D (n + 1) - (st (n + 1)).2
      rw [st2, st1]; ring
    have hprev : ∀ n, prev d n = (st n).1 := by
      intro n; cases n <;> rfl
    have hr0 : Tendsto r atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) h.lim
      rw [Real.norm_eq_abs, abs_le]
      have := h.dec n
      exact ⟨by linarith [(hR n).1], (hR n).2.1⟩
    have hcar : ∀ i, d i = A i → prev d i = 0 := fun i hi => by
      rw [hprev]; exact F3 i _ _ (hR i) hi
    refine ⟨d, ⟨fun i => F1 i _ _ (hR i), fun i => F2 i _ _ (hR i), hcar, ?_⟩, ?_⟩
    · intro N
      by_contra hcon
      push Not at hcon
      have hgap : ∀ k, N ≤ k → D (2 * k) - r (2 * k) = D (2 * N) - r (2 * N) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => rfl
        | succ k hk ih =>
          rw [← ih]
          have e1 := hs (2 * k)
          have e2 := hs (2 * k + 1)
          have hz : d (2 * k + 1) = 0 := hcar (2 * k + 2) (hcon (k + 1) (by omega))
          rw [hcon k hk] at e1
          rw [hz] at e2
          have hrec := h.recu (2 * k)
          show D (2 * k + 2) - r (2 * k + 2) = _
          push_cast at e2
          simp only [show 2 * k + 1 + 1 = 2 * k + 2 from rfl] at *
          linarith
      have hpos : 0 < D (2 * N) - r (2 * N) := by
        have := ((hR (2 * N)).2.2.2.1 (even_two_mul N)).1
        exact sub_pos.2 this
      have hl : Tendsto (fun k => D (2 * k) - r (2 * k)) atTop (𝓝 (0 - 0)) :=
        (h.lim.sub hr0).comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
      have hc : Tendsto (fun k => D (2 * k) - r (2 * k)) atTop (𝓝 (D (2 * N) - r (2 * N))) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop N] with k hk using (hgap k hk).symm)
      have := tendsto_nhds_unique hl hc
      linarith
    · have := (sgn hr0).const_sub β
      rw [sub_zero] at this
      refine this.congr fun n => ?_
      exact (sum_rem D d β r rfl hs n).symm
  · rintro d e ⟨hd, hds⟩ ⟨he, hes⟩
    have mk : ∀ c : ℕ → ℤ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
        (c i : ℝ) * ((-1) ^ i * D (i + 1))) atTop (𝓝 β) →
        ∃ r : ℕ → ℝ, r 0 = β ∧ (∀ n, r n = c n * D (n + 1) - r (n + 1)) ∧
          Tendsto r atTop (𝓝 0) := by
      intro c hc
      refine ⟨fun n => (-1) ^ n * (β - ∑ i ∈ Finset.range n,
        (c i : ℝ) * ((-1) ^ i * D (i + 1))), by simp, fun n => ?_, ?_⟩
      · simp only [Finset.sum_range_succ, pow_succ]
        have : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
        linear_combination ((c n : ℝ) * D (n + 1)) * this
      · apply sgn
        have := hc.const_sub β
        rwa [sub_self] at this
    obtain ⟨r, r0, hr, hr0⟩ := mk d hds
    obtain ⟨s, s0, hs, hs0⟩ := mk e hes
    have main : ∀ n, r n = s n := by
      intro n
      induction n with
      | zero => rw [r0, s0]
      | succ n ih =>
        have x1 := no_lt h hd he hr hr0 hs hs0 n ih
        have x2 := no_lt h he hd hs hs0 hr hr0 n ih.symm
        have x : d n = e n := by omega
        have := hr n
        have := hs n
        rw [x] at *
        linarith
    funext n
    have x1 := no_lt h hd he hr hr0 hs hs0 n (main n)
    have x2 := no_lt h he hd hs hs0 hr hr0 n (main n).symm
    omega

/-! ### Continued fractions -/

open OMA.S_mo_181963_c2

lemma irr_quot {α : ℝ} (hα : Irrational α) : Irrational (1 / Int.fract α) := by
  rw [one_div, irrational_inv_iff]
  exact hα.sub_intCast ⌊α⌋

lemma fract_pos' {α : ℝ} (hα : Irrational α) : 0 < Int.fract α :=
  Int.fract_pos.2 fun h => hα.ne_int _ h

lemma one_lt_quot {α : ℝ} (hα : Irrational α) : 1 < 1 / Int.fract α :=
  (one_lt_div (fract_pos' hα)).2 (Int.fract_lt_one α)

lemma cq_shift (α : ℝ) (n : ℕ) :
    completeQuotient α (n + 1) = completeQuotient (1 / Int.fract α) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [completeQuotient, ih]; rfl

lemma cq_irr {α : ℝ} (hα : Irrational α) (n : ℕ) : Irrational (completeQuotient α n) := by
  induction n with
  | zero => exact hα
  | succ n ih => exact irr_quot ih

lemma conv_pos (n : ℕ) : ∀ α : ℝ, Irrational α → 1 < α → 0 < Real.convergent α n := by
  induction n with
  | zero =>
    intro α _ h1
    rw [Real.convergent_zero]
    exact_mod_cast Int.floor_pos.2 h1.le
  | succ n ih =>
    intro α hα h1
    rw [Real.convergent_succ]
    have h2 := ih _ (irr_quot hα) (one_lt_quot hα)
    rw [one_div] at h2
    have h3 : (0 : ℚ) < ⌊α⌋ := by exact_mod_cast Int.floor_pos.2 h1.le
    positivity

lemma theta_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    θ α (n + 1) = -Int.fract α * θ (1 / Int.fract α) n := by
  have hc := conv_pos n _ (irr_quot hα) (one_lt_quot hα)
  have hf := fract_pos' hα
  unfold θ
  rw [Real.convergent_succ, ← one_div (Int.fract α)]
  generalize Real.convergent (1 / Int.fract α) n = c at hc
  have hn : 0 < c.num := Rat.num_pos.2 hc
  have hcop : Nat.Coprime (⌊α⌋ * c.num + c.den).natAbs c.num.natAbs := by
    rw [← Int.isCoprime_iff_nat_coprime]
    have h0 : IsCoprime (c.den : ℤ) c.num := by
      rw [Int.isCoprime_iff_nat_coprime]
      simpa using c.reduced.symm
    have := h0.add_mul_right_left ⌊α⌋
    rwa [add_comm] at this
  have hE : (⌊α⌋ : ℚ) + c⁻¹ = ((⌊α⌋ * c.num + c.den : ℤ) : ℚ) / (c.num : ℚ) := by
    have hq : (c.num : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have : c⁻¹ = (c.den : ℚ) / c.num := by
      conv_lhs => rw [← Rat.num_div_den c]
      rw [inv_div]
    rw [this]; push_cast; field_simp
  have e1 := Rat.num_div_eq_of_coprime hn hcop
  have e2 := Rat.den_div_eq_of_coprime hn hcop
  rw [hE, e1]
  have e2' : (((((⌊α⌋ * c.num + c.den : ℤ) : ℚ) / (c.num : ℚ)).den : ℤ) : ℝ) = (c.num : ℝ) := by
    exact_mod_cast e2
  rw [Int.cast_natCast] at e2'
  rw [e2']
  have hfl : α = ⌊α⌋ + Int.fract α := (Int.floor_add_fract α).symm
  have hne : Int.fract α ≠ 0 := hf.ne'
  push_cast
  field_simp
  linear_combination (c.num : ℝ) * hfl

noncomputable def Dn (α : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, Int.fract (completeQuotient α i)

lemma theta_eq (n : ℕ) : ∀ α : ℝ, Irrational α → θ α n = (-1) ^ n * Dn α (n + 1) := by
  induction n with
  | zero =>
    intro α _
    simp [θ, Dn, completeQuotient, Int.self_sub_floor]
  | succ n ih =>
    intro α hα
    rw [theta_succ hα, ih _ (irr_quot hα)]
    have : Dn α (n + 1 + 1) = Dn (1 / Int.fract α) (n + 1) * Int.fract α := by
      unfold Dn
      rw [Finset.prod_range_succ']
      simp only [cq_shift]
      rfl
    rw [this, pow_succ]; ring

lemma sys {α : ℝ} (hα : Irrational α) : Sys (Dn α) (fun n => a α (n + 1)) := by
  have hp : ∀ n, 0 < Dn α n := fun n =>
    Finset.prod_pos fun i _ => fract_pos' (cq_irr hα i)
  have hs : ∀ n, Dn α (n + 1) = Dn α n * Int.fract (completeQuotient α n) := fun n =>
    Finset.prod_range_succ _ _
  refine ⟨hp, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · rw [hs]
    exact mul_lt_of_lt_one_right (hp n) (Int.fract_lt_one _)
  · exact Int.floor_pos.2 (one_lt_quot (cq_irr hα n)).le
  · have h1 := hs (n + 1)
    have h2 : Int.fract (completeQuotient α (n + 1)) =
        1 / Int.fract (completeQuotient α n) - a α (n + 1) := rfl
    have hne := (fract_pos' (cq_irr hα n)).ne'
    show Dn α n = a α (n + 1) * Dn α (n + 1) + Dn α (n + 1 + 1)
    rw [h1, h2, hs n]
    field_simp
    ring

lemma adm_iff (α : ℝ) (d : ℕ → ℤ) : IsAdmissible α d ↔ Adm (fun n => a α (n + 1)) d := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_, fun i hi => ?_, fun N => ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact h.zero.1
      · exact (h.pos i hi).1
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact h.zero.2.le
      · exact (h.pos i hi).2
    · cases i with
      | zero => exact absurd hi h.zero.2.ne
      | succ i => exact h.carry (i + 1) (Nat.succ_pos i) hi
    · obtain ⟨i, hi, hN⟩ := h.even.exists_gt N
      exact ⟨i, hN.le, hi⟩
  · intro h
    refine ⟨⟨h.nn 0, lt_of_le_of_ne (h.le 0) fun h0 => ?_⟩, fun i _ => ⟨h.nn i, h.le i⟩,
      fun i hi he => ?_, ?_⟩
    · exact one_ne_zero (h.car 0 h0)
    · cases i with
      | zero => exact absurd hi (lt_irrefl 0)
      | succ i => exact h.car (i + 1) he
    · rw [Set.infinite_iff_exists_gt]
      intro N
      obtain ⟨i, hi, hne⟩ := h.even (N + 1)
      exact ⟨i, hne, hi⟩

end OMA.P_mo_181963_c2

open OMA.P_mo_181963_c2 OMA.S_mo_181963_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_181963_c2.main := by
  intro α hα β hβ
  have h0 : Dn α 0 = 1 := by simp [Dn]
  have h1 : Dn α 1 = Int.fract α := by simp [Dn, completeQuotient]
  have := expansion (sys hα) β (by rw [h1]; exact hβ.1) (by rw [h0, h1]; linarith [hβ.2])
  simpa only [adm_iff, theta_eq _ α hα] using this
