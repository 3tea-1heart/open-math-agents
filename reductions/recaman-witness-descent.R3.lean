import OMAStatements.S_recaman_witness_descent

-- Credit: @PythonProgrammer77
-- Uses: #3208368 (suffix areas), #3129679 and reduction R1 (dip keys).
-- Related arguments for counts, free_mono and last_shape are in R1 by @Hiphex.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/recaman-witness-descent.R1.lean
namespace OMA.R_recaman_witness_descent_R3

open OMA.S_recaman_witness_descent Finset

/- All three remaining tests are on prefixes ending at a weak record with
one or two unused descents. The prefix is already safe and has nonnegative
areas into every previous tie. No assumptions on the future walk are needed. -/

/-- With one spare descent, a straight drop of at least two levels
from a record cannot end at a witnessed departure. -/
def H1 : Prop :=
  ∀ (u : ℕ → ℤ), IsWalk u → ∀ s : ℕ,
    (∀ i ≤ s, W u i ≤ D u i) →
    (∀ i ≤ s, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j)) →
    (∀ i ≤ s, u i ≤ u s) → D u s = W u s + 1 →
    ∀ t, s+2 ≤ t → (∀ k, s ≤ k → k < t → u (k+1) = u k - 1) → ¬HasWitness u t

/-- At slack one, exclude the area enabling a mark after a down-up pair.
If the bottom of that dip can be marked, four departures averaging the
current height must suffice to compensate every earlier suffix deficit. -/
def H2 : Prop :=
  ∀ (u : ℕ → ℤ), IsWalk u → ∀ s : ℕ,
    (∀ i ≤ s, W u i ≤ D u i) →
    (∀ i ≤ s, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j)) →
    (∀ i ≤ s, u i ≤ u s) → D u s = W u s + 1 →
    (¬∃ j < s, u j = u s - 1 ∧ ∑ k ∈ Ico j s, (u k - u j) = -2) ∧
    ((∃ j < s, u j = u s - 2 ∧ ∑ k ∈ Ico j s, (u k - u j) = -3) →
      ∀ j < s, 0 ≤ (∑ k ∈ Ico j s, (u k - u j)) + 4 * (u s - u j))

/-- With two spare descents, the two dip marks cannot occur together. -/
def H3 : Prop :=
  ∀ (u : ℕ → ℤ), IsWalk u → ∀ s : ℕ,
    (∀ i ≤ s, W u i ≤ D u i) →
    (∀ i ≤ s, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j)) →
    (∀ i ≤ s, u i ≤ u s) → D u s = W u s + 2 →
    (∃ j < s, u j = u s - 2 ∧ ∑ k ∈ Ico j s, (u k - u j) = -3) →
    ¬∃ j < s, u j = u s - 1 ∧ ∑ k ∈ Ico j s, (u k - u j) = -2

variable {u : ℕ → ℤ}

lemma counts (t : ℕ) :
    W u (t+1) = W u t + (if u (t+1) = u t + 1 ∧ HasWitness u t then 1 else 0) ∧
    D u (t+1) = D u t + (if u (t+1) = u t - 1 then 1 else 0) := by
  classical
  unfold W D
  simp only [range_add_one, filter_insert]
  constructor <;> split <;> simp_all

/-- Height plus unused descents counts the rises without a witness, up to translation. -/
lemma free_mono (hu : IsWalk u) :
    Monotone (fun i => u i + D u i - W u i) := by
  apply monotone_nat_of_le_succ
  intro i
  have ⟨h, d⟩ := counts (u := u) i
  have step := hu i
  split_ifs at h d <;> omega

lemma free_gain {i : ℕ} (h : u (i+1) = u i + 1)
    (nw : ¬HasWitness u i) :
    u i + D u i - W u i < u (i+1) + D u (i+1) - W u (i+1) := by
  have ⟨w, d⟩ := counts (u := u) i
  rw [if_neg (fun a => nw a.2)] at w
  omega

lemma crossing (hu : IsWalk u) {s n : ℕ} {y : ℤ}
    (hsn : s ≤ n) (hs : u s ≤ y) (hn : y < u n) :
    ∃ t, s ≤ t ∧ t < n ∧ u t = y ∧ u (t+1) = y + 1 := by
  induction n with
  | zero =>
    have : s = 0 := by omega
    subst s
    omega
  | succ n ih =>
    have sn : s ≤ n := by
      by_contra! h
      have : s = n + 1 := by omega
      rw [this] at hs
      omega
    by_cases hy : y < u n
    · obtain ⟨t, a, b, c, d⟩ := ih sn hy
      exact ⟨t, a, by omega, c, d⟩
    have := hu n
    exact ⟨n, sn, by omega, by omega, by omega⟩

/-- A witness below the bottom two departure levels would need negative area
even though its whole interval after r lies at or above the witness's height. -/
lemma low_free {r n i : ℕ} {y : ℤ}
    (ar : ∀ j < r, 0 ≤ ∑ k ∈ Ico j r, (u k - u j))
    (bot : ∀ k, r ≤ k → k ≤ n → y ≤ u k)
    (ri : r ≤ i) (hin : i ≤ n) (low : u i ≤ y + 1) : ¬HasWitness u i := by
  rintro ⟨s, si, us, h⟩
  have tail : ∀ a, r ≤ a → 0 ≤ ∑ k ∈ Ico a i, (u k - u s) := by
    intro a ra
    apply sum_nonneg
    intro k hk
    obtain ⟨ak, ki⟩ := mem_Ico.mp hk
    have := bot k (by omega) (by omega)
    omega
  by_cases sr : s < r
  · rw [← sum_Ico_consecutive _ sr.le ri] at h
    have := ar s sr
    have := tail r le_rfl
    omega
  · have := tail s (by omega)
    omega

lemma gain_two (hu : IsWalk u) {r n : ℕ} (rn : r < n)
    (tr : W u r = D u r) (tn : W u n = D u n)
    (ar : ∀ j < r, 0 ≤ ∑ k ∈ Ico j r, (u k - u j))
    (fall : u (r+1) = u r - 1) :
    u r + 2 ≤ u n := by
  obtain ⟨v, hv, min⟩ := exists_min_image (Icc r n) u ⟨r, mem_Icc.mpr ⟨le_rfl, rn.le⟩⟩
  obtain ⟨rv, vn⟩ := mem_Icc.mp hv
  have bot : ∀ k, r ≤ k → k ≤ n → u v ≤ u k :=
    fun k lo hi => min k (mem_Icc.mpr ⟨lo, hi⟩)
  have small := bot (r+1) (by omega) (by omega)
  have m : ∀ {i j : ℕ}, i ≤ j → u i + D u i - W u i ≤ u j + D u j - W u j :=
    fun h => free_mono hu h
  have a := m rn.le
  obtain ⟨i, vi, hi, ui, up⟩ := crossing hu vn le_rfl (show u v < u n by omega)
  have b := m (show r ≤ i by omega)
  have c := free_gain (u := u) (i := i) (by omega) (low_free ar bot (by omega) hi.le (by omega))
  have d := m (show i+1 ≤ n by omega)
  obtain ⟨j, ij, hj, uj, up'⟩ := crossing hu (show i+1 ≤ n by omega)
    (show u (i+1) ≤ u v + 1 by omega) (by omega)
  have e := m ij
  have f := free_gain (i := j) (u := u) (by omega) (low_free ar bot (by omega) hj.le (by omega))
  have g := m (show j+1 ≤ n by omega)
  omega

/-- If the witnessed departure is a new record, its witness interval must
be exactly the three steps down, up, up. -/
lemma last_shape (hu : IsWalk u) {s t : ℕ} (st : s < t)
    (hw : WitnessCond u s t) (recT : ∀ j < t, u j < u t) :
    t = s+3 ∧ u (s+1) = u s-1 ∧ u (s+2) = u s := by
  obtain ⟨h, a⟩ := hw
  have hs : s+1 < t := by
    by_contra! h'
    have : t = s + 1 := by omega
    rw [this, sum_Ico_succ_top le_rfl] at a
    simp at a
  have h1 := recT (s+1) hs
  have step := hu s
  have h2 : u (s+2) = u (s+1) + 1 ∨ u (s+2) = u (s+1) - 1 := hu (s+1)
  have ht : s+2 < t := by
    by_contra! h'
    have : t = s + 2 := by omega
    rw [this] at h
    omega
  have z : ∑ k ∈ Ico (s+2) t, (u k - u s) = 0 := by
    rw [← sum_Ico_consecutive _ (show s ≤ s+2 by omega) ht.le,
      sum_Ico_succ_top (show s ≤ s+1 by omega), sum_Ico_succ_top le_rfl] at a
    simp only [Ico_self, sum_empty] at a
    omega
  have zz := (sum_eq_zero_iff_of_nonpos (f := fun k => u k - u s)
    (s := Ico (s+2) t) (by
      intro k hk
      have := recT k (mem_Ico.mp hk).2
      omega)).mp z
  have he := zz (s+2) (mem_Ico.mpr ⟨le_rfl, ht⟩)
  have : t ≤ s+3 := by
    by_contra! gt
    have := zz (s+3) (mem_Ico.mpr ⟨by omega, gt⟩)
    have h3 : u (s+3) = u (s+2) + 1 ∨ u (s+3) = u (s+2) - 1 := hu (s+2)
    omega
  omega

lemma bottom_key {s : ℕ} (down : u (s+1) = u s - 1)
    (hw : HasWitness u (s+1)) :
    ∃ j < s, u j = u s - 2 ∧ ∑ k ∈ Ico j s, (u k - u j) = -3 := by
  obtain ⟨j, hj, h, a⟩ := hw
  have js : j < s := by
    by_contra! h'
    have : j = s := by omega
    subst j
    omega
  rw [sum_Ico_succ_top js.le] at a
  exact ⟨j, js, by omega, by omega⟩

lemma return_key {s : ℕ} (down : u (s+1) = u s - 1) (up : u (s+2) = u s)
    (hw : HasWitness u (s+2)) :
    ∃ j < s, u j = u s - 1 ∧ ∑ k ∈ Ico j s, (u k - u j) = -2 := by
  obtain ⟨j, hj, h, a⟩ := hw
  have js : j < s := by
    by_contra! h'
    rcases (show j = s ∨ j = s+1 by omega) with e|e
    · rw [e] at h
      omega
    · rw [e, sum_Ico_succ_top le_rfl] at a
      simp at a
  rw [sum_Ico_succ_top (show j ≤ s+1 by omega), sum_Ico_succ_top js.le] at a
  exact ⟨j, js, by omega, by omega⟩

lemma repeat_impossible (h₁ : H1) (h₂ : H2) (hu : IsWalk u) {s t : ℕ}
    (safe : ∀ i ≤ s, W u i ≤ D u i)
    (good : ∀ i ≤ s, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j))
    (peak : ∀ i ≤ s, u i ≤ u s) (b : D u s = W u s + 1)
    (st : s < t) (ret : u t = u s) (mid : ∀ i, s < i → i < t → u i < u s)
    (marks : ∀ i, s ≤ i → i < t → u (i+1) = u i + 1 → HasWitness u i)
    (hw : HasWitness u t) : False := by
  have step := hu s
  have lt : s+1 < t := by
    by_contra! h
    rw [show t = s+1 by omega] at ret
    omega
  have := mid (s+1) (by omega) lt
  have down : u (s+1) = u s - 1 := by omega
  by_cases short : t = s+2
  · subst t
    exact (h₂ u hu s safe good peak b).1 (return_key down ret hw)
  have falling : ∀ i, s ≤ i → i < t → u (i+1) = u i - 1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro lo hi
      rcases hu i with rise | fall
      · by_cases ii : i ≤ s+1
        · have eq : i = s+1 := by
            by_contra! h
            rw [show i = s by omega] at rise
            omega
          rw [eq] at rise
          have below := mid (s+1+1) (by omega) (by omega)
          omega
        exact (h₁ u hu s safe good peak b i (by omega)
          (fun k sk ki => ih k ki sk (by omega)) (marks i lo hi rise)).elim
      · exact fall
  obtain ⟨k, hk, kt, _, rise⟩ := crossing hu lt.le le_rfl (show u (s+1) < u t by omega)
  have := falling k (by omega) kt
  omega

lemma last_four (h₂ : H2) (h₃ : H3) (hu : IsWalk u) {s : ℕ}
    (safe : ∀ i ≤ s, W u i ≤ D u i)
    (good : ∀ i ≤ s, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j))
    (peak : ∀ i ≤ s, u i ≤ u s)
    (down : u (s+1) = u s - 1) (up : u (s+2) = u s) (up' : u (s+3) = u s+1)
    (b : D u (s+3) = W u (s+3) + 1) :
    ∀ j < s+4, 0 ≤ ∑ k ∈ Ico j (s+4), (u k - u j) := by
  have comp : ∀ j < s, 0 ≤ (∑ k ∈ Ico j s, (u k - u j)) + 4 * (u s - u j) := by
    have ok := safe s le_rfl
    by_cases tr : W u s = D u s
    · intro j js
      have := good s le_rfl tr j js
      have := peak j js.le
      omega
    have ⟨w0, d0⟩ := counts (u := u) s
    have ⟨w1, d1⟩ := counts (u := u) (s+1)
    have ⟨w2, d2⟩ := counts (u := u) (s+2)
    rw [if_neg (fun h => (show u (s+1) ≠ u s + 1 by omega) h.1)] at w0
    rw [if_pos down] at d0
    rw [show s+1+1 = s+2 from rfl, if_neg (by omega)] at d1
    rw [show s+2+1 = s+3 from rfl, if_neg (by omega)] at d2
    simp only [show s+1+1 = s+2 from rfl, and_iff_right (show u (s+2) = u (s+1) + 1 by omega)] at w1
    simp only [show s+2+1 = s+3 from rfl, and_iff_right (show u (s+3) = u (s+2) + 1 by omega)] at w2
    have bnd : D u s ≤ W u s + 2 := by
      split_ifs at w1 w2 <;> omega
    by_cases b1 : D u s = W u s + 1
    · obtain ⟨noB, enough⟩ := h₂ u hu s safe good peak b1
      have no : ¬HasWitness u (s+2) := fun w => noB (return_key down up w)
      apply enough
      apply bottom_key down
      by_contra h
      split_ifs at w1 w2
      omega
    have both : HasWitness u (s+1) ∧ HasWitness u (s+2) := by
      split_ifs at w1 w2 <;> first | exact ⟨by assumption, by assumption⟩ | omega
    exact (h₃ u hu s safe good peak (by omega)
      (bottom_key down both.1) (return_key down up both.2)).elim
  intro j hj
  by_cases js : j < s
  · rw [sum_Ico_succ_top (show j ≤ s+3 by omega), sum_Ico_succ_top (show j ≤ s+2 by omega),
        sum_Ico_succ_top (show j ≤ s+1 by omega), sum_Ico_succ_top js.le]
    have := comp j js
    omega
  rcases (show j = s ∨ j = s+1 ∨ j = s+2 ∨ j = s+3 by omega) with e|e|e|e <;> subst j
  · rw [sum_Ico_succ_top (show s ≤ s+3 by omega),
        sum_Ico_succ_top (show s ≤ s+2 by omega),
        sum_Ico_succ_top (show s ≤ s+1 by omega),
        sum_Ico_succ_top le_rfl,
        Ico_self, sum_empty]
    omega
  · rw [sum_Ico_succ_top (show s+1 ≤ s+3 by omega),
        sum_Ico_succ_top (show s+1 ≤ s+2 by omega),
        sum_Ico_succ_top le_rfl,
        Ico_self, sum_empty]
    omega
  · rw [sum_Ico_succ_top (show s+2 ≤ s+3 by omega),
        sum_Ico_succ_top le_rfl,
        Ico_self, sum_empty]
    omega
  · rw [sum_Ico_succ_top le_rfl,
        Ico_self, sum_empty]
    omega

lemma no_mark_of_tie {t : ℕ}
    (good : ∀ j < t, 0 ≤ ∑ k ∈ Ico j t, (u k - u j)) : ¬HasWitness u t := by
  rintro ⟨j, hj, _, a⟩
  have := good j hj
  omega

lemma score (hu : IsWalk u) {i j : ℕ} (h : i ≤ j) :
    u i + D u i - W u i ≤ u j + D u j - W u j := free_mono hu h

/-- When the last step closes a gap of one, its starting height is a weak record.
This is where the two compulsory rises from the low levels enter. -/
lemma penultimate (hu : IsWalk u) {t : ℕ}
    (safe : ∀ i ≤ t, W u i ≤ D u i)
    (good : ∀ i ≤ t, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j))
    (b : D u t = W u t + 1) (rise : u (t+1) = u t + 1)
    (tie : W u (t+1) = D u (t+1)) :
    ∀ i ≤ t, u i ≤ u t := by
  let r := Nat.findGreatest (fun i => W u i = D u i) t
  have rt : r ≤ t := Nat.findGreatest_le _
  have tr : W u r = D u r :=
    Nat.findGreatest_spec (P := fun i => W u i = D u i) (Nat.zero_le t) (by simp [W, D])
  have lt : r < t := by
    by_contra! h
    rw [show r = t by omega] at tr
    omega
  have pos : ∀ i, r < i → i ≤ t → W u i < D u i := by
    intro i ri it
    have := Nat.findGreatest_is_greatest (P := fun i => W u i = D u i) ri it
    exact lt_of_le_of_ne (safe i it) this
  have ar := good r rt tr
  have down : u (r+1) = u r - 1 := by
    rcases hu r with up | down
    · have ⟨w, d⟩ := counts (u := u) r
      have := pos (r+1) (by omega) (by omega)
      rw [if_neg (by omega)] at d
      omega
    · exact down
  have gain := gain_two hu (show r < t+1 by omega) tr tie ar down
  intro i it
  by_cases ir : i ≤ r
  · have := score hu ir
    have := safe i it
    omega
  have := pos i (by omega) it
  have := score hu it
  omega

lemma closing_area (h₁ : H1) (h₂ : H2) (h₃ : H3) (hu : IsWalk u) {t : ℕ}
    (safe : ∀ i ≤ t, W u i ≤ D u i)
    (good : ∀ i ≤ t, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j))
    (b : D u t = W u t + 1) (rise : u (t+1) = u t + 1) (hw : HasWitness u t)
    (tie : W u (t+1) = D u (t+1)) :
    ∀ j < t+1, 0 ≤ ∑ k ∈ Ico j (t+1), (u k - u j) := by
  have weak := penultimate hu safe good b rise tie
  have strict : ∀ i < t, u i < u t := by
    intro i it
    by_contra! big
    let s := Nat.findGreatest (fun k => u k = u t) (t-1)
    have eq : u s = u t :=
      Nat.findGreatest_spec (P := fun k => u k = u t) (show i ≤ t-1 by omega)
        (le_antisymm (weak i it.le) big)
    have bound : s ≤ t-1 := Nat.findGreatest_le _
    have st : s < t := by omega
    have bs : D u s = W u s + 1 := by
      have := score hu st.le
      have := safe s st.le
      by_contra bad
      have tr : W u s = D u s := by omega
      have down : u (s+1) = u s - 1 := by
        have := weak (s+1) (by omega)
        have := hu s
        omega
      have := gain_two hu (show s < t+1 by omega) tr tie (good s st.le tr) down
      omega
    apply repeat_impossible h₁ h₂ hu (s := s)
      (fun k hk => safe k (by omega)) (fun k hk => good k (by omega))
      (fun k hk => by rw [eq]; exact weak k (by omega)) bs st eq.symm _ _ hw
    · intro k sk kt
      have ne := Nat.findGreatest_is_greatest (P := fun k => u k = u t) sk
        (show k ≤ t-1 by omega)
      have := weak k kt.le
      omega
    · intro k sk kt up
      by_contra no
      have := free_gain up no
      have := score hu sk
      have := score hu (show k+1 ≤ t by omega)
      omega
  obtain ⟨s, st, wit⟩ := hw
  have us := wit.1
  obtain ⟨e, down, up⟩ := last_shape hu st wit strict
  subst t
  exact last_four h₂ h₃ hu (fun k hk => safe k (by omega))
    (fun k hk => good k (by omega)) (fun k hk => by
      have := strict k (by omega)
      omega) down up us b

/-- Simultaneously control the count and all signed areas into a tie. -/
lemma invariant (h₁ : H1) (h₂ : H2) (h₃ : H3) (hu : IsWalk u) (n : ℕ) :
    W u n ≤ D u n ∧ (W u n = D u n → ∀ j < n, 0 ≤ ∑ k ∈ Ico j n, (u k - u j)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [W, D]
    | succ t =>
      have safe : ∀ i ≤ t, W u i ≤ D u i := fun i hi => (ih i (by omega)).1
      have good : ∀ i ≤ t, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j) :=
        fun i hi => (ih i (by omega)).2
      have ok := safe t le_rfl
      have ⟨w, d⟩ := counts (u := u) t
      rcases hu t with up | down
      · rw [if_neg (by omega)] at d
        by_cases hw : HasWitness u t
        · rw [if_pos ⟨up, hw⟩] at w
          have nt : W u t ≠ D u t := fun tr => no_mark_of_tie (good t le_rfl tr) hw
          exact ⟨by omega, fun tie => closing_area h₁ h₂ h₃ hu safe good (by omega) up hw tie⟩
        rw [if_neg (fun a => hw a.2)] at w
        refine ⟨by omega, ?_⟩
        intro tie j hj
        have tr : W u t = D u t := by omega
        rw [sum_Ico_succ_top (show j ≤ t by omega)]
        by_cases jt : j < t
        · have := good t le_rfl tr j jt
          have := score hu jt.le
          have := safe j jt.le
          omega
        rw [show j = t by omega]
        simp
      · rw [if_pos down] at d
        rw [if_neg (fun h => (show u (t+1) ≠ u t + 1 by omega) h.1)] at w
        exact ⟨by omega, fun tie => by omega⟩

/- Unconditional application to the sharpness question in Chardine §7.1.
The area condition passes through both sharp blocks, and the strict
record prevents extra marks at departures above the old record. -/

lemma block_area {r L : ℕ}
    (prev : ∀ j < r, u j < u r ∧ 0 ≤ ∑ k ∈ Ico j r, (u k - u j))
    (inside : ∀ i < L, u (r+i) < u (r+L) ∧
      0 ≤ ∑ k ∈ Ico (r+i) (r+L), (u k - u (r+i))) (pos : 0 < L) :
    ∀ j < r+L, u j < u (r+L) ∧ 0 ≤ ∑ k ∈ Ico j (r+L), (u k - u j) := by
  intro j hj
  by_cases jr : j < r
  · have ⟨low, area⟩ := prev j jr
    have ⟨higher, area'⟩ := inside 0 pos
    simp only [Nat.add_zero] at higher area'
    refine ⟨low.trans higher, ?_⟩
    rw [← sum_Ico_consecutive _ jr.le (show r ≤ r+L by omega)]
    apply add_nonneg area
    apply area'.trans
    exact sum_le_sum fun i _ => by omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt jr)
  exact inside i (by omega)

lemma sharp_short {r : ℕ} (tie : W u r = D u r)
    (prev : ∀ j < r, u j < u r ∧ 0 ≤ ∑ k ∈ Ico j r, (u k - u j))
    (h1 : u (r+1) = u r - 1) (h2 : u (r+2) = u r)
    (h3 : u (r+3) = u r + 1) (h4 : u (r+4) = u r + 2) :
    W u (r+4) = D u (r+4) ∧
    ∀ j < r+4, u j < u (r+4) ∧ 0 ≤ ∑ k ∈ Ico j (r+4), (u k - u j) := by
  have bot : ∀ k, r ≤ k → k ≤ r+4 → u r - 1 ≤ u k := by
    intro k rk kr
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le rk
    have hi : i ≤ 4 := by omega
    interval_cases i <;> simp only [Nat.add_zero, h1, h2, h3, h4] <;> omega
  have low {i : ℕ} := low_free (i := i) (fun j hj => (prev j hj).2) bot
  have f1 : ¬HasWitness u (r+1) := low (by omega) (by omega) (by omega)
  have f2 : ¬HasWitness u (r+2) := low (by omega) (by omega) (by omega)
  have m3 : HasWitness u (r+3) := by
    refine ⟨r, by omega, h3, ?_⟩
    simp only [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_range_succ, range_zero,
      sum_empty, Nat.add_zero, h1, h2]
    omega
  constructor
  · have a := counts (u := u) r
    have b := counts (u := u) (r+1)
    have c := counts (u := u) (r+2)
    have d := counts (u := u) (r+3)
    simp [Nat.add_assoc, f1, f2, m3, h1, h2, h3, h4] at a b c d
    simp (disch := omega) only [if_pos, if_neg] at a b c d
    omega
  · apply block_area prev _ (by decide)
    intro i hi
    interval_cases i <;>
      simp only [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Nat.add_sub_add_left, Nat.reduceSub, sum_range_succ,
        range_zero, sum_empty, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, h1, h2, h3, h4] <;>
      omega

set_option maxHeartbeats 1200000 in
lemma sharp_long {r : ℕ} (tie : W u r = D u r)
    (prev : ∀ j < r, u j < u r ∧ 0 ≤ ∑ k ∈ Ico j r, (u k - u j))
    (h1 : u (r+1) = u r - 1) (h2 : u (r+2) = u r - 2)
    (h3 : u (r+3) = u r - 1) (h4 : u (r+4) = u r)
    (h5 : u (r+5) = u r + 1) (h6 : u (r+6) = u r + 2)
    (h7 : u (r+7) = u r + 1) (h8 : u (r+8) = u r + 2)
    (h9 : u (r+9) = u r + 3) (h10 : u (r+10) = u r + 4) :
    W u (r+10) = D u (r+10) ∧
    ∀ j < r+10, u j < u (r+10) ∧ 0 ≤ ∑ k ∈ Ico j (r+10), (u k - u j) := by
  have bot : ∀ k, r ≤ k → k ≤ r+3 → u r - 2 ≤ u k := by
    intro k rk kr
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le rk
    have hi : i ≤ 3 := by omega
    interval_cases i <;> simp only [Nat.add_zero, h1, h2, h3] <;> omega
  have low {i : ℕ} := low_free (i := i) (fun j hj => (prev j hj).2) bot
  have f2 : ¬HasWitness u (r+2) := low (by omega) (by omega) (by omega)
  have f3 : ¬HasWitness u (r+3) := low (by omega) (by omega) (by omega)
  have f5 : ¬HasWitness u (r+5) := by
    rintro ⟨j, hj, e, a⟩
    have jr : r ≤ j := by
      by_contra! lt
      have := (prev j lt).1
      omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le jr
    have hi : i < 5 := by omega
    interval_cases i <;>
      simp only [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Nat.add_sub_add_left,
        Nat.reduceSub, sum_range_succ, range_zero, sum_empty, Nat.add_assoc, Nat.reduceAdd,
        Nat.add_zero, h1, h2, h3, h4] at e a <;> omega
  have f8 : ¬HasWitness u (r+8) := by
    rintro ⟨j, hj, e, a⟩
    have jr : r ≤ j := by
      by_contra! lt
      have := (prev j lt).1
      omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le jr
    have hi : i < 8 := by omega
    interval_cases i <;>
      simp only [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Nat.add_sub_add_left,
        Nat.reduceSub, sum_range_succ, range_zero, sum_empty, Nat.add_assoc, Nat.reduceAdd,
        Nat.add_zero, h1, h2, h3, h4, h5, h6, h7] at e a <;> omega
  have m4 : HasWitness u (r+4) := by
    refine ⟨r+1, by omega, by omega, ?_⟩
    simp only [sum_Ico_eq_sum_range, Nat.add_sub_add_left, Nat.reduceSub, sum_range_succ,
      range_zero, sum_empty, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, h1, h2, h3]
    omega
  have m7 : HasWitness u (r+7) := by
    refine ⟨r, by omega, h7, ?_⟩
    simp only [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_range_succ, range_zero,
      sum_empty, Nat.add_zero, h1, h2, h3, h4, h5, h6]
    omega
  have m9 : HasWitness u (r+9) := by
    refine ⟨r+6, by omega, by omega, ?_⟩
    simp only [sum_Ico_eq_sum_range, Nat.add_sub_add_left, Nat.reduceSub, sum_range_succ,
      range_zero, sum_empty, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, h6, h7, h8]
    omega
  constructor
  · have a := counts (u := u) r
    have b := counts (u := u) (r+1)
    have c := counts (u := u) (r+2)
    have d := counts (u := u) (r+3)
    have e := counts (u := u) (r+4)
    have f := counts (u := u) (r+5)
    have g := counts (u := u) (r+6)
    have h := counts (u := u) (r+7)
    have i := counts (u := u) (r+8)
    have j := counts (u := u) (r+9)
    simp [Nat.add_assoc, f2, f3, f5, f8, m4, m7, m9, h1, h2, h3, h4,
      h5, h6, h7, h8, h9, h10] at a b c d e f g h i j
    simp (disch := omega) only [if_pos, if_neg] at a b c d e f g h i j
    omega
  · apply block_area prev _ (by decide)
    intro i hi
    interval_cases i <;>
      simp only [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Nat.add_sub_add_left, Nat.reduceSub,
        sum_range_succ, range_zero, sum_empty, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] <;> omega

/-- Equality for every finite concatenation of the sharp words from §7.1
of arXiv:2612.03291, even allowing single rises as extra blocks.
The times a(0), ..., a(m) mark the block boundaries. No Hᵢ is used. -/
theorem sharp_concatenations (u : ℕ → ℤ) (a : ℕ → ℕ) (start : a 0 = 0)
    (m : ℕ) (blocks : ∀ i < m, let r := a i
      (a (i+1) = r+1 ∧ u (r+1) = u r + 1) ∨
      (a (i+1) = r+4 ∧ u (r+1) = u r - 1 ∧ u (r+2) = u r ∧
        u (r+3) = u r + 1 ∧ u (r+4) = u r + 2) ∨
      (a (i+1) = r+10 ∧ u (r+1) = u r - 1 ∧ u (r+2) = u r - 2 ∧
        u (r+3) = u r - 1 ∧ u (r+4) = u r ∧ u (r+5) = u r + 1 ∧
        u (r+6) = u r + 2 ∧ u (r+7) = u r + 1 ∧ u (r+8) = u r + 2 ∧
        u (r+9) = u r + 3 ∧ u (r+10) = u r + 4)) :
    W u (a m) = D u (a m) ∧
      ∀ j < a m, u j < u (a m) ∧ 0 ≤ ∑ k ∈ Ico j (a m), (u k - u j) := by
  induction m with
  | zero => simp [start, W, D]
  | succ m ih =>
    obtain ⟨tie, prev⟩ := ih (fun i hi => blocks i (by omega))
    rcases blocks m (by omega) with ⟨e, up⟩ | ⟨e, b, c, d, f⟩ |
      ⟨e, b, c, d, f, g, h, i, j, k, l⟩
    · rw [e]
      have no : ¬HasWitness u (a m) := no_mark_of_tie (fun j hj => (prev j hj).2)
      have ⟨w, d⟩ := counts (u := u) (a m)
      rw [if_neg (fun h => no h.2)] at w
      rw [if_neg (by omega)] at d
      refine ⟨by omega, block_area prev ?_ (by decide)⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      simp [up]
    · rw [e]
      exact sharp_short tie prev b c d f
    · rw [e]
      exact sharp_long tie prev b c d f g h i j k l

theorem main : H1 → H2 → H3 → type_of% @OMA.S_recaman_witness_descent.main := by
  intro h₁ h₂ h₃ u hu n
  exact (invariant h₁ h₂ h₃ hu n).1

end OMA.R_recaman_witness_descent_R3
