import OMAReductions.R_oeis_a271863_R1

-- Reduction oeis-a271863.R1.H3.R2 of step oeis-a271863.R1.H3
-- Credit: @flash631

/-!
# A271863. Two tests at large record drops

Use zero-based indices. Let T be triangular and let C n pull a positive
rank at the end of row n back to the start of that row. Computing C n
only needs the first n widths, read once in forward order.

Write H = a r, F = a (r+1), G = H-F, P = T r + 1 and b = T (r+1) + 1.
The lemma separated produces records with H above all earlier labels by
at least D+u, where D bounds the earlier excess a j - j. The drop G is
in (u,D] with D squared at most 8r. We can choose u arbitrarily large.
The construction starts at index 1 and iterates s ↦ T s + 1.

At these records the outputs at P, b and b+1 are P+H, b+F and b+1+H.
A label no larger than T (b-1) still absent at T (b+2) has successive
ranks c,d,y in reverse order. Then y = b+F-C b d lies in (0,H) and
C b y < H. There are just two possible sources of d.

* For 2 ≤ d ≤ G, some column c hits the fixed level P+H at row P+d.
  This test uses only the first G steps of the preceding block.
* Otherwise d is G+1 plus the height of a column c at b.

The hypotheses ask for eventual exclusions of these two coincidences.
All excess, separation, rank and crossing lemmas below are unconditional.
The tests are sufficient for the range claim. Neither test is assumed
in the construction of the arbitrarily large record drops.
-/

namespace OMA.R_oeis_a271863_R1_H3_R2

open OMA.S_oeis_a271863

/-- An early hit of the horizontal level cannot complete the return. -/
def H1 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, (∀ d, C 0 d = d) →
    (∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1) →
    ∃ u : ℕ, ∀ r D : ℕ, 0 < D → D*D ≤ 8*r →
      (∀ j < r, a j ≤ j+D) → (∀ j < r, a j + D + u ≤ a r) →
      r+D+u ≤ a r → a (r+1)+u < a r → a r ≤ a (r+1)+D →
      let H := a r
      let F := a (r+1)
      let G := H-F
      let b := (r+1)*(r+1+1)/2+1
      let P := r*(r+1)/2+1
      ∀ c d : ℕ, 0 < c → c < H → 2 ≤ d → d ≤ G → C (P+d) c = P+H →
        b < C b d + G → C b d < b+F → H ≤ C b (b+F-C b d)

/-- The translate by G+1 of a column height cannot complete the return. -/
def H2 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, (∀ d, C 0 d = d) →
    (∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1) →
    ∃ u : ℕ, ∀ r D : ℕ, 0 < D → D*D ≤ 8*r →
      (∀ j < r, a j ≤ j+D) → (∀ j < r, a j + D + u ≤ a r) →
      r+D+u ≤ a r → a (r+1)+u < a r → a r ≤ a (r+1)+D →
      let H := a r
      let F := a (r+1)
      let G := H-F
      let b := (r+1)*(r+1+1)/2+1
      ∀ c : ℕ, 0 < c → c < H →
        let d := G+1+C b c
        d < H →
        b < C b d + G → C b d < b+F → H ≤ C b (b+F-C b d)

variable {T : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

-- Triangular indices, row pullbacks and bounds are due to Cameron-Lyons.
-- The reversal formula also uses desk note 1130894 as in that reduction.
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/077e73f59c76a471a0f5db565c6da39dc7b25233/reductions/oeis-a271863.R3.lean#L56-L86 (via LTS Wiki)
lemma T_step (t : ∀ k, T k = k*(k+1)/2) (r : ℕ) : T (r+1) = T r + r + 1 := by
  rw [t, t]
  rw [show (r+1)*(r+1+1) = r*(r+1) + 2*(r+1) by ring]
  omega

lemma T_ge (t : ∀ k, T k = k*(k+1)/2) (r : ℕ) : r ≤ T r := by
  induction r with
  | zero => rw [t]
  | succ r ih => rw [T_step t]; omega

lemma T_mono (t : ∀ k, T k = k*(k+1)/2) : Monotone T := monotone_nat_of_le_succ (by intro r; rw [T_step t]; omega)

lemma row_index (t : ∀ k, T k = k*(k+1)/2) {r j : ℕ} (hj : j ≤ r) :
    reversalIndex (T (r+1) - (j+1)) = j := by
  have h : sInf {s : ℕ | T (r+1) - (j+1) < T s} = r+1 := by
    let S := {s : ℕ | T (r+1) - (j+1) < T s}
    have hmem : r+1 ∈ S := by simp only [S, Set.mem_ofPred_eq, T_step t]; omega
    apply Nat.le_antisymm (Nat.sInf_le hmem)
    have lt : T (r+1) - (j+1) < T (sInf S) := Nat.sInf_mem (Set.nonempty_of_mem hmem)
    change r+1 ≤ sInf S
    by_contra! he
    have := T_mono t (Nat.le_of_lt_succ he)
    rw [T_step t] at lt
    omega
  have fun_eq : T = fun k => k*(k+1)/2 := funext t
  have hr := T_step t r
  rw [fun_eq] at h hr ⊢
  unfold reversalIndex
  dsimp only at *
  rw [h]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/077e73f59c76a471a0f5db565c6da39dc7b25233/reductions/oeis-a271863.R3.lean#L89-L121 (via LTS Wiki)
lemma arr_step (n i : ℕ) :
    arrangement (n+1) i = arrangement n
      (if n < i ∧ i ≤ n + arrangement n (reversalIndex n) then
        n+n+arrangement n (reversalIndex n)+1-i else i) := by
  simp only [arrangement]
  split_ifs <;> rfl

lemma frozen {n i : ℕ} (hi : i ≤ n) : arrangement n i = a i := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [arr_step, if_neg (by omega), ih]

lemma arr_bij (n : ℕ) :
    Function.Injective (arrangement n) ∧ (∀ i, 0 < arrangement n i) ∧
      ∀ m, 0 < m → ∃ i, arrangement n i = m := by
  induction n with
  | zero =>
    simp only [arrangement]
    exact ⟨fun _ _ h => Nat.succ.inj h, fun _ => Nat.succ_pos _,
      fun m hm => ⟨m-1, by omega⟩⟩
  | succ n ih =>
    let w := arrangement n (reversalIndex n)
    let f := fun i : ℕ => if n < i ∧ i ≤ n+w then n+n+w+1-i else i
    have inv : Function.Involutive f := by
      intro i
      dsimp [f]
      split_ifs <;> omega
    have eq : arrangement (n+1) = arrangement n ∘ f := funext (arr_step n)
    rw [eq]
    refine ⟨ih.1.comp inv.injective, fun i => ih.2.1 (f i), ?_⟩
    intro m hm
    obtain ⟨i, hi⟩ := ih.2.2 m hm
    exact ⟨f i, by rw [Function.comp_apply, inv i, hi]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/077e73f59c76a471a0f5db565c6da39dc7b25233/reductions/oeis-a271863.R3.lean#L128-L128 (via LTS Wiki)
lemma a_pos (i : ℕ) : 0 < a i := (arr_bij i).2.1 i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/077e73f59c76a471a0f5db565c6da39dc7b25233/reductions/oeis-a271863.R3.lean#L130-L194 (via LTS Wiki)
lemma index_bounds {n r : ℕ} (h : n < r*(r+1)/2) :
    reversalIndex n < r ∧ reversalIndex n ≤ n ∧ 2 * reversalIndex n ≤ n+1 := by
  let T := fun k : ℕ => k*(k+1)/2
  have t : ∀ k, T k = k*(k+1)/2 := fun _ => rfl
  change n < T r at h
  let S := {s : ℕ | n < T s}
  have hne : S.Nonempty := ⟨r, h⟩
  have hhi : n < T (sInf S) := Nat.sInf_mem hne
  have hle : sInf S ≤ r := Nat.sInf_le (show r ∈ S from h)
  change T (sInf S) - (n+1) < r ∧ T (sInf S) - (n+1) ≤ n ∧
    2 * (T (sInf S) - (n+1)) ≤ n+1
  obtain ⟨k, hk⟩ : ∃ k, sInf S = k+1 := by
    cases he : sInf S with
    | zero => rw [he] at hhi; exact False.elim ((Nat.not_lt_zero _) hhi)
    | succ k => exact ⟨k, rfl⟩
  have prev : T k ≤ n := by
    by_contra! bad
    have : sInf S ≤ k := Nat.sInf_le (show k ∈ S from bad)
    omega
  have bound : 2*k ≤ T k + 1 := by
    cases k with
    | zero => omega
    | succ k =>
      rw [T_step t]
      have := T_ge t k
      omega
  rw [hk, T_step t]
  omega

lemma step_source (n i : ℕ) :
    ∃ j, j ≤ max i (n+a (reversalIndex n)) ∧ arrangement (n+1) i = arrangement n j := by
  rw [arr_step, frozen (index_bounds (show n < (n+1)*(n+1+1)/2 from
    (Nat.lt_succ_self _).trans_le (T_ge (T := fun x => x*(x+1)/2) (fun _ => rfl) _))).2.1]
  refine ⟨_, ?_, rfl⟩
  split <;> omega

lemma linear (n : ℕ) : ∀ i, arrangement n i ≤ max (i+1) (2*n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i
    cases n with
    | zero => exact le_max_left _ _
    | succ n =>
      obtain ⟨j, hj, eq⟩ := step_source n i
      obtain ⟨_, hle, h2⟩ := index_bounds (show n < (n+1)*(n+1+1)/2 from
        (Nat.lt_succ_self _).trans_le (T_ge (T := fun x => x*(x+1)/2) (fun _ => rfl) _))
      have h := ih (reversalIndex n) (by omega) (reversalIndex n)
      change a _ ≤ _ at h
      have prev := ih n (by omega) j
      omega

lemma prefix_bound (t : ∀ k, T k = k*(k+1)/2) {s K : ℕ} (hk : 0 < K) (b : ∀ j < s, a j ≤ K) :
    ∀ n ≤ T s, a n ≤ n+K := by
  have h : ∀ n ≤ T s, ∀ i, arrangement n i ≤ max (i+1) (n+K) := by
    intro n
    induction n with
    | zero => exact fun _ _ => le_max_left _ _
    | succ n ih =>
      intro hn i
      obtain ⟨j, hj, eq⟩ := step_source n i
      have hle := b _ (index_bounds (show n < s*(s+1)/2 by rw [← t]; exact hn)).1
      have := ih (by omega) j
      omega
  intro n hn
  exact (h n hn n).trans (max_le (by omega) le_rfl)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/077e73f59c76a471a0f5db565c6da39dc7b25233/reductions/oeis-a271863.R3.lean#L196-L258 (via LTS Wiki)
lemma col_pos (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {d : ℕ} (hd : 0 < d) (s : ℕ) : 0 < C s d := by
  cases s with
  | zero => rw [z]; exact hd
  | succ s => rw [step]; split <;> omega

lemma pull_step {n x : ℕ} (hx : 0 < x) :
    arrangement (n+1) (n+1+x) =
      arrangement n (n + if x < arrangement n (reversalIndex n) then arrangement n (reversalIndex n) - x else x+1) := by
  rw [arr_step]
  congr 1
  split_ifs <;> omega

lemma rows (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {r d j : ℕ} (hd : 0 < d) (hj : j ≤ r+1) :
    arrangement (T (r+1)) (T (r+1)+d) =
      arrangement (T (r+1)-j) (T (r+1)-j + C j d) := by
  induction j with
  | zero => rw [z]; rfl
  | succ j ih =>
    rw [ih (by omega)]
    have h := T_ge t r
    let n := T (r+1)-(j+1)
    have eq : T (r+1)-j = n+1 := by dsimp [n]; rw [T_step t]; omega
    have ix : reversalIndex n = j := row_index t (Nat.succ_le_succ_iff.mp hj)
    have le : j ≤ n := by dsimp [n]; rw [T_step t]; omega
    rw [eq, pull_step (col_pos z step hd j), ix, frozen le, step]

lemma row (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {r d : ℕ} (hd : 0 < d) :
    arrangement (T (r+1)) (T (r+1)+d) = arrangement (T r) (T r + C (r+1) d) := by
  simpa only [show T (r+1)-(r+1) = T r by rw [T_step t]; omega] using
    rows t z step (r := r) hd (le_refl (r+1))

lemma col_high (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {r d : ℕ} (h : ∀ j < r, a j ≤ j+d) :
    C r d = r+d := by
  induction r with
  | zero => simp [z]
  | succ r ih =>
    rw [step, ih (fun j hj => h j (by omega)), if_neg (not_lt.mpr (h r (by omega)))]
    omega

lemma untouched (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {r d : ℕ} (hd : 0 < d) (h : ∀ j < r, a j ≤ j+d) :
    arrangement (T r) (T r+d) = T r+d+1 := by
  induction r generalizing d with
  | zero => rw [t]; rfl
  | succ r ih =>
    rw [row t z step hd, col_high z step h, ih (by omega) (fun j hj => (h j (by omega)).trans (by omega)), T_step t]
    omega

lemma first_output (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {s K : ℕ} (h : ∀ i < s, a i ≤ i+K) (hle : K ≤ a s) :
    a (T s+1) = T s+1+a s := by
  have idx : reversalIndex (T s) = s := by
    simpa only [show T (s+1)-(s+1) = T s by rw [T_step t]; omega] using
      (row_index t (r := s) (le_refl s))
  change arrangement (T s+1) (T s+1) = _
  rw [arr_step, idx, frozen (T_ge t s), if_pos (by have := a_pos s; omega)]
  rw [show T s + T s + a s + 1 - (T s+1) = T s + a s by omega]
  rw [untouched t z step (a_pos s) (fun j hj => (h j hj).trans (by omega))]
  omega

/-- A bound on excess through s-1 bounds all the labels through T s. -/
lemma cap (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1)
    {s D : ℕ} (hd : 0 < D) (hh : ∀ j < s, a j ≤ j+D) :
    ∀ i ≤ T s, a i ≤ T s+D := by
  intro i hi
  by_contra! gt
  let b := a i - (T s + 1)
  have hb : D ≤ b := by unfold b; omega
  have eq := untouched t z step (hd.trans_le hb) (r := s)
    (fun j hj => (hh j hj).trans (Nat.add_le_add_left hb j))
  have eq' : arrangement (T s) (T s+b) = a i := eq.trans (by dsimp [b]; omega)
  have := (arr_bij (T s)).1 (eq'.trans (frozen hi).symm)
  omega

/-- On a large upward jump the second output is as explicit as the first. -/
lemma next_output (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1)
    {s D : ℕ} (hs : 0 < s) (hd : 0 < D) (hh : ∀ j < s, a j ≤ j+D)
    (up : a (s-1)+D ≤ a s) :
    a (T s+1+1) + a (s-1) = T s+1+a s := by
  have u := T_ge t s
  have g : reversalIndex (T s) = s := by
    have h := row_index t (r := s) (le_refl s)
    rw [T_step t, show T s+s+1-(s+1) = T s by omega] at h
    exact h
  have e : reversalIndex (T s+1) = s-1 := by
    have h := row_index t (r := s) (j := s-1) (by omega)
    rw [T_step t, show T s+s+1-(s-1+1) = T s+1 by omega] at h
    exact h
  have h₁ : arrangement (T s+1) (s-1) = a (s-1) := frozen (by omega)
  have h₂ : arrangement (T s) s = a s := frozen u
  have v := a_pos (s-1)
  change arrangement (T s+1+1) (T s+1+1) + a (s-1) = _
  rw [arr_step, e, h₁, if_pos (by omega)]
  rw [show T s+1+(T s+1)+a (s-1)+1-(T s+1+1) = T s+1+a (s-1) by omega]
  rw [arr_step, g, h₂, if_pos (by omega)]
  rw [show T s+T s+a s+1-(T s+1+a (s-1)) = T s+(a s-a (s-1)) by omega]
  rw [untouched t z step (by omega) (fun j hj => (hh j hj).trans (by omega))]
  omega

/-- Each lift adds one to the margin above the two old bounds. -/
lemma high_records (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1) (u : ℕ) :
    ∃ s H D : ℕ, u < s ∧ 0 < H ∧ 0 < D ∧
      (∀ j < s, a j ≤ H) ∧ (∀ j < s, a j ≤ j+D) ∧ H+D+u ≤ a s := by
  induction u with
  | zero =>
    have it : a 0 = 1 := rfl
    have eq := first_output t z step (s := 0) (K := 1) (fun j hj => by omega) (by omega)
    rw [t, it] at eq
    norm_num at eq
    refine ⟨1,1,1,by omega,by omega,by omega,?_,?_,by omega⟩
    · intro j hj
      rw [show j = 0 by omega, it]
    · intro j hj
      rw [show j = 0 by omega, it]
  | succ u ih =>
    obtain ⟨s,H,D,hs,hH,hD,b,e,big⟩ := ih
    have eq := first_output t z step e (by omega)
    have ge := T_ge t s
    refine ⟨T s+1,T s+D,H,by omega,by omega,hH,?_,?_,by omega⟩
    · intro j hj
      exact cap t z step hD e j (by omega)
    · intro j hj
      exact prefix_bound t hH b j (by omega)

/-- If the second width in a row is larger, its endpoint is fresh. -/
lemma rise (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1)
    {r F H : ℕ} (first : a (r+1) = F) (second : a r = H)
    (lt : F < H) (bound : ∀ j < r+1, a j ≤ j+F) :
    let b := T (r+1) + 1
    a b = b + F ∧ a (b+1) = b+1+H := by
  have u := T_ge t (r+1)
  have g : reversalIndex (T (r+1)) = r+1 := by
    have h := row_index t (r := r+1) (le_refl _)
    rw [T_step t (r+1), show T (r+1)+(r+1)+1-(r+1+1) = T (r+1) by omega] at h
    exact h
  have e : reversalIndex (T (r+1)+1) = r := by
    have h := row_index t (r := r+1) (j := r) (by omega)
    rw [T_step t (r+1), show T (r+1)+(r+1)+1-(r+1) = T (r+1)+1 by omega] at h
    exact h
  have h₁ : arrangement (T (r+1)+1) r = H := (frozen (by omega)).trans second
  have h₂ : arrangement (T (r+1)) (r+1) = F := (frozen u).trans first
  refine ⟨(first_output t z step bound first.ge).trans (by rw [first]), ?_⟩
  change arrangement (T (r+1)+1+1) (T (r+1)+1+1) = T (r+1)+1+1+H
  rw [arr_step, e, h₁, if_pos (by omega)]
  rw [show T (r+1)+1+(T (r+1)+1)+H+1-(T (r+1)+1+1) = T (r+1)+1+H by omega]
  rw [arr_step, g, h₂, if_neg (by omega), add_assoc (T (r+1)) 1 H]
  rw [untouched t z step (by omega) (fun j hj => (bound j hj).trans (by omega))]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dfb96faf21bb4ad37e4fece331f65cc4f24379a1/reductions/oeis-a271863.R3.lean#L123-L126 (via LTS Wiki)
lemma a_inj : Function.Injective a := by
  intro i j e
  rw [← frozen (le_max_left i j), ← frozen (le_max_right i j)] at e
  exact (arr_bij _).1 e

-- Credit: @sturdy4days
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dfb96faf21bb4ad37e4fece331f65cc4f24379a1/reductions/oeis-a257338.R1.lean#L238-L245 (via LTS Wiki)
theorem eventually_above_of_injective {a : ℕ → ℕ} (ha : Function.Injective a) (M : ℕ) :
    ∃ B, ∀ n ≥ B, M < a n := by
  have hf : (a ⁻¹' Set.Iic M).Finite := (Set.finite_Iic M).preimage ha.injOn
  obtain ⟨b, hb⟩ := hf.bddAbove
  refine ⟨b + 1, fun n hn => ?_⟩
  by_contra! h
  have hnb : n ≤ b := hb (show n ∈ a ⁻¹' Set.Iic M from h)
  omega

/-- Both the drop and the gap above the earlier maxima can be made
arbitrarily large, although the drop is at most a square-root bound. -/
lemma separated (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1) (u : ℕ) :
    ∃ r D : ℕ, u < r ∧ 0 < D ∧ D*D ≤ 8*r ∧
      (∀ j < r, a j ≤ j+D) ∧ (∀ j < r, a j + D + u ≤ a r) ∧
      r+D+u ≤ a r ∧ a (r+1)+u < a r ∧ a r ≤ a (r+1)+D ∧
      (∀ j < r+1, a j ≤ j + a (r+1)) := by
  obtain ⟨B,hB⟩ := eventually_above_of_injective a_inj u
  obtain ⟨s,H,D,hs,hH,hD,b,e,big⟩ := high_records t z step (u+B+2)
  have eq := first_output t z step e (by omega)
  have g := b (s-1) (by omega)
  have drop := next_output t z step (by omega) hD e (by omega)
  have gp := hB (s-1) (by omega)
  have le := T_ge t s
  have w := linear s s
  change a s ≤ max (s+1) (2*s+1) at w
  have hh : H ≤ 2*s := by omega
  have sq : H*H ≤ 8*(T s+1) := by
    have y : s*(s+1) ≤ 2*(T s+1) := by rw [t]; omega
    nlinarith [Nat.mul_self_le_mul_self hh]
  have T2 : 2*s ≤ T s := by
    rw [t]
    have : 4*s ≤ s*(s+1) := by nlinarith
    omega
  have bv := prefix_bound t hH b
  refine ⟨T s+1,H,by omega,hH,sq,?_,?_,by omega,by omega,by omega,?_⟩
  · exact fun j hj => bv j (by omega)
  · intro j hj
    have := cap t z step hD e j (by omega)
    omega
  · intro j hj
    by_cases h : j ≤ T s
    · have y := bv j h
      omega
    · rw [show j = T s+1 by omega]
      omega

/-- At a triangular checkpoint an old, still missing, label has small rank. -/
lemma old_rank (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1)
    {v h d m : ℕ} (bn : ∀ j < v, a j ≤ j+h) (le : m ≤ T v)
    (pos : 0 < d) (eq : arrangement (T v) (T v+d) = m) : d < h := by
  by_contra! hd
  rw [untouched t z step pos (fun j hj => (bn j hj).trans (Nat.add_le_add_left hd j))] at eq
  omega

/-- Compute three consecutive active ranks by pulling the label back
through rows b, b+1 and b+2. Only the width bound through b+1 is used. -/
lemma ranks (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1) {m b H : ℕ}
    (pos : 0 < m) (le : m ≤ T (b-1)) (hb : 0 < b)
    (bn : ∀ j < b+2, a j ≤ j+H)
    (miss : ∀ i ≤ T (b+2), a i ≠ m) :
    ∃ c, 0 < c ∧ c < H ∧
      let d := C (b+2) c
      let y := C (b+1) d
      0 < d ∧ d < H ∧ 0 < y ∧ y < H ∧ C b y < H := by
  obtain ⟨i, eq⟩ := (arr_bij (T (b+2))).2.2 m pos
  have lt : T (b+2) < i := by
    by_contra! hi
    exact miss i hi ((frozen hi).symm.trans eq)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have pc : 0 < c := by omega
  have chk {v d : ℕ} (hv : b-1 ≤ v) (h : v ≤ b+2) (pd : 0 < d)
      (e : arrangement (T v) (T v+d) = m) : d < H :=
    old_rank t z step (fun j hj => bn _ (hj.trans_le h)) (le.trans (T_mono t hv)) pd e
  refine ⟨c, pc, chk (by omega) le_rfl pc eq, ?_⟩
  let d := C (b+2) c
  let y := C (b+1) d
  have pd := col_pos z step pc (b+2)
  have py := col_pos z step pd (b+1)
  rw [row t z step pc] at eq
  refine ⟨pd,chk (by omega) (by omega) pd eq, py, ?_⟩
  rw [row t z step pd] at eq
  refine ⟨chk (by omega) (by omega) py eq, ?_⟩
  have u : arrangement (T b) (T b+y) = arrangement (T (b-1)) (T (b-1) + C b y) := by
    simpa only [Nat.sub_add_cancel hb] using row t z step (r := b-1) py
  exact chk le_rfl (by omega) (col_pos z step py b) (u.symm.trans eq)

/-- A surviving label forces two incidences in the same list of columns.
The location of d is determined by the height C b c in the same map. -/
lemma incidence {b F H c d y : ℕ}
    (step : ∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1)
    (up : F < H) (h : H ≤ b) (first : a b = b+F) (second : a (b+1) = b+1+H)
    (ed : d = C (b+2) c) (ey : y = C (b+1) d)
    (pd : 0 < d) (sd : d < H) (sy : y < H) :
    y + C b d = b+F ∧
    ((d ≤ H-F ∧ d+C b c = b+H) ∨ d = H-F+1+C b c) := by
  rw [step (b+1), step b, first, second] at ed
  rw [step b, first] at ey
  constructor
  · split at ey <;> omega
  · split_ifs at ed <;> omega

/-- The unshifted alternative has c in a high part of the image. The
other alternative has c in a low part. Both require d in the same strip. -/
lemma one_list (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1) {r F H b m : ℕ}
    (large : 5 ≤ r) (hb : b = T (r+1)+1)
    (ha : H = a r) (hf : F = a (r+1)) (up : F < H)
    (record : ∀ j < r, a j ≤ H) (capF : ∀ j < r+1, a j ≤ j+F)
    (pos : 0 < m) (early : m ≤ T (b-1)) (miss : ∀ i ≤ T (b+2), a i ≠ m) :
    ∃ c d : ℕ, 0 < c ∧ c < H ∧ 0 < d ∧ d < H ∧
      b < C b d + (H-F) ∧ C b d < b+F ∧ C b (b+F-C b d) < H ∧
      ((d ≤ H-F ∧ d+C b c = b+H) ∨ d = H-F+1+C b c) := by
  have gb : H ≤ b := by
    have l := linear r r
    change a r ≤ max (r+1) (2*r+1) at l
    rw [hb, t]
    have : 4*r ≤ (r+1)*(r+1+1) := by nlinarith
    omega
  obtain ⟨v,w⟩ := rise t z step hf.symm ha.symm up capF
  change a (T (r+1)+1) = T (r+1)+1+F at v
  change a (T (r+1)+1+1) = T (r+1)+1+1+H at w
  rw [← hb] at v w
  have rec' (j : ℕ) (hj : j < r+1) : a j ≤ H := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · exact record _ h
    · exact h ▸ ha.ge
  have bound (j) (hj : j < b+2) : a j ≤ j+H := by
    by_cases small : j < b
    · exact prefix_bound t (by omega : 0 < H) rec' j (by omega)
    rcases show j = b ∨ j = b+1 by omega with h | h <;> rw [h] <;> omega
  obtain ⟨c,pc,sc,pd,sd,py,sy,back⟩ := ranks t z step pos early (by omega) bound miss
  let d := C (b+2) c
  let y := C (b+1) d
  obtain ⟨eq,h⟩ := incidence (c := c) (d := d) (y := y) step up gb v w rfl rfl pd sd sy
  change 0 < y at py
  change y < H at sy
  exact ⟨c,d,pc,sc,pd,sd,by omega,by omega,by rw [show b+F-C b d = y by omega]; exact back,h⟩

/-- Above this horizontal level the rest of the block just adds one.
One can test a high value at its first crossing of that level. -/
lemma crossing {p H c d b : ℕ}
    (step : ∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1)
    (le : p+d ≤ b) (bound : ∀ i < b, a i ≤ p+H) :
    C b c + d = b+H ↔ C (p+d) c = p+H := by
  induction b with
  | zero =>
    have h : p+d = 0 := by omega
    rw [h]
    omega
  | succ b ih =>
    by_cases small : b < p+d
    · rw [show p+d = b+1 by omega]
      omega
    have h := bound b (by omega)
    rw [← ih (by omega) (fun j hj => bound _ (by omega)), step]
    split <;> omega

/-- A short return hits the peak value in the first few steps of its
own block. The very first step cannot hit that value. -/
lemma short_hit (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1) {r H D d c : ℕ}
    (ha : H = a r) (hi : r+D ≤ H) (hd : 0 < D)
    (bn : ∀ j < r, a j ≤ j+D) (pc : 0 < c) (pd : 0 < d) (dg : d ≤ D)
    (eq : d + C (T (r+1)+1) c = T (r+1)+1+H) :
    2 ≤ d ∧ C (T r+1+d) c = T r+1+H := by
  have u := linear r r
  change a r ≤ max (r+1) (2*r+1) at u
  have v := T_step t r
  have cap' : ∀ j < r+1, a j ≤ j+(H-r) := by
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · have := bn _ h
      omega
    · rw [h]
      omega
  have e := cap t z step (by omega : 0 < H-r) cap'
  have e' (i) (h : i < T (r+1)+1) : a i ≤ T r+1+H := by
    have := e i (by omega)
    omega
  have hit := (crossing (d := d) (c := c) step (by omega) e').mp (by omega)
  refine ⟨?_,hit⟩
  by_contra! h
  have ap := first_output t z step bn (by omega)
  rw [show d = 1 by omega, step, ap] at hit
  have := col_pos z step pc (T r+1)
  split at hit <;> omega

lemma cover (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ j x, C (j+1) x = if C j x < a j then a j - C j x else C j x + 1) (h₁ : H1) (h₂ : H2) :
    ∀ m : ℕ, 0 < m → ∃ i, a i = m := by
  intro m pos
  obtain ⟨u,hu⟩ := h₁ C z step
  obtain ⟨v,hv⟩ := h₂ C z step
  obtain ⟨r,D,hr,hd,sq,bn,capA,hi,dn,up,capF⟩ := separated t z step (u+v+m+5)
  have rec' (j) (hj : j < r) : a j ≤ a r := by
    have := capA j hj
    omega
  have f := hu r D hd sq bn (fun j hj => by have := capA j hj; omega)
    (by omega) (by omega) up
  have g := hv r D hd sq bn (fun j hj => by have := capA j hj; omega)
    (by omega) (by omega) up
  rw [← t (r+1), ← t r] at f
  rw [← t (r+1)] at g
  let b := T (r+1)+1
  have early : m ≤ T (b-1) := by
    have q := T_ge t (r+1)
    have l := T_ge t (b-1)
    unfold b at *
    omega
  by_contra! miss
  obtain ⟨c,d,pc,sc,pd,sd,lo,top,low,alt⟩ :=
    one_list t z step (by omega : 5 ≤ r) (rfl : b = T (r+1)+1)
      rfl rfl (by omega) rec' capF pos early (fun i _ => miss i)
  rcases alt with ⟨dg,eq⟩ | eq
  · obtain ⟨two,hit⟩ := short_hit t z step rfl (by omega : r+D ≤ a r) hd bn pc pd (by omega) eq
    exact (Nat.not_le.mpr low) (f c d pc sc two dg hit lo top)
  · rw [eq] at sd lo top low
    exact (Nat.not_le.mpr low) (g c pc sc sd lo top)

theorem main : H1 → H2 → OMA.R_oeis_a271863_R1.H3 := by
  intro h₁ h₂
  let T := fun k : ℕ => k*(k+1)/2
  let C := fun k d : ℕ => Nat.rec (motive := fun _ => ℕ) d
    (fun i x => if x < a i then a i - x else x+1) k
  exact cover (T := T) (C := C) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) h₁ h₂

end OMA.R_oeis_a271863_R1_H3_R2
