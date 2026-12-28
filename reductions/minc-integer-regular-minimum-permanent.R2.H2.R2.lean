import OMAReductions.R_minc_integer_regular_minimum_permanent_R2

-- Reduction minc-integer-regular-minimum-permanent.R2.H2.R2 of step minc-integer-regular-minimum-permanent.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2

open Finset

/-- Remove two rows and two columns, retaining their indices as unused slots.
The two deficit vectors have total d. F is the order n-3 minor table of D.
Find an occupied cell where subtracting its two unit vectors from the deficits
leaves a nonnegative bilinear pairing. All inequalities are written over ℕ. -/
def H1 : Prop :=
  ∀ n d : ℕ, 2 ≤ d → d + 1 ≤ n →
  ∀ (D : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n) (r c : Fin n → ℕ),
    x ≠ v → h ≠ i →
    ((∑ t, r t) = d ∧ (∑ z, c z) = d ∧
      (∀ t, (∑ z, D t z) + r t = if t = h ∨ t = i then 0 else d + 1) ∧
      (∀ z, (∑ t, D t z) + c z = if z = x ∨ z = v then 0 else d + 1)) →
    (∀ j y, 0 < r j → 0 < c y → D j y = 0) →
    let F (z t : Fin n) := ∑ p : Equiv.Perm (Fin n),
      if p x = h ∧ p z = t ∧ p v = i then
        ∏ b ∈ ((univ.erase x).erase z).erase v, D (p b) b else 0
    (∀ j y, 0 < D j y → (0 < r j →
        ∃ t z, (if t = j then 1 else 0) < r t ∧ 0 < c z ∧ d * F z t < F y t) ∧
      (0 < c y → ∃ z t, (if z = y then 1 else 0) < c z ∧ 0 < r t ∧ d * F z t < F z j)) →
    ∃ j y, 0 < D j y ∧
      (∑ t, r t * F y t) + (∑ z, c z * F z j) ≤
        (∑ z, c z * ∑ t, r t * F z t) + F y j

/-- At least two units remain outside any cell. Require strict Hall growth
and the necessary variation of the order n-2 minors. Find a column pair on
which the weighted mean, or its version with a fixed surplus row, is small. -/
def H2 : Prop :=
  ∀ n k : ℕ, 4 ≤ k → k ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℕ,
    ((∀ i, ∑ x, A i x = k) ∧ (∀ x, ∑ i, A i x = k)) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
      S.card < (S.biUnion (fun x => univ.filter (fun i => 0 < A i x))).card) →
    (∀ i x, A i x + 2 ≤ k) → (∃ i x, 2 ≤ A i x) →
    let u (x y i : Fin n) := A i x - A i y
    let C (x y a b : Fin n) := ∑ p : Equiv.Perm (Fin n),
      if p x = a ∧ p y = b then ∏ t ∈ (univ.erase x).erase y, A (p t) t else 0
    (∀ x y i, 2 ≤ u x y i →
      let s := u x y
      let t := u y x
      let m := ∑ j, t j
      ∀ l h : ℕ,
        (∀ a b, 0 < s a → 0 < t b → l ≤ C x y a b) →
        (∀ a b, a ≠ b → 0 < s a → 0 < s b → C x y a b ≤ h) →
        (∀ a b, a ≠ b → 0 < t a → 0 < t b → C x y a b ≤ h) →
        (m*m)*l + m*h + h < (m*m)*h + m*l) →
    ∃ x y i, 2 ≤ u x y i ∧
      let s := u x y
      let t := u y x
      let m := ∑ j, t j
      let w (a : Fin n → ℕ) (b : Fin n) := ∑ j, a j * C x y b j
      let q (a b : Fin n → ℕ) := ∑ j, a j * w b j
      m * (q s s + q t t) + 2 * q s t ≤ 2 * m * q s t ∨
        m * w s i + q t t + 2 * w t i ≤ m * w t i + q s t

open Matrix (permanent)

set_option maxHeartbeats 12000000 in
theorem main : H1 → H2 → OMA.R_minc_integer_regular_minimum_permanent_R2.H2 := by
  classical
  intro h₁ h₂ n k hk hkn A hA


  -- Expand the permanent at fixed columns and compare a unit transfer.
  let oneHole (A : Matrix (Fin n) (Fin n) ℕ) (x i : Fin n) : ℕ :=
    ∑ p : Equiv.Perm (Fin n), if p x = i then ∏ c ∈ univ.erase x, A (p c) c else 0

  let twoHole (A : Matrix (Fin n) (Fin n) ℕ) (x y i j : Fin n) : ℕ :=
    ∑ p : Equiv.Perm (Fin n), if p x = i ∧ p y = j then
      ∏ c ∈ (univ.erase x).erase y, A (p c) c else 0

  have hole_swap (A : Matrix (Fin n) (Fin n) ℕ) (x y i j : Fin n) :
      twoHole A x y i j = twoHole A y x j i := by
    unfold twoHole
    apply sum_congr rfl
    intro p _
    rw [erase_right_comm]
    simp only [and_comm]

  have hole_symm (A : Matrix (Fin n) (Fin n) ℕ) (x y i j : Fin n) :
      twoHole A x y i j = twoHole A x y j i := by
    classical
    unfold twoHole
    let e := Equiv.mulRight (Equiv.swap x y)
    refine Eq.trans ?_ (Equiv.sum_comp e _)
    apply sum_congr rfl
    intro p _
    change _ = (if (p * Equiv.swap x y) x = j ∧ (p * Equiv.swap x y) y = i then
      ∏ c ∈ (univ.erase x).erase y, A ((p * Equiv.swap x y) c) c else 0)
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    simp only [and_comm]
    split
    · apply prod_congr rfl
      intro c hc
      rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hc).2).1
        (mem_erase.mp hc).1]
    · rfl

  have hole_diag (A : Matrix (Fin n) (Fin n) ℕ) {x y : Fin n} (h : x ≠ y) (i : Fin n) :
      twoHole A x y i i = 0 := by
    apply sum_eq_zero
    intro p _
    exact if_neg (fun e => h (p.injective (e.1.trans e.2.symm)))

  have expand_one (A : Matrix (Fin n) (Fin n) ℕ) {x y : Fin n} (h : x ≠ y) (i : Fin n) :
      oneHole A x i = ∑ j : Fin n, A j y * twoHole A x y i j := by
    classical
    unfold twoHole oneHole
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Equiv.Perm (Fin n))))]
    apply sum_congr rfl
    intro p _
    rw [sum_eq_single (p y)]
    · by_cases hi : p x = i
      · simp only [hi, and_self, if_true]
        exact (mul_prod_erase _ (fun c => A (p c) c)
          (mem_erase.mpr ⟨h.symm, mem_univ y⟩)).symm
      · simp [hi]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

  have expand_full (A : Matrix (Fin n) (Fin n) ℕ) (x : Fin n) :
      A.permanent = ∑ i : Fin n, A i x * oneHole A x i := by
    classical
    unfold oneHole permanent
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Equiv.Perm (Fin n))))]
    apply sum_congr rfl
    intro p _
    rw [sum_eq_single (p x)]
    · simp only [if_true]
      exact (mul_prod_erase _ (fun c => A (p c) c) (mem_univ x)).symm
    · intro j _ hj
      simp [Ne.symm hj]
    · simp


  let slide (A : Matrix (Fin n) (Fin n) ℕ) (x y i j : Fin n) : Matrix (Fin n) (Fin n) ℕ := fun r c =>
    if c = x then (A r c - (if r = i then 1 else 0)) + (if r = j then 1 else 0)
    else if c = y then (A r c - (if r = j then 1 else 0)) + (if r = i then 1 else 0)
    else A r c

  have slide_x (A : Matrix (Fin n) (Fin n) ℕ) {x y i j : Fin n} (hi : 0 < A i x) (r : Fin n) :
      slide A x y i j r x + (if r = i then 1 else 0) =
        A r x + (if r = j then 1 else 0) := by
    simp only [slide, if_true]
    by_cases e : r = i
    · subst r; simp only [if_true]; omega
    · simp [e]

  have slide_y (A : Matrix (Fin n) (Fin n) ℕ) {x y i j : Fin n} (h : x ≠ y) (hj : 0 < A j y) (r : Fin n) :
      slide A x y i j r y + (if r = j then 1 else 0) =
        A r y + (if r = i then 1 else 0) := by
    simp only [slide, if_neg h.symm, if_true]
    by_cases e : r = j
    · subst r; simp only [if_true]; omega
    · simp [e]

  have same_rest (A : Matrix (Fin n) (Fin n) ℕ) (x y i j r s : Fin n) :
      twoHole (slide A x y i j) x y r s = twoHole A x y r s := by
    unfold twoHole
    apply sum_congr rfl
    intro p _
    split
    · apply prod_congr rfl
      intro c hc
      simp [slide, (mem_erase.mp (mem_erase.mp hc).2).1, (mem_erase.mp hc).1]
    · rfl

  have weighted_shift (a b w : Fin n → ℕ) (i j : Fin n)
      (hab : ∀ r, b r + (if r = i then 1 else 0) = a r + (if r = j then 1 else 0)) :
      (∑ r, b r * w r) + w i = (∑ r, a r * w r) + w j := by
    have he := sum_congr (s₁ := univ) rfl
      (fun r _ => congrArg (fun t => t * w r) (hab r))
    simpa only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, if_true] using he

  have slide_minor (A : Matrix (Fin n) (Fin n) ℕ) {x y i j : Fin n} (h : x ≠ y) (hj : 0 < A j y) (r : Fin n) :
      oneHole (slide A x y i j) x r + twoHole A x y r j =
      oneHole A x r + twoHole A x y r i := by
    rw [expand_one _ h, expand_one A h]
    simp only [same_rest]
    exact weighted_shift _ _ _ _ _ (slide_y A h hj)

  have cross (A : Matrix (Fin n) (Fin n) ℕ) {x y : Fin n} (h : x ≠ y) (i : Fin n) :
      ∑ r : Fin n, A r x * twoHole A x y r i = oneHole A y i := by
    rw [expand_one A h.symm]
    apply sum_congr rfl
    intro r _
    rw [hole_swap]

  -- Remove one unit at (i,x) and (j,y), placing them at (i,y) and (j,x).
  -- The two cross terms contribute the same two-column minor.
  have slide_permanent (A : Matrix (Fin n) (Fin n) ℕ) {x y i j : Fin n}
      (h : x ≠ y) (hi : 0 < A i x) (hj : 0 < A j y) :
      (slide A x y i j).permanent + oneHole A x i + oneHole A y j =
      A.permanent + oneHole A x j + oneHole A y i + 2 * twoHole A x y i j := by
    have first := weighted_shift (fun r => A r x) (fun r => slide A x y i j r x)
      (oneHole (slide A x y i j) x) i j (slide_x A hi)
    have second := sum_congr (s₁ := univ) rfl
      (fun r _ => congrArg (fun t => A r x * t) (slide_minor (i := i) A h hj r))
    simp only [mul_add, sum_add_distrib, cross A h] at second
    have u := slide_minor (i := i) A h hj i
    have v := slide_minor (i := i) A h hj j
    rw [hole_diag A h] at u
    rw [hole_diag A h, hole_symm A x y j i] at v
    rw [expand_full _ x, expand_full A x]
    omega


  let lines (k : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
    (∀ i, ∑ x, A i x = k) ∧ (∀ x, ∑ i, A i x = k)

  let energy (A : Matrix (Fin n) (Fin n) ℕ) : ℕ := ∑ x, ∑ i, (A i x)^2

  have changes_at_two (a b : Fin n → ℕ) {x y : Fin n} (h : x ≠ y)
      (same : ∀ c, c ≠ x → c ≠ y → b c = a c) :
      (∑ c, b c) + a x + a y = (∑ c, a c) + b x + b y := by
    have e : ∑ c ∈ (univ.erase x).erase y, b c = ∑ c ∈ (univ.erase x).erase y, a c := by
      apply sum_congr rfl
      intro c hc
      exact same _ (mem_erase.mp (mem_erase.mp hc).2).1 (mem_erase.mp hc).1
    have hy : y ∈ (univ : Finset (Fin n)).erase x := mem_erase.mpr ⟨h.symm, mem_univ _⟩
    have hx := mem_univ x
    have ha := sum_erase_add _ a hx
    have hb := sum_erase_add _ b hx
    have hc := sum_erase_add _ a hy
    have hd := sum_erase_add _ b hy
    omega

  have lines_slide {A : Matrix (Fin n) (Fin n) ℕ} {k : ℕ} (hA : lines k A)
      {x y i j : Fin n} (h : x ≠ y) (hi : 0 < A i x) (hj : 0 < A j y) :
      lines k (slide A x y i j) := by
    constructor
    · intro r
      have z := changes_at_two (A r) (slide A x y i j r) h
        (fun c hc hd => by simp [slide, hc, hd])
      rw [hA.1 r] at z
      have z₁ := slide_x (j := j) (y := y) A hi r
      have z₂ := slide_y (i := i) A h hj r
      omega
    · intro c
      by_cases hc : c = x
      · subst c
        have e := weighted_shift _ _ (fun _ => 1) i j (slide_x (y := y) A hi)
        simpa using e.trans (congrArg (· + 1) (by simpa using hA.2 x : (∑ r, A r x * 1) = k))
      by_cases hd : c = y
      · subst c
        have e := weighted_shift _ _ (fun _ => 1) j i (slide_y A h hj)
        simpa using e.trans (congrArg (· + 1) (by simpa using hA.2 y : (∑ r, A r y * 1) = k))
      simpa only [slide,if_neg hc,if_neg hd] using hA.2 c

  have cost_shift (a b : Fin n → ℕ) (i j : Fin n) (h : i ≠ j)
      (hab : ∀ r, b r + (if r = i then 1 else 0) = a r + (if r = j then 1 else 0)) :
      (∑ r, (b r)^2) + 2 * a i = (∑ r, (a r)^2) + 2 * a j + 2 := by
    have hi := hab i
    have hj := hab j
    simp only [if_true, if_neg h, if_neg h.symm, add_zero] at hi hj
    have e := changes_at_two (fun r => a r ^ 2) (fun r => b r ^ 2) h (by
      intro r hr hs
      have t := hab r
      simp only [if_neg hr, if_neg hs, add_zero] at t
      rw [t])
    rw [← hi, hj] at e
    rw [← hi]
    nlinarith

  have energy_slide (A : Matrix (Fin n) (Fin n) ℕ) {x y i j : Fin n} (h : x ≠ y) (hij : i ≠ j)
      (hi : 0 < A i x) (hj : 0 < A j y)
      (large : A i y + A j x + 2 < A i x + A j y) :
      energy (slide A x y i j) < energy A := by
    have e := changes_at_two (fun c => ∑ r, A r c ^ 2)
      (fun c => ∑ r, slide A x y i j r c ^ 2) h (by
        intro c hc hd
        simp [slide, hc, hd])
    have hx := cost_shift _ _ _ _ hij (slide_x (y := y) A hi)
    have hy := cost_shift _ _ _ _ hij.symm (slide_y A h hj)
    unfold energy
    omega


  let extremal (k : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
    lines k A ∧ (∀ B : Matrix (Fin n) (Fin n) ℕ, lines k B → A.permanent ≤ B.permanent) ∧
      (∀ B : Matrix (Fin n) (Fin n) ℕ, lines k B → B.permanent = A.permanent → energy A ≤ energy B)

  -- The least-energy tie break also appears in the earlier reduction R2.H2.R1.
  have choose_extremal {k : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (h : lines k A) :
      ∃ B : Matrix (Fin n) (Fin n) ℕ, extremal k B := by
    classical
    have ex : ∃ p : ℕ, ∃ X : Matrix (Fin n) (Fin n) ℕ, lines k X ∧ X.permanent = p :=
      ⟨_, A, h, rfl⟩
    obtain ⟨U, hu, pu⟩ := Nat.find_spec ex
    have ex' : ∃ e : ℕ, ∃ X : Matrix (Fin n) (Fin n) ℕ, lines k X ∧ X.permanent = Nat.find ex ∧ energy X = e :=
      ⟨_, U, hu, pu, rfl⟩
    obtain ⟨X, hx, px, exx⟩ := Nat.find_spec ex'
    refine ⟨X, hx, ?_, ?_⟩
    · intro B hB
      rw [px]
      exact Nat.find_min' ex ⟨B, hB, rfl⟩
    · intro B hB hp
      rw [exx]
      exact Nat.find_min' ex' ⟨B, hB, hp.trans px, rfl⟩

  -- Weight transfers by the two positive parts of the column difference.
  let excess (A : Matrix (Fin n) (Fin n) ℕ) (x y : Fin n) (i : Fin n) : ℕ := A i x - A i y

  have ex_balance {A : Matrix (Fin n) (Fin n) ℕ} {k : ℕ} (hA : lines k A) (x y : Fin n) :
      ∑ i : Fin n, excess A x y i = ∑ i : Fin n, excess A y x i := by
    have e := sum_congr (s₁ := univ) rfl (fun i _ => show
        excess A x y i + A i y = excess A y x i + A i x by unfold excess; omega)
    rw [sum_add_distrib, sum_add_distrib, hA.2 x, hA.2 y] at e
    omega

  let hit (A : Matrix (Fin n) (Fin n) ℕ) (x y : Fin n) (w : Fin n → ℕ) (i : Fin n) : ℕ :=
    ∑ j, w j * twoHole A x y i j

  have hit_balance (A : Matrix (Fin n) (Fin n) ℕ) {x y : Fin n} (h : x ≠ y) (i : Fin n) :
      oneHole A x i + hit A x y (excess A x y) i =
      oneHole A y i + hit A x y (excess A y x) i := by
    rw [expand_one A h, expand_one A h.symm]
    unfold hit
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [hole_swap A y x, hole_symm A x y j i, ← add_mul, ← add_mul]
    congr 1
    unfold excess
    omega

  have slide_bound {A : Matrix (Fin n) (Fin n) ℕ} {k : ℕ} (m : extremal k A) {x y i j : Fin n}
      (hp : 0 < excess A x y i) (hq : 0 < excess A y x j) :
      let a := hit A x y (excess A x y)
      let b := hit A x y (excess A y x)
      b i + a j ≤ a i + b j + 2 * twoHole A x y i j ∧
        (2 ≤ excess A x y i → b i + a j < a i + b j + 2 * twoHole A x y i j) := by
    dsimp only
    have h : x ≠ y := by rintro rfl; simp [excess] at hp
    have hij : i ≠ j := by rintro rfl; unfold excess at hp hq; omega
    have hi : 0 < A i x := by unfold excess at hp; omega
    have hj : 0 < A j y := by unfold excess at hq; omega
    have hy := lines_slide m.1 h hi hj
    have hle := m.2.1 _ hy
    have z := slide_permanent A h hi hj
    have s := hit_balance A h i
    have t := hit_balance A h j
    refine ⟨by omega, ?_⟩
    intro hl
    have dd : A i y + A j x + 2 < A i x + A j y := by unfold excess at hl hq; omega
    have e := energy_slide A h hij hi hj dd
    have ne : (slide A x y i j).permanent ≠ A.permanent :=
      fun eq => e.not_ge (m.2.2 _ hy eq)
    omega


  let cost (A : Matrix (Fin n) (Fin n) ℕ) (x y : Fin n) (u v : Fin n → ℕ) :=
    ∑ i, u i * hit A x y v i

  have cost_symm (A : Matrix (Fin n) (Fin n) ℕ) (x y : Fin n) (u v : Fin n → ℕ) :
      cost A x y u v = cost A x y v u := by
    unfold cost hit
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hole_symm A x y j i]
    ring

  -- At a tied minimum a transfer with surplus at least two cannot preserve
  -- the permanent, because its energy would drop. Average this strict
  -- inequality first with the surplus row fixed, then over both sides.
  have strict_row {A : Matrix (Fin n) (Fin n) ℕ} {k : ℕ} (e : extremal k A) {x y i : Fin n}
      (hu : 2 ≤ excess A x y i) :
      let u := excess A x y
      let v := excess A y x
      let d := ∑ j, v j
      d * hit A x y v i + cost A x y u v <
        d * hit A x y u i + cost A x y v v + 2 * hit A x y v i := by
    let u := excess A x y
    let v := excess A y x
    let a := hit A x y u
    let b := hit A x y v
    have pos : 0 < ∑ j, v j := by
      rw [show v = excess A y x from rfl, ← ex_balance e.1 x y]
      exact lt_of_lt_of_le (by omega : 0 < excess A x y i)
        (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
    obtain ⟨j, hp⟩ : ∃ j, 0 < v j := by
      by_contra! hz
      have h := sum_eq_zero (s := univ) (fun r _ => Nat.eq_zero_of_le_zero (hz r))
      omega
    have hj := mem_univ j
    have step (r : Fin n) (hr : 0 < v r) :
        v r * (b i + a r) < v r * (a i + b r + 2 * twoHole A x y i r) := by
      exact Nat.mul_lt_mul_of_pos_left ((slide_bound e (by omega : 0 < excess A x y i) hr).2 hu) hr
    have h : ∑ r, v r * (b i + a r) < ∑ r, v r * (a i + b r + 2 * twoHole A x y i r) := by
      apply sum_lt_sum _ ⟨j, hj, step j hp⟩
      intro r _
      by_cases hr : v r = 0
      · simp [hr]
      exact (step r (Nat.pos_of_ne_zero hr)).le
    simp only [mul_add, sum_add_distrib, ← sum_mul, mul_left_comm (v _) 2, ← mul_sum] at h
    change (∑ r, v r) * b i + cost A x y u v <
      (∑ r, v r) * a i + cost A x y v v + 2 * b i
    rw [cost_symm A x y u v]
    exact h


  have weighted_dot (u v a b : Fin n → ℕ) (w : Fin n → Fin n → ℕ)
      (hs : ∑ i, u i = ∑ j, v j)
      (hle : ∀ i j, 0 < u i → 0 < v j → b i + a j ≤ a i + b j + 2 * w i j)
      (hlt : ∃ i j, 0 < u i ∧ 0 < v j ∧ b i + a j < a i + b j + 2 * w i j) :
      (∑ r, v r) * (∑ i, u i * b i) + (∑ r, v r) * (∑ j, v j * a j) <
      (∑ r, v r) * (∑ i, u i * a i) + (∑ r, v r) * (∑ j, v j * b j) +
      2 * (∑ i, u i * ∑ j, v j * w i j) := by
    have expand (f g : Fin n → ℕ) :
        (∑ i, u i * ∑ j, v j * (f i + g j)) =
          (∑ r, v r) * (∑ i, u i * f i) + (∑ r, v r) * (∑ j, v j * g j) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hs]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [← expand b a, ← expand a b]
    have hh : 2 * (∑ i, u i * ∑ j, v j * w i j) =
        ∑ i, u i * ∑ j, v j * (2 * w i j) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    rw [hh, ← sum_add_distrib]
    have le (i j : Fin n) (hi : 0 < u i) :
        v j * (b i + a j) ≤ v j * (a i + b j) + v j * (2 * w i j) := by
      by_cases hj : v j = 0
      · simp [hj]
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ (hle i j hi (Nat.pos_of_ne_zero hj))
    apply sum_lt_sum
    · intro i _
      by_cases hi : u i = 0
      · simp [hi]
      rw [← mul_add, ← sum_add_distrib]
      exact Nat.mul_le_mul_left _ (sum_le_sum fun j _ => le i j (Nat.pos_of_ne_zero hi))
    · obtain ⟨i, j, hi, hj, lt⟩ := hlt
      refine ⟨i, mem_univ _, ?_⟩
      rw [← mul_add, ← sum_add_distrib]
      apply Nat.mul_lt_mul_of_pos_left _ hi
      apply sum_lt_sum (fun r _ => le i r hi)
      exact ⟨j, mem_univ _, by rw [← mul_add]; exact Nat.mul_lt_mul_of_pos_left lt hj⟩

  have excess_weight {A : Matrix (Fin n) (Fin n) ℕ} {k : ℕ} (e : extremal k A) {x y i : Fin n}
      (hu : 2 ≤ excess A x y i) :
      let u := excess A x y
      let v := excess A y x
      let m := ∑ j, v j
      2 * m * cost A x y u v <
        m * (cost A x y u u + cost A x y v v) + 2 * cost A x y u v := by
    let u := excess A x y
    let v := excess A y x
    have pos : 0 < ∑ j, v j := by
      rw [show v = excess A y x from rfl, ← ex_balance e.1 x y]
      exact lt_of_lt_of_le (by omega : 0 < excess A x y i)
        (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
    obtain ⟨j, hp⟩ : ∃ j, 0 < v j := by
      by_contra! hz
      have h := sum_eq_zero (s := univ) (fun r _ => Nat.eq_zero_of_le_zero (hz r))
      omega
    have hi : 0 < u i := Nat.lt_of_lt_of_le (by decide : 0 < 2) hu
    have h := weighted_dot u v (hit A x y u) (hit A x y v) (twoHole A x y)
      (ex_balance e.1 x y) (fun _ _ ha hb => (slide_bound e ha hb).1)
      ⟨i,j,hi,hp,(slide_bound e hi hp).2 hu⟩
    change (∑ j, v j) * cost A x y u v + (∑ j, v j) * cost A x y v u <
      (∑ j, v j) * cost A x y u u + (∑ j, v j) * cost A x y v v + 2 * cost A x y u v at h
    rw [cost_symm A x y v u, ← two_mul, ← mul_assoc, ← mul_add] at h
    exact h


  -- A block decomposition would give a transfer with zero cross terms.
  have across {A : Matrix (Fin n) (Fin n) ℕ} {S T : Finset (Fin n)} (hc : S.card = T.card)
      (block : ∀ i x, 0 < A i x → (i ∈ T ↔ x ∈ S))
      {i x : Fin n} (opp : ¬ (i ∈ T ↔ x ∈ S)) : oneHole A x i = 0 := by
    classical
    apply sum_eq_zero
    intro p _
    split
    next hp =>
      by_contra hn
      let t (r : Fin n) := if r ∈ T then 1 else (0 : ℕ)
      let s (c : Fin n) := if c ∈ S then 1 else (0 : ℕ)
      have total : ∑ c, t (p c) = ∑ c, s c := by
        rw [Equiv.sum_comp p t]
        simp [s, t, hc]
      have same : ∑ c ∈ univ.erase x, t (p c) = ∑ c ∈ univ.erase x, s c := by
        apply sum_congr rfl
        intro c h
        have a := prod_ne_zero_iff.mp hn c h
        simp only [s, t, block (p c) c (Nat.pos_of_ne_zero a)]
      have h : t (p x) = s x := by
        have h₁ := sum_erase_add _ (fun c => t (p c)) (mem_univ x)
        have h₂ := sum_erase_add _ s (mem_univ x)
        omega
      rw [hp] at h
      apply opp
      by_cases hi : i ∈ T <;> by_cases hx : x ∈ S <;> simp [t,s,hi,hx] at h ⊢
    next => rfl

  have strict_bridge {A : Matrix (Fin n) (Fin n) ℕ} {k : ℕ} (e : extremal k A) {i x j y : Fin n}
      (ha : 2 ≤ A i x) (hb : 0 < A j y) (h1 : A i y = 0) (h2 : A j x = 0) :
      0 < oneHole A x j + oneHole A y i := by
    have hxy : x ≠ y := by rintro rfl; omega
    have hij : i ≠ j := by rintro rfl; omega
    have hl : 2 * twoHole A x y i j ≤ oneHole A y j := by
      rw [← cross A hxy]
      exact le_trans (Nat.mul_le_mul_right _ ha)
        (single_le_sum (f := fun r => A r x * twoHole A x y r j)
          (fun _ _ => Nat.zero_le _) (mem_univ i))
    have hp : 0 < A i x := by omega
    have h := slide_permanent A hxy hp hb
    have he := energy_slide A hxy hij hp hb (by omega)
    have hs := lines_slide e.1 hxy hp hb
    have hm := e.2.1 _ hs
    have ne : (slide A x y i j).permanent ≠ A.permanent :=
      fun hq => he.not_ge (e.2.2 _ hs hq)
    omega

  have no_block {A : Matrix (Fin n) (Fin n) ℕ} {k : ℕ} (e : extremal k A) {i x : Fin n}
      (ha : 2 ≤ A i x) {S T : Finset (Fin n)} (hc : S.card = T.card)
      (block : ∀ r c, 0 < A r c → (r ∈ T ↔ c ∈ S)) (y : Fin n) :
      x ∈ S ↔ y ∈ S := by
    have hk : 0 < k := by
      have h : A i x ≤ ∑ r, A r x := single_le_sum (f := fun r => A r x) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [e.1.2 x] at h
      omega
    obtain ⟨j, hj⟩ : ∃ j, 0 < A j y := by
      by_contra! hz
      have h := sum_eq_zero (s := univ) (fun r _ => Nat.eq_zero_of_le_zero (hz r))
      rw [e.1.2 y] at h
      omega
    by_contra hn
    have hi := block i x (by omega)
    have hy := block j y hj
    have a : ¬ (i ∈ T ↔ y ∈ S) := fun g => hn (hi.symm.trans g)
    have b : ¬ (j ∈ T ↔ x ∈ S) := fun g => hn (g.symm.trans hy)
    have h1 : A i y = 0 := by
      by_contra he
      exact a (block i y (Nat.pos_of_ne_zero he))
    have h2 : A j x = 0 := by
      by_contra he
      exact b (block j x (Nat.pos_of_ne_zero he))
    have h := strict_bridge e ha hj h1 h2
    rw [across hc block b, across hc block a] at h
    omega


  let nbr (A : Matrix (Fin n) (Fin n) ℕ) (x : Fin n) := Finset.univ.filter (fun r => 0 < A r x)

  let fullSupport (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
    ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → S.card < (S.biUnion (nbr A)).card

  -- Equal line sums give the Hall mass bound as in the parent reduction R2.
  -- An equality cut is excluded here by the strict bridge estimate.
  have dense_support {A : Matrix (Fin n) (Fin n) ℕ} {k : ℕ} (e : extremal k A) {i x : Fin n}
      (hk : 0 < k) (ha : 2 ≤ A i x) : fullSupport A := by
    intro S hs hn
    let T := S.biUnion (nbr A)
    have front (r c : Fin n) (h : 0 < A r c) (hc : c ∈ S) : r ∈ T :=
      mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    have mass (c : Fin n) (hc : c ∈ S) : ∑ r ∈ T, A r c = k := by
      rw [← e.1.2 c]
      apply sum_subset (subset_univ _)
      intro r _ hr
      by_contra h
      exact hr (front r c (Nat.pos_of_ne_zero h) hc)
    have total : S.card * k = ∑ r ∈ T, ∑ c ∈ S, A r c := by
      calc
        S.card * k = ∑ c ∈ S, ∑ r ∈ T, A r c := by rw [sum_congr rfl mass]; simp
        _ = _ := sum_comm
    have le (r : Fin n) : ∑ c ∈ S, A r c ≤ k := by
      rw [← e.1.1 r]
      exact sum_le_sum_of_subset (subset_univ _)
    have hle : S.card ≤ T.card := by
      apply Nat.le_of_mul_le_mul_right _ hk
      rw [total]
      simpa using (sum_le_sum (s := T) (fun r _ => le r))
    by_contra! ht
    have card : S.card = T.card := Nat.le_antisymm hle ht
    have block (r c : Fin n) (h : 0 < A r c) : r ∈ T ↔ c ∈ S := by
      refine ⟨fun hr => ?_, front r c h⟩
      by_contra hc
      have lt : ∑ z ∈ S, A r z < k := by
        have hl : ∑ z ∈ insert c S, A r z ≤ ∑ z, A r z :=
          sum_le_sum_of_subset (subset_univ _)
        rw [sum_insert hc, e.1.1 r] at hl
        omega
      have bad : ∑ t ∈ T, ∑ z ∈ S, A t z < ∑ _t ∈ T, k :=
        sum_lt_sum (fun t _ => le t) ⟨r,hr,lt⟩
      rw [← total, card] at bad
      simp at bad
    apply hn
    obtain ⟨c, hc⟩ := hs
    have hx := (no_block e ha card block c).mpr hc
    exact eq_univ_of_forall (fun y => (no_block e ha card block y).mp hx)


  have cell_bound {A : Matrix (Fin n) (Fin n) ℕ} {k : ℕ} (e : extremal k A)
      (hk : 3 ≤ k) (hkn : k ≤ n) (i x : Fin n) : A i x < k := by
    have hu : A i x ≤ ∑ r, A r x :=
      single_le_sum (f := fun r => A r x) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [e.1.2 x] at hu
    by_contra! he
    have hs : ({x} : Finset (Fin n)) ≠ univ := by
      intro h
      have c := congrArg Finset.card h
      simp at c
      omega
    have grow := dense_support e (by omega) (by omega : 2 ≤ A i x)
      {x} (singleton_nonempty x) hs
    rw [singleton_biUnion, card_singleton] at grow
    have small : nbr A x ⊆ {i} := by
      intro j hj
      have pos := (mem_filter.mp hj).2
      by_contra heq
      have hm : A i x + A j x ≤ ∑ r, A r x := by
        have ne : j ≠ i := by simpa using heq
        have := sum_le_sum_of_subset (f := fun r => A r x)
          (subset_univ ({j,i} : Finset (Fin n)))
        simpa [ne, add_comm] using this
      rw [e.1.2 x] at hm
      omega
    simpa using (lt_of_lt_of_le grow (card_le_card small))

  -- The cubic borderline case. A four-cycle through a double would force
  -- two rows to occupy the same remaining column.
  let spike (a i : Fin n) : ℕ := if i = a then 1 else 0

  have sum_spike (a : Fin n) : ∑ i, spike a i = 1 := by simp [spike]

  have extract (f : Fin n → ℕ) (a : Fin n) (ha : 0 < f a) :
      ∃ g : Fin n → ℕ, (∀ i, f i = spike a i + g i) ∧ ∑ i, f i = 1 + ∑ i, g i := by
    let g i := f i - spike a i
    have eq (i : Fin n) : f i = spike a i + g i := by
      by_cases h : i = a
      · subst i; simp [spike, g]; omega
      · simp [h, spike, g]
    refine ⟨g, eq, ?_⟩
    rw [sum_congr rfl (fun i _ => eq i), sum_add_distrib, sum_spike]

  have two_points (f : Fin n → ℕ) (h : ∑ i, f i = 2) :
      ∃ a b : Fin n, ∀ i, f i = spike a i + spike b i := by
    have pick (g : Fin n → ℕ) (hp : 0 < ∑ i, g i) : ∃ i, 0 < g i := by
      by_contra! hn
      have hz := sum_eq_zero (s := univ) (fun i _ => Nat.eq_zero_of_le_zero (hn i))
      omega
    obtain ⟨a, ha⟩ := pick f (by omega)
    obtain ⟨g, eg, hg⟩ := extract f a ha
    obtain ⟨b, hb⟩ := pick g (by omega)
    obtain ⟨w, ew, hw⟩ := extract g b hb
    refine ⟨a,b,fun i => ?_⟩
    have le : w i ≤ ∑ j, w j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [eg i, ew i, show w i = 0 by omega, add_zero]

  have cubic_shape {A : Matrix (Fin n) (Fin n) ℕ} (e : extremal 3 A) (hn : 3 ≤ n)
      {i x : Fin n} (ha : 2 ≤ A i x) :
      ∃ h y a b : Fin n, x ≠ y ∧ A i y = 0 ∧ h ≠ i ∧
        (∀ r, A r x = 2 * spike i r + spike h r) ∧
        (∀ r, A r y = spike h r + (spike a r + spike b r)) := by
    have ax : A i x = 2 := by have := cell_bound e le_rfl hn i x; omega
    obtain ⟨g, eg, hg⟩ := extract (fun r => A r x) i (by omega)
    obtain ⟨p,q,eq⟩ := two_points g (by have := e.1.2 x; omega)
    have xi := eg i
    rw [eq] at xi
    have hx : ∃ h, h ≠ i ∧ ∀ r, A r x = 2 * spike i r + spike h r := by
      by_cases hp : i = p
      · subst p
        refine ⟨q,?_,fun r => ?_⟩
        · intro he; subst q; simp [ax, spike] at xi
        rw [eg r, eq]
        omega
      have hq : i = q := by
        by_contra hq
        simp [ax, spike, hp, hq] at xi
      subst q
      refine ⟨p,Ne.symm hp,fun r => ?_⟩
      rw [eg r, eq]
      omega
    obtain ⟨h, hne, eh⟩ := hx
    have ih : A h x = 1 := by simp [eh, spike, hne]
    have hy : ∃ y, x ≠ y ∧ 0 < A h y ∧ A i y = 0 := by
      by_contra! ne
      have hz : ∀ c ∈ univ.erase x, A h c ≤ A i c := by
        intro c hc
        have nxc := (mem_erase.mp hc).1.symm
        by_cases hh : 0 < A h c
        · have hi := ne c nxc hh
          have hu := cell_bound e le_rfl hn h c
          by_contra! hgt
          have eq1 : A i c = 1 := by omega
          have eq2 : A h c = 2 := by omega
          have pair : ∀ r, A r c = 2 * spike h r + spike i r := by
            intro r
            by_cases rh : r = h
            · subst r; simp [spike, hne, eq2]
            by_cases ri : r = i
            · subst r; simp [spike, hne.symm, eq1]
            have le := sum_le_sum_of_subset (f := fun t => A t c)
              (subset_univ ({r,h,i} : Finset (Fin n)))
            rw [e.1.2 c] at le
            simp [rh, ri, hne, eq1, eq2] at le
            simp [spike, rh, ri, show A r c = 0 by omega]
          have small : ({x,c} : Finset (Fin n)) ≠ univ := by
            intro he
            have := congrArg card he
            simp [nxc] at this
            omega
          have grow := dense_support e (by decide) ha {x,c} (insert_nonempty ..) small
          have sub : ({x,c} : Finset (Fin n)).biUnion (nbr A) ⊆ {i,h} := by
            intro r hr
            obtain ⟨t,ht,hm⟩ := mem_biUnion.mp hr
            have pos := (mem_filter.mp hm).2
            by_contra hri
            simp at hri
            simp at ht
            rcases ht with rfl|rfl
            · simp [eh, spike, hri.1,hri.2] at pos
            · simp [pair, spike, hri.1,hri.2] at pos
          have := lt_of_lt_of_le grow (card_le_card sub)
          simp [nxc,hne.symm] at this
        · omega
      have le := sum_le_sum hz
      have r1 := sum_erase_add _ (A h) (mem_univ x)
      have r2 := sum_erase_add _ (A i) (mem_univ x)
      rw [e.1.1] at r1 r2
      omega
    obtain ⟨y,hxy,hy,zy⟩ := hy
    obtain ⟨f,ef,hf⟩ := extract (fun r => A r y) h hy
    obtain ⟨a,b,ab⟩ := two_points f (by have := e.1.2 y; omega)
    exact ⟨h,y,a,b,hxy,zy,hne,eh,fun r => by rw [ef r, ab]⟩


  have triangle {A : Matrix (Fin n) (Fin n) ℕ} {k : ℕ} (e : extremal k A) {i x y a b : Fin n}
      (left : ∀ r, excess A x y r = 2 * spike i r)
      (right : ∀ r, excess A y x r = spike a r + spike b r) :
      twoHole A x y i a + twoHole A x y i b < twoHole A x y a b := by
    have big : 2 ≤ excess A x y i := by simp [left,spike]
    have ne : x ≠ y := by intro he; subst x; simp [excess] at big
    have u (r : Fin n) : hit A x y (excess A x y) r = 2 * twoHole A x y r i := by
      unfold hit
      simp only [left, spike, mul_assoc, ← mul_sum, ite_mul, one_mul, zero_mul,
        sum_ite_eq',mem_univ,if_true]
    have v (r : Fin n) : hit A x y (excess A y x) r =
        twoHole A x y r a + twoHole A x y r b := by
      unfold hit
      simp only [right, spike, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
        sum_ite_eq',mem_univ,if_true]
    have m : ∑ r, excess A y x r = 2 := by simp [right, sum_add_distrib, sum_spike]
    have aa : cost A x y (excess A y x) (excess A y x) =
        2 * twoHole A x y a b := by
      unfold cost
      simp only [right, spike, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
        sum_ite_eq',mem_univ,if_true]
      rw [v,v,hole_diag A ne, hole_diag A ne, hole_symm A x y b a]
      omega
    have ab : cost A x y (excess A x y) (excess A y x) =
        2 * hit A x y (excess A y x) i := by
      unfold cost
      simp only [left, spike, mul_assoc, ← mul_sum, ite_mul, one_mul, zero_mul,
        sum_ite_eq',mem_univ,if_true]
    have he := strict_row e big
    dsimp only at he
    rw [m, ab, aa, u, v, hole_diag A ne] at he
    omega

  have cubic_triangle {A : Matrix (Fin n) (Fin n) ℕ} (e : extremal 3 A) {x y i h a b : Fin n}
      (zy : A i y = 0)
      (xx : ∀ r, A r x = 2 * spike i r + spike h r)
      (yy : ∀ r, A r y = spike h r + (spike a r + spike b r)) :
      twoHole A x y i a + twoHole A x y i b < twoHole A x y a b := by
    have hzero : spike a i + spike b i = 0 := by have := yy i; omega
    apply triangle e
    · intro r
      unfold excess
      rw [xx, yy]
      by_cases h : r = i
      · subst r; omega
      · simp [spike,h]
    · intro r
      unfold excess
      rw [xx, yy]
      by_cases h : r = i
      · subst r; omega
      · simp [spike,h]


  have fill_unique (f : Fin n → ℕ) {x y : Fin n}
      (hxy : x ≠ y) (hf : f x + f y = ∑ c, f c)
      {c : Fin n} (hc : c ≠ x) (hp : 0 < f c) : c = y := by
    by_contra hn
    have h := sum_le_sum_of_subset (f := f) (subset_univ ({c,x,y} : Finset (Fin n)))
    simp [hc, hn, hxy] at h
    omega

  have double_forced (A : Matrix (Fin n) (Fin n) ℕ) {x y a b i h v : Fin n} (hi : i ≠ h)
      (ia : i ≠ a) (ib : i ≠ b) (ha : h ≠ a) (hb : h ≠ b)
      (onlyi : ∀ c, c ≠ x → c ≠ y → 0 < A i c → c = v)
      (onlyh : ∀ c, c ≠ x → c ≠ y → 0 < A h c → c = v) :
      twoHole A x y a b = 0 := by
    apply sum_eq_zero
    intro p _
    split
    next hp =>
      by_contra hn
      have assign (r : Fin n) (ra : r ≠ a) (rb : r ≠ b)
          (only : ∀ c, c ≠ x → c ≠ y → 0 < A r c → c = v) : p v = r := by
        obtain ⟨c,hc⟩ := p.surjective r
        have cx : c ≠ x := fun eq => ra (hc.symm.trans ((congrArg p eq).trans hp.1))
        have cy : c ≠ y := fun eq => rb (hc.symm.trans ((congrArg p eq).trans hp.2))
        have hm : c ∈ (univ.erase x).erase y :=
          mem_erase.mpr ⟨cy, mem_erase.mpr ⟨cx,mem_univ _⟩⟩
        have pos := Nat.pos_of_ne_zero (prod_ne_zero_iff.mp hn c hm)
        rw [hc] at pos
        exact (congrArg p (only c cx cy pos).symm).trans hc
      exact hi ((assign i ia ib onlyi).symm.trans (assign h ha hb onlyh))
    next => rfl

  have avoid_square {A : Matrix (Fin n) (Fin n) ℕ} (e : extremal 3 A) {i x h v : Fin n} (hn : 3 ≤ n)
      (hi : 2 ≤ A i x) (he : h ≠ i) (hx : 0 < A h x)
      (hv : v ≠ x) (hu : 0 < A i v) : A h v = 0 := by
    by_contra hhv
    obtain ⟨r,y,a,b,xy,zy,ri,xx,yy⟩ := cubic_shape e hn hi
    have hr : h = r := by
      by_contra hh
      simp [xx, spike, he, hh] at hx
    subst r
    have yv : y ≠ v := fun f => by rw [f] at zy; omega
    have hx1 : A h x = 1 := by simp [xx,spike,he]
    have hy1 : 1 ≤ A h y := by rw [yy]; simp [spike]
    have hz := sum_le_sum_of_subset (f := A h) (subset_univ ({x,y,v} : Finset (Fin n)))
    simp [xy,Ne.symm hv,yv,e.1.1,hx1] at hz
    have abc : A h y = 1 := by omega
    have ia : i ≠ a := by intro eq; subst a; simp [yy, spike] at zy
    have ib : i ≠ b := by intro eq; subst b; simp [yy, spike] at zy
    have ha : h ≠ a := by intro eq; subst a; simp [yy, spike] at abc
    have hb : h ≠ b := by intro eq; subst b; simp [yy, spike] at abc
    have onlyi (c : Fin n) (cx : c ≠ x) (_ : c ≠ y) (p : 0 < A i c) : c = v := by
      have le := sum_le_sum_of_subset (f := A i) (subset_univ ({x,v} : Finset (Fin n)))
      simp [Ne.symm hv, e.1.1] at le
      apply fill_unique (A i) (Ne.symm hv) _ cx p
      rw [e.1.1]
      omega
    have onlyh (c : Fin n) (cx : c ≠ x) (cy : c ≠ y) (p : 0 < A h c) : c = v := by
      by_contra cv
      have le := sum_le_sum_of_subset (f := A h)
        (subset_univ ({c,x,y,v} : Finset (Fin n)))
      simp [cx,cy,cv,xy,Ne.symm hv,yv,e.1.1,hx1,abc] at le
      omega
    have z := cubic_triangle e zy xx yy
    rw [double_forced A he.symm ia ib ha hb onlyi onlyh] at z
    omega


  have empty_minor {A : Matrix (Fin n) (Fin n) ℕ} {x v i j r : Fin n} (ji : j ≠ i) (ri : r ≠ i)
      (forced : ∀ z, z ≠ x → 0 < A i z → z = v) :
      twoHole A x v j r = 0 := by
    apply sum_eq_zero
    intro p _
    split
    next hp =>
      obtain ⟨c,hc⟩ := p.surjective i
      have cx : c ≠ x := fun eq => ji (hp.1.symm.trans ((congrArg p eq).symm.trans hc))
      have cv : c ≠ v := fun eq => ri (hp.2.symm.trans ((congrArg p eq).symm.trans hc))
      apply prod_eq_zero (i := c) (mem_erase.mpr ⟨cv,mem_erase.mpr ⟨cx,mem_univ _⟩⟩)
      rw [hc]
      by_contra he
      exact cv (forced _ cx (Nat.pos_of_ne_zero he))
    next => rfl

  have wide_square {A : Matrix (Fin n) (Fin n) ℕ} {x v h i : Fin n} {d : ℕ} (hd : 3 ≤ d)
      (e : extremal (d+1) A) (xv : x ≠ v) (hi : h ≠ i)
      (xx : ∀ r, A r x = d * spike i r + spike h r) (one : A i v = 1)
      (forced : ∀ z, z ≠ x → 0 < A i z → z = v) : A h v = 0 := by
    by_contra hn
    have pivot : A i x = d := by simp [xx,spike,hi.symm]
    have big : 2 ≤ excess A x v i := by unfold excess; omega
    have pos : 0 < excess A x v i := by omega
    have only (r : Fin n) (ri : r ≠ i) : excess A x v r = 0 := by
      by_cases rh : r = h
      · subst r
        have hh : A h x = 1 := by simp [xx, spike, hi]
        unfold excess
        omega
      · simp [excess, xx, spike, ri, rh]
    have zero : excess A v x i = 0 := by unfold excess; omega
    obtain ⟨j,hj⟩ : ∃ j, 0 < excess A v x j := by
      by_contra! he
      have z := sum_eq_zero (s := univ) (fun r _ => Nat.eq_zero_of_le_zero (he r))
      rw [← ex_balance e.1 x v] at z
      have := single_le_sum (f := excess A x v) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    have ji : j ≠ i := by intro eq; subst j; omega
    have a : hit A x v (excess A x v) i = 0 := by
      apply sum_eq_zero
      intro r _
      by_cases ri : r = i
      · subst r; simp [hole_diag A xv]
      · simp [only r ri]
    have b : hit A x v (excess A v x) j = 0 := by
      apply sum_eq_zero
      intro r _
      by_cases ri : r = i
      · subst r; simp [zero]
      · simp [empty_minor ji ri forced]
    have low : 2 * twoHole A x v i j ≤ hit A x v (excess A x v) j := by
      rw [hole_symm A x v i j]
      unfold hit
      exact le_trans (Nat.mul_le_mul_right _ big)
        (single_le_sum (f := fun r => excess A x v r * twoHole A x v j r)
          (fun _ _ => Nat.zero_le _) (mem_univ i))
    have bound := (slide_bound e pos hj).2 big
    rw [a,b] at bound
    omega

  have near_max {A : Matrix (Fin n) (Fin n) ℕ} {x i : Fin n} {d : ℕ} (hd : 2 ≤ d) (hn : d + 1 ≤ n)
      (e : extremal (d+1) A) (pivot : A i x = d) :
      ∃ h v : Fin n, h ≠ i ∧ x ≠ v ∧ (∀ r, A r x = d * spike i r + spike h r) ∧
        A i v = 1 ∧ A h v = 0 ∧ (∀ z, z ≠ x → 0 < A i z → z = v) := by
    have pick (f : Fin n → ℕ) (a : Fin n) (hf : ∑ t, f t = d + 1) (ha : f a = d) :
        ∃ b, a ≠ b ∧ f b = 1 ∧ (∀ t, t ≠ a → 0 < f t → t = b) ∧
          (∀ t, f t = d * spike a t + spike b t) := by
      have he := sum_erase_add _ f (mem_univ a)
      obtain ⟨b,hb,hpos⟩ : ∃ b ∈ univ.erase a, 0 < f b := by
        by_contra! hz
        have z := sum_eq_zero (s := univ.erase a) (fun r hr => Nat.eq_zero_of_le_zero (hz r hr))
        omega
      have hab := (mem_erase.mp hb).1.symm
      have le := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hb
      have one : f b = 1 := by omega
      refine ⟨b,hab,one,fun t ht hp => fill_unique f hab (by omega) ht hp,?_⟩
      intro t
      by_cases ta : t = a
      · subst t; simp [spike,hab,ha]
      by_cases tb : t = b
      · subst t; simp [spike,hab.symm,one]
      have h : f t = 0 := by
        by_contra hp
        exact tb (fill_unique f hab (by omega) ta (Nat.pos_of_ne_zero hp))
      simp [h,spike,ta,tb]
    obtain ⟨h,ih,hx,_,xx⟩ := pick (fun r => A r x) i (e.1.2 x) pivot
    obtain ⟨v,xv,iv,forced,_⟩ := pick (A i) x (e.1.1 i) pivot
    refine ⟨h,v,ih.symm,xv,xx,iv,?_,forced⟩
    by_cases d2 : d = 2
    · rw [d2] at e hn pivot
      exact avoid_square e hn (by omega : 2 ≤ A i x) ih.symm (by omega) xv.symm (by omega)
    exact wide_square (by omega) e xv ih.symm xx iv forced

  -- Delete the rows and columns meeting a peak of size k-1.
  -- The third minors below only see this smaller matrix.
  let core (A : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n) : Matrix (Fin n) (Fin n) ℕ := fun j y =>
    if j = h ∨ j = i ∨ y = x ∨ y = v then 0 else A j y

  let third (D : Matrix (Fin n) (Fin n) ℕ) (x v h i y j : Fin n) : ℕ :=
    ∑ p : Equiv.Perm (Fin n), if p x = h ∧ p y = j ∧ p v = i then
      ∏ z ∈ ((univ.erase x).erase y).erase v, D (p z) z else 0

  have third_flip (A : Matrix (Fin n) (Fin n) ℕ) (x v h i y j : Fin n) (xy : x ≠ y) (xv : x ≠ v) :
      third A x v h i y j = third A x v h j y i := by
    classical
    unfold third
    let e := Equiv.mulRight (Equiv.swap y v)
    refine Eq.trans ?_ (Equiv.sum_comp e _)
    apply sum_congr rfl
    intro p _
    change _ = (if (p * Equiv.swap y v) x = h ∧ (p * Equiv.swap y v) y = i ∧
      (p * Equiv.swap y v) v = j then ∏ z ∈ ((univ.erase x).erase y).erase v,
        A ((p * Equiv.swap y v) z) z else 0)
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne xy xv,
      Equiv.swap_apply_left, Equiv.swap_apply_right, and_comm]
    split
    · apply prod_congr rfl
      intro z hz
      rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hz).2).1
        (mem_erase.mp hz).1]
    · rfl

  have third_core (A : Matrix (Fin n) (Fin n) ℕ) (x v h i y j : Fin n) :
      third (core A x v h i) x v h i y j = third A x v h i y j := by
    unfold third
    apply sum_congr rfl
    intro p _
    split
    next hp =>
      apply prod_congr rfl
      intro z hz
      have zv := (mem_erase.mp hz).1
      have zx := (mem_erase.mp (mem_erase.mp (mem_erase.mp hz).2).2).1
      have zh : p z ≠ h := by rw [← hp.1]; exact p.injective.ne zx
      have zi : p z ≠ i := by rw [← hp.2.2]; exact p.injective.ne zv
      simp [core, zh, zi, zx, zv]
    next => rfl

  have expand_two (A : Matrix (Fin n) (Fin n) ℕ) {x y v : Fin n} (xy : x ≠ y) (xv : x ≠ v)
      (yv : y ≠ v) (h i : Fin n) :
      twoHole A x y h i = ∑ j, A j v * third A x v h i y j := by
    classical
    simp_rw [third_flip A x v h i y _ xy xv]
    unfold third twoHole
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Equiv.Perm (Fin n))))]
    apply sum_congr rfl
    intro p _
    rw [sum_eq_single (p v)]
    · by_cases hx : p x = h
      · by_cases hy : p y = i
        · simp only [hx,hy,and_self,if_true]
          have hm : v ∈ (univ.erase x).erase y :=
            mem_erase.mpr ⟨yv.symm, mem_erase.mpr ⟨xv.symm, mem_univ _⟩⟩
          exact (mul_prod_erase _ (fun c => A (p c) c) hm).symm
        · simp [hy]
      · simp [hx]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp


  let trim (a : Fin n) (f : Fin n → ℕ) (r : Fin n) := if r = a then 0 else f r

  have fixed_rest {A : Matrix (Fin n) (Fin n) ℕ} {x v h i y j : Fin n} (xv : x ≠ v) (yv : y ≠ v)
      (hi : h ≠ i) (ji : j ≠ i) (one : A i v = 1)
      (forced : ∀ c, c ≠ x → 0 < A i c → c = v) :
      twoHole A x y h j = third (core A x v h i) x v h i y j := by
    rw [third_core]
    unfold twoHole third
    apply sum_congr rfl
    intro p _
    by_cases hx : p x = h
    · by_cases hy : p y = j
      · by_cases hv : p v = i
        · simp only [hx,hy,hv,and_self,if_true]
          have hm : v ∈ (univ.erase x).erase y :=
            mem_erase.mpr ⟨yv.symm, mem_erase.mpr ⟨xv.symm, mem_univ _⟩⟩
          have eq := mul_prod_erase _ (fun c => A (p c) c) hm
          rw [hv,one,one_mul] at eq
          exact eq.symm
        · simp only [hx,hy,hv,and_self,and_false,if_true,if_false]
          obtain ⟨c,hc⟩ := p.surjective i
          have cx : c ≠ x := fun e => hi (hx.symm.trans ((congrArg p e).symm.trans hc))
          have cy : c ≠ y := fun e => ji (hy.symm.trans ((congrArg p e).symm.trans hc))
          apply prod_eq_zero (i := c) (mem_erase.mpr ⟨cy,mem_erase.mpr ⟨cx,mem_univ _⟩⟩)
          rw [hc]
          by_contra he
          exact hv ((congrArg p (forced _ cx (Nat.pos_of_ne_zero he))).symm.trans hc)
      · simp [hy]
    · simp [hx]

  have border_rest (A : Matrix (Fin n) (Fin n) ℕ) {x v y : Fin n} (h i : Fin n) (xy : x ≠ y) (xv : x ≠ v)
      (yv : y ≠ v) :
      twoHole A x y h i =
        ∑ j, trim i (fun r => A r v) j * third (core A x v h i) x v h i y j := by
    rw [expand_two A xy xv yv]
    apply sum_congr rfl
    intro j _
    rw [third_core]
    by_cases ne : j = i
    · subst j
      have zero : third A x v h i y i = 0 := by
        apply sum_eq_zero
        intro p _
        exact if_neg (fun e => yv (p.injective (e.2.1.trans e.2.2.symm)))
      simp [zero]
    · simp [trim,ne]

  have expand_row (A : Matrix (Fin n) (Fin n) ℕ) (x : Fin n) {h j : Fin n} (hj : h ≠ j) :
      oneHole A x j = ∑ y, trim x (A h) y * twoHole A x y h j := by
    classical
    simp_rw [hole_symm A x _ h j]
    unfold oneHole twoHole
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Equiv.Perm (Fin n))))]
    apply sum_congr rfl
    intro p _
    by_cases hx : p x = j
    · rw [sum_eq_single (p.symm h)]
      · have hne : p.symm h ≠ x := by
          intro eq
          exact hj ((p.apply_symm_apply h).symm.trans ((congrArg p eq).trans hx))
        have hm := mem_erase.mpr ⟨hne, mem_univ _⟩
        have eq := mul_prod_erase _ (fun z => A (p z) z) hm
        rw [p.apply_symm_apply] at eq
        simpa only [hx,trim,if_neg hne,p.apply_symm_apply,and_self,if_true] using eq.symm
      · intro y _ hy
        have e : p y ≠ h := fun f => hy ((p.symm_apply_apply y).symm.trans (congrArg p.symm f))
        simp [e]
      · simp
    · simp [hx]


  let form (D : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n) (r c : Fin n → ℕ) :=
    ∑ z, c z * ∑ t, r t * third D x v h i z t

  have cost_outside {A : Matrix (Fin n) (Fin n) ℕ} {x v h i j : Fin n} (xv : x ≠ v)
      (hi : h ≠ i) (ji : j ≠ i) (jh : j ≠ h)
      (one : A i v = 1) (zero : A h v = 0)
      (forced : ∀ c, c ≠ x → 0 < A i c → c = v) :
      oneHole A x j =
        ∑ z, trim x (A h) z * third (core A x v h i) x v h i z j := by
    rw [expand_row A x jh.symm]
    apply sum_congr rfl
    intro y _
    by_cases yv : y = v
    · subst y; simp [trim, zero]
    rw [fixed_rest xv yv hi ji one forced]

  have cost_pivot {A : Matrix (Fin n) (Fin n) ℕ} {x v h i : Fin n} (xv : x ≠ v)
      (hi : h ≠ i) (zero : A h v = 0) :
      oneHole A x i =
        form (core A x v h i) x v h i (trim i (fun t => A t v)) (trim x (A h)) := by
    unfold form
    rw [expand_row A x hi]
    apply sum_congr rfl
    intro y _
    by_cases yv : y = v
    · subst y; simp [trim,zero]
    by_cases yx : x = y
    · subst y; simp [trim]
    rw [border_rest A h i yx xv yv]

  have cost_other (A : Matrix (Fin n) (Fin n) ℕ) {d : ℕ} {x y i h : Fin n} (xy : x ≠ y)
      (xx : ∀ r, A r x = d * spike i r + spike h r) (j : Fin n) :
      oneHole A y j = d * twoHole A x y i j + twoHole A x y h j := by
    rw [← cross A xy]
    simp only [xx, add_mul, sum_add_distrib, spike, mul_assoc, ← mul_sum, ite_mul, one_mul,
      zero_mul, sum_ite_eq', mem_univ, if_true]

  -- Let r,c be the two deleted borders and F the residual minor weights.
  -- At a peak of multiplicity d a transfer from (i,x) against (j,y) changes
  -- the permanent by the two linear terms minus the bilinear and cell terms,
  -- minus another nonnegative (d-2) times the two-column minor.
  have no_inside {A : Matrix (Fin n) (Fin n) ℕ} {x v h i : Fin n} {d : ℕ} (hd : 2 ≤ d)
      (e : extremal (d+1) A) (xv : x ≠ v)
      (hi : h ≠ i) (xx : ∀ r, A r x = d * spike i r + spike h r)
      (one : A i v = 1) (zero : A h v = 0)
      (forced : ∀ c, c ≠ x → 0 < A i c → c = v)
      {y j : Fin n} (positive : 0 < core A x v h i j y) :
      let D := core A x v h i
      let r := trim i (fun t => A t v)
      let c := trim x (A h)
      form D x v h i r c + third D x v h i y j <
        (∑ t, r t * third D x v h i y t) + ∑ z, c z * third D x v h i z j := by
    have pi : A i x = d := by simp [xx, spike, hi.symm]
    have sides : j ≠ h ∧ j ≠ i ∧ y ≠ x ∧ y ≠ v ∧ 0 < A j y := by
      unfold core at positive
      split at positive
      next => omega
      next neg => simp only [not_or] at neg; exact ⟨neg.1,neg.2.1,neg.2.2.1,neg.2.2.2,positive⟩
    obtain ⟨jh,ji,yx,yv,hp⟩ := sides
    have sy : A i y = 0 := by
      by_contra hn
      exact yv (forced y yx (Nat.pos_of_ne_zero hn))
    have sx : A j x = 0 := by simp [xx,spike,ji,jh]
    have two : 0 < A i x := by omega
    have he := energy_slide A yx.symm ji.symm two hp (by omega)
    have hs := lines_slide e.1 yx.symm two hp
    have hm := e.2.1 _ hs
    have ne : (slide A x y i j).permanent ≠ A.permanent :=
      fun hq => he.not_ge (e.2.2 _ hs hq)
    have move := slide_permanent A yx.symm two hp
    rw [cost_other A yx.symm xx i, cost_other A yx.symm xx j,
      hole_diag A yx.symm, cost_outside xv hi ji jh one zero forced,
      cost_pivot xv hi zero, border_rest A h i yx.symm xv yv,
      fixed_rest xv yv hi ji one forced] at move
    have weak := Nat.mul_le_mul_right (twoHole A x y i j) hd
    dsimp only
    rw [mul_zero] at move
    omega


  -- An occupied cell joining the deficit supports contradicts the move bound.
  have positive_corner (F : Fin n → Fin n → ℕ) (r c : Fin n → ℕ)
      {j y : Fin n} (hj : 0 < r j) (hy : 0 < c y) :
      (∑ t, r t * F y t) + (∑ z, c z * F z j) ≤
        (∑ z, c z * ∑ t, r t * F z t) + F y j := by
    have h (z : Fin n) : F z j ≤ ∑ t, r t * F z t := by
      calc
        F z j ≤ r j * F z j := Nat.le_mul_of_pos_left _ hj
        _ ≤ _ := single_le_sum (f := fun t => r t * F z t) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have rest : (∑ z ∈ univ.erase y, c z * F z j) ≤
        ∑ z ∈ univ.erase y, c z * ∑ t, r t * F z t :=
      sum_le_sum (fun z _ => Nat.mul_le_mul_left _ (h z))
    have pivot : (∑ t, r t * F y t) + c y * F y j ≤
        c y * (∑ t, r t * F y t) + F y j := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
      rw [hd, Nat.succ_mul, Nat.succ_mul]
      have := Nat.mul_le_mul_left d (h y)
      omega
    rw [← sum_erase_add _ (fun z => c z * F z j) (mem_univ y),
      ← sum_erase_add _ (fun z => c z * ∑ t, r t * F z t) (mem_univ y)]
    omega

  let margins (d : ℕ) (D : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n) (r c : Fin n → ℕ) : Prop :=
    (∑ t, r t) = d ∧ (∑ z, c z) = d ∧
    (∀ t, (∑ z, D t z) + r t = if t = h ∨ t = i then 0 else d + 1) ∧
    (∀ z, (∑ t, D t z) + c z = if z = x ∨ z = v then 0 else d + 1)

  have core_margins {A : Matrix (Fin n) (Fin n) ℕ} {x v h i : Fin n} {d : ℕ} (reg : lines (d+1) A)
      (hi : h ≠ i) (xx : ∀ r, A r x = d * spike i r + spike h r)
      (one : A i v = 1) (zero : A h v = 0)
      (forced : ∀ z, z ≠ x → 0 < A i z → z = v) :
      margins d (core A x v h i) x v h i (trim i (fun t => A t v)) (trim x (A h)) := by
    have hx : A h x = 1 := by simp [xx, spike, hi]
    have trimmed (f : Fin n → ℕ) (a : Fin n) :
        (∑ t, trim a f t) + f a = ∑ t, f t := by
      have eq := sum_congr (s₁ := univ) rfl (fun t _ => show
          trim a f t + (if t = a then f a else 0) = f t by
        by_cases ht : t = a <;> simp [trim,ht])
      simpa only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] using eq
    refine ⟨?_, ?_, ?_, ?_⟩
    · have he := trimmed (fun t => A t v) i
      rw [one, reg.2 v] at he
      omega
    · have he := trimmed (A h) x
      rw [hx, reg.1 h] at he
      omega
    · intro t
      by_cases th : t = h
      · subst t; simp [core,trim,hi,zero]
      by_cases ti : t = i
      · subst t; simp [core,trim]
      have z : A t x = 0 := by simp [xx,spike,th,ti]
      have eq : ∀ y, core A x v h i t y = trim v (A t) y := by
        intro y
        by_cases yx : y = x
        · subst y; simp [core,trim,z]
        · simp [core,trim,yx,th,ti]
      simp only [eq, trim, if_neg ti, if_neg (show ¬(t = h ∨ t = i) by tauto)]
      simpa only [trim, reg.1] using trimmed (A t) v
    · intro z
      by_cases zx : z = x
      · subst z; simp [core,trim]
      by_cases zv : z = v
      · subst z; simp [core,trim,zero]
      have az : A i z = 0 := by
        by_contra he
        exact zv (forced _ zx (Nat.pos_of_ne_zero he))
      have eq : ∀ t, core A x v h i t z = trim h (fun r => A r z) t := by
        intro t
        by_cases ti : t = i
        · subst t; simp [core,trim,az]
        · simp [core,trim,zx,zv,ti]
      simp only [eq, trim, if_neg zx, if_neg (show ¬(z = x ∨ z = v) by tauto)]
      simpa only [trim, reg.2] using trimmed (fun r => A r z) h


  let separated (D : Matrix (Fin n) (Fin n) ℕ) (r c : Fin n → ℕ) : Prop :=
    ∀ j y, 0 < r j → 0 < c y → D j y = 0

  have no_six {A : Matrix (Fin n) (Fin n) ℕ} {x v h i : Fin n} {d : ℕ} (hd : 2 ≤ d)
      (e : extremal (d+1) A) (xv : x ≠ v)
      (hi : h ≠ i) (xx : ∀ r, A r x = d * spike i r + spike h r)
      (one : A i v = 1) (zero : A h v = 0)
      (forced : ∀ z, z ≠ x → 0 < A i z → z = v) :
      separated (core A x v h i) (trim i (fun r => A r v)) (trim x (A h)) := by
    intro j y hj hy
    by_contra he
    have gt := no_inside hd e xv hi xx one zero forced (Nat.pos_of_ne_zero he)
    exact gt.not_ge (positive_corner (third (core A x v h i) x v h i)
      (trim i (fun r => A r v)) (trim x (A h)) hj hy)


  -- At each deficit the opposite minor weights must vary by a factor greater than d.
  have linear_relief (u v : Fin n → ℕ) (F : Fin n → Fin n → ℕ) {d : ℕ}
      (hd : 0 < d) (mass : ∑ z, v z = d) {j y : Fin n} (hj : 0 < u j)
      (scarce : (∑ z, v z * ∑ t, u t * F z t) + F y j <
        (∑ t, u t * F y t) + (∑ z, v z * F z j)) :
      ∃ t z, spike j t < u t ∧ 0 < v z ∧ d * F z t < F y t := by
    obtain ⟨w, he, _⟩ := extract u j hj
    have split (s : Fin n) : ∑ t, u t * F s t = F s j + ∑ t, w t * F s t := by
      simp only [he, add_mul, sum_add_distrib, spike, ite_mul, one_mul, zero_mul, sum_ite_eq',
        mem_univ, if_true]
    simp_rw [split] at scarce
    rw [show (∑ z, v z * (F z j + ∑ t, w t * F z t)) =
        (∑ z, v z * F z j) + ∑ t, w t * ∑ z, v z * F z t by
          simp only [mul_add, sum_add_distrib, mul_sum]
          congr 1
          rw [sum_comm]
          apply sum_congr rfl
          intro t _
          apply sum_congr rfl
          intro z _
          ring] at scarce
    by_contra! hn
    have e : ∑ t, w t * F y t ≤ ∑ t, w t * ∑ z, v z * F z t := by
      apply sum_le_sum
      intro t _
      by_cases hw : w t = 0
      · simp [hw]
      have pos : spike j t < u t := by rw [he]; omega
      apply Nat.mul_le_mul_left
      suffices d * F y t ≤ d * ∑ z, v z * F z t from Nat.le_of_mul_le_mul_left this hd
      calc
        d * F y t = ∑ z, v z * F y t := by rw [← sum_mul, mass]
        _ ≤ ∑ z, v z * (d * F z t) := by
          apply sum_le_sum
          intro z _
          by_cases vz : v z = 0
          · simp [vz]
          exact Nat.mul_le_mul_left _ (hn t z pos (Nat.pos_of_ne_zero vz))
        _ = d * ∑ z, v z * F z t := by
          rw [mul_sum]
          exact sum_congr rfl (fun z _ => mul_left_comm ..)
    omega

  let variation (d : ℕ) (D : Matrix (Fin n) (Fin n) ℕ) (r c : Fin n → ℕ) (F : Fin n → Fin n → ℕ) : Prop :=
    ∀ j y, 0 < D j y → (0 < r j →
        ∃ t z, spike j t < r t ∧ 0 < c z ∧ d * F z t < F y t) ∧
      (0 < c y → ∃ z t, spike y z < c z ∧ 0 < r t ∧ d * F z t < F z j)

  have core_varies {A : Matrix (Fin n) (Fin n) ℕ} {x v h i : Fin n} {d : ℕ} (hd : 2 ≤ d)
      (e : extremal (d+1) A) (xv : x ≠ v) (hi : h ≠ i)
      (xx : ∀ r, A r x = d * spike i r + spike h r)
      (one : A i v = 1) (zero : A h v = 0)
      (forced : ∀ z, z ≠ x → 0 < A i z → z = v) :
      let D := core A x v h i
      variation d D (trim i (fun t => A t v)) (trim x (A h)) (third D x v h i) := by
    let r := trim i (fun t => A t v)
    let c := trim x (A h)
    let D := core A x v h i
    let F := third D x v h i
    have m := core_margins e.1 hi xx one zero forced
    dsimp only
    intro j y pos
    have gap := no_inside hd e xv hi xx one zero forced pos
    change (∑ z, c z * ∑ t, r t * F z t) + F y j <
      (∑ t, r t * F y t) + (∑ z, c z * F z j) at gap
    constructor
    · intro positive
      exact linear_relief r c F (by omega : 0 < d) m.2.1 positive gap
    · intro positive
      refine linear_relief c r (fun t z => F z t) (by omega : 0 < d) m.1 positive ?_
      rw [add_comm (∑ t, r t * F y t)] at gap
      have comm : (∑ t, r t * ∑ z, c z * F z t) = ∑ z, c z * ∑ t, r t * F z t := by
        simp only [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro z _
        apply sum_congr rfl
        intro t _
        ring
      rw [comm]
      exact gap

  have exclude_peak (bound : H1) {A : Matrix (Fin n) (Fin n) ℕ} {x i : Fin n} {d : ℕ}
      (hd : 2 ≤ d) (hn : d + 1 ≤ n) (e : extremal (d+1) A) (pivot : A i x = d) :
      False := by
    obtain ⟨h, v, hi, xv, xx, one, zero, forced⟩ := near_max hd hn e pivot
    have margins' := core_margins e.1 hi xx one zero forced
    have sep := no_six hd e xv hi xx one zero forced
    obtain ⟨j, y, pos, le⟩ := bound n d hd hn _ x v h i _ _ xv hi margins' sep
      (core_varies hd e xv hi xx one zero forced)
    exact (no_inside hd e xv hi xx one zero forced pos).not_ge le


  -- Outside the peak case, bound the weighted means using within-side
  -- and cross-side ranges of the two-column minors.
  have cross_lower (A : Matrix (Fin n) (Fin n) ℕ) (x y : Fin n) (u v : Fin n → ℕ) {lo : ℕ}
      (bound : ∀ i j, 0 < u i → 0 < v j → lo ≤ twoHole A x y i j) :
      (∑ i, u i) * ((∑ j, v j) * lo) ≤ cost A x y u v := by
    rw [sum_mul]
    unfold cost
    apply sum_le_sum
    intro i _
    by_cases iu : u i = 0
    · simp [iu]
    apply Nat.mul_le_mul_left
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    by_cases jv : v j = 0
    · simp [jv]
    exact Nat.mul_le_mul_left _ (bound i j (Nat.pos_of_ne_zero iu) (Nat.pos_of_ne_zero jv))

  have inner_upper (A : Matrix (Fin n) (Fin n) ℕ) {x y : Fin n} (xy : x ≠ y) (u : Fin n → ℕ) {hi : ℕ}
      (bound : ∀ i j, i ≠ j → 0 < u i → 0 < u j → twoHole A x y i j ≤ hi) :
      cost A x y u u + (∑ i, u i ^ 2) * hi ≤ (∑ i, u i) * ((∑ j, u j) * hi) := by
    unfold cost
    rw [sum_mul, ← sum_add_distrib, sum_mul]
    apply sum_le_sum
    intro i _
    by_cases iu : u i = 0
    · simp [iu]
    have row : hit A x y u i + u i * hi ≤ (∑ j, u j) * hi := by
      have e : ∑ j ∈ univ.erase i, u j * twoHole A x y i j ≤
          ∑ j ∈ univ.erase i, u j * hi := by
        apply sum_le_sum
        intro j hj
        by_cases ju : u j = 0
        · simp [ju]
        exact Nat.mul_le_mul_left _ (bound i j (mem_erase.mp hj).1.symm
          (Nat.pos_of_ne_zero iu) (Nat.pos_of_ne_zero ju))
      unfold hit
      rw [sum_mul, ← sum_erase_add _ (fun j => u j * twoHole A x y i j) (mem_univ i),
        ← sum_erase_add _ (fun j => u j * hi) (mem_univ i), hole_diag A xy,
        mul_zero, add_zero]
      exact Nat.add_le_add_right e _
    rw [sq, mul_assoc, ← mul_add]
    exact Nat.mul_le_mul_left _ row

  have mass_floor (u : Fin n → ℕ) :
      ∑ i, u i ≤ ∑ i, u i ^ 2 := by
    apply sum_le_sum
    intro i _
    exact Nat.le_self_pow (by decide) (u i)

  have mass_extra (u : Fin n → ℕ) {i : Fin n} (h : 2 ≤ u i) :
      (∑ j, u j) + 2 ≤ ∑ j, u j ^ 2 := by
    rw [← sum_erase_add _ u (mem_univ i), ← sum_erase_add _ (fun j => u j ^ 2) (mem_univ i)]
    have rest : ∑ j ∈ univ.erase i, u j ≤ ∑ j ∈ univ.erase i, u j ^ 2 :=
      sum_le_sum fun j _ => Nat.le_self_pow (by decide) (u j)
    have : u i + 2 ≤ u i ^ 2 := by nlinarith
    omega

  have ratio_arith {m lo hi a b g : ℕ} (hm : 2 ≤ m)
      (left : a + (m+2)*hi ≤ m*(m*hi))
      (right : b + m*hi ≤ m*(m*hi))
      (crossing : m*(m*lo) ≤ g)
      (bad : 2 * m * g < m * (a+b) + 2 * g) :
      (m*m)*lo + m*hi + hi < (m*m)*hi + m*lo := by
    obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have t : 2*m*(m*(m*lo)) + 2*g ≤ 2*m*g + 2*(m*(m*lo)) := by
      rw [hp] at crossing ⊢
      nlinarith [Nat.mul_le_mul_left p crossing]
    suffices 2*m*((m*m)*lo+m*hi+hi) < 2*m*((m*m)*hi+m*lo) from Nat.lt_of_mul_lt_mul_left this
    nlinarith [Nat.mul_le_mul_left m left, Nat.mul_le_mul_left m right]


  /- A constraint on the variation among the two-column minor weights.
  Compare weights within the positive or negative part with the weights across them. -/
  let varied (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
    ∀ x y i, 2 ≤ excess A x y i →
      let u := excess A x y
      let v := excess A y x
      let m := ∑ r, v r
      ∀ lo hi : ℕ,
        (∀ a b, 0 < u a → 0 < v b → lo ≤ twoHole A x y a b) →
        (∀ a b, a ≠ b → 0 < u a → 0 < u b → twoHole A x y a b ≤ hi) →
        (∀ a b, a ≠ b → 0 < v a → 0 < v b → twoHole A x y a b ≤ hi) →
        (m*m)*lo + m*hi + hi < (m*m)*hi + m*lo

  -- In particular the gap between within and cross weights must satisfy
  -- m(m-1)(hi-lo) > hi. The extra loss of two comes from u_i ≥ 2.
  have must_vary {A : Matrix (Fin n) (Fin n) ℕ} {k : ℕ} (e : extremal k A) : varied A := by
    intro x y i big u v m lo hi hv hu hw
    have xy : x ≠ y := by rintro rfl; simp [excess] at big
    have mx : (∑ a, u a) = m := ex_balance e.1 x y
    have mass : 2 ≤ m := by
      rw [← mx]
      exact le_trans big (single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (mem_univ i))
    have left := inner_upper A xy u hu
    have right := inner_upper A xy v hw
    have across := cross_lower A x y u v hv
    have ell := mass_extra u big
    rw [mx] at left ell across
    exact ratio_arith mass
      (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ell) _) left)
      (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (mass_floor v)) _) right)
      across (excess_weight e big)

  have exclude_average (bound : H2) {A : Matrix (Fin n) (Fin n) ℕ} {k : ℕ}
      (hk : 4 ≤ k) (hkn : k ≤ n) (e : extremal k A) (low : ∀ i x, A i x + 2 ≤ k)
      {i x : Fin n} (big : 2 ≤ A i x) : False := by
    have hs := dense_support e (by omega) big
    obtain ⟨a,b,t,ht,hf⟩ := bound n k hk hkn A e.1 hs low ⟨i,x,big⟩ (must_vary e)
    rcases hf with h|h
    · exact (excess_weight e ht).not_ge h
    · exact (strict_row e ht).not_ge h

  -- A nonbinary minimizer either has a peak of multiplicity k-1 or
  -- has enough unused capacity everywhere for the second comparison.
  obtain ⟨B,e⟩ := choose_extremal A hA
  refine ⟨B,e.1,?_,e.2.1 A hA⟩
  intro i x
  by_contra hn
  have big : 2 ≤ B i x := by omega
  have low : ∀ j y, B j y + 2 ≤ k := by
    intro j y
    by_contra! high
    have lt := cell_bound e hk hkn j y
    have eq : k = B j y + 1 := by omega
    rw [eq] at e hk hkn
    exact exclude_peak h₁ (by omega) hkn e (x := y) (i := j) rfl
  have hk4 : 4 ≤ k := by have := low i x; omega
  exact exclude_average h₂ hk4 hkn e low big

end OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2
