import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R2
import Mathlib

/-
Minc 24, residual comparison. A tight cut carrying at most one unit of
deficit already gives an occupied witness. The other cases reduce to a
single signed permanent for each candidate. Column v is a unit column,
so it can simply be dropped along with row i in a numerical search.
-/

-- Credit: @iKzN
namespace OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R1

open Finset

private theorem saturated {n k : ℕ} (D : Fin n → Fin n → ℕ) (c : Fin n → ℕ)
    (X Y : Finset (Fin n)) (small : Y.card ≤ X.card)
    (full : ∀ j ∈ X, ∑ y, D j y = k)
    (col : ∀ y ∈ Y, (∑ j, D j y) + c y = k)
    (adj : ∀ j ∈ X, ∀ y, 0 < D j y → y ∈ Y) :
    X.card * k ≤ Y.card * k ∧ (∀ y ∈ Y, c y = 0 ∧ ∀ j, 0 < D j y → j ∈ X) := by
  have total : ∑ y ∈ Y, ∑ j ∈ X, D j y = X.card * k := by
    rw [sum_comm]
    calc
      _ = ∑ _j ∈ X, k := by
        apply sum_congr rfl
        intro j hj
        rw [← full j hj]
        exact sum_subset (subset_univ Y) fun y _ hy =>
          Nat.eq_zero_of_not_pos fun h => hy (adj j hj y h)
      _ = _ := by simp
  have le (y) (hy : y ∈ Y) : (∑ j ∈ X, D j y) ≤ k :=
    (sum_le_sum_of_subset (subset_univ X)).trans
      ((Nat.le_add_right _ (c y)).trans (col y hy).le)
  have amount := sum_le_sum le
  rw [total, sum_const, smul_eq_mul] at amount
  refine ⟨amount, ?_⟩
  intro y hy
  have eq : ∑ j ∈ X, D j y = k := by
    by_contra ne
    have low : (∑ z ∈ Y, ∑ j ∈ X, D j z) < ∑ _z ∈ Y, k :=
      sum_lt_sum le ⟨y, hy, lt_of_le_of_ne (le y hy) ne⟩
    rw [total, sum_const, smul_eq_mul] at low
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right k small)) low
  have e := col y hy
  rw [← sum_add_sum_compl X, eq] at e
  refine ⟨by omega, ?_⟩
  intro j hj
  by_contra h
  have u : D j y ≤ ∑ t ∈ Xᶜ, D t y :=
    single_le_sum (f := fun t => D t y) (fun _ _ => Nat.zero_le _) (mem_compl.mpr h)
  omega

private theorem expand_low {n k : ℕ} (D F : Fin n → Fin n → ℕ)
    (r c : Fin n → ℕ) (T : ℕ) (X Y : Finset (Fin n))
    (hne : X.Nonempty) (hx : (∑ j ∈ X, r j) ≤ 1)
    (row : ∀ j ∈ X, (∑ y, D j y) + r j = k)
    (col : ∀ y ∈ Y, (∑ j, D j y) + c y = k)
    (room : ∀ j ∈ X, r j < k)
    (adj : ∀ j ∈ X, ∀ y, 0 < D j y → y ∈ Y)
    (left : ∀ t z, 0 < r t → z ∈ Y → 0 < F z t → t ∉ X → X.card < Y.card)
    (right : ∀ t z, t ∈ X → 0 < c z → 0 < F z t → z ∉ Y →
      (∀ y ∈ Y, ∀ j, 0 < D j y → j ∈ X) → Y.card < X.card)
    (bound : ∀ j, 0 < r j → (∑ z, c z * F z j) ≤ T)
    (bad : ∀ j y, 0 < D j y →
      T + F y j < (∑ t, r t * F y t) + ∑ z, c z * F z j) : X.card < Y.card := by
  by_contra! h
  have find (j) (hj : j ∈ X) : ∃ y, 0 < D j y := by
    by_contra! none
    have q := row j hj
    rw [sum_eq_zero (fun y _ => Nat.eq_zero_of_le_zero (none y))] at q
    have := room j hj
    omega
  have drop (y) (hy : y ∈ Y) : ∑ t, r t * F y t = ∑ t ∈ X, r t * F y t := by
    symm
    apply sum_subset (subset_univ X)
    intro t _ ht
    by_contra nz
    have u := Nat.pos_of_ne_zero (left_ne_zero_of_mul nz)
    have v := Nat.pos_of_ne_zero (right_ne_zero_of_mul nz)
    exact (Nat.not_lt_of_ge h) (left t y u hy v ht)
  by_cases pos : ∃ j ∈ X, 0 < r j
  · obtain ⟨j, hj, hjr⟩ := pos
    obtain ⟨y, hy⟩ := find j hj
    have m := bad j y hy
    rw [drop y (adj j hj y hy)] at m
    rw [← add_sum_erase X r hj] at hx
    rw [← add_sum_erase X (fun t => r t * F y t) hj] at m
    have z : (∑ t ∈ X.erase j, r t * F y t) = 0 := by
      apply sum_eq_zero
      intro t ht
      have u := single_le_sum (f := r) (fun _ _ => Nat.zero_le _) ht
      rw [show r t = 0 by omega, zero_mul]
    rw [z, show r j = 1 by omega, one_mul] at m
    have := bound j hjr
    omega
  · push Not at pos
    obtain ⟨j,hj⟩ := hne
    obtain ⟨y,hy⟩ := find j hj
    have full (u) (hu : u ∈ X) : ∑ z, D u z = k := by
      simpa only [Nat.eq_zero_of_le_zero (pos u hu), add_zero] using row u hu
    obtain ⟨amount, sat⟩ := saturated D c X Y h full col adj
    have rev (z) (hz : z ∈ Y) := (sat z hz).2
    have eq : X.card ≤ Y.card := by
      have := room j hj
      by_contra! small
      exact (Nat.not_lt_of_ge amount) (Nat.mul_lt_mul_of_pos_right small (by omega))
    have no : (∑ z, c z * F z j) = 0 := by
      apply sum_eq_zero
      intro z _
      by_contra nz
      have u := Nat.pos_of_ne_zero (left_ne_zero_of_mul nz)
      have v := Nat.pos_of_ne_zero (right_ne_zero_of_mul nz)
      have out : z ∉ Y := fun hz => (Nat.ne_of_gt u) (sat z hz).1
      exact (Nat.not_lt_of_ge eq) (right j z hj u v out rev)
    have m := bad j y hy
    rw [drop y (adj j hj y hy), no, sum_eq_zero (fun u hu => by
      rw [Nat.eq_zero_of_le_zero (pos u hu), zero_mul])] at m
    omega

/-- Expand the signed border, then interchange columns x and z in each
inner sum. The dummy unit column v keeps the indexing unchanged. -/
private theorem border {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ)
    (x v h i : Fin n) (hx : x ≠ v) (hi : h ≠ i)
    (U V : Fin n → ℤ) (uh : U h = 0) (vx : V x = 0) (vv : V v = 0) :
    Matrix.permanent (Matrix.of fun a b =>
      if b = v then (if a = i then (1 : ℤ) else 0)
      else if b = x then U a else if a = h then V b else (D a b : ℤ)) =
    ∑ z, ∑ t, V z * U t *
      ((∑ p : Equiv.Perm (Fin n), if p x = h ∧ p z = t ∧ p v = i then
        ∏ b ∈ ((univ.erase x).erase z).erase v, D (p b) b else 0 : ℕ) : ℤ) := by
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun a b =>
    if b = v then (if a = i then (1 : ℤ) else 0)
    else if b = x then U a else if a = h then V b else (D a b : ℤ)
  let W (p : Equiv.Perm (Fin n)) (z : Fin n) :=
    ∏ b ∈ ((univ.erase x).erase z).erase v, (D (p b) b : ℤ)
  let T (p : Equiv.Perm (Fin n)) (z : Fin n) :=
    if p z = h ∧ p v = i then V z * U (p x) * W p z else 0
  have splitRow (p : Equiv.Perm (Fin n)) : (∏ b, B (p b) b) = ∑ z, T p z := by
    rw [sum_eq_single (p.symm h)]
    · let z := p.symm h
      have hz : p z = h := p.apply_symm_apply h
      change _ = T p z
      by_cases hv : p v = i
      · have zv : z ≠ v := fun e => hi (hz.symm.trans ((congrArg p e).trans hv))
        simp only [T, hz, hv, and_self, if_true]
        by_cases zx : z = x
        · rw [zx, vx, zero_mul, zero_mul]
          apply prod_eq_zero (mem_univ x)
          rw [zx] at hz
          simp [B, hx, hz, uh]
        rw [← mul_prod_erase _ _ (mem_univ x),
          ← mul_prod_erase _ _ (show z ∈ univ.erase x by simp [zx]),
          ← mul_prod_erase _ _ (show v ∈ (univ.erase x).erase z by simp [Ne.symm hx, Ne.symm zv])]
        have w : (∏ b ∈ ((univ.erase x).erase z).erase v, B (p b) b) = W p z := by
          apply prod_congr rfl
          intro b hb
          simp only [mem_erase, mem_univ, and_true] at hb
          have ne : p b ≠ h := fun e => hb.2.1 (p.injective (e.trans hz.symm))
          simp [B, hb.1, hb.2.2, ne]
        rw [w]
        simp only [B, Matrix.of_apply, hx, zv, zx, hz, hv, if_true, if_false, one_mul]
        ring
      · simp only [T, hv, and_false, if_false]
        apply prod_eq_zero (mem_univ v)
        simp [B, hv]
    · intro b _ hb
      have ne : p b ≠ h := fun e => hb ((p.eq_symm_apply).mpr e)
      simp [T, ne]
    · simp
  change B.permanent = _
  unfold Matrix.permanent
  simp_rw [splitRow]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases zv : z = v
  · subst z
    simp [T, vv]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_prod, Nat.cast_zero, mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Equiv.Perm (Fin n))))]
  let e := Equiv.mulRight (Equiv.swap x z)
  rw [← Equiv.sum_comp e (fun p => T p z)]
  apply sum_congr rfl
  intro p _
  have ep (b) : (e p) b = p (Equiv.swap x z b) := rfl
  have ew : W (e p) z = W p z := by
    apply prod_congr rfl
    intro b hb
    simp only [mem_erase, mem_univ, and_true] at hb
    rw [ep, Equiv.swap_apply_of_ne_of_ne hb.2.2 hb.2.1]
  rw [sum_eq_single (p z)]
  · simp only [T, ew, ep, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hx) (Ne.symm zv), true_and]
    split <;> simp [W]
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

private theorem formula {n : ℕ} (r c : Fin n → ℕ) (j y : Fin n)
    (F : Fin n → Fin n → ℕ) :
    (∑ z, ∑ t, ((c z : ℤ) - (if z = y then 1 else 0)) *
      ((r t : ℤ) - (if t = j then 1 else 0)) * (F z t : ℤ)) =
    ((∑ z, c z * ∑ t, r t * F z t : ℕ) : ℤ) + (F y j : ℤ) -
      ((∑ t, r t * F y t : ℕ) : ℤ) - ((∑ z, c z * F z j : ℕ) : ℤ) := by
  simp only [Nat.cast_sum, Nat.cast_mul, mul_assoc]
  simp_rw [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, ← mul_sum]
  simp [mul_sub, sum_sub_distrib]
  ring

/-- The nonzero minors force Hall's inequalities in both directions. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : Matrix (Fin n) (Fin n) ℕ) (x v h i z t : Fin n),
    z ≠ x → z ≠ v → t ≠ h → t ≠ i →
    0 < (∑ p : Equiv.Perm (Fin n), if p x = h ∧ p z = t ∧ p v = i then
      ∏ b ∈ ((univ.erase x).erase z).erase v, D (p b) b else 0) →
    (∀ X Y : Finset (Fin n), h ∉ X → i ∉ X → t ∉ X → z ∈ Y →
      (∀ j ∈ X, ∀ y, 0 < D j y → y ∈ Y) → X.card < Y.card) ∧
    (∀ Y X : Finset (Fin n), x ∉ Y → v ∉ Y → z ∉ Y → t ∈ X →
      (∀ y ∈ Y, ∀ j, 0 < D j y → j ∈ X) → Y.card < X.card)

/-- Only matrices expanding on every nonempty set with deficit at most one
remain. Test the sign of a permanent with a modified border. -/
def H2 : Prop :=
  ∀ n d : ℕ, 2 ≤ d → d + 1 ≤ n →
  ∀ (D : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n) (r c : Fin n → ℕ),
    x ≠ v → h ≠ i →
    ((∑ t, r t) = d ∧ (∑ z, c z) = d ∧
      (∀ t, (∑ z, D t z) + r t = if t = h ∨ t = i then 0 else d + 1) ∧
      (∀ z, (∑ t, D t z) + c z = if z = x ∨ z = v then 0 else d + 1)) →
    (∀ j y, 0 < r j → 0 < c y → D j y = 0) →
    (∀ X Y : Finset (Fin n), X.Nonempty → h ∉ X → i ∉ X → x ∉ Y → v ∉ Y →
      (∑ j ∈ X, r j) ≤ 1 →
      (∀ j ∈ X, ∀ y, 0 < D j y → y ∈ Y) → X.card < Y.card) →
    (∀ Y X : Finset (Fin n), Y.Nonempty → x ∉ Y → v ∉ Y → h ∉ X → i ∉ X →
      (∑ y ∈ Y, c y) ≤ 1 →
      (∀ y ∈ Y, ∀ j, 0 < D j y → j ∈ X) → Y.card < X.card) →
    ∃ j y, 0 < D j y ∧
      0 ≤ Matrix.permanent (Matrix.of fun a b =>
        if b = v then (if a = i then (1 : ℤ) else 0)
        else if b = x then (r a : ℤ) - (if a = j then 1 else 0)
        else if a = h then (c b : ℤ) - (if b = y then 1 else 0)
        else (D a b : ℤ))

theorem main : H1 → H2 → OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2.H1 := by
  intro hall core n d hd hn D x v h i r c xv hi lines zeros
  let F (z t : Fin n) := ∑ p : Equiv.Perm (Fin n),
    if p x = h ∧ p z = t ∧ p v = i then
      ∏ b ∈ ((univ.erase x).erase z).erase v, D (p b) b else 0
  let T := ∑ z, c z * ∑ t, r t * F z t
  intro _ _
  by_contra! no
  have bad (j y : Fin n) (occ : 0 < D j y) :
      T + F y j < (∑ t, r t * F y t) + ∑ z, c z * F z j := no j y occ
  have R (t) (th : t ≠ h) (ti : t ≠ i) : (∑ z, D t z) + r t = d + 1 := by
    simpa [th, ti] using lines.2.2.1 t
  have C (z) (zx : z ≠ x) (zv : z ≠ v) : (∑ t, D t z) + c z = d + 1 := by
    simpa [zx, zv] using lines.2.2.2 z
  have rh := lines.2.2.1 h
  have ri := lines.2.2.1 i
  have cx := lines.2.2.2 x
  have cv := lines.2.2.2 v
  simp only [true_or, or_true, ite_true, Nat.add_eq_zero_iff] at rh ri cx cv
  have room (j) : r j < d + 1 := by
    have le : r j ≤ ∑ t, r t := single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [lines.1] at le
    omega
  have space (y) : c y < d + 1 := by
    have le : c y ≤ ∑ z, c z := single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ y)
    rw [lines.2.1] at le
    omega
  have dual : T = ∑ t, r t * ∑ z, c z * F z t := by
    unfold T
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have bound {a : Fin n → ℕ} (f : Fin n → ℕ) (j : Fin n) (hj : 0 < a j) :
      f j ≤ ∑ t, a t * f t :=
    (Nat.le_mul_of_pos_left _ hj).trans (single_le_sum (f := fun t => a t * f t)
      (fun _ _ => Nat.zero_le _) (mem_univ j))
  have expR : ∀ X Y : Finset (Fin n), X.Nonempty → h ∉ X → i ∉ X → x ∉ Y → v ∉ Y →
      (∑ j ∈ X, r j) ≤ 1 →
      (∀ j ∈ X, ∀ y, 0 < D j y → y ∈ Y) → X.card < Y.card := by
    intro X Y ne hh ii xx vv hx adj
    refine expand_low D F r c T X Y ne hx
      (fun j hj => R j (ne_of_mem_of_not_mem hj hh) (ne_of_mem_of_not_mem hj ii))
      (fun y hy => C y (ne_of_mem_of_not_mem hy xx) (ne_of_mem_of_not_mem hy vv))
      (fun j _ => room j) adj ?_ ?_ ?_ bad
    · intro t z ht hz pos out
      exact (hall n D x v h i z t (ne_of_mem_of_not_mem hz xx) (ne_of_mem_of_not_mem hz vv)
        (by rintro rfl; omega) (by rintro rfl; omega) pos).1 X Y hh ii out hz adj
    · intro t z ht hz pos out rev
      exact (hall n D x v h i z t (by rintro rfl; omega) (by rintro rfl; omega)
        (ne_of_mem_of_not_mem ht hh) (ne_of_mem_of_not_mem ht ii) pos).2 Y X xx vv out ht rev
    · intro j hj
      rw [dual]
      exact bound (a := r) (fun t => ∑ z, c z * F z t) j hj
  have expC : ∀ Y X : Finset (Fin n), Y.Nonempty → x ∉ Y → v ∉ Y → h ∉ X → i ∉ X →
      (∑ y ∈ Y, c y) ≤ 1 →
      (∀ y ∈ Y, ∀ j, 0 < D j y → j ∈ X) → Y.card < X.card := by
    intro Y X ne xx vv hh ii hy adj
    refine expand_low (fun y j => D j y) (fun t z => F z t) c r T Y X ne hy
      (fun y hy => C y (ne_of_mem_of_not_mem hy xx) (ne_of_mem_of_not_mem hy vv))
      (fun j hj => R j (ne_of_mem_of_not_mem hj hh) (ne_of_mem_of_not_mem hj ii))
      (fun y _ => space y) adj ?_ ?_ ?_ ?_
    · intro z t hz ht pos out
      exact (hall n D x v h i z t (by rintro rfl; omega) (by rintro rfl; omega)
        (ne_of_mem_of_not_mem ht hh) (ne_of_mem_of_not_mem ht ii) pos).2 Y X xx vv out ht adj
    · intro z t hz ht pos out rev
      exact (hall n D x v h i z t (ne_of_mem_of_not_mem hz xx) (ne_of_mem_of_not_mem hz vv)
        (by rintro rfl; omega) (by rintro rfl; omega) pos).1 X Y hh ii out hz rev
    · intro y hy
      exact bound (a := c) (fun z => ∑ t, r t * F z t) y hy
    · intro y j occ
      rw [add_comm (∑ z, c z * F z j)]
      exact bad j y occ
  obtain ⟨j, y, occ, hB⟩ := core n d hd hn D x v h i r c xv hi lines zeros expR expC
  have jh : h ≠ j := by
    intro e
    subst j
    have := single_le_sum (f := D h) (fun _ _ => Nat.zero_le _) (mem_univ y)
    omega
  have yx : x ≠ y := by
    intro e
    subst y
    have := single_le_sum (f := fun a => D a x) (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega
  have yv : v ≠ y := by
    intro e
    subst y
    have := single_le_sum (f := fun a => D a v) (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega
  rw [border D x v h i xv hi (fun a => (r a : ℤ) - (if a = j then 1 else 0))
    (fun b => (c b : ℤ) - (if b = y then 1 else 0))
    (by simp [rh.2, jh]) (by simp [cx.2, yx]) (by simp [cv.2, yv])] at hB
  change 0 ≤ ∑ z, ∑ t, ((c z : ℤ) - (if z = y then 1 else 0)) *
      ((r t : ℤ) - (if t = j then 1 else 0)) * (F z t : ℤ) at hB
  rw [formula] at hB
  have b := bad j y occ
  unfold T at b
  omega

end OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R1
