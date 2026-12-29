import OMAStatements.S_mo_324534_c2

namespace OMA.P_mo_324534_c2
open OMA.S_mo_324534_c2 Function Matrix Finset

/-- A matrix `1 - F`, where `F` is the matrix of a map with row `s` deleted and every orbit of the
map passes through `s`, has determinant `1`. -/
lemma det_tree {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → ι) (s : ι)
    (h : ∀ i, ∃ m : ℕ, g^[m] i = s) (N : Matrix ι ι ℤ)
    (hN : ∀ i j, N i j = (if i = j then 1 else 0) - (if i ≠ s ∧ j = g i then 1 else 0)) :
    N.det = 1 := by
  classical
  let r : ι → ℕ := fun i => Nat.find (h i)
  have hr : ∀ i, i ≠ s → r (g i) < r i := by
    intro i hi
    have h1 : g^[r i] i = s := Nat.find_spec (h i)
    have h0 : r i ≠ 0 := by
      intro h0
      rw [h0] at h1
      exact hi h1
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hm, Function.iterate_succ_apply] at h1
    have : r (g i) ≤ m := Nat.find_min' (h (g i)) h1
    omega
  have hT : N.BlockTriangular (fun i => OrderDual.toDual (r i)) := by
    intro i j hij
    have hij' : r i < r j := hij
    rw [hN, if_neg (by rintro rfl; omega), if_neg, sub_zero]
    rintro ⟨h1, rfl⟩
    have := hr i h1
    omega
  rw [hT.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : N.toSquareBlock (fun i => OrderDual.toDual (r i)) a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    have hij : r i = r j := OrderDual.toDual.injective (hi.trans hj.symm)
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply, hN, Matrix.one_apply, Subtype.mk.injEq]
    rw [if_neg (c := i ≠ s ∧ j = g i), sub_zero]
    rintro ⟨h1, rfl⟩
    have := hr i h1
    omega
  rw [this, Matrix.det_one]

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma natCast_inj_of_lt {a b : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = b) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

/-- The reduced matrix. -/
def red (w : ℕ) (v : ZMod n → ℕ) : Matrix (ZMod n) (ZMod n) ℤ := matA n w - matB v * matC w v

lemma det_cartan (w : ℕ) (v : ZMod n → ℕ) : (cartan w v).det = (red w v).det := by
  rw [cartan, Matrix.det_fromBlocks_one₂₂, red]

lemma red_apply (w : ℕ) (v : ZMod n → ℕ) (hw : 2 ≤ w) (hwn : w ≤ n)
    (hv : ∀ i, v i = 0 ∨ v i = 1) (i j : ZMod n) :
    red w v i j = ∑ t ∈ range (w - v i), if j = i + (t : ZMod n) then (1 : ℤ) else 0 := by
  have hA : matA n w i j = ∑ t ∈ range w, if j = i + (t : ZMod n) then (1 : ℤ) else 0 := by
    simp only [matA, Matrix.of_apply]
    split_ifs with h
    · obtain ⟨t, ht, rfl⟩ := h
      rw [Finset.sum_eq_single t]
      · simp
      · intro b hb hbt
        rw [if_neg]
        intro h
        exact hbt (natCast_inj_of_lt (n := n) (by have := mem_range.1 hb; omega) (by omega)
          (add_left_cancel h).symm)
      · intro h
        exact absurd (mem_range.2 ht) h
    · symm
      refine Finset.sum_eq_zero fun t ht => if_neg fun h' => h ⟨t, mem_range.1 ht, h'⟩
  have hBC : (matB v * matC w v) i j =
      if v i = 1 then (if j = i + (w : ZMod n) - 1 then 1 else 0) else 0 := by
    rw [Matrix.mul_apply]
    simp only [matB, matC, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    split_ifs with h1 h2
    · rw [Finset.sum_eq_single ⟨i, h1⟩]
      · simp [h2]
      · rintro ⟨b, hb⟩ _ hne
        rw [if_neg]
        rintro rfl
        exact hne rfl
      · simp
    · refine Finset.sum_eq_zero ?_
      rintro ⟨b, hb⟩ _
      split_ifs with h3 h4
      · subst h3
        exact absurd h4 h2
      · rfl
      · rfl
    · refine Finset.sum_eq_zero ?_
      rintro ⟨b, hb⟩ _
      rw [if_neg]
      rintro rfl
      exact h1 hb
  rw [red, Matrix.sub_apply, hA, hBC]
  obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
  rcases hv i with h | h
  · simp [h]
  · rw [h, if_pos rfl, Finset.sum_range_succ, Nat.add_sub_cancel]
    have : i + ((u + 1 : ℕ) : ZMod n) - 1 = i + (u : ZMod n) := by push_cast; ring
    rw [this]
    ring

/-- Telescoping. -/
lemma red_diff (w : ℕ) (v : ZMod n → ℕ) (hw : 2 ≤ w) (hwn : w ≤ n)
    (hv : ∀ i, v i = 0 ∨ v i = 1) (i j : ZMod n) :
    red w v i j - red w v i (j - 1) =
      (if i = j then 1 else 0) - (if j = next w v i then 1 else 0) := by
  rw [red_apply w v hw hwn hv, red_apply w v hw hwn hv]
  have h1 : ∀ t : ℕ, (if j - 1 = i + (t : ZMod n) then (1 : ℤ) else 0) =
      if j = i + ((t + 1 : ℕ) : ZMod n) then (1 : ℤ) else 0 := by
    intro t
    refine if_congr ?_ rfl rfl
    push_cast
    rw [sub_eq_iff_eq_add, add_assoc]
  simp only [h1]
  have h2 := Finset.sum_range_succ (fun t : ℕ => if j = i + (t : ZMod n) then (1 : ℤ) else 0)
    (w - v i)
  have h3 := Finset.sum_range_succ' (fun t : ℕ => if j = i + (t : ZMod n) then (1 : ℤ) else 0)
    (w - v i)
  have h4 : i + ((w - v i : ℕ) : ZMod n) = next w v i := by
    rw [next, Nat.cast_sub (by rcases hv i with h | h <;> omega)]
    ring
  rw [h4] at h2
  simp only [Nat.cast_zero, add_zero] at h3
  rw [if_congr (eq_comm (a := i) (b := j)) rfl rfl]
  linarith

lemma row_sum (w : ℕ) (v : ZMod n → ℕ) (hw : 2 ≤ w) (hwn : w ≤ n)
    (hv : ∀ i, v i = 0 ∨ v i = 1) (i : ZMod n) :
    ∑ j, red w v i j = (w : ℤ) - (v i : ℤ) := by
  simp only [red_apply w v hw hwn hv]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, card_range,
    nsmul_eq_mul, mul_one]
  exact Nat.cast_sub (by rcases hv i with h | h <;> omega)

lemma const_of_diff (x : ZMod n → ℤ) (h : ∀ j, x j = x (j - 1)) (j : ZMod n) : x j = x 0 := by
  have : ∀ m : ℕ, x (m : ZMod n) = x 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [h, ← ih]; push_cast; congr 1; ring
  rw [← ZMod.natCast_zmod_val j]
  exact this _

/-- The rows in an invariant set add up to a constant vector. -/
lemma sum_rows (w : ℕ) (v : ZMod n → ℕ) (hw : 2 ≤ w) (hwn : w ≤ n)
    (hv : ∀ i, v i = 0 ∨ v i = 1) (S : Finset (ZMod n)) (hS : S.Nonempty)
    (hm : ∀ i ∈ S, next w v i ∈ S) (hinj : Set.InjOn (next w v) S) :
    ∃ k : ℤ, 0 < k ∧ (∀ j, ∑ i ∈ S, red w v i j = k) ∧
      (n : ℤ) * k = ∑ i ∈ S, ((w : ℤ) - (v i : ℤ)) := by
  classical
  have himg : S.image (next w v) = S :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hm)
      (Finset.card_image_of_injOn hinj).ge
  have hc : ∀ j, ∑ i ∈ S, red w v i j = ∑ i ∈ S, red w v i 0 := by
    refine const_of_diff (fun j => ∑ i ∈ S, red w v i j) fun j => ?_
    rw [← sub_eq_zero]
    change ∑ i ∈ S, red w v i j - ∑ i ∈ S, red w v i (j - 1) = 0
    rw [← Finset.sum_sub_distrib]
    simp only [red_diff w v hw hwn hv]
    rw [Finset.sum_sub_distrib, ← Finset.sum_image (g := next w v)
      (f := fun y => if j = y then (1 : ℤ) else 0) hinj, himg]
    simp
  have hk : (n : ℤ) * ∑ i ∈ S, red w v i 0 = ∑ i ∈ S, ((w : ℤ) - (v i : ℤ)) := by
    have h1 : ∑ j : ZMod n, ∑ i ∈ S, red w v i j = (n : ℤ) * ∑ i ∈ S, red w v i 0 := by
      rw [Finset.sum_congr rfl fun j _ => hc j]
      simp [ZMod.card]
    rw [← h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => row_sum w v hw hwn hv i
  refine ⟨_, ?_, hc, hk⟩
  have hpos : 0 < ∑ i ∈ S, ((w : ℤ) - (v i : ℤ)) := by
    refine Finset.sum_pos (fun i _ => ?_) hS
    rcases hv i with h | h <;> rw [h] <;> push_cast <;> omega
  rw [← hk] at hpos
  exact pos_of_mul_pos_right hpos (Int.natCast_nonneg n)

lemma reach_periodic {α : Type} [Finite α] (f : α → α) (i : α) :
    ∃ m : ℕ, f^[m] i ∈ periodicPts f := by
  obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => f^[m] i)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm h.symm (by omega)
  refine ⟨a, mk_mem_periodicPts (n := b - a) (by omega) ?_⟩
  change f^[b - a] (f^[a] i) = f^[a] i
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
  exact h.symm

lemma succ_reach (p i : ZMod n) : ∃ m : ℕ, (fun x : ZMod n => x + 1)^[m] i = p := by
  have : ∀ m : ℕ, (fun x : ZMod n => x + 1)^[m] i = i + m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring
  refine ⟨(p - i).val, ?_⟩
  rw [this, ZMod.natCast_zmod_val]
  ring

/-- Replacing a row of a root by ones gives determinant one. -/
lemma det_ones (w : ℕ) (v : ZMod n → ℕ) (hw : 2 ≤ w) (hwn : w ≤ n)
    (hv : ∀ i, v i = 0 ∨ v i = 1) (s : ZMod n) (h : ∀ i, ∃ m : ℕ, (next w v)^[m] i = s) :
    ((red w v).updateRow s fun _ => 1).det = 1 := by
  classical
  let D : Matrix (ZMod n) (ZMod n) ℤ := Matrix.of fun i j =>
    (if i = j then 1 else 0) - (if i ≠ s - 1 ∧ j = i + 1 then 1 else 0)
  let N : Matrix (ZMod n) (ZMod n) ℤ := Matrix.of fun i j =>
    (if i = j then 1 else 0) - (if i ≠ s ∧ j = next w v i then 1 else 0)
  have hD : D.det = 1 := det_tree (fun x => x + 1) (s - 1) (succ_reach _) D fun i j => rfl
  have hN : N.det = 1 := det_tree (next w v) s h N fun i j => rfl
  set M' := (red w v).updateRow s fun _ => 1 with hM'
  have hmul : ∀ i j, (M' * D) i j = M' i j - if j = s then 0 else M' i (j - 1) := by
    intro i j
    rw [Matrix.mul_apply]
    simp only [D, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 1
    split_ifs with hj
    · refine Finset.sum_eq_zero fun k _ => if_neg ?_
      rintro ⟨h1, h2⟩
      exact h1 (by rw [← hj, h2]; ring)
    · rw [Finset.sum_eq_single (j - 1)]
      · rw [if_pos]
        exact ⟨fun h => hj (sub_left_injective h), by ring⟩
      · intro k _ hk
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hk (by rw [h2]; ring)
      · simp
  have hdet : (M' * D).det = N.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun i => if i = s then 0 else red w v i (s - 1)) s (by simp) ?_
    intro i j
    rw [hmul]
    by_cases hi : i = s
    · subst hi
      simp only [hM', Matrix.updateRow_self, N, Matrix.of_apply]
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, Ne.symm hj]
    · have hd := red_diff w v hw hwn hv i j
      simp only [hM', Matrix.updateRow_ne hi, N, Matrix.of_apply, if_neg hi]
      by_cases hj : j = s
      · subst hj
        simp only [if_true, ne_eq, hi, not_false_eq_true, true_and, not_true_eq_false, false_and,
          if_false] at hd ⊢
        linarith
      · simp only [hj, Ne.symm hj, ne_eq, hi, not_false_eq_true, true_and, not_true_eq_false,
          false_and, if_false] at hd ⊢
        linarith
  rw [Matrix.det_mul, hD, hN, mul_one] at hdet
  exact hdet

open scoped Classical in
lemma formula (w : ℕ) (v : ZMod n → ℕ) (hw : 2 ≤ w) (hwn : w ≤ n)
    (hv : ∀ i, v i = 0 ∨ v i = 1) :
    (OneCycle w v → (n : ℤ) * (red w v).det = cycleLength w v) ∧
    (¬ OneCycle w v → (red w v).det = 0) := by
  let P : Finset (ZMod n) := univ.filter fun i => i ∈ periodicPts (next w v)
  have hP : ∀ i, i ∈ P ↔ i ∈ periodicPts (next w v) := by simp [P]
  have hbij := Function.bijOn_periodicPts (f := next w v)
  have hPm : ∀ i ∈ P, next w v i ∈ P := fun i hi => (hP _).2 (hbij.mapsTo ((hP i).1 hi))
  have hPi : Set.InjOn (next w v) P := fun a ha b hb hab =>
    hbij.injOn ((hP a).1 ha) ((hP b).1 hb) hab
  have hPn : P.Nonempty := by
    obtain ⟨m, hm⟩ := reach_periodic (next w v) 0
    exact ⟨_, (hP _).2 hm⟩
  obtain ⟨k, hk0, hk, hkn⟩ := sum_rows w v hw hwn hv P hPn hPm hPi
  constructor
  · intro h1
    obtain ⟨s, hs⟩ := hPn
    have hreach : ∀ i, ∃ m : ℕ, (next w v)^[m] i = s := by
      intro i
      obtain ⟨a, ha⟩ := reach_periodic (next w v) i
      obtain ⟨b, hb⟩ := h1 _ ha s ((hP s).1 hs)
      exact ⟨b + a, by rw [Function.iterate_add_apply, hb]⟩
    have h2 := det_ones w v hw hwn hv s hreach
    have h3 := Matrix.det_updateRow_sum (red w v) s (fun i => if i ∈ P then (1 : ℤ) else 0)
    have h4 : (∑ i, (if i ∈ P then (1 : ℤ) else 0) • red w v i) = k • fun _ => (1 : ℤ) := by
      ext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul, mul_one]
      rw [← hk j, Finset.sum_ite_mem, Finset.univ_inter]
    rw [h4, Matrix.det_updateRow_smul, h2, if_pos hs, one_smul, mul_one] at h3
    rw [← h3, hkn]
    rfl
  · intro h1
    simp only [OneCycle, not_forall] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    let S : Finset (ZMod n) := univ.filter fun i => ∃ m : ℕ, (next w v)^[m] a = i
    have hS : ∀ i, i ∈ S ↔ ∃ m : ℕ, (next w v)^[m] a = i := by simp [S]
    have hSm : ∀ i ∈ S, next w v i ∈ S := by
      intro i hi
      obtain ⟨m, rfl⟩ := (hS i).1 hi
      exact (hS _).2 ⟨m + 1, Function.iterate_succ_apply' _ _ _⟩
    have hSP : ∀ i ∈ S, i ∈ P := by
      intro i hi
      obtain ⟨m, rfl⟩ := (hS i).1 hi
      exact (hP _).2 (hbij.mapsTo.iterate m ha)
    obtain ⟨l, hl0, hl, -⟩ := sum_rows w v hw hwn hv S ⟨a, (hS a).2 ⟨0, rfl⟩⟩ hSm
      (hPi.mono fun i hi => hSP i hi)
    refine Matrix.exists_vecMul_eq_zero_iff.1
      ⟨fun i => l * (if i ∈ P then 1 else 0) - k * (if i ∈ S then 1 else 0), ?_, ?_⟩
    · intro h0
      have h5 := congrFun h0 b
      simp only [Pi.zero_apply] at h5
      rw [if_pos ((hP b).2 hb), if_neg fun h => hab ((hS b).1 h)] at h5
      linarith
    · ext j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter, hk, hl]
      ring

end OMA.P_mo_324534_c2

open OMA.S_mo_324534_c2 OMA.P_mo_324534_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_324534_c2.main := by
  classical
  intro n _ w v hw hwn hv _
  obtain ⟨h1, h2⟩ := formula w v hw hwn hv
  rw [det_cartan]
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne n
  by_cases h : OneCycle w v
  · have h3 := h1 h
    constructor
    · constructor
      · intro h4
        rw [h4, mul_one] at h3
        exact ⟨h, h3.symm⟩
      · rintro ⟨-, h4⟩
        rw [h4] at h3
        exact mul_left_cancel₀ hn (by rw [h3, mul_one])
    · rw [if_pos h, eq_div_iff hnq, ← h3]
      push_cast
      ring
  · have h3 := h2 h
    constructor
    · constructor
      · intro h4
        rw [h3] at h4
        exact absurd h4 (by norm_num)
      · rintro ⟨h4, -⟩
        exact absurd h4 h
    · rw [if_neg h, h3]
      simp
