import OMAReductions.R_oeis_a326410_R1_H1_R1

-- Step oeis-a326410.R1.H1.R1.H2
-- Credit: @Cube-Oakley

open OMA.S_oeis_a326410 Finset

namespace SquareSpiral

-- Exactly the turns 1 through L have happened before step k.
private lemma leg {k L : ℕ} (lo : (L + 1) ^ 2 < 4 * k) (hi : 4 * k ≤ (L + 2) ^ 2) :
    dir k = L % 4 := by
  have lt : L < k := by nlinarith [sq_nonneg ((L : ℤ) - 1)]
  unfold dir
  have turns : (range k).filter (fun j => 1 ≤ j ∧ (j + 1) ^ 2 / 4 < k) = Icc 1 L := by
    ext j
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨_, hj, hl⟩
      refine ⟨hj, ?_⟩
      by_contra! h
      have := Nat.pow_le_pow_left (show L + 2 ≤ j + 1 by omega) 2
      omega
    · rintro ⟨hj, h⟩
      have := Nat.pow_le_pow_left (show j + 1 ≤ L + 1 by omega) 2
      omega
  rw [turns, Nat.card_Icc, Nat.add_sub_cancel]

private lemma step {k : ℕ} (hk : 1 ≤ k) :
    pos (k + 1) = pos k + dirvec k := by
  ext <;> simp [pos, sum_Ico_succ_top hk]

private def last (r : ℕ) := (2 * r + 1) ^ 2

private lemma last_succ (r : ℕ) : last (r + 1) = last r + 8 * r + 8 := by
  unfold last
  ring

private lemma last_ge (r : ℕ) : r + 1 ≤ last r := by
  unfold last
  nlinarith

private lemma travel {a len : ℕ} {x y dx dy : ℤ} (ha : 1 ≤ a)
    (start : pos a = (x, y)) (straight : ∀ i < len, dirvec (a + i) = (dx, dy))
    (t : ℕ) (ht : t ≤ len) :
    pos (a + t) = (x + t * dx, y + t * dy) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [← Nat.add_assoc, step (by omega), straight t ht, ih (by omega)]
    ext <;> simp <;> ring

-- Each side owns its far corner. Offsets 0,...,2r+1 are measured from
-- the first point after a corner (or from the point after the old square).
private def Sides (r : ℕ) : Prop :=
  ∀ t : ℕ, t ≤ 2 * r + 1 →
    pos (last r + 1 + t) = ((r : ℤ) + 1, -(r : ℤ) + t) ∧
    pos (last r + 2 * r + 3 + t) = ((r : ℤ) - t, (r : ℤ) + 1) ∧
    pos (last r + 4 * r + 5 + t) = (-(r : ℤ) - 1, (r : ℤ) - t) ∧
    pos (last r + 6 * r + 7 + t) = (-(r : ℤ) + t, -(r : ℤ) - 1)

private lemma walk (r : ℕ) (base : pos (last r) = ((r : ℤ), -(r : ℤ))) : Sides r := by
  have hp := last_ge r
  have h0 : dirvec (last r) = (1, 0) := by
    have d : dir (last r) = 0 := by
      rw [leg (L := 4 * r) (by unfold last; nlinarith) (by unfold last; nlinarith)]
      omega
    simp [dirvec, d]
  have first : pos (last r + 1) = ((r : ℤ) + 1, -(r : ℤ)) := by
    rw [step (by omega), base, h0]
    ext <;> simp
  have h1 : ∀ i < 2 * r + 1, dirvec (last r + 1 + i) = (0, 1) := by
    intro i hi
    have d : dir (last r + 1 + i) = 1 := by
      rw [leg (L := 4 * r + 1) (by unfold last; nlinarith) (by unfold last; nlinarith)]
      omega
    simp [dirvec, d]
  have east (t : ℕ) (ht : t ≤ 2 * r + 1) :
      pos (last r + 1 + t) = ((r : ℤ) + 1, -(r : ℤ) + t) := by
    simpa using travel (by omega) first h1 t ht
  have c1 : pos (last r + 2 * r + 2) = ((r : ℤ) + 1, (r : ℤ) + 1) := by
    rw [show last r + 2 * r + 2 = last r + 1 + (2 * r + 1) by omega, east _ le_rfl]
    congr 1
    omega
  have h2 : ∀ i < 2 * r + 2, dirvec (last r + 2 * r + 2 + i) = (-1, 0) := by
    intro i hi
    have d : dir (last r + 2 * r + 2 + i) = 2 := by
      rw [leg (L := 4 * r + 2) (by unfold last; nlinarith) (by unfold last; nlinarith)]
      omega
    simp [dirvec, d]
  have north (t : ℕ) (ht : t ≤ 2 * r + 1) :
      pos (last r + 2 * r + 3 + t) = ((r : ℤ) - t, (r : ℤ) + 1) := by
    rw [show last r + 2 * r + 3 + t = last r + 2 * r + 2 + (t + 1) by omega,
      travel (by omega) c1 h2 _ (by omega)]
    ext <;> simp
    ring
  have c2 : pos (last r + 4 * r + 4) = (-(r : ℤ) - 1, (r : ℤ) + 1) := by
    rw [show last r + 4 * r + 4 = last r + 2 * r + 3 + (2 * r + 1) by omega, north _ le_rfl]
    congr 1
    omega
  have h3 : ∀ i < 2 * r + 2, dirvec (last r + 4 * r + 4 + i) = (0, -1) := by
    intro i hi
    have d : dir (last r + 4 * r + 4 + i) = 3 := by
      rw [leg (L := 4 * r + 3) (by unfold last; nlinarith) (by unfold last; nlinarith)]
      omega
    simp [dirvec, d]
  have west (t : ℕ) (ht : t ≤ 2 * r + 1) :
      pos (last r + 4 * r + 5 + t) = (-(r : ℤ) - 1, (r : ℤ) - t) := by
    rw [show last r + 4 * r + 5 + t = last r + 4 * r + 4 + (t + 1) by omega,
      travel (by omega) c2 h3 _ (by omega)]
    ext <;> simp
    ring
  have c3 : pos (last r + 6 * r + 6) = (-(r : ℤ) - 1, -(r : ℤ) - 1) := by
    rw [show last r + 6 * r + 6 = last r + 4 * r + 5 + (2 * r + 1) by omega, west _ le_rfl]
    congr 1
    omega
  have h4 : ∀ i < 2 * r + 2, dirvec (last r + 6 * r + 6 + i) = (1, 0) := by
    intro i hi
    have d : dir (last r + 6 * r + 6 + i) = 0 := by
      rw [leg (L := 4 * r + 4) (by unfold last; nlinarith) (by unfold last; nlinarith)]
      omega
    simp [dirvec, d]
  have south (t : ℕ) (ht : t ≤ 2 * r + 1) :
      pos (last r + 6 * r + 7 + t) = (-(r : ℤ) + t, -(r : ℤ) - 1) := by
    rw [show last r + 6 * r + 7 + t = last r + 6 * r + 6 + (t + 1) by omega,
      travel (by omega) c3 h4 _ (by omega)]
    ext <;> simp
  exact fun t ht => ⟨east t ht, north t ht, west t ht, south t ht⟩

private lemma sides (r : ℕ) : Sides r := by
  apply walk
  induction r with
  | zero => simp [last, pos]
  | succ r ih =>
    rw [last_succ, show last r + 8 * r + 8 = last r + 6 * r + 7 + (2 * r + 1) by omega,
      (walk r ih _ le_rfl).2.2.2]
    ext <;> simp <;> omega

private noncomputable def box (r : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-(r : ℤ)) (r : ℤ) ×ˢ Icc (-(r : ℤ)) (r : ℤ)

private lemma mem_box (r : ℕ) (z : ℤ × ℤ) :
    z ∈ box r ↔ (-(r : ℤ) ≤ z.1 ∧ z.1 ≤ r) ∧ (-(r : ℤ) ≤ z.2 ∧ z.2 ≤ r) := by
  simp [box]

private lemma card_box (r : ℕ) : (box r).card = last r := by
  have h : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  simp only [box, card_product, Int.card_Icc, h, last, sq]

private lemma cover (r : ℕ) : box r ⊆ (Icc 1 (last r)).image pos := by
  induction r with
  | zero =>
    rintro ⟨x, y⟩ h
    rw [mem_box] at h
    simp only at h
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    simp [hx, hy, last, pos]
  | succ r ih =>
    rintro ⟨x, y⟩ h
    rw [mem_box] at h
    simp only at h
    rw [last_succ]
    by_cases hin : (x, y) ∈ box r
    · exact image_mono pos (Icc_subset_Icc le_rfl (by omega)) (ih hin)
    rw [mem_box] at hin
    simp only at hin
    have hc :
        (x = (r : ℤ) + 1 ∧ -(r : ℤ) ≤ y) ∨
        (y = (r : ℤ) + 1 ∧ x ≤ (r : ℤ)) ∨
        (x = -(r : ℤ) - 1 ∧ y ≤ (r : ℤ)) ∨
        (y = -(r : ℤ) - 1 ∧ -(r : ℤ) ≤ x) := by omega
    rcases hc with c | c | c | c
    · let t := (y + r).toNat
      have ht : t ≤ 2 * r + 1 := by dsimp [t]; omega
      refine mem_image.mpr ⟨last r + 1 + t, mem_Icc.mpr (by omega), ?_⟩
      rw [(sides r t ht).1]
      apply Prod.ext <;> dsimp [t] <;> omega
    · let t := ((r : ℤ) - x).toNat
      have ht : t ≤ 2 * r + 1 := by dsimp [t]; omega
      refine mem_image.mpr ⟨last r + 2 * r + 3 + t, mem_Icc.mpr (by omega), ?_⟩
      rw [(sides r t ht).2.1]
      apply Prod.ext <;> dsimp [t] <;> omega
    · let t := ((r : ℤ) - y).toNat
      have ht : t ≤ 2 * r + 1 := by dsimp [t]; omega
      refine mem_image.mpr ⟨last r + 4 * r + 5 + t, mem_Icc.mpr (by omega), ?_⟩
      rw [(sides r t ht).2.2.1]
      apply Prod.ext <;> dsimp [t] <;> omega
    · let t := (x + r).toNat
      have ht : t ≤ 2 * r + 1 := by dsimp [t]; omega
      refine mem_image.mpr ⟨last r + 6 * r + 7 + t, mem_Icc.mpr (by omega), ?_⟩
      rw [(sides r t ht).2.2.2]
      apply Prod.ext <;> dsimp [t] <;> omega

-- The interval and its target have the same size, so coverage precludes
-- repetitions. This avoids sixteen separate comparisons of pairs of sides.
private lemma fill (r : ℕ) : (Icc 1 (last r)).image pos = box r := by
  symm
  apply eq_of_subset_of_card_le (cover r)
  exact card_image_le.trans (by rw [card_box, Nat.card_Icc, Nat.add_sub_cancel])

theorem unique {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (e : pos m = pos n) : m = n := by
  let r := m + n
  have bound := last_ge r
  have hinj : Set.InjOn pos ↑(Icc 1 (last r)) := by
    apply injOn_of_card_image_eq
    rw [fill, card_box, Nat.card_Icc, Nat.add_sub_cancel]
  exact hinj (mem_Icc.mpr ⟨hm, by dsimp [r] at *; omega⟩)
    (mem_Icc.mpr ⟨hn, by dsimp [r] at *; omega⟩) e

theorem exists_label (z : ℤ × ℤ) : ∃ n : ℕ, 1 ≤ n ∧ pos n = z := by
  let r := z.1.natAbs + z.2.natAbs
  have h : z ∈ box r := by rw [mem_box]; dsimp [r]; omega
  obtain ⟨n, hn, he⟩ := mem_image.mp (cover r h)
  exact ⟨n, (mem_Icc.mp hn).1, he⟩

private lemma inside {n r : ℕ} (hn : 1 ≤ n) : pos n ∈ box r ↔ n ≤ last r := by
  rw [← fill]
  constructor
  · intro h
    obtain ⟨m, hm, he⟩ := mem_image.mp h
    obtain ⟨hm, hm'⟩ := mem_Icc.mp hm
    rwa [← unique hm hn he]
  · exact fun h => mem_image_of_mem _ (mem_Icc.mpr ⟨hn, h⟩)

private lemma near {m n r : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : adj m n) (hr : n ≤ last r) : m ≤ last (r + 1) := by
  have hn' := (mem_box r _).mp ((inside hn).mpr hr)
  have hx := abs_le.mp h.2.1
  have hy := abs_le.mp h.2.2
  apply (inside hm).mp
  rw [mem_box]
  omega

-- For centers 2 and 3 the whole second square would be too generous.
-- Its last eight labels are on the west and south sides, both out of reach.
private lemma small {m n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 3)
    (hm : m ≤ 25) (h : adj m n) : m < 18 := by
  have p := (sides 0 (n - 2) (by omega)).1
  rw [show last 0 + 1 + (n - 2) = n by unfold last; omega] at p
  have hx := abs_le.mp h.2.1
  have hy := abs_le.mp h.2.2
  rw [p] at hx hy
  by_contra! hm'
  by_cases hh : m ≤ 21
  · have q := (sides 1 (m - 18) (by omega)).2.2.1
    rw [show last 1 + 4 * 1 + 5 + (m - 18) = m by unfold last; omega] at q
    rw [q] at hx
    simp only at hx
    omega
  · have q := (sides 1 (m - 22) (by omega)).2.2.2
    rw [show last 1 + 6 * 1 + 7 + (m - 22) = m by unfold last; omega] at q
    rw [q] at hy
    simp only at hy
    omega

theorem bound {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : adj m n) : m < 4 * n + 10 := by
  have ex : ∃ r : ℕ, n ≤ last r := ⟨n, by have := last_ge n; omega⟩
  have hi := Nat.find_spec ex
  have low : ∀ r < Nat.find ex, last r < n :=
    fun _ hr => lt_of_not_ge (Nat.find_min ex hr)
  have mhi := near hm hn h hi
  match he : Nat.find ex with
  | 0 =>
    rw [he] at mhi
    unfold last at mhi
    omega
  | 1 =>
    have lo := low 0 (by omega)
    rw [he] at mhi
    unfold last at lo mhi
    by_cases hs : n ≤ 3
    · have := small (by omega) hs (by omega) h
      omega
    · omega
  | r + 2 =>
    have lo := low (r + 1) (by omega)
    rw [he] at mhi
    unfold last at lo mhi
    nlinarith

private lemma positive_of_adj {m n : ℕ} (hn : 9 < n) (h : adj m n) : 1 ≤ m := by
  by_contra! h0
  have hx := abs_le.mp h.2.1
  have hy := abs_le.mp h.2.2
  have hpos : pos m = (0, 0) := by rw [show m = 0 by omega]; simp [pos]
  rw [hpos] at hx hy
  simp only at hx hy
  have hbox : pos n ∈ box 1 := by rw [mem_box]; omega
  have := (inside (by omega : 1 ≤ n)).mp hbox
  unfold last at this
  omega

private noncomputable def offsets := (box 1).erase 0

private lemma count_offsets : offsets.card = 8 := by
  have hz : (0 : ℤ × ℤ) ∈ box 1 := by simp [mem_box]
  rw [offsets, card_erase_of_mem hz, card_box]
  rfl

private lemma adjacent {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    adj m n ↔ pos m - pos n ∈ offsets := by
  have he : pos m = pos n ↔ m = n := ⟨unique hm hn, congrArg pos⟩
  simp only [adj, offsets, mem_erase, sub_ne_zero, ne_eq, he, mem_box,
    Prod.fst_sub, Prod.snd_sub, Int.natCast_one, abs_le]

/-- The enumeration for positive labels, including the center of the spiral. -/
theorem positive_neighbors (n : ℕ) (hn : 1 ≤ n) :
    ∃ v : Fin 8 → ℕ, Function.Injective v ∧ (∀ i, 1 ≤ v i) ∧
      (∀ i, v i < 4 * n + 10) ∧ ∀ m : ℕ, 1 ≤ m ∧ adj m n ↔ ∃ i, v i = m := by
  choose get hp hpos using exists_label
  let e : Fin 8 ≃ ↥offsets := (equivFinOfCardEq count_offsets).symm
  let v : Fin 8 → ℕ := fun i => get ((e i).val + pos n)
  have hshift (i : Fin 8) : pos (v i) - pos n = (e i).val := by
    rw [show pos (v i) = (e i).val + pos n from hpos _, add_sub_cancel_right]
  have hv (i : Fin 8) : 1 ≤ v i := hp _
  have ha (i : Fin 8) : adj (v i) n := by
    rw [adjacent (hv i) hn, hshift]
    exact (e i).property
  refine ⟨v, ?_, hv, fun i => bound (hv i) hn (ha i), ?_⟩
  · intro i j hij
    apply e.injective
    apply Subtype.ext
    rw [← hshift, ← hshift, hij]
  · intro m
    constructor
    · rintro ⟨hm, h⟩
      let d : ↥offsets := ⟨pos m - pos n, (adjacent hm hn).mp h⟩
      refine ⟨e.symm d, unique (hv _) hm ?_⟩
      change pos (get ((e (e.symm d)).val + pos n)) = pos m
      rw [hpos, e.apply_symm_apply]
      exact sub_add_cancel _ _
    · rintro ⟨i, rfl⟩
      exact ⟨hv i, ha i⟩

/-- Beyond the first nine labels, even the extra natural label zero
at the origin cannot be adjacent to the center under consideration. -/
theorem neighbors (n : ℕ) (hn : 9 < n) :
    ∃ v : Fin 8 → ℕ, Function.Injective v ∧ (∀ i, 1 ≤ v i) ∧
      (∀ i, v i < 4 * n + 10) ∧ ∀ m : ℕ, adj m n ↔ ∃ i, v i = m := by
  obtain ⟨v, inj, hp, hb, hv⟩ := positive_neighbors n (by omega)
  refine ⟨v, inj, hp, hb, fun m => ?_⟩
  rw [← hv]
  exact ⟨fun h => ⟨positive_of_adj hn h, h⟩, And.right⟩

end SquareSpiral

theorem OMA.solution : OMA.R_oeis_a326410_R1_H1_R1.H2 := by
  intro n hn
  exact SquareSpiral.neighbors n (by omega)
