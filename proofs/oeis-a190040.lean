import OMAStatements.S_oeis_a190040
/-!
Credit: @ivillar
The transition from a prefix to the next letter is the original transfer-matrix
argument. We evaluate it on triples directly. Fourth differences follow the same
linear transition, so a single finite check makes them vanish from level 8 on.
The sums at the two earlier levels are checked separately.
-/

namespace OMAA190040Helpers

open OMA.S_oeis_a190040 Finset

/-- A valid prefix: nondecreasing and following the rule. -/
def V {L : ℕ} (w : Fin L → Fin 9) : Prop := Monotone w ∧ Rule w

instance decV {L : ℕ} : DecidablePred (V (L := L)) := fun w => by
  unfold V Monotone Rule
  infer_instance

/-- The values as a function on `ℕ` (zero outside). -/
def xv {L : ℕ} (w : Fin L → Fin 9) (i : ℕ) : ℕ := if h : i < L then (w ⟨i, h⟩ : ℕ) else 0

/-- The rule at position `i`, for a function on `ℕ`. -/
def C (f : ℕ → ℕ) (i : ℕ) : Prop :=
  (∃ j, j < i ∧ i ≤ j + 3 ∧ f j = f i) ∨ (∃ j k, j < k ∧ k < i ∧ i ≤ j + 3 ∧ f j + f k = f i)

theorem rule_nat {L : ℕ} (w : Fin L → Fin 9) : Rule w ↔ ∀ i, i < L → 2 ≤ i → C (xv w) i := by
  unfold Rule C
  constructor
  · intro h i hi h2
    rcases h ⟨i, hi⟩ h2 with ⟨j, hj, h3, he⟩ | ⟨j, k, hjk, hk, h3, he⟩
    · refine Or.inl ⟨j, hj, h3, ?_⟩
      simp only [xv, dif_pos j.isLt, dif_pos hi]
      rw [he]
    · refine Or.inr ⟨j, k, hjk, hk, h3, ?_⟩
      simp only [xv, dif_pos j.isLt, dif_pos k.isLt, dif_pos hi]
      exact he
  · intro h i h2
    rcases h i i.isLt h2 with ⟨j, hj, h3, he⟩ | ⟨j, k, hjk, hk, h3, he⟩
    · have hjL : j < L := by omega
      refine Or.inl ⟨⟨j, hjL⟩, hj, h3, ?_⟩
      simp only [xv, dif_pos hjL, dif_pos i.isLt] at he
      exact Fin.ext he
    · have hjL : j < L := by omega
      have hkL : k < L := by omega
      refine Or.inr ⟨⟨j, hjL⟩, ⟨k, hkL⟩, hjk, hk, h3, ?_⟩
      simp only [xv, dif_pos hjL, dif_pos hkL, dif_pos i.isLt] at he
      exact he

theorem C_congr (f g : ℕ → ℕ) (i : ℕ) (h : ∀ j, j ≤ i → f j = g j) : C f i ↔ C g i := by
  unfold C
  constructor
  · rintro (⟨j, hj, h3, he⟩ | ⟨j, k, hjk, hk, h3, he⟩)
    · exact Or.inl ⟨j, hj, h3, by rw [← h j (by omega), ← h i le_rfl]; exact he⟩
    · exact Or.inr ⟨j, k, hjk, hk, h3, by
        rw [← h j (by omega), ← h k (by omega), ← h i le_rfl]; exact he⟩
  · rintro (⟨j, hj, h3, he⟩ | ⟨j, k, hjk, hk, h3, he⟩)
    · exact Or.inl ⟨j, hj, h3, by rw [h j (by omega), h i le_rfl]; exact he⟩
    · exact Or.inr ⟨j, k, hjk, hk, h3, by
        rw [h j (by omega), h k (by omega), h i le_rfl]; exact he⟩

theorem xv_snoc {L : ℕ} (w : Fin L → Fin 9) (y : Fin 9) (i : ℕ) :
    xv (Fin.snoc w y : Fin (L + 1) → Fin 9) i =
      if i < L then xv w i else if i = L then (y : ℕ) else 0 := by
  unfold xv
  by_cases h1 : i < L
  · rw [dif_pos (by omega), if_pos h1, dif_pos h1]
    simp [Fin.snoc, h1]
  · rw [if_neg h1]
    by_cases h2 : i = L
    · subst h2
      rw [dif_pos (by omega), if_pos rfl]
      simp [Fin.snoc]
    · rw [dif_neg (by omega), if_neg h2]

/-- The last three terms of a word of length `m + 3`. -/
def st {m : ℕ} (w : Fin (m + 3) → Fin 9) : ℕ × ℕ × ℕ := (xv w m, xv w (m + 1), xv w (m + 2))

/-- The rule for a new last term `c` after a window `t`. -/
def okw (t : ℕ × ℕ × ℕ) (c : ℕ) : Prop :=
  c = t.1 ∨ c = t.2.1 ∨ c = t.2.2 ∨ c = t.1 + t.2.1 ∨ c = t.1 + t.2.2 ∨ c = t.2.1 + t.2.2

instance : ∀ t c, Decidable (okw t c) := fun t c => by unfold okw; infer_instance

theorem rule_snoc {m : ℕ} (w : Fin (m + 3) → Fin 9) (y : Fin 9) :
    Rule (Fin.snoc w y : Fin (m + 3 + 1) → Fin 9) ↔ Rule w ∧ okw (st w) y := by
  rw [rule_nat, rule_nat]
  have hx := xv_snoc w y
  have e3 : xv (Fin.snoc w y : Fin (m + 3 + 1) → Fin 9) (m + 3) = y := by
    rw [hx]
    simp
  have elt : ∀ j, j < m + 3 → xv (Fin.snoc w y : Fin (m + 3 + 1) → Fin 9) j = xv w j :=
    fun j hj => by rw [hx, if_pos hj]
  constructor
  · intro h
    refine ⟨fun i hi h2 => ?_, ?_⟩
    · have := h i (by omega) h2
      rwa [C_congr _ (xv w) i (fun j hj => elt j (by omega))] at this
    · have h3 := h (m + 3) (by omega) (by omega)
      unfold C at h3
      unfold okw st
      simp only
      rcases h3 with ⟨j, hj, h4, he⟩ | ⟨j, k, hjk, hk, h4, he⟩
      · rw [e3, elt j hj] at he
        have : j = m ∨ j = m + 1 ∨ j = m + 2 := by omega
        rcases this with rfl | rfl | rfl <;> omega
      · rw [e3, elt j (by omega), elt k hk] at he
        have : (j = m ∧ k = m + 1) ∨ (j = m ∧ k = m + 2) ∨ (j = m + 1 ∧ k = m + 2) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rintro ⟨h, hok⟩ i hi h2
    by_cases hi3 : i < m + 3
    · rw [C_congr _ (xv w) i (fun j hj => elt j (by omega))]
      exact h i hi3 h2
    · have hi' : i = m + 3 := by omega
      subst hi'
      unfold C
      rw [e3]
      unfold okw st at hok
      simp only at hok
      rcases hok with he | he | he | he | he | he
      · exact Or.inl ⟨m, by omega, by omega, by rw [elt m (by omega)]; omega⟩
      · exact Or.inl ⟨m + 1, by omega, by omega, by rw [elt (m + 1) (by omega)]; omega⟩
      · exact Or.inl ⟨m + 2, by omega, by omega, by rw [elt (m + 2) (by omega)]; omega⟩
      · exact Or.inr ⟨m, m + 1, by omega, by omega, by omega, by
          rw [elt m (by omega), elt (m + 1) (by omega)]; omega⟩
      · exact Or.inr ⟨m, m + 2, by omega, by omega, by omega, by
          rw [elt m (by omega), elt (m + 2) (by omega)]; omega⟩
      · exact Or.inr ⟨m + 1, m + 2, by omega, by omega, by omega, by
          rw [elt (m + 1) (by omega), elt (m + 2) (by omega)]; omega⟩

theorem mono_snoc {k : ℕ} (w : Fin (k + 1) → Fin 9) (y : Fin 9) :
    Monotone (Fin.snoc w y : Fin (k + 1 + 1) → Fin 9) ↔ Monotone w ∧ w (Fin.last k) ≤ y := by
  rw [Fin.monotone_iff_le_succ, Fin.monotone_iff_le_succ, Fin.forall_fin_succ']
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

theorem st_snoc {m : ℕ} (w : Fin (m + 3) → Fin 9) (y : Fin 9) :
    st (m := m + 1) (Fin.snoc w y : Fin (m + 3 + 1) → Fin 9) = ((st w).2.1, (st w).2.2, (y : ℕ)) := by
  unfold st
  rw [xv_snoc, xv_snoc, xv_snoc, if_pos (by omega), if_pos (by omega)]
  simp

theorem last_eq {m : ℕ} (w : Fin (m + 3) → Fin 9) : (w (Fin.last (m + 2)) : ℕ) = (st w).2.2 := by
  show (w (Fin.last (m + 2)) : ℕ) = xv w (m + 2)
  unfold xv
  rw [dif_pos (by omega)]
  rfl

open Classical in
/-- Number of valid words of length `m + 3` whose last three terms are `s`. -/
noncomputable def N (m : ℕ) (s : ℕ × ℕ × ℕ) : ℕ :=
  #(univ.filter fun w : Fin (m + 3) → Fin 9 => V w ∧ st w = s)

theorem st_lt {m : ℕ} (w : Fin (m + 3) → Fin 9) :
    (st w).1 < 9 ∧ (st w).2.1 < 9 ∧ (st w).2.2 < 9 := by
  unfold st xv
  simp only [dif_pos (show m < m + 3 by omega), dif_pos (show m + 1 < m + 3 by omega),
    dif_pos (show m + 2 < m + 3 by omega)]
  exact ⟨(w _).isLt, (w _).isLt, (w _).isLt⟩

theorem st_mono {m : ℕ} (w : Fin (m + 3) → Fin 9) (hw : Monotone w) :
    (st w).1 ≤ (st w).2.1 ∧ (st w).2.1 ≤ (st w).2.2 := by
  unfold st xv
  simp only [dif_pos (show m < m + 3 by omega), dif_pos (show m + 1 < m + 3 by omega),
    dif_pos (show m + 2 < m + 3 by omega)]
  exact ⟨hw (show (⟨m, by omega⟩ : Fin (m + 3)) ≤ ⟨m + 1, by omega⟩ from by
      rw [Fin.le_iff_val_le_val]; simp),
    hw (show (⟨m + 1, by omega⟩ : Fin (m + 3)) ≤ ⟨m + 2, by omega⟩ from by
      rw [Fin.le_iff_val_le_val]; simp)⟩

theorem N_nonmono (m : ℕ) (s : ℕ × ℕ × ℕ) (h : ¬ (s.1 ≤ s.2.1 ∧ s.2.1 ≤ s.2.2)) : N m s = 0 := by
  classical
  unfold N
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro w - ⟨hV, rfl⟩
  exact h (st_mono w hV.1)

theorem mono_snoc3 {m : ℕ} (w : Fin (m + 3) → Fin 9) (y : Fin 9) :
    Monotone (Fin.snoc w y : Fin (m + 3 + 1) → Fin 9) ↔ Monotone w ∧ w (Fin.last (m + 2)) ≤ y :=
  mono_snoc (k := m + 2) w y

theorem V_snoc {m : ℕ} (w : Fin (m + 3) → Fin 9) (y : Fin 9) :
    V (Fin.snoc w y : Fin (m + 3 + 1) → Fin 9) ↔ V w ∧ (st w).2.2 ≤ (y : ℕ) ∧ okw (st w) y := by
  unfold V
  rw [mono_snoc3, rule_snoc, Fin.le_iff_val_le_val, last_eq]
  tauto

theorem cond_iff (V0 : Prop) (s1 s2 s3 a b c : ℕ) (hc : c < 9) :
    ((V0 ∧ s3 ≤ c ∧ okw (s1, s2, s3) c) ∧ (s2, s3, c) = (a, b, c)) ↔
      ((c < 9 ∧ b ≤ c ∧ okw (s1, a, b) c) ∧ V0 ∧ (s1, s2, s3) = (s1, a, b)) := by
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, h3⟩
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl, -⟩ := h3
    exact ⟨⟨hc, h1, h2⟩, h0, rfl⟩
  · rintro ⟨⟨-, h1, h2⟩, h0, h3⟩
    simp only [Prod.mk.injEq] at h3
    obtain ⟨-, rfl, rfl⟩ := h3
    exact ⟨⟨h0, h1, h2⟩, rfl⟩

theorem trans (m a b c : ℕ) :
    N (m + 1) (a, b, c) =
      ∑ t ∈ range 9, if c < 9 ∧ b ≤ c ∧ okw (t, a, b) c then N m (t, a, b) else 0 := by
  classical
  let e : Fin 9 × (Fin (m + 3) → Fin 9) ≃ (Fin (m + 3 + 1) → Fin 9) :=
    { toFun := fun p => Fin.snoc p.2 p.1
      invFun := fun w => (w (Fin.last (m + 3)), Fin.init w)
      left_inv := fun p => by simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun w => Fin.snoc_init_self w }
  have hL : N (m + 1) (a, b, c) = ∑ w : Fin (m + 3 + 1) → Fin 9,
      if V w ∧ st (m := m + 1) w = (a, b, c) then 1 else 0 := by
    unfold N
    rw [card_filter]
  rw [hL, ← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hR : ∀ t, (if c < 9 ∧ b ≤ c ∧ okw (t, a, b) c then N m (t, a, b) else 0) =
      ∑ v : Fin (m + 3) → Fin 9,
        if (c < 9 ∧ b ≤ c ∧ okw (t, a, b) c) ∧ (V v ∧ st v = (t, a, b)) then 1 else 0 := by
    intro t
    split_ifs with h
    · unfold N
      rw [card_filter]
      exact Finset.sum_congr rfl fun v _ => by simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl fun t _ => hR t]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hl : ∀ y, e (y, v) = (Fin.snoc v y : Fin (m + 3 + 1) → Fin 9) := fun y => rfl
  simp only [hl, V_snoc, st_snoc]
  have hs := st_lt v
  rw [Finset.sum_eq_single (st v).1]
  · by_cases hc : c < 9
    · rw [Finset.sum_eq_single ⟨c, hc⟩]
      · generalize st v = s at hs ⊢
        obtain ⟨s1, s2, s3⟩ := s
        exact if_congr (cond_iff (V v) s1 s2 s3 a b c hc) rfl rfl
      · intro y _ hy
        rw [if_neg]
        rintro ⟨-, h⟩
        apply hy
        apply Fin.ext
        simp only [Prod.mk.injEq] at h
        exact h.2.2
      · intro h
        exact absurd (mem_univ _) h
    · rw [Finset.sum_eq_zero, if_neg]
      · rintro ⟨⟨h, -⟩, -⟩
        exact hc h
      · intro y _
        rw [if_neg]
        rintro ⟨-, h⟩
        simp only [Prod.mk.injEq] at h
        have := y.isLt
        omega
  · intro t _ ht
    rw [if_neg]
    rintro ⟨-, -, h⟩
    exact ht (by rw [h])
  · intro h
    exact absurd (mem_range.mpr hs.1) h

theorem st0 (w : Fin 3 → Fin 9) (a b c : ℕ) (ha : a < 9) (hb : b < 9) (hc : c < 9) :
    st (m := 0) w = (a, b, c) ↔ w = ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩] := by
  unfold st xv
  simp only [dif_pos (show (0 : ℕ) < 0 + 3 by norm_num), dif_pos (show 0 + 1 < 0 + 3 by norm_num),
    dif_pos (show 0 + 2 < 0 + 3 by norm_num), Prod.mk.injEq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i
    · exact Fin.ext h0
    · exact Fin.ext h1
    · exact Fin.ext h2
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩

theorem N0_one (a b c : ℕ) (ha : a < 9) (hb : b < 9) (hc : c < 9)
    (h : V (![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩] : Fin 3 → Fin 9)) : N 0 (a, b, c) = 1 := by
  classical
  unfold N
  rw [card_eq_one]
  refine ⟨![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩], ?_⟩
  ext w
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨-, -, hs⟩
    exact (st0 w a b c ha hb hc).mp hs
  · rintro rfl
    exact ⟨mem_univ _, h, (st0 _ a b c ha hb hc).mpr rfl⟩

theorem N0_zero (a b c : ℕ) (ha : a < 9) (hb : b < 9) (hc : c < 9)
    (h : ¬ V (![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩] : Fin 3 → Fin 9)) : N 0 (a, b, c) = 0 := by
  classical
  unfold N
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro w - ⟨hV, hs⟩
  rw [(st0 w a b c ha hb hc).mp hs] at hV
  exact h hV

theorem a_eq (m : ℕ) : a (m + 1) = ∑ t ∈ range 9 ×ˢ range 9, N m (t.1, t.2, 8) := by
  classical
  unfold a
  rw [Fintype.card_subtype]
  have e : (univ.filter fun x : Fin (m + 1 + 2) → Fin 9 =>
      Monotone x ∧ x (Fin.last (m + 1 + 1)) = 8 ∧ Rule x) =
      univ.filter fun x : Fin (m + 3) → Fin 9 => V x ∧ (st x).2.2 = 8 := by
    apply filter_congr
    intro x _
    have hl := last_eq (m := m) x
    have h8 : x (Fin.last (m + 2)) = 8 ↔ (x (Fin.last (m + 2)) : ℕ) = 8 := by
      rw [Fin.ext_iff]
      rfl
    unfold V
    change Monotone x ∧ x (Fin.last (m + 2)) = 8 ∧ Rule x ↔ (Monotone x ∧ Rule x) ∧ (st x).2.2 = 8
    rw [h8, hl]
    tauto
  rw [e, card_eq_sum_card_fiberwise (f := fun x : Fin (m + 3) → Fin 9 => ((st x).1, (st x).2.1))
    (t := range 9 ×ˢ range 9) (fun x _ => by
      have := st_lt x
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      exact ⟨this.1, this.2.1⟩)]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold N
  rw [filter_filter]
  congr 1
  apply filter_congr
  intro x _
  constructor
  · rintro ⟨⟨hV, h8⟩, ht⟩
    refine ⟨hV, ?_⟩
    rw [← ht, ← h8]
  · rintro ⟨hV, hs⟩
    rw [hs]
    exact ⟨⟨hV, rfl⟩, rfl⟩

def cnt : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, i, j, k =>
    if h : i < 9 ∧ j < 9 ∧ k < 9 then
      if V (![⟨i,h.1⟩,⟨j,h.2.1⟩,⟨k,h.2.2⟩] : Fin 3 → Fin 9) then 1 else 0
    else 0
  | m+1, i, j, k =>
    ∑ t ∈ range 9, if (t ≤ i ∧ i ≤ j) ∧ k < 9 ∧ j ≤ k ∧ okw (t,i,j) k then cnt m t i j else 0

lemma cnt_eq (m i j k : ℕ) (hi : i < 9) (hj : j < 9) (hk : k < 9) :
    (N m (i,j,k) : ℤ) = cnt m i j k := by
  induction m generalizing i j k with
  | zero =>
    rw [cnt, dif_pos ⟨hi,hj,hk⟩]
    split
    · rw [N0_one i j k hi hj hk (by assumption), Nat.cast_one]
    · rw [N0_zero i j k hi hj hk (by assumption), Nat.cast_zero]
  | succ m ih =>
    rw [trans,cnt]
    push_cast
    refine sum_congr rfl fun t ht => ?_
    by_cases e : t ≤ i ∧ i ≤ j
    · simp only [e, true_and, ih t i j (mem_range.mp ht) hi hj]
    · simp [e, N_nonmono m (t,i,j) e]

lemma total (m : ℕ) : (a (m+1) : ℤ) = ∑ t ∈ range 9 ×ˢ range 9, cnt m t.1 t.2 8 := by
  rw [a_eq, Nat.cast_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [mem_product,mem_range,mem_range] at ht
  exact cnt_eq m _ _ _ ht.1 ht.2 (by decide)

def diff (m i j k : ℕ) : ℤ :=
  cnt (m+4) i j k - (4 * cnt (m+3) i j k - 6 * cnt (m+2) i j k +
    4 * cnt (m+1) i j k - cnt m i j k)

lemma start (i j k : Fin 9) : diff 8 i j k = 0 := by
  revert j k
  fin_cases i <;> decide +kernel

lemma advance (m i j k : ℕ) : cnt (m+1) i j k =
    ∑ t ∈ range 9, if (t ≤ i ∧ i ≤ j) ∧ k < 9 ∧ j ≤ k ∧ okw (t,i,j) k then cnt m t i j else 0 := rfl

lemma vanish (m : ℕ) (h : 8 ≤ m) (i j k : ℕ) (hi : i < 9) (hj : j < 9) (hk : k < 9) :
    diff m i j k = 0 := by
  induction m, h using Nat.le_induction generalizing i j k with
  | base => exact start ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
  | succ m _ ih =>
    unfold diff
    rw [advance (m+4), advance (m+3), advance (m+2), advance (m+1), advance m]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun t ht => ?_
    split_ifs
    · exact ih t i j (mem_range.mp ht) hi hj
    · ring

end OMAA190040Helpers

open OMAA190040Helpers OMA.S_oeis_a190040 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a190040.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+5 := ⟨n-5,by omega⟩
  change (a (m+4+1) : ℤ) = 4 * a (m+3+1) - 6 * a (m+2+1) + 4 * a (m+1+1) - a (m+1)
  rw [total (m+4), total (m+3), total (m+2), total (m+1), total m]
  rcases (show m = 6 ∨ m = 7 ∨ 8 ≤ m by omega) with rfl | rfl | hm
  · decide +kernel
  · decide +kernel
  apply sub_eq_zero.mp
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_eq_zero fun t ht => ?_
  rw [mem_product,mem_range,mem_range] at ht
  exact vanish m hm _ _ _ ht.1 ht.2 (by decide)
