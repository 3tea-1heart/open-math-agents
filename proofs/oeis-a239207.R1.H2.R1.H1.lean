import OMAReductions.R_oeis_a239207_R1_H2_R1

-- Step oeis-a239207.R1.H2.R1.H1: finite prime witnesses for 1000 < n <= 1300.
-- Credit: @C6JW
-- Adapted from the merged R1.H1 certificate architecture by @tharunekam,
-- with partition recurrences from @Jwolf52 (R8) and @wispiANt (R10)
-- and the reduction framework by @goldjoshua81-dev.

namespace A239207Counts

/-! ## `q(n)` as a subset count -/

/-- Distinct-part partitions of `n` are the subsets of `{1, …, n}` summing to `n`. -/
theorem strictPartitionCount_eq_subsetCount (n : ℕ) :
    OMA.S_oeis_a239207.q n =
      ((Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)).card := by
  unfold OMA.S_oeis_a239207.q
  refine Finset.card_bij' (fun p _ => p.parts.toFinset)
    (fun s hs => ⟨s.val, fun {i} hi => by
        have := (Finset.mem_powerset.1 (Finset.mem_filter.1 hs).1) hi
        exact (Finset.mem_Icc.1 this).1,
      by simpa [Finset.sum_val] using (Finset.mem_filter.1 hs).2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.1 hp).2
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Multiset.mem_toFinset] at hi
      exact Finset.mem_Icc.2 ⟨p.parts_pos hi, by
        have := Multiset.le_sum_of_mem hi; rw [p.parts_sum] at this; exact this⟩
    · rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
      simpa using p.parts_sum
  · intro s hs
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact s.nodup
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.1 hp).2
    ext1
    simp [Multiset.dedup_eq_self.2 hnd]
  · intro s hs
    ext1
    simp

theorem subsetCount_zero (n : ℕ) :
    ((Finset.Icc 1 0).powerset.filter (fun s => ∑ x ∈ s, x = n)).card =
      if n = 0 then 1 else 0 := by
  by_cases h : n = 0 <;> simp [h, Finset.filter_singleton, eq_comm]

theorem subsetCount_succ (K n : ℕ) :
    ((Finset.Icc 1 (K + 1)).powerset.filter (fun s => ∑ x ∈ s, x = n)).card =
      ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = n)).card +
        if K + 1 ≤ n then
          ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = n - (K + 1))).card
        else 0 := by
  simp only [Finset.card_filter]
  have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
  rw [hIcc, Finset.sum_powerset_insert hnot]
  congr 1
  have key : ∀ t ∈ (Finset.Icc 1 K).powerset,
      (if ∑ x ∈ insert (K + 1) t, x = n then 1 else 0) =
        if K + 1 ≤ n then (if ∑ x ∈ t, x = n - (K + 1) then 1 else 0) else 0 := by
    intro t ht
    have hKt : K + 1 ∉ t := fun h => hnot (Finset.mem_powerset.1 ht h)
    rw [Finset.sum_insert hKt]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl key]
  split_ifs <;> simp

/-- For `n ≤ K` the bound `K` on the parts is irrelevant. -/
theorem subsetCount_of_le (n : ℕ) : ∀ K, n ≤ K →
    ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = n)).card =
      ((Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)).card := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hK ih =>
    rw [subsetCount_succ, if_neg (by omega), add_zero, ih]

/-! ## The coefficient table of `∏ (1 + x^k)` -/

section Table

variable (N : ℕ) (t : ℕ → List ℕ) (h0 : t 0 = 1 :: List.replicate N 0)
  (hs : ∀ K, t (K + 1) = List.zipWith (· + ·) (t K) (List.replicate (K + 1) 0 ++ t K))
include h0 hs

theorem tbl_length (K : ℕ) : (t K).length = N + 1 := by
  induction K with
  | zero => simp [h0]
  | succ K ih => simp [hs, ih]

theorem tbl_getD (K : ℕ) : ∀ i ≤ N, (t K).getD i 0 =
    ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = i)).card := by
  induction K with
  | zero =>
    intro i hi
    rw [subsetCount_zero]
    rcases i with _ | i
    · simp [h0]
    · simp [h0, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  | succ K ih =>
    intro i hi
    have hlen := tbl_length N t h0 hs K
    rw [subsetCount_succ, ← ih i hi]
    simp only [hs, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
    have h1 : i < (t K).length := by omega
    rw [List.getElem?_eq_getElem h1]
    by_cases hk : K + 1 ≤ i
    · rw [if_pos hk, ← ih (i - (K + 1)) (by omega), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega)]
      simp
    · rw [if_neg hk, List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [show i < K + 1 by omega]

end Table

/-- One table gives every value `q(n)` with `n ≤ N`. -/
theorem strictPartitionCount_eq_rec (N n : ℕ) (hn : n ≤ N) :
    OMA.S_oeis_a239207.q n = (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) N).getD n 0 := by
  rw [strictPartitionCount_eq_subsetCount,
    tbl_getD N (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) rfl (fun _ => rfl)
      N n hn,
    subsetCount_of_le n N hn]

/-- Partitions of `n` with every part at most `K`. -/
theorem pc_le_card (n : ℕ) : ∀ p : n.Partition, ∀ i ∈ p.parts, i ≤ n := by
  intro p i hi
  have := Multiset.le_sum_of_mem hi
  rw [p.parts_sum] at this
  exact this

theorem partitionCount_eq_bounded (n : ℕ) :
    OMA.S_oeis_a239207.pt n = (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ n)).card := by
  unfold OMA.S_oeis_a239207.pt
  rw [Finset.filter_true_of_mem (fun p _ => pc_le_card n p), Finset.card_univ]

theorem bounded_zero (n : ℕ) :
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ 0)).card =
      if n = 0 then 1 else 0 := by
  have key : ∀ p : n.Partition, (∀ i ∈ p.parts, i ≤ 0) ↔ p.parts = 0 := by
    intro p
    constructor
    · intro h
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro i hi
      have := p.parts_pos hi
      have := h i hi
      omega
    · intro h i hi
      rw [h] at hi
      simp at hi
  simp only [key]
  split_ifs with hn
  · subst hn
    rw [Finset.card_eq_one]
    refine ⟨Nat.Partition.indiscrete 0, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; exact Subsingleton.elim _ _
    · intro _
      have := p.parts_sum
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro i hi
      have h1 := p.parts_pos hi
      have h2 := Multiset.le_sum_of_mem hi
      omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    have := p.parts_sum
    rw [hp] at this
    simp at this
    omega

theorem bounded_succ (K n : ℕ) :
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ K + 1)).card =
      (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ K)).card +
        if K + 1 ≤ n then
          (Finset.univ.filter (fun p : (n - (K + 1)).Partition => ∀ i ∈ p.parts, i ≤ K + 1)).card
        else 0 := by
  rw [← Finset.card_filter_add_card_filter_not (fun p : n.Partition => K + 1 ∈ p.parts),
    Finset.filter_filter, Finset.filter_filter, add_comm]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hK⟩ i hi
      have := h i hi
      have : i ≠ K + 1 := fun e => hK (e ▸ hi)
      omega
    · intro h
      exact ⟨fun i hi => by have := h i hi; omega, fun hm => by have := h _ hm; omega⟩
  · split_ifs with hn
    · refine Finset.card_bij'
        (fun p hp => Nat.Partition.partitionWithPartEquiv (by omega) hn
          ⟨p, (Finset.mem_filter.1 hp).2.2⟩)
        (fun q _ => ((Nat.Partition.partitionWithPartEquiv (n := n) (a := K + 1)
          (by omega) hn).symm q).1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        intro i hi
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
        exact hp.1 i (Multiset.mem_of_mem_erase hi)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
        refine ⟨fun i hi => ?_, Multiset.mem_cons_self _ _⟩
        rcases Multiset.mem_cons.1 hi with h | h
        · omega
        · exact hq i h
      · intro p hp
        simp
      · intro q hq
        simp
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro p _ ⟨_, hm⟩
      have := pc_le_card n p _ hm
      omega


theorem bounded_of_le (n : ℕ) : ∀ K, n ≤ K →
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ K)).card =
      (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ n)).card := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hK ih => rw [bounded_succ, if_neg (by omega), add_zero, ih]

/-- The reversed scan computing `new i = old i + new (i - (k+1))`. -/
theorem scan_spec (N k : ℕ) (old : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ≤ N, f i = old.getD i 0 + if k + 1 ≤ i then f (i - (k + 1)) else 0) :
    ∀ m ≤ N + 1, (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) m).length = m ∧
      ∀ j < m, (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) m).getD j 0 =
        f (m - 1 - j) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hlen, hget⟩ := ih (by omega)
    refine ⟨congrArg Nat.succ hlen, ?_⟩
    intro j hj
    rcases j with _ | j
    · show List.getD (_ :: _) 0 0 = _
      rw [List.getD_cons_zero, show m + 1 - 1 - 0 = m by omega, hf m (by omega)]
      congr 1
      split_ifs with h
      · rw [hget k (by omega)]; congr 1; omega
      · rfl
    · show List.getD (_ :: _) (j + 1) 0 = _
      rw [List.getD_cons_succ, hget j (by omega)]
      congr 1; omega

theorem getD_reverse_of_lt (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l.reverse.getD i 0 = l.getD (l.length - 1 - i) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hi]

theorem scan_rev (N k : ℕ) (old : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ≤ N, f i = old.getD i 0 + if k + 1 ≤ i then f (i - (k + 1)) else 0) :
    ∀ i ≤ N, (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse.getD
        i 0 = f i := by
  intro i hi
  obtain ⟨hlen, hget⟩ := scan_spec N k old f hf (N + 1) le_rfl
  rw [getD_reverse_of_lt _ i (by omega), hlen, hget _ (by omega)]
  congr 1; omega

/-- Row `K` of the table holds the number of partitions of `i` with parts `≤ K`. -/
theorem prow_spec (N : ℕ) (K : ℕ) :
    (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      K).length = N + 1 ∧
    ∀ i ≤ N, (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      K).getD i 0 =
      (Finset.univ.filter (fun p : i.Partition => ∀ j ∈ p.parts, j ≤ K)).card := by
  induction K with
  | zero =>
    refine ⟨by simp, fun i hi => ?_⟩
    rw [bounded_zero]
    rcases i with _ | i
    · simp
    · simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  | succ K ih =>
    obtain ⟨_, hrow⟩ := ih
    have hf : ∀ i ≤ N,
        (Finset.univ.filter (fun p : i.Partition => ∀ j ∈ p.parts, j ≤ K + 1)).card =
          (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
            (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
              (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r)
                (N + 1)).reverse) K).getD i 0 +
          if K + 1 ≤ i then
            (Finset.univ.filter (fun p : (i - (K + 1)).Partition => ∀ j ∈ p.parts, j ≤ K + 1)).card
          else 0 := by
      intro i hi
      rw [hrow i hi, bounded_succ]
    obtain ⟨hlen, _⟩ := scan_spec N K _ _ hf (N + 1) le_rfl
    exact ⟨by simp only [List.length_reverse]; exact hlen, scan_rev N K _ _ hf⟩

/-- One table gives every value `p(n)` with `n ≤ N`. -/
theorem partitionCount_eq_rec (N n : ℕ) (hn : n ≤ N) :
    OMA.S_oeis_a239207.pt n = (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      N).getD n 0 := by
  rw [(prow_spec N N).2 n hn, bounded_of_le n N hn, ← partitionCount_eq_bounded]


/-- A packed list with slot width `w` is less than `2 ^ (w * length)`. -/
theorem pack_lt (w : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) :
    l.foldr (fun a acc => a + 2 ^ w * acc) 0 < 2 ^ (w * l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a < 2 ^ w := hl a (by simp)
    have hP := ih (fun x hx => hl x (by simp [hx]))
    simp only [List.foldr_cons, List.length_cons]
    calc a + 2 ^ w * l.foldr (fun a acc => a + 2 ^ w * acc) 0
        < 2 ^ w * (l.foldr (fun a acc => a + 2 ^ w * acc) 0 + 1) := by rw [mul_add]; omega
      _ ≤ 2 ^ w * 2 ^ (w * l.length) := Nat.mul_le_mul_left _ hP
      _ = 2 ^ (w * (l.length + 1)) := by rw [← pow_add]; ring_nf

/-- Slot `i` of a packed list is entry `i`. -/
theorem pack_digit (w : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) (i : ℕ) :
    (l.foldr (fun a acc => a + 2 ^ w * acc) 0 / 2 ^ (w * i)) % 2 ^ w = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    have ha : a < 2 ^ w := hl a (by simp)
    have hl' : ∀ x ∈ l, x < 2 ^ w := fun x hx => hl x (by simp [hx])
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    simp only [List.foldr_cons]
    rcases i with _ | i
    · rw [mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      simp
    · rw [show w * (i + 1) = w + w * i by ring, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, zero_add, ih hl' i]
      simp

theorem pack_append (w : ℕ) (l₁ l₂ : List ℕ) :
    (l₁ ++ l₂).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      l₁.foldr (fun a acc => a + 2 ^ w * acc) 0 +
        2 ^ (w * l₁.length) * l₂.foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    simp only [List.cons_append, List.foldr_cons, List.length_cons, ih]
    rw [show w * (l₁.length + 1) = w + w * l₁.length by ring, pow_add]
    ring

theorem pack_replicate_zero (w k : ℕ) :
    (List.replicate k 0).foldr (fun a acc => a + 2 ^ w * acc) 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

/-- A shift by `k` slots is a multiplication by `2 ^ (w * k)`. -/
theorem pack_shift (w k : ℕ) (l : List ℕ) :
    (List.replicate k 0 ++ l).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      2 ^ (w * k) * l.foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  rw [pack_append, pack_replicate_zero, List.length_replicate, zero_add]

/-- Entrywise addition (equal lengths) is addition of the packed numbers. -/
theorem pack_add (w : ℕ) (l₁ l₂ : List ℕ) (h : l₁.length = l₂.length) :
    (List.zipWith (· + ·) l₁ l₂).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      l₁.foldr (fun a acc => a + 2 ^ w * acc) 0 + l₂.foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      simp only [List.zipWith_cons_cons, List.foldr_cons, List.length_cons] at h ⊢
      rw [ih l₂ (by omega)]
      ring

/-- Truncation to `m` entries is reduction modulo `2 ^ (w * m)`. -/
theorem pack_take (w m : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) :
    (l.take m).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      l.foldr (fun a acc => a + 2 ^ w * acc) 0 % 2 ^ (w * m) := by
  have hsplit := pack_append w (l.take m) (l.drop m)
  rw [List.take_append_drop] at hsplit
  have hlt := pack_lt w (l.take m) (fun x hx => hl x (List.mem_of_mem_take hx))
  rw [List.length_take] at hsplit hlt
  rcases le_total m l.length with hm | hm
  · rw [min_eq_left hm] at hsplit hlt
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [min_eq_right hm] at hsplit hlt
    rw [List.take_of_length_le hm]
    have hfull := pack_lt w l hl
    refine (Nat.mod_eq_of_lt (lt_of_lt_of_le hfull ?_)).symm
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hm)

/-! ### The packed q-table -/

section PackQ

variable (w N : ℕ) (t : ℕ → List ℕ) (h0 : t 0 = 1 :: List.replicate N 0)
  (hs : ∀ K, t (K + 1) = List.zipWith (· + ·) (t K) (List.replicate (K + 1) 0 ++ t K))
  (Q : ℕ → ℕ) (hQ0 : Q 0 = 1)
  (hQs : ∀ K, Q (K + 1) = Q K + (2 ^ (w * (K + 1)) * Q K) % 2 ^ (w * (N + 1)))
include h0 hs

theorem tbl_entry_le_pt (K x : ℕ) (hx : x ∈ t K) : ∃ i ≤ N, x ≤ OMA.S_oeis_a239207.pt i := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hlen := tbl_length N t h0 hs K
  have h := tbl_getD N t h0 hs K i (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  refine ⟨i, by omega, ?_⟩
  rw [h]
  calc ((Finset.Icc 1 K).powerset.filter (fun s => ∑ y ∈ s, y = i)).card
      ≤ ((Finset.Icc 1 (max K i)).powerset.filter (fun s => ∑ y ∈ s, y = i)).card := by
        apply Finset.card_le_card
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_powerset] at hs ⊢
        exact ⟨fun y hy => Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (hs.1 hy)).1,
          le_trans (Finset.mem_Icc.1 (hs.1 hy)).2 (le_max_left K i)⟩, hs.2⟩
    _ = OMA.S_oeis_a239207.q i := by
        rw [subsetCount_of_le i (max K i) (le_max_right K i), ← strictPartitionCount_eq_subsetCount]
    _ ≤ OMA.S_oeis_a239207.pt i := by
        unfold OMA.S_oeis_a239207.q OMA.S_oeis_a239207.pt Nat.Partition.distincts
        exact Finset.card_filter_le _ _

include hQ0 hQs in
theorem Q_eq_pack (hpt : ∀ i ≤ N, OMA.S_oeis_a239207.pt i < 2 ^ w) :
    ∀ K ≤ N, Q K = (t K).foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  intro K hK
  induction K with
  | zero =>
    rw [hQ0, h0]
    simp only [List.foldr_cons, pack_replicate_zero]
    ring
  | succ K ih =>
    have hl := tbl_length N t h0 hs K
    have hbound : ∀ x ∈ List.replicate (K + 1) 0 ++ t K, x < 2 ^ w := by
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · rw [List.eq_of_mem_replicate h]; exact Nat.two_pow_pos w
      · obtain ⟨i, hi, hle⟩ := tbl_entry_le_pt N t h0 hs K x h
        exact lt_of_le_of_lt hle (hpt i hi)
    rw [hQs, ih (by omega), hs, List.zipWith_eq_zipWith_take_min]
    have hmin : min (t K).length (List.replicate (K + 1) 0 ++ t K).length = N + 1 := by
      simp [hl]
    rw [hmin, List.take_of_length_le (by omega),
      pack_add w _ _ (by simp [hl]), pack_take w (N + 1) _ hbound, pack_shift]

end PackQ

/-- `q(n)` is slot `n` of the packed q-table. -/
theorem strictPartitionCount_eq_packed (w N n : ℕ) (hpt : ∀ i ≤ N, OMA.S_oeis_a239207.pt i < 2 ^ w)
    (hn : n ≤ N) :
    OMA.S_oeis_a239207.q n = ((Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => B + (2 ^ (w * (K + 1)) * B) % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w := by
  have ht0 : (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) 0 =
      1 :: List.replicate N 0 := rfl
  have hts : ∀ K, (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) (K + 1) =
      List.zipWith (· + ·) ((fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
        (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) K)
        (List.replicate (K + 1) 0 ++ (fun K => Nat.rec (motive := fun _ => List ℕ)
          (1 :: List.replicate N 0)
          (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) K) :=
    fun _ => rfl
  rw [Q_eq_pack w N _ ht0 hts (fun K => Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => B + (2 ^ (w * (K + 1)) * B) % 2 ^ (w * (N + 1))) K) rfl (fun _ => rfl) hpt N le_rfl,
    pack_digit w _ (fun x hx => by
      obtain ⟨i, hi, hle⟩ := tbl_entry_le_pt N _ ht0 hts N x hx
      exact lt_of_le_of_lt hle (hpt i hi)) n]
  exact strictPartitionCount_eq_rec N n hn

theorem partitionCount_le_two_pow (n : ℕ) : OMA.S_oeis_a239207.pt n ≤ 2 ^ n := by
  unfold OMA.S_oeis_a239207.pt
  calc Fintype.card (Nat.Partition n) ≤ Fintype.card (Composition n) :=
        Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj
    _ = 2 ^ (n - 1) := composition_card n
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Horner iteration: if `P ≡ A + X P`, then `P ≡ A (1 + X + ⋯ + X^j) + X^(j+1) P`. -/
theorem geo_iter (A P X M : ℕ) (G : ℕ → ℕ) (hG0 : G 0 = 1)
    (hGs : ∀ j, G (j + 1) = (1 + X * G j) % M) (h : P ≡ A + X * P [MOD M]) :
    ∀ j, P ≡ A * G j + X ^ (j + 1) * P [MOD M] := by
  intro j
  induction j with
  | zero => simpa [hG0] using h
  | succ j ih =>
    have step : P ≡ A + X * (A * G j + X ^ (j + 1) * P) [MOD M] :=
      h.trans (Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ ih))
    refine step.trans ?_
    have e : A + X * (A * G j + X ^ (j + 1) * P) =
        A * (1 + X * G j) + X ^ (j + 1 + 1) * P := by ring
    rw [e, hGs]
    exact Nat.ModEq.add_right _ (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _).symm)

section PackP

variable (w N : ℕ) (hpt : ∀ i ≤ N, OMA.S_oeis_a239207.pt i < 2 ^ w) (pr : ℕ → List ℕ)
  (hpr : ∀ K, pr K = Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
    (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse) K)
include hpr

theorem pr_length (K : ℕ) : (pr K).length = N + 1 := by rw [hpr]; exact (prow_spec N K).1

theorem pr_getD (K i : ℕ) (hi : i ≤ N) : (pr K).getD i 0 =
    (Finset.univ.filter (fun p : i.Partition => ∀ j ∈ p.parts, j ≤ K)).card := by
  rw [hpr]; exact (prow_spec N K).2 i hi

include hpt in
theorem pr_entry_lt (K x : ℕ) (hx : x ∈ pr K) : x < 2 ^ w := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hlen := pr_length N pr hpr K
  have h := pr_getD N pr hpr K i (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  rw [h]
  calc _ ≤ (Finset.univ : Finset i.Partition).card := Finset.card_filter_le _ _
    _ = OMA.S_oeis_a239207.pt i := by rw [Finset.card_univ]; rfl
    _ < 2 ^ w := hpt i (by omega)

/-- The list identity behind the packed step: `new = old + shift (K+1) new`, truncated. -/
theorem pr_succ_eq (K : ℕ) : pr (K + 1) =
    List.zipWith (· + ·) (pr K) ((List.replicate (K + 1) 0 ++ pr (K + 1)).take (N + 1)) := by
  apply List.ext_getElem
  · simp [pr_length N pr hpr]
  · intro i h1 h2
    have hi : i ≤ N := by rw [pr_length N pr hpr] at h1; omega
    have e1 := pr_getD N pr hpr (K + 1) i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at e1
    rw [e1, List.getElem_zipWith, List.getElem_take, bounded_succ]
    have e0 := pr_getD N pr hpr K i hi
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [pr_length N pr hpr]; omega), Option.getD_some] at e0
    rw [e0]
    congr 1
    by_cases hk : K + 1 ≤ i
    · rw [if_pos hk, List.getElem_append_right (by simp; omega)]
      have e2 := pr_getD N pr hpr (K + 1) (i - (K + 1)) (by omega)
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [pr_length N pr hpr]; omega), Option.getD_some] at e2
      simp only [List.length_replicate]
      rw [e2]
    · rw [if_neg hk, List.getElem_append_left (by simp; omega)]
      simp

include hpt in
theorem P_eq_pack (P : ℕ → ℕ) (hP0 : P 0 = 1)
    (hPs : ∀ K, P (K + 1) = (P K * Nat.rec (motive := fun _ => ℕ) 1
      (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
        % 2 ^ (w * (N + 1))) :
    ∀ K, P K = (pr K).foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  intro K
  induction K with
  | zero =>
    rw [hP0, hpr]
    show 1 = (1 :: List.replicate N 0).foldr (fun a acc => a + 2 ^ w * acc) 0
    simp only [List.foldr_cons, pack_replicate_zero]; ring
  | succ K ih =>
    set M := 2 ^ (w * (N + 1)) with hM
    set X := 2 ^ (w * (K + 1)) with hX
    set A := (pr K).foldr (fun a acc => a + 2 ^ w * acc) 0
    set Pk := (pr (K + 1)).foldr (fun a acc => a + 2 ^ w * acc) 0 with hPk
    have hbound : ∀ x ∈ List.replicate (K + 1) 0 ++ pr (K + 1), x < 2 ^ w := by
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · rw [List.eq_of_mem_replicate h]; exact Nat.two_pow_pos w
      · exact pr_entry_lt w N hpt pr hpr (K + 1) x h
    have hP : Pk = A + (X * Pk) % M := by
      rw [hPk]
      conv_lhs => rw [pr_succ_eq N pr hpr K]
      rw [pack_add w _ _ (by simp [pr_length N pr hpr]), pack_take w (N + 1) _ hbound,
        pack_shift]
    have hPlt : Pk < M := by
      have := pack_lt w (pr (K + 1)) (fun x hx => pr_entry_lt w N hpt pr hpr (K + 1) x hx)
      rwa [pr_length N pr hpr] at this
    have hmod : Pk ≡ A + X * Pk [MOD M] := by
      conv_lhs => rw [hP]
      exact Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
    have hit := geo_iter A Pk X M (fun j => Nat.rec (motive := fun _ => ℕ) 1
      (fun _ g => (1 + X * g) % M) j) rfl (fun _ => rfl) hmod (N / (K + 1))
    have hdvd : M ∣ X ^ (N / (K + 1) + 1) := by
      rw [hM, hX, ← pow_mul]
      apply Nat.pow_dvd_pow
      have : N + 1 ≤ (K + 1) * (N / (K + 1) + 1) := Nat.lt_mul_div_succ N (by omega)
      calc w * (N + 1) ≤ w * ((K + 1) * (N / (K + 1) + 1)) := Nat.mul_le_mul_left _ this
        _ = w * (K + 1) * (N / (K + 1) + 1) := by ring
    have hzero : X ^ (N / (K + 1) + 1) * Pk ≡ 0 [MOD M] :=
      (Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_right hdvd Pk))
    have hfin := hit.trans (Nat.ModEq.add_left _ hzero)
    rw [add_zero] at hfin
    rw [hPs, ih]
    exact Eq.trans (hfin.symm : _ % M = Pk % M) (Nat.mod_eq_of_lt hPlt)

end PackP

/-- `p(n)` is slot `n` of the packed p-table. -/
theorem partitionCount_eq_packed (w N n : ℕ)
    (hpt : ∀ i ≤ N, OMA.S_oeis_a239207.pt i < 2 ^ w) (hn : n ≤ N) :
    OMA.S_oeis_a239207.pt n = ((Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => (B * Nat.rec (motive := fun _ => ℕ) 1
        (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
          % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w := by
  have hpr : ∀ K, (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      K) K = Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse) K :=
    fun _ => rfl
  rw [P_eq_pack w N hpt _ hpr (fun K => Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => (B * Nat.rec (motive := fun _ => ℕ) 1
        (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
          % 2 ^ (w * (N + 1))) K) rfl (fun _ => rfl) N,
    pack_digit w _ (fun x hx => pr_entry_lt w N hpt _ hpr N x hx) n]
  exact partitionCount_eq_rec N n hn

/-- Evaluate the truncated geometric factor by a single natural division. -/
theorem geom_fast (X M j : ℕ) (hx : 1 < X) (hm : 1 < M) :
    Nat.rec (motive := fun _ => ℕ) 1 (fun _ g => (1 + X * g) % M) j =
      ((X^(j+1)-1)/(X-1)) % M := by
  let F (t : ℕ) := Nat.rec (motive := fun _ => ℕ) 1 (fun _ g => 1 + X*g) t
  have series (t : ℕ) : F t * (X-1) + 1 = X^(t+1) := by
    induction t with
    | zero => change 1 * (X-1) + 1 = X^1; simp; omega
    | succ t ih =>
      change (1+X*F t)*(X-1)+1 = X^(t+1+1)
      rw [pow_succ, ← ih]
      have h : X-1+1 = X := by omega
      calc
        _ = F t*(X-1)*X + (X-1+1) := by ring
        _ = _ := by rw [h]; ring
  have reduction (t : ℕ) :
      Nat.rec (motive := fun _ => ℕ) 1 (fun _ g => (1 + X*g) % M) t = F t % M := by
    induction t with
    | zero => exact (Nat.mod_eq_of_lt hm).symm
    | succ t ih =>
      change (1+X*_ ) % M = (1+ X*F t) % M
      rw [ih]
      exact Nat.ModEq.add_left 1 (Nat.ModEq.mul_left X (Nat.mod_modEq _ _))
  rw [reduction, ← series, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

theorem partitionCount_eq_fast (w N n : ℕ) (hwpos : 0 < w)
    (hpt : ∀ i ≤ N, OMA.S_oeis_a239207.pt i < 2 ^ w) (hn : n ≤ N) :
    OMA.S_oeis_a239207.pt n = ((Nat.rec (motive := fun _ => ℕ) 1 (fun K B =>
      (B * (((2 ^ (w*(K+1)*(N/(K+1)+1))-1) / (2 ^ (w*(K+1))-1)) % 2 ^ (w*(N+1))))
        % 2 ^ (w*(N+1))) N) / 2^(w*n)) % 2^w := by
  rw [partitionCount_eq_packed w N n hpt hn]
  have factor (K : ℕ) :
      Nat.rec (motive := fun _ => ℕ) 1
        (fun _ g => (1+2^(w*(K+1))*g) % 2^(w*(N+1))) (N/(K+1)) =
        ((2^(w*(K+1)*(N/(K+1)+1))-1)/(2^(w*(K+1))-1)) % 2^(w*(N+1)) := by
    rw [geom_fast, ← pow_mul] <;> apply Nat.one_lt_two_pow <;> positivity
  simp_rw [factor]

/-- Read one coefficient of a natural number whose slots have equal width. -/
def digit (width packed i : ℕ) : ℕ := (packed / 2 ^ (width * i)) % 2 ^ width


def pValue (n : ℕ) : ℕ := digit 128 0x135a796ff97b63a10a140327954b198012b0f58830bdb5862581a14bd8ad50c0120d2ee3c089c79fdc2e6f72e4d0a900116ef448f67e4b849d498a355e20df2010d6161fea2d14c60ec877d7775e875010426664c844c89b2ec1fc6f8418a5700fb3b89a8fa3fcec3326154fd39212f00f29e1be3cacf550dfa1f5cb38e715d00ea4b83a5f4ef499b624dc5d8f08e7600e2413db1856f1a9b5033e4ac34927400da7cdc27ab56e3834c415ef1b1a6b600d2fc05d4d823cbdeaae303a677122a00cbbc7582ba1375fd242c76e3aed22f00c4bbf94fe044ae39c36b70ca796d8500bdf8720cd9fcd38b3d91946eb5121100b76fd29ea3de5425a549b0ac08565200b1201f66374d7898839380836807f600ab076dad11a5f4888a70d1458d662700a523e3168a3dab4d79fc8c4040742c009f73b515cf80220e6bcc3d5062b9b80099f5286864b290292669fe56a21f0d0094a69094fb2ab5ff37557fb361dd92008f864f6e82f2ec11c9378d1bbaa15a008a92d49b4ffc87baa0f1e1ccafdec30085ca9d20321f0d2fb7bff58301b7d200812c32ef5f36fa1a5a370aa04d2110007cb62c7b0fc289900715f12a41caae0078672c4baf5def63a168303f98cee000743de099837b71d2208faa43ab6a3f00703902e9aba6bef468e52ab441bfef006c5757ae5f8e1f399d0080d5ddf81c006897adea4feff4ee338f3e4a68cf480064f8ded710678eade12beb72950cb8006179cd8e70e9e941b5f7991e315200005e1966b6ae91cd5eaded9fd4b695a4005ad6a0316422f523104b60058849950057b078cd236dc925a8e649ea191b620054a5f7f9a179003e9726bd7784d6500051b62d7e600c31bc20165e75f8a6d3004ee03133bfe6672d64ec98eec51d5a004c2322be6796201be8d41d10abc97b00497e294ceb8d33bbf76d85330968980046f07357a4aab6ba1139950c26b0640044793662a30fafe060637c5344c0d4004217aec1aba91e99ff3907d1a21a29003fcb1f5e2f6ac9cc8ce53835bb7c6f003d92d17f2bc2a2d448925b5e567a7d003b6e1492e45464a816a80d1d5d5c7800395c3dfa66909ea3b279319cbcfdd400375ca8d6c839afeb7feecb885fde9500356eb5d812647def2fe9d5fbb527d4003391cb0dcafa06d71adb429cf18a7c0031c553b90f3277aca5c0cb7b6664f3003008c02031f24465c64631181ef317002e5b8563d15e03b8b2873c0042649a002cbd1d5557629e7118f1bef76bee85002b2d064ed954d625765dbdfd7059a20029aac30c4b2d5c8d75fdc2e062151b002835da85fb45c5d7ad88641430e8620026cdd7cc4bd6a6777bf8ee1c7ed18500257249e49fd040d8aa938f30b0df5e002422c3a770fd60e78003b72e156e320022dedb9f85b379bf55a8183ba93be00021a62bea3ca3e3518f5c312ca77d530020785218e5b04859c735a3f8d95924001f54ef131ef005537d163a0b4c47be001e3ba6fa2d5d7bef547ae0cbdc863a001d2c210d48e94748343325d19b0005001c26078ed3f5df1d2c5d771cef0c44001b2907aa7680a5f362fef96f35dd46001a34d15c157da954f7aae5f9467a3c00194917579f29959a98318a3f7849e50018658ef1a55198c95068779a87f3f5001789f008becb3a2ee4b1e5340c780b0016b5f4efa98e967c87e2073cde4f260015e95a58271c094ae40dc3ec498db9001523df3e8d0b24273f2b7c24d202f900146544d603d3f6b7b302b20401593b0013ad4e756e152933a64762045ed4680012fbc184f2c94fab44a944705b43d7001250656c250c368e6638e5ef66fe9f0011ab0380c43dc40a0c44d350873be400110b66f60f7b7284d2262c1b47f4f40010715ccca7936a6ff1320cff983ea7000fdcb3c2fabce861ba6bd7706bd900000f4d3c463588f2f624691a4e199365000ec2c863b4a47520b32e03a95f355a000e3d2bbaf329a7b7832abb272a86a4000dbc3b6ff1625a3bcf43512381e7f7000d3fce1e0fff28e325db85b779a8fe000cc7bbcb5be90e3629e7575234e7f9000c53dddc46f30a45f39dc68aafcaae000be40f07c9d0d978a7e7300430e711000b782b4bebd5f1b77b734453b7b274000b100fe2ad1d3ec661e69c12d319be000aab9b374fd665aef5c3319a395c7e000a4aacdbfd90bb515ce6483d5366370009ed257fc5769ace5469773be3619d000992e6e4f0856cfc60e0954175e5a500093bd3d7a8e7816efbfeb8d40d8b8f0008e7d024f1acdab304f896d667b559000896c091ec3748cf1a5f9d5e5051700008488ad368c4a553ecda4d5a7bf4820007fd1585bf97c1762cddacc766975f0007b44824f0559ee4dfef1d9c832f3f00076e0b050540e50f171be8d503607300072a474ab811340d5e2bfd864077ee0006e8e6e4563701c4a09acf32566c320006a9d482e26f1a789dc7f0a84c093f00066cfb93719ab0eb5ef49e88ba52ec0006324838c0e2285ecad497321b14db0005f9a7450339710c08c8e315a97a530005c30633e46cf2a2eb36fca92b8b5700058e5324bfed9c8c54485b12ea9d0300055b7cd509a1cd6b22c0295399271300052a729ae70f5ed2627e7d3ad9f49c0004fb245ff741438435720289890cdf0004cd829c47d8d1aac8bce609a9567c0004a17e5175c80b40566dc711a105840004770905f83f00e56018970168ab7800044e14c09462ca5b6d2c1a0d956b170004269403f8708724612d9a210a159c00040079ca7cfa6ccf0bfa3e964d65b60003dbb9820af81a6f584fca736075df0003b84708256e3cd8d205b2443e860400039616a6157c0867c321be66b1341d0003751d0d37a72e79e672f5cb6570900003554f536948c0f5b31115092bb946000336a2ef9506f0387153163627bebf0003190db65d50ba14252bf12f9da7410002fc85d6e3d97dd39e7db04edbfea60002e101d7ad1afbf689ab220537fc890002c678939eec92fb8ae472662912f90002ace13719468f6525f146b71d95c9000294333d285026821c711e0d33a7d000027c666ccede33876f09416c7264c700026572d668900f66b5af0e085557c200024f50d122bedf805e4a98448d4811000239f8f88b7a7fe90ce34370417454000225642a35d5bd543ebf66fa240db30002118b8372c9eabe2f7663a44194510001fe685f1e0001656bbd1c71a4c7590001ebf4537dd3685480d4d9b636ae020001da293035e83d4a8976bdcbf7345e0001c900fc4bb484ec3537907fbc0ce50001b875f43c610557f9f66c99d5ace20001a88288236bbe12a367af82051f710001992159f17af435c1498ab11054d800018a4d3bb2d4a35174367d54ae8aeb00017c012de4f2d3e765f0d5b48ecce600016e385ddab1e127837eab77e443ae000160ee242e9a19eab59f310583cff30001541e0342ca661845df473e38cb52000147c3a5ce0db2dd6a8046343976a000013bdadd75a8de9aac2724f11890ac0001305fa17372b2428d732ff88ecab70001254e0d47cb2a3b92972dd9eec56100011aa25f770ae5b54b8ff3aeb5991700011058f8520709d58607472f996c230001066e58c9493f2701844f47ad849c0000fcdf214a9eac45e9739a8e97b5da0000f3a810a8a3f1cea825ff5143a20f0000eac6030bf7320140ab655e09e30f0000e235f0edbc1b35fa1a5d44d830900000d9f4ee1b20c00890997621ea9ae90000d20028c194c3cf063c2b048d4d970000ca54e88367065b33a8cfc29bb5960000c2f08d948087e6eafb673ebfcfbc0000bbd08fdef5b6273ed393434ffbfa0000b4f27e2f29b68c8cf2976311d92c0000ae53fd6741906338e5e7d92e84210000a7f2c7b9a754814eef003dc0f54d0000a1ccabea5f881cdc5a15ba1526e500009bdf8c96f52de7a276f2dd384c2d000096295f84c2cc414377e42d7a3b7c000090a82cf560c1c909daf8c81be01b00008b5a0f01031b6c16c0d47c1ff4ac0000863d30f692f0c290292d18c5b8f30000814fcec1510db4e132b5ef356bfc00007c903453d16376e71237160bcf34000077fcbd18205f6f8c43a076b6f0b600007393d364e4dd1539281d3f337c0300006f53eff752f09fc8683fc03fb6e300006b3b9971c5441cfca5a7e7d7a4d70000674963ded42f6a0a577d0959451d0000637bf038c3163a103455e7ddb8b400005fd1ebf51dee142b00535f18145400005c4a1094621973d805a79a4d4f06000058e323358f055a7e83c5b47b50c90000559bf42d7c2c0291dd035ff044b5000052735ea1d34a64387fe33df782cf00004f6848278eb72c29ea5c0691779600004c79a064dce101df6212fe05b5df000049a660b64b07d02231380734e13c000046ed8bd71a49871ab1382a2204b20000444e2d8ca316c9fbcaff51c8b083000041c75a54ac177b8ac9ea3c572b4200003f582f169a7267f38d430cffe8a300003cffd0d7624ea9e024d786bf0b4200003abd6c701f411c02de6ebedadf980000389036473d2c74c55278896cadc3000036776a0c1ae7cabd9e82da134601000034724a7510c5771acbee6e23d1130000328020ffc5d3ce95d79cfe6379c1000030a03db3bf6a36b685477bd61b8700002ed1f6e71747e7db8c747519fe4b00002d14a90545366db261b0c282f18000002b67b657e9c8dfa917320b9028a5000029ca86d188720f0594ba678fd7c30000283c87da1fc7b57b8666db32f79c000026bd2c1d8f5f3794b6875668b2080000254beb5bbb41fbcc9c22087cf28d000023e8423a5d83d8f32875890d0d1d00002291b218770ddb393a17b9572ec300002147c0e35132c34ddb3ff0622ecf00002009f8ed022152814b9b2cb3a43500001ed7e8c466c2db4d014ea415885f00001db1230e850ac8c321ec341bd77600001c953e614a2e07fc9e49ecb62e1e00001b83d51f98a7943390916b863a5100001a7c85569a59fd170df242a3aa720000197ef09c4b84b4792cabfb2b3a7b0000188abbef33a766bd8f6499f5095e0000179f8f9741cdb3cfee65f1f9d545000016bd1707c21a6cc093da0c79cc9b000015e300c262c31dfad25bf0581d4300001510fe3b3f0345374ebfac5ed0de00001446c3bde6e2349c333b919abb140000138408535af76de72203b9ca052d000012c885a8f3a74728c9c3a72791b000001213f7f82b9d08bccefa4a0846af000011661def45907e64fdd41b3c7e24000010beb89ac5ab4452c7e4ff198f6f0000101d8b4fb725ffac74a9430c0b4b00000f825b96b6f747bf222a041d314500000eecf117bcad5b76603769b15ca400000e5d15869ac8eb6e7b9d5b11adfd00000dd29490302a54acebe0018acd8900000d4d3bc8445bb6f08703117b5a9b00000cccda9808b96b1e9f8e11b14fe300000c51422d38af9583d39f360d133600000bda4569d376f2d87015086c466f00000b67b8d469ec9ff955e9b5c0e88800000af97288fb508877056fe3bf923300000a8f4a2a5be470203032e599b9d100000a2918d420923bfb685ebad1274a000009c6b90d0aeb475484852e0ed3b30000096806b9f0fc3d2d6f00779e7de30000090cdf111c992c2585057b6bfe4e000008b5208e1dec658cbdabb7f2822c00000860aae60d383d8c68cd5f61dda20000080f5efc37dffc19f0f4779acf8e000007c11ed734ef49a10a8f493295cc00000775cd965d792847f5d7314b2c260000072d4f67a548276cb76d09f67793000006e7897dd078fb21f278e9d0e013000006a4620702b7084f8e28fb5ee58400000663c023a4efcfb53cead8f12a4e000006258bdd9e6e78f91cd781b04aa7000005e9ae1fde6c1a9ea5327a047882000005b010ae333bc626b35f7da1efdf000005789e1d6c52df9b6d60f6464bae0000054341cbc486e6b84e426f1ba0b20000050fe7d991f19c2309e30f257bd3000004de7d2239035f7f2edb34d0a5c6000004aeef356061c980a510665124ee000004812c506345e7af924964ad6bc3000004552358002223d8347d874dd00d0000042ac3d2416bcecfed4d7641e59700000401fde09e77826c5f45044ee8fb000003dac23a526a207532d5d5209f64000003b50226e75220bb3cbbaf53300100000390af78f38e2e19278d785780ce0000036dbc8907b6c5577bf91b8861a20000034c1c30cb50a815b8aa59fda2ea0000032bc1c6469d85060bc257d59f9a0000030ca11757ef3beaaa2ee4685527000002eeae6552f0a29f4fc6608e766d000002d1de60c864aea2aa17fd867a0a000002b6262574ea6786fa6cf48a2bb60000029b7b3655610faa8f3a81eb958700000281d379df9484d196448238a4340000026925365de5fe9c2909df68fa0300000251670e6cb10858e374b561d98a0000023a8ffd9837e2f970b007ba07d600000224975519ed65b4fd57b0d47fc90000020f74b8b3fcfc7f9252a94b76e4000001fb201ba9fb8d78fa8ea0f354e4000001e791bdd5b5dde1402d67fcef5e000001d4c228d71a86560bac279eaf6d000001c2aa2d5e46a8eadc9b64005386000001b142e08ec56c41d1e024da5d46000001a085997b1ac0b77b9aae603b29000001906beeb7ba29fa85464d9daf7200000180efb404923363f6129bd00d76000001720af80c5cd9eed743f807377400000163b80238ec96ede602d5b875ae00000155f1509bb4d446f253d017b0bf00000148b195e9d371042fcfd34389610000013bf3b78ae79d04f10582ea52e40000012fb2cbba08b7497cc0aa1c42f700000123ea17b8360531d527ecdf6cba00000118950e0f9e0caaa58bc468ce930000010daf4ce722190164580f4f912900000103349c657ffc65cfc5fe53fca5000000f920ed239178330d0ec6fd23f4000000ef7056ad15de44a90203274f16000000e61f160f7f76f9cfe7a5b22203000000dd298c764304467ddaf5e1685e000000d48c3dd42c5b55d3ab9aea07f5000000cc43cf993f85d3f84c9feee383000000c44d0774b22ae9c69003de13b4000000bca4ca228d28337beca6ed8ab1000000b5481a448a456237f7ec36de34000000ae341745c5cb93801354409800000000a765fc48df8483f002d9b7a878000000a0db1f202a3f4c5d052d5af4aa0000009a90ef4f8c710b64c2ab1a757c0000009484f517b7e1506a09c71baa400000008eb4d08a618cf8c2618ca4469f000000891e38a72607f3cfb410ea0f4e00000083befa80c9a7a87ed1db42dff70000007e94f86a86a5e6e4bf84f82ab2000000799e292d1e37f752ba010be04d00000074d897436447c8989ef7a085000000007042601e0016f87ef4c6a64a0a0000006bd9b36e1e95b32101e5a6f97e000000679cd276d5a2a33c1e99f80e8a000000638a0f64f9be93517423d2df830000005f9fccad29fe5651b4169a3b590000005bdc7c6fd831315de1d16add55000000583e9fe31549adb9e92f64fd5e00000054c4c6c1ec1b7cb2300073617e000000516d8ec116734486970ec6fc0d0000004e37a308da6dc03154763084be0000004b21bbb3dfc2e13eef21abfe22000000482a9d52ce78871053c9a253f6000000455118748a1f272a9a1ef7994e00000042940932de5a4d1b5f45ff21f90000003ff256c37307642fcbbeb0f26b0000003d6af30cdfd79b567e7e67f68d0000003afcda3fb8a61ba9ab2216136600000038a712736d3b01c32f5fef0be60000003668ab46d885c2bde6efea3a610000003440bd845ca799bb87124a58db000000322e6ac96a6875fefa2fe29b1b0000003030dd3153e7538edd73d1d2c30000002e4747034b8217dea8a5787a0e0000002c70e26371119e8b309a5554f20000002aacf106d0acba1bcb4f7c9f7700000028fabbea373125e0c348f770720000002759930bc1d3de80d3ba508bc200000025c8cd270ef3a19fcefabaa0ac0000002447c773f7588c681b893bde9800000022d5e567b7f37f5e604a41d86100000021729078750f2a597f51b2ed4f000000201d37e300bbf0a0b50c44eed30000001ed55072cf0f4664417231b8a10000001d9a544c03973982b22dc7f6060000001c6bc2b784239834536531cbb40000001b491ff0fdc00d5864f06de0cf0000001a31f4f6c96da167dcb99105330000001925cf5b9ed6c68a9a1c56a03c0000001824411a03df792d11a4e45c97000000172ce069689374a537c29a10dc000000163f4794df8f0df2a83895f865000000155b14d363945790ac390f580c000000147fea219b8dc7a0fec1725e4700000013ad6d1d0eca121d600cd201ca00000012e346e0bbc2486107561d8dfb000000122123e3043bedcd2fa4f784e10000001166b3d4e214920c66c686997200000010b3a982587bf748f5f46af1ce0000001007bab415d4d78ed9a9160f900000000f62a0123ae34ec1f3249a32030000000ec415083c5ac6bb38c862def80000000e2bd7a9d4444b36805e858a2f0000000d99a898f91962ba0413b442a40000000d0d4aecd0cf367565fca072620000000c8684199669f3aa6904ce67140000000c051bd9690927a77837b4d9000000000b88dc15fbb3612ac47375bffe0000000b1190d31d79ddbb014a560c430000000a9f081a11dc73c02559ae0d6c0000000a3111e5b1a27e1b80df2f48f300000009c7800f4ca7478be339ba80e30000000962263c455f8b53faf86db21d0000000900d9cc5f221097ecb2bea59700000008a371c8b87f63c066642dd7050000000849c6d36b34378c190afd70a100000007f3b317cb7f3886bd1c93614f00000007a1123b40de1386594060edc30000000751c14eb26e4a1cd07acf6ef400000007059ec08165285706a51d81c800000006bc8a4f0c46f2b14373714f9f000000067664fbb5b82b36c278608f94000000063310fe69f4c3f6917dab363000000005f271b99e2834601ecd77e5af00000005b46baec50ed71f2d1a5fa67d0000000578e4733474af7e0284c47f35000000053fc2a5774fde79ae706c93f60000000508ede3085da126a0a584108c00000004d44ebe714fd010d83aa1e1ef00000004a1ceb5cabe7a57d363a6391300000004715829993581ce15ca22998a0000000442d65403d907ab63d51c217a00000004163540613d240afb19e0109300000003eb61c3172dc5b199f2e97b3d00000003c24971ca42d266c811d33e03000000039ada9bda3aaaafcfbf4caf530000000375044328322b4f0824f1e3390000000350b61523ed23add0dada6117000000032de0641d7d162827a5e87242000000030c7420d8adee2b164d9c937900000002ec62d45fb942aceeeae8706900000002cd9e9a12d8b1d8f144adb1ba00000002b01a19f266fdf13f8858666d0000000293c8832155cb9543e432f60500000002789d869dd34e9c50ee9d8d69000000025e8d522e0fccc61099997a1800000002458c8b7f26bb450962fd53d8000000022d904b744255e75fe282f32000000002168e19a422f9dca3e436607100000002007be80345432f5a6b660b6c00000001eb500eb8f2ff681e2d27e39300000001d701481d9b71f2702148b57300000001c386ace0df3b25d3ab6ca43800000001b0d7b055cb69e0932e38c834000000019eec1ce3cdebdab0e849b663000000018dbc109afbaaf5a60175a854000000017d3ff9ea4e3f54db364ae3b7000000016d7094768c2fd276246054bf000000015e46e6109b5512c238c48a1b000000014fbc3bca091007cac521f9680000000141ca27269fb2fb4b82770b5900000001346a7b69ebb54c784cf04eca0000000127974aff9e1d06e6bc287fcf000000011b4ae4fdc3ef92c6f2f78603000000010f7fd2bfd4824d983b066071000000010430d599a2264668823e609500000000f958e4a141f53fa6013df02d00000000eef32a8f08730a40474a919800000000e4fb03b2c1523ee9d0c426b800000000db6bfbfd50f001ded24773e300000000d241cd1df6142f7227c11b9300000000c9785cb26a2beaca31e826c000000000c10bba892597c7e2f78d8ee100000000b8f81ef514beb53eeeaedb9500000000b139e932116e8b1c346e7b0700000000a9cd9dd97aa4ecf05768cb2b00000000a2afe5664b3197616eee8cbb000000009bdd8ac815b8a096007563c80000000095537a045279b92281bfa1c4000000008f0ebee570e3a0d6476de9a600000000890c83b7246a66fa9a99f52300000000834a100f694e58e6c2196764000000007dc4c7a3c309e14ae3ede5f600000000787a292a3af0dd80349c3e8a000000007367cd45aa34d207c693de07000000006e8b657cdef9e2985b09bc250000000069e2bb3c3078d8161e6c9b0800000000656baee11a4decb665b0e4b600000000612436cf7b127afb7b936d30000000005d0a5e9016344a7f553426cf00000000591c45f7fcaf9c7851945b1e000000005558205883dcb27f2bd48a390000000051bc33b774ed881974cc5a99000000004e46d80f230068e9630dce8a000000004af6769618d6cf473dd9fe920000000047c9890e12493bcc734789710000000044be9919f87f08d08053fc030000000041d43f9a9ac07304eea87b61000000003f092411e06f66cab93ac96a000000003c5bfc0c334d11786af768580000000039cb8a8fe3b4b0a8674abc1b0000000037569f924adbbaea25a6358d0000000034fc17727179f014532f0ef60000000032bada7903756084a04fe377000000003091dc5d5b5471a98dc2a6b4000000002e801bcf7246b074f7522db5000000002c84a2068392077a2a23be82000000002a9e825434192b8e46462d0e0000000028ccd9bc1086b166e803023d00000000270ece8f366add076e9fcafb000000002563900bfe4d895330b2f7270000000023ca56017e563d34bf6d18b00000000022426076bebf1da365cc98ab0000000020caf7557ac8c04177cd2f08000000001f636a184a5935d1f90d5689000000001e0b0f7c11d4eadcfa7a626e000000001cc14534971849d2b7a7480a000000001b856fa41bc26d36d56225fd000000001a56f995de3f8c53fae1905f00000000193553fb64324d20927670fb00000000181ff5ac72017f4b34a403d00000000017165b2994693c95d4e53f75000000001618066121fe8b4a4fd2a4710000000015247e769b98c7eafa1ec3a200000000143b4f8c538fab8555528c2f00000000135c0a8f44ad343c833328710000000012864505029b3e8ccda87c6b0000000011b998dbae72cf6e634c61320000000010f5a43bdae9fd1d21e325ee00000000103a095c4c6ab52168fbef7a000000000f866e57822341b6786c43ff000000000eda7d02f5df249414eed90a000000000e35e2c8012e6ec59083ac6a000000000d98507e57110020176fc58e000000000d017a480204b9dc590ecaf9000000000c71176ed6f79772e08f181b000000000be6e2434e3b5cdc4da97338000000000b6297fcb42e16c2d69bb95c000000000ae3f89aa3db782e0b679e7d000000000a6ac6c7be654277e43de16e0000000009f6c7bd9286abd4d5736dd7000000000987c329a8064a325472ff7400000000091d8313a3659ca3bbbae0160000000008b7d3c476931b38e308921500000000085683ae93d5db37acf1755e0000000007f9635718969c46321cf0460000000007a0453fe61380e73c34dbee00000000074afdd29e7022e5feddd4150000000006f9634c7cf512561e1b24ed0000000006ab4dab00ae855be228f124000000000660969960f3e91af36a3eb0000000000619195ec3b79aa68ec16d6c0000000005d4b2cd2dd11565bbc1e50a000000000593413125c2e43397e4b0ec000000000554a44201ca4b0c24c2f276000000000518bd12da4f88536f10342e0000000004df6e041a1452c5cfc2622e0000000004a89ab5a5c1823c9729866d00000000047427f994b627342954aaf1000000000441fbc775386b91431a8ca0000000000411fd301664e65e024036de0000000003e41451d2725596a6595c400000000003b82a4d54175b9c892199c000000000038e293ad214b7d0aa0f5ef9000000000365fc1fbc19d20bd481d69700000000033f8ee4d46a31d04dd71b2800000000031ace4cb1d9e3a250151d380000000002f7a7eaa5e3c77d56136f170000000002d60a1a02c883a5c55daba20000000002b5e3f5bdce511f168288ad000000000297255069e2359819b33f67000000000279beac87017eac63366c5d00000000025da13522f79146efa7226e000000000242beb6c81f655ba73294630000000002290998b6fa62a3def1846c00000000021074d6678ed85cbd7857400000000001f8f3f94f9ffc8d6ee7dca10000000001e27b12eaef5ab51ad3c1030000000001ccfeb702d4d69938b656ce0000000001b873f632960b51b1b58f2f0000000001a4d058a600c6271d3423c300000000019209d90fe5d67f230bb49800000000018016dfd62a4acb85d02ca800000000016eee3e713cad104396314e00000000015e872afcd2c0d02498026100000000014ed93bf7e9e73c9aeb602b00000000013fdc64321974623ca4b16f00000000013188eee45a2ffad1345a9b000000000123d77bf379bc44d9e4c7a4000000000116c0fc5a82fbbf817ea45700000000010a3eaebb7688c68a0ef8250000000000fe4a1c14bf3e33351926ab0000000000f2dd1499df62ba45a630ae0000000000e7f1acade29f4de5f96e5c0000000000dd8239fe302f9988d6d0450000000000d38950bc67172a38f98a350000000000ca01c0f5fc3a888aaf8e8d0000000000c0e694085f7473881b7e890000000000b8330a3079b9b3c1cc9a390000000000afe29834628af516baf51c0000000000a7f0e52636e9d42d20ff730000000000a059c83f073c34558019c50000000000991946d0dc8e5c6b2d5cd30000000000922b924edff6796531365f00000000008b8d066ab903e317ef21cd0000000000853a274641a4a4abc74faa00000000007f2f9fb8b74715effc66c10000000000796a3fa699bbea44ea6b01000000000073e6fa6b70fbdab638ba3c00000000006ea2e554bb00443c4f92050000000000699b362d4acef7ab9b7629000000000064cd41d8694145ccfc2a0e000000000060367afc0f5ee76ca2a3fd00000000005bd470b998f5b0c1f089f2000000000057a4cd7454d3c7a43ee85d000000000053a555a55e4ecf5e37c01600000000004fd3e6bc31f702e1b9824e00000000004c2e760b75195a5ed8aa4d000000000048b30fc16d6ac3ea11de470000000000455fd5ebab8426fb4c6ec600000000004232ff85701a0e3a5ede3600000000003f2ad79058bb685c7738c200000000003c45bc36e5bb3f32a97b21000000000039821df86f655df04055c0000000000036de7ede2513f6835a2a960000000000345971b8b4dbe7f9493ba6000000000031f199663ea0bf15f8b2b300000000002fa5a820392be9774ccc3800000000002d745ed0f3aa89c255212000000000002b5c8c7061714a24f4d7220000000000295d0d67e160907ceee95300000000002774cafcb577313e839905000000000025a2bac0e255e272f37caa000000000023e5de0a3166f36445c49b0000000000223d416f1350a5b743a4e8000000000020a7fc49230c9cd0a225e300000000001f25303d0cb58aad6786ff00000000001db408c79d980f7dd6699700000000001c53bacfc5930d3b1c7eec00000000001b03843d541bb39debfbf2000000000019c2ab943d85cf0499936b000000000018907f94374941a6ef66490000000000176c56dc7c1ad7ce7d21cc000000000016558f938a9b2f63c30dc90000000000154b8f12b3506fe3cf72200000000000144dc1954c63c63fbb9be50000000000135b99eb6365c6059f913e00000000001274912fc6fbf390887ce400000000001198268143ff3abe7df649000000000010c5debef3101f9a237df000000000000ffd44477529317231c86800000000000f3de6baff15f974cdc38000000000000e875ac01519431e421f7c00000000000dd939cad94e7b92877ee300000000000d3321e6d099ed2687677500000000000c94b5830321fd7a9dd60400000000000bfd9b405e7946b70e8f5a00000000000b6d7dc240af6ca3569f1000000000000ae40b81149403a642d81f00000000000a60f69ee86e88164cd5e7000000000009e3f4bde96d8b6dc0682d0000000000096cbed8aef256716daecb000000000008fb111c41c8e011f8be7f0000000000088eaac3cc2c2f33285564000000000008274df5e04efb842c8e48000000000007c4bfa343df3e8d991aad00000000000766c7672fc1c3d10eade10000000000070d2f68f3f1b49e9ddc46000000000006b7c43ef0267d9c1daab10000000000066654d2d282b7b34aed7c00000000000618b2470e366acdce333b000000000005ceafdd7c91dcea6a64150000000000058822df1ba045c9a2f5b200000000000544e284dde845e286ce9100000000000504c7e17f7db3c609c675000000000004c7adcc550b86fcf1f73c0000000000048d70cd09feea5763995700000000000455ef08436d4f525f4c7400000000000421082d1dc718e1574290000000000003ee9d637bcfba7e7cb501000000000003be913b1dc23767b62c4a00000000000390c79b77e774c5b242140000000000036525b44048fa321dc2960000000000033b91eeab813c4b8d868600000000000313f3df510786d4b74aad000000000002ee3438afa4bf9b6e8e22000000000002ca3cbe4b13af151ca01b000000000002a7f8385c17df28a452e40000000000028752680ca4a9819330ca0000000000026837fc39f041bd1796660000000000024a9686b696b4ace192f10000000000022e5c72072d5c3cedf4830000000000021378f793e99bed331067000000000001f9dc164a350c9fd5ae6e000000000001e17689a9463343cfe570000000000001ca39c135076c7c00d2b8000000000001b417d84acdbbb7d32b470000000000019f038e538f5cc5e060370000000000018af03f4f7d71145fabd800000000000177d1dcb70e5228b4b3c5000000000001659ce6adb560ec2c2eb900000000000154466582abafa32537b300000000000143c3e37c585cd827a24f000000000001340b66eb0aa0ab84082c00000000000125136c7fdf8055f6069f00000000000116d2e1e4cd34447a4a3100000000000109412092f3029f719acd000000000000fc55e8e46998a6a647c1000000000000f0095d5ef1a8f98cd226000000000000e453fe34f94a8c8367a5000000000000d92ea4fa8f93cbc83a2e000000000000ce92808bf64822233640000000000000c47911239deac052fbc3000000000000badc249d6ebca19f34bf000000000000b1b5d2e55b598b547e3b000000000000a9007a8f4de26ab2f2ef000000000000a0b6bd9698b252d8d23900000000000098d37e432608afcbf3980000000000009151dc32b82f603c3fdd0000000000008a2d31849c6afefd234c00000000000083611026475585d275180000000000007ce93f3f608998139af800000000000076c1b8bbd631ac83776c00000000000070e6a6f29ef437ce044b0000000000006b546267e1e02a92279000000000000066076fa948a13a9ae2db00000000000060fc7d43500a597047960000000000005c3061ce768302244fb000000000000057a01a133664952ec26b0000000000005348c743c4c6eae4c8340000000000004f27ad4a9a90063658360000000000004b3a312cd717d2f9b3eb000000000000477dd77f97f23184f56700000000000043f042ef6a0f10237c77000000000000408f32d903a4aa21d9a70000000000003d5881f27e29958ba0fc0000000000003a4a250452003a6ec872000000000000376229b15c8ce3c6a26e000000000000349eb54d42f60becffe200000000000031fe03c08a3c8bbdad810000000000002f7e6679c61ba60651070000000000002d1e436b45f45d210b410000000000002adc1414af15ab43220f00000000000028b66497f8f9d524760500000000000026abd2d94779b57ba50f00000000000024bb0da923bd39c6441000000000000022e2d3f89b80e2e288f00000000000002121f416d299a6ac587c0000000000001f774af798e57c24fc6f0000000000001de1c3829abe14d7123e0000000000001c6055eac7c7db9678210000000000001af2070d8f7dcf9bd7fd0000000000001995e7d998297fad3345000000000000184b14bc9824eae31a3b0000000000001710b517fe2665d8b68500000000000015e5fabc1835273c503e00000000000014ca21696d63ec2a170400000000000013bc6e580104f976da3c00000000000012bc2fc43a2e14b84d4500000000000011c8bc812cb6db4ce51100000000000010e1739004ab27942fff0000000000001005bbbc57430baa5ab50000000000000f35033d1ff3f340de320000000000000e6ebf5a320fee52e38e0000000000000db26c15eaa33286f3e60000000000000cff8bdaefeff5ed35e00000000000000c55a72dcee29334fa570000000000000bb44c62485b3e16d2f30000000000000b1b0f5422e86070e70f0000000000000a89892356e786536e8000000000000009ff57f36d896d7fbd12000000000000097c1eadec6be33a4a2b00000000000008ff84c7a9d019d3a69800000000000008893608e688fbaf54720000000000000818e2580ce2630e843200000000000007ae3d86f4b8ee93be300000000000000748ff228ef4af7686b800000000000006e8e244db7494c71a64000000000000068da5690e4b929104b400000000000006370a41c9f3a18804b900000000000005e4d59155c98d168ed70000000000000596cf03b8d18076c35a000000000000054cc10aa251c28b41b4000000000000050678bb0a6a125730f300000000000004c3c5ac763ce7102175000000000000048479d9cbc6da98cbe600000000000004486983a2d319979dad000000000000040f6b1400f28674468e00000000000003d957036f93d4edd09a00000000000003a607bf5bc3237f115700000000000003755991b03846a20c2b00000000000003472a899ab621fca19f000000000000031b5a656ec815367ddb00000000000002f1ca7d9839eb16ba6400000000000002ca5db0909d1d5526d400000000000002a4f84fcb731ed03d840000000000000281800d8d781742599a000000000000025fdbeba3c4ebbea99c000000000000023ff42af051f5c889bb0000000000000221b23bc196cc54f35a000000000000020500aeebc630c3ac2200000000000001e9cb279a50aa3b844100000000000001cffe4dd10c704d389600000000000001b787c19486067f557200000000000001a0560eb1a38be94e89000000000000018a58a11ce38905194200000000000001757fb9e21a40084ff00000000000000161bc649da9fa9bd393000000000000014f006d78c19af1bd40000000000000013d3e57a24176b97570000000000000012c69543e6ac0d02905000000000000011c7539c78e5cca82f8000000000000010d567bda6a7aafac9f00000000000000ff022368f34127870e00000000000000f16dc74eb455bbabb200000000000000e48f854202bd77e0b200000000000000d85dfb1d9fcf8f8b1c00000000000000ccd0407e74c74550d600000000000000c1dde0b1701ae8ffe700000000000000b77ed4ed9214397b7500000000000000adab7ed690aeed47fc00000000000000a45ca3447ceda227c6000000000000009b8b654d27d6a8121d000000000000009331418c0594a4f6c4000000000000008b4809a59b305540810000000000000083c9e0038202e79884000000000000007cb133c654676331930000000000000075f8bcead47681e6f9000000000000006f9b789fe0d7b6aabb000000000000006994a5cac7c6ea60870000000000000063dfc1b7c6e9a3360a000000000000005e7884f481a0d064c300000000000000595ae05271977278e8000000000000005482fa0f4f8883d75d000000000000004fed2b21a834abcbec000000000000004b95fca7cb07aed4eb00000000000000477a25777224c0668700000000000000439687cc7c8580f671000000000000003fe82f15418fc8f316000000000000003c6c4ddafe0598d2180000000000000039203bc505ad32955100000000000000360173b55d3357aec400000000000000330d91fd8843c66e0700000000000000304252aa4fb2a1e6e6000000000000002d9d8fe56943a9a0af000000000000002b1d406be24964c0740000000000000028bf76185173d838d70000000000000026825c7fcbb422beb500000000000000246437a0b8d3192e0000000000000000226362a29bd5c00c6700000000000000207e4ea601cb2c34fe000000000000001eb381a3c1187413bb000000000000001d01955acfc822bbad000000000000001b67364beee3e5ba360000000000000019e322c28365fc0c8900000000000000187429e9ece2877c180000000000000017192aeec2c8f6bfe90000000000000015d1142b58ca3751d800000000000000149ae25f020962fdcd0000000000000013759fef828a679cc5000000000000001260643433e21a60e500000000000000115a52ca5a1faa59300000000000000010629af23a0a3776bd000000000000000f7876f479eda918ef000000000000000e9b2b8f690091a727000000000000000dca076bc1bd77e4a7000000000000000d0462988d1c3e7191000000000000000c499e0dc51be4e19d000000000000000b992335657920af4c000000000000000af2637a92277c1475000000000000000a54d7de8a7c9f719a0000000000000009c0009318ee8432ce000000000000000933649a3d9feb62850000000000000008ae916acb206b1f810000000000000008311a99ba325d7e8e0000000000000007ba9987f2cce245c500000000000000074aad14551f36a9c00000000000000006e0f951c6f943141000000000000000067d274115bd8c048200000000000000061ee48e76d9c622ba0000000000000005c5e3527bc30372f5000000000000000571d9d64885eef8f4000000000000000522825ae64737364c0000000000000004d79ae3855e043e63000000000000000490e5028c56158e8500000000000000044e25a94bae191c0000000000000000040f24fa372e0445590000000000000003d3ae1d8070a74dd600000000000000039b8f17f6b06ae31700000000000000036698a40ade45f62f0000000000000003349e0cdef5f01ed5000000000000000305750b42afa926c00000000000000002d8f5a4871c50b8dd0000000000000002aefa0b0e1ae8f5fb0000000000000002875e80818b78e217000000000000000262013999b98648b600000000000000023ec24360fd8de36a00000000000000021d8369de5d4f8b910000000000000001fe2820170fb4f38d0000000000000001e0956952c250537e0000000000000001c4b1c394399abf7d0000000000000001aa6513340dc0eb5b000000000000000191988f90a58f04c600000000000000017a36b0c2e75588eb0000000000000001642b1e4c2200959e00000000000000014f629eae330b0ff900000000000000013bcb07e3a82c8bab0000000000000001295330aa48ce5360000000000000000117eae296e28b365b00000000000000010782cce60a1d3aad0000000000000000f80c7801ab3d46240000000000000000e97a39b03f8e6ed80000000000000000dbbf29e66bf1ef7a0000000000000000cecf1830e74706280000000000000000c29e81b0373679700000000000000000b722879d17a763360000000000000000ac50e64fd172496e0000000000000000a21fecc22fcfdb54000000000000000098867486fdbfead200000000000000008f7bda2f812286e9000000000000000086f7f61a7035a46100000000000000007ef315a58a9fb02200000000000000007765f4bdd6a9e3d400000000000000007049b7c84e6623ad00000000000000006997e5df734173650000000000000000634a636027028a3100000000000000005d5b6cc2aa16c506000000000000000057c591baa3790fb500000000000000005283b09b7031232500000000000000004d90f1fc17849ac8000000000000000048e8c49875bb713b00000000000000004486d96b6804a9a7000000000000000040671fffd636d05b00000000000000003c85c2f4c80ccc52000000000000000038df24b2a54e59e70000000000000000356fdc4e28573d4200000000000000003234b2975db9a5c700000000000000002f2a9f5189d6719300000000000000002c4ec69283f31b9a0000000000000000299e7646a95b54620000000000000000271723d82702e108000000000000000024b669f6ff0e9b350000000000000000227a0680b25001c40000000000000000205fd8852fb5af7000000000000000001e65de6816a92c8b00000000000000001c8a341c253e7dcd00000000000000001acb1177ffe67f1400000000000000001926c8a25d5774360000000000000000179bc494e140b9950000000000000000162887b3ddabbeb7000000000000000014cbaa7a5f30b35900000000000000001383da38e4ce6d160000000000000000124fd7e63e1e635c0000000000000000112e770115dfc85d0000000000000000101e9c81b7688b6200000000000000000f1f3ddab6b48ba600000000000000000e2f60081b1df6d200000000000000000d4e16abd309a67d00000000000000000c7a83371fefdc1d00000000000000000bb3d41fdcd668ab00000000000000000af944215c1040f700000000000000000a4a1987d7960a14000000000000000009a5a5863c90fff80000000000000000090b4395644e41af0000000000000000087a58dc8d7bf545000000000000000007f253a23cb8fb3700000000000000000772aac560417131000000000000000006fadd3df0af5e940000000000000000068a71a4f25d10bc00000000000000000620f5c3228c5465000000000000000005bdfe263a9a149a0000000000000000056125bc24060de70000000000000000050a0d740d59e9b5000000000000000004b85be4c8f3ff940000000000000000046bbcf86abb647c00000000000000000423e19c9aacf2bc000000000000000003e07f77958ab588000000000000000003a150a15d6656bd00000000000000000366136116e8cf860000000000000000032e89ee1fcce3fe000000000000000002fa7a34de7f341b000000000000000002c9ad9ee1198a570000000000000000029bf0de4e40f3740000000000000000027113bc470497e100000000000000000248e8ea3e6416140000000000000000022345d5edbba0de00000000000000000200027fec819728000000000000000001def95499f60b90000000000000000001c0070760a26b03000000000000000001a30a70090b47b400000000000000000187e46a24953be40000000000000000016e77b64c2aee9d00000000000000000156a8dd3c8db408000000000000000001405e14917b63f70000000000000000012b7f252a45dc5f00000000000000000117f552fe2b997700000000000000000105ab466b8b90e3000000000000000000f48cf6ccf862fa000000000000000000e487965f9ec5b6000000000000000000d5897f4a4b3d70000000000000000000c78221d0bb1731000000000000000000ba61f386733de1000000000000000000ae1a5f8cde23f3000000000000000000a29db7b38593ac00000000000000000097df268629ec080000000000000000008dd2a222d323b7000000000000000000846cdfe3896e2d0000000000000000007ba348b8d6613e000000000000000000736bee4092a69e0000000000000000006bbd8078e60014000000000000000000648f441ac907a30000000000000000005dd9097e742a7600000000000000000057932414cbc19a00000000000000000051b6625a882d690000000000000000004c3c064fdcd5bb000000000000000000471dbe5b80343100000000000000000042559ea38689ec0000000000000000003dde1ac4e4129f00000000000000000039b1fff3b2409f00000000000000000035cc6f6ed9a0ea0000000000000000003228d950de1a050000000000000000002ec2f7aa1759280000000000000000002b96c9edb53f1900000000000000000028a0909f5cd49800000000000000000025dcc94a5ea7e700000000000000000023482ab1b9322d00000000000000000020dfa1418548920000000000000000001ea04bb24963410000000000000000001c8777e67153c00000000000000000001a929ff3943bf800000000000000000018bf675f6744f7000000000000000000170b98831e46b00000000000000000001575221cb8339b00000000000000000013fa1501fa740d0000000000000000001298a1fc3c3948000000000000000000114f17c1b02e14000000000000000000101be112f35c960000000000000000000efd82f26a71570000000000000000000df29afbd9f60e0000000000000000000cf9ddd28cfa8d0000000000000000000c1215ac2107550000000000000000000b3a20ef033ec50000000000000000000a70f0ea63115300000000000000000009b5889f52508f0000000000000000000906fba085520200000000000000000008646d010a1b6f00000000000000000007cd0e571c49d400000000000000000007401ecbfdbd6300000000000000000006bcea3db036a00000000000000000000642c86bff69f500000000000000000005d11c356f6b53000000000000000000056752ddfc97e70000000000000000000504e363fd1eca00000000000000000004a94ddd83ba5700000000000000000004541ae2536f6d0000000000000000000404dafd2efa2e00000000000000000003bb262854d36d00000000000000000003769b5055dc310000000000000000000336dfe0dcf6c800000000000000000002fb9f56f0115e00000000000000000002c48adc097f37000000000000000000029158e5e6f9040000000000000000000261c4de371fca00000000000000000002358ece51b0af000000000000000000020c7b11f1206000000000000000000001e6520d6176c100000000000000000001c2dfe9ebf38e00000000000000000001a1f45536aa230000000000000000000183624631be0c0000000000000000000166ffc4880efd000000000000000000014ca5b50294fe00000000000000000001342fa80d1968000000000000000000011d7baca3c1a900000000000000000001086a250d9fd000000000000000000000f4dd9f8523e300000000000000000000e2bab064772f00000000000000000000d1e7cfd3090900000000000000000000c24d38b7815100000000000000000000b3d4caca1bc800000000000000000000a669edb53a4a0000000000000000000099f976fff202000000000000000000008e7190d8114a0000000000000000000083c1a359c63d0000000000000000000079da3e8e4df80000000000000000000070ad06a4328b00000000000000000000682ca0bc6d4e00000000000000000000604ca1b434ad0000000000000000000059017d666ba100000000000000000000524077b3fc51000000000000000000004bff95eaa26f00000000000000000000463591c2a4d80000000000000000000040d9cca60ba7000000000000000000003be44463c06300000000000000000000374d881a5bf900000000000000000000330eae68ede3000000000000000000002f214bc836f8000000000000000000002b7f6a07ef800000000000000000000028237fe81b9f00000000000000000000250869b7ec62000000000000000000002229620648ea000000000000000000001f81fb3d0557000000000000000000001d0e1944f0dd000000000000000000001ac9ebfc7df60000000000000000000018b1e9b055af0000000000000000000016c2ca50cf6f0000000000000000000014f982a3a0d9000000000000000000001353401f58570000000000000000000011cd64be4d79000000000000000000001065836a33bf000000000000000000000f195c5ba10a000000000000000000000de6da02b061000000000000000000000ccc0de0d1d7000000000000000000000bc72dde1287000000000000000000000ad6918d4f360000000000000000000009f8afdf968b00000000000000000000092c1cc5084700000000000000000000086f8731bafb0000000000000000000007c1b70f18670000000000000000000007218b87775900000000000000000000068df93d67fa00000000000000000000060608d46688000000000000000000000588d56507bc0000000000000000000005158b3a7a370000000000000000000004ab667b7e25000000000000000000000449b215a2c30000000000000000000003efc6940d9700000000000000000000039d0932228c000000000000000000000350eada25fd00000000000000000000030ae759e1d20000000000000000000002ca8483c90200000000000000000000028f51810047000000000000000000000258e61069ed000000000000000000000226e1f1ef550000000000000000000001f8ec3f8ebd0000000000000000000001ceb2ee5c2b0000000000000000000001a7ea3e0a6c0000000000000000000001844c4cac3d0000000000000000000001639899b28900000000000000000000014593a9bba300000000000000000000012a069a7ddc000000000000000000000110bed45a950000000000000000000000f98dace2810000000000000000000000e4482446ae0000000000000000000000d0c6947c770000000000000000000000bee478cd230000000000000000000000ae8027f50500000000000000000000009f7aa45858000000000000000000000091b75f97600000000000000000000000851c1235170000000000000000000000799087559b00000000000000000000006efe7ab58a000000000000000000000065516b852600000000000000000000005c767fbf3e0000000000000000000000545c5d207700000000000000000000004cf3111d5d0000000000000000000000462bef1f0000000000000000000000003ff97c5eaa00000000000000000000003a4f52bb3b000000000000000000000035220fe14f000000000000000000000030673c118600000000000000000000002c153c1eb3000000000000000000000028233b993f00000000000000000000002489212c5f0000000000000000000000213f7bc1da00000000000000000000001e3f78ddfd00000000000000000000001b82d44d0b00000000000000000000001903d0366a000000000000000000000016bd26f96b000000000000000000000014aa04abf2000000000000000000000012c5fae2210000000000000000000000110cfb5c2f00000000000000000000000f7b4d709100000000000000000000000e0d89bf0000000000000000000000000cc091024400000000000000000000000b9188982500000000000000000000000a7dd290c6000000000000000000000009830ae6710000000000000000000000089f009a40000000000000000000000007cfb383e9000000000000000000000007134e55ea0000000000000000000000066824e6b7000000000000000000000005ccaf02990000000000000000000000053f87176d000000000000000000000004bf65b4650000000000000000000000044b208bc8000000000000000000000003e1a687b800000000000000000000000381ff0e770000000000000000000000032b469d07000000000000000000000002dcae404700000000000000000000000295789fd800000000000000000000000254f9a5f00000000000000000000000021a93eaac000000000000000000000001e5b87e37000000000000000000000001b5e4ab880000000000000000000000018aa1dca90000000000000000000000016383a6700000000000000000000000014027c4c8000000000000000000000001203464be000000000000000000000001035830c8000000000000000000000000e948d467000000000000000000000000d1c313a4000000000000000000000000bc897e38000000000000000000000000a9649214000000000000000000000000982197410000000000000000000000008892c8500000000000000000000000007a8e54530000000000000000000000006dee8a780000000000000000000000006290fb390000000000000000000000005856a81f0000000000000000000000004f233f7c00000000000000000000000046dd4cd80000000000000000000000003f6d8e4300000000000000000000000038bf23e900000000000000000000000032bef9f40000000000000000000000002d5bf8ac00000000000000000000000028867fe300000000000000000000000024309562000000000000000000000000204d71800000000000000000000000001cd1aafc00000000000000000000000019b2d14d00000000000000000000000016e79770000000000000000000000000146779cd000000000000000000000000122ae655000000000000000000000000102aee360000000000000000000000000e616ae30000000000000000000000000cc8b8e60000000000000000000000000b5bdb4c0000000000000000000000000a163e3300000000000000000000000008f3d77800000000000000000000000007f0f152000000000000000000000000070a4800000000000000000000000000063cda9b0000000000000000000000000586071800000000000000000000000004e360410000000000000000000000000452c72f00000000000000000000000003d246e700000000000000000000000003602b3d00000000000000000000000002fae09500000000000000000000000002a1094d000000000000000000000000025160f9000000000000000000000000020acfb200000000000000000000000001cc513d0000000000000000000000000195062c00000000000000000000000001641de50000000000000000000000000138e68f0000000000000000000000000112b96700000000000000000000000000f108fc00000000000000000000000000d3504a00000000000000000000000000b91f4400000000000000000000000000a20bd7000000000000000000000000008dbd83000000000000000000000000007bdff8000000000000000000000000006c2d5c000000000000000000000000005e62d90000000000000000000000000052498f0000000000000000000000000047ac75000000000000000000000000003e60a000000000000000000000000000363c29000000000000000000000000002f1d770000000000000000000000000028e38900000000000000000000000000237440000000000000000000000000001eb58e000000000000000000000000001a933e0000000000000000000000000016f8db0000000000000000000000000013d6bc00000000000000000000000000111ce1000000000000000000000000000ebf43000000000000000000000000000cb14c000000000000000000000000000ae9d400000000000000000000000000095f0a000000000000000000000000000809e70000000000000000000000000006e2cc0000000000000000000000000005e46b000000000000000000000000000508cb00000000000000000000000000044bf50000000000000000000000000003a94700000000000000000000000000031dc20000000000000000000000000002a5d500000000000000000000000000023f490000000000000000000000000001e75200000000000000000000000000019c5600000000000000000000000000015c2e000000000000000000000000000125a70000000000000000000000000000f71d0000000000000000000000000000cfb60000000000000000000000000000ae27000000000000000000000000000091da000000000000000000000000000079d10000000000000000000000000000659f000000000000000000000000000054850000000000000000000000000000463900000000000000000000000000003a23000000000000000000000000000030160000000000000000000000000000279f0000000000000000000000000000209d00000000000000000000000000001aba000000000000000000000000000015e4000000000000000000000000000011d500000000000000000000000000000e8600000000000000000000000000000bc200000000000000000000000000000984000000000000000000000000000007a600000000000000000000000000000627000000000000000000000000000004e7000000000000000000000000000003ea0000000000000000000000000000031800000000000000000000000000000273000000000000000000000000000001ea0000000000000000000000000000018100000000000000000000000000000129000000000000000000000000000000e7000000000000000000000000000000b000000000000000000000000000000087000000000000000000000000000000650000000000000000000000000000004d000000000000000000000000000000380000000000000000000000000000002a0000000000000000000000000000001e000000000000000000000000000000160000000000000000000000000000000f0000000000000000000000000000000b000000000000000000000000000000070000000000000000000000000000000500000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000001 n

def qValue (n : ℕ) : ℕ := digit 128 0x1237c2d5238acb245b9b00000000000011c6831f07cb4a8b8c8b3e00000000001157f8e6e1bac72ed1636e000000000010ec13d563a08920ace35800000000001082c3f459f4e0ed58ebbc0000000000101bf9ac72fa491496966200000000000fb7a5c313242d4cd3844000000000000f55b95836029c878ee66e00000000000ef625e45b6bc1bea95ca000000000000e98dd36809d8dc6daa32c00000000000e3dd1722513820c3e896800000000000de4f50d5ace096f83c18600000000000d8e3acee1ca417d136c0000000000000d3995cc4e6a833739d80000000000000ce6f9683a915fdaa7823c00000000000c96595081322367ed96d200000000000c47a97c841b449d1fb45e00000000000bfade2b7bc0789764ece000000000000bafebe2d0cb679197098400000000000b66c76c7f3b40680a180000000000000b1f65d582dca1de6cf01800000000000ad9bc6c4ce4831e5d68ca00000000000a95c0bf4279f0c599394000000000000a53689b43fb994b5e599200000000000a12aa0a3ccf428704f0a5000000000009d37b51bb8a5af4ff200000000000000995d2f19243ec22956a4e00000000000959a7a27ee1406bf36dc60000000000091ef054db2f952f7d49fa000000000008e5a42f549e33ea147514000000000008adba8dab6d4858aec800000000000008772aff7926bff5dc520000000000000841ed46fe377018977ec00000000000080df957f67fab9a9b5800000000000007db475674b357766758c0000000000007a9cf95c4626f611ea024000000000007798a975283c7ff1e30000000000000074a71099c5cb427ff25760000000000071c7bc724a105def699e8000000000006efa3d56ea7b22ab67e4c000000000006c3e263ff912906594f1a0000000000069930cb653d3858f970000000000000066f888c42ef1236075fc000000000000646e34e637ecbcd5ce61a0000000000061f3adfd0f8638343999c000000000005f88933f18911a0079800000000000005d2c862a99c581250a372000000000005adf2a7830af2f9a17f000000000000058a0260d93e75102d0f8800000000000566f20f0a2d00c0cc9e4a00000000000544bc53ac1130d81b5000000000000005235bf0c7c2e2470f83f800000000000502cbc817962b8422fb20000000000004e306da4aa665d5ab25f9000000000004c408464c73c12c51271c000000000004a5cb4890ba6c582cb3a6000000000004884b3a636ae96409e04c0000000000046b83913cabb0b832a9be0000000000044f6fde18cccd77928840000000000004340bccd416a26c2728000000000000041953238a5d88c14ecd7a000000000003ff41c1fa4478e0f0af80000000000003e5d3a0ec196a1f801200000000000003cd04d19c368f70f0cb00000000000003b4d17d28d40e49a5c7000000000000039d35e403364124e641be000000000003862e5d642508e49820480000000000036fb756c3991f7e36815400000000000359cd53538ccb40f00ac6000000000003446ceb7dddbc664f10000000000000032f92cc652e46b2c2d1440000000000031b3bb768b48ebe965ac0000000000003076481aae6a607d209da000000000002f40a139af2f249e3b08e000000000002e1296880f49bd88f8cc0000000000002cebf8e0cd41bd5d6934e000000000002bcc9a3e7c45e2ca59a84000000000002ab44db484d4453412bcc0000000000029a2e7688d4aced85e8000000000000028983c8c097799586ff2c0000000000027942355f045f6702b00000000000000269672fc96aa05c703a0000000000000259f03afaef1b373ab8000000000000024adae926ba6d9d820cce0000000000023c24db5c5330433075000000000000022dcbc12e179f756e401e0000000000021fcd5859ca4b433a422a00000000000212276c7325b1b8c7468800000000000204d7d6906aeb4f489800000000000001f7dc7cf8dfd5dc20bd54000000000001eb3352d5316ce5727800000000000001deda57e1af3f68009e26000000000001d2cf98225532d6807458000000000001c7112b989901617b3d00000000000001bb9d35faf11e80c306c0000000000001b071e66e0ae84f26c206000000000001a58d773fa64682e960000000000000019aee2da30d10c0cdfb400000000000019092596f1ccdbe94d700000000000001867854ddd99318f34b5e0000000000017c9e844d8102fed16120000000000001730356031498e9a9d44800000000000169a541ee52a97db34a920000000000016082c96f15ab719ce09a000000000001579a771c11900e6241a40000000000014eeade8ae7216877d80000000000000146729c19858af92ae8f20000000000013e3054b8d25ec24df8000000000000013622b5b890959b9e8c000000000000012e4874947f34c4dc21f400000000000126a04ec2a86d619926590000000000011f290982da3410eb676e00000000000117e171af417776afb91a00000000000110c85b8e21444dfbea4800000000000109dca2a49f4c712e735c000000000001031d298a9f6c3e853800000000000000fc88d9bfa7eee7c7d140000000000000f61ea380c8768502b99e000000000000efdd7d9f7d903fa4afa0000000000000e9c465598b1fa3a8def4000000000000e3d25e31c7ee0c91ad58000000000000de0671c9d4cc4d491b2a000000000000d85fafbcb9d5234a107a000000000000d2dd2d7a647eb3977700000000000000cd7e062401484bd89a1e000000000000c8415a692beff1e64122000000000000c3265065f138e51b5600000000000000be2c13819d6927209800000000000000b951d44e52c073cec000000000000000b496c8696346b6334040000000000000affa2a5c696b137f7ab6000000000000ab7b397f1b071987ef5a000000000000a71939d9d27372a3001e000000000000a2d37408c974c36778c00000000000009ea9352001e00d8fd0180000000000009a99ce8fd7ee136b282e00000000000096a4960a3a4ccf82f40000000000000092c8e568841529bb92080000000000008f061a91f4e19ba650e90000000000008b5b9762c3587f39e96c00000000000087c8c193c69252bad960000000000000844d02a2b2d947db1ce200000000000080e7c7bae65408c5816e0000000000007d98819ec241c0b0e0b80000000000007a5ea4918d811c721bc00000000000007739a841dd2f2fa3a200000000000000742907b4803df8f32c4a000000000000712c412feaf499d4a83a0000000000006e42d6281f5d4823a6000000000000006b6c4b2b0fb68f7fbe0000000000000068a827cd780e9a6d443800000000000065f5f6982c3ffcf9b800000000000000635544f5d797dffa074000000000000060c5a3212b7d6b1a10f60000000000005e46a4137a81f0f9b6440000000000005bd7dd73bd50af72f3da0000000000005978e785ff03e530e43e00000000000057295d1b2e7398aec1b800000000000054e8db815220b752a0d600000000000052b702741c6d241b85740000000000005093740ddddeef9d95a60000000000004e7dd4b8d33a4a6989be0000000000004c75cb20cd4ac61eb8000000000000004a7b002530413348d34c000000000000488d1ecb4897de41180000000000000046abd430f37b125fcc5600000000000044d6cf7f98bfab886600000000000000430dc1df747d1dcce00000000000000041505e6b2e6bb0804dbc0000000000003f9e5a23bd32bfea6e000000000000003df76be493ddb20d4a400000000000003c5b4c5817b8deb19e100000000000003ac9b5ec5ce203395b06000000000000394264c827e1fa8f07a000000000000037c516c032af5034080000000000000036518b4cb382eca3bc0000000000000034e7837f23f18be36f7c0000000000003386c1f846c5e495fd16000000000000322f0ade6b2067b127a800000000000030e023d3eb6a51c6f4d40000000000002f99d3ede6b25e4e89060000000000002e5be3ab3311d49a60c00000000000002d261ceb87c0dfda4cae0000000000002bf84ae6dd89276908000000000000002ad23a25044d7394dd2000000000000029b3b8756c64d79915e8000000000000289c94e7228f53879eee000000000000278c9fc0fd5131077cb20000000000002683aa79fa89867ca040000000000000258187b1cc1f457c95f400000000000024860b2992a70bb8a112000000000000239109bcc4ea9b17780000000000000022a2595a43415ed2218000000000000021b9d0fd95afc022690b00000000000020d748a853c947aacec40000000000001ffa995bb557999b1a000000000000001f239d124ace498ff6fa0000000000001e522eb9dc99526b50000000000000001d862a2d7059a67321960000000000001cbf6c2f7328d487d7180000000000001bfdd26408022a47b8000000000000001b413b4b7975012faf400000000000001a89863ccdc90da3003600000000000019d693607cc29435b400000000000000192843ab4639547be044000000000000187e78d928b9c82bc10000000000000017d91568776d0b7940180000000000001737fc950e88593746c0000000000000169b1253a589817be65a00000000000016023b4d3e8a261353ac000000000000156d5cdab1f7ce214c8a00000000000014dc5d00560310b43840000000000000144f2269c11c2e80ccfa00000000000013c59465a6d76ecde478000000000000133f9ae1ce97795f430000000000000012bd1e67235fb899aefa000000000000123e0815dc34859ea53e00000000000011c241a1bc72822170000000000000001149b54e6b8a12d9ba7600000000000010d44debe38f63507e4c0000000000001061f6d2f612be8c00590000000000000ff29be1e6b85966f8000000000000000f8629791b09e4e0422a0000000000000f1c8c77deff6678b4ee0000000000000eb5b2393dbfec44464a0000000000000e518890ee1db388cc2a0000000000000deffdc85254498154fc0000000000000d91009b8a920f9240000000000000000d34803699d958ea70a00000000000000cda6c329cc814f020180000000000000c82b49311d7a94f20400000000000000c2d49c332a93a30c8460000000000000bda1c935df52c9fde020000000000000b891e3691b72fb414c20000000000000b3a403ff532872048000000000000000aed74a0726cb2894e1a0000000000000aa2ada45ebee1ecd9be0000000000000a59ddf13220eabfbb480000000000000a12f8834cd2a888800000000000000009cdf0abcb0adfd5f420000000000000098aba0e6654d610aa000000000000000949489f6447e0e65458000000000000090990a19246361fdc0000000000000008cb86a44df23b417800000000000000088f1f819a0b8054a3000000000000000854505c3f6673d5fa2a000000000000081b0e9df9b3b1bf4c0000000000000007e34ff5afcd99d9e02800000000000007ad0a55b7449b0c8768000000000000077833f222e4551d25920000000000000744c33f1bed5d0d78e00000000000000712aeef45c112ebec0000000000000006e1edf22bbe8da9792200000000000006b27772b9112ed487c0000000000000068442d5ba32f608e29c000000000000065747b867e6259ab388000000000000062b7deefb6b3bedef5e0000000000000600dd834bb9b00d086a00000000000005d75eb373833fac280000000000000005aef9f07fcaf529a0000000000000000587a7dd26da5e403dc00000000000000561614c8760b36558a0000000000000053c1f40ef88f06371380000000000000517daeaabd5199b40da00000000000004f48da6dd8e19ec7bc400000000000004d230fe5898cfb074b600000000000004b0bea4888204541800000000000000049030765c9425935bb2000000000000047080793acaad1608000000000000000451a8d9f9783414f04c0000000000000433a3ebdf753871ab4000000000000004166c27aaae9b2629fa00000000000003f9fc2a9cebddfd0f4000000000000003de4eb58ea61bed70f500000000000003c35eac07c9a7fdb5e800000000000003a927135e3d2b0a302c000000000000038fa311da09fd1dd4080000000000000376cdeddf0256dbb400000000000000035ea30d1bc2d3918e0000000000000003471df3bded90f0a01400000000000003303a43ab7e09a65e220000000000000319f3bbc11594e761400000000000000304463715213a8dfc6400000000000002ef2dac3fba4d27c9a000000000000002daa62ca723f9f020e400000000000002c6abe3d0c8b6733e0000000000000002b33b16b69b27cc080e00000000000002a0502320bed0d3a200000000000000028de77f035d7f79ce40000000000000027bfdb7e08f191cd000000000000000026a8f722e3a0ac7a18800000000000002599968bfd34121e1400000000000000249186c33e527c30b40000000000000023909626545c92eaa2200000000000002296945dfe4bc7b4560000000000000021a3525591a1ea1349a000000000000020b6a232b6064507ae600000000000001fd0574d5635a851a0000000000000001ef04627c4f32e2b03600000000000001e16446714afdcc145900000000000001d4228cba0a73d7d3a200000000000001c73cb29c636d9d582200000000000001bab0462cd3e47b870000000000000001ae7ae5dfe5cda5246e00000000000001a29a401e5e954ab42000000000000001970c12dc2872bb7800000000000000018bce2b31e43ca186120000000000000180de64f912d0d4859a00000000000001763aaa6ac58e363e9c000000000000016be0f3c0c5c589c0000000000000000161cf46d9236aeb0a72000000000000015803b6dc1bb508b298000000000000014e7c63e448b67c08000000000000000145377aa90b5b36c1fe000000000000013c33342b219080e00400000000000001336dd5635ab67b3000000000000000012ae5aef35cd118f0000000000000000122991cd86d448a009e000000000000011a868620303b4020400000000000000112ac5c9f5224908f00000000000000010b091caa0f0af0ee0000000000000001039b4cce8bcd268cca00000000000000fc617d90f590dc69ce00000000000000f55a49295c0f738d0000000000000000ee8453433ba4c943d600000000000000e7de48beac4d78293800000000000000e166df732b073e201400000000000000db1cd5f3f34809c01200000000000000d4fef355de8106c50000000000000000cf0c06f6bfe348eec000000000000000c942e84632d8d83c1800000000000000c3a2768fd2e11ac1c000000000000000be2998c6d3bb59458800000000000000b8d73d52f102df06e200000000000000b3aa59deac9824f5a400000000000000aea1eb26d36a03580000000000000000a9bcf4cb4066967d0000000000000000a4fa8120d58f76044c00000000000000a059a104a3607e4b00000000000000009bd96bb036e9547100000000000000009778fe8f072a0b057e0000000000000093377d14fa7348c1a2000000000000008f141095fcb7b6c5aa000000000000008b0de81e9fe946ed48000000000000008724384dbfa97a76000000000000000083563b2f21bdefe282000000000000007fa330170ce415b918000000000000007c0a5b7ecfc850280000000000000000788b06e2320bf43024000000000000007524809dc96c16c3600000000000000071d61bce2d41b008d1000000000000006e9f303002b7d47646000000000000006b7f1a00dc389bd1c000000000000000687539e0e6b5162800000000000000006580f4b55f8e5018000000000000000062a1b38bce06aae040000000000000005fd6e37dfb440bd400000000000000005d1ff596a40a9760c0000000000000005a7c5eb6df768a50000000000000000057eb977c361aa7c83400000000000000556d1c2765059e9ee00000000000000053006c83c84d6de5280000000000000050a50bcf68dc834000000000000000004e5a80a3a9571eae00000000000000004c2054de8e0a1b9ee40000000000000049f6158c9beee84cd60000000000000047db52d34ae950b83c0000000000000045cf9fdc077c6b20360000000000000043d292bfc04cb83b9e0000000000000041e3c472fbdc94bd00000000000000004002d0b27306f95700000000000000003e2f55f02cd38874e0000000000000003c68f541185443f4be000000000000003aaf524b21527cb8000000000000000039021333bca5ed12f8000000000000003760e08ee924b8ff310000000000000035cb654ea22ebc90000000000000000034414eb2c0ea6afcf60000000000000032c24c39495bd616b200000000000000314e0f8f2090b59634000000000000002fe44c81292eb5c000000000000000002e84b8edc3c250b800000000000000002d2f0cb6b03d616a80000000000000002be301b34e25befcc0000000000000002aa053a33903eaa43c000000000000002966c0213eb1898d760000000000000028360696ad374c6d7200000000000000270de82ef5f8772e000000000000000025ee27cba3f8c5fbc00000000000000024d689f8a31832cecc0000000000000023c6d4e0d62d9ac50e0000000000000022bed042f9f6bd95260000000000000021be4566d2e1c97a000000000000000020c4ff12a3c121c4a0000000000000001fd2c980eb868ca224000000000000001ee77256682fb23d40000000000000001e02c8985d196551c0000000000000001d249ca31afac10e62000000000000001c4cc020c7d4fd3f6e000000000000001b7b0600652f8ad988000000000000001aaf426d1302c516c20000000000000019e94ac58dbe8091fe000000000000001928f593e5e3a5ec2800000000000000186e1a856fb1f5d4f20000000000000017b89262e97548e0000000000000000017083708d706c3a2ca00000000000000165ce360111facb0000000000000000015b6735687250c1092000000000000001514c3d8321bb1e048000000000000001477b2c8377cc8f8000000000000000013df1efa3aabe7750000000000000000134ae82bdbd761c0000000000000000012baeefe63138a93e200000000000000122f14f09689b6ca400000000000000011a73c58ba9b171d7c000000000000001123485ebadeca41400000000000000010a31cf67aea20e02e0000000000000010269eda4dd8bbf842000000000000000fadb3859390f3988e000000000000000f38412f7ac800a48c000000000000000ec62ec5e6cf90fee2000000000000000e5763e8783cb2801e000000000000000debc8e3b77e8cf3c0000000000000000d8346ac608117a010000000000000000d1dc6dace7dc49249000000000000000cbb33a68722303576000000000000000c5b77e1e43a287ac0000000000000000bfe7ef5db0fbdc800000000000000000ba434dde0b9b5647a000000000000000b4c8623ea95926600000000000000000af75fdc8a2f626a00000000000000000aa4afa323deba1c46000000000000000a5463963f64cadd60000000000000000a066a53f1dc142abe0000000000000009bab2f6604f1291dc0000000000000009712d105a4f727540000000000000000929c8aa0beb8e3c000000000000000008e4763dc66485d6a00000000000000008a126b4df0b0fec0000000000000000085fcb64a3ad14a734000000000000000820560b6402560b820000000000000007e2b8cd8f89f0262c0000000000000007a6e632e74e1f4df600000000000000076cd123c307a238000000000000000007346ce6691d4db1000000000000000006fdad1c78ffc571e20000000000000006c885c06764ee4f38000000000000000694eb230be9acc040000000000000000662d1e93fa39f800f0000000000000006322f098c2fe50200000000000000000602f7c9eacebcd0000000000000000005d521bd931eb6a0000000000000000005a8a2c2d90d42aec600000000000000057d710119950194f400000000000000055382e6b5e4dac88000000000000000052acf271c8dc9f8000000000000000005034cb8e057aa98000000000000000004dcf2d3dc5fbe3bc20000000000000004b7b8ef65265ec37800000000000000049396c0863374dee000000000000000047084384bfb90c4fa00000000000000044e798219b206bcc000000000000000042d6f020ab66c495600000000000000040d5d535f4dec015a0000000000000003ee3d46f45b3c84c40000000000000003d007e1c5c9d960260000000000000003b2b65b7b630d0740000000000000000396421cffc587504e00000000000000037aa4bf2139e8980000000000000000035fd8093c2074250c000000000000000345d5efeeb6218b4000000000000000032c9893d5f0ced3940000000000000003141a405333fc68000000000000000002fc556a5aa15cc8000000000000000002e544af49c9ebe1c00000000000000002cee2d3c685c89ce60000000000000002b92ac2a5bacaa7be0000000000000002a4178bd9db1a9bb600000000000000028fa46368e67b44c000000000000000027bcca069ba932a600000000000000002688bbc087fb5fe9a000000000000000255dd509200fa9820000000000000000243bd1885bfed664400000000000000023226edae95468d8e00000000000000022116c841b13e274400000000000000021088be03cf817b8800000000000000020079017473cc05580000000000000001f0e3e0ff05427a000000000000000001e1c5c6319ffd8b9a0000000000000001d31b34f9751c87000000000000000001c4e0cae492bd48520000000000000001b7133e68ee6f75860000000000000001a9af5e308d8f580000000000000000019cb2106aa7e5c2d8000000000000000190185221a20d7018000000000000000183df3695bde23f2300000000000000017803e69c601d200000000000000000016c83a003cb4e6a820000000000000001615bb4fb311b874e000000000000000156898b7efb71d18600000000000000014c0a9cc9305cfc00000000000000000141dc74c5d3d2ed58000000000000000137fcb18b2b83dd8000000000000000012e6902d5c9a8c8000000000000000001251f2988445f910400000000000000011c1cf72e7fd22e16000000000000000113604d847241900000000000000000010ae71e0049950478000000000000000102af695fdaaf12820000000000000000fab73f394395722c0000000000000000f2fcbd8ea9f580000000000000000000eb7e10650022428c0000000000000000e439715dbb67e09e0000000000000000dd2d2753670100400000000000000000d65785f8ff8289400000000000000000cfb6ed7c03443e200000000000000000c949ca2924b2fc080000000000000000c30e94138bf692220000000000000000bd03cebe95fb4b470000000000000000b72808c9ff4c28000000000000000000b179dba0699de00c0000000000000000abf7eb282b85fe280000000000000000a6a0e5765a2d80000000000000000000a1738283fd38540000000000000000009c6e83e55dac119800000000000000009790b48360ec5000000000000000000092d8e856e144834000000000000000008e45fc25f5feb49a000000000000000089d6d5431d4b24980000000000000000858a614e3a96920c0000000000000000815f95f75c6b6c3600000000000000007d5570c33d3843f20000000000000000796af6d172a82a220000000000000000759f34a43fb00d00000000000000000071f13de9fdac028400000000000000006e602d4811330e0000000000000000006aeb24275fb6c640000000000000000067914a823b36599600000000000000006451ceb3b991f3360000000000000000612be5486d73440000000000000000005e1ec8d076ecc90000000000000000005b29b9b2e231545e0000000000000000584bfe024b26700000000000000000005584e152bcbc5212000000000000000052d3b490c330c80000000000000000005037cdd9a8bd63be00000000000000004db08854d4550ad200000000000000004b3d440e424acd20000000000000000048dd65d20f11283e0000000000000000469057090c60b128000000000000000044558596594668000000000000000000422c63b5f5e9f9260000000000000000401467dc4bf84cc000000000000000003e0d0c96a4cc00b600000000000000003c15d06c86b8790400000000000000003a2e35c1f2f4efa600000000000000003855c2ba7dce72180000000000000000368c011d3b0e2000000000000000000034d07e397896bac000000000000000003322cacc4162a1ec000000000000000031827ae6a34d6a6600000000000000002fef25d4b227447e00000000000000002e68660542b32c7600000000000000002cedd8f2586f001b00000000000000002b7f1f0a4115148400000000000000002a1bdb9958e6b000000000000000000028c3b4b473094588000000000000000027765323e14e701400000000000000002633624f16dbca1a000000000000000024fa9028e15ec00c000000000000000023cb8d1c34847bf8000000000000000022a60bf98388b78e00000000000000002189c1e4a4e1f7e40000000000000000207666433c1bdaea00000000000000001f6bb2aba608810000000000000000001e6962d463a2c72e00000000000000001d6f3484000380a600000000000000001c7ce7816de2140000000000000000001b923d84d946c60000000000000000001aaefa28ea1be54c000000000000000019d2e2dc745f4740000000000000000018fdbed492e0d9aa0000000000000000182f56ff29807e000000000000000000176775f5cbefe0ae000000000000000016a5e7f10625df80000000000000000015ea7abc03b5342b00000000000000001534fda89348ff8a00000000000000001485418383b05ac0000000000000000013db188957e5180000000000000000001336565b4f89433400000000000000001296cff4c17b4f92000000000000000011fc5ba0c622e80000000000000000001166d0f02f264efe000000000000000010d608afca5aa00000000000000000001049dcdeedc2607c00000000000000000fc228a64a7a77b200000000000000000f3ec84f0496384000000000000000000ebf993a0deb600000000000000000000e4479d7c1da79a000000000000000000dcd499fc03ee0de00000000000000000d59e90905b11b9c00000000000000000cea39823f50be0000000000000000000c7e1d6a5868332000000000000000000c157809403b947200000000000000000bb02d88e65d440000000000000000000b4e22ee6bfe8f1800000000000000000aef3e1388b0e71200000000000000000a9365a02114d2c600000000000000000a3a81040e0de700000000000000000009e478711310d5c00000000000000000099134d502285f72000000000000000009409fd40c66d000000000000000000008f2a3c33d76f016000000000000000008a72ba3210656e00000000000000000085e231a90daa200000000000000000008177671aa5feb00000000000000000007d3128cea852fa600000000000000000790e4e86ed1c00a00000000000000000750db935a9b44b600000000000000000712e52b5f49abe0000000000000000006d6f0d866ab86000000000000000000069cee485e59960000000000000000000664cdab232d776e0000000000000000062e7fae8be370a6000000000000000005f9f57a91fb80c0000000000000000005c720ad97f2490000000000000000000595f358cbfdb3c8000000000000000005665ffca674f06c000000000000000005385985830f76b90000000000000000050bd34854391af4000000000000000004e0c0ff6fb4b8c0000000000000000004b716c773cab1a60000000000000000048ec91c4451e6a200000000000000000467ccd61edd3118000000000000000004421726c55ab0000000000000000000041d9d96be82ce80000000000000000003fa5602ab703146000000000000000003d83698b1bc9ede000000000000000003b735d5f98ec896000000000000000003974a843f000800000000000000000003786bb77643b0100000000000000000035a90cb8208b1be0000000000000000033db161fb89630000000000000000000321c5600bbf7c4000000000000000000306c4ec5540d000000000000000000002eca86cee443af8000000000000000002d368856a5053e0000000000000000002bafe14f3231f98000000000000000002a36234705d071a0000000000000000028c8e34bd7b149d000000000000000002767b9cedb997ca0000000000000000026124289d734dc00000000000000000024c81c65092ad48000000000000000002388e95ddb783940000000000000000022544e6e5ae0960000000000000000002129f3756d5e200000000000000000002009831fc237d00000000000000000001ef2aad17614800000000000000000001de51a906573e00000000000000000001ce084ef28ae300000000000000000001be49ef8b44affa000000000000000001af1201c988f012000000000000000001a05c21bdbd09ee00000000000000000192240f66ad32d20000000000000000018465ad91a76000000000000000000001771d00c36ac67e0000000000000000016a462e29a6500a0000000000000000015ddd7a94c1165a00000000000000000151df4979b204e000000000000000000146481bfba6e6000000000000000000013b148ffd3ba49600000000000000000130415f390c374800000000000000000125cb5e6166d4da0000000000000000011baf7c46e47e2c00000000000000000111eac105b7308e000000000000000001087a4d397847c8000000000000000000ff5b593741f400000000000000000000f68b344de78200000000000000000000ee07440c1b81f2000000000000000000e5cd038c531da0000000000000000000ddda02c63e6800000000000000000000d62be5e5a8d8c0000000000000000000cec064a6954e00000000000000000000c79549b67114c0000000000000000000c0a8721a34f504000000000000000000b9f7cc994b4fd4000000000000000000b381592d1a3652000000000000000000ad4328750beb12000000000000000000a73b5b2ef044c0000000000000000000a16821b398f1e00000000000000000009bc7bb778e39290000000000000000009658768fb9d0000000000000000000009118af39ec95ba0000000000000000008c06cf691fb90000000000000000000087214e5551be5c0000000000000000008266b00ee6c6400000000000000000007dd585156f4600000000000000000000796c69f1b84600000000000000000000752a06d30edd52000000000000000000710d0f2f9c907a0000000000000000006d144167c208ba000000000000000000693e666c5c0440000000000000000000658a5167da5d0800000000000000000061f6df6a10d0000000000000000000005e82f716af59c40000000000000000005b2d88564c0eca00000000000000000057f58c09e8207c00000000000000000054da03c0dfa80000000000000000000051d9f9712ffcc00000000000000000004ef47f320022140000000000000000004c28aef85c800f0000000000000000004975aa5613680000000000000000000046da9a3a9f9d200000000000000000004456aeb613900c00000000000000000041e91ebdf460080000000000000000003f9127f3f364000000000000000000003d4e0e6e7a45000000000000000000003b1f1c82fa28a80000000000000000003903a291ee1a4000000000000000000036faf6d485f50c0000000000000000003504752beb9be6000000000000000000331f7ef213fcc0000000000000000000314b7acc123b2e0000000000000000002f87d47de002a00000000000000000002dd3fcbf8db0680000000000000000002c2f6913d1b0400000000000000000002a99939feb28000000000000000000002911fb04cbb70000000000000000000027982239808ec2000000000000000000262b9066d003f400000000000000000024cbd0c400594a00000000000000000023787274c0e158000000000000000000223108682b7f1e00000000000000000020f52938d431580000000000000000001fc46f0de088000000000000000000001e9e777d1de0000000000000000000001d82e36e0ceada0000000000000000001c7156fddd0d820000000000000000001b6979644f38000000000000000000001a6af4d97781540000000000000000001975767c58ae3a0000000000000000001888ae3a51fbca00000000000000000017a44eb7572a4000000000000000000016c80d36ee7ecc00000000000000000015f3a185edbb000000000000000000001526c5e4eea860000000000000000000146136f37773ce00000000000000000013a2b39bd06ac000000000000000000012eafcff8050fa0000000000000000001239d6646c0059000000000000000000118f0522936c0000000000000000000010ea509265cad2000000000000000000104b81fbaa01b80000000000000000000fb26484f5e6000000000000000000000f1ec523ae9afc0000000000000000000e90728c8f80e80000000000000000000e073d24b2c3000000000000000000000d82f6f316398a0000000000000000000d0373929a6cae0000000000000000000c88882477300c0000000000000000000c120b4320f4400000000000000000000b9fd4f59ceb000000000000000000000b31bea33fd3c00000000000000000000ac7a307d2f0320000000000000000000a615e281d83e000000000000000000009fecd46cf0aaa000000000000000000099fced9c601680000000000000000000944427fb1e04000000000000000000008ec08f60cc36f0000000000000000000897040f68f0cc000000000000000000084516aa110f8a00000000000000000007f624a6f7db0e00000000000000000007aa12e0f3c8000000000000000000000760c72445a400000000000000000000071a2826673d2800000000000000000006d61d7e1ecb2600000000000000000006948f9bd651fe000000000000000000065567c23446c200000000000000000006188ffef2700000000000000000000005ddf323f2630000000000000000000005a57cc08d1c48000000000000000000056f191b1ae9d6000000000000000000053ab52ab3296a00000000000000000005083e91218dc600000000000000000004d7a3950e574400000000000000000004a8d31c592000000000000000000000047bbca6a4200a000000000000000000045050480d848800000000000000000004267ea416974600000000000000000003fe38e8b6c6a000000000000000000003d770c998541200000000000000000003b2187b7e8200000000000000000000038e22afd37600000000000000000000036b82905bc000000000000000000000034a2bbb0f7560000000000000000000032a123e173800000000000000000000030b2a93eb414600000000000000000002ed699f9471f600000000000000000002d0c4a90de05600000000000000000002b53159c52040000000000000000000029aa5b939556000000000000000000002811829b7a94000000000000000000002687f65337f360000000000000000000250d27a3a8588000000000000000000023a08c9035a2400000000000000000002241a009538a5000000000000000000020efe1c08e00000000000000000000001faad5fe17dba00000000000000000001e720577c300a00000000000000000001d44fd296594c00000000000000000001c234e2e9a80000000000000000000001b0c8d9dc800600000000000000000001a00546470700000000000000000000018fe3f24bcd2200000000000000000001805ee142d6c40000000000000000000171704db74f38000000000000000000016312a776f3c200000000000000000001554091b20e4a0000000000000000000147f4e12c5000000000000000000000013b2a9a7dad2c000000000000000000012edcf06224000000000000000000000123074218c62a0000000000000000000117a519d13520000000000000000000010cb22b268dc300000000000000000001022a51a8203600000000000000000000f8098f6f31c000000000000000000000ee4c0bc0d7b800000000000000000000e4ee11bc4a8e00000000000000000000dbec0f14fd3a00000000000000000000d34292d7980000000000000000000000caee4c3a376400000000000000000000c2ec097749da00000000000000000000bb38b6b2380000000000000000000000b3d15ce63b0000000000000000000000acb320dec7dc00000000000000000000a5db4238c772000000000000000000009f471a6d02000000000000000000000098f41be32e5e0000000000000000000092dfd10ce940000000000000000000008d07db88fd14000000000000000000008769f34e7340000000000000000000008203e5dec000000000000000000000007cd3957f70ae0000000000000000000077d6f87adea800000000000000000000730c18674360000000000000000000006e7111749400000000000000000000006a0411c0b1000000000000000000000065c358b14e800000000000000000000061ad3653fc00000000000000000000005dc00ac3e02e0000000000000000000059fa4594955800000000000000000000565a65428e400000000000000000000052def6a89d86000000000000000000004f86947a155e000000000000000000004c4fe6c1e6c4000000000000000000004939a2665fe000000000000000000000464288b108a600000000000000000000436966db02500000000000000000000040ad159d9021000000000000000000003e0c78c65008000000000000000000003b867ecf858000000000000000000000391a207c24000000000000000000000036c66077252a00000000000000000000348a4af68c00000000000000000000003264f561c8000000000000000000000030557dfb09d4000000000000000000002e5b0b8bea40000000000000000000002c74cd151a00000000000000000000002aa1f980b27e0000000000000000000028e1cf5786ac00000000000000000000273394792e2e00000000000000000000259695d6697800000000000000000000240a272e3b4200000000000000000000228da2cd75c000000000000000000000212069506026000000000000000000001fc1e166cda1000000000000000000001e71779a6962000000000000000000001d2e9e16e000000000000000000000001bf8cc743d88000000000000000000001acf7f8348000000000000000000000019b2391b82000000000000000000000018a07feb2c00000000000000000000001799df490e2800000000000000000000169de707bb0e0000000000000000000015ac2b4aa01c0000000000000000000014c4445caf980000000000000000000013e5ce885a0000000000000000000000131069f12800000000000000000000001243ba6ec46000000000000000000000117f67692fac0000000000000000000010c31bb66bc000000000000000000000100e85797266000000000000000000000f6156023348000000000000000000000ebb41aee58a000000000000000000000e1bffce82fc000000000000000000000d834a842bba000000000000000000000cf0deabbd5e000000000000000000000c647bbf7500000000000000000000000bdde3be5e6e000000000000000000000b5cdb13d9c0000000000000000000000ae128801002000000000000000000000a6a95011d400000000000000000000009f8ebbd360000000000000000000000098bf9eda3400000000000000000000009238eca5e5c0000000000000000000008bf7b76900000000000000000000000085f92edd006000000000000000000000803a9f1f18e0000000000000000000007ab96f99c63000000000000000000000757321f93d4000000000000000000000706551278000000000000000000000006b8db05416e00000000000000000000066ea0a0580000000000000000000000062783f314c80000000000000000000005e36465ed000000000000000000000005a222ad27ce000000000000000000000563a0bbf1c0000000000000000000000527c1b809340000000000000000000004ee69ede7240000000000000000000004b77ec539c0000000000000000000000482e6b5e928000000000000000000000450893d8c400000000000000000000004204ed524000000000000000000000003f220e7540e0000000000000000000003c5e9c7001b00000000000000000000039b94a625aa0000000000000000000003730d8d280000000000000000000000034c415276180000000000000000000003271d92647e00000000000000000000030390a76f000000000000000000000002e189a2cac00000000000000000000002c0f84525000000000000000000000002a1ccf7c006000000000000000000000283f8c5d8000000000000000000000002676d562e2000000000000000000000024c1ce4e8fa000000000000000000000231fa3db5be000000000000000000000218f8b609820000000000000000000002010c27b00a0000000000000000000001ea28eb94f40000000000000000000001d443d4a75e0000000000000000000001bf522b04780000000000000000000001ab49a75640000000000000000000000198206e4800000000000000000000000185cd0c3bbc00000000000000000000017446712e0200000000000000000000016383ecabdc0000000000000000000001537d2a03c00000000000000000000001442a2ca000000000000000000000000135834c70160000000000000000000001278132876800000000000000000000011a1cd5e1a600000000000000000000010d4f7832a200000000000000000000010112a2e6f60000000000000000000000f5602446a00000000000000000000000ea320ca0050000000000000000000000df82aba0000000000000000000000000d54c8dc81e0000000000000000000000cb8a79eaea0000000000000000000000c2376ed1ac0000000000000000000000b94ea0fce60000000000000000000000b0cb7869380000000000000000000000a8a98e7a000000000000000000000000a0e4abfbfa00000000000000000000009978c72aa40000000000000000000000926201d80000000000000000000000008b9ca7aa2e000000000000000000000085252c5a0600000000000000000000007ef82a1140000000000000000000000079125fdc6000000000000000000000007370b01c1700000000000000000000006e101f13ec000000000000000000000068edd18a7a000000000000000000000064070b680000000000000000000000005f592e701200000000000000000000005ae1b90ad40000000000000000000000569e450be00000000000000000000000528c86920a00000000000000000000004eaa4af50000000000000000000000004af577b0000000000000000000000000476c09633e0000000000000000000000440c12e200000000000000000000000040d3bc3d0000000000000000000000003dc141e1a800000000000000000000003ad2f3c500000000000000000000000038073489fe0000000000000000000000355c78bb76000000000000000000000032d14610600000000000000000000000306432ab0600000000000000000000002e13e46a9400000000000000000000002bdf1045a8000000000000000000000029c4799fd2000000000000000000000027c2f1afda000000000000000000000025d956ee2a00000000000000000000002406947e0000000000000000000000002249a1a5fa000000000000000000000020a181503a00000000000000000000001f0d4184e800000000000000000000001d8bfaf30000000000000000000000001c1cd0800f00000000000000000000001abeeed200000000000000000000000019718be66a00000000000000000000001833e6b0000000000000000000000000170546adf2000000000000000000000015e4fb9004000000000000000000000014d25ce004000000000000000000000013ccc9a556000000000000000000000012d3a81440000000000000000000000011e66542000000000000000000000000110474d3200000000000000000000000102d50b48a00000000000000000000000f6078d92800000000000000000000000e9d72f1a800000000000000000000000de3ca2e3b00000000000000000000000d330f049c00000000000000000000000c8ad6f01200000000000000000000000beabc3b0000000000000000000000000b525dcc3600000000000000000000000ac15eee4800000000000000000000000a37672000000000000000000000000009b421e800000000000000000000000009373ea2c0000000000000000000000008c07058f20000000000000000000000084f6d98c0000000000000000000000007e3f049a80000000000000000000000077db588000000000000000000000000071c7d8352000000000000000000000006c00b57460000000000000000000000066824ebba0000000000000000000000061492d794000000000000000000000005c5203e0e000000000000000000000005799ab30000000000000000000000000531d22178000000000000000000000004ed98ad00000000000000000000000004acc299840000000000000000000000046f263532000000000000000000000004349bbd5e000000000000000000000003fcfd4980000000000000000000000003c826b80000000000000000000000000395f5964000000000000000000000000366490e490000000000000000000000033901d63e0000000000000000000000030e021b20000000000000000000000002e52d70d8000000000000000000000002be68c3fc000000000000000000000002999a46ea00000000000000000000000276a96400000000000000000000000002557eb15a0000000000000000000000023603e0000000000000000000000000021823b00a000000000000000000000001fbc9e600000000000000000000000001e0e33c00000000000000000000000001c75d577a000000000000000000000001af26c003000000000000000000000001982ed23c0000000000000000000000018265b6da0000000000000000000000016dbc5ae20000000000000000000000015a246400000000000000000000000001479028c000000000000000000000000135f2aa00000000000000000000000001253f8878000000000000000000000001156afe220000000000000000000000010669d89c000000000000000000000000f8316fd2000000000000000000000000eab7a060000000000000000000000000ddf2c6be000000000000000000000000d1d9b700000000000000000000000000c663b800000000000000000000000000bb887f46000000000000000000000000b14029b4000000000000000000000000a78337560000000000000000000000009e4a8800000000000000000000000000958f54c00000000000000000000000008d4b2c420000000000000000000000008577f0080000000000000000000000007e0fce80000000000000000000000000770d4000000000000000000000000000706b04740000000000000000000000006a241e0b0000000000000000000000006433ceb40000000000000000000000005e95962600000000000000000000000059452d28000000000000000000000000543e83720000000000000000000000004f7dbe060000000000000000000000004aff330000000000000000000000000046bf67c000000000000000000000000042bb0fa00000000000000000000000003eef082e0000000000000000000000003b58579800000000000000000000000037f42bb400000000000000000000000034bfd68900000000000000000000000031b8cd0c0000000000000000000000002edca65e0000000000000000000000002c2918a2000000000000000000000000299bf8000000000000000000000000002733360000000000000000000000000024ecdec000000000000000000000000022c7182000000000000000000000000020c021400000000000000000000000001ed650060000000000000000000000001d0810620000000000000000000000001b53e40000000000000000000000000019b8600200000000000000000000000018342c6600000000000000000000000016c603dc000000000000000000000000156cb1a80000000000000000000000001427113600000000000000000000000012f40e0000000000000000000000000011d2a1a000000000000000000000000010c1d3800000000000000000000000000fc0b8ce0000000000000000000000000ece72c00000000000000000000000000dea2e5a0000000000000000000000000d13246b0000000000000000000000000c4898000000000000000000000000000b89d6320000000000000000000000000ad636380000000000000000000000000a2d1800000000000000000000000000098de40000000000000000000000000008f80b60000000000000000000000000086b06a400000000000000000000000007e6559600000000000000000000000007697f7600000000000000000000000006f411b80000000000000000000000000685a005000000000000000000000000061dc46200000000000000000000000005bc1e16000000000000000000000000056051ae000000000000000000000000050a092600000000000000000000000004b8f2ec000000000000000000000000046cc1e000000000000000000000000004252d8e00000000000000000000000003e1f14000000000000000000000000003a2cc00000000000000000000000000036780dc000000000000000000000000032fd60000000000000000000000000002fb94c800000000000000000000000002ca8a00000000000000000000000000029c850e0000000000000000000000000271580c0000000000000000000000000248d8000000000000000000000000000222dc2000000000000000000000000001ff3dea00000000000000000000000001ddd95a00000000000000000000000001be8c4000000000000000000000000001a136550000000000000000000000000185b976000000000000000000000000016bf9060000000000000000000000000153da00000000000000000000000000013d433800000000000000000000000001281cc0000000000000000000000000011450020000000000000000000000000101c80000000000000000000000000000f070be00000000000000000000000000e0376400000000000000000000000000d10a7300000000000000000000000000c2d94200000000000000000000000000b5941e00000000000000000000000000a92c78000000000000000000000000009d94740000000000000000000000000092befe0000000000000000000000000088a000000000000000000000000000007f2bf600000000000000000000000000765800000000000000000000000000006e1a1c000000000000000000000000006668b8000000000000000000000000005f3ace00000000000000000000000000588818000000000000000000000000005248a6000000000000000000000000004c75000000000000000000000000000047064e0000000000000000000000000041f600000000000000000000000000003d3de80000000000000000000000000038d8620000000000000000000000000034c0030000000000000000000000000030efae000000000000000000000000002d62c0000000000000000000000000002a14c20000000000000000000000000027017c0000000000000000000000000024252000000000000000000000000000217c00000000000000000000000000001f02a2000000000000000000000000001cb5ea000000000000000000000000001a92d10000000000000000000000000018967c0000000000000000000000000016be6000000000000000000000000000150800000000000000000000000000001371060000000000000000000000000011f75e00000000000000000000000000109900000000000000000000000000000f5400000000000000000000000000000e26ae000000000000000000000000000d0f62000000000000000000000000000c0c88000000000000000000000000000b1cc4000000000000000000000000000a3eba000000000000000000000000000971200000000000000000000000000008b2de000000000000000000000000000802d8000000000000000000000000000760020000000000000000000000000006c97900000000000000000000000000063e560000000000000000000000000005bdc0000000000000000000000000000547000000000000000000000000000004d95c00000000000000000000000000047422000000000000000000000000000416c00000000000000000000000000003c0a000000000000000000000000000037131000000000000000000000000000328000000000000000000000000000002e4920000000000000000000000000002a67200000000000000000000000000026d46000000000000000000000000000238aa000000000000000000000000000208400000000000000000000000000001dbc00000000000000000000000000001b2da00000000000000000000000000018d4200000000000000000000000000016ac000000000000000000000000000014b1400000000000000000000000000012e00000000000000000000000000000113580000000000000000000000000000faea0000000000000000000000000000e4830000000000000000000000000000d0020000000000000000000000000000bd3e0000000000000000000000000000ac0e00000000000000000000000000009c5a00000000000000000000000000008e00000000000000000000000000000080e0000000000000000000000000000074e7000000000000000000000000000069fa00000000000000000000000000006000000000000000000000000000000056ea00000000000000000000000000004ea4000000000000000000000000000047180000000000000000000000000000403c00000000000000000000000000003a000000000000000000000000000000345200000000000000000000000000002f2c00000000000000000000000000002a80000000000000000000000000000026400000000000000000000000000000226800000000000000000000000000001eed00000000000000000000000000001bc4000000000000000000000000000018ea0000000000000000000000000000165600000000000000000000000000001400000000000000000000000000000011e60000000000000000000000000000100100000000000000000000000000000e4a00000000000000000000000000000cc000000000000000000000000000000b5e00000000000000000000000000000a1e0000000000000000000000000000090000000000000000000000000000000800000000000000000000000000000007180000000000000000000000000000064a00000000000000000000000000000592000000000000000000000000000004ec00000000000000000000000000000459000000000000000000000000000003d600000000000000000000000000000360000000000000000000000000000002f80000000000000000000000000000029c0000000000000000000000000000024900000000000000000000000000000200000000000000000000000000000001c000000000000000000000000000000186000000000000000000000000000001540000000000000000000000000000012800000000000000000000000000000100000000000000000000000000000000de000000000000000000000000000000c0000000000000000000000000000000a50000000000000000000000000000008e0000000000000000000000000000007a00000000000000000000000000000068000000000000000000000000000000590000000000000000000000000000004c00000000000000000000000000000040000000000000000000000000000000360000000000000000000000000000002e00000000000000000000000000000026000000000000000000000000000000200000000000000000000000000000001b00000000000000000000000000000016000000000000000000000000000000120000000000000000000000000000000f0000000000000000000000000000000c0000000000000000000000000000000a00000000000000000000000000000008000000000000000000000000000000060000000000000000000000000000000500000000000000000000000000000004000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001 n
/-- Truncated product of the geometric factors for ordinary partitions. -/
def computedP (w N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun K B =>
    (B * (((2 ^ (w*(K+1)*(N/(K+1)+1))-1) / (2 ^ (w*(K+1))-1)) % 2 ^ (w*(N+1))))
      % 2 ^ (w*(N+1))) N

/-- Truncated product of the factors for distinct-part partitions. -/
def computedQ (w N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun K B =>
    B + (2 ^ (w * (K + 1)) * B) % 2 ^ (w * (N + 1))) N


private theorem pt_bound_aux (N : ℕ) (hN : N = 1300) :
    ∀ i ≤ N, OMA.S_oeis_a239207.pt i < 2 ^ 368 := by
  let x : ℝ := 7 / 8
  let bnd (K i : ℕ) : ℕ :=
    (Finset.univ.filter (fun p : i.Partition => ∀ j ∈ p.parts, j ≤ K)).card
  let S (K : ℕ) : ℝ := ∑ i ∈ Finset.range (N + 1), (bnd K i : ℝ) * x ^ i
  have hx0 : 0 < x := by norm_num [x]
  have hx1 : x < 1 := by norm_num [x]
  have hS0 : S 0 = 1 := by
    have h0 : ∀ i ∈ Finset.range (N + 1), (bnd 0 i : ℝ) * x ^ i = if i = 0 then 1 else 0 := by
      intro i _
      dsimp [bnd]
      rw [bounded_zero]
      split_ifs with h <;> simp [h]
    dsimp [S]
    rw [Finset.sum_congr rfl h0, Finset.sum_ite_eq']
    simp
  have hS_step : ∀ K, S (K + 1) ≤ S K * Real.exp (8 * x ^ (K + 1)) := by
    intro K
    have hsplit : S (K + 1) ≤ S K + x ^ (K + 1) * S (K + 1) := by
      have hterm : ∀ i ∈ Finset.range (N + 1),
          (bnd (K + 1) i : ℝ) * x ^ i = (bnd K i : ℝ) * x ^ i +
            if K + 1 ≤ i then (bnd (K + 1) (i - (K + 1)) : ℝ) * x ^ i else 0 := by
        intro i _
        dsimp [bnd]
        rw [bounded_succ]
        split_ifs <;> push_cast <;> ring
      have hsum_eq : S (K + 1) = S K + ∑ i ∈ Finset.range (N + 1),
          (if K + 1 ≤ i then (bnd (K + 1) (i - (K + 1)) : ℝ) * x ^ i else 0) := by
        dsimp [S]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      refine hsum_eq.le.trans (add_le_add (le_refl (S K)) ?_)
      calc ∑ i ∈ Finset.range (N + 1),
            (if K + 1 ≤ i then (bnd (K + 1) (i - (K + 1)) : ℝ) * x ^ i else 0)
          = ∑ i ∈ (Finset.range (N + 1)).filter (fun i => K + 1 ≤ i),
              (bnd (K + 1) (i - (K + 1)) : ℝ) * x ^ i := by
            rw [Finset.sum_filter]
        _ = ∑ j ∈ Finset.range (N + 1 - (K + 1)),
              (bnd (K + 1) j : ℝ) * (x ^ (K + 1) * x ^ j) := by
            refine Finset.sum_nbij' (fun i => i - (K + 1)) (fun j => j + (K + 1)) ?_ ?_ ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
              omega
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
              omega
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_range] at hi
              omega
            · intro j hj
              omega
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_range] at hi
              rw [← pow_add, show K + 1 + (i - (K + 1)) = i by omega]
        _ ≤ ∑ j ∈ Finset.range (N + 1), (bnd (K + 1) j : ℝ) * (x ^ (K + 1) * x ^ j) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
            intro j _ _
            exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (le_of_lt hx0) _) (pow_nonneg (le_of_lt hx0) _))
        _ = x ^ (K + 1) * S (K + 1) := by
            dsimp [S]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
    have hpow_le : x ^ (K + 1) ≤ 7 / 8 := by
      simpa [x] using pow_le_pow_of_le_one (le_of_lt hx0) (le_of_lt hx1) (Nat.succ_pos K)
    have h1m : (1 : ℝ) / 8 ≤ 1 - x ^ (K + 1) := by linarith
    have h1mp : 0 < 1 - x ^ (K + 1) := by linarith
    have hdiv : S (K + 1) ≤ S K / (1 - x ^ (K + 1)) := by
      rw [le_div_iff₀ h1mp]; linarith
    have hinv : 1 / (1 - x ^ (K + 1)) ≤ 1 + 8 * x ^ (K + 1) := by
      rw [div_le_iff₀ h1mp]
      have : 0 ≤ x ^ (K + 1) := pow_nonneg (le_of_lt hx0) _
      nlinarith
    have hSnn : 0 ≤ S K := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hx0) _)
    calc S (K + 1) ≤ S K * (1 / (1 - x ^ (K + 1))) := by simpa [div_eq_mul_inv] using hdiv
      _ ≤ S K * (1 + 8 * x ^ (K + 1)) := mul_le_mul_of_nonneg_left hinv hSnn
      _ ≤ S K * Real.exp (8 * x ^ (K + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (8 * x ^ (K + 1))]) hSnn
  have hS_bound : ∀ K, S K ≤ Real.exp (∑ k ∈ Finset.range K, 8 * x ^ (k + 1)) := by
    intro K
    induction K with
    | zero => simp [hS0]
    | succ K ih =>
      calc S (K + 1) ≤ S K * Real.exp (8 * x ^ (K + 1)) := hS_step K
        _ ≤ Real.exp (∑ k ∈ Finset.range K, 8 * x ^ (k + 1)) * Real.exp (8 * x ^ (K + 1)) :=
          mul_le_mul_of_nonneg_right ih (le_of_lt (Real.exp_pos _))
        _ = Real.exp (∑ k ∈ Finset.range (K + 1), 8 * x ^ (k + 1)) := by
          rw [← Real.exp_add, Finset.sum_range_succ]
  have hgeo : ∀ K, ∑ k ∈ Finset.range K, 8 * x ^ (k + 1) ≤ 56 := by
    intro K
    have hsum : (∑ k ∈ Finset.range K, x ^ k) * (1 - x) = 1 - x ^ K := by
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
    have h1 : ∑ k ∈ Finset.range K, 8 * x ^ (k + 1) = 8 * x * ∑ k ∈ Finset.range K, x ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [pow_succ']; ring
    have hnonneg : 0 ≤ x ^ K := pow_nonneg (le_of_lt hx0) K
    have hsum' : (∑ k ∈ Finset.range K, x ^ k) * (1 / 8) = 1 - x ^ K := by
      have : 1 - x = 1 / 8 := by norm_num [x]
      rwa [this] at hsum
    have h8x : 8 * x = 7 := by norm_num [x]
    rw [h1, h8x]
    linarith
  intro i hi
  have hmem : i ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
  have hterm_le : (bnd N i : ℝ) * x ^ i ≤ S N :=
    Finset.single_le_sum (f := fun j => (bnd N j : ℝ) * x ^ j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hx0) _)) hmem
  have hS1300 : S N ≤ Real.exp 56 :=
    le_trans (hS_bound N) (Real.exp_le_exp.2 (hgeo N))
  have hpt_eq : OMA.S_oeis_a239207.pt i = bnd N i := by
    rw [partitionCount_eq_bounded, ← bounded_of_le i N hi]
  have hreal_le : (OMA.S_oeis_a239207.pt i : ℝ) ≤ Real.exp 56 * (8 / 7 : ℝ) ^ i := by
    rw [hpt_eq]
    have hmul : (bnd N i : ℝ) * x ^ i * (8 / 7 : ℝ) ^ i ≤ Real.exp 56 * (8 / 7 : ℝ) ^ i :=
      mul_le_mul_of_nonneg_right (le_trans hterm_le hS1300) (by positivity)
    have hcancel : x ^ i * (8 / 7 : ℝ) ^ i = 1 := by
      rw [← mul_pow]; norm_num [x]
    linarith [show (bnd N i : ℝ) * x ^ i * (8 / 7 : ℝ) ^ i = (bnd N i : ℝ) by
      rw [mul_assoc, hcancel, mul_one]]
  have h87 : (8 / 7 : ℝ) ^ i ≤ Real.exp 186 := by
    have hi1300 : i ≤ 1300 := by omega
    have hle1 : (8 / 7 : ℝ) ^ i ≤ (8 / 7 : ℝ) ^ 1300 :=
      pow_le_pow_right₀ (by norm_num) hi1300
    have hle2 : (8 / 7 : ℝ) ^ 1300 ≤ (Real.exp (1 / 7)) ^ 1300 := by
      gcongr
      linarith [Real.add_one_le_exp (1 / 7 : ℝ)]
    have hle3 : (Real.exp (1 / 7)) ^ 1300 ≤ Real.exp 186 := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by norm_num)
    exact le_trans hle1 (le_trans hle2 hle3)
  have hexp_lt : Real.exp 56 * Real.exp 186 < (2 : ℝ) ^ 368 := by
    rw [← Real.exp_add]
    have he : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 < 8 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]
      nlinarith [Real.exp_pos 1]
    have h242 : Real.exp (56 + 186) = (Real.exp 2) ^ 121 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h242]
    calc (Real.exp 2) ^ 121 < (8 : ℝ) ^ 121 := pow_lt_pow_left₀ he2 (le_of_lt (Real.exp_pos 2)) (by norm_num)
      _ = ((2 : ℝ) ^ 3) ^ 121 := by norm_num
      _ = (2 : ℝ) ^ 363 := by rw [← pow_mul]
      _ < (2 : ℝ) ^ 368 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
  have hfinal : (OMA.S_oeis_a239207.pt i : ℝ) < ((2 ^ 368 : ℕ) : ℝ) := by
    push_cast
    exact lt_of_le_of_lt (le_trans hreal_le (mul_le_mul_of_nonneg_left h87 (le_of_lt (Real.exp_pos 56)))) hexp_lt
  exact_mod_cast hfinal

private theorem pt_lt_two_pow_368 : ∀ i ≤ 1300, OMA.S_oeis_a239207.pt i < 2 ^ 368 :=
  pt_bound_aux 1300 rfl
def packedValues (f : Nat → Nat) : Nat :=
  ((List.range 1301).map f).foldr (fun a b => a + 2 ^ 368 * b) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem strict_match : computedQ 368 1300 = packedValues qValue := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordinary_match : computedP 368 1300 = packedValues pValue := by
  decide +kernel
theorem getD_map_range (f : Nat → Nat) (N n : Nat) (hn : n < N) :
    ((List.range N).map f).getD n 0 = f n := by
  have hi : n < ((List.range N).map f).length := by simpa using hn
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp

theorem valuesBound (v n width upper : Nat) (h : width < upper) :
    (v / 2^(width*n)) % 2^width < 2^upper := by
  exact Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos width))
    (Nat.pow_lt_pow_right (by decide : 1 < 2) h)

private theorem readTableCoefficient (f : Nat → Nat) (w size n : Nat)
    (bound : ∀ i, f i < 2 ^ w) (index : n < size) :
    digit w (((List.range size).map f).foldr (fun a b => a + 2 ^ w * b) 0) n = f n := by
  have hb : ∀ x ∈ (List.range size).map f, x < 2^w := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact bound i
  exact (pack_digit w ((List.range size).map f) hb n).trans (getD_map_range f size n index)


private theorem digit_packedValues (f : Nat → Nat) (bound : ∀ i, f i < 2^368)
    (n : Nat) (hn : n ≤ 1300) : digit 368 (packedValues f) n = f n :=
  readTableCoefficient f 368 1301 n bound (by omega)

private theorem ordinaryCountDigit (w N n : Nat) (hwpos : 0 < w)
    (hpt : ∀ i ≤ N, OMA.S_oeis_a239207.pt i < 2 ^ w) (hn : n ≤ N) :
    OMA.S_oeis_a239207.pt n = digit w (computedP w N) n :=
  partitionCount_eq_fast w N n hwpos hpt hn

private theorem strictCountDigit (w N n : Nat)
    (hpt : ∀ i ≤ N, OMA.S_oeis_a239207.pt i < 2 ^ w) (hn : n ≤ N) :
    OMA.S_oeis_a239207.q n = digit w (computedQ w N) n :=
  strictPartitionCount_eq_packed w N n hpt hn

theorem counts_correct (n : Nat) (_hn : 1000 < n) (hn : n ≤ 1300) :
    OMA.S_oeis_a239207.pt n = pValue n ∧ OMA.S_oeis_a239207.q n = qValue n := by
  constructor
  · have hp : OMA.S_oeis_a239207.pt n = digit 368 (computedP 368 1300) n :=
      ordinaryCountDigit 368 1300 n (by decide) pt_lt_two_pow_368 hn
    rw [ordinary_match] at hp
    exact hp.trans (digit_packedValues pValue (fun i => valuesBound _ i 128 368 (by decide)) n hn)
  · have hq : OMA.S_oeis_a239207.q n = digit 368 (computedQ 368 1300) n :=
      strictCountDigit 368 1300 n pt_lt_two_pow_368 hn
    rw [strict_match] at hq
    exact hq.trans (digit_packedValues qValue (fun i => valuesBound _ i 128 368 (by decide)) n hn)

end A239207Counts

namespace PartitionPrimeCertificate

/-- Repeated squaring uses one structural recursion step per exponent bit. -/
def powLoop (p a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % p
  | fuel + 1, e =>
    if e = 0 then 1 % p else
      let half := powLoop p a fuel (e / 2)
      let square := half * half % p
      if e % 2 = 0 then square else square * a % p

def modPow (p a e : Nat) : Nat := powLoop p a (e.log2+1) e

private theorem powLoop_correct (p a fuel e : Nat) (bound : e < 2^fuel) :
    powLoop p a fuel e = a ^ e % p := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by simpa using bound
    simp [this, powLoop]
  | succ f ih =>
    by_cases he : e = 0
    · simp [he, powLoop]
    · rw [powLoop, if_neg he, ih (e / 2) (by rw [Nat.pow_succ] at bound; omega)]
      by_cases even : e % 2 = 0
      · rw [if_pos even]
        have split : e / 2 + e / 2 = e := by omega
        simp only [Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.pow_add, split]
      · rw [if_neg even]
        have split : (e / 2 + e / 2).succ = e := by omega
        simp only [Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.pow_add,
          ← Nat.pow_succ, split]

theorem modPow_correct (p a e : Nat) : modPow p a e = a ^ e % p :=
  powLoop_correct p a (e.log2+1) e Nat.lt_log2_self

/-- Entries are in dependency order. Each factor pairs a prior row index with
its multiplicity in the predecessor's factorization. The default prime 2
also permits a missing or forward index to encode a factor 2. -/
structure Row where
  value : Nat
  witness : Nat
  factors : List (Nat × Nat)
  deriving Inhabited

def factorAt (rows : Array Row) (row index : Nat) : Nat :=
  if earlier : index < row ∧ index < rows.size then rows[index].value else 2

def factorProduct : List (Nat × Nat) → Nat
  | [] => 1
  | (q, e) :: tail => q ^ e * factorProduct tail

/-- The special leaf is 2. Every other row must pass a full Lucas test. -/
def validAt (rows : Array Row) (i : Fin rows.size) : Bool :=
  let row := rows[i.val]
  let factors := row.factors.map fun f => (factorAt rows i.val f.1, f.2)
  row.value == 2 ||
    (1 < row.value && factorProduct factors == row.value - 1 &&
      modPow row.value row.witness (row.value - 1) == 1 &&
      factors.all (fun f => modPow row.value row.witness ((row.value - 1) / f.1) != 1))

/-- The sole number-theoretic primality input is the Lucas test in natural
residue form. The predicate and its elementary factor properties are supplied
by the caller, so the certificate traversal only requires Lean core. -/
structure FactorRules (P : Nat → Prop) : Prop where
  noOne : ∀ q, P q → ¬q ∣ 1
  mul : ∀ q a b, P q → q ∣ a*b → q ∣ a ∨ q ∣ b
  dividesPrime : ∀ q r, P q → P r → q ∣ r → q = r

structure LucasRules (P : Nat → Prop) : Prop extends FactorRules P where
  two : P 2
  lucas : ∀ p a, 1 < p → a^(p-1)%p = 1 →
    (∀ q, P q → q ∣ p-1 → a^((p-1)/q)%p ≠ 1) → P p

private theorem divisorOfPower {P : Nat → Prop} (rules : FactorRules P)
    {q r : Nat} (hq : P q) (e : Nat) (h : q ∣ r ^ e) : q ∣ r := by
  induction e with
  | zero => exact False.elim (rules.noOne q hq (by simpa using h))
  | succ k ih =>
    rw [Nat.pow_succ] at h
    exact (rules.mul q _ _ hq h).elim ih id

theorem factorMember {P : Nat → Prop} (rules : FactorRules P)
    {q : Nat} (prime : P q) (fs : List (Nat × Nat))
    (known : ∀ f ∈ fs, P f.1) (div : q ∣ factorProduct fs) :
    ∃ f ∈ fs, f.1 = q := by
  induction fs with
  | nil => exact False.elim (rules.noOne q prime div)
  | cons f tail ih =>
    obtain ⟨r,e⟩ := f
    rcases rules.mul q _ _ prime div with left | right
    · have pr : P r := known (r,e) (by simp)
      exact ⟨(r,e), by simp, (rules.dividesPrime q r prime pr
        (divisorOfPower rules prime e left)).symm⟩
    · obtain ⟨f, member, eq⟩ := ih (fun z hz => known z (by simp [hz])) right
      exact ⟨f, by simp [member], eq⟩

/-- Reading certified rows is sound even if one or more prime factors occur
many times or are shared by different certificates. -/
theorem allPrime {P : Nat → Prop} (rules : LucasRules P) (rows : Array Row)
    (valid : ∀ i : Fin rows.size, validAt rows i = true) :
    ∀ i : Fin rows.size, P rows[i.val].value := by
  have step (n : Nat) : ∀ hn : n < rows.size, P rows[n].value := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      have check := valid ⟨n,hn⟩
      simp only [validAt, Bool.or_eq_true_iff, Bool.and_eq_true_iff,
        beq_iff_eq, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at check
      rcases check with two | ⟨⟨⟨gt,prod⟩,one⟩,noReturn⟩
      · exact two ▸ rules.two
      · apply rules.lucas _ _ gt ((modPow_correct _ _ _).symm.trans one)
        intro q hq hd
        let fs := rows[n].factors.map fun f => (factorAt rows n f.1, f.2)
        have known (f : Nat × Nat) (hf : f ∈ fs) : P f.1 := by
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
          dsimp
          unfold factorAt
          split
          · rename_i bound
            exact ih a.1 bound.1 bound.2
          · exact rules.two
        obtain ⟨f, hf, heq⟩ := factorMember rules.toFactorRules hq fs known (prod.symm ▸ hd)
        have non := noReturn f hf
        rwa [modPow_correct, heq] at non
  exact fun i => step i.val i.isLt

end PartitionPrimeCertificate

namespace PartitionPrimeCertificate

abbrev Coords := Nat × Nat

/-- Coefficient multiplication in the basis 1, X with X² = D. -/
def qmul (D : Nat) (x y : Coords) : Coords :=
  (x.1*y.1 + D*x.2*y.2, x.1*y.2 + x.2*y.1)

def qred (m : Nat) (x : Coords) : Coords := (x.1 % m, x.2 % m)

def qpow (D : Nat) (g : Coords) : Nat → Coords
  | 0 => (1,0)
  | e+1 => qmul D (qpow D g e) g

private theorem qmul_one (D : Nat) (x : Coords) : qmul D x (1,0) = x := by
  simp [qmul]

private theorem qmul_assoc (D : Nat) (x y z : Coords) :
    qmul D (qmul D x y) z = qmul D x (qmul D y z) := by
  apply Prod.ext <;> dsimp [qmul] <;> simp only [Nat.add_mul,Nat.mul_add] <;> ac_rfl

theorem qpow_add (D : Nat) (g : Coords) (i j : Nat) :
    qpow D g (i+j) = qmul D (qpow D g i) (qpow D g j) := by
  induction j with
  | zero => simp [qpow,qmul_one]
  | succ j ih => rw [Nat.add_succ,qpow,qpow,ih,qmul_assoc]

private theorem addResidue {m a b c d : Nat} (h : a%m = b%m) (k : c%m = d%m) :
    (a+c)%m = (b+d)%m := by rw [Nat.add_mod a, Nat.add_mod b, h, k]

private theorem mulResidue {m a b c d : Nat} (h : a%m = b%m) (k : c%m = d%m) :
    (a*c)%m = (b*d)%m := by rw [Nat.mul_mod a, Nat.mul_mod b, h, k]

theorem qmul_congr {m D : Nat} {a b c d : Coords}
    (h : qred m a = qred m b) (k : qred m c = qred m d) :
    qred m (qmul D a c) = qred m (qmul D b d) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have k1 := congrArg Prod.fst k
  have k2 := congrArg Prod.snd k
  apply Prod.ext
  · exact addResidue (mulResidue h1 k1) (mulResidue (mulResidue (a := D) rfl h2) k2)
  · exact addResidue (mulResidue h1 k2) (mulResidue h2 k1)

@[simp] theorem qred_red (m : Nat) (x : Coords) : qred m (qred m x) = qred m x := by
  simp [qred]

def qloop (m D : Nat) (g : Coords) : Nat → Nat → Coords
  | 0, _ => qred m (1,0)
  | fuel+1, e =>
    if e = 0 then qred m (1,0) else
      let half := qloop m D g fuel (e/2)
      let square := qred m (qmul D half half)
      if e%2 = 0 then square else qred m (qmul D square g)

def quadPow (m D : Nat) (g : Coords) (e : Nat) : Coords := qloop m D g (e.log2+1) e

private theorem qloop_correct (m D : Nat) (g : Coords) (fuel e : Nat) (h : e < 2^fuel) :
    qloop m D g fuel e = qred m (qpow D g e) := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this,qloop,qpow]
  | succ f ih =>
    by_cases zero : e = 0
    · simp [zero,qloop,qpow]
    · rw [qloop, if_neg zero, ih (e/2) (by rw [Nat.pow_succ] at h; omega)]
      let v := qpow D g (e/2)
      have sq : qred m (qmul D (qred m v) (qred m v)) =
          qred m (qpow D g (e/2+e/2)) := by
        rw [qpow_add]
        exact qmul_congr (qred_red _ _) (qred_red _ _)
      dsimp only at ⊢
      dsimp [v] at sq
      rw [sq]
      by_cases even : e%2 = 0
      · rw [if_pos even, show e/2+e/2=e by omega]
      · rw [if_neg even]
        have he : (e/2+e/2).succ = e := by omega
        calc
          _ = qred m (qpow D g (e/2+e/2).succ) := qmul_congr (qred_red _ _) rfl
          _ = _ := by rw [he]

theorem quadPow_correct (m D : Nat) (g : Coords) (e : Nat) :
    quadPow m D g e = qred m (qpow D g e) := qloop_correct _ _ _ _ _ Nat.lt_log2_self

def separated (m : Nat) (xy : Coords) : Bool :=
  m.gcd ((xy.1 + m - 1).gcd xy.2) == 1

/-- These are the two numerical conditions tested against an explicit positive
factorization of N+1. -/
def plusValid (n D : Nat) (g : Coords) (factors : List (Nat × Nat)) : Bool :=
  1 < n && factorProduct factors == n+1 &&
    quadPow n D g (n+1) == (1,0) &&
    factors.all fun f => separated n (quadPow n D g ((n+1)/f.1))

end PartitionPrimeCertificate

namespace PartitionPrimeCertificate

/-- This elementary definition agrees with Nat.prime_def in Mathlib. -/
def ByDivisors (q : Nat) : Prop := 1 < q ∧ ∀ r, r ∣ q → r = 1 ∨ r = q

private theorem existsDivisor (n : Nat) (large : 1 < n) : ∃ p, ByDivisors p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : ByDivisors n
    · exact ⟨n,hp,Nat.dvd_refl _⟩
    · have proper : ∃ r, r ∣ n ∧ r ≠ 1 ∧ r ≠ n := by
        apply Classical.byContradiction
        intro none
        apply hp
        refine ⟨large,fun r hr => ?_⟩
        by_cases h : r = 1
        · exact Or.inl h
        · exact Or.inr (Classical.byContradiction fun different => none ⟨r,hr,h,different⟩)
      obtain ⟨r,hr,notOne,notN⟩ := proper
      have le := Nat.le_of_dvd (by omega : 0 < n) hr
      have pos : 0 < r := by
        by_cases zero : r=0
        · simp [zero] at hr
          omega
        · omega
      obtain ⟨p,pp,pd⟩ := ih r (by omega) (by omega)
      exact ⟨p,pp,Nat.dvd_trans pd hr⟩

private theorem leastPositive {R : Nat → Prop} {n : Nat} (pos : 0 < n) (ret : R n) :
    ∃ r, 0 < r ∧ R r ∧ ∀ t, 0 < t → R t → r ≤ t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ t, 0 < t ∧ t < n ∧ R t
    · obtain ⟨t,ht,lt,ok⟩ := smaller
      exact ih t lt ht ok
    · exact ⟨n,pos,ret,fun t ht ok => by
        by_cases le : n ≤ t
        · exact le
        · exact False.elim (smaller ⟨t,ht,by omega,ok⟩)⟩

/-- If every one-prime-factor quotient of a period fails, all positive returns
up to that period are exactly the period. The function need only satisfy the
stated subtraction and repeated-return identities. -/
theorem firstReturnExact {α : Type} {val : Nat → α} {L : Nat} (pos : 0 < L)
    (ret : val L = val 0)
    (sub : ∀ i j, i ≤ j → j ≤ L → val i = val j → val (j-i) = val 0)
    (multipleReturn : ∀ e, val e = val 0 → ∀ k, val (e*k) = val 0)
    (proper : ∀ q, ByDivisors q → q ∣ L → val (L/q) ≠ val 0) :
    ∀ t, 0 < t → val t = val 0 → L ≤ t := by
  obtain ⟨r,hr,hit,minimum⟩ := leastPositive (R := fun t => val t = val 0) pos ret
  have rle := minimum L pos ret
  have mult : r ∣ L := by
    have eq : L%r = 0 := by
      by_cases z : L%r = 0
      · exact z
      · have decomposition := Nat.div_add_mod L r
        have repeated := multipleReturn r hit (L/r)
        have rest := sub (r*(L/r)) L (by omega) (Nat.le_refl _) (repeated.trans ret.symm)
        have remainder : L-r*(L/r)=L%r := by omega
        rw [remainder] at rest
        have := minimum (L%r) (by omega) rest
        have := Nat.mod_lt L hr
        omega
    exact Nat.dvd_of_mod_eq_zero eq
  obtain ⟨z,hz⟩ := mult
  have eq : r = L := by
    by_cases same : r = L
    · exact same
    · have zbig : 1 < z := by
        by_cases z0 : z=0
        · simp [z0] at hz
          omega
        · by_cases z1 : z=1
          · simp [z1] at hz
            omega
          · omega
      obtain ⟨q,hq,j,hj⟩ := existsDivisor z zbig
      have form : L = q*(r*j) := by rw [hz,hj]; ac_rfl
      have divisor : q ∣ L := ⟨r*j,form⟩
      have index : L/q = r*j := by
        rw [form,Nat.mul_div_cancel_left _ (by have := hq.1; omega)]
      exact False.elim (proper q hq divisor (index ▸ multipleReturn r hit j))
  exact eq ▸ minimum

/-- Injective powers with indices 0,...,L-1 give the elementary finite
cardinality bound for any explicit list containing all their values. -/
theorem distinctReturnCount {α : Type} {L : Nat} {v : Nat → α} (box : List α)
    (inside : ∀ i, i < L → v i ∈ box)
    (sub : ∀ i j, i ≤ j → j ≤ L → v i = v j → v (j-i) = v 0)
    (minimum : ∀ t, 0 < t → v t = v 0 → L ≤ t) : L ≤ box.length := by
  let xs := (List.range L).map v
  have inj {i j : Nat} (hi : i < L) (hj : j < L) (eq : v i = v j) : i=j := by
    by_cases le : i ≤ j
    · by_cases same : i=j
      · exact same
      · have := minimum (j-i) (by omega) (sub i j le (by omega) eq)
        omega
    · have := minimum (i-j) (by omega) (sub j i (by omega) (by omega) eq.symm)
      omega
  have nd : xs.Nodup := List.pairwise_map.mpr
    (List.nodup_range.imp_of_mem fun hi hj ne eq =>
      ne (inj (List.mem_range.mp hi) (List.mem_range.mp hj) eq))
  have all : xs ⊆ box := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact inside i (List.mem_range.mp hi)
  have := nd.length_le_of_subset all
  simpa [xs] using this

end PartitionPrimeCertificate

namespace PartitionPrimeCertificate

theorem naturalFactorRules : FactorRules ByDivisors where
  noOne := fun q h div => by
    have := Nat.le_of_dvd (by decide : 0 < 1) div
    have := h.1
    omega
  mul := fun _ _ _ p div => by
    obtain ⟨r,s,hr,hs,eq⟩ := Nat.dvd_mul.mp div
    rcases p.2 r ⟨s,eq.symm⟩ with one | self
    · subst r
      simp at eq
      exact Or.inr (eq ▸ hs)
    · exact Or.inl (self ▸ hr)
  dividesPrime := fun _ _ hq hr div => by
    rcases hr.2 _ div with one | self
    · have := hq.1
      omega
    · exact self

private theorem primeOfNoSmall {n : Nat} (big : 1 < n)
    (no : ∀ d, 1 < d → d ∣ n → d*d ≤ n → False) : ByDivisors n := by
  refine ⟨big,fun r div => ?_⟩
  by_cases one : r = 1
  · exact Or.inl one
  by_cases equal : r = n
  · exact Or.inr equal
  obtain ⟨s,eq⟩ := div
  have rp : 1 < r := by
    by_cases z : r = 0
    · simp [z] at eq
      omega
    · omega
  have sp : 1 < s := by
    by_cases z : s = 0
    · simp [z] at eq
      omega
    · by_cases a : s = 1
      · simp [a] at eq
        omega
      · omega
  rcases Nat.le_total r s with le | le
  · exact False.elim (no r rp ⟨s,eq⟩ (eq ▸ Nat.mul_le_mul_left r le))
  · have form : n = s*r := eq.trans (Nat.mul_comm _ _)
    exact False.elim (no s sp ⟨r,form⟩ (form ▸ Nat.mul_le_mul_left s le))

private def grid : Nat → Nat → List Coords
  | 0, _ => []
  | a+1,b => ((List.range b).map fun j => (a,j)) ++ grid a b

private theorem gridLen (a b : Nat) : (grid a b).length = a*b := by
  induction a with
  | zero => simp [grid]
  | succ a ih => simp [grid,ih,Nat.succ_mul,Nat.add_comm]

private theorem gridMem {x y a b : Nat} (hx : x < a) (hy : y < b) : (x,y) ∈ grid a b := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases eq : x = a
    · subst x
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨y,List.mem_range.mpr hy,rfl⟩))
    · exact List.mem_append.mpr (Or.inr (ih (by omega)))

private def value (d D : Nat) (g : Coords) (e : Nat) : Coords := qred d (qpow D g e)

private theorem dropReturn {d D : Nat} {g : Coords} {e : Nat}
    (hit : value d D g e = value d D g 0) (i : Nat) :
    value d D g (i+e) = value d D g i := by
  unfold value
  rw [qpow_add]
  calc
    _ = qred d (qmul D (qpow D g i) (qpow D g 0)) := qmul_congr rfl hit
    _ = _ := by simp [qpow,qmul]

private theorem subtractReturn {d D : Nat} {g : Coords} {L : Nat}
    (ret : value d D g L = value d D g 0) :
    ∀ i j, i ≤ j → j ≤ L → value d D g i = value d D g j →
      value d D g (j-i) = value d D g 0 := by
  intro i j le bounded eq
  have expanded := qmul_congr (D := D) eq (rfl : value d D g (L-i) = value d D g (L-i))
  change qred d (qmul D (qpow D g i) (qpow D g (L-i))) =
    qred d (qmul D (qpow D g j) (qpow D g (L-i))) at expanded
  rw [← qpow_add,← qpow_add] at expanded
  change value d D g (i+(L-i)) = value d D g (j+(L-i)) at expanded
  rw [show i+(L-i)=L by omega,show j+(L-i)=(j-i)+L by omega,dropReturn ret] at expanded
  exact expanded.symm.trans ret

private theorem multipleReturn {d D : Nat} {g : Coords} {e : Nat}
    (hit : value d D g e = value d D g 0) (j : Nat) :
    value d D g (e*j) = value d D g 0 := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,dropReturn hit,ih]

private theorem lowerReduction {d n : Nat} (div : d ∣ n) (z : Coords) :
    qred d (qred n z) = qred d z := by
  apply Prod.ext <;> exact Nat.mod_mod_of_dvd _ div

private theorem lowerPow {d n : Nat} (div : d ∣ n) (D : Nat) (g : Coords) (e : Nat) :
    qred d (quadPow n D g e) = value d D g e := by
  rw [quadPow_correct,lowerReduction div]
  rfl

private theorem lowerSeparated {d n : Nat} (large : 1 < d) (div : d ∣ n) (z : Coords)
    (ok : separated n z = true) : qred d z ≠ qred d (1,0) := by
  intro eq
  have ex := congrArg Prod.fst eq
  have ey := congrArg Prod.snd eq
  change z.1 % d = 1 % d at ex
  change z.2 % d = 0 % d at ey
  rw [Nat.mod_eq_of_lt large] at ex
  rw [Nat.zero_mod] at ey
  obtain ⟨s,hs⟩ := div
  have expr := Nat.div_add_mod z.1 d
  have left : d ∣ z.1+n-1 := ⟨z.1/d+s,by rw [Nat.mul_add]; omega⟩
  have both := Nat.dvd_gcd (show d ∣ n from ⟨s,hs⟩)
    (Nat.dvd_gcd left (Nat.dvd_of_mod_eq_zero ey))
  have gcdOne : n.gcd ((z.1+n-1).gcd z.2) = 1 := beq_iff_eq.mp ok
  rw [gcdOne] at both
  have := Nat.le_of_dvd (by decide : 0 < 1) both
  omega

/-- Standalone elementary N+1 primality criterion; independent of Mathlib,
finite fields, discriminant characters, and the cyclicity of any group. -/
theorem plusByDivisors (n D : Nat) (g : Coords) (fs : List (Nat × Nat))
    (known : ∀ f ∈ fs, ByDivisors f.1) (valid : plusValid n D g fs = true) :
    ByDivisors n := by
  simp only [plusValid,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at valid
  obtain ⟨⟨⟨big,prod⟩,hit⟩,excludes⟩ := valid
  apply primeOfNoSmall big
  intro d hd div small
  have ret : value d D g (n+1) = value d D g 0 := by rw [← lowerPow div,hit]; rfl
  have proper (q : Nat) (hq : ByDivisors q) (dv : q ∣ n+1) :
      value d D g ((n+1)/q) ≠ value d D g 0 := by
    obtain ⟨f,hf,eq⟩ := factorMember naturalFactorRules hq fs known (prod.symm ▸ dv)
    rw [← lowerPow div,← eq]
    exact lowerSeparated hd div _ (excludes f hf)
  have sub := subtractReturn ret
  have minimum := firstReturnExact (by omega : 0 < n+1) ret sub
    (fun _ h j => multipleReturn h j) proper
  have inside (i : Nat) (_ : i < n+1) : value d D g i ∈ grid d d :=
    gridMem (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have card := distinctReturnCount (grid d d) inside sub minimum
  rw [gridLen] at card
  omega

end PartitionPrimeCertificate

namespace PartitionPrimeCertificate

private theorem scalarMulEq {n a b c d : Nat} (h : a%n=b%n) (k : c%n=d%n) :
    a*c%n=b*d%n := by rw [Nat.mul_mod a,Nat.mul_mod b,h,k]

private theorem scalarDrop {n a e : Nat} (hit : a^e%n=1%n) (k : Nat) :
    a^(k+e)%n=a^k%n := by
  rw [Nat.pow_add,Nat.mul_mod,hit,Nat.mul_mod_mod,Nat.mul_one,Nat.mod_mod]

private theorem scalarSubtract {n a L : Nat} (ret : a^L%n=1%n)
    (i j : Nat) (le : i ≤ j) (bound : j ≤ L) (eq : a^i%n=a^j%n) :
    a^(j-i)%n=a^0%n := by
  have z := scalarMulEq eq (rfl : a^(L-i)%n = a^(L-i)%n)
  rw [← Nat.pow_add,← Nat.pow_add,show i+(L-i)=L by omega,
    show j+(L-i)=(j-i)+L by omega,scalarDrop ret] at z
  simp only [Nat.pow_zero]
  exact z.symm.trans ret

private theorem allNonmultiples {n a L : Nat} (ret : a^L%n=1) {d : Nat}
    (big : 1<d) (div : d ∣ n) {i : Nat} (le : i≤L) :
    ¬ d ∣ a^i%n := by
  intro h
  have z := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mod_mod_of_dvd _ div] at z
  have hi := Nat.dvd_of_mod_eq_zero z
  have hd : d ∣ a^L := by
    rw [show L = i+(L-i) by omega,Nat.pow_add]
    exact Nat.dvd_trans hi (Nat.dvd_mul_right _ _)
  have one : a^L % d = 1 := by
    rw [← Nat.mod_mod_of_dvd _ div,ret,Nat.mod_eq_of_lt big]
  rw [Nat.mod_eq_zero_of_dvd hd] at one
  omega

/-- A full Lucas certificate exhausts the n-1 nonzero residue classes. If a
proper divisor d>1 existed, neither d nor 0 could occur among those powers. -/
theorem scalarLucas (n a : Nat) (big : 1 < n) (ret : a^(n-1)%n = 1)
    (proper : ∀ q, ByDivisors q → q ∣ n-1 → a^((n-1)/q)%n ≠ 1) : ByDivisors n := by
  let L := n-1
  let v := fun i : Nat => a^i%n
  have identity : v 0=1 := by simp [v,Nat.mod_eq_of_lt big]
  have hit : v L=v 0 := ret.trans identity.symm
  have retMod : a^L%n=1%n := ret.trans (Nat.mod_eq_of_lt big).symm
  have sub : ∀ i j, i ≤ j → j ≤ L → v i=v j → v (j-i)=v 0 := scalarSubtract retMod
  have mult (e : Nat) (h : v e=v 0) (j : Nat) : v (e*j)=v 0 := by
    have h' : a^e%n=1%n := by simpa only [v,Nat.pow_zero] using h
    induction j with
    | zero => simp
    | succ j ih =>
      change a^(e*j.succ)%n = _
      rw [Nat.mul_succ,scalarDrop h']
      exact ih
  have proper' (q : Nat) (hq : ByDivisors q) (div : q ∣ L) : v (L/q) ≠ v 0 :=
    fun eq => proper q hq div (eq.trans identity)
  have minimum := firstReturnExact (by dsimp [L]; omega : 0<L) hit sub mult proper'
  refine ⟨big,fun d dvd => ?_⟩
  by_cases unit : d=1
  · exact Or.inl unit
  by_cases self : d=n
  · exact Or.inr self
  have le := Nat.le_of_dvd (by omega : 0<n) dvd
  have large : 1<d := by
    by_cases z : d=0
    · simp [z] at dvd
      omega
    · omega
  let xs := (List.range L).map v
  have inj {i j : Nat} (hi : i<L) (hj : j<L) (eq : v i=v j) : i=j := by
    by_cases lt : i<j
    · have := minimum (j-i) (by omega) (sub i j (by omega) (by omega) eq)
      omega
    · by_cases lt' : j < i
      · have := minimum (i-j) (by omega) (sub j i (by omega) (by omega) eq.symm)
        omega
      · omega
  have nd : xs.Nodup := List.pairwise_map.mpr
    (List.nodup_range.imp_of_mem fun hi hj notEq eq =>
      notEq (inj (List.mem_range.mp hi) (List.mem_range.mp hj) eq))
  have notDiv {u : Nat} (hu : u∈xs) : ¬ d ∣ u := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    exact allNonmultiples ret large dvd (Nat.le_of_lt (List.mem_range.mp hi))
  have noD : d ∉ xs := fun h => notDiv h (Nat.dvd_refl d)
  have no0 : 0 ∉ xs := fun h => notDiv h (Nat.dvd_zero d)
  have two : (0::d::xs).Nodup := List.nodup_cons.mpr ⟨by simp [no0,show 0≠d by omega],
    List.nodup_cons.mpr ⟨noD,nd⟩⟩
  have inside : (0::d::xs) ⊆ List.range n := by
    intro z member
    rcases List.mem_cons.mp member with eq|member
    · exact List.mem_range.mpr (by omega)
    rcases List.mem_cons.mp member with eq|member
    · exact List.mem_range.mpr (by omega)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have many := two.length_le_of_subset inside
  simp only [xs,L,List.length_cons,List.length_map,List.length_range] at many
  omega


/-- The complete core rule bundle instantiates certificates without Mathlib. -/
theorem coreLucas : LucasRules ByDivisors where
  toFactorRules := naturalFactorRules
  two := by
    refine ⟨by decide, fun u hd => ?_⟩
    have le := Nat.le_of_dvd (by decide : 0 < 2) hd
    have nz : u ≠ 0 := by
      intro z
      simp [z] at hd
    omega
  lucas := scalarLucas

end PartitionPrimeCertificate


namespace PartitionPrimeData

private def ordinaryBlock0 : Array Nat := #[0x2,0x10203,0x2020205,0x3010307,0x501020b,0x30202020d,0x4020311,0x204010213,0x9010517,0x70202021d,0x50301031f,0x20402020225,0x503020629,0x70301032b,0x1101052f,0xb02020235,0x1301023b,0x5030202023d,0x903010243,0x705010747,0x20403020549,0xb0301034f,0x19010253,0x903020359,0x305020561,0x20602020265,0xd03010567,0x1f01026b,0x3040202066d,0x704020371,0x7020401037f,0xb0501020183,0xd0302030189,0x11030102018b,0x170202020195,0x2060301060197,0xb03020205019d,0x404010201a3,0x2d010501a7,0x1b02020201ad,0x2f010201b3,0x5020402020201b5,0xf05011301bf,0x306020501c1,0x20802020201c5,0x90204010301c7,0x70503010201d3,0x1703010301df,0x3b010201e3,0xf0302020601e5,0x1303020301e9,0xd07010701ef,0x50304020701f1,0x306010601fb,0x802030281,0x3f01050287,0x25020202028d,0x503040106028f,0x11030202050295,0x7050302030299,0x1d030103029b,0x2902020202a5,0xd0204010502b3,0x1505011102b7]
private def ordinaryBlock1 : Array Nat := #[0xb0303020a02b9,0x2b02020202bd,0x90503010302cb,0x70304020a02d1,0x4f010202db,0x130302020202dd,0x905020302e1,0x51010702e7,0x2303010602ef,0x150302020202f5,0x70304010202fb,0x55010502ff,0x310202020385,0x90204020205038d,0x2060402030391,0xd030302150399,0xf09010203a3,0x7050302020203a5,0x1b05010703af,0x30404020503b1,0x2903010f03b7,0xd0b010203bb,0x706020303c1,0xf0303020d03c9,0x110502020203cd,0x90703010303cf,0x65010203d3,0x67010d03df,0x504010303e7,0x20805010203eb,0x2d03010703f3,0x6b010503f7,0x3d02020203fd,0xb050302030489,0x1302040102048b,0x50304020202049d,0xb0703010204a3,0x4302020204ad,0x77010204b3,0x2703020304b9,0xf0503010304bb,0x20406020504c1,0x7b010204cb,0x1704020304d1,0x110b010704d7,0x2060303020704d9,0x3303010304df,0xd020402020204e5,0x90703020304e9,0x3503010204eb,0x7050204010304f7,0x50702030581,0x3703010b0583,0xf0d01050587,0x4b020202058d,0x1d0701020593,0x905030202020595,0x70305020505a1,0x20c02020205a5,0x1509010505ab,0x110503010305b3,0x7020602020205bd,0x210302020205c5,0x18f010b05cf]
private def ordinaryBlock2 : Array Nat := #[0x20a03010505d7,0x230302020605dd,0x190204010305e3,0x1f07010505e7,0x30603010305ef,0x7030402020205f5,0xf0503020605f9,0x308020b0681,0x570202020685,0x3f0301020693,0x5b020202069d,0x3303020306a9,0x50404010306ab,0x190502020206b5,0x4103010306b7,0x2107010206bb,0x11020402020206bd,0x1a1010b06c7,0x270302020206d5,0x3703020306d9,0xb0903010206db,0x1a5010506df,0x290302020206ed,0x90504020306f1,0x2080204010206f3,0x1ab010506f7,0x47030102078b,0xb07050111078f,0xd030401070797,0x1305020307a1,0xb020403020507a9,0x1d0502020207ad,0x1b09010207b3,0xd0703020307b9,0x110703010507c7,0x3105010607cb,0x2304020307d1,0x1bb010507d7,0x9050204010607df,0x2d0302020707e5,0x7020404020b07f1,0x110902020307f5,0x1c1010207fb,0xd050302020a07fd,0x3505010e0887,0x1b030302050889,0x4f030103088f,0x3f0302030899,0x70206030107089b,0x1f0502020208a5,0x210204010308a7,0x2f0302020608ad,0x5303010308bf,0x3905010208c3,0xb070302020508c5,0x4103020308c9,0x130f010508cf,0x7502020208d5,0x15020402020208dd,0xd0903010208e3,0x1d0303020b08e9,0x110206011108ff,0x2040702050981,0x2d070105098b]
private def ordinaryBlock3 : Array Nat := #[0xb05020401020993,0x2105020207099d,0x1d7010209a3,0x4503020309a9,0x2060304020b09b1,0x330302020209bd,0xf06020309c1,0x1d0b010509c7,0x7d02020209cd,0x190503010309cf,0x350302020209d5,0xb0305020709e1,0x170d010209eb,0x130902020209fd,0x270204010309ff,0x1e701020a83,0x11070302060a89,0x1b050301020a8b,0x40404020a0a91,0xb02060202020a95,0x15070301060a97,0x1ed01020a9b,0x1ef010d0aa7,0x9050303020d0aa9,0xd0b0301030aaf,0xd050402030ad1,0x1f701050ad7,0x3080202020add,0x1105030202020ae5,0x6503010d0af7,0x90702030b81,0x2b020401030b8f,0x151101020b93,0xd07030202060b95,0x510302030b99,0x1ff01070b9f,0x690301030ba7,0x13020601020bab,0x20a030202020bad,0x60401030bb3,0x208050301060bbf,0x17050302030bc9,0xf0b0301020bcb,0x28701050bcf,0x150304020e0bd1,0x1930202020bd5,0x370701020bdb,0x4705010b0be7,0x28d01020bf3,0xd05020401020bfb,0x6d0301050c87,0x1b02040202020c8d,0x310402030c91,0x190f01130c97,0x13030401030c9f,0x490501020ca3,0x6f0301030cab,0x3b0701050caf,0xf070302020b0cbd,0x2060602030cc1,0x290901050cc7,0x25030302070cc9,0x150b0202030ccd,0x29701020cd3]
private def ordinaryBlock4 : Array Nat := #[0x504040202020cd5,0x730301030cdb,0x19f0202020ce5,0x11020403020b0cf9,0x750301030cff,0xd020801020d83,0x43030202020d85,0x1d02040202020d9d,0x1f0502030da1,0x790301030da3,0x23070202030dad,0x1b050302030db9,0x19070301030dbb,0x1a70202020dc5,0x1305030202020dcd,0x31020401020dd3,0x29030302070dd9,0x7b0301060ddf,0x17030402050df1,0x90404010a0df7,0x1d0f01020dfb,0x45030202060dfd,0x206020403020b0e89,0x530501060e93,0x2b701050e9f,0x23050301030ea7,0x270b01050eb7,0x7f0301020ecb,0xd0905010e0ecf,0xb020404020a0ed1,0x25070202020ed5,0x1810301060ed7,0x210502030ee1,0xf02060202020eed,0x2c301020ef3,0x670302030ef9,0x570501020f8b,0x1107030202050f8d,0x1b90202020f9d,0xb02060301030f9f,0x130d0202020fb5,0x1850301020fc3,0x2d030302050fc9,0x1bd0202020fcd,0x17030401030fcf,0xb090701050fd3,0x25050301030fdb,0x702040502050fe1,0x2d301020feb,0x20c030202020fed,0x2d501070ff7,0xf03040202021085,0x2d90105108f,0x1d090202021095,0xb0505020310a1,0x18903010210a3,0x4507010510a7,0x13020403020710a9,0x2df010210b3,0x5d05010710bf,0x90306020510c1,0xf0704020310d1,0x270503010210d3,0x2f0303020a10d9]
private def ordinaryBlock5 : Array Nat := #[0x370502020210dd,0x7103020310e9,0x5030404021710f1,0x20a020401071183,0x191030105119b,0x2f10105119f,0x2b0702020211a5,0x17050302020211ad,0x1b0b02020211bd,0x210f010211c3,0x3060204010711cb,0x3509010211db,0x7040402020211dd,0x2705020311e1,0xf050303020711e9,0x3d0204011311ef,0x550302020211f5,0x190703020511f9,0x1d30202021285,0x907050301031287,0x1f09020202129d,0x4d07010212a3,0xb05020402020712a5,0x110d03010312ab,0x1d0206010d12af,0x150f02020212b5,0x2b0503010212c3,0x9030403020512c9,0xd070502020312cd,0x5b0302020212d5,0x110b03020312d9,0x3909010b12df,0x6905010612eb,0x4704020312f1,0x4f07010512f7,0x1307030202021385,0x23050302061389,0x38f0105138f,0x3910102139b,0x410204010213a3,0x350303020513a9,0x430204010313c7,0x705020403021113d9,0x110905010213e3,0x1d0304010213eb,0x1915010513ef,0xb020802020213f5,0xd020603010613f7,0x27020402020213fd,0x1707050107149f,0x40405020714a1,0x4b04020314b1,0x390303020514b9,0x3f0502020214bd,0x1d0703020314c9,0x2080304010314d7,0x2d05020314e1,0x1ab03010214e3,0x30a010514e7,0x2f0503010714ef,0x5f0302020214f5,0x450204010214fb,0x2b0d010514ff,0x7030702131581]
private def ordinaryBlock6 : Array Nat := #[0x1f30202021585,0x270f0102158b,0x19090301021593,0x730501071597,0x3b030302051599,0x4702040103159f,0x150903020315a9,0xb070503010315ab,0x410502020215b5,0x630302020615bd,0x1b06020315c1,0x1b103010315cf,0x18903020315d9,0x190d02020215e5,0x15050204010615e7,0x650302020215ed,0x7020604020315f1,0x1b503010215f3,0x3bd01021683,0x21030402051691,0x1fd0202021695,0x1302080102169b,0xf020603010216a3,0xd070303020b16a9,0xb090502020216ad,0x3c7010716bf,0x170b03010516c7,0x3cb010516d7,0x28102020216dd,0xf0907010516ef,0x3b0b010216fb,0x19020403020d1789,0x285020202178d,0x3d301021793,0x1f070302031799,0x9050304010a179b,0x3dd011117b7,0x3060303020e17b9,0x1b0705010217c3,0x1bf03010217cb,0x3df010517cf,0x11090302020217dd,0xf0505020317e1,0x3d0303020b17e9,0xd05020402020617f5,0x290703010217fb,0xf040401061887,0x25110102188b,0x570402031891,0x17070302020618a5,0x3eb010718af,0xb050304020718b1,0x20806020318c1,0x150d03010318db,0x9020405020718e1,0x1f050302020718ed,0x210304010218f3,0x130905010b18f7,0x3f701021983,0x19d0302031989,0x25030402051991,0x11070502020a1995,0x7103020206199d,0xb0306010619b3]
private def ordinaryBlock7 : Array Nat := #[0x730302020219b5,0x170903020319b9,0x530204010319bb,0x390503010319c7,0x130f03010219eb,0x11020404020a19f1,0x2b0703010619f7,0x4709010219fb,0xb0802031a81,0x1705020401031a83,0x1cb0301051a8f,0x670701021a93,0x2911010b1a9f,0x705030502161aa1,0x1870501021aab,0x77030202051aad,0x20a070202031abd,0x3b050301031abf,0x2a50202021ad5,0xb09030302051ae9,0x1a50302031af9,0x3040702071b81,0x4f050202021b85,0x1d30301031b87,0x49b01021b8b,0x20e030202021b8d,0x18b0501021ba3,0x1f090301021bab,0xb05030401071bb7,0x7b030202021bbd,0x20802040302111bc9,0x2b10202021bcd,0x231301021bd3,0x59020401021bdb,0x3d070202021be5,0x1d70301031be7,0xd07050301021bf3,0x51050202021bfd,0x1ad0302031c89,0x1db0301051c97,0x1b07030202021c9d,0x3b0502031ca1,0x20a0503010f1caf,0x3302040202021cb5,0x1dd0301021cbb,0x211501021ccb,0x19105010d1cd7,0xd03040302051cd9,0x1905020401021ceb,0x907030402051cf1,0x1702060202021cf5,0x3502040202021cfd,0x20c0901071d87,0x11040401031d8f,0x7f030202021d95,0x1d050402031db1,0x710701051db7,0x49030302071db9,0x4c101021dc3,0x2b030402051dd1,0x290b0202021dd5,0x4c301021ddb,0x55050202031ded,0xb02080301031def]
private def ordinaryBlock8 : Array Nat := #[0x1b70302031df9,0x1e70301051e87,0x907020601021e8b,0x4c901051e97,0x310503020d1ea9,0x50404020b1eb1,0x1507020401021ec3,0x110d05010d1ec7,0x2f090202021ecd,0x1ed0301031ecf,0x1f1701021ed3,0x3f050301021edb,0x4d101021eeb,0x1f10301061eff,0x2cf0202021f95,0x3060502031fa1,0x13110301021fa3,0x210d0202021fad,0x19020801021fb3,0x23090301031fbb,0x11090402031fd1,0x20c030302051fd9,0x1c10302031fe9,0x4e5010b1fef,0x19f0501021ffb,0x1509030202021ffd,0x1f70301022083,0x410503010c208f,0x4e90105209f,0x1b0305020d20a1,0x2db02020220a5,0x4eb010220ab,0x4f0303020520b9,0x9070304010320bf,0x13020404020520d1,0x702060303020b20e9,0x1a305010620f3,0x170f03010220fb,0x47070202022185,0x1d05020401032187,0x1f050402032191,0x33070301022193,0x4fb010221a3,0x230705010721af,0x2f0304020521b1,0x581010221bb,0x510303020521c9,0x350703010321e7,0x690204010a21f3,0x2e902020221fd,0x20a02040202022285,0x281030102228b,0x2ed0202022295,0x1a905010e22a7,0x130f03020322b9,0x250903010322c7,0x17050303021522d9,0xf0b0204010322df,0x2f0206010222e3,0x1cb03020322e9,0x7050702032381,0x2d030401022383,0x2f7020202238d,0x2f902020223a5]
private def ordinaryBlock9 : Array Nat := #[0x6b0204010323a7,0xf0d07010523ab,0x59b010223c3,0xf050304020b23d1,0x28d03010323d7,0x2b13010523e7,0xd050304010b23ef,0x1970302020523f5,0x210b03010223fb,0x230f020202249d,0x291030103249f,0x5d09010524a3,0x2d0703020324a9,0x15020603010324ab,0x310304020f24b1,0x17070204010324b7,0x5ab010b24c7,0x250705010224d3,0x5b1010524df,0x210504020624f1,0x29303010224f3,0x590303021124f9,0xf03060113258f,0x230b0301032597,0x29503010625af,0x5bd010225b3,0xf07020402020225b5,0x1d903020325b9,0x5bf010725bf,0x2060306020725c1,0x1b0704020325d1,0x11070503010325df,0x5050402020b25fd,0x1b905010b2687,0x1f11020202268d,0x1b0f03010326a7,0x19f0302020626ad,0x5cd010d26b7,0x130d05010626c3,0x41020402020226c5,0x18d07010726cf,0x902060204010626d7,0x21070302020226dd,0x550b010526e7,0x11030403020b26e9,0xb030702052781,0x23190102278b,0x4d050301022793,0x6b05020203279d,0x1504040103279f,0x6309010b27af,0x330206010227bb,0x770204010227c3,0x3d0503020327d9,0x5db010527df,0x171103010227f3,0x27020403021327f9,0x2a503010327ff,0x110705020528a1,0x1d0905010228b3,0x2ab03010228bb,0x3a502020228c5,0x1a70302020728cd,0x15070303021128d9]
private def ordinaryBlock10 : Array Nat := #[0x250b03010228eb,0x1c505010728ef,0x6f05020202298d,0x1ef0302032999,0x130b070107299f,0x18504020329b1,0x6909010529b7,0x3b102020229bd,0x2b303010529cb,0x1b1502020229d5,0x90504010329e3,0x370206010b29e7,0x71050202032a85,0x1909030202052aa5,0x1f50302032aa9,0x1b07020401032aab,0x53050301032ab7,0xd050602032ac1,0x1c90501072adf,0x2180202022ae5,0x903060202022afd,0x3f070301032aff,0x69501022b83,0x11050304020b2b91,0x7d020401052b97,0x2b0705010a2b9b,0x1b3030202022bb5,0x130306020d2bc1,0x1b0b05010b2bd7,0x1d050303020e2c89,0x2bf0301032c8f,0x3b020601022c93,0x4902040202052c95,0x33070302032c99,0x2c10301022cb3,0x2b020403020b2cb9,0x3bf0202022cbd,0x1d10501132ccf,0x3c30202022cd5,0x1907050202022ced,0x13090204010a2cef,0x37030401022d93,0x21020801072d97,0x57050301062d9f,0x3cd0202022db5,0x3105030202062dbd,0x2c70301022dc3,0x43070301062dcf,0x3d1101022dd3,0x1b0d0302032dd9,0x23030502072de1,0x7b050202032de5,0x208050303021f2df9,0x25090302032e89,0x6c301052ea7,0x6c501022eb3,0x15030602072ec1,0x110b050202032edd,0x1bf030202052f95,0x1f0f0301052f9b,0x6d101052f9f,0x2f0d0202022fa5,0x187020401022fb3,0x2d30301112fbf]
private def ordinaryBlock11 : Array Nat := #[0x2302060202022fd5,0x550502032fe1,0xd0502040302072fe9,0x2907030202052ff5,0x1902060301033087,0x2b0b0301033093,0x17070303020530c9,0x7f0502020330cd,0x4f020402020230d5,0x3315010530f7,0xf090503010b30ff,0x1c5030202023185,0x251d0102319b,0x3f102020231ad,0x9020406020a31c1,0x470703010331c7,0x19b04020331d1,0x20e09010d31d7,0x1f050303021331d9,0x21030402020231e5,0x190b0302020231fd,0xd0703040103329b,0x150b04020332b1,0x902080302020232c5,0x5040404020732d1,0x210905010232db,0x4b0503020632f9,0x570d010533a3,0x29b03020333a9,0x29050204010333ab,0x410304020533b1,0x1d070502020e33b5,0x2b070302020233ed,0x48902020233fd,0x79101023483,0x170502040202063485,0x43030402053491,0x1f07020401073497,0xf0905020334a1,0x5f0503010234a3,0x25020602020234ad,0x20c0503020334e9,0x11020803010234eb,0x790303020a3589,0x510f01023593,0x1950204010335a7,0x7a5010235ab,0x1cf0302020235ad,0x2a703020335c9,0x330d02020235d5,0x630503010335d7,0x2fb03010235fb,0x1f905010735ff,0x57020402020236a5,0x270208010736af,0x13050304020d36b1,0x7b5010536c7,0x7030603020336d9,0x4a102020236e5,0x38103010236f3,0x1bf0701023783,0x150f03020202379d,0x7c1010737a7,0x251f010537bf]
private def ordinaryBlock12 : Array Nat := #[0x1c107010537d7,0x9040403020737d9,0xb090206010737ef,0x15130302033899,0x350705010238ab,0x19d0204010238b3,0x25030402020238c5,0x18509010238f3,0xf030702053981,0x2305030302073999,0x28305010239a3,0x1d0b0302020639a5,0x7d0303020739c9,0x9070305020539e1,0xf0b0503010239f3,0x35020403020539f9,0x650502033aa1,0xd09050302063ab9,0x4b1101023acb,0x7ef01023ae3,0x49030402073af1,0x130b050202023af5,0x9030801023afb,0x7f5010d3b87,0x1e5030202023b95,0x2c10302033b99,0x5f0d01053b9f,0x73070202023ba5,0x53070301023bb3,0x7fb01053bb7,0x250f0301073bd7,0x7fd01023bdb,0x2307020401063c87,0x88701053caf,0x1a5020401033ccf,0x1b90402033cf1,0x2c90302033d89,0x2080505020c3da1,0x110f020401033dbb,0x51090202023dc5,0x330b0301033dc7,0x252101023de3,0x150802033e81,0x8a5010b3ee7,0x2309030202023ef5,0x2b0d0301033efb,0x4df0202023f85,0x7f0b01053f97,0x20e070202023f9d,0x20604040202063fa5,0x4e30202023fb5,0x3f1501023fbb,0xb0705020401113fff,0xf03040402074091,0x1d5070102409b,0x410503020202409d,0x271302020240ad,0x1830b010240b3,0x1d0904020340d1,0x3b903010340df,0x230d03020340e9,0x907030402020640fd,0x189030302074189,0x13020405020541a1]
private def ordinaryBlock13 : Array Nat := #[0x3b17010241ab,0x65020402020641c5,0x8c9010541e7,0x1b020802020241ed,0x1d050204020206428d,0xd030602020742b5,0x310903020342d9,0x3bf03010242db,0x8d7010542df,0x7d070202024395,0x3c50301034397,0x7105020343a1,0x610f010243b3,0x1ff0302020643b5,0x2723010543d7,0x590902020243dd,0x69020402020243e5,0x15070503020f43e9,0x3cd030103448f,0x310502040102449b,0x29050303021744b9,0x170d07010544e7,0x8ed010244f3,0x2b105010744ff,0x2b070402034591,0x1ab05020202459d,0x5d07030103459f,0x150b09010245a3,0x3d303010345b7,0xf0b020402020545bd,0x3d703010245db,0x15020405020b45e1,0x45050302020645ed,0x8f901024683,0x210f0302034689,0x110b05030102468b,0x306020403020746a9,0x2b0f03010346af,0x2890302020546b5,0x231702020246c5,0x410903010346d3,0x1eb07010246e3,0x3df03010346eb,0x20c0304010347a7,0x1d104020347b1,0x23020603010347bf,0x39070302020647c5,0x1b1050202024885,0x451501134897,0x907050303020d4899,0xd0b0703010248c3,0xf020805010748df,0x1990303020548f9,0x190f030202024985,0x13040402020249b5,0x3ed03010349bb,0x530b02020349c5,0x750d010249cb,0x49050302020249cd,0x191105010749d7,0x3f020403020549d9,0x1870702020249dd,0xb020a03011649df,0x2d0f03010349f7]
private def ordinaryBlock14 : Array Nat := #[0x1f50701074a87,0x290b0501024a93,0x3850302034a99,0xd07050402034ab1,0x6b0f01024ac3,0x2f03040202024b8d,0x63070301024b93,0x2d130202024b9d,0x3705020401034b9f,0x2502040402074bb1,0x4f070302034bd9,0x330305020a4be1,0x299030202024c85,0x4b05030202064cb5,0x2f0905010b4cbf,0x13020c01024ccb,0x3910302034ce9,0x9cb01074cef,0x1d07050301034d8f,0x23040401024d9b,0x9d101054d9f,0x19020a01024dc3,0x2a1030202024ddd,0x47090301034def,0x9dd01054e97,0x43020403020b4e99,0x570b0202024eb5,0x67070301034eb7,0x1ff0701024ed3,0x2d10501024eeb,0x214030202024eed,0x20c05030202024f9d,0x1307020601074fa7,0x19150302034fb9,0x1f030602074fc1,0x1c1050202024fc5,0x6509020202508d,0x5f1101025093,0x3a103020350c9,0x1b050304020750d1,0x2db05010250db,0x9f7010550e7,0x2ab0302020250f5,0x49b030106519f,0x2b090302020751bd,0x2d070204010251db,0x370208010551f7,0x2b10302020552e5,0x1f020603020352e9,0x1950702020252f5,0x1109070301055383,0x5903040106538f,0x17020405020753a1,0x4a503010353a7,0xa93010253ab,0x5f902020253d5,0x45020403020753e9,0x5fb02020253ed,0x902080502020a549d,0x15130302020254a5,0x1b07020402020254d5,0x68902020254e5,0x2f23010254eb,0x4af03010254f3]
private def ordinaryBlock15 : Array Nat := #[0x330304020202559d,0x3b503020355b9,0x110d0702020255c5,0x630304020755f1,0x4b503010256cb,0x6911010556cf,0x1b30303020d56e9,0x19b0702020356ed,0x2f505010257a3,0xf02080302020557a5,0x6a302020257cd,0x290907010557eb,0x4060204010d57f3,0x25070303020a57f9,0x3bd0302035889,0x790503020358b9,0x610206010758d7,0xacb0105599f,0x2c30302020259ad,0x4c503010259b3,0x3121010559b7,0xb02080204010559cb,0x171505010b59cf,0x1b70303020759e9,0x1ab0b010759ff,0x3b0d0301055a87,0x6b50202025a9d,0x29f0701025abb,0x4c90301025ac3,0x110702040302055ac9,0x5f0b0202035acd,0x20a0305020a5ae1,0x2d07050202025ae5,0x2810402035af1,0x1d150302035b89,0x4307030202025b9d,0xae301025bb3,0x1507030401065bc7,0x110902035c81,0x470b0301025c83,0x411b01055c87,0x1a3070202025c8d,0x2102060302035c99,0x5905030202025cad,0x29040401025cb3,0x20c070501075cb7,0x130d030302055cb9,0x1ef020401035cd7,0x18b0d01025cdb,0x4d30301055d93,0x3d1d01025da3,0x2d02040402055db1,0x4d50301035db7,0x210d030202055e85,0x1b07050302035e89,0x270d05010b5ea7,0x703040602055ec1,0x6d30202025ef5,0x2d3030202025efd,0xf050702035f81,0x4e10301055f83,0x6d70202025fa5,0xb8101025fab,0x1709050301025fb3]
private def ordinaryBlock16 : Array Nat := #[0x5d13010d5fcf,0xd0502040402075fd1,0x208030601025fdb,0x150902040202025ff5,0x19020603020202608d,0xd020a03010760b7,0xd0b0703020660d9,0x15020604020360f1,0x6e30202026195,0x3eb03020361b9,0x1910d011761bf,0x4ed03010361c7,0xb93010561ef,0x190d020401026283,0x1c5030302056289,0x70206020403020b62b9,0x2b0505020362e1,0x6eb02020262ed,0x230b0402036391,0x1f050304020d63b1,0x39d05010763f7,0x1e7050202026495,0x2e703020202649d,0xd07030402020564b5,0x7b0902020364dd,0x3a305011764ef,0x58503010365a7,0xbb3010565b7,0x730304020765d1,0x53020403020565e9,0x78502020265ed,0xbb5010265f3,0x211703010366ab,0x190506020766c1,0x6f0206010d66df,0x1b0d0204010366e7,0x1a90503010b66f3,0xb0a02036881,0x5f050302020a68c5,0x13090703010368d7,0x2f70302020269a5,0xbd3010269d3,0x20a0704020369f1,0x4705020401036a97,0x2d190202026aad,0x250d030202066ae5,0xf0502040402166af1,0x59d0301036af7,0x45110202026b8d,0x308050302036b99,0x19702040202076bdd,0x1b1050301066c87,0x4f050402066c91,0x6d030401066cb7,0x1e50901026cbb,0x4302060202026ccd,0x1b04040202026ced,0xbf101056d8f,0x1b5050301026dbb,0x77020601026de3,0x6b070302036de9,0x5af0301036e83,0xbf901056e87,0x3f03040202066ec5]
private def ordinaryBlock17 : Array Nat := #[0x23130302036ec9,0xbfd010d6ecf,0x1ab0502036ee1,0x20c070302020b6ef5,0xbff01056eff,0x2b0502040202026f8d,0xd0705030302136fc9,0x51050402036ff1,0x1509070301056ff3,0x6705030202027085,0x40803011370c7,0x170b0503010370df,0x19d020402020570e5,0x1b070304021670f1,0x69050302020270fd,0x3d0f030103718f,0x4f070302020271c5,0x7d702020271d5,0x1709020402020272bd,0x6306020372c1,0x570f02020272cd,0x790b02020272fd,0x1bb0503010a738b,0x7d0304020a7391,0x33290102739b,0x5d0705010273b3,0x41030402020273cd,0xf0b050302020273e5,0x3d505010b73ef,0x5319010273fb,0x90206030401027483,0x3d905010274ab,0x2a10204010274cb,0x1f1d03010274e3,0x61090301037587,0x271f02020275cd,0x6b050302020275d5,0x7f302020275e5,0xcab010275eb,0x47020602020275fd,0x1b0905020376a1,0x1950503020376b9,0x7f702020276c5,0x5d703010276d3,0x450d03010676df,0x5db030102779b,0x1d50b0105779f,0x5df03010377cb,0x17110204010377d7,0x2160402037891,0xf050404010c789f,0x2d1503010378cf,0x2f107010278d3,0x2f307010579a7,0x20e0304010379f7,0x4b0305020b7aa1,0x130503040202027aad,0xccb01027ac3,0xb020a0501027af3,0x231b0301027afb,0x59050402037b91,0x3f105011d7baf,0x18f090202027bb5,0xf0b0602037bc1]
private def ordinaryBlock18 : Array Nat := #[0x20804040202057c85,0x1d020c01057c8f,0x185030402157c91,0xd0b02040302057ca9,0x4d030502057da1,0x1902080302037dc9,0x197070301057dd7,0x3fb0501067ddb,0x312d01057de7,0x1513020401037eb7,0xce101027ebb,0x8ab0202027ee5,0x1c7050301037ee7,0x670d0202027efd,0x6870301037f8b,0x3b02040402077f91,0x3b3030202027fcd,0x199070301027fd3,0x19f050302037fe9,0x33040401027feb,0x29b050202020180a5,0x2b0b0402030180b1,0x1af02040202020180c5,0x150f070202020180ed,0x695030103018187,0x2db040203018191,0xcf501020181a3,0x3b9030202020181bd,0x907030403020f0181f9,0x150503040202060182e5,0xf0208020401030182f7,0x3909070102018393,0x1eb0b01050183b7,0x31130301030183ef,0x48f0501020184a3,0x591b01050184af,0x1711050202020184fd,0x1b09020402020a018585,0x1302080302020201859d,0x352d01020185cb,0x193110107018687,0x6b103010301868f,0x27020a010501869f,0xf0b0705010601878b,0x170b02040202020187a5,0xd9d01050187af,0x20e05030202060187bd,0x1890206010b0187c7,0x110703040202020187ed,0x1302060303020b0187f9,0x7f07030203018889,0x2810303020e0188a9,0x2ed0402030188d1,0x1d0d0901020189ab,0x27150302030189c9,0x3990701020189db,0x58b0302030189f9,0x1e507020202018a85,0xd0b05040203018a91,0x130d0204020202018ad5,0xd070206030102018bbb,0x17020a020202018bf5,0x3513030102018c83,0x2d030403020b018c89]
private def ordinaryBlock19 : Array Nat := #[0x151305020202018cbd,0x3a1070105018cff,0x1d0307020d018d81,0xdcf0102018d8b,0x1f0f02040103018dcf,0x4b305010d018f87,0x3f0705020203018fa5,0x4d0905010b018fc3,0x2d702040103018fcb,0x2d17030102018ffb,0x2040b0205019081,0x19020602040103019093,0x270b0502020201909d,0x1b3050302030190d9,0x4b0f030103019197,0x510b0302030191b9,0x3e9030202020191cd,0x7f050302020a0191e5,0x4b70501070191ef,0x79090301060191f7,0xd09020602020201928d,0x4bb0501020192ab,0x2100b0202020192d5,0x33150301020192e3,0x2f1f0202020193b5,0x59030502070193e1,0xe81010d01948f,0x150d020402020201949d,0x6eb0301020194a3,0x9af0202020194dd,0x1f050204030211019589,0x130905030202020195c5,0x310902040105019687,0x19d030402070196b1,0x2909030302050196c9,0x5c10302030196d9,0x392f01020197cb,0x2c7050202030197dd,0x2d0b020401030197df,0x3ff030202060197e5,0x1c70204020206019895,0xb0306030202020198ad,0x6ff0301020198b3,0x1507050204010d0198cb,0x3d0907010d0198e7,0x3930402030199f1,0x1950b0202020199fd,0x69190102019ab3,0x789030113019b83,0x3f0f030203019bc9,0x1905040106019bd7,0x9db020202019c85,0x3c1070102019c8b,0x6d0b030103019ccf,0x3c5070105019cdf,0x1a10304020a019d91,0x371d020202019d95,0x19303040105019daf,0x291103020202019db5,0x705020406020d019dc1,0x21a03020202019dcd,0xebb0105019dd7,0x330206030206019de9,0x20e0705011d019e87]
private def ordinaryBlock20 : Array Nat := #[0x2d305020202019ea5,0x250f040203019f91,0x49303020206019fa5,0x7a5030103019fff,0xec9010201a09b,0x41020603010301a0c7,0xecd010201a193,0x1b050305020701a1a1,0x2fb0204010301a1ef,0x7ab03010501a287,0x3a504020301a291,0x3a904020301a2f1,0x7b503010301a3d3,0x2df0502020201a3f5,0x1af11010501a49f,0x7b903010201a4cb,0x1ef05020301a4e1,0x4f23010201a4f3,0x21609010a01a597,0x7f0d02020301a59d,0x1b190302020201a5a5,0x37090204010201a5c3,0x7c303010b01a6a3,0xf0d0903010e01a6c7,0x3e107010501a6cb,0x1c10703010201a783,0x5d0d03010201a893,0x7cd03010f01a8b7,0xef5010201a8bb,0x18706020301a8c1,0x19090304020e01a991,0x7b17010201a9b3,0x1507020602020201a9c5,0xf0b0903020601a9e9,0x5123010b01aacf,0x1a30b02020201ab85,0xaab02020201abfd,0x7df03010601ac97,0x20802060204010301aca3,0x7e103010501ad83,0x270b0303020501ad89,0x3f0d05010701adff,0x2b1d03010301ae87,0x2a70b010201ae8b,0xf91010501aec7,0x5d1f010501aedf,0x6a103020301af89,0x411902020201afc5,0x1102080502020301b08d,0x7ef03010301b0a7,0x231705010601b0ab,0x6f1b010201b0db,0xf9f010201b0f3,0x47020603010301b0fb,0x2db09010501b1c7,0x3bf04020301b1f1,0x1b70304020501b3d1,0x3b0d0302020201b48d,0xfb5010201b4bb,0x130f0703010501b4e7,0x13020605020301b5a1,0x2b020803010301b5bb,0x75070302020601b5e5,0x1eb020402020501b5fd]
private def ordinaryBlock21 : Array Nat := #[0xb0708020301b681,0x1e10f010501b797,0x18317010201b7a3,0x2140702020201b7fd,0x110f0304010301b8af,0x51090302020201b8cd,0xfdb010501b8ef,0x312302020201b8f5,0x4d10302020501b8fd,0x2b70b010501b987,0x3850502020201b9bd,0x79070302020501b9dd,0x2d1305010b01bc87,0x1902080302020201bcad,0x2505020403020d01bcb9,0x1f3020402020201bda5,0xaff02020201bdfd,0x20c020404020501be91,0x5c705010201beb3,0x670d03010201bebb,0x73050204010301bec7,0xd05020405020b01bfa1,0xb8702020201bfd5,0x371105010d01c0a3,0x29b0503010301c0b7,0x29d0503010201c0f3,0x711102020201c1ad,0x2107050302020201c1cd,0x2db0303020501c1d9,0x8bd03010601c1df,0x45070303020501c3c9,0x3b1703010301c3ff,0x1db0703010201c59b,0x351903010301c5fb,0x4f90302020201c68d,0x5d905010701c6af,0x1b1704020301c6f1,0x1a913010501c6f7,0xf070306020a01c7c1,0x1302080204010201c7eb,0x2060a020301c881,0x2f020405020501c8a1,0x5810302020201c8dd,0x5327010501c8e7,0x1f0504010301c99f,0x38109010501c9a3,0x150b06020301c9c1,0x1850b03010301c9db,0x1c70304020701caf1,0x1a7050302020b01cafd,0x1930705010701cbff,0x7040603010201cd8b,0x7b050204010301ce83,0x38909010501ceb7,0x48704020301cf91,0x8ef03010201cfab,0x290b0702020201cfcd,0x10cb010201d083,0xbc902020201d0c5,0x1f07020403020a01d0d9,0x6d0b03020301d0e9,0x9050504010301d0eb,0x1cb0304020a01d0f1,0x1b0b0304020501d1d1]
private def ordinaryBlock22 : Array Nat := #[0x17020a03010501d1ef,0x472f010d01d1ff,0x5ff05010601d28b,0x2d040402020501d28d,0x1bd0304010201d2c3,0x2f70303020701d2c9,0x690704020301d2f1,0x7d0903020501d389,0x4b2d010201d3b3,0x1d020406020501d3c1,0x3d37010201d4ab,0x1c50b02020201d4bd,0x59b0302020601d58d,0x98703010301d5e7,0x5d0b05011101d6a7,0x31002020201d6ad,0x7d050204010601d7ef,0x75020602020201d8b5,0x3f1f02020201d8fd,0x2b0905020301d9a1,0xd0b070204010601d9c7,0x1d090304010301da8f,0x2b2103010301dabf,0x7030605020301dae1,0xd09020603010201db93,0x4d070303020501db99,0x5ab0302020701dba5,0x9a503010301dcbb,0x512b010201dcfb,0x1181010201dd93,0x187070302020201dd95,0x3a309010501ddf3,0x35110302020201de8d,0x6921010b01de97,0x5b90302020201df9d,0x2c30503010301dfaf,0x2909020402020201e1ed,0x69050303020b01e1f9,0x5c10302020201e285,0x150b020403020501e2d9,0x1e511010201e2e3,0x2b705020301e3e1,0xb03060204010201e4c3,0x4f507010201e5cb,0x21030602020201e6bd,0x170f0703010301e6d7,0x270b05020301e6e1,0x1d07050204010301e7ab,0x29d020402020701e7bd,0x11b9010501e7df,0x15050306021101e8c1,0x6cb05010201eabb,0x7ef03020301eb89,0x1b0b0304010501ebeb,0x11cf010201ebfb,0x1a3020403020501ece9,0x4b1503010301ecef,0x11d5010201ed8b,0x20a07020402020601ee9d,0x6f1302020201eead,0x5db0302020201eeb5,0x39d0303020a01efe9,0x49020802020301f0b5,0x37020405020501f0e1]
private def ordinaryBlock23 : Array Nat := #[0x770905011101f1bf,0x2d90503010201f1d3,0x19519010b01f2e7,0x1990504020301f391,0xf0b070204010301f393,0x3eb0502020201f3cd,0x6525010501f3f7,0x570404010201f4a3,0x193070302020501f4e5,0x89103020301f4e9,0x4d1d02020201f5a5,0xccd02020201f5ed,0x1b1105020301f7a1,0x230b0503020b01f7e9,0x7f0d03010301f7eb,0x18d050204010a01f89b,0x1af0705010701f9f7,0x19110d010501fabf,0x55070303020d01fad9,0x4ab0204010201fbcb,0x2b0d0303020501fbe9,0x3fd0502020201fc85,0x29170302020501fd9d,0x210050204010201fdeb,0x129b010201fdfb,0x250504010201feb3,0x1b70d02020201febd,0xaa103010201fecb,0x2d505020301fee1,0x65070502020301feed,0xaa303010301ff87,0x2b5020402020201ff8d,0x12a901020280cb,0x5d0b03020202028195,0x67110301030281d7,0x3f0702040202050281f5,0xcf70202020282fd,0x1811f010202839b,0x19b07030202020284c5,0x190d0304020a0285b1,0x12c101050286ef,0x406030401060287d7,0x12c501050288c7,0x1b090204030205028a89,0x1d0b07030203028ba9,0x1d10503020202028bd5,0x2a905030203028cb9,0x12d50105028cbf,0x1911d0102028dc3,0x1ff0304020b028dd1,0x12d70105028e97,0x2fd05030103028e9f,0x1d1705020202028fdd,0x250b05030203029099,0x1f0905030202020291a5,0x3d11030202020291ed,0x4cd0204010202928b,0x12eb010b0292d7,0x7bb0501020292e3,0x90206070203029381,0x1d03060301030293b3,0x1cf15011d0293cf,0x37090503010b0293ef,0x214070301030293fb]
private def ordinaryBlock24 : Array Nat := #[0x2313050202030294b5,0x3b50b01050295d7,0x1913050301030296d7,0x15020e0202020297fd,0x138101020298fb,0x19f09030203029999,0x1db05030202020299dd,0x470503040213029b91,0xdd5020202029bad,0x53330102029dd3,0xddd020202029e95,0x2717070102029fab,0x1df0503020202029fad,0x790b050111029fb7,0x371b030203029fc9,0x2f1102040103029fef,0x7b070204010302a0b7,0x1d306020302a0c1,0x2af0703010202a18b,0x1b90f02020202a195,0x1e1050302020602a19d,0x1d915010202a293,0x1bf17010502a2e7,0x3e90303020502a399,0x7f050303021702a3c9,0x18f0b03020302a3d9,0x13ab010502a4d7,0x3b2d02020202a58d,0xb9703010302a69f,0x453d010502a7d7,0x6eb0302020202a8c5,0xba103010302a9e7,0xba503010302aa97,0x7ff05010d02aad7,0x1b70504020302abb1,0x210b0206010b02abcf,0x9b903020302abf9,0x19f1d010502acaf,0xd07040402020202ad9d,0xb09050304010302add3,0xe9902020202b095,0x372303010202b1fb,0x5d104020302b591,0x1990d03010602b5ff,0x1c10b03010502b697,0x2f1020402020602b69d,0x13e3010202b793,0x17090208010702b7cf,0x48b0303020b02b8c9,0x8a105011302b8df,0xeb302020202b8e5,0x6d0b0302020202b99d,0x2870304010202b9bb,0x2100704020502bbf1,0x23170204010202bdb3,0x7a30302020202bdf5,0x4f2102020202befd,0x18f0f03010302bfdf,0x3b50503010202c0b3,0x39f05020302c0e1,0x35020604020302c1f1,0x39070304010302c1f3,0x55030403020502c2a9,0x1f0b050302020202c2fd]
private def ordinaryBlock25 : Array Nat := #[0x5d020802020202c38d,0x6c107010702c3b7,0xbe703010202c3e3,0x1b1050204010d02c493,0x1495010202c4a3,0x4f050304021602c4b1,0x1d0d0b02020302c4cd,0x231509010202c583,0x290f0503010202c58b,0x2ef0f010502c5d7,0x250b0304021502c6d1,0xa8303020302c6f9,0x291907010502c7af,0x1e10d02020202c7e5,0x17070404010602c7e7,0x4a10303020502c8d9,0x381020402020202c9ad,0x14a1010202c9c3,0x2f2b03010d02c9cb,0x1a50208010702c9ff,0x1e70903010302cac3,0x7bf0302020202cb9d,0x57090502020202cbdd,0x692f010202cf93,0x130f0b03010302cfe3,0xa9903020302d0a9,0x5c10204010d02d387,0x14c1010202d38b,0x310706020302d3c1,0x1b110902020202d3fd,0x7f070502020202d495,0x150907020302d581,0x1d150503010d02d5bf,0x2ed0503020302d5c9,0xf020408020502d681,0x14c7010202d68b,0xc9503010202d7d3,0x2d1f05011102d7d7,0x3f070304020b02d7f1,0x14c9010202d7fb,0x3b0b0503010302d8a7,0x3d10503010202d8e3,0x431f03010502d9ab,0x150d070302020202d9ed,0x7e10302020202da85,0x2f030602020202dbd5,0x69d04020302dcf1,0x4502060302020202dd9d,0x6f0d05010702dda7,0x590f0302020502def5,0x14df010202df8b,0x98105010b02e187,0x19b0f03010302e1cb,0x63090204010602e29f,0x290b0304020502e3f1,0x78307010702e49f,0x1e117010202e4db,0x4f090303020502e4e9,0xd070307020a02e581,0x6f1303010502e5c3,0x1ab0b03020502e7f9,0x6d05020402020202e9b5,0x3502060204010302ea8f,0xd0b070503010302eacb]
private def ordinaryBlock26 : Array Nat := #[0x450b0303021d02eb99,0x99b05010b02ebaf,0x1f02080204010202ed9b,0x2b1704020302edb1,0xf090705020302ede1,0x20e0404010202ede3,0x2f090304020502ef91,0x1f30705010702f087,0x158f010202f1eb,0x905030405021102f3a1,0x208050402020a02f48d,0x27070305020a02f4e1,0x392903010302f4ff,0x2cf0304020702f5f1,0x5bf0502020202f6ed,0x6cb04020302f791,0x6b0306020702f8c1,0x3fb0503010602f98f,0x19150f010202f9ab,0xf0b020802020202fa9d,0x1930b05010202faeb,0x6d304020302fbd1,0x3f150302020202fcdd,0xb040603010302fcef,0x670d0302020202fcf5,0x1f110503020302fcf9,0x4f1d03010202fd93,0x5c90502020202fdb5,0xf0b090204010202fe8b,0x2d70304021302fef1,0x9c705010d02ff87,0x1a907040203038091,0x551b0301030380ff,0x5950901020382f3,0x2b9030401030383db,0x11050304040211038491,0x29150901020384fb,0x2d02060303020d038589,0x4ab070202020387ad,0x371d0501020388f3,0x2a305030202020389a5,0x2d302060102038bdb,0x20a070503020202038d85,0x8d103020202038dcd,0x2f0b09020202038ddd,0x15d10102039083,0x15d701050391cf,0x2d1505020202039285,0x18d2901020392d3,0x7d070303020a0392f9,0xf0b070503010703959f,0x5d1903010b0395c3,0x8e30302020d0397dd,0x15e501050397ff,0xda70301020399a3,0x1f90f020202039aa5,0xda9030103039ad7,0x750f05010d039b97,0x310d050203039ca1,0x1db09030203039d99,0x6bd02040103039da7,0x4d0506020303a1c1,0x6c70204010303a1e7,0x2990903010303a297]
private def ordinaryBlock27 : Array Nat := #[0x651105010d03a2d7,0x2f50304020503a2f1,0x23090504020303a3b1,0x1685010503a497,0x19527010203a4bb,0x1f90b03010203a58b,0x15070306010203a7eb,0x9830302020503a885,0x251709010203aa8b,0x68d0502020a03aab5,0xbdd03020303aad9,0x5943010503abef,0x690f0302020203ada5,0x2cb0703020603ae89,0x1e71b010503aed7,0x371b0302020203afad,0x130d0704020303afb1,0x3ad0703010603b0e7,0x510b0303020e03b4a9,0x410d0303020503b4d9,0x16af010203b5c3,0xd0902060302020703b6a5,0x6e70204010303b6f3,0x530b0303020503b999,0xdf103010603b99f,0x1f3070302020503b9d5,0x16bf010503bbe7,0x7b31010203bc8b,0x3d0706020503bcc1,0x5502060302020603bfd5,0x1c71f010203c083,0x1cd0d03010203c0d3,0x119f02020203c4bd,0x450b0503010c03c5ff,0x5d110302020f03c6fd,0x38d0304020503c8b1,0x1b9050303020d03c8c9,0x19b1702020203cb85,0x6f0705020303cca1,0x351907010203cdf3,0x3a311010203cffb,0x2e30703020303d099,0x2f070305021103d3a1,0x6c90502020203d4cd,0x2b70903010303d5df,0x9df0302020603d5e5,0x490307020703d781,0x1ff070302020503d7ed,0x4c105020303d8a1,0x5b0f04020303d8d1,0x5850702020203d8dd,0x450d0303020503daf9,0x19d0f03020303dc99,0x1709020603010303dcfb,0x8e907010503dea7,0x5b30b010203dee3,0x5030c021103e081,0x43170302020203e295,0x1b130206010703e78f,0x4d0d09010603e7fb,0x61110302020203e9bd,0x53130302020203ec8d,0x4d070304010303ed97,0x2d515010203edcb]
private def ordinaryBlock28 : Array Nat := #[0x3c70902020203eed5,0x48b0f010203eef3,0x1d5030402020203efa5,0x4707050302020203efbd,0x3df0703010503efe7,0xee103010303f0f7,0x491307010503f1ff,0x7d0b04020303f2f1,0x3f2303020303f3b9,0xa930302020203f3fd,0x1931b02020203f59d,0x1d9030402020203f9b5,0x2b190502020203fa8d,0x1c51502020203fad5,0x2cb0903010603faef,0x3507050204010a03fafb,0x430b020402020503fc9d,0x2ff0703020303fce9,0xeff03010203fdb3,0x33040403020b03ffa9,0x3eb0703010703ffc7,0x1c307020401030480ef,0x65270202020484fd,0x17cb010d0486b7,0x183070503010704888b,0x13020e030203048be9,0x2160705010e048dc7,0x1b1290102048deb,0x39703040103048ef7,0x170f03050217048fa1,0x491b05010b048fb7,0x1f1b05030107049693,0x59f05030102049883,0x12d30202020498bd,0x19f07030302050498e9,0x5a1050301030499b7,0x2831d0105049aa7,0x5f50b0107049cf7,0x2851d0102049edb,0x20a020406020504a0c1,0x1951103020304a0e9,0x8e704020304a1b1,0x551104020304a591,0x31020a03010504a697,0xdab03020304a6b9,0x572303010304a7ef,0x430d0503010304a9eb,0x2f0f0703010604aaef,0x1c50d03020304abd9,0x1913050302020604adad,0x2080604010b04ae93,0x2707020404021304af91,0x5e10702020204afad,0x4f90d010204b1a3,0x39f0703020304b1a9,0x28f1d010504b4df,0xaff0302020204b9f5,0x1893010504bba7,0x18b070503010304bccb,0x7dd0502020204bdcd,0xb850302020204bded,0x2b150503010304bdff,0x79509010204becb,0x6db0303021304bf89]
private def ordinaryBlock29 : Array Nat := #[0x230f06020304c3c1,0x18ab010704c4a7,0x6b1703020304c4b9,0x2ef0d02020204c6e5,0x109103010304c6ff,0x3f0b0902020204c9b5,0x4f1020402020204cafd,0x13af02020204cb8d,0x29170702020204ceed,0x1b72b010204cfa3,0x450d0503010b04d1d7,0x671f03010504d1e3,0x183050304020704d2b1,0x17030803010204d2f3,0x1a10b07010204d3e3,0x7f1903010204d5db,0x21150703010704d893,0x3d2305010704dd9f,0x19f0f05010e04df8f,0x199020603020704dfe9,0x18d1010204e0ab,0xbb30302020204e0c5,0x1831903010304e19f,0x1e723010204e2fb,0xbbb0302020504e885,0x4b020a02020204e8ad,0x271b0b010204ec93,0x5ef0503010204ecb3,0x3b1050302020204ee85,0x285030402020204efc5,0x1bd0505020304efe1,0x7d909010204f293,0xbcb0302020604f295,0xeb903020304f599,0x5fd0503010204f5e3,0x412105010704f7bf,0x10d103010304f7df,0x230f0705010204f9eb,0x6870503010c04fbb3,0x5dd05020304fda1,0xb070206020402020204ffed,0xecb030203058199,0x130f02060301020585db,0x1983010d0586ef,0x1b11070302020e058985,0x510b0204020205058ebd,0x2b711020202058ee5,0x5eb050203058fa1,0x2d020c0301020591c3,0x270903040202020592fd,0x5d02060402030593b1,0x4f9050302030594a9,0x1fd05030302070598d9,0xf0705070206059981,0x7c503030211059af9,0x3b070304020206059bb5,0x3080306010e059df7,0xd9505010b059fe7,0x37250302020205a08d,0x3ab0903010305a1f7,0x19bd010205a8ab,0x19c3010205ab93,0xf020409020505ac81,0x21150304020505adf1]
private def ordinaryBlock30 : Array Nat := #[0x452105011d05aee7,0x510f0b010205b2eb,0x1d1911010205b4c3,0x633102020205b695,0x4cb11011705b6d7,0x187090303020705b789,0x11bd03010205b893,0x9d90204010205bae3,0x4d2503020305bba9,0xdcb05010705bfd7,0x43040403020a05bfd9,0x271f0303020505c1c9,0x9e10204010205c28b,0x371d0204010205c39b,0x49d0b02020205c3a5,0x1b531010b05c3e7,0x3b70903010305c3fb,0x7f50303020505c4c9,0x11d103010605c5c7,0x19ef010b05c8bf,0x7850702020205c8f5,0xd070308021705ca81,0x431d07010505cac7,0x3b130702020205cced,0x110f070503010205ccfb,0x2307030403020505d0c9,0x1107020406020505d4c1,0x14fd02020205d795,0x6b905020305d7a1,0x11f103010b05de8f,0x1f0206020403020705e9a9,0x150f0404010305e9bb,0x3870504020305e9d1,0x1b17050302020205e9e5,0x2105040402020205eadd,0x431b04020305eb91,0x19f0b0204010205ebdb,0x8e709010205edf3,0x21170902020205eeb5,0x6cd05020305f0e1,0x612703010305f3bf,0x1aa7010205f4bb,0x5a50703010305f5d3,0x1aab010205f7a3,0x1973d010205f883,0x8ab0303020705f8d9,0x1ab3010205f9f3,0x3f030603010205ffcb,0x5ad07030103068093,0x3a50f02020206828d,0xea505010d068397,0x4907050204010c0684df,0x3e70602030686c1,0x15b90202020686e5,0x130f0502040202070686ed,0x5309020601070689df,0x3f3d030115068bef,0x1095030203068bf9,0x45070305020b068ea1,0xd8103020202069085,0x6bf0d01020690b3,0xd83030202060692bd,0x69f02040202020692d5,0x29110503020206069385]
private def ordinaryBlock31 : Array Nat := #[0x511d030202020694dd,0xd870302020206969d,0x4bd030401030697ef,0xec5050102069b8b,0x8d303030205069bc9,0x47020c020202069dbd,0x5fd0f0102069ddb,0x6cf0d010506a1f7,0x8db0303020506a389,0x35030603020706a4d9,0x5505030402020606a5e5,0x18f020405020506a7e1,0x3ed0903010506a7ff,0x5d190302020606ab85,0x1c10d0302020506ab9d,0x12db03010206ac9b,0x7b2f02020206aef5,0x1871505010b06b097,0x18b02060302020206b1fd,0x28d1103010206b4bb,0x199050304010306b4c7,0x1af3010506b6af,0x1a9050304021106b791,0x150d020603020306b7b9,0xae70204010206b89b,0x2f09030402020606ba85,0x2bb0f03010506bbb3,0xedf05010206bbf3,0x2d50b03020506bbf9,0x7f0f0204010206befb,0x3f130702020506bf85,0x6c1020402020606bfd5,0xa930502020206c1a5,0x15f702020206c2e5,0x15fd02020206c3c5,0x31110304020706c4d1,0x190d0907010606c6cb,0x2b0d0504020306c7b1,0x7cd0503010306ca8f,0x6f10d010b06cec7,0x5e50703010c06d2eb,0x9d309010206d2fb,0x550b0902020306d5c5,0x2f190503010306d79f,0x1e32f010506dce7,0x1992702020206df8d,0xd0b030602020206dfa5,0x310f050302020206dff5,0x2a3090302020206e19d,0x139b03010306e497,0x250d0208010506e887,0x16ad02020206e9fd,0x13a903010506eccf,0xf9b05010606efbb,0x552105010206f0b3,0x5107050204010206f183,0x16b702020206f1ed,0x21130903010506f29f,0xcdd07010706f2c7,0x118503020306f689,0x6b3b02020206f6ad,0x110f0b0502020b06f7d5,0xfa505010606fdc3,0x1b030a010206fea3]
private def ordinaryBlock32 : Array Nat := #[0xfab05010d06ffef,0x13bf03010607819f,0x4c90503020202078995,0xfbb0501060789db,0x1cd350102078a8b,0x4cb0503020207078a8d,0x3d70b030102078a93,0x79110204010d0793ab,0x11a90302030794e9,0x89105030106079687,0x39f11020202079a95,0x1950b03030211079be9,0x710905030206079cd9,0xbbd02040102079cf3,0x190210030203079d89,0xc9f040203079f91,0x1f71303010207a0bb,0x11bf03020307a2d9,0x490f0503020307a499,0x18b0f0204010307a4bf,0x19f2902020207a585,0x13e503010207a68b,0x1ab050304010207a6bb,0x8a10503010307aa9b,0xd9907010207afcb,0x3c7070302020207b0ad,0x48517010207b2b3,0x2b9090302020607b3dd,0x8e10702020207b595,0x4d0b0703020507b5e9,0x1eb1d02020207b6a5,0x3b05030403020707b9b9,0x16f902020207b9d5,0x1b130208010707badf,0x1ff0d05010707baf7,0x2100d0502020207bef5,0x3850b03020307c4b9,0x651f05010207c4e3,0x9ad0b010507c587,0x285070303021e07c9f9,0x88905020307caa1,0x6c30703010607cc9f,0x531b04020307ccf1,0x1b70b0502020207ccfd,0x311b0503010207d1cb,0x109b05010b07d49f,0x18d2f02020207d5e5,0xb0902080204010507d9af,0x1dd0b04020307dab1,0x2b91103010307dee7,0xdd307010207deeb,0x14a503010207df8b,0x1d91f02020207e08d,0x1c8d010507e3ff,0xee70302020207e5b5,0x510d0703010307e6bf,0x1a92902020207e9bd,0x71050305020707f0e1,0x5909050302020207f7e5,0x3870905010708819f,0x193090502030881e1,0x2ef05030302070884b9,0x17c50202020886dd,0x3fb1901020886e3]
private def ordinaryBlock33 : Array Nat := #[0xc95020401070886f7,0x19d090503010b0889eb,0x1cad01020889fb,0x2d0f0703020206088af5,0x17110b03020206088d95,0x1b1130501020894bb,0x10cd0501060895b3,0x4b2107010d089bef,0x2e915020202089d85,0x14e503010208a283,0x2cf0d03020308a3a9,0x2d325010508a4bf,0x231f0703010208a4eb,0x49d0b03010308a4f7,0x14e903010208a5b3,0x3f31b010208a7cb,0x7d170302020208a8f5,0x370b0208010708a8ff,0xcb70204010208ab9b,0x2cf1103010308b2f3,0x19b130302020208b7ad,0x14f303010308b8cf,0x12db03020308baf9,0x18507050302020208be8d,0x19070504010508c1db,0x4d50705010708c1f7,0x1bd070503020f08c3c9,0x3ab030402020208cee5,0x6ab0206010b08d6c7,0x1a30d0502020208dea5,0x1e31303020308e1f9,0x1ced010208e2d3,0x9b70503010608e3af,0x7709020308e481,0x119505010708e5c7,0x65150502020208e8cd,0x3ad0905010208edc3,0x1990d09010508f0cf,0x9fd0702020208f0ed,0x1bd2902020208f2ad,0x6a30b02020208f2dd,0x7910902020208f8ad,0x1cf7010208fb9b,0x3ed1d010208fee3,0x13990302030981e9,0x3f1d030302070982b9,0x15b30301130985b3,0x4e9020403020a0988b9,0x9d50503010f0989e7,0x17150b050107098cf7,0x19d1503020202098db5,0xbdf09010b0995df,0x8c502040202050996e5,0x15bf0301020997fb,0x11c90501060998d3,0x110b0702040302050999a9,0x20a0705020402020609a78d,0xba30303020709a8a9,0x189090503020309a8e9,0x38b070204010309aa87,0x13c703020309b5c9,0x3a1050303020b09b8b9,0x1da3010509babf,0x6b3503010309bbef]
private def ordinaryBlock34 : Array Nat := #[0x21c070302020509bdb5,0xcc70502020709c1d5,0x10b90302020209c3cd,0x3f110b02020209c885,0x77150204010309c8ff,0x19170b03020309d0c9,0xcd30502020209d3bd,0x1e507020402020609daa5,0x38525010209dad3,0x15ed03010309dae7,0x1991905010209de83,0x59d0705010709dfb7,0xd02080306020a09e1c1,0x8d10f010b09eb87,0x654f02020209ebd5,0x110b05030402020609edb5,0x1d3070503020309ee99,0x2f9020404020509f691,0x33110705010209f6b3,0x4d02080502020209fecd,0x68d050302020b09ff9d,0xae5070202050a819d,0x14890302030a81d9,0x28d03040302050a8499,0x169f0301030a868f,0x1df05030401030a8d87,0x7f1090202020a8ef5,0x2eb0f0302030a8fc9,0x4113070301020a97d3,0x10f1030202020a9a9d,0x20c09050204010b0a9b8f,0x5890f0202020a9c85,0x110b07050402030a9c91,0x8a1070301060aa1bf,0x2f702060301020aa483,0x1de501020aa6e3,0x512b030202020aaddd,0x1f9190301050ab083,0x2102100302030ab399,0xbff030302050ab3e9,0x4c305020401020ab8d3,0x2a702060302030abb89,0x2c305020402020a0abc95,0x1b9210301060ac2ef,0x6517050202020ac385,0x14bb0302030ac489,0x6b305030202020ac5c5,0x51020a0302030ac9d9,0x7909070302030ad1f9,0x2e12d01020ad383,0x3119090202020ad78d,0xc91030302070ad899,0x3d11050302020a0ad99d,0xae1050301020ad9bb,0x4970d0301030adbb7,0x19c90202020adecd,0x3ad2501020ae4eb,0x431f030302070ae5a9,0x16d90301030ae6ef,0x1d1150501020ae6f3,0x11bb030202050aefc5,0x16e50301060af387,0x4d370501020af483,0x17150b030202050af5f5]
private def ordinaryBlock35 : Array Nat := #[0x5d0d020601070af997,0x3b10d0302030b81f9,0x14e50302030b82d9,0x5d0b090301030b86af,0x16ed0301020b87e3,0x799030401020b898b,0x1302080702030b8d81,0xbf50b01020b90c3,0x6125030202060b91ed,0x1ead01050b958f,0x8e7070301030b97cf,0x16ff0301030ba4c7,0xc810b01050ba7d7,0x7a9030401050baf87,0x17870301030bb2e7,0x1a8b0202020bb78d,0x1a8d0202020bbcc5,0x1d109050301030bc08f,0x1a3070602060bc1c1,0x2c1020603020f0bc7d9,0x981070301030bcae7,0x179d0301070bcf83,0x1285030202020bd1cd,0x4d19070202020bd9e5,0x1916f01020be493,0x1f1307020401050be8ff,0x6fd05030202020be9cd,0x1aad0202020bf2f5,0x1b07040403020b0bf3e9,0xca70b01110bf88f,0x1e50b030302050c8289,0x1ac10202020c83fd,0x1ee301020c849b,0x1ee501050c86af,0x750d070301030c8993,0x1eeb01020c8dcb,0x4d0903040202020c8dfd,0x1eef01050c93bf,0x1bd02060402030c97b1,0x2140d0701070c9bdf,0x1ef901050ca0e7,0x110b07030502110ca1e1,0x79b05030202020ca7bd,0x612f0501070caaaf,0x4bf03040202020cb1b5,0xec3050202020cb4f5,0x15c90302030cb789,0x110905040401020cc183,0xaf70d01050cc597,0x17df0301030ccafb,0x48507020401030ccbb7,0x9cf070301020cd2d3,0x391f02040202050cd8e5,0x2cd070503010c0cd9ef,0x610d030401020cdc83,0x5e7050402030cded1,0x1aed0202020ce58d,0x189330301020ceaeb,0x1faf01020ceef3,0x5b21020401020cf38b,0x7bd05030202020cf69d,0x1fb701050cf7e7,0x110f050401060cfb9f,0x11d50701050cfbc7]
private def ordinaryBlock36 : Array Nat := #[0x5b505020401030d838f,0x1f9150501020d89c3,0x1a52d0301030d8cef,0x2890b0901060d8e83,0x1fcb01020d8ee3,0x18915050202030d90e5,0x6b0b090301030d92bf,0x6dd070501020d93eb,0x2120d030302050d9699,0x2ff150301030d99ff,0x491f0b01020d9a9b,0x5b0b070302020e0da1dd,0x889070302030da1f9,0xd810b011d0da2df,0x183030801050da2f7,0x45230303020a0da899,0x4d39030202020daac5,0x73330302030daed9,0x450208050301060daf97,0xeb70901020dbdbb,0x19f05030402020a0dbdbd,0x49330701070dc6af,0x8d90b0202020dc7f5,0x108f020401020dcff3,0x3c50b030202020dd2bd,0x1b130502040202060dd9cd,0x510f090301020dd9d3,0x5f9070302020a0ddce5,0x1feb01050ddef7,0xaef0f01020de393,0x7f0b070302030de8e9,0x3cd0b030202020deaed,0x59902060202020decd5,0x1ff901020decdb,0x3db0f0302030decf9,0x1fd110701020df7cb,0x7af090301030df9cf,0x208101050dffdf,0x4923030302170e83d9,0x2bb150302030e87f9,0x8f10b0202020e8c95,0x5523050202020e9cbd,0x4ef070402030e9ed1,0x1bc70202020ea1c5,0x4cd05030302110ea399,0x2d1130302060ea4e9,0x633505010b0eb2df,0x19020e050202020ebbb5,0x795d0202020eca85,0x20a901020eca8b,0x1f94f01050ecbef,0x2d170b0301030ecfb3,0x4f90f0301020ed9f3,0x1bd020a0202020edeed,0x291705020401020eeb93,0x15a905010d0ef1c7,0x187530202020ef295,0x10d7020401030ef79f,0x2b1707030202060efe9d,0x7b9070501020f808b,0x2f1070502030f8aa1,0x3b70502040202060f8ae5,0x49d2701050f8bb7,0x530f020403020d0f8eb9]
private def ordinaryBlock37 : Array Nat := #[0x9d70206010b0f949f,0x198b0301050f9aa7,0x8f7070302030f9df9,0x7a11701020fa7a3,0x1bfd0202020fb4dd,0xb9d050302030fbca9,0xee50303020d0fc8c9,0x352d0503010d0fd3d7,0x5872101020fd8e3,0x2b907050302030fdaa9,0x37270d01020fe1fb,0xb8b070301030fe69f,0x1c32d0301070feb83,0x2b102080301020fec93,0x1307050802030fee81,0x14c1030202020ff2bd,0x9df0b0202020ff3dd,0x590d0b0301030ff8e7,0x18f0b070302030ff9e9,0x1c96701020ffadb,0x4bd07050202031084fd,0x20fd0102108dbb,0x15f705010210a6fb,0x27130b05011110ab97,0x2d05040403021310b4f9,0x7c30f02020210ba85,0x2191010210ba8b,0x10d30502020210c0fd,0x25020c0303020510cb89,0x169905010210d383,0x1a97f010210d5a3,0x9c50703020310d5d9,0x2d72502020210d9dd,0x1d1050305020e10dda1,0x330f020404020510eef1,0x19fb03010310f8bf,0x1cd0f0b010210fceb,0x3a93701021182bb,0x21b50102118793,0x70406060203118bc1,0x3bb330107119fe7,0x4ef0d03020311a599,0x11f70204010311a5a7,0x1cdf02020211abbd,0xb050704010311ad97,0xa870304010311b0c7,0x1ce502020211b8cd,0x1d020c020402020711b9fd,0x39b0705020311bae1,0x9d313010b11c3b7,0x21bd010211c3f3,0x9b5050302020211c4ed,0x21c3010211c883,0x190b05030402020211c8cd,0x7870903020311c8e9,0x9d913010211cbcb,0x35170f02020211d6e5,0x3f15020403020511eca9,0x1b07050402020611eddd,0xe9b0503010311f4b7,0x51410302020511fb85,0x11ab0502020211fbc5,0x68f03040202021280a5,0x631b050301031283f3]
private def ordinaryBlock38 : Array Nat := #[0x4e1290105128887,0x432705030106128987,0x7d1107030102128cf3,0x110f0d050302031291c9,0x1913030601021292a3,0x687090501021299e3,0x3b020803040106129ff7,0x1b9090703020512a7d9,0x18b703020312a8e9,0x10990303020712ace9,0x9e3050302020212b2c5,0x332d020402020212b5dd,0x6c30d03010212b993,0x9a906020312b9c1,0x1fb030404020512bdf1,0xe8305020312c4e1,0x1ad303010212c6a3,0x4cf0b0302020e12c9e5,0x3972302020212ccf5,0xac30304010612d2c7,0xfd10b010712d9b7,0x2115070303020512e0c9,0xbf50902020212eadd,0x1af0f0204020206138a8d,0x390502040602071394c1,0x1cb0f0503010313b0b3,0xcb90703010313bedf,0x5eb23010213c293,0xdbb020402020213c595,0x1aff03010213cd8b,0x12f90204010313cea7,0x3d0b020802020313e08d,0x1b307020602020213e485,0x3a50306010613e59b,0x714703020313ead9,0x1b0705030403021313ebd9,0xd040803020313f789,0x7d190b010a13fcdf,0x1587070105148fd7,0x17c7050102149393,0x9e309030103149dff,0x3d330b010514adbf,0x6851502020214beb5,0x189020a03020314c099,0x710406010214c2fb,0x330d020802020214c595,0x10f90303020b14cbd9,0x1de302020214cbf5,0x1baf03010314d797,0x22cd010214e6b3,0x1813905010a14e9b3,0x4a70306020514f2c1,0x22d3010214f693,0x19af03020314f999,0x1c509050302020a1588dd,0xbab030401021597b3,0x2eb0506020315a7c1,0x1c52505010215b1cb,0x2b955010215b6d3,0x1e90b0703010315b6e7,0x17f905010b15c1ff,0x530b020603010315c5b7,0x29020a0503020315c8a9,0x12f50502020215cad5]
private def ordinaryBlock39 : Array Nat := #[0x5d020c05010715e1ef,0x2cd05020403020715e399,0x4f1b0304020515e5d1,0x2af0d0303020715f899,0x183070404010315f8b7,0x1e9502020215fee5,0x6fd070402031689b1,0x392b070301031689bf,0x12ad090105168bef,0x7c70d03010316948b,0x1d90f050203169da1,0x14810204010316a19b,0x1a51f04020316a7b1,0xe8f0f010516aacf,0x55050307020716b181,0x1e14502020216b8f5,0x1bf230302020216bcc5,0x197110703010716cabb,0xcc30304020d16d1d1,0x1eb502020216d285,0x1850d0903010316d5b7,0x14fb04020316d7b1,0x3d507020402020516e7d5,0xbb113010216f8db,0x23a50102178383,0x2952b0301021787b3,0x19902080502020217a2a5,0x99b19010517a3c7,0x3d1b0705010d17aabf,0x1a1110503020617c3c9,0x1ed502020217d6cd,0x1ca503010217f0b3,0x5830b07010717f5a7,0x7d5030402020217f7d5,0x570d05030302071883f9,0x3f9190301031890bb,0xf8702040202061893e5,0x23cb010518a6ff,0x9ef0b03010218a88b,0x49b1105010718a9ff,0x1f8102020218d2f5,0x15c104020318d3b1,0x8cf0305020b18e5a1,0x7107030403020d18e9c9,0xadb0705010718efaf,0xdb511010218f193,0xcb10304010318faef,0x4fd0306020718fcc1,0x35030605020f1992e1,0x391b090302031996a9,0x9cb0703020205199c8d,0x29151103020319b589,0x37210903010219b793,0x4711050303020d19b7f9,0x4d3070503010319bbf7,0x10bf05020319bce1,0x1d09050404010b19c7d3,0x10f50503010319d3eb,0xb090208050302020219d4c5,0x199f05010219d6fb,0x1fb102020219e0ed,0x14a30502020219e1fd,0x1d0306020403020d19e8d9,0x23fb010519efcf]
private def ordinaryBlock40 : Array Nat := #[0x5b3109010219f5db,0x734905010d19fbff,0x3f130704020319fc91,0x1b090206020402021219fde5,0x1f70b030402071a81d1,0x13cd0901021a8aab,0x230b0503040202021a91bd,0x1b7190901061aafbb,0x119b050301031ababf,0x6b10f0302031ac5b9,0x5ff040401021acba3,0x6a7090701021ad0bb,0x6dd2701021ad7e3,0xaa5050402061adbb1,0x19c50501061adc8b,0x3ed07050302031ae3e9,0x4b3050304020d1ae991,0x4137050301031aebdb,0x7713030401031aedef,0x2dd1f0302031af1d9,0xbcf090301051afa87,0x285110b01021afcc3,0x4c10b020401021afdab,0x19d50501071afdaf,0x24ab01111b8cdf,0x3f11d0301031b96df,0x1b105040202061bacdd,0x1fe90202021bb2bd,0x19e30501071bb593,0x24b901051bbdef,0xadd0b0301051bdeeb,0xd85030401031be1bb,0x5b50306020a1be4c1,0x5d05030404020d1be8d1,0x1ab1d0901071bfacf,0x7719050302031c90a9,0x7eb150202021c9ac5,0x4eb070502031ca4e1,0x150b02040702071cab81,0x2cf6501021caddb,0x1b020c0602031cb1c1,0x1daf0301031cd1e3,0x5321090202021cd6f5,0x7ab0d0302051cd989,0x209b0202021cf3cd,0x6ed02060301031d81d7,0x110f0d0602031d82c1,0x1b11b030302071d84e9,0x13e10303020b1d88c9,0xfe3050302031d8df9,0x2a30b090202021da5a5,0x8cb0f0301031dadc7,0x7fd07020401031db1a7,0x27130b020401031db48f,0x1ff018701051dc9ff,0x1dc70301021dccfb,0x187690301031ddf87,0x24f101021de4ab,0x12e7070202021de8fd,0xeeb1101021df883,0x1087050302031dfcc9,0x3a70f050202021e96ad,0xfcf070301061e98ff,0x35020a050302031eb6d9]
private def ordinaryBlock41 : Array Nat := #[0x4f31050301031edd87,0x1b33905010d1ee6df,0x190f0b020601111ef3ef,0x1ed310302031ef6e9,0x5709050304021c1f8cd1,0x20ed0202021f95d5,0x16c1020401021f9deb,0x63210f01021fab8b,0x259101051fb1c7,0x259301021fb4d3,0xfc9090202021fb5c5,0x2ad02080302021f1fbcdd,0x15dd050202021fbe95,0x1b0b09070302020f1fc3a5,0x1a335030202021fe1a5,0x6b10b0701051fe3ff,0x3f0d0b020401031fe79f,0x8af0702031fef81,0xb831b0111208b97,0x4cd0503040103208f97,0x7c71702020220938d,0x2890b030401052096e3,0x5d5070503010c20a883,0x2ff0f0303020b20af99,0x3d13020404020520afb1,0x2af3303010320caff,0x1513090304010320cbf7,0x1935103020320ccf9,0x1e9103010320e3f7,0xf0702060404010320f09b,0x25b5010b20f497,0x2bd020406020720f8c1,0x1c90905020401072186db,0x2660501022191ab,0x1e9b0301032193a3,0x1bf05030403020e219489,0x3d1b020602020221aab5,0x1d1b0d04020521c6d1,0x4bb020803010521ce87,0x1ab7f02020221d1b5,0x1930f0b03010521ded3,0x1f34103010321e1f7,0x3af07050302020221eec5,0x1cd3030203228b89,0xdeb0503020202229ead,0x2b09040403020f22afa9,0x371d0704020322b0b1,0x891020404020b22b6d1,0x3d0f0b0204010522bba3,0x15d509010522bfff,0x2d0b090304020f22e2f1,0x5d190903010522ecd7,0x1ce903020322fae9,0x1cd0d050302020a2386b5,0x25e5010d2387e7,0xee903040103238ff7,0x25ed01022391d3,0x11d30f010b2394f7,0x78f1303010223a59b,0x1b14903020323abc9,0x15e909010223b4c3,0x5a507020402020223c1ed,0x15ef09010623d1b3,0x1f71b0502020223ecf5]
private def ordinaryBlock42 : Array Nat := #[0x11ad0503020323fbb9,0x5b915030203248599,0x2681010524908f,0xac90b0302032491c9,0x6d0204080207249281,0xfa70b02020224a8dd,0x5910f07010224a8e3,0x6d3020802020224aab5,0x268b010524b3c7,0x6b1913011724b78f,0x2313020c010224bfa3,0x1a10d070302020524c2bd,0x10d90902020224c7bd,0x17cd0204010224d1db,0x1d8f03020324d8e9,0x69430204010324e6e7,0xe9d1501022586c3,0x5d050204060216258bc1,0x57021203011325b1e7,0xde70903010325c0ff,0x1b317020402020225d28d,0x14cd0702020225d7d5,0x2620302020225deed,0x73550302020525f4cd,0x178b05020202268885,0x3f70b05030106268e87,0x13930d010b269ed7,0x228902020226a3fd,0x1fa503010326abef,0x7e50d05010226b3b3,0x2ed020406020b26b6c1,0xf970703020326b6e9,0x13dd05020326bfa1,0x4f19050204010d26fba3,0x1db190b0102278d9b,0x18e90402032797b1,0x19f907010b27af9f,0x26c5010227d5b3,0x3854102020227d9ed,0x690206030402020227dbcd,0x8e1020603010227dce3,0x3f270705010727debf,0xaf3090501072893f7,0xdef070501072896a3,0xffd03040103289c93,0x1fd903010228aceb,0x3d0d090702020228cb8d,0x5b2f0f01062989fb,0x199250b010729ae87,0xaeb1302020229e095,0x1f76b02020229eda5,0x1df103020329efb9,0x10e30206010229efe3,0x18c5020401022a8cf3,0xec70d0202022aa0d5,0x7a50d030202022abfbd,0x8f90b030202052ad59d,0x19d110f0202022ae495,0x5e9250202022ae7ad,0x2115030702052aef81,0x150f0206030402172b91f1,0x20950301032b9cff,0xc9b030502072ba8e1,0x4b7030702072be181]
private def ordinaryBlock43 : Array Nat := #[0x1c929020401032befa7,0x3850f0502032c86a1,0x10f10b0202022c9ca5,0x4b2d030401032ccbc7,0xec302040302172cd889,0x11df030402072cec91,0x279f01022cf1eb,0xbd1090501072cfed7,0x12ed070301022d91fb,0x10e1030401052d97bf,0x1d8905010d2dc5f7,0x21e0d050202032debd5,0x29b0d030401032e808f,0x16d10b01052e888f,0x631102040402072ea5b1,0x23ab0202022ebc8d,0x1d5210901052ec0c7,0x1183030401022ed5ab,0x1b970701022ee693,0x98d070303020b2f89d9,0x6e9190301032f8cf7,0x2e5020a0301022f8d9b,0x31030a0301072fa3f3,0x251b05030401062fbd8f,0x5954f01052fc4df,0x3f9050401022fd5cb,0x3b3020e01023081e3,0xbd91302020230959d,0x9990d050102309ebb,0x1db705010d30bbff,0x1bb507010230c5a3,0x2704060204010330e09f,0x9cd0404010330e0e7,0x19db0204010230f1fb,0x19f02080503020330f6e9,0xd8f1d010230feeb,0x23d3020202318785,0x4df0206040203319f91,0x16c90702020331b3ed,0xca9030402020231d7ad,0x1d76303010331ddbf,0x18f10502020231ebc5,0x108d0903010531edf3,0xf07030b020a31f081,0x16d50702020331fed5,0x2f210b0302020631ffd5,0x4cb1f030203328389,0x21a50301033283a3,0x59130204040205329b91,0xce30d03010532b7bf,0x39b0b0206010632d4e3,0x6d09020803010732dda3,0x1ddb0501023390e3,0x370f0b05020333cfa1,0x4890d0503010233e283,0x3e5090206010233e68b,0x2f1f05020402020733e9a5,0x2883010533f7ff,0x2885010233f8a3,0x148b0703010534d7a7,0xbf7150202023597b5,0x249f02020235a0e5,0x7d2f05020335aee1,0x17d10b010535b2c7]
private def ordinaryBlock44 : Array Nat := #[0x289d010535b897,0x19c70502020235b9dd,0x1b5018103010335c3e3,0x19cb0502020235d9cd,0x11db13010536829f,0x61350f0107369d9f,0xce10905011336aaf7,0x31130506020636f8c1,0xdaf0d03010236fd9b,0x1d13b07010237919b,0x1df2509010237938b,0x68d2d02020237a6ad,0x1a5150d02020237ba85,0x4f29020403020737bfe9,0x1d990302020237dccd,0x21f303010537f1f7,0x2830f0903010a388d8f,0x17c30702020238a0cd,0x14f70503020338c099,0x1c5170304020738d8d1,0x29190b0303020738ffb9,0x4ff290301033990c7,0x783020405020539a0a1,0xdcd1f01023aa7f3,0xc872501053aea97,0x6cf110701073baad7,0x28f501023bd1fb,0x20c50302033bd7b9,0x28f7010d3bf087,0x20c90302033ca3c9,0x28fb01023cacdb,0x1990d02060301033cc5cf,0x3bb018f01023da7c3,0x8970802033db681,0x298501053de7df,0x20e90302033e80e9,0x1de9030202023ea8ad,0x3ed0905030202023f8fed,0x28b630301033fbdf7,0x10fd17010d3fd087,0x25a30202023fe39d,0x3992d0501023fe3eb,0x597130402034099f1,0x2b145030203409ef9,0x7f943010540b6cf,0x1df13050302020a418cfd,0x3e71105030102419e8b,0xfe7050204010741d4bb,0x1fcd05010741e597,0x2bf5503010241e8f3,0x3f11b04020342a791,0x219f03020342bcd9,0x1ea50302020242c2d5,0x1fd705010742e8b7,0x1c5070206030202064384bd,0x7b2507030203438cc9,0x29cf010243a2eb,0x18970503010b43ac8b,0x63270d02020243bdcd,0x8ff1903010343e98f,0xf8d020602020243ea85,0x12e106020343f6c1,0x1ad150504020343fbb1,0x8ab110302020244abf5]
private def ordinaryBlock45 : Array Nat := #[0x16b30503020344bfe9,0x1e701ab02020245a9ed,0x633b0902020245bf9d,0x1ec10302020245f3cd,0x28f3707010246a7db,0x208505010246dbd3,0x18915030402020246f49d,0x37251902020247e1a5,0x12d70d02020247e1ed,0x6b270903010247e4fb,0x2a81010247f6f3,0x29110b0304010347f8a3,0xced0204040207489eb1,0x12e50d02020248a4e5,0x1cf01c302020248b085,0x2a8f010248d4eb,0xdff070204010348e393,0x2a91010548e78f,0xcfb020404020b498cd1,0x2a990102498efb,0x1d8d04020349afd1,0x2a9d010249b1d3,0x495210302020249ecf5,0x289150b02020249f1f5,0x23d703010749fe9b,0x11d5050402074a8b91,0x26a10202024a998d,0x3bb13050301034aa4eb,0x1ba30901024ab1db,0x16fb050302034af8e9,0x19830503010b4be6f3,0x1baf09010a4beaa7,0x1931b0b0301024cade3,0x17f502040202024da3ed,0x6bb1507010d4dc4af,0xd9b170202024df9a5,0x26b90202024e94d5,0x7db07020601064e958b,0x1fc50302020a4eaabd,0x2ac701024eaee3,0xfff1f01054f809f,0x24910301114f8597,0x19bb0503010c4fd7a7,0x2b502100202024ff88d,0x2c1090702040103508e9f,0x2ad5010550a7ef,0x1c50705020403021a50b8c9,0x49231103010250d59b,0x1899020402020550e8d5,0x1ec707010751dbef,0x3fd43030102528ddb,0x2ae1010752dc8f,0x18b430702020352f3e5,0x58d7d010552f7bf,0x9894501055388c7,0x6b0f020405020553eaa1,0x795350202025488a5,0x13890f020202548af5,0x5e105030402020254a3ad,0x2aed010254c1ab,0x12fb0b03010555a1a7,0x771f1d010555b987,0x19d1f0903010355cecb,0x11ef050204010255fb9b]
private def ordinaryBlock46 : Array Nat := #[0x1b8d0b0105568bdf,0x12f30504020656a391,0x483290302020256fee5,0xd8b070303020b5795c9,0x110f0b07020402020257b0bd,0x3955703010557b6ff,0x19a50d010b57c5f7,0x593110702020258958d,0x2c91f0702020258bf8d,0x1cb109010259b1f3,0x7f3f020402020259c2b5,0x16970304010659d1df,0x98109050301065b82c7,0x3c74f0301035b95b3,0x2b9b01055c909f,0x29b7d0301025ca6db,0x18dd0f01025cafd3,0x1a1610402035cf191,0x512307050202025da6d5,0xf0705020408021a5dc281,0x1b31102040402055dcc91,0x35290d030202055dcfb5,0x4af27030202055e96bd,0x1ad1907030202025eb0f5,0x1fdb0701075eb3b7,0x1e96905010d5ecabf,0x21ff05010b5ed6d7,0x499470301035fa3cf,0x7ad3b0202025fbdd5,0x5f3f0304010560a49f,0x2bb7010260aabb,0x25ab03010260d0e3,0x12f7050204010261bfe3,0xfe525010261d2d3,0x370d090504020361d9d1,0x1d301b303010261eadb,0x8d5070304010362a1af,0x1e313050204010362cde7,0x7133050302020263bfbd,0x2cb770301036593fb,0x690f0b0702020265ddc5,0x21af0302020665e99d,0x1d1b1102040202026691ad,0x2be9010566a1c7,0x1af7d0302020266e185,0xfff1103010366ecff,0x4b9190901026780db,0x17950304010667bdcf,0x2c7110f02020267cc9d,0x1fbb04020367efb1,0x25dd03010368d3cf,0x2c702b1010268d4e3,0x3929030403020768f3b9,0xfbf1702020268f895,0x22d705010b699cd7,0x18d5090202026aa1ed,0x2d13020a0301056ad49b,0x13cf05020401036add83,0xcfd07050301026ae0e3,0x2bff01056ae58f,0x2c533020401036ba6b7,0x2c8701026bb39b,0x17bf030401056bcfbf,0x2c8d01056cd5ef]
private def ordinaryBlock47 : Array Nat := #[0x1ac302040202066ce8ad,0x65330f0202026d94dd,0x18167030302266dcaa9,0x1889020601166de087,0x8b7290301076df3ab,0x5b53d0301156ea2ef,0x2c9701026eccdb,0x4b0702060602036fb6c1,0xddb33010570e9b7,0x251102060304022570eef1,0x21f9030202057182ed,0x208b04020371a1d1,0x1dab03030205728cf9,0x1bb1f020403020572adf9,0x218f070102738693,0x3a31b0d01027399d3,0x8bb110502020373f6cd,0x3d1b130302020273ff8d,0x2caf010774cfe7,0x20af04020375a3b1,0x3b70b030402020575d48d,0x575107030203768aa9,0x4bf3505010276908b,0x1be50502037697a1,0x24ef030203778cb9,0x9f1550105779b8f,0x1add0f0102779dbb,0x16e30903010677beff,0xaad2f02020277d4ad,0x1d930b0113788d8f,0x49070206020403021f78ded9,0x28fd02020278e3fd,0x1b1018f03020216799bc5,0x48f02080303020b79c2b9,0x2a91b0304010379dee7,0x151307050602037af4c1,0x1bff0502037bb2e1,0x1afb0f010b7bf9a7,0x3f11b050301067ca9af,0x8bd0f0b01057ccee7,0x1db30b01027d9993,0x3950d020801027de4ab,0x8d1050401037de6c7,0x21d70701027deeeb,0x5a5450301037dfef7,0xeb53501057e99a7,0x2af01d50202027ea0ed,0x22dd030202027ec2bd,0x12dd05030302077f8199,0x26f10301057fed87,0x25a90302030180a7e9,0x26f30301020180a9c3,0x20fb0402030180c791,0x6125070502020a0181faed,0x1e8d030302070182c3c9,0x35251505010b0182c9af,0x2f1230502030183b4e1,0x399370402030183c791,0x7a52b0302030183d3d9,0xb87090502030183e1e1,0x5b50f0304020a0183fdb1,0x19b9020601070184cfb3,0x6f10f020402020a018586c5,0x199d0b020202018595ed]
private def ordinaryBlock48 : Array Nat := #[0x7b11f030202050186cad5,0x1911d0702030186e181,0x1eb30303020501878dd9,0x210b06040202020188c19d,0x1dc1070202020188fccd,0x25d10302030189feb9,0x1b8b07030107018a95cf,0x3fb1d0503010c018abc93,0xa9527030103018b83bf,0x15e109030203018bbdd9,0x2f0f020c030203018bc599,0x23ad03020206018bd39d,0x20eb02040105018c87ef,0x7f0f0208030203018db0a9,0x2d8b0105018db7a7,0x4af01e90102018e92f3,0x2f3150d020202018ed7ed,0x671b0f03020202018f81f5,0x2d910102018fc3db,0x5d901b501020190dee3,0x268903020301919299,0x17d7070501070191c0f7,0x1db27070302030191ecc9,0x453702060301020191fb9b,0x1a5019b07010601929aeb,0x452309030302050192ba89,0x5537210105019398af,0x13b10702030193b581,0x9a70902030193c481,0x29b25090202020193dcd5,0x2db9010b0194e3b7,0x3b3909020401030194ecef,0x4b31702040202020194eded,0x2dbb01020195f1d3,0x2af018b030203019690e9,0xdfd3f01020196f8bb,0x1850b020406021d0197a3c1,0xaf7350202020197faf5,0x19f750901050198909f,0x10810d0302020e0198b1f5,0xa872b0301020198c6cb,0x18f6505030102019994e3,0x58f790202020199b9fd,0x21171305030207019ac7b9,0x1fb303030205019af0f9,0x3af3702040103019ba4f7,0x1c8b05030203019ba599,0x16ef070302020f019bb4f5,0x53430d030102019cd0cb,0x4990193020202019cf3dd,0xc830b07020202019eb18d,0xbf10d090102019fb3bb,0x22a9040203019ff3d1,0xa992303020301a0a389,0x2ddb010501a0cfdf,0x2936707010501a0dcd7,0xfad1105010201a183fb,0x10ab35010501a199e7,0x8ef02060303020701a1fce9,0xac12103020301a2edb9,0x47130d020402020201a3c98d,0x24b30302020201a4b39d,0x1971d020603010b01a4e6f7,0x4c7210303021701a5aac9]
private def ordinaryBlock49 : Array Nat := #[0x2deb010501a5eeff,0x3dd02b5010201a5fbd3,0x5bb110206011701a7d7d7,0x251f110d010201a9beb3,0x3fb030406020501a9d9c1,0x3951d0304020501aaaa91,0x1eb70503010301aab6f7,0x31190906020301aaf1c1,0x271d07050303021601ab8b89,0x2af702020201abbc85,0x1a8f050302020201acc3a5,0x2e83010201acc6a3,0x1fd30b010701acecff,0x1189020603020301adb6b9,0xea9020405020501ade5e1,0x331b1904020301adf1f1,0x4f310d05010a01ae8fa3,0x28e703010201b091ab,0x79070604010201b0a4eb,0xab91707010201b0e28b,0x4e73307010701b1979f,0x193630d010201b1a0f3,0x14ab1103010301b2ba9f,0x10f1070503010a01b2caeb,0x1beb0304020d01b2ee91,0x7db250302020201b3c78d,0x5dd5703010501b494bf,0x14df090302020201b58395,0x4d4b0905010b01b6e187,0x298303010201b8e8bb,0xedd1305010701b9cfcf,0x2c30f070303020501b9d5b9,0x249907010701b9db9f,0x2ea3010201b9e2a3,0x20e50303022101b9e489,0x1851b030403020701bbd299,0xdf74b010201bbd3cb,0x5fb5503010301bbd59f,0xce9070304010f01bcfd87,0x2eb9010201befbab,0x597018902020201c086e5,0x893250302020201c0a89d,0xfab110302020501c195dd,0xec10b0303020501c1a789,0x18a71b010b01c2a48f,0x5c9390302020601c2effd,0x17bb0208010201c38fbb,0xfbd110302020201c3ae85,0x49915050302020201c3cdad,0x1aeb15010201c5cfc3,0x1ef41020402020a01c6b08d,0x283330902020201c6e8ed,0x29d103010201cab7f3,0x14870404010301cabedf,0x3f2705020403021101ccaf89,0x9ab0d0703010501ce8afb,0x4115020605020301cfafe1,0x2ee3010201cfdee3,0x1a131070302020201d0affd,0x2c1170208010501d1cadf,0x29eb03010301d2a6bf,0x4a302080503020301d2b6d9,0x2810f0306010201d2e2c3,0xc89050305020701d3a1a1]
private def ordinaryBlock50 : Array Nat := #[0x331309030402020601d4b0e5,0x4e1030406020501d5e4c1,0x2efb010501d6e6b7,0x2b9021602020201d7cedd,0x10af110302020b01d8c2a5,0x7f70b020403020701d8d8a9,0x20e70702020501d8e6b5,0x2a8b03010301d9f4af,0x5a96d03010301dbc9af,0x19d319010501dcefb7,0xedb130302020601de93b5,0xc8f0d0503010c01e2da9b,0x13af090204010201e38593,0x22810303020b01e3c1f9,0x18b09050402020201e3e0b5,0x22cf09010501e4f487,0x22d109010201e5dea3,0x26b10302020201e5f68d,0x69f018702020201e68ff5,0x2482d010501e78287,0x412f0b0303020501e898b9,0x4937703020301e98ed9,0x1a7150b09010601eaa883,0x15af0b0302020601eaaad5,0x15f7020404020701eae491,0x1afd020403020701eb81f9,0x43190d0503020301ecc3f9,0x11cb1b03010201edb5cb,0x1be706020301edbcc1,0x2fb1010201ee98f3,0x4ff01af02020201eeb785,0x5cb1b0f010b01f485bf,0x1fc90f010201f8faa3,0x397190504020701fa85d1,0x2ae303010301fac0ff,0xfdb130302020601fba5c5,0xb89070305020501fca4e1,0x11bf43010201fcd5b3,0x1c371050301030280cfb7,0x6e1610301020280e4f3,0x1bdb070501070280f59f,0x4c9290503010202828e9b,0xadd020a03010302829a83,0x1c30d050305021d0283bde1,0x22fb030302070285c9a9,0x2b850301030289a9df,0x3a901cb0301020289e4c3,0x18b0f090503020207028b8f8d,0x6f163030102028ba2bb,0x10bd0703040205028bae91,0x4a151070102028c90bb,0x470d0b090302020f028ceded,0x11e10204050205028da3e1,0x2b8f030102028df88b,0x13df07050203028e99a1,0x79b090503030207028ee4a9,0xd8b1302040103028eec93,0x4a301e5020202028efda5,0x2c9630502020a02918ea5,0xe910b020402020202938dad,0x6dd01910202020293f0a5,0x150d09020804020c0295b2d1,0x28bd05010d0295b4af,0x27b7030202060297aad5]
private def ordinaryBlock51 : Array Nat := #[0x9830d05030202020299cad5,0x1f71102080301030299f1cf,0x309d0105029aeecf,0x1f113020a0102029b91b3,0x23f7090106029be3f3,0x30a10102029dafdb,0x1bdf0b030103029fc4b7,0x2513050504010302a096d3,0x1fed0703010502a0f0df,0xfd72503010202a285ab,0xeb10d0702020202a2ddc5,0x30b1010b02a4b5d7,0x1cd27050303020b02a4e2d9,0x11f30d0204010302a4f497,0x2200f050204010602a596bf,0x2f210d0304010302a69bc3,0x2dad02020202a7b3d5,0x55411503010302a987f7,0x6ed09070502021102a9ef85,0x2b17150304010302aad3af,0x22ad0503010702acb2ef,0x2ab503020302b1f5b9,0x25870502020202b291bd,0x230904060302020202b394b5,0x1f70f0b0503010602b4f3a7,0x1ac70d03010302b5a5c7,0x9df110902020302b5c29d,0x17bd0b0302020202b6ecc5,0x6f31d0d010202b79dd3,0x15a1070503010202b7d78b,0x23c30b010702b9a5c7,0x1e1370b03010502baa6ab,0x2dd302020202bc94dd,0x7df3307010702bcff97,0x19b0d090705010202bd97bb,0x1cd517010202bdbbeb,0xacb0f0304020502bdf2f1,0x6f530905010202bfcceb,0x5a707040402020602bff485,0x22eb0503010f02c0fbeb,0x79d0b050303021d02c0fc89,0x2ddf02020202c2d4ed,0x18c71103010302c38397,0x20bd0902020202c6d4dd,0x39d650204010502c7b39f,0x6b0d0705020402020202c893a5,0x1e1070406010d02c9c1df,0x7f2d070503010a02caedbb,0x18b0b02060304020b02cca6b1,0x15931105010602ccc2cb,0x1d9d020403020d02cf8fd9,0x4d1d07020602020202cfac9d,0xab1030603020302d1abd9,0x4db130305020702d4ada1,0x18f50d03020302d4b699,0x2d2909070302020602d5dab5,0x3197010502d98cc7,0x1912d1503010c02d9e7d3,0x283750702020202daff9d,0x3ab13020603010302db81cb,0x48b01cf03010202dbae83,0x31a1010502dc9ec7,0x2e8702020202dcd6a5,0xf9d0d0503010302def3ef]
private def ordinaryBlock52 : Array Nat := #[0x2d702bf03010302dfebd7,0x383018b07010502e098ff,0x12d9070304020502e39191,0xee5090206010602e4def3,0x6b707020405020d02e59aa1,0x2930b020406020502e7d7c1,0xe87150502020202e8a5ad,0x1ab3f0d03010302e9a587,0xa974303020302eb96e9,0x3e902c702020202f093ed,0x20b10206010e02f0cba7,0x15810b0502020202f1da85,0x4f905020406020702f3b6c1,0x218911010502f4ddc7,0x15d9050304020702f9aa91,0x9f5250204010602fba6f7,0x28b107010202fbb2b3,0x2cb1d0d03020302ffc0c9,0x19b130b0703010302ffd693,0x1cf170206030202020381befd,0x23f5050301030381fefb,0x3e902d50202020382adad,0x12af5701020384c8db,0x1e9470903010a03878fcb,0x3c73f0d0102038798db,0x24850503010203898283,0x48f3d050301020389d99b,0x278702040102038af3c3,0x1ae50702040107038ef4c3,0x2ce9030103038f8fff,0x29c903020202038ffcfd,0x2797020401030390d5e7,0x8db6d03010203938ce3,0x29cd030202050393a8d5,0x2be50302030395a699,0x1ad109030202050395ca95,0x29d5030202020396aebd,0x7b90f0206020202039794b5,0x1eb55030401060397a687,0x68f038f01020397dbdb,0x239d0204020202039aa4fd,0x23a10204020202039d83b5,0x7e90f0305020a039e83e1,0x28ed070102039e8bf3,0xea31105030103039eaeaf,0x31f10102039edfc3,0x21a1109040203039fa9d1,0x88b290303020b039feed9,0x1d3020c0705010703a0cfb7,0x1af1b0905020303a698a1,0x89b01a902020203a996a5,0x2bf903020303a9bba9,0x2ef102020203aad0ed,0x2ef902020203ad99dd,0x5fd0d0907010a03adadc7,0x2bb01830303020503afb1b9,0x26bd09010203afbadb,0x21850304010303b499f3,0x2f8502020203b6a9a5,0x1ddd1b010b03b7f7ef,0x15cf1d03010303b8a1df,0x12c72703010303b8c4b7,0x24e90503010303b988fb,0x25c90b012203b9addf]
private def ordinaryBlock53 : Array Nat := #[0x5ad350503010203b9c19b,0x3293010503b9deef,0x2daf03010303bbabbf,0x39d19070502020203c08b95,0x6af1b050302020203c1f2b5,0xe9f090705010703ccdb97,0x11b11b0302020203d0b8ed,0x21db0b02020203d4ff95,0x1d190f070503010203d5a49b,0x193530f03010203d5e0e3,0x1ae91702020203d7b7c5,0x21e10b02020203d7fded,0x1d50f0906020503df9dc1,0x24f705020303e082e1,0x4f3019505011103e39dff,0x291028307010503e494ef,0x28b30204010303e999af,0x10a52b03020303e9bbf9,0x22a10206010603ed85e3,0x1f870504020303f0f6f1,0x28bd0204010303f3ab87,0x1c9107020303f3b981,0x2ae70302020603f6b9ad,0x32cb010703f9aae7,0xc9d0d0903010503fbc287,0x3af3b0703020303fe9af9,0x1ebf090302030480c0c9,0x4f30187030202020483cfad,0xbe319050301030483d6e7,0x2881050202020486b29d,0x10eb0d02040202020486b6fd,0x2fed020202048a8ea5,0x25e905030103048ef0db,0x1e901df0901020491a28b,0x1fa107030202020496e4e5,0x7db0206030502070497fea1,0x2cef0302030498e4c9,0x591190305020a0499b3e1,0x12950b07030105049bb7d7,0x1ff70b030107049bf9bf,0x21dd0503020202049ec3f5,0x7b103a5010704a4f4f7,0x2ea103010204aa9df3,0x32fb010204aae5a3,0x410f07030602020304ac87e5,0x331f0f050204010304aed8df,0x2ab1b07020402020604bae2ad,0x1d87070204010304bdd7b7,0x110b0905020406020704c292c1,0x1bf50f03020304c2b9e9,0xdb305030403020704c88cd9,0x1093090705010704ca98f3,0x11ff0f05020304cad4e1,0x5f51b070302020204cb8ac5,0x23b10206010b04cd8fb7,0x33a5010204d3de8b,0x1dad070204010204d7dcc3,0x2bdd0302020204d8a4ed,0x13d907020403020504d9d5c9,0x4f21110703010304d9e6fb,0x1fe1050204010204e0aeb3,0x28c109010504e3a397,0x33ab010204e3eaf3,0x10d7190204010304e498cf]
private def ordinaryBlock54 : Array Nat := #[0x22bf050302020704e592ad,0x179b1f03010304e7d6ef,0x33b5010204eb84bb,0x8e702ff010204ebb3f3,0x16e50f0204010304ed9dd7,0x8ab01e502020204f0fefd,0x24810304020e04f195d1,0x33bd010704f2cb8f,0x4cf01ef03020304f3e4e9,0x27090208050304010304f6d3d7,0x3bf310f0202020580a3f5,0x29fd020401030581b997,0x23b9030401030582eea7,0x19a33d0102058df2fb,0x248f020601070591dfe7,0x16e10b070202050592a1bd,0xbcb029701050593cadf,0x148f6f01050596d5cf,0x1e9f05030302070597c8c9,0x6950905020403021d0599b2f9,0x259f07030102059bc883,0x17f10b0303020a059c8ae9,0x7d501bf030103059cec97,0x27ff0b010505a0d687,0x3e5018f0502020305a498d5,0x1bbd31010705a784c7,0x89d01fb02020205aad885,0x4523090704020605abb9d1,0x22ed06020305addbc1,0x4b14b0f010505b1988f,0x1bd291505010205b19dd3,0x38f570304020505b3c2d1,0x1b030e0304010205b8a4f3,0x1efd0f03010205bccfdb,0x695f37010205bdfbcb,0x430b020608020305c1ee81,0x1dab020603010605c990ef,0x279b05020305cad3e1,0x27c30503010605ce85f7,0x2ab330d03020305d3c2d9,0x4cf23020602020205d6b1ad,0x1fff0b03020305d6ccb9,0x185130b0305020505db96a1,0x2dd02c70302020205e2f5bd,0x98f03ad010505e495a7,0x23bb15010205e497a3,0x3709040407020d05e8e981,0x1df590d03010305efe7b7,0x1b9b0705020305f0cfe1,0x2fd503010305f2e7ab,0x271f130f03010305f7a79f,0x25850206010205f9d9a3,0x4fb19020404020505ff9891,0xcf301970202020682e2b5,0xc8501ab0202020685b4d5,0x10b1130d01020687f4b3,0x1cc11503010d068af4af,0x27d10502030694dda1,0x5ad0d090503010206a1c9d3,0x4a7310f02020206a2a1d5,0x511d020606020306b5cac1,0x1a50606010706b688cf,0x797230903010306b6b9cf,0x3ef4315010706baacbf]
private def ordinaryBlock55 : Array Nat := #[0x34d7010b06bc97e7,0x34db010506bdbf87,0x1ce70f05010d06bdfb9f,0x31f902020206c999fd,0x34e3010206ccb0c3,0x15eb3f02020206cd8995,0x15d971010506cdeca7,0x631d0f0d02020206d0df85,0xb9103060204010206d7b693,0x34f1010b06def5b7,0x1cf4d020603010306e5fb8b,0x2d02100d0702020206e6c0f5,0x291f19050204010206e7b083,0x27850503020306e7e1a9,0x19950f0204010306e8dcb7,0x30b303010606eedcb7,0x34f7010706efefdf,0x4fd048f02020206f0e79d,0x3b929020404020506f686d1,0x19e5040402020206f8d7ed,0xff11b0702020206f8fbb5,0x22e3070302020206febdfd,0x30c50301030784e4f7,0x6e101db030203078abec9,0x6b5290204030205079e93b9,0x30d903010607a1a5d7,0x691f02060304021107a7c2f1,0xad12f0503010207a7f3b3,0x1831f0d0304010307adaed7,0x18ff070304010207b9e593,0x8970d0b0204010607bab88f,0x5a9170b07010507bef1d7,0x1c972302020207c3b985,0x3fb1d070503012507c9a4ff,0x248917010507cac59f,0x1f990907010507cc8ee7,0xde5290303020507e0d589,0x4ed03a903010207e0ffcb,0x45110f07020402020207e9bf9d,0x4e101c104020307efc7f1,0x32c902020207f19385,0x2a890702020207f3f89d,0x138501b1010207f7d99b,0x2ca50204010207f983c3,0x2d303080304020507f9f991,0x2da707010207ffd1bb,0x28d70204020202088986c5,0x16c717040203088989b1,0x2cdf040203089ac7b1,0x15ab018d0102089ef483,0xbdb1f0304020a08a3b791,0x1af5090503010208a6ed8b,0x32dd02020208a7928d,0xdad170304010308b3bb8b,0x2b8b0303020708b4a399,0x14d509020403021108b4fba9,0x259d0d02020208b6b8c5,0x9a35d0204010208bfb6e3,0x7fd110d0302020508c69fc5,0x13f94503010308ccdfe7,0x5df21050303020708ceae99,0x3b0f020c0206010b08d3a7c7,0x35d9010208d88fcb,0x18db110502020208daf09d]
private def ordinaryBlock56 : Array Nat := #[0x4853b020602020208e984b5,0x6df03df02020208f1a7b5,0x4ab0f090206010208f5878b,0x27c50304020d0981bdb1,0x2fd01f7030302050981c889,0x3393020202098895ad,0x4df07020603040102098bafab,0x2ac30503010a0990f29b,0x19b03140102099df883,0x181670b0502020309a38fdd,0x12c102080303020d09b7c1a9,0x20e30b0302020209b7c5c5,0x21b127010209b8f2fb,0x26cb15010209d6b683,0x3f533070204010509d8b8df,0x2ee10302020209db92dd,0x1a8b2903010209e3d0e3,0x30e303020309e79de9,0x21e71103010309f1b8b7,0x1b11f0d0206010209f3cab3,0x20c30d05010d09f48297,0x3ed019302040202050a84a48d,0xadd020a050301030a8b828b,0x7d71f090501070a8e95ff,0x397531d01050a9183b7,0x2115020805030402130aa0e7b1,0xbc3048101020aa4bc83,0x2c91030302050aa7bd89,0xfbb0d0905010b0aab96bf,0x7835f050301020ab1f593,0x5b50197030302050ab29bb9,0x4f3d150502030ab2a3a1,0xce301f30202020ab38695,0x88f01fd0302030ac9fa99,0x2b930503010a0acbc0e3,0x36b3010b0ace898f,0x3fd5f1501020ad1959b,0x1931b13030402070ad2d891,0x329f0301050addb8ab,0xcbd03d3010b0ae5839f,0x32a70301020aea8cab,0x2d333170301060aeaa98f,0x2faf030202020b8a978d,0x18d2b0f090202020b8ef8fd,0x3bf01c90503010f0b91a187,0xab9190d0301020b938cbb,0x1da54701020b98b5b3,0x2cb90303020a0b9d81a9,0xbd52d070301020b9efa8b,0x1fd5030403020b0ba0acb9,0x2d9d050202030ba7c0e5,0x4715020c050301030ba8c3bf,0x36d301020bad98f3,0x3b2d0b02080202020bb2ccdd,0x2af01990705010e0bb89aff,0x3930b0306030202060bb98f95,0xff70905020402020a0bbdd3bd,0x22a102060301030bc791a7,0x1c9507030401020bc897d3,0x631b0f0b0501060bccc0ab,0x15c5310501020bdd9ec3,0x1a9b1b030202020be39bc5,0x159d0f0304010c0be6c0f3,0x29bb1101020be8a9db]
private def ordinaryBlock57 : Array Nat := #[0x185590f050202020be8afa5,0x1db90b030302050bec9c99,0x3d901fb030302050bf8feb9,0x3a302b10901050bfad9b7,0x370d090705020402020a0c82e3cd,0x26fb020403020a0c8f86f9,0x1483040601020c928483,0x25d305020401030c9493cb,0x1a301870502040202060c96dac5,0x4d25171501050c9ecfef,0x1a71d050802030cb5f681,0x2ab1070301020cbed1d3,0x34bd0202020cbff3f5,0x6c10b030801050cc9c3df,0x20d71f0202020ccbbf85,0x34c30202020ccda2d5,0x34c70202020cd6a8d5,0x20c73901020ce193a3,0x21f5090402030ce890b1,0x110f0d020a050301060cedf9e7,0x1bd70206020401020cefb6db,0x36ff01070cf4d8ff,0x1f83250202020cf6c4dd,0x8eb770901020cf8e7cb,0x2bb6d0f0301020cfd9fb3,0x3091030202060d84a9f5,0x7d304c30202020d8ed8b5,0x18b319020401020d91e793,0x2bcf0d01020d9999fb,0x2ad9070301030d999e9f,0x21990d030202020d9adac5,0x3872513030202070da1e0b5,0x370f0d05040401020dacd2ab,0x2c830502030daeb7a1,0x1a9109030401030db4a2c7,0x23830b030202020db6afbd,0x2e81050202020db9eaed,0x2fd030d02070dc1c081,0x29bf030401050df2ebb7,0x31b10501020dfccdab,0x1e892d0202020e89e9d5,0x49f1f050602030e90b5c1,0x2db5d0d0302030e91a1d9,0x1fab1d0301030e93e3c7,0x2afd070301020e9bafeb,0xfdd01e50202020e9ef3fd,0x1c8f0b02040202020ea08595,0x2d5019b1701050ea394b7,0x2f9b0402030ea5df91,0xe9301810501020eb3ac9b,0x30df030202050ec8fafd,0x7c701e10701020ed4b0f3,0x16e76d0202020edb81ed,0x1af7290302030edd9a89,0x53191302040402050ee3be91,0xdab02af0202020ee6a3dd,0x29ef030401020ee8dc9b,0x20db150302060eeb9c89,0x6f504810301020eedb1fb,0xbfd0191030202020eeee9ed,0x37bf01050efde3af,0xd8f01930501070f97ffe7,0x1dfd0b070202020f9992ed,0x68501bb030302130f9afd99]
private def ordinaryBlock58 : Array Nat := #[0x12b711070302020e0fa2a4dd,0xaa70b0206020401030fa3cc83,0x2ce3050301020fb6cafb,0x1e970502040302070fc0b5a9,0x35a90202020fcdac9d,0x2e990901020fd2b89b,0x37cf01020fdf8fe3,0x1971d0d03040202020fe199ed,0x33e90301050fe88697,0x22a30d030202060fe8a38d,0x983020802060301030fed8793,0x2e9f0901020feed3d3,0xc910b090502060ff683e1,0x1c8309030402050ff9bab1,0x189710b070202031099e495,0x1d54b2f020202109f80e5,0x392b030605020310b6a5e1,0x1ad90d0503020310c0f689,0x31ab0302020610cf8ae5,0x1ee32103010210d1e7fb,0x22f9020802020210d2e5d5,0x5f501810703010d10d8dab7,0x21c5150302031184e1c9,0x17811305030203118cc2f9,0x5c1020a070204010311c3c4db,0x895391b010211c4c2bb,0x269b23010211cae7fb,0x30f307010211d0e9a3,0x29ad0705010211d5f1d3,0x69101c50b010b11e2f4b7,0x3885010511ea8e97,0x27950b0302031287e2e9,0x22e1390102128fc88b,0x283630f03020205129ff3a5,0x251311030405020512b4d2e1,0x2b7510d07010512c0e6b7,0xecf2b0304020512d4dfd1,0x1d91130204010a12e9c8c3,0x183291907030105138096e3,0x34c9030103138696ef,0x34cf030102138ea6a3,0x24a70b0701021395b1f3,0x8d91b1703010313b9d0ab,0x1ccb2105010213bdacc3,0x3c1110b0305020b13c484e1,0x32c705010213d0f7b3,0x98b020c0304010313f8e1cb,0x1ffd2303010213faf5cb,0x2bb1030401021487808b,0x22b1080203148c9e81,0x4c301830705010e148ed497,0x3b901e10206010214a8aacb,0x1f9021c0d010514dbb297,0x2af315010714dcc297,0x581370f05010214e0d383,0x38bf010214e4c6c3,0xfe92d0902020214e9d59d,0x1783210303020514f19e99,0x1ff2d1105020314f8e6e1,0x1a830f020601021588eeeb,0x1cb01850503040207158cd891,0x18cf0204070205159aeb81,0x2f9d0303020b15c993c9,0x25db0404010515ffb9ef]
private def ordinaryBlock59 : Array Nat := #[0x38f672d01051791c0d7,0xc954d0503020317acfac9,0x473f150504020317b298f1,0xde13d0703010317bfeebb,0x7cb028f0204010217d1b3cb,0x3bf630907010717f6fadf,0x1a931f050202031882bda5,0x1df1d09050502031896f7a1,0x32d503020205189ab8a5,0x16d7310204010318bbd987,0x9a504b303010318d1c1d7,0x5831107020603010f18e5c2c7,0x218d02080302031981c499,0x2ddd050302031991d6e9,0x26b52d010219a3af9b,0x189d020a0302020619be908d,0x39a3010719c2a6c7,0x24b1050304022519cad2b1,0xbdf3717010519e4a5d7,0x33df05010719ecc6cf,0x1bcb01b3010519f8ee97,0x32b907010519fccf8f,0x14d10f0b0501131a8bdbd7,0x7932305030401031a94be83,0x16eb0f030502071aa0d4e1,0x17b9790301031ab3c2e3,0x3ff0199090302061ab6d5a9,0x33eb0501061acbc4cb,0xa850905040202021ae9a1f5,0x198915090202021affc4fd,0x33f905010b1b91cc9f,0x29e702060202031b9cf3fd,0x34f50302031bb2caa9,0x5c11f0206020401031bb5d58f,0x8e521070502031bbac4a1,0x2cf0f020c020401031bbd909f,0x770224070302031bf5eab9,0x37ab0202021bf9f7f5,0x16d311090302031c91b5e9,0x39d501021ca2c3b3,0x30cf030302071cc9adf9,0x358b0302031ce5d9b9,0x1bb0193090503010c1ce8e5c7,0x71430b07020401021d9a97fb,0x27e9170202021db3e1fd,0x533f1305020401031dc19a8f,0x33cb030202021dfb9a85,0x21a711050202021e96f5a5,0xbd1430d0202021e99eafd,0xfb70f020405020e1e9b9aa1,0x2d23190d020401031ea4fd8f,0x20e10702040302131eabf0f9,0x18f717070301031eb699d3,0x2bed0f0202021ede99e5,0x17cb05040302051ee0e289,0x73190b0206020401031eff9fb7,0x4d702ff070202021f8191a5,0x2dc10b0202021f82cc9d,0x278d0b0701071fb1abd7,0x23af1b0302031fb9a7b9,0x28d3d030801051fcecfc3,0x6ef3307050301022095fdd3,0x13cb2b090202022098a9c5,0xeef0b0504010520a1cdc7]
private def ordinaryBlock60 : Array Nat := #[0x2df10206010220eb9ebb,0xdf907dd010521838eff,0x1ec5230302020221aeabed,0x78923130302020521bcdda5,0x5bf37110302020221e496a5,0x1c5552705011121e8edff,0x3910907030603010621ebfa9f,0x18d10f0305020a21eeaba1,0x37f50202022298fe95,0xc9917090303020522a9aae9,0x21eb050305021a22b9eda1,0x5ab2f0905020322f8b6a1,0x391d15130402032391d191,0x2bdf050204010d2396a6cf,0xcef01ad050202022399f2c5,0x26ef37010223b58fa3,0x5b703ef0502020223ceb79d,0x25b11d0301022494d2cb,0x3b13b1109010724978787,0x208709050302020224be899d,0x28a51303010224c1acf3,0x2c9d070302020524c8e2c5,0x19ff7503010224e3f9eb,0x371f1b1107010525b8c2db,0x36f503010225c9b9f3,0x36f703010525cdc9ff,0x1b1018305030402020625d0c3bd,0x21110f030a020525e2a881,0x5e91d110702020225e2d6dd,0x2187110b010525e2fecf,0x2de1050302020225f187ed,0x6b1110d020403020526b3f999,0x2693050304010326dac5bf,0x1af909070502020226ecc99d,0x1597030805010726f0f28f,0x26b31b0301032787c6e7,0x1c7690705020401032795b6ff,0x18a51f0703010327a3b1a7,0x3f301bb1f010227a4ced3,0xaf50f020a03010327dad58b,0xbc10b99010527efa9ff,0x25a70506020627f2e3c1,0xbc906ed02020228aae3c5,0x2b701c90d05010228b2c3a3,0x6cd37250202022995fe8d,0x288d330102299fcaa3,0x37a503010629c4a7e7,0x22e52d03010229c6f0cb,0x28df1103020329def6f9,0x34ab0701052aa0faf7,0x2cd907030202022aa3ebed,0x6e503a70901022ac8ddd3,0x31cd050301022ca5a7d3,0xed12f0d0301022cdc95f3,0x38e10202022cfbe8ad,0x36cf0302032d9c95c9,0x31d9050301022dc4bbc3,0xbbf0f030802052de59a81,0x28870f030202022ea487f5,0x309b070301032eb1edbb,0x2eef070302032ebee7d9,0xca506ff0202022ebffbc5,0x19e3020a020401022ed382eb,0x13a50689010530a7b3af]
private def ordinaryBlock61 : Array Nat := #[0x1851f0b02060204010330f7e9f7,0x5cf110b0705020202319f828d,0x17fd0f0907010231a293b3,0x11b3038103010331bea5b7,0xed74906020331e9c1c1,0x9fb01d70d010231f1c4cb,0x2e52519020402020532909395,0x3b9d010532c6deb7,0x24cd090703010332d1ab9f,0x32ed0303020532d4de99,0x13d5630303020f338fcde9,0x14ed6f0204010233a6dff3,0x28b7020a010233e5b7ab,0x229b0187010533e5daef,0x36a505010233ebd5db,0x37fb03010233f3edab,0x32d10b01053497e8a7,0x30970304020534af9af1,0x298b030403020534ccc7b9,0x25bf3302020234cebcf5,0x16bb3f050301063585f9af,0x2a36d0b0503020635bbc0b9,0x3a102e1070302020636a1d7bd,0x1bab190206010236ebbccb,0x18133130702040103378ab4af,0x22d9070305020a379ffaa1,0x1dcf0b0905010737cfaed7,0x15c1310304020d3885c691,0x31b305030203388e9c89,0x99101870f020203389bc7c5,0xbeb0f0206020402020638d4d6fd,0x6a51d0f0304020539cf8cd1,0x1fd11d0303020a3ac9fef9,0x1bd11105020401023acf8f93,0x36df0501113ade8aa7,0x4892517050301063afcd4ff,0x8cb150d0703020b3bafc799,0x38a90301023bb88d8b,0x9eb04a30701023bd580e3,0x4a90f09070304020d3beba8f1,0x2b83130301063bf0c0ef,0x16935d0901023bf6bba3,0x6b1b06040402053c83d891,0x17cf170d03010d3c9adadf,0x3bdf01023cadeacb,0x11992302040402133cbc9391,0x38ad0301023cc28cc3,0x7b02281b010b3cc8f08f,0x38af0301023cd583fb,0x5a37502060302033cd6faa9,0x38b90301053e8386fb,0x6d2d271b01053e8dd3af,0x10d14f070302033ea188b9,0x2875b2f0501023edfe49b,0x239f090602033eef87c1,0x3bf701023ef2cef3,0x5d35511030202023ef5bcf5,0x2aef0f05010b3f8a9cc7,0x3d0228070503010e408de3cf,0x24d9130502020240d7bda5,0x2a96b07050204010340e2d0c7,0x2fd30903010340edde97,0x211d1b110206010641b1b7f3,0x2ced070204010341feb487]
private def ordinaryBlock62 : Array Nat := #[0xcbb331103020343b4b9a9,0xfb37b0703010343d1f4ff,0x9bf01c9030401034485ccdf,0x14f901e105010244a198db,0x38f103010544f1f4ef,0x339f0503010244fab9db,0x1e3312502040202024587aba5,0x35db04020345eb8bf1,0x3c97010245f0ecc3,0x3c9d010246b3e58b,0x38ff03010246f1faa3,0x24cb0b0206010b478ad8b7,0x1d8102d1010247b0a6e3,0x2ccf020404021747ca87f1,0x28d50506020647d9a4c1,0x1df4b07030403021748858599,0x35e104020348a2a891,0x33e50702020249a7b7bd,0xf972b1303010649d8e0e7,0x39950301034ac3c487,0xcaf5703040202024b90d7f5,0x22f5450301034bbabba3,0x34c1030302074bcab2c9,0x1a53b21070302034cddba99,0x25830f0d01024cdee0eb,0x118d0acb01054de3f48f,0x2eaf1f01024e94c0f3,0x1f9f0f07030202024f8fa0d5,0x378d030202024fa693d5,0x770903080505021350f1d2a1,0x8a3530b020401025185f88b,0x14cf028f050107519af69f,0x188d0f0306011151d6d997,0x5747390304010a51e5dad3,0xead020e050302020652a1c2cd,0x109f090406010b52cf9787,0x29870f0204010352d1bcc7,0x1ba103f10105539382f7,0x319b1501055480afcf,0x372321090703010354eaf987,0x2d74d07020603010355afa29f,0x18b92f0304010a56a7effb,0x39e303010256b489a3,0x1ea7030604020356fcd8b1,0x169b01f305010b57e9b9c7,0x39f903010259f2d49b,0x3cef01025ab8ab93,0x12f9030a0302065ad1b489,0x7ed039d050302035b88c1b9,0x128f02cd030202065b9faabd,0x36d50402035bb2e491,0x38ed0302035bc1d7f9,0x27a50b050302035bfbd189,0x38f70302035ce482d9,0x15cd02c30302035ceb97c9,0x3cf901025cfdcfb3,0xd9d0f0903040202025d9ef1f5,0x6a953030702075e838b81,0x2dff2701025faed7fb,0x8890497050301035fc5fddf,0x11c755070501075ffbecf3,0x11a72b13030103608988b3,0x34f90702020260a7b0e5,0x33a90703010562c8d8b7]
private def ordinaryBlock63 : Array Nat := #[0x1d9f470204010b639482ab,0x36c90204010364a4afcf,0x1bcf1702080107669cdbdf,0x19949210503020207678bda95,0x1fc115090301036887cdb7,0x29f10f0502020268a8b2b5,0x6c733170502020269f181bd,0x15e708d101056a9692f7,0x2ebf2701026b99cdeb,0x178901c30701056c9fd4db,0x178d0f0b0503010b6ea99eff,0x6fb6f4101056ed6fcd7,0x3db501056f9eddaf,0x33b71101076fdb80e7,0x14b5069302020270ed809d,0x38d01b50f09010571a3ee87,0xce7038f0303020571d8b1b9,0x1cff1b0f02020272daa1e5,0x36fb0204010373cd9b8f,0x31df0f02020273ffaafd,0x138315090503020375b0bdb9,0x7e101b91103010376a49c83,0x16f503b303010b76de8e8f,0x24eb1d090102778a9cc3,0x2fe5050303020b78a5aab9,0x38563150503010378c5b3ff,0x2789530202027c8d978d,0x4b2b11020602040202027f8d94ad,0x29dd050305020e0180f5b7e1,0x34d5050302030181b196a9,0x2c810b0303020a0182a0f889,0x2be30d050202020185fbb3ad,0xff9690305020d018697bea1,0x129d04a30501020188b8b1d3,0x18bb01b7040203018aa7e991,0x3123210f09020202018b958efd,0x2b810d0303020a018beae4a9,0x3e930105018ce7ca97,0x3af31090705030103018d9298b7,0x4f501f70b040203018e989bd1,0x14d9790304020a0190dccef1,0x4e701a3090502050191899ce1,0x26e701ad01020192cbac83,0x1981170d030202020194ecf2cd,0x19f703040802050196eaa281,0x3cb7020202019789a085,0xec1110d050402030197b48ad1,0x36a305030102019ba888c3,0x33970d020202019bacc29d,0x35d50204020202019bf0b4ad,0x27cd21070105019cf2d6ff,0x25cb0d07050106019e9cf0c3,0x2fb30d05010b019eaa81f7,0x27ab07070203019ee3d781,0x2eb7370102019fa5c68b,0x238d1d0503020301a38786d9,0x149d08af02020201a3c7dfc5,0x2a3020c020a0502020201a3cfa08d,0x2836f450302020601a4ae91d5,0x35af0703010301a5e885e7,0x19a743050302020201a7fd86ed,0x23d10208020402020601a8f48bbd,0x20b301bf03010301adfa8583,0x8bf04910b02020201ae94ccbd]
private def ordinaryBlock64 : Array Nat := #[0x3bdb03010201b1879cdb,0x25d717020402020201b4b8b6e5,0x3ee9010201b7f7a293,0x38d01ed1504020301bbfaaab1,0x18eb029b0302020501bdf98dbd,0x2df31305010201bec0dd8b,0x15d303a90302020a01bf8edf95,0x2ca32903010301c0bfc7bf,0x2cd01d5130303020701c187ce99,0x12f302b10b010501c1b6cce7,0x16831f020405020501c3d1c8e1,0x33a7070302020201c3fedaed,0x1fc3020a05020501c5a4afa1,0x17dd410903020301c5c498d9,0x278b130503020301c7a583a9,0x2e892902020201c7aacb95,0x2db5130302020501c9dc9fad,0x13c102ab0b010201cdc08f8b,0x21e9170b03010301cef7e99f,0x3f8b010201d0d0e4eb,0xebd07d10302020201d0d4c0ad,0x2f2113021003020301d1da92f9,0x3da502020201d2b29de5,0x2f871903010301d2f6cdbb,0x1fef1d070302020601d4a688c5,0x2ceb0d0303020701d4fcefa9,0x5ad02e305020402020601d597ed95,0x249311050204010301d5c2abeb,0x6c106890703020301d69c8e99,0x30c70b07010701d6cfa3f3,0x9f3310f0304020a01d7f7ccf1,0x1cd1b150f05020301d9c9e7a1,0x9c303bf0903010701da928493,0x36f1020402020501db88dd9d,0x33ad1102020201dc84c7ed,0x1eaf450d010201ddd3d283,0x13b30f0b020602020a01dee0d1fd,0x3cb103010501e1b8dbb3,0x3cb503010301e1e394ef,0x38b709010501e2e4bfc7,0xac504dd0703010301e4f0dceb,0x1ebb0f050304010f01e5ee8597,0x9a123020a07010201e6c6be8b,0x1d547130f05010701e8f0f9ef,0x15b10eab010201e98bcfcb,0x188507ab02020201eb9a8edd,0x37ef0702020201ebcafcfd,0x199b4f0705010701f2a3f5c7,0x18c902f10302020201f2a89c95,0x38e709010501f8fbcceb,0x3df102020201fbd5f3d5,0x34d90b03010701fcc0a0d3,0x1c5170d09020603010b0282e9ce9f,0x4934309070503010b028490d087,0x24fb2b070202020284d6b9b5,0x1c890d0903040207028fd0a6f1,0x1917020e09050303022a0293f9ae89,0x731d1709070402030294ed9c91,0x22ef2703040205029df6e291,0x369b07030205029e8aa5e9,0x2cc11b07010502a0abf18f,0x14ad39090303020702a484acb9,0xc8501ef0b05010202a48fddfb,0x13f34733010202a4fc8dfb]
private def ordinaryBlock65 : Array Nat := #[0x14e101ed0703010202a6e4c1bb,0x35c3020403020b02a9db9699,0x28b9170f010202ad91e6db,0x30f50d07010702ad968b9f,0x13db128d010b02ae97f1cf,0x7b304cf1d010202afae97fb,0x1852b1b0f0503010b02b1ce94f7,0x5cf04eb070204010202b2d5d5c3,0x19e1019d020402020202b3e382bd,0x1f8d610702020202b5bbaadd,0x34830f03010602b9d6a18f,0x30bb0d04020302b9f4f4d1,0x8b3018d63010202bbc4f2e3,0x25fb03060204010202bbe5caf3,0x2bbd4303010602bca3ae87,0x24c31b0d02020302bcafaee5,0x1fb50b0504010202bf87efab,0x25af01a303010302c2b48ff3,0x39990b010202c4fdc5e3,0x2f9f53010502c5e6c4df,0x258101b303010602c8fda8e7,0xdb1069b0702020202c9c1bfcd,0x30d7110302020502cda286f5,0x11e3210b050302020602d1b7c085,0xacf07a7020402020202d2a9caf5,0x2fb150d09030402021d02d7cee0e5,0x2fa5070304010302d8b3d697,0x34e50b03020302d9ba8e89,0x2fe34f010502d9cce4f7,0x32bd1503010202dabbfda3,0x13ff01d9050302020602dadae5bd,0x3dc303010202dfdadaf3,0xb9f0181150302020602e095ddcd,0xff301eb1d010202e0a9c3bb,0x3ae10204010602e8fe81c7,0x3be30302020202eac6bb8d,0x1ad01a102060404010c02eba8c6b7,0x36a70705010b02ebf1ee97,0x20f30f0b0303021702ecfe8ca9,0x1e832d1f010502f2fc96cb,0x26e9019503010302f3dafdc7,0x20dd11050304010202f4908e8b,0xde331170303020a02fbc6f7b9,0x37e511010702fcdde88f,0x29c119020402020202fd91b1ad,0x2ed769010503818aadaf,0x11b73f0705030202020384eb9a9d,0x4a37515030401060384f780ef,0x1eed0d050401030386de9fcf,0x1ba907db0202020386ec8985,0x2872f170d05020202038cd5e49d,0x2ac109050303020d038cfcaca9,0x188b59210107038efbda9f,0x18d91b19030202020390c2f1bd,0x1bc94b05020401060398e79ebf,0x4a101e509020403020a03a1dee3e9,0x35930f03010603a2b09897,0x40ab010203a3b4a5f3,0x20896d0503010303aab1c2cb,0x198707cf03010303ac96b4bf,0x1811f1702080503010603ae9ec4ff,0x1d167590d010203b3eeaef3,0xfcb73020405020503b491bca1,0x2ecb0f0503010603b78ebcd7]
private def ordinaryBlock66 : Array Nat := #[0x7bd2913070204010303c0eeb0a7,0x1291068109010203c6f5f0c3,0xd9102b3070204010503c7a3a8af,0x2fb7020805010703c9b79297,0xccf47050404010303cbb3badf,0x3910181170d02020203cdc0dba5,0x3fa502020203ceb4ecbd,0x16cb0ab903010203cecfa9bb,0x2bd14503020303cf8ed2d9,0x25f317050204010203d0a482d3,0x19f105ff03020303d4adddd9,0x40dd010203d795f9fb,0x17c943030403020503daca98a9,0xd93090208030403020d03dda1f4e9,0x26df09050304010f03dde9b8e3,0x40df010503e4c7eb8f,0x31f302060302020a03e6f29085,0xe8b04810903010303eab3ffe3,0x2bfb09030402020703eea4a9b5,0x1bf501a90f010503effd88f7,0x15890f8902020203f2eeb695,0x19f590210020402020703f3a7c5b5,0x26d70b050304020b03f3dce1b1,0x2ae5019902020203fce4c5e5,0x3afb0303020503fd848899,0x25ef1104040102048086a19b,0x2dfd1b020401020485d999c3,0x1eb1130d0303020a0485e289e9,0x21fd590204020202048bfceacd,0x3f539090204060207048df5a5c1,0x1e335170b0204020207048eb7e6d5,0x48502b7150303020b049188bdf9,0x39f102040202020495b9f7cd,0x1de702f3030202060498acd6dd,0x5991d020a050204010304a9e2dabf,0x39ef0f010504b2aecdcf,0x2efd070305020a04b581aae1,0xf8701ef1902020204b6c2ceed,0x1bfb4507020304bceb9181,0xce50f0d090703010504c1c9f2f3,0x8b5028f0b0503010304ca98b593,0x28972d0d010204cb89f4e3,0x31e9150302020204ccaaba9d,0x6b350f0705020403021104ce9fede9,0x3fd702020204d3b3cab5,0x21ed08c3010204d5afe1db,0x20bf2b0b05010704d5d38baf,0x35ed090302020204dfc3f4dd,0x1299090206020405022504e4fcb3a1,0xbe502f30d05011504e9d8a7bf,0x6ad7f19020402020204f085b5d5,0x2fa14f02020204f2dd98a5,0x2cab67030103058083bbb7,0x12f10d070507020d05819dbb81,0x34f30f0501020587beb8db,0x2fc51b040203058eadc9d1,0x1caf730b030106059cede6df,0x28f16903020202059fffd295,0x38e3050302020605a394eadd,0xeb705ef0304010305ac9ed6d7,0x2cf53f05010d05b2d0ba87,0x2be73904020305b396ecf1,0x29db01a903010205c3a1e1db,0x22c345050302020205ccdb9c95]
private def ordinaryBlock67 : Array Nat := #[0x39a50703020305cdc795b9,0x198d1f0f020402020205ce9d9fed,0x4814b13090204010205d3b8ced3,0x2e8d0212010505d3d081cf,0x2e1019b35020402020205e1ded485,0x2fe10f0503020605f28f8cb9,0x3c1022402060302020705f7cac8e5,0x15c3731303020305f7d3f889,0x408902020205f7e4b5f5,0x29f4f1505020403020d05f9ad92e9,0x18914f08020305fdf7d281,0x119305870b0202020686eb8a8d,0x59d01e7150204020206068a88dbbd,0x41e30102068dd8928b,0x4095020202068ec6a385,0x38c3170102068ee0d2bb,0xba7039307050301060691cabac7,0x14e7139f02020206a3978e8d,0x16ab2b0308020706a7dbc681,0x1ba705030b021706b2e6f081,0x2da35303020306b7cec1d9,0x1f8523070503020306b9c0e3c9,0x9b503d10306010b06c7e4adbf,0x3f8d03020306cf888be9,0x139712ab03010e06e3bd8bd3,0xcc93102060305020706e3dfd0e1,0x2fc96102020206ebac888d,0x12cf0dc90302020606f0d5d4a5,0x3b830f010706f7acb1d7,0x169109e3070107078baca8f7,0x79b03ab15070107078d8add87,0x428701050792eea4af,0x3eb1030202050798f18a85,0x2acf09050304010b0799c3b8d3,0xdc101ff470102079ddfc4cb,0x9a705bf1b02020207a0f1c195,0x3eb30302020207a5aef1b5,0xa9d1d11070304020507aa9996d1,0xbef0bad0902020207adee99ad,0x36c11303010207b2c294ab,0x17f704e10702020207b8d497b5,0x318905020404021507bac7bdd1,0x19ad03970f010507c0fb968f,0x3bf730d090702020307c2e8cff5,0x10c717110b07010707cbeba3cf,0xcc169110304021307cf9f96b1,0x7e777030604020307e1f99c91,0x3cdf0303020707e5a58e89,0x35fd070503010607ebe5b0d7,0x78103df09050302030887a29da9,0x2b9f19070501070891f7cbbf,0x3ffd0301050893dc9e93,0x3e102e701f301050894f8e0af,0x37e1070203089ac7b181,0x451d150b0208040205089f878e91,0x399b1b010208b9b3c1eb,0x1ff502100703020508c0fcbdc9,0x139504d506020308e18fe4c1,0x15ab2b130703010508e39f899f,0x32f305030402020608f798c88d,0x40f502020208f7db88c5,0x1ca31f130303020508f9cbd3d9,0x40930301020988c7cceb,0x4f3450d0b0204020202099ceb80c5]
private def ordinaryBlock68 : Array Nat := #[0x3ea704020309a8b8c0f1,0x42dd010509aba696df,0x29ed23020403021709b383e699,0x27d73f0304020709c3c29291,0x2ef65210d05010d09c6babecf,0x2edb1b020402020209dbee8ff5,0x20bd04ab0302020209dd95a5cd,0x27e32f020403020509eca5b4c9,0x12cf0383090302020209f78792fd,0x10a906a717010509fed3d3c7,0x10850ffb020401030a82c3d9bf,0x248d41110202020a8ea8f3c5,0x27af07d501020a95d4baeb,0x6bf018d190602030a98a4a8c1,0xfb50f05060202020a9bf4c8cd,0x42ef01020a9cdb93a3,0x2bcd17110202020aa1eef6dd,0x36b91903010b0aa5edeef7,0x57190f0d0b07030202020ab2efd5ad,0x3299019701020aced8e7db,0x2093108501020adcf7dffb,0xfad0d0907030602170adedbacc1,0x41bb0202020ae9eff58d,0x20f907e50301030aeea0f9ff,0x3b8905030202020b8a949795,0x228d03830402030b90f39d91,0x3dfb0901020b92ee97fb,0x2de307050602060b9687d6c1,0x36970b0901020b999de1b3,0x6b53150902080202050ba7f0e0cd,0x26cf099101020ba99998c3,0x8f33327030502070bb3e495e1,0x37a91f0202020bc0acb3e5,0x17a90a91020401030bc0d3a7b7,0x1edb0d0b02040402050bc5c7efd1,0x1489190f02080202020bd582cee5,0x297018b0f0208030202050be08c83b5,0x17d90183290202020be6a2adb5,0x3789110501020bed9f98b3,0x2dc75d030202020c85f39ff5,0x15e501d13901020c8deb9bc3,0x48501b1018f030202050c8e9d8cd5,0x2bc901f70301070ca2c3ae8b,0x1ef34b0d0302020d0caef795c5,0x2cb715090501060cb5ffccc3,0x3b8f090301030cbbe9bf83,0x3b93090301030ccee3f5cf,0x14935f19020401020cdbe7a493,0x1ee11b170901050ce984cbcf,0x40f10301030cf7d894b7,0x3ead09010b0cfee4d8c7,0x27fb01b1020401020d86a9d1c3,0xdaf25090503040202020d8befe6e5,0xbbd1f020c050302020a0d95b7c78d,0x3ef7020401070db7ebd7af,0x2fc71f0d01020dc2ac9b8b,0x11a3039b02080202020dc8b3b5c5,0x43b501020dd6d8909b,0x34c515020401030de6ecc0ff,0x3ca5020601110e9180e0df,0x43bb010b0e96d8d1ef,0x418d0301030ea9d4fdcb,0x9d701ab0d0b0302030ebf83bac9,0x22af110b050402030ed2effff1]
private def ordinaryBlock69 : Array Nat := #[0x3fe7030202050eeadac6a5,0x408d05010a0ef793b7d3,0x35bd2b0301030effe7caf3,0x1cdd190907020401070f80f598ff,0x3f91020401030f89ccf987,0x7d5f431b0501060f9f96cdf3,0x28b53505020401030fbcd9979f,0x20ad0f09070303020a0fd2cea8b9,0x3f9b020401030fdae68ebf,0xde902fb0902040202050feda7b5d5,0x2b8906b901020fef9b898b,0x3ce91101020ff5b49feb,0x23f3410206030102108cc896c3,0x159b14dd030203108cf691a9,0x41b3030105108dd8c4df,0x42b7020202109788a7a5,0x6d110f090208020403020a109ea4fcf9,0x35f1170302020510a0a4f8b5,0x2a9f028305010710bbc796af,0xb93290f0d0503010c10c0c1c187,0x40b105010210cafcd5b3,0x40b705010b10d797b6af,0x15f501c9090702020210e0b3838d,0x27a7020e0703010210e2ffce93,0x36af0b050203118a97d6e1,0x21b97323010211c184e78b,0x3a811702020211d3d2bbc5,0x28101951d1104020611e0b6a4d1,0x29b73d02040302071298f8e3f9,0xb955f0b050304010312a4c786f7,0x328b130304020b12b4c0bdf1,0x1dd711cd02020212ce80e795,0xdc93d19030402020212edd1d9d5,0x36e9130701071381b6c5f7,0x3bbf05020401031392a9c5f3,0x20d9311f0302031395fecab9,0x18f9048b0f02020213b981c9a5,0x2f8903cb010213bbd4f0f3,0x3ab11702020314a28bb99d,0x3dc90902020214b4acbccd,0x24df0ad502020214b5f99e8d,0xc9309bb0b0302020214b6c6a4bd,0x41ab03020314cc8bfce9,0x18e7312b0204010514ccfff0d7,0x1ef70be903020314d5dfefd9,0x1ddf2f0d0902020214e6bbbf8d,0x28f4b1b170702020314e6d1e18d,0x2cad06c9010514fae5caaf,0x2ff91d070302031599ea97c9,0xf857d270303020515ab98e6d9,0x44a9010515b9efbff7,0x3399130703010215e1f392f3,0x2999270505020315eaad87e1,0x16f30bb10503010315fdc1eaeb,0x238903d9090102168ed7b2a3,0xfcd39270903010f16b4adfeb7,0xcc97515110202021780d89f95,0x3da70703020d1782aad399,0x32b3050404020206179eb4cfb5,0x2feb019103020317a4f9f499,0x17d501d91505011317b6aea7f7,0x40b907010717b789c6df,0x23e11f130502020217c3d5f7cd,0x2d9b2f050302020217c7dee5cd]
private def ordinaryBlock70 : Array Nat := #[0x22bd272503020317dc8ea3d9,0x2d97530503010217ebe89ce3,0xf9306a135010718828ee8e7,0xed7099325010218898ae393,0x16f50197750105188d95bcbf,0x3ce11701021890f0e1fb,0xf8901a3430501061894cda8e3,0x3aa9150301031898a7ddc3,0xb9b5305020407020d18c4b0bd81,0x40cf07010218e6fef9e3,0x18b101db45010218f39e8beb,0x16a30ab509020202199dd699cd,0x9a10285250503010219f28aefa3,0x28cd0d02080204010c19f7a5fb93,0x21c707b70701021aaeafac93,0x4087020401021ab799faf3,0x3693110503010d1ac7cf8aff,0x31dd01930301021ad3c8a9cb,0x35f92905011f1b8dc8ceef,0x9e75f05040404020d1b98b1a991,0x21c101b70905010b1c9cd7c98f,0x2bc1230b030202021ca8dce9b5,0x33ff1702040202021cc3cddf8d,0x7eb6f110f020401021cdcc4fecb,0x4085050202021cded1aafd,0x35a1690202021ce4a385fd,0x1b874f430301031cf49bedd7,0x44ff01021da5dfffe3,0x3929020c020805030302111dbaaee899,0x3b95090701051dd28982d7,0x30c123030401031df6e2fb87,0xeed0bc50f0301051e959e8cf3,0x1f8f04d1050302031e96e7e2f9,0x35e71f0402031eabc4f9f1,0x1dbb130d07050301071ee48ff793,0x21d116c501021f83e48493,0x2ad102bb0701051fc4b4d3ab,0x37fd2b0301032096a9dbdf,0x2d8304c702020220b0b9f895,0x3cc1030402020220d4b2d195,0x2db10283050111218cedc697,0x1e8b01eb0b0302020221b9f4d4e5,0x1509070a0406020521cdb9e5c1,0x33e37b03010a23d6fac28b,0xcdf130d020a0502020323f8d485fd,0x3c8d0d03020323fad9f0f9,0x2def3f030401052498f6b3e3,0x40d90502020224b5e8b7dd,0x1aa1130b05030402020624c6a7f4bd,0x26c31d0f0d010524d6b5c6bf,0x22ff01fb0504020325b0ed8cd1,0x43a703010626b0e9a087,0x21e527190303020526e9c1c889,0x448b02020226efb8bfd5,0x448d02020226f4d596b5,0x45cb010d26f7a9e1e7,0x27cf0bb702020226fdc4aaf5,0xbb903c101cd010227a9878ce3,0x449102020227dc9ccbf5,0x41f50302020227fcd29f85,0x5dd01c917070503010728adf6d5a7,0x4d3d1d0b07050303021f28c6c2b699,0x2bf117130302020528dd83b5fd,0x5c304b501df02020228e3c8808d]
private def ordinaryBlock71 : Array Nat := #[0x1fad02c10905010228f1c0d18b,0x44a502020229cbbed5b5,0x34a1170206010d2aebb6b58f,0x34ad3b0402032af0c385b1,0x2cd102f10501072af7d0c4ff,0x2ff01ab2f0702040202022b85f3e4fd,0x28d14f02040402072b94e3bad1,0x15830b8d050402032bb8d7c9b1,0x44af0202022bb983e7fd,0x32a125030402132d8c90cfb1,0x3e8907030202062d9ae0d8ed,0x3e8d070302021f2da8e8b4a5,0x40b3070202022ecba8acfd,0x34bb170b0202022eefacb0fd,0x2bb9030a030202022f8398fa8d,0x19b3108b0303020b2fc0eea6e9,0x3a97090204020202318aaae4e5,0x168101e5250302020232e2ba8585,0x3c87020802020333a0feecd5,0x169d2d050601023581a7fcd3,0x28d963090302020735a9d48485,0x3f8107050102369cf9a3c3,0x159102df2105010736cbc584a7,0x3acb150302020236dae6e2dd,0x2c8f0cff01023882dc93c3,0x28729230f050304021a389a8cdef1,0x3de91302020238b5fbd3d5,0x1cf317e703010338c587e2d7,0x448903010239a6def7db,0x2d9301dd09010b3ac1cb88af,0x9e101970b050702033bcda1a381,0x46c701053e87c888a7,0xf8108e7210301033ee29bd49f,0x35c10208050302033f83edf1b9,0x4d503b102e903010340a0efc297,0x3a870f0702020240b7ddceb5,0x42930204010341a588afd7,0x3db70907010243b6d6b0bb,0x1bb7696103010345c0f9e8a7,0x31ad0f070304021645c4b8ea91,0x1dd1019d0b0902020245fde280cd,0x35b30f050303020747808ffba9,0x3f70189572f010b478cc7f6c7,0x24fd3d0d020402020247cac0a985,0x2ff315130501074897ddfbff,0x2a850aab03010648e6e5bda7,0x1eab230b050304010b48f2e9b4df,0x46e3010549aceb8cff,0x439d0302020249aecba4bd,0x41f709010249cbed82eb,0x15ef0b93050303022c4aa6e9f599,0x19ed10ef0502034bbeaddfa1,0x17fb05ff03040302054caae8d5a9,0x3089710d01024cbb9795f3,0x3efb0d0301034cc79cd8d3,0x2f135211502060202024db49ee295,0x2aa50195050204010a4debce95f3,0x31d743030402054edc84c591,0x44eb0301064f80cdaacf,0x4f361090c02034fcbfaa081,0x45d702020252b3ffc2dd,0x13d109b3050304021153ae87c891,0x20f703d11302020253b5d7f9f5,0x27a1493102020253c782f5c5]
private def ordinaryBlock72 : Array Nat := #[0x21b30bd70303020554ddc5e8e9,0x2c8b018f020403020555c6e18c89,0x3ccb1d03010356c3facff7,0x1dc504bb0907010556cf9cf5ef,0x42e30204010356eeb5c6ef,0x318d35070302020259fff8f3d5,0x32f135030401035bf987b1cf,0x6d210f0d0705020404020d5bfaa981b1,0x28b1f130b0902060301035cfcc6e0d3,0x479901025d96d0d9fb,0x2adb110902060301035dbb9d93eb,0x28bb020c090503010b5dc6c9dd87,0x33e7090705030202025ec7f0a6dd,0x289b5b02080301025fb2ad8aeb,0x45a703010363838986ab,0x39101c115130304020564c7ebdc91,0x14d701f7450302020565afde8b9d,0x199102bb210302020265fac09fed,0x2fc302fb0302020266b8d5eed5,0x369f15070302020668cfc184fd,0x2bd73105020403020b6aa6c590e9,0x37cd07030601076afca6b6bf,0x39bb4f0301036b82d39fb3,0x3fe3090302036b95a3fef9,0x42cf0303020a6ca5edc5c9,0x15f302d3530301026d8ff59883,0x23b318bf0202026e80c0d4e5,0x3dd9210202026fa4c0c2a5,0x42b3070202027081afa1f5,0x39f711070301067098b2eccf,0x8cf01c513050401057497a780b7,0x27e702080309020a74dfe5ac81,0x3ea3070503010278a2d9828b,0x1887068f090503010b78a8cbcdb7,0x35cd1d0b03010678d9e0d9df,0x25cf170702060204010379c994b3c7,0x3e95170301037af9d288db,0x2dc301cb030402057e8df0bfb1,0xbaf43171302040202070181b2b887fd,0x40e5090301030181e2a5d1eb,0x2ebb15050204040207018395afddd1,0x388307050304010701839987fccb,0x21eb10c10204010301849b9f95e3,0x10d5028d01d50301020187a9a1c993,0x7d303fd09020406020a0189dacad3c1,0x3cbb1d050102018ad9bcf68b,0x23dd03cb0702040102018adababcfb,0x3be502080302020b018b91eee0f5,0x33d702b1030203018cebd3ecb9,0x44c903020205018d8190a8fd,0x239b07e9070302030190bfe8f5b9,0x20a102cf190302030190e3cbcdf9,0xc890691090502040202020191e59af9a5,0x3fc31103010301938ce5c3bf,0x44d903020202019587fb96a5,0x35854b0d01020195fb9d89db,0x39df01f3010701968ddceaaf,0x7d519130408020202019abb89fbad,0x39b76b030103019acbbfcdc7,0x1a9f04a52d030102019ea5fdb9f3,0x28ff2106040103019fe0c9e897,0x10af0197070406010201a0bb8cf2fb,0x11fb05ad0b050204010301a18fdc91c7,0x3ba3050404010201a1f2adaa8b]
private def ordinaryBlock73 : Array Nat := #[0x1ecd04eb090502020201a2effee0fd,0x45cf03020301a3a2e3e4e9,0x59f04bd01cf0204010301a3e4c4f1b7,0x33b303c903010501a3f2e5a1e7,0x47ff010201a78e85eb8b,0x39c57103010201a9898bdba3,0x108304f30206020403021101abbc93a5c9,0x31a93d070204010301ad86bbd1bf,0x1ebd0a9f050204010601adaaa589cf,0x42a111010501aefd81e1e7,0x38a5550302020201b183a6b8ed,0x42f10d010501b1d595a59f,0x329103b105010201b1ebc88ecb,0x26fd0b9309010201b5addbb6cb,0x3481021204020301b5e1c0a8f1,0xa85018925020604020601b6a1acfad1,0x38df018b03010b01b7d4cbccdf,0x3fe5020603010a01b7eeb1f8eb,0x12cb04df021002020201b8e2889fb5,0x1f93049f43010201baadabe1d3,0x2da92f2103020301bc8fe8bf99,0x1a970197390b010501c0f6e5eaaf,0x33d5130f0204010201c3c5b0b093,0x12bf0db905020403020701c889be9b89,0x3dad050305020701cbbea884e1,0x30c901ab0206010b01ccc28ac287,0x199312d23020803010201d19e9d84f3,0x27d501810d0b010201d1aaf2a5ab,0x3cdd040403020501d2a1e9c1b9,0x9f96143130302020201d3ecd292b5,0x48ab010501d5f8ccecff,0x22df22bb010201d7ecd1c6ab,0x3fa12302020201d8dcbea0d5,0x198f692719010201d9bac4cb9b,0x32c30d07050303020d01d9f7c4b4c9,0x2ef701b70705010701dac5fbfba7,0x45bd0302020201dcf685e6cd,0x38fb01db02020201dd93b19bf5,0x20d5210f030404020701e0d48cc1b1,0x21cf07ab23010201e4f79f84f3,0x41ad0903020501e58fb4e0b9,0x1ed902a7030603010201e8f7fde8bb,0x46e903010301e8f989b0b7,0x179f551b020a010501eb9ec1dfff,0x21ad410b08020301ebb8ab9a81,0x79d05cf190f05011601f1ab9fdbaf,0x30a507df0302030281b4eff299,0x3fe907050301030283e0f7959f,0x43e50502030284bdf2efe1,0x42b509030103028af7ff94c7,0x2dd90dd7030103028be1ed9ad7,0x32f91b0d090102028ee5b288db,0x12af04875f030202020290b88fc4c5,0x408b150301030294ea87a1ff,0x3bbb09050303020e0296b39fa989,0x479b03010302999c8aa5ef,0x18cb7765050301030299a9b4f283,0x3bc35f030103029ecefbdee7,0x2cd301b709070105029f949991e3,0x45a30204011602a4c598f7bb,0x29e52d150304010602a6f183dfdf,0x31b7390306010602ad8abbccdb,0x37e715020603010702add3b6f1cf,0x22d50bbf020403020a02aee68c8a89]
private def ordinaryBlock74 : Array Nat := #[0x29c704bd070302020202bf89f69e85,0x278f18e503010202c3d3aaa8a3,0x42c30b03010302c6eb9cecd7,0x32e9078d03010202c7a5fd918b,0x38e50d090502020302cab6a9878d,0x31db049f04020302ccbbe4f0f1,0x3dd6b150f0d0303020702d0eaa0edf9,0x31b90214020402020202d1dc84bbdd,0x41df0704020502d4a890e191,0x34ed029b04020302d89ed386b1,0x38c104fd010502da9fdf9f9f,0x3b9f0208020402020502df9c95f395,0x1abb14b7050204010302e29fdaf5f7,0x31e501e911010202e690a79c83,0x34d10f07030402020202e7da8dbbad,0x488b02020202e7ffe3ced5,0x9ef06e32d17010202eba5b9b7c3,0x2d81433703010302f58ba5dd87,0x8a904f501ef0204010502f7c7c7e9c3,0x17e301ef450503010202fade8ef8e3,0x429b0d03010302fca9838bd7,0x38b505bb010502fff5a8c7ff,0xbc755150d090701020380d38492e3,0x58f5f430306030202020380d9a7a69d,0x3a8317090302030384d1b5eca9,0x21cb01a74d0501020387f4dff6bb,0x36bb3709030203038c8ab68fb9,0x3c9b020a03020202038f80fe8895,0x19d70cbf04040202020398b1939bbd,0x1b8f411b1303020202039ec2b3f0e5,0x3bab0f030402020203a0b1e4acbd,0x33d903870204010303ad8ec2d6df,0x41e1020404020a03b7ca83c8f1,0x3ad35d07010503baabd1c7ff,0x2fd10e9503010303bc9cdbdba3,0x45c10303020e03c4c7a8e7f9,0x3cad09020404020503c794f3dc91,0x47e903010303ca80f3fff7,0x28ab01f73502020203cfa1a18d9d,0x3dcd6b02020203d3fee288c5,0x2cd70295020603010603d4e0e6b88f,0x30b56939010503d7fedfcba7,0x2e8b01e1020404020503da8f8bb9f1,0x2ddd1aa9010503dc94cdde87,0x32df1b1509010503de8f9df4b7,0x6bb02361d0903020603deb9e3cfd9,0x28db02b349010203ed9aa4ef9b,0x23ed13e305020303eed683d6e1,0x2495098f25010203f0bbe1dd8b,0x1ca90ab31104020303f0bf96e7b1,0x199902bd270304020b03f2bcf9eab1,0xed9099d170b030103048a94dffecf,0x3ed93d030107048ae9e0d0d7,0x4f502ed02c90602030496b3a9f7c1,0x228b04ef0905030203049ad5f4cee9,0x449503040103049d88c7e0cb,0x1fcf02f33303020202049ec9c2bff5,0x39d90208020602020a04a08ff39c8d,0x45f30303020a04a8b7ffccd9,0x29c314ff0302020504b5a6bce7f5,0x32bb0b07030404022204bbc3bef7b1,0x29e90dbf0503010304bbc982a58f,0x31c9069d0204010504bfb2f096ab,0x37d309030405020504cb80bee9a1]
private def ordinaryBlock75 : Array Nat := #[0x2cbf15f103010204cd9683e993,0x79d029b02100505020304d3c1a7aee1,0x188f12bb1d03010304fdaf9ab0e3,0xac703cf110b02040302110599d4fe8189,0x31cb11a5020202059fadb4f78d,0x4830191090702060404010305b5d78daab3,0x11c309bd01a703010305b8eaf0bad3,0x11af0ad902ed010205b9cfc293b3,0x11a9432f1b0303020d05b9d4dff7b9,0x41b70f07010605cdf2e19edb,0x229510a70305020705d5cafe8ea1,0x41a5020405020505db9abcfee1,0x38811f0d0302020205e98890eced,0x29f310cf0b010205ebd7c5defb,0x2d8504ed090302030688e091b9f9,0x42df2d01070693f289b0cf,0x2dd73b05020405020b0699f5c78ea1,0x46af0702020206a49f8bd8b5,0x42cb0b07010b06a5c2dc8eff,0x23e501af0d070502020a06c3dfc7fdf5,0x39d707f5010206c3e3e8b2ab,0x4395070502020306c5deedd98d,0x6af02bf150206030402020206c6a2f7dd85,0x3fc55902020206d3bd939cd5,0x46ad0503010606d7ec9ca587,0x1ce301e9170d03020306dbf3f9fb99,0x42a91703010306e19bc1f8b7,0x9ed0899021209010506e6bfd0e6ef,0x44ef0903010b06fc9ae5fbd7,0x35e30212030402050780beae8db1,0x308f01c7330105079bccecd5c7,0x1eb9128b2d0105079da19abc97,0x32890fd303010307a6e1e7fac7,0x29d747020c0204010307bbd38b83bf,0x31d33311020402020207d5cfa9e2fd,0x47ad0204010307d6cfdacdbf,0x1dc501a70f0d0303020d07effed78cd9,0x3ff125030202020883aed48db5,0x28d30ce51701050899f7edadb7,0x3fad0f050302020208a1be95ddcd,0x30d37307050302020608a882e490d5,0x48ad05010b08ae9ac0b9ff,0x13bf048701eb07010508ae9e9b989b,0xbb103af4f31010208aeb5a7f0cb,0x24832b21020405021708af9ac2d5e1,0x4af3010208c09fe6b89b,0x3ed12d0502020208d391808a85,0x48e103020308e6dd9ee3c9,0x45810f02020208e7ade1ddfd,0x478f0b010208e9c1e4f3fb,0x9e701832d0b0502040202020986be96e495,0x3ab31b0902040105098eafccd8b7,0x36b12105030502160990e7d0f6a1,0x1acb05bd0d0b030202050999afedf7dd,0x249b1cf105020202099de7b59cdd,0x3b8515070503010309a5daedc38f,0xa8105a75f050303020709b499cf9be9,0x24dd01a71f050302020209b9f3a393d5,0x3def2b05020509da97d69fa1,0x17f303a92d0903020309dec3c0a689,0x49502cb5b110902020209ecac8da0e5,0x3ac3110b0503010209feefc59ef3,0x1ded0bb3150502020209ffeec1d6c5,0x42c702080301030a8bd786a3bb]
private def ordinaryBlock76 : Array Nat := #[0x1f8b73251d0202020a9285ebdddd,0x49830302030a9a969ea6c9,0x359d06f90701020ab0aec38493,0x1fc74b0f0503040302070ab6acefddf9,0x4b8901020abedae9ee9b,0x2dab179305010d0afbd4b7baef,0x32f702d71901020afde3dafbc3,0x45df0d0202020b919dfbc0fd,0x15bd02ff3707020401060bb699dc96bf,0x2cd50bf3030401030bc9b89e8ce7,0x32d9068f0d01050bcab6d294a7,0x9fb03972715070202030bcff7eab2ad,0x5c9029f01f902040502050bd8cc8184a1,0x41fd17030202020be8eccd82bd,0x289f01ef1d0503010c0beee2eda497,0x30fb11e705010e0c8d96f484ff,0x19df08b901cf0202020c9c95e99dad,0x25ff0d070306030502160ca3c0a3f8e1,0x3b812302040402050cb3e1a6d2b1,0x38b01911b020e0b0301050cc7bec4aeef,0x279d12e90d0202020cd8d7fd8f85,0x1cb711d703040402070ced84f8c5b1,0x3bc11902080202020db7f3c1f685,0x2fbd65330501020dc69e82e7f3,0x45b7020801020dcbe9c88683,0x34b30a8b0701020df2f1b2a68b,0x29f97b210304020d0e81aff9dff1,0xded098d0195050301060ea3aaa78bef,0x17b50d91020802040202020ea4d198e6ad,0x1bad019d711901050ebb94ecbbbf,0x258b019d11030403020b0ed997d684a9,0x208d4f0214050301030eddfb86f6c3,0x3bf32109030202020edfb1f5f4bd,0x32f501b5190301020efb81fad48b,0x368f11020a020401020efbe4d1e8b3,0x23bd21d3020401020f8dd98cfcfb,0x258f03a33f030202050f92ffd1a595,0x46bb090301050fa4a8d3b0ef,0x3faf1b020601020fd095db8db3,0x44a3330107109fdfb187e7,0x39932b110302020610a4f0ccf095,0x25f903bf2309010210adc0c6baab,0x4bcd010510b3efdadaef,0x16f70a83170305021110bfe284b3a1,0x1a89021a02100502020210c4dfb3ddf5,0x6e901c15f2d050202031199f8a085f5,0x11fd61231b06020311c2c49ea0c1,0x40d54903020311d6a3d19bf9,0x4af902020211ee8dfbddc5,0x3ee5171102020212fecabef48d,0x3bdd6709020203139dcdf7a2e5,0x24bd08bf210302020713a7cff7edcd,0x24bf09bb2305010213a8f8bcdabb,0x8f301b54f09070303021413a9b1d0c1f9,0x16a90cad2f020402020213ccb9c7c9f5,0x46c3070302020213f4c99ffe95,0x24a507f10f090202021489ceb09685,0x2dbd25cd01021499e6a79093,0x15ff13b96303010214aed8abb1fb,0x339b77130204010314beaab8bcf7,0x22910ab9250302020214e7c8e6a8f5,0x48b70303020714eeec8cb6f9,0x4695030402020615819db1fea5,0x9fd4f251d1b03010215a192a184eb]
private def ordinaryBlock77 : Array Nat := #[0x449f050304010215c8c8a2d3eb,0x34af453f03010515ebe28ab3bf,0x48d309010216c6a7afb4f3,0x1bcd10bb2907010716eba0c1afef,0x42852107010516f9f9f2bfa7,0x25bd3502100b03010317869d9eedd7,0x1ce10da101e90111178ce2b6d3af,0x4c970102179fefd4e4db,0x32d31a9502020217b9ae87d2fd,0x48f10502020217ba92c0cfad,0x3997170b06020517bbd8b4b9c1,0x37f319110304020517bc9dd9a0f1,0x42a309020403020717dab1deccc9,0x3eaf0b020803020317eee8d4f3a9,0x34870b0206030404021517f184dbdcd1,0x47a505030202021883bbbaf7ed,0x1bd102f1150d03030207188eb095c989,0x3aed01df05020318ecdbb3abe1,0x3cd5790204020206198aacead7fd,0x3baf03af0302020219a7e0f19bc5,0x3dfd02eb0301031a8ff29cd797,0x26af03fb530501021abfa8cfb7bb,0x3cbd020a030502051aedf4a8c3e1,0x2eb501831f02040202051ba790a9f3bd,0x4cb3010b1be5e2e4cc97,0x2fdb0f8d0703010c1c8b8dfcadd7,0x30d515990402031c9798dc9db1,0x24a301a327170202021c98d3aecadd,0x38f52d230302061ccba1fba0a9,0x31931b0f030404020f1cede4be9af1,0x43d707020403020a1dcf8bfad4d9,0x2fbf19b7030202021dffc5f7e0f5,0x3fc101930501021ec698b49dd3,0x4a89030202021efd8becd59d,0x41c71d050301021f99dc97859b,0x49f50701021fb49adff8eb,0x23eb23cd0b01051fb7b0eb84e7,0x409701f30202022099f4eedcb5,0x3cd113110502020220bb96bcafe5,0xed3089b350d04020321baa3dddff1,0x3bcf31020603020321bcd0f789d9,0x348b1911070503010721fbb5fa948f,0xfeb0cd731070204010222b5e3d886bb,0x3dab02e305010622cfdea3f4e3,0x3c8b06a303010322dbc3c3f8cf,0x449717030202062389d5f0e3ad,0x49d10502020223e6b49f88f5,0x4a91070107259cb1eacfef,0x23d511bb030404020a25d18fafaad1,0x49db0502020225dae0faa3ad,0x41d97303010525e9ceecf5d3,0x28c525e305010226a490f0b1bb,0x3fd50d07020402020e26aa91d5b4b5,0x40ed13070302020226e0fd9cd4d5,0x449d0504010326e5fccbd4af,0x3ac767020404020e26efef94e491,0x34eb01a50d0b012626febabee1cf,0x43ff0b0703010227ad80b8a6ab,0x1edf05930f040402020227bdf0dda78d,0x3a935f150301032884d7dec6cf,0x39a10d9f030103289eac809cc7,0x128705cd7f0f03010728b094bdffdb,0x1a9d0485191507010228d6c8f58b83,0x4bb703010228e6fde4e99b]
private def ordinaryBlock78 : Array Nat := #[0x45914d010228fef6b9e8b3,0x12a505d95505020402020629c8aa98b2e5,0x38f90ea10301022a9df1d2f5e3,0x35dd01e9230202022ad9d1bfadad,0x2cfd110907030603010a2b85eabfd4db,0x31e1110f0d0602032cacac9ab0c1,0x47f702040302072ce2dce280c9,0x44b31b030202022cf090c1b8c5,0x48db070301062dc1adfedfcf,0x3ac901c1050402032eb0f0979891,0x41d31105020401022f81fcc3e5f3,0x20b704ad3b090301022fb680fce2ab,0x4aaf040203308b94f4e3d1,0x32b714b10502020330a3e491a2f5,0xffd068b02f111010530ffbc8594db,0x33ef12c90204010231f5ecef8fd3,0x2db701af0b050304021332c0ffb9a991,0x4ae307010536a6f4bfa7af,0x4a9b0502020237fac690b0bd,0x32a902cb1707010238b099edaebb,0x159502854f3903010239e2e8c6bc9b,0x3f9923070502020339fde69dabe5,0x3a9f110b02080202033a8cb3fda29d,0x47bf05030302073a978bc7e4c9,0x39b90b81030202023afc9b9cec95,0x37d908c3050301033cc8838e8d83,0x29d904e335020401033db4ebe7f3ef,0x28a11ef5030402053dbbfa8ea2b1,0x2d9526a50301023edbd38be2db,0x4dc7010b3ee8b5bff1d7,0x30cd13b51101173fa1d3f8af8f,0x2f9509b5190301033fbef193b0d7,0x299707911b0503010240b9e1baf5a3,0x1d8502af0705050402020640e7bdd6c185,0x21fb1b9f3f0105418fd3eadc9f,0x41bd6107010243a0929bbcc3,0x46d7230202024481e1c5fcfd,0x2ef321b705010747eb8af0a5d7,0x27f925c109010549f7c6fdbca7,0x4ddf010d4ab8e3d59fdf,0x4bc305010d4ad4beeea2f7,0x269f03c11d07020401074ad9a3b2e1c7,0xbc3048701d902060402034cefe8b5bdb1,0x35d701bb170402064cf2d5bba8d1,0x47bb0d05010e4ddb8dd98eb7,0x43ad11090301024de7a893c193,0x37db13f70302034edcf5edefd9,0x48f70602034f92fedcf9c1,0x2dfb571f0f0501024f97e489d3db,0x4cef0202024fd2a4fff8d5,0x46970d0303020a50b6cae1cdb9,0x4cf9020202539ea399a3d5,0x2899108f090206010256e58bdbcf93,0x3feb01e9070102579ecea58cab,0x158502a37905030402020a57c4ffdae585,0x4cc303010259e28bdff8c3,0x4b970402035bb3a7cfec91,0x459d1f0701055dafaf9ebedb,0x35ab0f8302040202025de2b5c9e885,0x4d970202025df0f6e583c5,0x2aaf17b7050502035ea0bf92f2e1,0x44bb0503040302075fb8bfaf89d9,0x43d3029b01025fd598fcd18b,0x49dd0304020560c3e9fae9b1]
private def ordinaryBlock79 : Array Nat := #[0x37bb1b8302020261c599a9af8d,0x42f50b0306020566edd6a195c1,0x109b0a89211305020369c5f1acc4e1,0x45c9090602036af9c8d38bc1,0x43831103040202026cf28fce8fa5,0x398302850d030202066cffafe7f4c5,0x4ea501026ff58ca0e0fb,0x41b111050304020771fea1aed5d1,0x39dd01850902040202067280e2a894d5,0x38e9110206020405021172e086b4ada1,0x348f04cf130302020274fbdd88bdfd,0x9a504dd03b90b0303020776cce9f4caf9,0x43b30f050303020e78e0dfb6bfe9,0x30bf1dfb050202027c90cc88fdc5,0x2d9f02996b020401057efa9bddd4f7,0xe9302a5019f040404020b7efcbe86f9d1,0x47c13f01020180bd84ceb7bb,0x30fd07d50f0303020501828ee5d0c589,0x2bbb02b12911020202018987ade8b68d,0x319907976b0105018abe89f7d3bf,0x1f9b109d63040203018afbbfda9891,0x40bd130d090105018ef988a4ceff,0x4ecb0105018fd695e0cbaf,0x268703d969030402050194fbfed8b3b1,0x22e709e502810302030195affad89589,0x4685019f01050199bdc2d9e29f,0x4da9030102019cdfadac8b8b,0x1ff11ea12f030105019efc9a9d88ab,0x2df5218305030102019fc4c8b7bcc3,0x409d0d0b050302021201a1a58fd3fbad,0x2bc724d30503010301a3a793efc5e3,0x1dd508a32b0705020301aae993bcb5e1,0x1fe701dd020a05020404021101ac969bd2e5f1,0x3ee70606010201aec68af18383,0x19c901994f020c0302020201aedbf781ae85,0x4abd0304010301afd580aae1df,0x40b5250b04020301b5aad4fd9eb1,0x19eb01ad3d270d010701b5d3ee8aceaf,0x11d105b70383020603010301b9c0f2d792af,0x9b5018577150b020402020201bc89f5e6e395,0x4df02cb01a3770702020201bf9295dd8ef5,0x27bd18a1090703010201c0c8c2bfa1db,0x31cf4b450903020301c2cee2a2d8b9,0x9f505b904f10f07010501c69dd997b08f,0x209f1fbf05030402020601c6c5ba9aa88d,0x4e9f02020201c7d7b3bcbecd,0x2cc521bf0304020501cba5e5b09cf1,0x26f71bbf0905020301cec5daad95e1,0x24f519fd0b0304020501ced7ae9888d1,0x429d039303010301d7b3f6b680cf,0x3989514d05010201dbabb084c78b,0x3abb230f0904020301dda388e9a1b1,0x3fc7019f0903010201e5a4cbb0b5ab,0x31c32f110b0208010201e7818989cfd3,0x40cb01fb0303020501e7bfd6ad97a9,0x3af917130d05010201eaf3f49492ab,0x27831adb5f010201ed8ed18ad3ab,0x2ad701a33f3b010201eee2aff1f3bb,0x43cb0b040402020201f198c4bce1b5,0x3bf501912103010201f8efe2cc99d3,0x4e8303010301f9b1fd92b0df,0x46d1020a03020301faa99cbaddf9,0x4dc903020301fbbb86d8a6b9,0x1bf913c90d07050302020601fccedc80979d]
private def ordinaryBlock80 : Array Nat := #[0x4fa101130280fa899ceef7,0x478302060502060283f7e7d5eba1,0x22db1be90d0206010602849882b99693,0x2e912bab0302030284c2b6e585f9,0x3e9101b90702030289f0acf2f581,0x33b17d0d0702060107028d87a7eefbb7,0x1974d022e19170701050290adb6dddbf7,0x4aa31d01020291fea5daab93,0x12bd0a991b15050402030297f1b6b2ddb1,0x3de713ab020202029c81dedabb95,0x4887070503020202029c9bfaf2e09d,0x2df709ad1d050203029ff9a3e1dae1,0x38b324db010202a589f2d996b3,0x46a711050302020702a592f3dfbba5,0x3ed501fb0504020302a7e0fe9ef6b1,0x36db710b050304021302a89c9fd982d1,0x2fc104db0b090204010202aa8082ba86b3,0x4da50302020202acfc9a809fdd,0x42a501930702020302bb8abbe390bd,0x4cdd0204010202bbadcca0c993,0x3af502f33b010202c0b1c5a7e9cb,0x36b7594d0503010c02c1d2fa83c0fb,0x29df16f1040403021102c2c2caa2fcf9,0x2adf28cf020402020202c7cec683d485,0x48d5070304020502db87c1e993f1,0x48b51905010202e0adcf8fcbc3,0x4ab70f03010202e3aef0a3a2db,0x3ad501910d0304021302e3c29b83fbf1,0x48b11f03020302e6ddb2eeb9e9,0x36872aa7010202eb8181c1fe9b,0x17ab0da5770505020302f087f7bbe7e1,0x4bc50304020502f08ddfd58ef1,0x39f503f31b03010302f2a58fba8aab,0x33ed6d1f070303022302f3bab4d08b89,0x34df04fd170303020502f79fe3aadfa9,0x3eeb01f30304020205039bcdacaac28d,0x25c322a505060203039f89f2b9afc1,0x31a30389430503010303a4d08cf3ca8f,0x46b5250702020203a7d7a8a3bf8d,0x43af190b04020303b8f3cb93c3d1,0x398d05c90306010d03c49ac6a286df,0x27dd04af150d0503020303c6aeaadfbdf9,0x13e707df572b07010203c7e082b5e48b,0x4f9102020203c88389a0d2d5,0x3d8501cf41010503d4e7df8fcce7,0x4f9702020203dab3a7d2abe5,0x36e504bb018f010203e6f4cbe6c393,0x4db50204010203fba1bcfc90f3,0x28bf06c701a9050301020485fbbca5d0e3,0x50870102048984edca8bf3,0x41dd01df0204020202048bde82e5cfe5,0x41e52509050301060497a6c9d6c9a7,0xfc101bf39210f0b0105049cbbb8e7d6d7,0x48a53b030103049ed096e8969f,0x19f502ff01872b07010504c0c0c795dee7,0x3d9506950d02020204c88fb792d1e5,0x36f9259b03010304e29baecfb5f3,0x4cf50503010204e2f8da95daeb,0x32ff309f010b04ecb592c2c8df,0x23db02ab510d0503020304ede399f4f6a9,0x26f508cd07e302020204fefbcaa48dbd,0x4d8b070202020585aeb2dfff85,0x3985079d110302020205a6aab6d7b4fd,0x42971107020603010205b6c0e7f0ccd3]
private def ordinaryBlock81 : Array Nat := #[0x4eaf0302020505ba958addb6ed,0x3ba906990505020305bfcaf1fd9ee1,0x32b50ae305030403020705c8bbb9ecefb9,0x11a108ed03c52502020305cc97f9eae3fd,0x4cd50902020205d1eab3979e95,0x4bcb050204010205d2aee791b7a3,0x4c8b0903010505d3e1c4ccad9f,0x388702af2d0204010305d3f99490d597,0x4ab3050304021d05deeaf3ee8ed1,0x28e924f3090502020205f290e8bbddfd,0x4cb50304010305f4ca9daeb9d7,0xabf039f634f1102020206818a9f83cafd,0x3d9917090206030302070683faa1eacbf9,0x36cd1f950901020688f5e9a1d9e3,0x238f1aaf2302060107069588b291a1e3,0x4fa703010206bef4bbcdf4fb,0x37cb09a50d09010706c0ec9ed090af,0x45b901df05010206e7aec8a2b8e3,0x4faf03010706fde7f892b4a7,0x3ab95f0d09050202030783c4aed0aded,0x399d01b5490402030785b7e7a190b1,0x49b51502040103079091e2cbadab,0x43dd1f0b09010b0797c98989c597,0x3fd112df0301020797cbdfb5ce8b,0x3aab0c8d070204010307a187e28683db,0x40d308c104020307a49df4e0f3f1,0x45cd27070302020207b0a4adaeb39d,0xdff04c90281410204010507b9b782e7b597,0x4fbb03010307c7deddf7e48f,0x40fb1695010507c8f2ce92d6a7,0x44ad060404020a07dacfe69ef0d1,0x4fc1030103088985a5f0e3a7,0x3dd101b931030103088befd4f59eb7,0x2cfb1acd0f0d0105089890bfb2c88f,0x44dd250505020608a0c5f09ab8a1,0x3cb324d5010508aefc92d396df,0x3d8d128909010508b793a3a9ef8f,0x43d525110302020508bccd82cf9f85,0x26b710bf33050204010308cfaef2b9eb93,0x4dd1020402020509b586e1bedd85,0x2de701d9020a030404020509d382edb3c1b1,0x47f507020405020d09dca9c1ff9ca1,0x45dd04c902020209e7a1cdcfbcbd,0x17d70de105b7050302020a0a9a879cbdfba5,0x1bd3129f018b110301020acba5b783f6f3,0x4cfd090301020aead193e38f8b,0x29b309c906d90301020af8f398a0f59b,0x4ea1070202020b869bf0c4ffdd,0x4af5090503010c0b90a0aefbddbb,0x22e904f3350b02060202030b92e2e1e4e9bd,0x49b70d0b0202020ba5dc9da9ecfd,0x4ecd050202020bc6d78bcdb68d,0x46dd2f05030202020be5ffebd7f695,0x49b105030602070bf693aca3d7c1,0x4bc107050301030bfdccbcc788bf,0x3da10783170202020bffafe4cdd6ad,0x378710cd02080301030ca9fff2d6a0c7,0x45972103040302130cb0e1ba81d599,0x44e70b020a05010b0cc3d3a8e4bbd7,0x16e914b307890b01020cc9ddac8998eb,0x29950bc102d50402030cd590f3eaa3b1,0x33fd27db030302050cdae9c4f3abe9,0x48e705020405020b0cdce0b2ccf1a1,0x51a101070d81d8bda0a0df]
private def ordinaryBlock82 : Array Nat := #[0x17ed0bdb0d04080301020da596f8deb7b3,0x3acf27a90202020dbf8cefd692e5,0x489b02ff01020dc5bcffa2f4b3,0x44d5018b030401020e8ec3b9dbb7cb,0x4cfb05020401020ed5f880ded18b,0x4fa50701050efee781b5f5b7,0x4ba9170302030f8cdee9b4b3b9,0x419305e3050302030fa5c8e1eb94f9,0x3fc90e99030302070fc9d4e1d6a6b9,0x3fcd090208030404020d0fd5f393b8d3f1,0x2bdb24d1230301030fdf85c5a8b1ff,0x8f908d104d90d090501061093c1afc4feb3,0x43e70f030406020510abc2aab589c1,0x2ca112a70208020602020210e0f5e58b81b5,0x27b11ffb190902020211caa5ae85b9f5,0x3d831d8b05010211cc8fb8bcebeb,0x3ce73323020404020a128185d08183b1,0x269118c11b1902020212af8c86a193b5,0x35ef32eb010213d0d7a184e5f3,0x33fb01c70208020406020513e7bfc1d3f9c1,0x44db08fd03010314c1dfc3d7a9eb,0x41a902bf070502020214d59fb4b8f9c5,0x499301bb02020214fce69788d8b5,0x35a715e32903010f1588bb87c5fdff,0x41e90afd05020202178adfdcbee385,0x4ba10504011117c6b4ac8091a7,0x399f0cab0b0503020317c8c5cfc0b1c9,0x8b5058b048d150f0302020218a1efaef1ecdd,0x3efd01bf0d0903010319f5b783eea887,0x32af15950f0903010619feccf188a6e7,0x44bf2b05030502131ab2cccbade0a1,0x23c71497270902040202021ab7f09ed28edd,0x4c83070304020a1ae4daafc59fd1,0x359530e50301051bac84b3f0aa87,0x4db707020401071be0a287edc7c7,0x4d950f0302031beef0fea4a599,0x4681018b070302031ca5d8a49a9d99,0x27ef04991f130f0301031cd3a2a8cea387,0x1ab503c15502160501071d8789d4df97e7,0x27e52391390402031df3d9e7c9bad1,0x528d01021e99bdd2e8e6f3,0x528f01021ecb91c3d6a9f3,0x36e72ce505010d1ee9d9828d9abf,0x46cf0cd501021fd2a2afb5ceab,0x50c7050102209485bba99583,0x1ecf0b8b06e10b03010a20c48bbcf784ab,0x2b87534f1309050202032197dbe0f5afb5,0x4eef0304020521d4e4b3fd9991,0x299b03ed03e3050303020721e7ddbffcc7b9,0x4797371302020222aac1ecaeb3ed,0x2ed51df309020602020323feddb68b9085,0x40eb3d310303020524d693a1cfa8d9,0x47c501c50204010224f5f1c9dda7cb,0x3add02a5250705010e2685d9e8bb8dff,0x28a71bc54511010527fddae9daceff,0x1ad71485170d05030401072888eacc9b84a7,0xdb70beb7f0b03060301032abdd7f1f2efe7,0x308716cd020e0501022ac2e9efb0bfeb,0x46a510af01052ac3d2d9aedff7,0x4aed040404020d2ace85ecde8791,0x4ce9130501132be2e0f9c4f9d7,0x49b951050202022df8ea8382b69d,0x38d92ea503010330d9b59a9495f3,0x44d7018f0b07010631a8cc89e8d7a3]
private def ordinaryBlock83 : Array Nat := #[0x3d9d2cdb010534ddeebee4bbdf,0x3889039b150b030302073589f28fe797e9,0x4af10d020801023795f8f3c3f0eb,0x4ecf0208010738ffbca7a2a6df,0x3deb25970302033dfae291dea4a9,0x20a703cb01fb11020801053e9c9fbea3ffcf,0x4ae1018b0301023fb9f1d8e0e9fb,0x34bf2b910503020202429dffa1c7facd,0x52e3010244d583d8dce7db,0x27c9248701d903010545bb8e9e97b1d7,0x45ed078304020346abb9dbe3c9b1,0x4c890d0b02020248b98ba38d92bd,0x3fd33f1b0f05010b4a84d9e9f7ffff,0x11970f9102bf0902060302034bf0f8fcda9fd9,0x17d311eb03870503040202064ce1cba38fbefd,0x42e12d0f07030302054db880edce87e9,0x4de93f01074ebaa094e9a4bf,0x498f0406030202064f9bd6eeaaf7b5,0x3cd901974d0903010252f0908eb9decb,0x2fbb049b5b05030402020653a994dee8c2ed,0x33f302fb01832f010253d5a983d3bba3,0x11e909ff039b020a0503010254e4ccc097abf3,0x42a71be103010355e3beb184d88b,0x4fb117010256addcf6fc979b,0x4cd9070305020d56e8f4efcd86a1,0x41f1691b0703010356eaa6afcbd0a3,0x42af0ae915010758baf39689e3c7,0x4add1f1301055cc4d1a9b6e6b7,0x4db9370202025fcbd5c890898d,0x2ca9129701d703040207628ac0ddcf84f1,0x4ed7070303020564f6c095edaaa9,0x49f301dd0501026a97f4e081e8bb,0x46a317c101026aedbf9d8cddf3,0x14f504c36d13060401036cbf9793e5cc97,0x4ffd070302036e81eaf6d0e8f9,0xa8706f902c3210d050301026ecd8becfae9cb,0x4ab907050702036fd5b8a0c1d781,0x2ec512b505a903020370b3d2efc6a2b9,0x2f8b2ebd1303010370e8a390b1eec7,0x42d33109070304010270f48febbda3bb,0x38a11b935f010271c0c8c0cccec3,0x50ab11010273cbe7eda1ac9b,0x49e702b103020374e0abc390de89,0x468f04ed0f010274e0baf1bcbeb3,0x51bd0402037ba9fce3ee8a91,0x44bd61330302037edfc0b9fcc6e9,0x2bc515b503870303020b018194c4a6b983b9,0x4c871f0503010b0181bf91b3f8fd87,0x34b50189110b09050402060185f497cc88fed1,0x4e9d07020601070185fcc6968ed0eb,0x1fb906a15902280102018686eaf2d3e6fb,0x3297098103b50b01130187d2cde8b8bebf,0x3d93188304040103018b8cc8f5849edf,0x44a101870d05030203018fc8e7eafdd389,0x45d9211d070301020192f7ae9bccc2a3,0x47d705850402030197888cfecdd6d1,0x4ce1530301030197c49abfe3cfb7,0x50cf090202020197c7ddeadb9fed,0x49d7020803040302130197fba38cd9ada9,0x3eab2ff70105019bacf6a68af187,0x4be5090206030206019bc7bcd7c9c8f9,0x49c34d020403020b019fcbb2daf990a9,0x52830302020601a1f59abc89e1bd,0x48b90aef02020201a2b4be908a9ebd]
private def ordinaryBlock84 : Array Nat := #[0x50a90903010d01a599c5dec4b8d7,0x51c90502020201a8cf81c2c5aead,0x4b8315020603010201a981e2c088cfeb,0x49e34f050302020601a98efadbf6edd5,0x50d30304020b01aab1b083e79db1,0x2e932a930b0903010301aac4f2ecfab2f3,0x3bd51ab108020301abc2f2c79be681,0x19e901d1731d110d03010201afcaa7da859efb,0x4fef0305020501b096f78f8de0a1,0x44a71f0f020405020701bbf2bcc5e787a1,0x22f7098f088d0b0502020201bbf981b7b481b5,0xaab05a102e51b150304020701c392859cb5feb1,0x36ab02c301ab1503010301c3b7cdf9d8fc9f,0x3caf17a34f010201c6889091b0e183,0x48df0fd5010201c8b88498ca85db,0x48af04950204010201c99b88bbeac3db,0x40e107db0d0702020201c99efaee99e185,0x38f32eb10303020501ccc598b2b7b299,0x49ff2f070204010301cf9ff4b69aa0bf,0x51870f010501d4cf8e95d9d78f,0x4eed0b0303020501d5b097a5a6a499,0x3fbb73431102020201d5e7affca5b2ad,0x43a91a810302020201db8bd69fdae0cd,0x52e703010601dc84f3c9dbf497,0x3aa127d90705010201dfb0f5ccd8d99b,0x53cb010201e0e7a5df8cc4f3,0x3fcb21020e090204010501e2d79eedb086cf,0x4ec7030404020701e2fcbdbcdca291,0x48f301df0703010201f2dcbefa8d81ab,0x4ea9150204010201fbece3e39abddb,0x4ea72903020302819bf5fafbfd99,0x51cd050301030282ccfee9c78ebb,0x3a9d713d19030302050283d9e590add5a9,0x3bcd31ed030103028dc4d4f3fe84a7,0x3cc304bb6f050301020291e0939ce2a7eb,0x21bb138f01bb0b02040302050292e4cbb1bceec9,0x37f936bd03010202969ee3ff8bdba3,0x1ceb02b749021009050301020296aac6c5eedd8b,0x4185129305030302170296edaeb2d5b499,0x3bb90485410206020202029eeba1e8fc98a5,0x4daf0187020202029fc887f9a48eb5,0x35f525891b0302020202a485a1ad97bc95,0x32830787553303010302adc3a5809ecbef,0x33c513e91302060204010202b489b88efdd1cb,0x43ef3d230b03010302b7cbdb90ae92cf,0x6d505d701e165150503020302b7fc8580818e89,0x27c720830b09030403021502beee9ea4e8c8c9,0x45ff5d190b010502c3b9a380ede187,0x43e90287110f010202c3c8bbff93acfb,0x39d30b81550703010502c9dbf3b48ac68f,0x4edd0b0703010202cfe8aeded6b9d3,0x4cbb370702020202d2c0e3fae0becd,0x44e96b1d020402020202d3b0c78480bcc5,0x338f26e54d03010302eeffa0d4e492bb,0x48910f020e0302020602f5f4e5b7b0e6ed,0x5495010202f7f282eee882eb,0x368318cd350703010202fec896d28cde93,0x52ef0501110390d8a9fa8eab87,0x3f951ea9070302020603939e9d87dcaf9d,0x3f97350f0208050402060394ef97b39ba5f1,0x27ad0bc906b51b03010503a6acc8fad49f87,0x20d3069101d701c30204010303afa8ea98f1af97,0x478b311f05020303b09d84f1d490a1,0x4abf04eb03020303b1c1dddea0ecd9]
private def ordinaryBlock85 : Array Nat := #[0x24f908e3534117010203c0a8d2de9e9f9b,0x28dd23c56d19010503c2cb908bf9d197,0x3ff918c30f03020503d1bab7b8989d89,0x44cb1fd503010303d889a6b6fc87b7,0x52a70303020a03dbb3f4a7dee499,0x508f1105010203eca8f7e0a9c493,0x4d910f020404020703f59a88c3bdcff1,0x53dd0202020484d29199e48de5,0x2cf907ad45150702030485869da3999381,0x3fa929b5020401060499ffbe89ebb5ef,0x4aff01f909010204a0d3f0a59181a3,0x3ac10fe32b0d02020304a9bb92e4abe7bd,0x4dd302e3010504b3888cbb91c0d7,0x35b90da902af0f010204b3b985f0a7c1db,0x4a9701e90703010304c2f5f9d4bfe8d7,0x4b8502a10204010304c4bfa199b9f59f,0x37bd5753150907010204d0fb85c2c7e083,0x4da7330503011104d7938fb881f3af,0x3a8d01b501a31307010b04d79c9eb8bbfbff,0x4cc56d0502020204d982e5a5b49ffd,0x41cb0a8f0702060202020584eb9cffcca4d5,0x50a741010505a387cd9ddccad7,0x28e30c911f1105020404020705b6befb88c091f1,0x37c7351109030606020705f2fba5b2d1bcc1,0x3fef05bb230d0202020682bcfe87a1a1a5,0x3dd30ef92f070202020683d7b2f096b3c5,0x4b9f04f903020306acf2f0e6dcc0f9,0x4da3090307020706b483c89ea48181,0x36a1118f08b903010306e7abf781dccda7,0x45936923060203078eb6cc9799d8c1,0x459f05f1130302020207919196ab8591cd,0x44f72d23030403021707afacbfa1b38e99,0x419f5b470f030202060889c685ae92aaf5,0x54c302020208b692d3cff8919d,0x33d31cd10bc3010208dbafd7a189f7c3,0x2799139103a777010508dcde8490c292bf,0x43e1089d02080302020208e2d6e3e0a9b4e5,0x52c507030106098dcb96c9f9bda7,0x55a1010b09a1f68b858fc087,0x549b03010309a4b0e0e8a4c693,0x51ed1f010509f681aa92ed8497,0x4bf70f0d030401020aaf82ea9fc3d6b3,0x3ea527e1110202020ab3f8b1c795d585,0x3ebf37ed01070ad5d9a8b2af928f,0x3bf133c9020401050aea9dc7d4cbf1fb,0x52cd030402070af2d3cfe3d8f6d1,0x478712fd050301020aff9aaaf7e1ccbb,0x42db028d350602030b94f9ededfe9ac1,0x40832ba90901020bb4e0e9c782f5e3,0x538b0303020d0bd5a5f3d6dff6e9,0x48a918f30301030cb99dd5adaefdcb,0x49c10289040401060cc9a7b2eccad797,0x4bfd0b0902060301020d8bcd8dc9f086f3,0x4edb2b02040202050dc0e3c091bbc295,0x1df903d101ed5b0b02040202060deba9d396dbbd8d,0x3cfb138d0b070304020a0df0abc5d396f191,0x17990ecd02cd5f070402030eacf193c4ade3f1,0x349929a117070501020ecbc4c8def082a3,0x4ec1490303020d0ee9a4acfeac9ea9,0x4f9d170b0202020ef4a588ebf0ccdd,0x54df0301020f94d7d28592c6ab,0x54e10301020f95b2e7faf48de3,0x3c8f2cc3050303020e0f9df0bbb4c796f9,0x38d118df03890302030fbaefdee0b293a9]
private def ordinaryBlock86 : Array Nat := #[0x42e50ad30f0903010510ecb6b4e1868dfb,0x48e54705040402020210edb6adafa180ad,0x43cf2aa1030203118feaf3b08da489,0x4db127020404020511ac9182c384ed91,0x38a331af1902020211c3ebed8abfbeed,0x42c5471f0b07030202051283d79df8ffeab5,0x4eb305c901051285f386cfecdcb7,0x48d101ad3903010312aeefb1e3a5f4ef,0x308b01f55519150702020312bdc2c5bf84a28d,0x49eb0af90303020713948fd8bde4e299,0x6c901d51d13030a070504010313a6b08882c5fcf3,0x33e11e9904bf0302020213dad9e3b8c4b49d,0x3ef90ee70208030402020d1490b4dcd79c91fd,0x3ff702b1150d020403020e14d987f5d6e9fe99,0x13d703d71d19130d090503020d15c8a6f7bceeec89,0x55df010216a9f3dbdbfcb583,0x2fad1cb52f0d09030102178c89acba8bf7eb,0x23cf21951aa305010217a2e49d89fbaabb,0x489f1dcb03010217abe486ca84c3a3,0x268d03bb02fd211304020317ba8eafda90cbf1,0x2cb324e5118b02020217be8ee981b18b95,0x53f30502020317d79ad4d6a0fd85,0x43c909ff290204010317e6a5ddf9d2e8fb,0x3af117b13b070302020617f88ac6f1fec3ad,0x40af1a87390301021884ae98e8c1bb9b,0x36eb01851f150d050303020b18f1c2a085c2d999,0x489d1e9303010619c2a782ddd8e9af,0x499701972b05010719d182b0ca9490d7,0x4b8f6507030402051a85bacabbf8c8f1,0x39a9379f050302031bcea0d4889ccc89,0x48a11ecb0301031bebb4b4d7acd8ab,0x3eb90cc50d020a0301051ca4fb9a8db796f3,0x42ad019b3f170302031cd49b8fdc93cb99,0x43d12fd70202021da38cbea580bd9d,0x51e507030402111dd3828cfdee8891,0x42e907c104ab01021e98bbbbb595e283,0x3eff12d3020a050302031ec19bfdfbc2aba9,0x51a7150204010b1ed1b483a2a7f197,0x50ff2905010d1ef8edd0b89591af,0x3f85379d03010520d5f0d9ace69af7,0x3e99109f1b110501072191cfc794c2e1f7,0x11c10adf01af021009050303021121dac28dc9df94c9,0x26ad10890fd92703010521fcaac3b286acef,0x1deb0f9309d35d0502020223a687e4effbe6b5,0x41fb01b367090204010223c9d8a1a2e0fef3,0x4ee707c701052494ddc9a7dda0e7,0x3d8b2ead07020324da91d3fcc9df81,0x4ebf690703010e279ce2dfe6c7bfe7,0x23ef1ec91c870204010528c18abea3e0c9af,0x3bb735cb020601072bcdf2b5a6f0f3e7,0x3edb26eb0b050301032ce9aec0a39cd2d3,0x3ad139b1030302052ec0fde1d3c1b6d9,0x42e705e51f170202022fbeb3a48997b8b5,0x308d1993019f13030302052fdc8894d5e892b9,0x3db917a104ab0202022fed93c8a3f9a7cd,0x3aa32e8579010b31cdd7bc918ddbbf,0x4bc910f303020335daa88090929bb9,0x539d050204010735fccef6d8f2a3f3,0x2fdd298103d905020202378bbaef9982a0dd,0x47cf1c9b0b010237f49fa8d9d3ddc3,0x54f30204010338acb5f3968286ff,0x4deb0b8b0202023aa8bdb5ac81e2bd,0x52a10f0901023ae7b4afa3ad8683,0x2fe91cab05b90d0301023bd3a693a5fcbb93]
private def ordinaryBlock87 : Array Nat := #[0x4fe9058d01053df8a396b894a0ef,0x4ee31309070301034190aface880918f,0x25d51ff301ef13050302020241958dfdf2a4e685,0x53b50208010543dd8c96f3be9caf,0x39e51cc503e1030202024494d7ff9ebc9bf5,0x499110a10903010344faaa96cca6fd9f,0x4abb1d19030602074990d6c8cac0e4c1,0x259922b322990301034999f683e6eaf5ff,0x52db0206030202064c9fcaf2e6fe94e5,0x4f9b511301054ed489fa80b6b2c7,0x37991cad17150703010350ec87b1868196e3,0x54f10702020253d7e4f9fae4cc95,0x52991d07010253ffdafe84eaf093,0x3ceb2ec72b02020254b18da2d4a1d7bd,0x3fff15e52f0703020654b7b6ddbeb8b8e9,0x229315fb05935d0303020755e69fd0b3a5a2f9,0x44f5150d0903060204010655ecf5e8c2a1a5cf,0x368901d5231f13050204010259c6ffc8b69db3ab,0x529503060301035c9ef2bc92d4f693,0x19ed17970ba703c10202025cd0e891bd9ae38d,0x41ff25bb1f0202025ecc9cf7cafda4a5,0x4d9d0cf903020360e0f0d5ecbbf3c9,0x4cd11abd010761bebdf0afd1f8a7,0x568103010d658ac6bcc6a4d3e3,0x3ef3329b0b03010365ebd9a3ddf1a1df,0x53af0f03020366c6a6ada3bbc889,0x3fd91af1150704020366c6c993d78fb7f1,0x44fd01cf4f040401036e99d5ddfead83fb,0x37f124c1250306010777a4f4b4bac4da9f,0x46fd20f5030402077999d6e9e2b6beb1,0x4ced0aed020401037fce81ced8d89bd7,0x409b069d02e305030202020182dfb197968bca95,0x4bbf0ef3070202020184cbccc8afe4c0b5,0x369101ab0199040802040103018889da82d4f7eaaf,0x27b31fdd13870d0301030188cbf1face978edf,0x46b333af0102018a9297a4d4c081c3,0xdbd0697058502cf1109030103018fb8b289edf9c9ff,0x3b9707c73b11070303021f018fc3c1c7a095e699,0x4ccf0197030702070191ecfb9bb387cb81,0x3ce515a508950501020196cb8ebda4b994d3,0x30f11dbd02993d020202019a94b3d9e6a4dbdd,0x3cf137850d020202019ced91da949ea7b5,0x42991da1020a05010d01a4aac693aeff83ff,0x47ab31eb010201abc8c3a8c9f3d1bb,0x26850abf08c3251f02020201afeeabb5eb97aba5,0x318328956953010201b7c8faf6c6e2a4bb,0x44e10ba92b050302020701b9af80979ff8ebcd,0x518b0b070304020b01c0cadd9fc2ee9ab1,0x50c54b0b02020201c290bc95e2bffefd,0x57ad010d01c2fcfbe0dfa3f0cf,0x3ec11ac9048503020301c6b1db8ca9e0fa89,0x2ee50252292709020402020701c8a6d4cab1eed9ad,0x4fd30d8d010701c8d6c9b5dadedcc7,0x49ef0cd10306020a01caedc79cd1adadc1,0x3fcf30e91702020201cdb18ed8fdceba95,0x49991c9f0f010701d18dd7feceaf82d7,0x48ef04df0281010201d1db94c9a095d19b,0x35872cc705ef03010201d2b4fda2fd83d6a3,0x3f9f02d53d0f0b04020301d7ea8695f3d488d1,0x389327bb0f030405020501dad186ccd299e1a1,0x4ce301813303010301dbeaf4d5efb29897,0x53cf0306011301dcc2e6f7f5d7a19f,0x51d92311010201e88ec6c4b090bd83,0x40f938c705010201ef80fd95e4af8dcb]
private def ordinaryBlock88 : Array Nat := #[0x54c50704020301efc490e99682edd1,0x4fb308dd03010201f1c2add98d92908b,0x53d907020402020a01f2e6d1d4ccdbf9bd,0x479d03b101b10204010301f6f4e4cdf6e5c9ff,0x51c153030302070292d2f5c9eae0dac9,0x48f91d970304020a0295f3df8fe3a6a5f1,0x28eb1adf0f991d030202020297bdc39baec8cff5,0x4e8f018d0208030103029ca1a9eba3f7d8ff,0x46b1059701ef070105029ecfe7f794bffed7,0x3ae333814303010b02a0859889b78fa9eb,0xad703a5029d01f31d07050303020b02a3e0b6a4d1a4daf9,0x46b91ff71d02020202abbebdb799be92bd,0x57cf010502ad969cfac8f2a9a7,0x2ee726951b9903010202aed5c9d4abe1a5c3,0x57d1010202b4a8e7b3ccc9b7bb,0x458901e9018137010502b5ccb5ac888c819f,0x46db2aad0503010302be89b9aea9eb9797,0x50fb2523011102c1fcb8ecee82d1a7,0x5097110f0703010302c2c8fcaa90c7e8f3,0x538f1f0302020202c98d84aae1c596cd,0x12eb069702ef01c5270305020d02d1f1c481a0a796e1,0x35b132b101e505010202e6c2d7ca93bedeab,0x4ca301ad3b05010202fc99accc89c59bab,0x57850301030386fed3f3addce49f,0x55931d0102038b8bcfcb9cf1c7c3,0x55d50f0105038bb5dedb90b79fbf,0x57e50102038ce3b698d3c1f493,0x31e32ab71b9d0102038ddcdbde85ba84e3,0x4cab6f0f0d030103038fe7f683f4c9a39f,0x4c95148d070202020398a1ade0d0c9f68d,0x45c310db350502030398b597f19eb891a1,0x57ed0102039ae29db1fb9cf4ab,0x40ad2ae92b05010203a8e586e8b8c6bccb,0x3b8d18e3690d0503010a03b8a0e2ead1b4e1eb,0x27f51df504db01af03020303d6be9998ffeec2d9,0x3fb1279101bd03010303e5d299a3e1939abf,0x4f8906c30b0105048081b5af9af5eee7,0x349d05c904b70308050301110482feccce849adcb7,0x51db01c303020207049190b3f1eda4eda5,0x3df527bf02c10301020492efe8b6acb5e3eb,0x20bb13ed0f956f070301020498d5a5c8a2bcf0a3,0x3ba110bb1d09070503030227049a868a84ca919199,0x54dd0f0302020204b7fcadf9caa1a285,0x50eb1d0b0503010304df89e5e3828193a7,0x44c139c902020204eaf788bbc6dafc85,0x4ba325b703010304eea8eeb3c7bf86c7,0x4ca127ed010504eeb99bcd86a687d7,0x51b704ab03010204f0d2848dbcadcee3,0x4adf03e101af0202020590d8f89ac1a89fad,0x349125e13127050203059aaabbd6ece097e1,0x4d8903af0b0502030681edf3dbc1e6ece1,0x2fcf1791079f110305020a06ceaaacc4b5cec0e1,0x3ae701ed7721190b010206e9b1e7d4a49de6e3,0x52cb1d1b010b0788ddb9d6b7defb87,0x56c7050301070789ddf7f6bb8cfcdb,0x56a10703010307c9fb88cb87f5a98f,0x48cf29a70503010607d0eef1b1fb8da8e7,0x49e513ad0d0303020d07d1f9d5eefcdc93c9,0x53eb150503010208938f82b7a4f5c7b3,0x54911b0204010308a9aad4a5ad9487c7,0x39cd01e1473f2b09010708ca95f4dfc381b9af,0x4bd109e9610102098da7c7d4808df9bb,0x43f114a9470208010709f68bb1e2b8e2e8f7,0x52bd0b02080501020aa1ca87be9af0aaa3]
private def ordinaryBlock89 : Array Nat := #[0x428f34e10f0301030abd88a497cca6928b,0xb830afd03a7029501b7070301050adea5b0bbffc4c2e3,0x51e105fd0301030af9bd8cdbcc99d99f,0x57a30402030b98eff986e3d6b5b1,0x52856105030202020ba184de96cec9c2dd,0x4ed51b850301030be79cd9d49ab7b0c7,0x539f0f0d0302030c9ba2d1a4dfedefd9,0x57bf030202050ca0f8ce96898af9fd,0x45e52cf102060301030d9b95c492c3c5cbbf,0x499f11c501f101050db9b8f2988cd5ce87,0x33cd299f07d90d0301030e89b9eeeefaecccf7,0x41a316a108d70701020fc0ada3b6c7b5b68b,0x56f702040202020fdcd8e7b99bc6a6ed,0x2c8513f502db3f2d03010210c3b6b39e80f4defb,0x58cd02020210c4c1cfc7b593b595,0x2bef29f514b30f03010310ccb0bb89de808dc7,0x55a5090703010710f2e7f5efe8b9c4b3,0x57bb020401021185ce9aefebd4e2f3,0x4aab218b0206020202138fb696dfa8a6e1f5,0x40a1409f03020313d18c9bdb92948b89,0x1a9915cb0ec77b290301051685c1aab8c8aae6b7,0x378f36cb02cd05010b16b2a1b4cab8b481cf,0x549f2507020202178580d88cf5a8b1dd,0x48cb02d301951103010318f1fcb4aba487f9c7,0x49892ca70902020219b8d1e69985ceb6a5,0x45991a893d1701021ab1b5f4f1bcea8ee3,0x41b540c90301021c8c91f0e1abbea4e3,0x39f334ef099f01051cbbb3a7e289d6c6ef,0x44fb11c30eaf0202021fe6ccd9bc9affc3bd,0x4587389d070202021fe892d0a5e6af8f9d,0x5483730302020221bbf7b2ceca9dcfa5,0x2a8714b9039f01d73f010523a8ceb594928bf7b7,0x3d810bf502e311020603010324c7e7decf96a7b5c7,0x4c9d31e7010524ee9285b1f088ff97,0x46d915f901950702020225fdb18d99eeb5b4c5,0x55af1f0402032789d0e7dfbbe0eed1,0x388b24c91cbd05010228da88e6f3b3c6adb3,0x58a70402032991d0c5ac98d2e9d1,0x4ff922f101022a84decbfbc7ddf6eb,0x55e30b02040202022ad3eecaf996deb7f5,0x4ad310b337020401032bdcc4c1e9b5f6f7f7,0x56fd030502052c8dc7a3bac1e4c2a1,0x40a507df01a30505040202022da1b6f6d6dca1c3f5,0x43bd2fe7410301052ddce8e0acecbba7ef,0x59ad01022e8a81b099ead0e3bb,0x48bf36ad0501112fd4c1eaf3efcdc1e7,0x51b3168f0202023084fbb6a3e7add7e5,0x50cd20cf010232958982f3c4c090cb,0x3ca9398b018103010332db9287d4aabbd393,0x53fb490d010233ffaea0e4dfb2cdeb,0x508101fb0d020402020734c8a4b7d0e386978d,0x389135890285020402020234d9cefbf7bcbaff95,0x55e5110303020535d6e7f88bd2cdcbb9,0x57b30d02020236bdacb086ebd2a4e5,0x51c50cdb07010238ebdfd8fae998cffb,0x35ff269d219b050102399f998983d1feab9b,0x4f9318bd050301063ea7a799f7d6b5a3d7,0x3bad16cf08f91f030202063ee5f79ac8b38a9185,0x509d03f707050302033f9c96f889e0d6e799,0x59b901023fcd99b2f8b5ff86fb,0x48d914af3d1101053ff296fd9be5ec8dbf,0x55813f0204010240c2ece4948192fbb3,0x46e5389703030205428fdfa686ba9baff9,0x1d9b03e7039702f1351703020344e0b0ad96ebbbc8d9]
private def ordinaryBlock90 : Array Nat := #[0x4eff21f705010e46acebed9187b4b4e7,0x418f2a9709050802034b98b9ed86bdbaa281,0x3a8b19ab0da90f030302144d8f85e0a3d19afdf9,0x3cf331bb2909030302054de2cbe19cb9dae399,0x58db0402034de58de6b8f7f0e8f1,0x3ec532a50b07030502054eede3ece48f82f0a1,0x49d938cf0202024fb0f395ed83b9a4fd,0x52e15b0b04020355b5b7ebbfa6ffd0b1,0x3bc738db6505020202579193c4bba5deeb85,0x57f1070302035bdff1808689bbc3e9,0x4e8d17dd0702035df2d298c0eb8cc181,0x2cb126d304cf110d070202025fa4c7c8b2bc93d29d,0x4ae71ed13d0202025fc7bde482e0eaacbd,0x519b5b02060304010363c39ec8f3c7ad81ff,0x49a124b54b020202649181cf8dd7b8e89d,0x53970fb9010766bc8fcf959ddf8fef,0x4cb123850903020366fecea1c3dfacd7c9,0x46f12b9501bb01026ab4efb9e5eea3c9c3,0x3dbb1db901eb2b0402036ac49ae9aaca92e891,0x56871d0204010372d1d8bed78a89a6af,0x55bf0503040402167caefeebc3cebfc5f1,0x328d1aa501c165070602037ebffba3ec84a1aac1,0x528702b3070303020d0180aee08dbea6d0ba89,0x53f973020601130180d3a899fece87f8ff,0x55c5090502040202020186e5b5c9e3d5d4f0b5,0x51810c97130102018dcbdddccefd8cf1bb,0x45c52bf7019b0301050192cfca8aecf9b8d787,0x56b7190204010f0193e58fdc8bc88895cf,0x34a32a8d019f2d07030202020193fad6bbadbafdd1b5,0x3ec71eff08b102060301060194d2e1dde1e3e5e2f7,0x358d14db0e8d07a3010d019a8ba3cd8fd9e384ef,0x37c1038f029f7f020408020a019ee1aacc9991a4be81,0x43813a9111050102019fa4bbdba4b8a6e9db,0x469d37810503030213019ff4a6f8f8d8b8e2d9,0x59a305011701aab88e8cdeb4cfdcff,0x528101a73d02020201b2b79fafa487e8bdf5,0x37c51cf50ab1390502020201c2efd7e0d4999fea8d,0x4c9102a3018f050303020701c4f0e9f8e7e5b4c489,0x16db10ad02d7510705030b020b01cecce782a38accd081,0x2d8923a304c53b2103010301e5e5faecf2b1c0969f,0x50935f090504040102028d8b87f89ca791a2db,0x4df91da90b070105028ff494a6df9395acff,0x559702180301030295bcd9c7b393a2a4bf,0x4caf36b502020202a186938dbae18cbdfd,0x52df712f03010702a79189ff93cdd2f3ff,0x4fcb4543070303020502adb1ee96dcaacdf9e9,0x43a30885019b4b0b02020202aef4f38dc3c0f0c8d5,0x4c9f06c95d050204010302c8d687b6ba81dce89f,0x40d134fd630503010302cadac0b8aed7fecfc7,0x52d5038f020404020a02cbacafdbbddb91f891,0x589f070502020202d2cfcaac98ed91adf5,0x4ad735a50303020502d7f394abd5ca98b9f9,0x58c91b010202d880f9eddc8b98b99b,0x59a904020302e0d895a78985ace6f1,0x54cb0907020405020502f8dd8bfe888fbf91e1,0x4ca530f90303020702fcb7f8bf83f7afbfb9,0x51f71713090703010202fcc18f83b1ff988bfb,0x3bfd0ecb0b9b5d0503010c0380a8e1a7bef6b1db8f,0x4ddb02cf2f0f070102038ae29fafd19edfe7fb,0x50b716a50703020206038bbeb4fb83e9f081c5,0x428927c1110d070503010603ae97dd868599f8b9cf,0x53a1099f0502020203bec9f1c1c39687fdb5,0x4ded269919010203cabca0c5968dcd928b,0x3f9304d303fd02fd0503020303d1d79de2f9b5a4c589]
private def ordinaryBlock91 : Array Nat := #[0x45a532db02b1010d03d6f1fddbb091c3a987,0x39cb318b0f0208050305020b03eab4d5e3a3f8c897a1,0x49bd238101dd0301020488cc9acbc7de9285cb,0x47892ad302ab030103049b9af1aca0e5819dbb,0x53a519130502040107049da5cefed1aad5a997,0x40fd0eeb06dd43070105049f97d68cd3a8dae1df,0x49c72ccd0185010b04b0cbc0c7f2f7ce92d7,0x55bb028907010204c89f80bdc9dca88b93,0x499526d50b070502030584cec08c88aa95a2e1,0x57e1290301050598a4adf2bf86fcbfdf,0x48a33e970302020205a7b9cbe0cd8c9fbe85,0x51bb239703020305abb4b389a08feedd89,0x51970b8d090702020305be9c94daf0b5d3cd85,0x45ab2eeb15030403020705cbb4ea82f1bf88a0b9,0x508301c55913011305e4d7b8beeff9f3edb7,0x54d727070504020305ebcfb3e7add28ed0f1,0x3e9d2a9b0df306020305f38adf8a97b9bdf4c1,0x3ca724ed018b790503010c05fceab79bb1b7b5a48f,0x53c3490d090202020689d3bebfd48eb0bde5,0x4bed08fd018b21010506aecead9ff1faf9caef,0x51f15d021205010206c7f08ae090fa80c0d3,0x418303b302a9028507020307be98ccb7998bee9981,0x4a9d0da301bf070303020507d6ffd4ccb4c28989f9,0x3d893b9901c70303020a07dbcbee81aa8d9dbbf9,0x57fb0f0502030897bda8f9cefebdf3a1,0x55cf09070306020f08b0a9ffae8cfda692c1,0x418728a310ff0502020208c2e7a4c49597a0fdf5,0x41c105ab02bd27110503010c08ccbcc9bddad4ac86e3,0x52b17b1b06020308f089b9fcb3b398c9c1,0x4aad1edd03dd03010209e8ed8fbbdcad9dc893,0x4df504e902db0502030a83f4c082ae81e1d6e1,0x50d5249d070202020aab9fb0e2b7cfd796ad,0x48e32df902bf01050ae4ffb4dcf89afd9fdf,0x59e9070202030bdefedea2c688fcc0bd,0x54a9210f0b0302030beea9f4de8cbcb792a9,0x51a9029d1302060301020c82ebe5fbda9fb797f3,0x49ed1cb301db0f01050cb48df7d782a3e398d7,0x58ab0206030302070d90c8cac3cbae8a99c9,0x38cb0aad089906f5050402030dbdd9f4e5feee8c97f1,0x58c30b070301030ed5fbe5caefa389aab7,0x59870502040202020fdefdb69dc495c388f5,0x4ce522f31b0503010210abc9bd88f1b1ebf3c3,0x47f13e8f0206010d10cbbee287eee5a0e097,0x4aa7188102b70b02020212bce1ddb69ea1c8e9f5,0x3dc113c50aab0f02080402031585b5b4b0f7e5adebd1,0x20cb19bf14bf0fb1020603010b15f2c7fad1cdbca7879b,0x5a830f010d16a9a196aff69fa68ca7,0x5bc5010217dcd3e9bc98f8eea4d3,0x59e713010217f0cde49491b2ddcfc3,0x52eb41021605010717f192f1efe8fcedbea7,0x50f733cf010518aea38de0a3d1f0cec7,0x54f92713050302020218f0d0818090a3a4d08d,0x54e501ab110402031a8db6ea88e4f9aebef1,0x31f530812f8f020401021ae98192f2d78bdff593,0x58e30905030202021aebe2fbdbe8dffac095,0x58c1370501061bdefcdefd88dd8ebafb,0x50952ded050202021ce8f6c1e7fee1b3e1dd,0x52c902a90d02060301021dc6e7ebf0e2ceb498a3,0x4a8d02f7571707030401031ddbd4b6f8fdcfa0cbf7,0x3dd539cf5702080302031ea1add48afac6c0ead9,0x3adb10b908fb0281190202021f84f8a3a7cbe4cae09d,0x48f519b501f1190301031fe084a89fbaf8b088cf,0x37b32d870fb10293010522a3d090bee4daafa79f,0x58ff0f0303020524c7cfead5cfe096ccd9]
private def ordinaryBlock92 : Array Nat := #[0x41c53a990c9d010228cfd5efba959291b98b,0x508d02019811030202022989f2c9d8c9c68ad4cd,0x49813cf5050204010229b4a084f3acc395899b,0x47ef18a301e55d0202022ca7ac8eb7b284fee7e5,0x4dd512e34d050303020b2cdbb4a382a387d8dbd9,0x55c306b7050301022ce2f89fc5abb8b8e5ab,0x3bd338d704dd0b030202052ff19bb1fd8ff3da9785,0x44e543f503040103308be5b98ea7f7d1dac7,0x3cbf278103e7630902020230ccfadab6df879ed2f5,0x30d11cb9119d7f3303010231e88490d3ef93b0d783,0x50af05e101990703010a32fe9c91cab383e5d5b3,0x58e9110703010333bfadf4a689b8f5cf93,0x50e5059b110902060102388ce38d9c8edcd48393,0x4bb3268f04bb020202389fe5aaeeaef08b8085,0x4def25ad1f0d010b45daf8cffe88c9fdb1af,0x4fc912ef0d070206010746ecd4a78ad9f2c1a3eb,0x498542ff05010747d2ef8abbacce94b49f,0x36e332e529e3090102499fd09ccb9eb7c4edfb,0x56ab570d0402034bf0a6a6c6f0b4d1d2d1,0x59ed090402034e9493caa8f0d1edf991,0x568b05e90702020250d0f3c6dadffbbadced,0x5c81010b519fabdef4aaa4a2f297,0x55f9493103010254c79ffba794dfddfbfb,0x4ed33cab02020255aea6db9cef93fbe58d,0x2af129f71e872b02080301025ac7ffc5be85f6d191cb,0x56bd16c3010260d2cab3c9f6b4bcf3bb,0x56f54d2f010563f9d7b1abb3f9ec9de7,0x5c9901057099c69ab89db9a886a7,0x488d44b907010570cdb399afb18698f4d7,0x478d08c501db1502080303020d72fbb6d48fa6daa4b6a9,0x58d5030407020777e79dd8d2d582978781,0x49ab1ab303c50b030302057ab4c795f79be5a69fc9,0x3b87368d1cdb0d01020183b8b0d1b3cfa89399eb,0x499d25df25210901050183c6b2b6bcb5ead6f7ff,0x5bed03010301a186d1e6a6f4bfdf80ff,0x46f535df0d090504020301a2c6bbd487e6e0b7dad1,0x49c942fd0204010301abd4d99c9b8baf8fa7af,0x579702cd020402020701b69ce8adb8aadddcad8d,0x56b5149f03010301c4efb78a97f09ca3df9f,0x439f2beb16970206010d01ccd7e8c0ed9992c297af,0x58a5049b03010201ccdbe3e3e6adaa9badfb,0x3ec328e511f9110903010a01d5c58fa09ad8d79dfab3,0x57b1290d0503010201e7b5c2e9d7b5a5e49dd3,0x59d7040403020b01e7bdf2a7e3858ca1e9f9,0x4cdf0ead7b0b020602020201f9c1978dacb2ba81d2b5,0x56b1250905030402110283bc8a9a95a5dd8e8ed1,0x3fed3e8707830204010d02affb98e3af97dccdbdd3,0x4bf53fbd05020302bc82f697dafb93e4aaa1,0x56d5251b0304010202c2c9c28fd0c1b2c8c7eb,0x4ab529b1170b0905010b02c3bcbe92898baea6c4df,0x5395079511070204010602c4f8b1cbe8f18ba3d2ef,0x489547b103020302c79f97dfd6aa88f29089,0x4bbb45fb010502c899effc90c2fdfbbadf,0x47df449906020302f4fac7eebe97f0da8ac1,0x548112b347010203899be6ee95d8f898d3c3,0x5bab15010503d08ff582de93dfb08ebf,0x5b8921010203f380d6e8defdaad3fb9b,0x5bb905030202060494c4b796a88bffc2babd,0x3fb53fb3290f030401030496a2dae9ae918395b397,0x59cd1905030203049accdbfda78f8bbacaf9,0x5af92d010204adf2e2d5eadfd29adcbb,0x42f702e902cd01ff5b0b010504efbac9e1a28ee1e0a887,0x4cad25eb1b0f050302020b05c29e9883f3bae0aadafd,0x3e8334d3189f0f05010d05d8cec4d59edaadc4a5b7]
private def ordinaryBlock93 : Array Nat := #[0x45e7038501c10b0904080301020694b4e988c0aab3e5fba3,0x53d30e970289010206a2e69182afc2cffac2ab,0x3d9f31b502c31307050303020b06a8dcaeace0a5aab6f489,0x57993f0b0305020506c6968ed295dfbbc9cbe1,0x469126a304932705020306c6f2bb8f9a82defcbaa1,0x519f369d0b010206e3a5ecbecae3b5e8c7b3,0x41d123b717af250b010707a4be8dafb7ccc3b0efaf,0x43870aab63291d09050303021707ab84f8c6d1b899b18df9,0x4ef320ff02df0502020207c2e9acf7bbfbd7c5c7b5,0x42912db36b67070204010707c68fe0caafd796dec9c7,0x3bfb1e8f0df501ad05020403020707e4aba6c2a7b4cffd9289,0x5cf1010707e681add1bdfad5a7f6b7,0x47b335ad02fd0705010708bee892eba0b78e8f94ef,0x30eb2be128ef230703030205098c8ccd80cd98d0cbf899,0x58e7018b0903010e09a5ebf0d29097f1b1afbb,0x56c1654b0204010509abe086d1b784ccd4f1f7,0x4485329d14c30304010309ae8da1de84a3abb4a7af,0x5ad10f0503010609aea3a1adae86a2f4c99f,0x49bb16a703d302060306021309c2efbef2c4d59ac2afc1,0x599f03fb03010209e3e0cf87d097dbfea8fb,0x47e3358f05dd0503010309eac3a4b0a6aae0ab90fb,0x4fd53a85070302030aa1bcc8a4949af4eceba9,0x4ac7389903990202020aa1e2b5d68fb8ccc8a585,0x4ec932bf0f0b0301060bddb0f6f89dfea28afbdf,0x37d11a93098f06bb1f0b01050cabbefbdfb6d9efdbefaf,0x54bd1dd92b01050cc9f8a1dfdfa8faa8b6a7,0x3abd22b71efb4f020404020a0d95f8b186a3a7f1a0c1f1,0x4f833b911d01050ea4ba929cdfea92ebc497,0x59af4b1301020eaeb1f2e1d4e1c393fa83,0x45f926d91ed71b01020efbffb2bdcdec93f78e9b,0x338b13bb0dc305cb1502080301030f898386fc9dc481fda28f,0x5c891101051088ece4cae8cce1f0f9ff,0x47ed1b81149935030203108cfceae2b08786b2d6c9,0x3e9b38bb433f040402020510ac96d3e891e0dcc5ddcd,0x53c126a91103010210ea93bdbe9cbdc6d0bf93,0x51fb1bdd130d0302020610f1c7c59890a7d4ddccfd,0x548b20970b0204010a11ca8f89e8aaafa6c8b8cf,0x5c870304010612d8ccce8baf8e8dbfe4cf,0x45f53aef099f0204010213aab3dbf2b9c899d48ae3,0x3ea93ba701ed1511030102149ae9f9f2a39689b2cf8b,0x34b730a303ab63190b05010614be94f9a2d9afe582a5c3,0x5aa309020405020a14c9dcc6b6b989b0bbdaa1,0x51cf2dc90b02040202021582b9a5d59ba2c7e0b5f5,0x269725f51ccf10ed020803010215a3a49196e0f1acd7cfd3,0x55f503830d0404010216febfe9b2f7bbe4fddc8b,0x52ed21df4303020318cd82acf39fd3ac9eb8e9,0x47fd0db508eb33090503010a18cd96bcc0fc9beca8b78b,0x54a50dbb01e103010d19b5bd95abdcc2f7d39ce3,0x46f343df150902020219c0d492a99bfcecb2cedd,0x3fb7348901ef4533010b1a9adbf28d8ce582d6d2df,0x52f50cd157090501131ac08fa083c2d0a1b0d9ef,0x59fb350903010b1ae2deadaf9ed4fd95cecb,0x48b308d903c103100b010e1afdc3b2fad7cc809bc3cf,0x59f51709020401051ca2aee8ecbeaba8a6a8ef,0x599d0485020401021ddebbeaa4be81d7bcc4a3,0x4efd32e117020403020b20bdafdcfeeae1b2f0aba9,0x4cb91bd504952d05010b23a387f7b0c99ec0bbe2af,0x519536e125010224b18f88eba2b5d3faaecb,0x47e132d70f9311010524b9b2e5f19eb8b4b1ddcf,0x4ca743a505030202062592edd984dad0fcdc9485,0x5da102020225b8b586f8918dadd19dbd,0x3aeb35bf17e102b702020227cb88bcb8c9fdc2a5f6dd,0x359929e10bc102ed0b070502020231ca96aa8cbe8c92bf86d5,0x4ca918a9672b0d0302020534d6c4c7c1bc979aecb18d]
private def ordinaryBlock94 : Array Nat := #[0x4a9f40bb170703010339a0a0a7a9918c99b6f4cf,0x5ceb050202023aa3939da1dbddce89d295,0x498b2c9b019b0702060303020b3aa4b0f697eda6e8d3e999,0x3f8727eb1ad502ef0701073bc8e4e2e4b3e3e7c89dbf,0x4ee114e1039515050301033be1c0b5978f86c682f6f7,0x41c937ff0fe1390202023cffa495d6abea99cbd895,0x49cf2ff5029d11050301033fe1a483979e90aee19fcb,0x44ed1e810b8108b505011f439589cbd191ca9ca1cde7,0x59cb02a505020344c4cfb7c3f087febe99a1,0x54990be101a7050203459689d6c385afe4dfc9e1,0x55a702e96b210105488ad7b4a1e2918c84bb97,0x2dc52b8d0d9703f102f903010248efc2eac8f1acd991b79b,0x5db50301034f83d2a6a5d3efa7c38ba7,0x5981039702060202024fefa9e68c80ce91c7f5cd,0x56bf01956f050302020250d698fea38894c89da5a5,0x54a702915d07050204010351b1dca684998abaf39ad7,0x5be93302020252b2b186e3decf86debcd5,0x5cc90f02020265f6a4fce08adffd8baff5,0x58c7451903040202020198e4bbb0b5dac8f5dd93c5,0x45e12c9f1dcd270301030198f8eeb9f5e9c894b290c3,0x53c733a105040203019fc499a692dcc2f6dff0b1,0x50fd3e85050302020201a983dcec80f2f5e0f49eb5,0x50b5593f2315070304020a01a9cb9ed786eceaf3fda1b1,0x4fbd3aa5020407020701bee890de9090bf8f8e8781,0x5be101d1010201d586d5fbcbd39acfa3bfe3,0x47951cc70fa9068705010701dbb8bcc8bd8e8386c098cf,0x53ef158d1505030402020201def5b9d7a1daf7caeff69d,0x58dd0e8b0504020301e4a0dbaedbf99b9d9cc2f1,0x4be119cd01d50d0b090204010302a1e8888fcaefd1be8683b3,0x41ed3ecb0ff50306020b02a7c8fe88be84e6a1a2f7c1,0x559f35970204010602ad80f7bae386a7d3f48397,0x438d288b0ca315110d03010202b9d7e0d5b6c6d5e5f09beb,0x5d990f010202c2d2f5cbebd0ae98c098fb,0x42fb3eed150210070204010202d1889c95f2b6d8ccc6e683,0x46832ac50fed1d05020402020a02e1e5fac5eabc82e0abcdad,0x5ab7018d1302020202f1aef9e8e0a389d5a3bccd,0x57eb0f8f11040203038bdce1e6a7f0c4c98ca1b1,0x4afd468b1d05010d038ea9c5b3c494fd91df9ac7,0x44e33ee377470204010203adeafea99e9dacd6f0c99b,0x458307a506df022011020802020203c4aca6dda689dda3cfa2ad,0x45fd18e17d2d1d0f0b03020303fac2cad591e4aae4a3d9a9,0x56e92bcb0702020203ffc4a1b6b9dfd5e5e9998d,0x4dbf36812902080204010304b4d5c7edb19ecddff4eda3,0x54ef0195572b17010504d6e5caa5c1c5fcdfdcb0c7,0x4ad531a52ce10102059f9fbaf7b9988ba8a2e99b,0x53ab23b50b8f010505f9afa992f28387c5b9e1d7,0x4b9134cb11990206010205fbeee0e7cdf5e5b9b7a9f3,0x56c320ab050305020706a18ea8de9acf81e1e28ca1,0x4ebb45d3070302020206ca8393eae395949be28edd,0x56890a8911030405020706ecf28ad7d7f29b80ad8de1,0x5b990a850202020785f9adfcecfab4f4d5da85,0x5e990302020607b4abdbcbc3eeb7daa587d5,0x5683338d0702020208a4928ef5afdce1c7b9cdb5,0x4a933ded0191020803010208d9b9e5e59a82d2b3a3d7db,0x48ff44872b020603010308dbcbe0cbc2f9fbd5dcc08f,0x41bf2cff0bed191705020402021a0ab1aa98f783909cc8dbd3a5,0x4fdd468702040202020ae0a6c081b4e493e3dcd7ed,0x54d103db01e503080202020ae8d1dc919ceae3e2d1c0a5,0x59d913b70b01050aebacb0ad96c5e2bdefc9c7,0x4bc732ab0228230301020ca6b2faf8e98693febfc9a3,0x4cbd39870ef70701060cd4a488d390d88cbc86bbdb,0x5cd515050301030d91b2efc3ed919cc29fb587,0x57a116b54905010e0e8c82e2ccd2ed8be5f7a8b7,0x53b105cf771f090701050ea5ffbdd0e5838ac080f6b7]
private def ordinaryBlock95 : Array Nat := #[0x5acb10fb030202020feee2f4a3d4aafea0dffac5,0x4b9932cf2f0f0b0903020202109497dfef9dd0b0b6969aa5,0x51ff1cd70de70903010510b1fca1b6d6a98ec2a0b2ef,0x5ccb1b050302031390d39aa2ccfe9bb0fe86d9,0x50b146cb0503010214b990b1dcdfc9d485a2e483,0x5ead0402031599b3eaf0edcdaebfd49691,0x59b501850d02080301051694e89bd6c0b4fdbf8aef87,0x5add16bd03010318c4a997bfb8d2c7ffc889d7,0x5bef4f05020401071aaec6e1d989afcea98085e7,0x5bfd0b0702060301031cc7bb96fec7cfad88e6e7ef,0x55953fab0302031fbabbc2e7b59dd9dc95bec9,0x5a9f01910b020404020521c8e9a9b6a0fa8ad5fd92d1,0x54db03dd130406020404020723c2f1838bd3ad82c3dca1f1,0x51b125b3229702020224afb2dceea7d2f2a4ae9e85,0x4ee910970efd35090302020a24b0d980edf4a1ee91affd85,0x44f9299314e56d0b05030206278c8ddaa5a9ccddadaccbf9,0x5c9f0f0306020203298aa8c184dea7eee4ffd9b5,0x53ff3dbd17010229c89286d3de84f1f9b7a09b,0x56cd1acf02c10302032bf5ed93818daadef691acb9,0x4e953ddf04f10402032dabebeaaeefdee1f08ba9b1,0x5bff02c5070202023cb5bed39fe7f9f4acb7baa5,0x5caf570903010242aee9e8c2aeede1858397db,0x54b733d14107010542d0ade38f92fc92eaf698cf,0x519339ab2309030302054ae2d9b6f184f793b2f0d1b9,0x5cab069303010251e594d6bff2a0ce88958fe3,0x59c915df070303020554988ee8969efeedb3d4dba9,0x46c937a137970302035c91d1dfe6fbb6a8daeeffc9,0x558327b503ad0701075ca8be9ccb8efbd597faf887,0x5df70f0204010563a0b18bf2ca94ad9e9dc5af,0x5a81298903010366c6e987c1d6dd8cacb0b78b,0x3e813c9534cd0d0402037ad7c4b0dadae9a1f5ec9df1,0x55eb1bf103eb0b010b7da6fea4b9f99899a49ee68f,0x40db35c50b854d110306021101818d8ca5e8e6b5afeee8a5c1,0x458b08a1089f03cd330d070204010b0188a9d6d5859bdfdfa884c4af,0x3df3388f36d10b03040103018c88a9abc9bfc6aafbc8a7cf,0x5aff0a990d03020301a2c0aed885dfeef1d4b0c7e9,0x56b33cc709010201a7899dc2eaa089e989f9e8cb,0x488524e103d902971f020403020d01a8e1fefb8a80e4c4c4ebc6f9,0x51d14be3010501aaa4bdf283fdabacdf85da97,0x5c9703bb0503020301aff0fbced3e5b18c9da2dac9,0x55b542c103020301d3ded2b3bea7b7f4c7a4bea9,0x5d917d07010201fcc9e5bee3c3c789c5cff9d3,0x58d70f9b029f07010702a6e0c2a084eab3aeaa9df8a7,0x53e11bb9019f1d020403020502b2f3aecabbd89fe1dea8f3f9,0x54e73d9b0f04020302c5a8b0bbdbe8f6a0d8b28b91,0x5cb75f07020402020a0380eb90caefd6e0be92effa9d,0x54972ffd350b03030205038dedf38bb2d991fcc29daaa9,0x5dc311020404020703a6f78a98d6cbb6dacca5f8b1,0x5485349f2f2b010703adee89ccb8ffd08088fed1b7,0x52bb37c306b707010203e898adefdaa298f5808cf9f3,0x56912aa3770304020504b4a4dcc4b6c6edc9fbd381f1,0x5ba12bc3010504c0e8cbba94a68aff95b8d6f7,0x5d870bc3010205a8dad6ee89e8c5f7808da1bb,0x4e9742ab01a91303010606deb99cf2c9f2d887caa3beef,0x54d92a950193020602040103078e90ad8efea795f5b997c4a3,0x59832bd53b010207b19588d6d299daebe6f4ffd3,0x5df3050308020708c3c1c4899288c9d6d6f5ca81,0x5eab01b1010209c1c4eae1febbe49c85a389e3,0x549d03d3038902bf070204010309ce9e82e4d9839c8798a6faf3,0x4cdb4bf919030302110a9692e0c692e090a0c5b5f399,0x5fdf0202020d9bdca8e2daaddaeab197e1c5,0x59fd07e517050305020b1098b9ffdea9fa82b3c3c19be1,0x5ab135230b070503020206119cf793dec3fecffbc1b588cd,0x5e8b1f0903020311aebdedf5e28d85d4bdf4bd99]
private def ordinaryBlock96 : Array Nat := #[0x5aef2c9507010211f6e2d8e6efce8cc1fdf0e4cb,0x4dab338711915f0702020213c3a0c6b197b88cf781e4efed,0x50ad4e890303020714ab89bdb4d9c0ebdaf9fdd0c9,0x51fd47b50f0b010515d2e8bea8a3e6978fd2d8d9c7,0x52c737af390d070502020318b4dfcf8eacb6cb9ce0adfddd,0x3ced3af7168715a705020402020a19b6869edbeae1cb8adbcd8cf5,0x5feb0202021af9e4f3caa7cae09ea98dfbbd,0x5e810b0705020401021ccf9dd393f9f3eac387b9d6e3,0x5eb3490701021db89be084c9aee8b1d2a6dccb,0x3de130e728c310c30b030302052086a4d29dabf8a39996d6dff9,0x52a31cd907dd6105030402133aece586efcca592e0b0e4fdf1,0x519149d50b05030202113fd5a4ebb2d5b7e9a78bf8e3d5,0x4bff44b71f17090703020c40f8b692bcd8ec8b97d480a5b9,0x5cdd01a5310302020648dbb8a9d0ba86c1f9f1fda2dd,0x5ed71105020401034bd3cedfbad281cfb3fff99c9b,0x5d9b06a1020601024dded7b3f5fdebaea4affcc9c3,0x58bf27df0dfd01025cabbbc8b3be90a5a5cb9faaeb,0x52d335eb15d70903010371bdcbe581d3c2b780929db8f3,0x5eb906f7010571c3b3e79db891c3d98a96b397,0x50e949a74904020378d28bb4eaf4b2d6e5c3f5e091,0x5b9b6f65070503030216018997dce2f2d1c484fef2b5bff9,0x5fef050202020193d7a5adc4ec8298ec8aa3f8fd,0x42bf339d05cf02c3590d0204030205019c99baf2a2abc986e6ec84cdc9,0x56a74283050304020d019ca5dbfbbf92c8a3ad899ee3d1,0x5bfb33c10105019cecb9b9ce97aabeccbecd9ae7,0x5dc104a70502040106019dd9eadd84dec1a6acafbee287,0x58b307b7020a0508010701a3e3dac692fff49afbf9cddcb7,0x50f126bb02d1090308020603010701c6e5ecc8b7d5be9ff3bd8eb1ff,0x5bf92aff0502020201d49bd3e8f7fae2cec798fac8c5,0x5a873191050304010301dba294b8e1f8b5ddfbf2c39ecf,0x5f97110f010601e59b9f94ecbd81ccef88c19d8b,0x49e1229f09a304ef090705030402020601ed928cfcd5aa98e5fce8f7d4fd,0x5af7018135171103010601f2c38f9699c7a0cdb5d5b6bea7,0x609305010202c0beeeb6a5b7b2dffbe2e3bfbb,0x5da904950f050202020385dcdff4d7ebfb95bed4e8f485,0x59cf02f747020802060302020a038c8cf7eeb6add1edcfbdaf88cd,0x5c8f02ad5b020602020203909bf5fbf398c3f0f0a0e5f4d5,0x4bad4ac3078b1102020203a583da82f0eb9bbabac3d4b1f5,0x5efd1b050204010203aa8fbbe189b0feaad3edb8aef3,0x5fc91b03020303c180e7abcdc69ab2b2dfb189c9,0x3fdd3cc910cb0a8d251b010204a4c0e789e9b2e9f39693fff3b3,0x59e536ed1503020304e7afb7ab8d8b8b89fdcfa2a4f9,0x599719dd0fef0b010206a9b68dd5908ec08bbbd7c0d6f3,0x5abb3e9f05010b06c4cc8ab4a0bb86e498d7f3dab7,0x589b438f050302020206ca80eaf6fbc6e4cce2cbef86d5,0x59ff1ee93f0b03030207088de69e92f8f6dcc1b5a386e6e9,0x57bd22c9110308030403020a08b1f680cd9fbccbb6bec4ddaac9,0x54c1428b4b090302020209cdd3def3e7d0c2deeeaccce69d,0x4e870bfb07cd01913b190b050302030da7aee8acb9eeaaa7f7f298ebb9,0x56af42bd0903040302050ea3c2e1e5f8928ba6be8ac681c9,0x5e9501f10b0206010b0ee2a6a2caa4e6c986bedabcf8df,0x5bd110e502ad0303020a1182caeaffccc1b698dda4a984b9,0x54e342d5070206020404020d129afbac959091a69f93c796c8d1,0x5c9333b90502020212f6b28a8d9cc1a58aecdbb696f5,0x5dad0ee307050302020615e8b2a585919594e58c8694ebc5,0x54ad48ed21030302051686c1c4a3f3c1d49cf1c6b08d89,0x59bb05f901a3331703010617b2efcdf18a9be1e0b19ed7a8af,0x5cef0bb52d0b010218aaaf9dca91e3d1ded1a0d6ef83,0x55e1349701af0d03040302071ab087e7ad9bcfcf8d858dc1eee9,0x4c992de90cf106d1271901021ff9e6c49bd6e4e0dcbcb0a9f0e3,0x55c940990f850202022491b6dfb8f4bda9b786919da2e5,0x48c147d11e9d7903010325d48c90f5edb18df89adddeb1b7,0x5ed917090703040102319f80fefb89d9deafa5eda3a9f3,0x59dd19fb17a50303020b31e7e695acbafd8e8ac99ab0e099]
private def ordinaryBlock97 : Array Nat := #[0x5d9705e302c3030103378ab9c59081dfa6bef1858de9c7,0x5d9d30850301033aefb8c2b6b4b3d1cd95ba9ffa93,0x46e143ed12b90ae3070501073bdaebeec4e6b1fbe386fcb8e0ef,0x4ba54a872acb030202023bebd8adbf8e81c181b28497c7b5,0x4fbf37d533dd02040502073daba8eac9fe9cc6acdcc1b6a3a1,0x5aed3695110303020e3fbedf95dc83d0f28afef1e0eec9,0x60ab0703020340ce98abf68fa0faefa4bfdcf6d9,0x4889338314ab09ad01a7070301054fcfc8be8cdabcc1c0cbc4cae3c3,0x60e10301054fec98f28adb95fdefcfad9584d7,0x5dc91dff27010268bff5b6bad9eab4dae38dfba9b3,0x4dcb49af453502080301026ca5eaceb2cd92b692fdfce5c38b,0x5cb51bf3310903010301938f8fbeb8c1c0dcf4b6cfb8b5e7,0x5a9d1bf70abd1702020201989085adceb2d1caecdfbf89bd95,0x5ce11dbf07050304020d01a1e6e3f8c8f4f393c2879cfceb91,0x50b949d33b2b020403020501c88aa5debb96c3bcb2dd8ec5c5a9,0x52891ed302f302ef018b090204010301d49296bfb0b3ed9de8c6e1fdc6e7,0x60e90302020201dac3c891fdc1cfcaf5ead68ee7cd,0x5aa73dff020805010601e29ecccc98d990e2a1849eea87bb,0x609b090304010202d1b8abb197adb29e87d2f7ab93cb,0x4d834aa53495010502f18aa2a6afe0839ab4c9dee3ea97,0x5e8f0fdf130204020207038cd381dbb3b4e283fe91b6ceac95,0x60bb2902020203f499f6d1bfb6dacaaed1a1b1ec9d,0x57d721d503c9028f0704020605c9f3c7d0d4a6b5b394cdf2e8c991,0x5bdb35817d02020205d4c5b4c7a08ab7deb2ccc6a4f1ed,0x4e8b2fef20c102eb0d07020402020205ef94c1e997b4a7b9ebbd8dd6fafd,0x5fc718d301050688ef8699a8cdf4d8e2c7cbccb5e7,0x5ef7029f0f0d02020206a292c1caae92bca0dccae980a7cd,0x5f8537190306020506cad180e4bfa8e4d2ed8ac78bc3c1,0x53875297050303021106df8acc9b97f2c2eea4f1a0e29e99,0x4d993be11c937919050302020207a0b0d8c89badccc8f7baaad09db5,0x4fe541ef01bf01b3130304010207ccc6dbb697c493addfdad3c2888b,0x61ab010207e8b3eda2feedb594dda2c2e3d8bb,0x5b8743f90503010308e99b9d92e9db8eed8a99dbbf8893,0x5faf3b0306020401030988a7f3f6f1efccaa87e6a8d18edb,0x57f540f74702040502050a80afdde19f9cedf6d3b89fb3c5e1,0x5ac51de106e9190b01020af48aa5a8f2deb2dd84d9bb8bff83,0x59d539b5069f0701050b8ad88ecb829288e1d9fe858ad7c7,0x5eeb03cd2b050301030ea4aad4c788c6c8f9bcbfdda795bf,0x50d141f9258d39030202020ee0fe8dccc79da4a0a2e29cbfb8fd,0x618f0303021f0ef6f5cbd2b0fbaca48e94ee82d4c9,0x4f9f3c8905f101d533020801050f879bc9ada5e4a9fcad819a9cbbe7,0x57ef2dcd01f501bd0206020202108dafbcebdce1a780cca6db87c4f5,0x58a143d903ef050107128bcff6a2f1c7c7f1e5efcff1e4af,0x50df43bf2ff119010212d0c6d9bcb1f7cb839295f487fe8b,0x4eab3fbf149b470b020803010315b1addfcdddf5f1b783acc6a9dacb,0x57a540cd251d0305021117ba83e6dbc1e8bde1c7eccfd482e1,0x5d8b3ff302020222d2c8dc8ce7a1d7e3a082bbe480dd,0x579140c31dd303020328edc1b6e29aec8f8d9ae88499d0c9,0x58d145a1040604020329c6b29caaf88cf18dada9ddcdabb1,0x5dfd32a3050302020229dfbef1e1fce4ceab998fcd8695fd,0x5ff910b702020229f29b83adceebc99ff28bc4d9b6cd,0x618d0208010231bbeed1d0b7d79e8999f8e592f093,0x60e70206040203359889eeaedf8cb9ada3c1c09df291,0x57db14e54f3b251107020402020237eff189928efbe48d8fed8da2b09d,0x56a31985078301d34f23010243fa80f9d4a5c4dcc49aa79698d783,0x5ca345f10301024efebbbca48cb8df9ff7a8a8f8fd8b,0x5af53be77b0b020202578387de87c2f6ecbefafde5cd928d,0x58f73ccd3d0f05030402175aa5bba2b8fceab383a7c5ebb4cdf1,0x5cfd17ef0c81020401035cb6e795aaec8bf9af859dbe92b5af,0x5eff22f50504020360c4d2ec8df9b0a6d39ed7d5eaa7d1,0x3f9d37b12bd31bdf5917050301037a9ae3f0858cd6a2a3f981d0cadcc7,0x54d53a8f0595352f03040102019a8d93b3a6c4af8eddd18af7abc1eb,0x5cc7228503ed070502020201a282a89ab0d3f3fe92aa91e8d4a5a5,0x59df4f8702020201a7d4afb9b2d6eceac6ddbcfabfbcad]
private def ordinaryBlock98 : Array Nat := #[0x5dcb10c501ab0f09010501a9c9b99db3d9dfe0b1c1a9cfd59cb7,0x5eb72ea729010201be9b97cef596e5989ff8cdacb188f3,0x5fdd298f010501c2e789fbddff99a7daea8dcbaae987,0x5dd332ef1907010701c399a789a7add397d5bab1c08f97af,0x60a1038f020402020201f891f6dcdc8dadebdbed85ee929cd5,0x5bd71ef10ba91d040203028299aab4a4b0cdcdbb85a49480a091,0x5cdb2f8302ad0503010302e3abf9fcf696bb8c8fd0b6a9a2dccf,0x569b39fb21e30b030403020503eaa2c1cad295dcc2c3c2d889d9feb9,0x58e548d701ab03030205049094bfb79dcde1d096e0b99af5e499,0x5ec10264490703020304aa96bed0edec85e6859ed8e4b4fa89,0x60a705d90503010304b0ef81bbbf8bb4d5b4ded3d588c4ab,0x5dd134e70b050204010f04eeb4df85ebb3fdb4a9c6e0befbb1a7,0x5b8d2add06c10705020403022704f7ccd38cc6ece890c5d8c5d7e9f9a9,0x61d50f010205afb9dd8eaddb9fabe49f91dbe3e5fb,0x57f339af178f190304010205beaea8c7ca8a81e9adefdac3f8b4b3,0x578b46f91ccd03020305e1bce0c184b097cdf6f881c6e1dc99,0x529324af0fc75f451d150503010306b7a5aecea5e29faea4d4e5cbf2d4c7,0x558f47a919d90306020506e8e7ebd9f09eb2e8e9a994a8aa8bc1,0x5cbf0be502890f0b050304020708c1e3a9f4c8b29696fcceaaf4849791,0x5ed330cb0d07010508e996a6f3e4acfe9fb381d1e195de8f,0x5ca939a702850b010209bff8c0a585e5feacdbcb89c19d9bfb,0x5fbf26e302040302050bba88849e8e95e7e5b0bf8bbf9e8ea9,0x5c854b930302030ec1f6bbd493d489e0f5cebddce781c9,0x61c71d0202021082bf8ee888c2d2c0d2f3b2e5cec8b5,0x598937b515c702e7010710d1f88e9ac4e5c3a6f6e7ff8388ddcf,0x47f943db418b04f50302020211efd187d9ccb2c683d0d6ced6be939d,0x49bf46cd3abf1309070502020215808182b5a4effefbdd9dffe9f19a8d,0x52a92f932d8f169b1902020215d9f6e5becaa1e38a82959b92e3c3e5,0x5fe50ab702c3010216a88a89c9b0b7c6e7a5cae4aadbf3d3,0x5fe708c713070204010220fe8dfadab0b5cbe283d6dbc3c7b99b,0x5f8d2f810f0302020521c7dbd0f2c9cadec7be9c9682cebd8d,0x53e5448f26ed1d050302020a25b29fe88fa5b7a88593abf1e1c8d19d,0x5cd346e71901022982c5baedbad4e4dec6a8a4e086b0db,0x53c937ad26c1049303040402052ac0cdcce1de9a88e8979df1d1f1acb1,0x56cb5599070302033afaeffabf87f0c287f78ffa9a97f3b9,0x5ae1449b1d11090202024cb6e8e3cf98f5c9b898e6c3b3b1ed95,0x61b92b0901025bc785eee992b8ffedc0e9e6f5edffbb,0x5fa301cf01b103060303021179ec94cfde9af5a3c290a4a689bdde89,0x58fd39bd23d913110102018496bcf7a3c0fc86dbc3d4dbd4a7c4eb,0x54ff48e90a8d2b0b0204010b01b4a991c5e2cab89587d2f8ac9daa87f3,0x62a90503010a029cfe9f88d7adf3cebdbbcc9da4ecc6eb,0x6185039d0d02020202bcfaf0e1f6e3b38780bcb5b3b4ba9d85,0x61dd3b0302020202ef82daafd7d5f8edefb79a91a7b7d99d,0x57d523c112c303e50d05040302050382fde390a4a5b2b1c49cd681a38bb4b9,0x47c744d33cb93b0905040403020703ba9ceea2d3f1d1b7f9f98783c090f499,0x5e9f01a34f352d070602050594dfbbebbdef8ee5f4bc88d79ac6e2c1,0x5aa539e72091110304010506cff9e1f0bffea8f1c9bbb8adddf3a8ff,0x43b941c335c7209d250905030206088f8590e3cbb0a496b8f3ad8ff1d9acc9,0x59f93ecd048b01bb1103020317c396b5dacdb6c3828793d2a1bccf9eb9,0x59f74df301f70d010a1bdbbdeaa499ca838bdcf2bf9fadf38ca7,0x62bd1702020226e6f5f9c4bd8ab5aad3f8c9bb82ded385,0x5baf45a901af11070503020206028db0d8bfea96c598e0f6a1efd7bbd7d0f5]

private def ordinaryBlock : Nat → Array Nat
  | 0 => ordinaryBlock0
  | 1 => ordinaryBlock1
  | 2 => ordinaryBlock2
  | 3 => ordinaryBlock3
  | 4 => ordinaryBlock4
  | 5 => ordinaryBlock5
  | 6 => ordinaryBlock6
  | 7 => ordinaryBlock7
  | 8 => ordinaryBlock8
  | 9 => ordinaryBlock9
  | 10 => ordinaryBlock10
  | 11 => ordinaryBlock11
  | 12 => ordinaryBlock12
  | 13 => ordinaryBlock13
  | 14 => ordinaryBlock14
  | 15 => ordinaryBlock15
  | 16 => ordinaryBlock16
  | 17 => ordinaryBlock17
  | 18 => ordinaryBlock18
  | 19 => ordinaryBlock19
  | 20 => ordinaryBlock20
  | 21 => ordinaryBlock21
  | 22 => ordinaryBlock22
  | 23 => ordinaryBlock23
  | 24 => ordinaryBlock24
  | 25 => ordinaryBlock25
  | 26 => ordinaryBlock26
  | 27 => ordinaryBlock27
  | 28 => ordinaryBlock28
  | 29 => ordinaryBlock29
  | 30 => ordinaryBlock30
  | 31 => ordinaryBlock31
  | 32 => ordinaryBlock32
  | 33 => ordinaryBlock33
  | 34 => ordinaryBlock34
  | 35 => ordinaryBlock35
  | 36 => ordinaryBlock36
  | 37 => ordinaryBlock37
  | 38 => ordinaryBlock38
  | 39 => ordinaryBlock39
  | 40 => ordinaryBlock40
  | 41 => ordinaryBlock41
  | 42 => ordinaryBlock42
  | 43 => ordinaryBlock43
  | 44 => ordinaryBlock44
  | 45 => ordinaryBlock45
  | 46 => ordinaryBlock46
  | 47 => ordinaryBlock47
  | 48 => ordinaryBlock48
  | 49 => ordinaryBlock49
  | 50 => ordinaryBlock50
  | 51 => ordinaryBlock51
  | 52 => ordinaryBlock52
  | 53 => ordinaryBlock53
  | 54 => ordinaryBlock54
  | 55 => ordinaryBlock55
  | 56 => ordinaryBlock56
  | 57 => ordinaryBlock57
  | 58 => ordinaryBlock58
  | 59 => ordinaryBlock59
  | 60 => ordinaryBlock60
  | 61 => ordinaryBlock61
  | 62 => ordinaryBlock62
  | 63 => ordinaryBlock63
  | 64 => ordinaryBlock64
  | 65 => ordinaryBlock65
  | 66 => ordinaryBlock66
  | 67 => ordinaryBlock67
  | 68 => ordinaryBlock68
  | 69 => ordinaryBlock69
  | 70 => ordinaryBlock70
  | 71 => ordinaryBlock71
  | 72 => ordinaryBlock72
  | 73 => ordinaryBlock73
  | 74 => ordinaryBlock74
  | 75 => ordinaryBlock75
  | 76 => ordinaryBlock76
  | 77 => ordinaryBlock77
  | 78 => ordinaryBlock78
  | 79 => ordinaryBlock79
  | 80 => ordinaryBlock80
  | 81 => ordinaryBlock81
  | 82 => ordinaryBlock82
  | 83 => ordinaryBlock83
  | 84 => ordinaryBlock84
  | 85 => ordinaryBlock85
  | 86 => ordinaryBlock86
  | 87 => ordinaryBlock87
  | 88 => ordinaryBlock88
  | 89 => ordinaryBlock89
  | 90 => ordinaryBlock90
  | 91 => ordinaryBlock91
  | 92 => ordinaryBlock92
  | 93 => ordinaryBlock93
  | 94 => ordinaryBlock94
  | 95 => ordinaryBlock95
  | 96 => ordinaryBlock96
  | 97 => ordinaryBlock97
  | 98 => ordinaryBlock98
  | _ => #[]

def ordinaryCode (i : Nat) : Nat :=
  (ordinaryBlock (i / 64))[i % 64]?.getD 0

private def witnessBlock0 : Array Nat := #[0x61ef60a352a5298d06ad250b070302020102005b,0x55a954b152c151f52ee92ec924e710e72d1d02060204010402002f,0x5ccf56ef518f50f525e701d35127150b090705040a02011d0042,0x5da55cbb4fd910df0aaf09cb01fd694331110f07030602040802080b0008,0x5cd75bcb598b479339c3019902080306030602020b0004,0x5fd554ab548f20f11b951ab902e3794b0f0408040408020a0b0036,0x5fb35de158e112d911870c855317090404060201070009,0x5ce94cf34be748eb38b129ff0fd901f10189170f0d090304060201170011,0x5e83569945b544df32cd0bff08a76b1f1d0f070504040a02010b0004,0x60ef5bc75ab52ab91def390506040802120b0018,0x5fff4ebd469f408f3edf248b1fdf07c91b0b02040c02010b002b,0x5cc1569f51e742f93eb7299d06c917020e090705080208030011,0x588f57a74cf13cd733f532e716fd01b7130b04080503040e0202110012,0x5beb5a9358cf4beb27a324c701c90b05020406020607000c,0x5be7439341a73cf7328528f921811b8914fd07b57f230b0705030a020113001a,0x59c157d356df50ef4ac9039d01a10d050204040202070003,0x5dc758af3cc53aad219d159d059b01f16141332d15020c0907030702011d0053,0x5f935ac759bd36bf22b901e501997509050204040206070004,0x5fbd4bab3ad739e92891159f0dc70cb505c504a579110902080502040a0203110045,0x60bf59e348a735f733f10ae101c3230b050805040402020702002a,0x599356ed48fd3c9338d52bbf2387189501993b030a050306020607000c,0x5fa551f34e813c8307dd029901ed01d101bb57270b0907020605040b020211003f,0x5e8d5ad557874dbb2abd01a16b0d0502040a0206070033,0x608f58914f8b388d0d9507df0193392b2919070606030302070b004f,0x4ed94e914aeb47a13ed73c9f3bb51be30dd97d3d0705030702020d0018,0x5ee75dbf47eb39db0e810dc503a731271f0f07020603040502030b0013,0x5eb15d8952e5368b27f10fc307892903080504040201110038,0x568f50b341a13c9125c5239521ef1e851cbf168d029301e30b020805030802010b005b,0x60e357a9498d46ab0e890da701fd01f501f10f0902060302020a02000a,0x5de756eb558541cd3dc71c810883590306030c0201110064,0x609d608d43c537a71bd908d901eb690b050303020113000a,0x52f752ad4fa34bf14281339523df02e3028d6f020602040c020907001e]
private def witnessBlock1 : Array Nat := #[0x61f55aa148c948972c8927b90b0907050204020201020042,0x588755d351d34d8144cf21ab02b3018935070506040b02010d0067,0x5f895a894aef399131c71cef0291614d15090502040b020c070040,0x578950a5398f37b733bf318f21f1169114c505a101cf01a7332b090705030502010d00019a,0x5bb550e14ef146ef3b8b26ab1ae104df038d1d02140d090204010803002f,0x5ba35b9f54bb48fb41f31c9d01911b110907030602010500019a,0x5a8556cf50e34a9945d128af04bd039d11070504040702020b001b,0x5ecb53e950db38c934ff05fb03c103b553250d040a0503060201130021,0x578356f152f93de5309327f726e1231507050a041002030d0006,0x61995cd959f1328706db0185070206030d020c0b00018c,0x5ca55c8b56a940c1328f20a310b5030805030404020611000f,0x5fb55db159a535d32f8d03a501932705030502030d00018e,0x59b151af4bbd45bf42b939bf1c8514bd0493130b09050304030201110027,0x54fd52ff4c9347a73fb931bf2edd1fa704d72f1513030802010b0040,0x5b8359d346ed30b92ecd24d714910afb04f5311f1b0504040802010b0009,0x62895cd151ef1df71cbb07c904f51b0208030502020b0056,0x60c55be548bb35d12197048503e7332b07020602040e02010b0024,0x55f34ead4be949cb3df73c992dcf09a303a101851d070204070206050003,0x608b529f3ffb3ec93a9b31c11ca1059502850b09050405020805001a,0x61f7618158a901f32d1907040407020805006c,0x599b51b94eeb4bd934a932c528c90bed332b27070503040302020d0009,0x5f995b9350bd4da12ffb0187510f0d020805030a02010b0039,0x5bf1589554cf49ad4595028f312d0f020c0907020407020105000d,0x5cf759db58df50bb29c51db501ad0b0509020103001a,0x629d53df4af73edd38bd09ed09c12907110201030040,0x5cdf53ad518342cd40e33be92eed110f020411020a0b00039e,0x55c14fdf4ba747db42ed3fe13cfd270d020a07040607040302010d001b,0x61835bd34baf3db12af502a723190b07020603040b02010b0027,0x57af55b746993afd348531ff2bb520d13525031a0f0d0705030502010b0015,0x598f56e34fcd4b8d409115a306d33915110902080306030f02020d0073,0x60fb579f4e992d9928ad07cb038101e301b73115090502040302030d000f,0x60af5fd351df30db148913c52b130b09050302020102001a]
private def witnessBlock2 : Array Nat := #[0x5d8d5c9157f751cb41eb250b090304070201110068,0x61bf53bf46d53bff39eb0f8b02d7753d210b050b020103000d,0x60d95f8353a7089b03e9019b6351231d0f0d0907050108070001b3,0x59d151c746b738d3368529af22871dc316df0a9b05f301830d070204010503003f,0x5cfb569755d139d137e322cb04df03990f04080506030402030b004b,0x61cb5afb51bf3aa733c726c90902060404060206070037,0x61a54d934b9b3ed319ad14eb02a701d9018d31290f0b05030c02010b0034,0x5fe95ddb5ab347a329cb55070204050201050009,0x61895e8553ed3df904df01f50b09020413020105004e,0x5eef5aab53bb38dd128308ed06c9170f0b0408050602040402010b0019,0x5ea55bb33fa337a3349b2fa712b1026253150b070404040201050018,0x619d59c54ddd3ef132c123ff411d190f020805010807002f,0x5ae358bd51eb479140e922fd19e7079b6719090702040103030029,0x5cad5bcd579d46f728f30ebf0af15d411d020a040201030001d3,0x5eaf5dfb55b33391139d01b559310d090506030b0201070005,0x61fb5ee15da327d35f0b09070302020402001a,0x61b55dc54d9b4bcf43f7773103020201020002a3,0x618b5dcd54ed12b30bc3099d01b119130b0907050305020117001d,0x5c9d55dd41952e9d24c520991f9d158b02e3019901852715020805030e020211001f,0x60895ed154af28a91f9101a76b022e020a050204020203020006,0x62af60ed5aeb049d611f07030102020015,0x62b15bf74dbd36f335c907f1291303040a02010b0074,0x629f59c74ce730f71785168b01a92b21110b07040405020a050001ec,0x5ff55bad5ae545ad21c90bc101f51f040401030300019f,0x60d75cff4cb745af359b1a850f070206030702020b0002,0x61cd61af5db729020804040602010b002a,0x5fdb5d8f53934fc314d313a31d0206030902010d000a,0x5e915dbd5bbb4afb23991bb3392303020201020001da,0x62b75f9141d72ed108ff03cf01b97f0f0d050204060201070033,0x5bd5589757c93ab72ed926831bc313fd0f0d0206030e02030b0001be,0x5fcd55894bef3adf32952eb3018f732f2d030a0705030e020c110040,0x62975cc551c34ceb3aaf110705070201030001e0]
private def witnessBlock3 : Array Nat := #[0x60f358cb49a543fb43b717e901890d09020805030b02020d0066,0x628b51f94dcf45851db113ef0787019f71470b090204020201020042,0x61d961ad3bd138fd0d854b11070406060204030001,0x5ec35a9b53f553a344ab01950b0503040b020d0b000f,0x60b354b546ff459b1ab70dfb04d903e5633f210b0503040d020207001b,0x62875e8750cb2ec323a92515110f0b03060204040201070013,0x6095538150dd3ebb32e3229d189b02320d070502040c020c0d0011,0x5fcb52cf4dd94c8525d920b918b50ef1110f070503040902020d0010,0x61df5ef1309512e312a109d109bf02c54737170702040a02010d002a,0x5f8b5f8157c12f9714cb10d902cf01c3020a040201030001,0x5ee35de958ad47c3238b1b1709070603030202070002,0x5ec55bb752e942d73ddb2bfd3b0b02080504040a0201110038,0x5d9555fb55ab47c940a924e34f3b0d090306030d02020d000b,0x61e1558753f1378b37831da704a73d040a050302020302006e,0x5aa951a34f8d4df74a813d9724a1572321020804040302020d0076,0x61e74eb14e854dc117ad0cd101890220110f020c050404060201110027,0x60875fe34dd73fdf06a76f693b393515050306020107007c,0x5cf95aad4fb549fb2d8d15bb06ff03d3029917070306030404020117002d,0x5f9b5f9533a331d52da120b51ba501ad2f171302060204070201070005,0x60c75ea153bd33850f8303e702b101fb110f020602040502020b0039,0x62b3569d4fc53281289308b90689551d0d0905030b020107002f,0x58ed52dd4d9f4aa940e739c109f563492d25130b030a02080302020502001a,0x61a35a974481319f2ea927fd05f901e1150d050504070202070002,0x60df5899578127f313bd12cd0efb0ca10905050408020a070004,0x61915ff74cd32ba1108501f101dd270f0905020409020a070013,0x5fd757cb53914bb1379317ff0ec71d190b0507020503000d,0x5bd95abf51e9439940ef0ceb02eb01fd01cb21110b02060404010402000f,0x5e9d57e94c81389530ad06eb05f104f175732f150b09070306030a020817007c,0x5f8749cd458d3f8936c73187288913eb0a8102ef210208030a02010b0001,0x61eb589d56d330ed30836b471b09050304100201130016,0x5bf35acd53e34bdf19a50c8b07d105a55957150b0503050206070005,0x61d361b75a9902e301e90f0b020a050303020111003c]
private def witnessBlock4 : Array Nat := #[0x5dab50e74ec54bdb46bd30af25c7028907040607040602010d006c,0x5ad955ad509950914ad93ee1752d1b030603060201070001,0x5ec75da755d93daf2edf13c301f929230d050f0201030001f4,0x61bd5dbb58f13dc501dd3b09040803060204040201110015,0x60b95ff138c52cf729a326f904fd3b0d0504120206050001a2,0x5bdf5a8d529b509b4df102df17150d070206030d02030b0014,0x62b55deb55ed52b55d07040603040103030001bd,0x60bd58c556c54cc73beb18a3020604040c020107001e,0x5fcf5fc54fd735e525f11ca74527110f02080204090210050062,0x5edd51b54dad39ed35832fb5138b08f157211f0d0504040f02030b0010,0x5de350a13dcf33bb31852bad21d921a9208f0adf018547150b0907050204010303005d,0x5cc355ef4eb5439b37df31952cbb1097250b0903060404050202070006,0x61a956e756d93d8f30ef18a373330d070306070201030019,0x5ecd5cb9529d46fb2fdf17eb08914b1f0f09070504010302003f,0x5fb9598d3ddd3da93bc935bb0ab703f901ad27191302080502040302010b0029,0x61935cb35b8b4ee514f12b0905030402021d0008,0x61e560d150d7379529fb02c715050303020d0b0004,0x578f50ed4e934a8340d73aff29911fa947390b09020803040a0209050018,0x60db50894de3489341813f8f13a13f2b11070201030017,0x5695568d45b341992fff29ab26dd24b704f501df694b3d2b060408020107007f,0x5bc355e941e73a95359f2ba72afb14ef0fe10c970b020a070206030d0201130034,0x62c960d34dc33ccf352319150d090503050201070067,0x5fbb5d9f3da33ca129b925a10cfd0cd901b311070206030c020a0d000a,0x58f357b754eb54a137912acd03854d31020c0503040a0201070006,0x62a3588d52b94ae51cc908ad431d0b07020603040502020b0041,0x62a150854ec34acf3cdb36d715db0d090705030107020011,0x57cd57b955d754d342c935a36157210208030b0207050007,0x5fd155cd50c136d932fd2e971f8911f53d130d09050304060201070021,0x5fb75ae74bf33ff53c8128e122b501a7190d0503040802030b0028,0x61a15ed5498742f32ed30ddf09c905930b03040201070027,0x5ff35dcf529144b5228319cf11b52713021007050202010200018e,0x5ad351d7478545bb3bbd2ecf1cfd19a90ed527130b02080406050405020a0b000d]
private def witnessBlock5 : Array Nat := #[0x5d814c8f49f93ca331ef2a8323f920a51cfb18fd1713090a04020206020057,0x62d161f346a137eb33db33060201030010,0x5afd52f14dfb4cff4cbf44f137b9271d0f0703040204050026,0x629553d752b348dd47cd01833919070502040c02010d006d,0x619f5adf3b9b37d72f9924ff15af04ff02cb01ab0f07030603020205020001be,0x629159954dcd3dd73bf929d30f0208030602040a02010b0007,0x58eb4dff4ccd49e947fb44d13acd07b1019b1d0f02080502040602010b005f,0x5b9d57dd57b53de338a733f72e8f0dd54311050404050201070010,0x60cd58f9578d41db35f32da5029b021e03060102020005,0x61fd59f352fd26ff22c71bef0cb36f47310f03060201050061,0x62cd609f4fdb11bd0a8303ef01e30907020603040602010d003f,0x62bf5c834b8b38eb0be7039301bd018b0d09070502040e020313000f,0x5ded579b56d755db26cd06837553270d02040f020107000c,0x5df955cb48bd489931f72aeb228f0187210d020802060604120202130012,0x569353b75385519d47dd279309ff01ab3b332103100306030105020005,0x56c955ff50f934a52de523e312d103d9029b028d01a93525020c030a070206030405020311001a,0x54c950c9488f46c542d942d136a935e91fa313110b030d0204050020,0x60a55a9551a537dd30dd29a514e3059704f10b030606020503000284,0x60dd539b51994bd53dbf288f02eb2d020c05060304020107000d,0x5ca155e753834b9d43fd3eef15b74b2d1f070502040302020b0009,0x60f956b953f74dc51c9904f901e97b47210b070304070206050075,0x619759b356d14d870aa979452b0d020604040a02010b000a,0x60b15af345d53ac5349310dd04fb04f55b2f1b15130b090304020213002b,0x62c35cf34ab14a8b22c101b73f210d05020408020107000c,0x58ef55f155c74de14b872cc90e853f0f020c020611020103004c,0x60f7608143cd348d25a504d101935b39352b150f0302020302004f,0x5ced4fed4f9943893ea134b12fd920df01c977290d05030302020b0001,0x60eb57fd4fe743eb30a92b9705fb04971f130b0703060302020902000196,0x62994ccb3cff36c32fcd2eab2dd124cf079d02cf19150905020201020052,0x61ed60ff4ac537f703ab332d190f090705060403021e1d004c,0x5ddd57c354b94cc940c72aab71210f0d0b070206030802031d0002,0x62cb5bbf5ba53bcb369902080206030a02020b0023]
private def witnessBlock6 : Array Nat := #[0x62d9588b4dfd43ab088102ef02b5018b4f470d07030d02020d0002e5,0x62c75f9d47d9389b2fb902bf371d020c09050305020111001a,0x61d15efb4b953bef3ab523150d0902080503040b02021d0009,0x60915fa153c528cb1ac916b906e72d29250d0704020201020051,0x62bb55fd4fc73a8922a707f105ed05cf27150f0b090308030201030034,0x59eb4fe14edf3e8b39fd32ad2eff20cd03c5671d130f0903080503060203170003,0x61db5de55b8f3f832abf37070306030a02010d006b,0x61bb5999528b4ef718ef13f101e36d17070503040502010b0015,0x618760855bc12fab26bf39330d07050204020201020001ca,0x5ce34f8f4b81468d419b3dcb24ad038b01a90191211d0408030a0201050001bc,0x5ac358814f814bd74a8f45b109fb018d170b0208020603060201170019,0x5e9b518950d94ad143c12dcb1abf0ebb6919090502040d0202070029,0x5fb15ee956db30b70fc50aff615f312b1713020a07050204030061,0x5ea951ad4ff544c32ec129bd1fe51ec31ac50187150907050309020113003e,0x62d5558b5487448322c5512515030c020602040f0201070008,0x5fe14fcf4efb3fdb3981319d19d116dd02cd01d9150f0b02060303020207000d,0x5fc355b14fe348c53bc50f830ea101952f150f020a040805030502011d001f,0x61c35b975aaf50f314f515110f0902040b020a050001ab,0x62dd60f54c9b29a90aff02bf654902080305020405002a,0x61e95a8b588543b10da508cf01a73b1d0d030b0204050011,0x5ebb5399458f40f34081359134dd24a917db27070306030802010b00018e,0x60a959a14ff723931ea31ae319a117b30d893907040602040802080b0014,0x5fa75eed56dd56ad2b995319130d0705030201030074,0x61cf56f94cf742bb31a74d1d150d030a0308031a0203130007,0x62ad54bf4fad4d8538ef31bd09d7130f03060204020204020072,0x5ecf5b8555a346df21a30abb089905f7170f09020805030f02020d0023,0x57df55b94f853fa73bb136fd36c512a377332f0d0b020805030e02010b000e,0x60d559ef59852e950ea702b77b3b0322170b02040e020207000c,0x60b558b1538d44f331fb1bed0afd04f717030e070504020201020051,0x60c352b7518543c330ff25f711b702a9734302080312020105000e,0x62b95acf57f941b904a701c535330b020a0308020402020c020007,0x62935ab958893af325b94f2b1715110f0606030302012f0001de]
private def witnessBlock7 : Array Nat := #[0x5cf558b754b34ed13bb33ae518ed01e301b715020602040103030019,0x61c152d9509f4acd3ad930e114a102db19090503080201070029,0x629b57e353d147d337c92595038b190d090705030102020023,0x5fed5c9b5bc940a7128107bd069502b9018323050204010303000f,0x628f5bdd57952af910e902c502a949270f020c0306030602010b00019d,0x60c157ff468944cd39ff23e7199703df77230210070502040702110b0013,0x60cf4cc147f343f342eb2baf01b527032402120f0d030602040e0206070045,0x60c95db94ffb4eb91bd9199503d101c94907030404020105001b,0x61f960fd5daf2dbf088f19020603030202070052,0x62d74de749fd4781419740a33f3327170f030605020103000183,0x60f15abd4db34189219303a902fb02ef02cd4719020805030c02030b000e,0x62df5df549b3479f2cdd26a70d0206030d0208070022,0x62c1619b59bf05b101cb021402080505040802020b0001cb,0x58b5589353fd52ab49c52cb518fb15020a0208020413020105001f,0x608353b352f34eb7439704fb03a901e15127090206020409021107000f,0x5ca756ff49df48c339c71aef0aeb088701bb2d23170f020c090705060404020e11000d,0x62e559e14fa940ff35b52abb311d0b07030b02010500018d,0x628d5dd951e349f72fcb08f5350704090201070036,0x61e34adb3db330bd2dd519c10d9b02cf02a569452b1b0312020c030a070502040108030001a9,0x5d835bbd58b939b339ad13fb099501d77d19170b02080306030402010b0029,0x5adb4f954bfb4295419131fd2ce72bf50883019f01952502100b09040402020302000186,0x5db35c8d57ab53d553890185310b0204070206050048,0x628161ff5f9f05af0d0b0703020201020002,0x60b758d3548d52d71bb110f709bd09b1130b050204060201070006,0x558d54e94ea34cd741af35fb05b903ed01f32b21170b09050608040a0201070048,0x62c55c95469314a709a708df05ab01b17f311b130f0b0204100201170027,0x61f157e751ab34a72ba304bb03d959350228150904080503040109030037,0x5d935ba959a745eb20ef12ff10ef0183231109020805060407020111001b,0x62d354f74de54bdd3ba5048d33191109070206030e02010d000b,0x5ac157c7579352c3508b2bb3028d1f1b02160b050204010202005d,0x5bf554c74fb947bd47af31c517e50fa106af01d11507020602040b02010b0069,0x60e54bd345c73eb539e118d70bbd02ed02cd01db755f5725150f0b0503030202170026]
private def witnessBlock8 : Array Nat := #[0x61b361b15b8118af08c7068f09070206030702030d0028,0x5fad5b9556fb52d1429f01a5550b020803040b0201050006,0x56e1559d50bf499b45e344c5379b06eb6307020603041202030b0007,0x5fc158fb52fb49a347e71ae71693028f3119020c0903020201020001c2,0x56e5549353e753a91fbd13a70fa30eb90dc303a7675d2723090304040208050009,0x5ef55ac958bb3ae926db25fd1b910287352f251509040201030002,0x61d754cd54894ac118ad17a706cf02e902ad291d09050306020107002f,0x5fd95ebf5ae94acb04832f1f0d0b02080505040e0202170031,0x5ebd5ea74bb540bf3cd32fa316b101c91d15130f02080503020209020013,0x62e15ccd45e9438b34fb1cf902b1210b03100204050040,0x5def59c3488346bf0b8d0295028501873d3525211d19110f070502041d0202110045,0x5edb599147cb46c1419d3d872cf310c901d74302040c02010700018b,0x57d953cd4fab488145ef41d528c70daf0997150f070502041502010d0040,0x62a7628341cf389f05a90387733f070311020105001c,0x61a760994c8d35cf2ba507ab02e301db65020a02060303020107001e,0x58f554fb36dd34b9338923c91ee719f315ad11d90faf01bf6f4b29250b09020803060103020049,0x60ad5fab4e9b43c72bf31fe3069703c90f0d020803070201050033,0x61955ba756f34aa136ef08eb3309070506030b02020d0050,0x628551d546a943853bd711e511dd3331110705060404150203130045,0x5ef95df158d940c53ecf34e909ff02930d0502040103030011,0x62e35edf54a3309926d123a70fff0206030104020005,0x5ffb5ad759ab3ebd3bd922ab0289231713090705030902010d004a,0x5f8f5ce748cd45f744b131811bc102bf1f19070503060201110002,0x5ddf50a34ff145db44932c9313d3098501914f2d1d150f030c07020403020e050039,0x5dff58a34bb9469b428d30ab26c7078702cf01813505110201030067,0x5d8555f74ef946d33c852ef52e9b09e3574b3f0d0b0907020407020313000d,0x609756a5518d4a853ef528db16890acd19170b070503080202170018,0x5ef35dd744c743e32cbd1d830bcd048f01cf01850216070506030902110b0070,0x62ab4fff49a947b93d913bed15bd01ed231904060309020e07003d,0x61c55cb15b9138ab2aa901ad51250d0b090308020405020105000188,0x60cb5ec950c348c723bf1bbb5b37250214090c020103003a,0x5e9355914ae949f143912b9d23fd11ed11cf130f0b070206030c02020b0064]
private def witnessBlock9 : Array Nat := #[0x62a554f54feb24bb23e91ed91cc319b1078127230b07050304050201110012,0x5ee55dd547b742b130c32f912ccb249701bd018d0f05020405020607005f,0x5bb15a8f57c54d8f2ab31f971d9509c307ed470902060204070202110005,0x5ffd55bd559b51dd35b731d12fa902c10d0304080201050022,0x62db59b747e530a72bd921cd0dd106f1048b1d0b090208050302020102000a,0x5bcf5af1568552af4a9533c301e10b0208040603040702020b002a,0x5eb55cbd5be353db4ff34502180903020201020001de,0x62e761c95ce527cb17050604020201020051,0x62cf5fa94ef54d8d3ce3511109070502040502020d0001a1,0x5ea35a9158834fd121a110a307d106e3059b03830705030902010d0028,0x53b952bf4fb743a138cd37e92c992ac91dc9048b03f53d021409020802060204040212110057,0x5e975e8956bb47d546eb23f1231f0b070502040e02032f000f]

private def witnessBlock : Nat → Array Nat
  | 0 => witnessBlock0
  | 1 => witnessBlock1
  | 2 => witnessBlock2
  | 3 => witnessBlock3
  | 4 => witnessBlock4
  | 5 => witnessBlock5
  | 6 => witnessBlock6
  | 7 => witnessBlock7
  | 8 => witnessBlock8
  | 9 => witnessBlock9
  | _ => #[]

def witnessCode (i : Nat) : Nat :=
  (witnessBlock (i / 32))[i % 32]?.getD 0

def ordinaryCount : Nat := 6324

end PartitionPrimeData

namespace PartitionPrimeData
open PartitionPrimeCertificate

/-- The certificate stores a sequence of base-128 varints, little-endian by byte.
Any excess bytes beyond the fixed reader limit give an ordinary natural value;
the arithmetic soundness check is independent of encoding validity. -/
def readVar : Nat → Nat → Nat × Nat
  | 0, z => (0,z)
  | fuel+1, z =>
    let b := z % 256
    let tail := z / 256
    if b < 128 then (b,tail) else
      let higher := readVar fuel tail
      (b % 128 + 128 * higher.1,higher.2)

def takeVar (z : Nat) := readVar 48 z

def readFactors : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel+1, z =>
    if z = 0 then [] else
      let f := takeVar z
      let tag := f.1 - 1
      if tag % 2 = 0 then (tag/2,1) :: readFactors fuel f.2 else
        let e := takeVar f.2
        (tag/2,e.1) :: readFactors fuel e.2

def factorsAt (z : Nat) : List (Nat × Nat) := readFactors 48 z

def ordinaryRow (i : Nat) : Row :=
  let p := takeVar (ordinaryCode i)
  let a := takeVar p.2
  ⟨p.1,a.1,factorsAt a.2⟩

def primeValue (index : Nat) : Nat :=
  if index < ordinaryCount then (ordinaryRow index).value else 2

def prior (i index : Nat) : Nat :=
  if index < i ∧ index < ordinaryCount then (ordinaryRow index).value else 2

def ordinaryOK (i : Nat) : Bool :=
  let row := ordinaryRow i
  let fs := row.factors.map fun f => (prior i f.1,f.2)
  row.value == 2 ||
    (1 < row.value && factorProduct fs == row.value-1 &&
     modPow row.value row.witness (row.value-1) == 1 &&
     fs.all fun f => modPow row.value row.witness ((row.value-1)/f.1) != 1)

private def allRows : Array Row := Array.ofFn (n := ordinaryCount) fun i => ordinaryRow i.val

/-- Transfer the random-access checks to the general Lucas traversal once. -/
theorem primeValues {P : Nat → Prop} (rules : LucasRules P)
    (h : ∀ i, i < ordinaryCount → ordinaryOK i = true) (j : Nat) : P (primeValue j) := by
  have valid (i : Fin allRows.size) : validAt allRows i = true := by
    have hi : i.val < ordinaryCount := by simpa [allRows] using i.isLt
    simpa [validAt, factorAt, allRows, ordinaryOK, prior] using h i.val hi
  unfold primeValue
  split
  · rename_i bound
    let t : Fin allRows.size := ⟨j,by simpa [allRows] using bound⟩
    have pr := allPrime rules allRows valid t
    simpa [allRows,t] using pr
  · exact rules.two

structure Witness where
  k : Nat
  ordinaryIndex : Nat
  D : Nat
  v : Nat
  factors : List (Nat × Nat)

def witnessRow (n : Nat) : Witness :=
  let k := takeVar (witnessCode (n - 1001))
  let tag := takeVar k.2
  let d := takeVar tag.2
  let v := takeVar d.2
  ⟨k.1,tag.1,d.1,v.1,(factorsAt v.2).map fun f => (primeValue f.1,f.2)⟩

def cayley (N D v : Nat) : Coords :=
  let h := (v*v%N + N - D%N)%N
  let inv := modPow N h (N-2)
  ((v*v+D)*inv%N,2*v*inv%N)

def expression (p q : Nat → Nat) (n k : Nat) : Nat := k*p n*q n*(p n-q n)-1

def witnessOK (p q : Nat → Nat) (n : Nat) : Bool :=
  let row := witnessRow n
  let N := expression p q n row.k
  0 < row.k && row.k ≤ n &&
    (if row.ordinaryIndex = 0 then plusValid N row.D (cayley N row.D row.v) row.factors
     else primeValue (row.ordinaryIndex-1) == N)

theorem factorsKnown {P : Nat → Prop} (known : ∀ i, P (primeValue i)) (n : Nat) :
    ∀ f ∈ (witnessRow n).factors, P f.1 := by
  intro f member
  dsimp [witnessRow] at member
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp member
  exact known x.1

/-- A finite family of fixed-size blocks can be discharged independently. -/
def checkBlock (test : Nat → Bool) (stop size i : Nat) : Bool :=
  (List.range size).all fun j => !(i*size+j < stop) || test (i*size+j)

theorem checkBlock_sound (test : Nat → Bool) (stop size : Nat) (pos : 0 < size)
    (blocks : ∀ b, b ≤ (stop-1)/size → checkBlock test stop size b = true)
    (i : Nat) (hi : i < stop) : test i = true := by
  have rem : i%size ∈ List.range size := List.mem_range.mpr (Nat.mod_lt _ pos)
  have hb := blocks (i/size) (Nat.div_le_div_right (by omega : i ≤ stop-1))
  have yes := List.all_eq_true.mp hb (i%size) rem
  have eq : i/size*size + i%size = i := by
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div i size
  simpa [eq,hi] using yes

theorem witness_from_checks {P : Nat → Prop} (p q : Nat → Nat) (n : Nat)
    (plusRule : ∀ N D g fs, (∀ f ∈ fs, P f.1) → plusValid N D g fs = true → P N)
    (known : ∀ i, P (primeValue i)) (valid : witnessOK p q n = true) :
    ∃ k, 0 < k ∧ k ≤ n ∧ P (expression p q n k) := by
  simp only [witnessOK, Bool.and_eq_true_iff, decide_eq_true_eq] at valid
  obtain ⟨⟨pos,le⟩,test⟩ := valid
  let row := witnessRow n
  refine ⟨row.k,pos,le,?_⟩
  by_cases tag : row.ordinaryIndex = 0
  · apply plusRule _ row.D (cayley _ row.D row.v) row.factors
    · exact factorsKnown known n
    · simpa only [row, if_pos tag] using test
  · have eq : primeValue (row.ordinaryIndex-1) = expression p q n row.k := by
      exact beq_iff_eq.mp (by simpa only [row, if_neg tag] using test)
    rw [← eq]
    exact known _

end PartitionPrimeData

namespace PartitionPrimeData

theorem coverEight (test : Nat → Bool) (stop : Nat) {s i : Nat} (pos : 0 < s)
    (h0 : checkBlock test stop s (8*i+0) = true)
    (h1 : checkBlock test stop s (8*i+1) = true)
    (h2 : checkBlock test stop s (8*i+2) = true)
    (h3 : checkBlock test stop s (8*i+3) = true)
    (h4 : checkBlock test stop s (8*i+4) = true)
    (h5 : checkBlock test stop s (8*i+5) = true)
    (h6 : checkBlock test stop s (8*i+6) = true)
    (h7 : checkBlock test stop s (8*i+7) = true) :
    checkBlock test stop (8*s) i = true := by
  apply List.all_eq_true.mpr
  intro j member
  have bound : j < 8*s := List.mem_range.mp member
  have quotient : j/s < 8 := (Nat.div_lt_iff_lt_mul pos).mpr bound
  have cases : j/s = 0 ∨ j/s = 1 ∨ j/s = 2 ∨ j/s = 3 ∨
      j/s = 4 ∨ j/s = 5 ∨ j/s = 6 ∨ j/s = 7 := by
    generalize j/s = k at quotient ⊢
    omega
  have check : checkBlock test stop s (8*i+j/s) = true := by
    rcases cases with x|x|x|x|x|x|x|x <;> rw [x] <;> assumption
  have atRem := List.all_eq_true.mp check (j%s) (List.mem_range.mpr (Nat.mod_lt j pos))
  have index : (8*i+j/s)*s + j%s = i*(8*s)+j := by
    rw [Nat.add_mul,Nat.add_assoc]
    have whole : j/s*s + j%s = j := by
      simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div j s
    rw [whole,Nat.mul_comm 8 i,Nat.mul_assoc]
  simpa [index] using atRem

end PartitionPrimeData


namespace PartitionPrimeData
open PartitionPrimeCertificate
open A239207Counts

private def oBlock (b : Nat) := checkBlock ordinaryOK ordinaryCount 64 b
private theorem oSplit {b : Nat} :
    checkBlock ordinaryOK ordinaryCount 8 (8*b+0) = true →
    checkBlock ordinaryOK ordinaryCount 8 (8*b+1) = true →
    checkBlock ordinaryOK ordinaryCount 8 (8*b+2) = true →
    checkBlock ordinaryOK ordinaryCount 8 (8*b+3) = true →
    checkBlock ordinaryOK ordinaryCount 8 (8*b+4) = true →
    checkBlock ordinaryOK ordinaryCount 8 (8*b+5) = true →
    checkBlock ordinaryOK ordinaryCount 8 (8*b+6) = true →
    checkBlock ordinaryOK ordinaryCount 8 (8*b+7) = true →
    oBlock b = true := @coverEight ordinaryOK ordinaryCount 8 b (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem oBlocks : ∀ b, b ≤ 98 → oBlock b = true
  | 0, _ => by apply oSplit <;> decide +kernel
  | 1, _ => by apply oSplit <;> decide +kernel
  | 2, _ => by apply oSplit <;> decide +kernel
  | 3, _ => by apply oSplit <;> decide +kernel
  | 4, _ => by apply oSplit <;> decide +kernel
  | 5, _ => by apply oSplit <;> decide +kernel
  | 6, _ => by apply oSplit <;> decide +kernel
  | 7, _ => by apply oSplit <;> decide +kernel
  | 8, _ => by apply oSplit <;> decide +kernel
  | 9, _ => by apply oSplit <;> decide +kernel
  | 10, _ => by apply oSplit <;> decide +kernel
  | 11, _ => by apply oSplit <;> decide +kernel
  | 12, _ => by apply oSplit <;> decide +kernel
  | 13, _ => by apply oSplit <;> decide +kernel
  | 14, _ => by apply oSplit <;> decide +kernel
  | 15, _ => by apply oSplit <;> decide +kernel
  | 16, _ => by apply oSplit <;> decide +kernel
  | 17, _ => by apply oSplit <;> decide +kernel
  | 18, _ => by apply oSplit <;> decide +kernel
  | 19, _ => by apply oSplit <;> decide +kernel
  | 20, _ => by apply oSplit <;> decide +kernel
  | 21, _ => by apply oSplit <;> decide +kernel
  | 22, _ => by apply oSplit <;> decide +kernel
  | 23, _ => by apply oSplit <;> decide +kernel
  | 24, _ => by apply oSplit <;> decide +kernel
  | 25, _ => by apply oSplit <;> decide +kernel
  | 26, _ => by apply oSplit <;> decide +kernel
  | 27, _ => by apply oSplit <;> decide +kernel
  | 28, _ => by apply oSplit <;> decide +kernel
  | 29, _ => by apply oSplit <;> decide +kernel
  | 30, _ => by apply oSplit <;> decide +kernel
  | 31, _ => by apply oSplit <;> decide +kernel
  | 32, _ => by apply oSplit <;> decide +kernel
  | 33, _ => by apply oSplit <;> decide +kernel
  | 34, _ => by apply oSplit <;> decide +kernel
  | 35, _ => by apply oSplit <;> decide +kernel
  | 36, _ => by apply oSplit <;> decide +kernel
  | 37, _ => by apply oSplit <;> decide +kernel
  | 38, _ => by apply oSplit <;> decide +kernel
  | 39, _ => by apply oSplit <;> decide +kernel
  | 40, _ => by apply oSplit <;> decide +kernel
  | 41, _ => by apply oSplit <;> decide +kernel
  | 42, _ => by apply oSplit <;> decide +kernel
  | 43, _ => by apply oSplit <;> decide +kernel
  | 44, _ => by apply oSplit <;> decide +kernel
  | 45, _ => by apply oSplit <;> decide +kernel
  | 46, _ => by apply oSplit <;> decide +kernel
  | 47, _ => by apply oSplit <;> decide +kernel
  | 48, _ => by apply oSplit <;> decide +kernel
  | 49, _ => by apply oSplit <;> decide +kernel
  | 50, _ => by apply oSplit <;> decide +kernel
  | 51, _ => by apply oSplit <;> decide +kernel
  | 52, _ => by apply oSplit <;> decide +kernel
  | 53, _ => by apply oSplit <;> decide +kernel
  | 54, _ => by apply oSplit <;> decide +kernel
  | 55, _ => by apply oSplit <;> decide +kernel
  | 56, _ => by apply oSplit <;> decide +kernel
  | 57, _ => by apply oSplit <;> decide +kernel
  | 58, _ => by apply oSplit <;> decide +kernel
  | 59, _ => by apply oSplit <;> decide +kernel
  | 60, _ => by apply oSplit <;> decide +kernel
  | 61, _ => by apply oSplit <;> decide +kernel
  | 62, _ => by apply oSplit <;> decide +kernel
  | 63, _ => by apply oSplit <;> decide +kernel
  | 64, _ => by apply oSplit <;> decide +kernel
  | 65, _ => by apply oSplit <;> decide +kernel
  | 66, _ => by apply oSplit <;> decide +kernel
  | 67, _ => by apply oSplit <;> decide +kernel
  | 68, _ => by apply oSplit <;> decide +kernel
  | 69, _ => by apply oSplit <;> decide +kernel
  | 70, _ => by apply oSplit <;> decide +kernel
  | 71, _ => by apply oSplit <;> decide +kernel
  | 72, _ => by apply oSplit <;> decide +kernel
  | 73, _ => by apply oSplit <;> decide +kernel
  | 74, _ => by apply oSplit <;> decide +kernel
  | 75, _ => by apply oSplit <;> decide +kernel
  | 76, _ => by apply oSplit <;> decide +kernel
  | 77, _ => by apply oSplit <;> decide +kernel
  | 78, _ => by apply oSplit <;> decide +kernel
  | 79, _ => by apply oSplit <;> decide +kernel
  | 80, _ => by apply oSplit <;> decide +kernel
  | 81, _ => by apply oSplit <;> decide +kernel
  | 82, _ => by apply oSplit <;> decide +kernel
  | 83, _ => by apply oSplit <;> decide +kernel
  | 84, _ => by apply oSplit <;> decide +kernel
  | 85, _ => by apply oSplit <;> decide +kernel
  | 86, _ => by apply oSplit <;> decide +kernel
  | 87, _ => by apply oSplit <;> decide +kernel
  | 88, _ => by apply oSplit <;> decide +kernel
  | 89, _ => by apply oSplit <;> decide +kernel
  | 90, _ => by apply oSplit <;> decide +kernel
  | 91, _ => by apply oSplit <;> decide +kernel
  | 92, _ => by apply oSplit <;> decide +kernel
  | 93, _ => by apply oSplit <;> decide +kernel
  | 94, _ => by apply oSplit <;> decide +kernel
  | 95, _ => by apply oSplit <;> decide +kernel
  | 96, _ => by apply oSplit <;> decide +kernel
  | 97, _ => by apply oSplit <;> decide +kernel
  | 98, _ => by apply oSplit <;> decide +kernel
  | b+99, h => by omega

private def targetOK (i : Nat) : Bool :=
  witnessOK pValue qValue (i + 1001)

private def wBlock (b : Nat) := checkBlock targetOK 300 8 b
private theorem wSplit {b : Nat} :
    checkBlock targetOK 300 1 (8*b+0) = true →
    checkBlock targetOK 300 1 (8*b+1) = true →
    checkBlock targetOK 300 1 (8*b+2) = true →
    checkBlock targetOK 300 1 (8*b+3) = true →
    checkBlock targetOK 300 1 (8*b+4) = true →
    checkBlock targetOK 300 1 (8*b+5) = true →
    checkBlock targetOK 300 1 (8*b+6) = true →
    checkBlock targetOK 300 1 (8*b+7) = true →
    wBlock b = true := @coverEight targetOK 300 1 b (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem wBlocks : ∀ b, b ≤ 37 → wBlock b = true
  | 0, _ => by apply wSplit <;> decide +kernel
  | 1, _ => by apply wSplit <;> decide +kernel
  | 2, _ => by apply wSplit <;> decide +kernel
  | 3, _ => by apply wSplit <;> decide +kernel
  | 4, _ => by apply wSplit <;> decide +kernel
  | 5, _ => by apply wSplit <;> decide +kernel
  | 6, _ => by apply wSplit <;> decide +kernel
  | 7, _ => by apply wSplit <;> decide +kernel
  | 8, _ => by apply wSplit <;> decide +kernel
  | 9, _ => by apply wSplit <;> decide +kernel
  | 10, _ => by apply wSplit <;> decide +kernel
  | 11, _ => by apply wSplit <;> decide +kernel
  | 12, _ => by apply wSplit <;> decide +kernel
  | 13, _ => by apply wSplit <;> decide +kernel
  | 14, _ => by apply wSplit <;> decide +kernel
  | 15, _ => by apply wSplit <;> decide +kernel
  | 16, _ => by apply wSplit <;> decide +kernel
  | 17, _ => by apply wSplit <;> decide +kernel
  | 18, _ => by apply wSplit <;> decide +kernel
  | 19, _ => by apply wSplit <;> decide +kernel
  | 20, _ => by apply wSplit <;> decide +kernel
  | 21, _ => by apply wSplit <;> decide +kernel
  | 22, _ => by apply wSplit <;> decide +kernel
  | 23, _ => by apply wSplit <;> decide +kernel
  | 24, _ => by apply wSplit <;> decide +kernel
  | 25, _ => by apply wSplit <;> decide +kernel
  | 26, _ => by apply wSplit <;> decide +kernel
  | 27, _ => by apply wSplit <;> decide +kernel
  | 28, _ => by apply wSplit <;> decide +kernel
  | 29, _ => by apply wSplit <;> decide +kernel
  | 30, _ => by apply wSplit <;> decide +kernel
  | 31, _ => by apply wSplit <;> decide +kernel
  | 32, _ => by apply wSplit <;> decide +kernel
  | 33, _ => by apply wSplit <;> decide +kernel
  | 34, _ => by apply wSplit <;> decide +kernel
  | 35, _ => by apply wSplit <;> decide +kernel
  | 36, _ => by apply wSplit <;> decide +kernel
  | 37, _ => by apply wSplit <;> decide +kernel
  | b+38, h => by omega

private theorem known_primes (j : Nat) : ByDivisors (primeValue j) := by
  apply primeValues coreLucas _ j
  exact checkBlock_sound ordinaryOK ordinaryCount 64 (by decide) oBlocks

theorem certified_witness (n : Nat) (lo : 1000 < n) (hi : n ≤ 1300) :
    ∃ k, 0 < k ∧ k ≤ n ∧ ByDivisors (expression pValue qValue n k) := by
  have hv := checkBlock_sound targetOK 300 8 (by decide) wBlocks (n - 1001) (by omega)
  have hadd : n - 1001 + 1001 = n := by omega
  have hw : witnessOK pValue qValue n = true := by simpa [targetOK, hadd] using hv
  exact witness_from_checks pValue qValue n plusByDivisors known_primes hw

end PartitionPrimeData

theorem OMA.solution : OMA.R_oeis_a239207_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨hp,hq⟩ := A239207Counts.counts_correct n lo hi
  obtain ⟨k,hk,hb,prime⟩ := PartitionPrimeData.certified_witness n lo hi
  have hpw : (PartitionPrimeData.expression A239207Counts.pValue A239207Counts.qValue n k).Prime := Nat.prime_def.mpr prime
  exact ⟨k,hk,hb,by simpa only [OMA.S_oeis_a239207.r,hp,hq,PartitionPrimeData.expression] using hpw⟩
