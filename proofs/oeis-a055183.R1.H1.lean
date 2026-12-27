import OMAReductions.R_oeis_a055183_R1

-- Problem: oeis-a055183.R1.H1 (every 1 <= m <= 184 occurs in stage 69)
-- Credit: @vidyakin
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/251939
-- Source: https://oeis.org/A055183
-- Shorter proof by @czm111111. Encode depth in the type and compare the
-- segment with the list of pairs in numerical order up to permutation.

open OMA.S_oeis_a055183

/-- A complete binary tree. The low bit selects the first branch. -/
private def Table : ℕ → Type
  | 0 => ℕ
  | n+1 => Table n × Table n

private def blank : (n : ℕ) → Table n
  | 0 => (0 : ℕ)
  | n+1 => (blank n, blank n)

private def readAt : (n : ℕ) → Table n → ℕ → ℕ
  | 0, v, k => if k = 0 then v else 0
  | n+1, t, k => readAt n (if k%2 = 0 then t.1 else t.2) (k/2)

private def bump : (n : ℕ) → Table n → ℕ → Table n
  | 0, v, _ => Nat.succ v
  | n+1, t, k =>
    if k%2 = 0 then (bump n t.1 (k/2), t.2) else (t.1, bump n t.2 (k/2))

/-- Read from t throughout, updating a separate accumulator. -/
private def scan (t : Table 9) : ℕ → Table 9 → Table 9
  | 0, acc => acc
  | i+1, acc =>
    let v := readAt 9 t i
    if v = 0 then scan t i acc else scan t i (bump 9 (bump 9 acc i) v)

/-- The support bound starts at six and grows by four per step.
Each increase is checked against the current counts before proceeding. -/
private def checkStages : ℕ → ℕ → Table 9 → Bool
  | 0, _, t => (List.range 184).all fun i => decide (0 < readAt 9 t (i+1))
  | n+1, m, t => ((List.range m).all fun i => decide (readAt 9 t i < m+4)) &&
      checkStages n (m+4) (scan t m t)

private lemma zeroes (d k : ℕ) : readAt d (blank d) k = 0 := by
  induction d generalizing k with
  | zero => simp [readAt, blank]
  | succ d ih => simp [readAt, blank, ih]

private lemma read_bump {d : ℕ} (t : Table d) (i k : ℕ) (hi : i < 2^d) :
    readAt d (bump d t i) k = readAt d t k + if i = k then 1 else 0 := by
  induction d generalizing i k with
  | zero =>
    have : i = 0 := by simp at hi; omega
    subst i
    by_cases hk : k = 0
    · simp [readAt,bump,hk]
    · simp [readAt,hk,Ne.symm hk]
  | succ d ih =>
    rw [pow_succ] at hi
    have h : i/2 < 2^d := by omega
    have rd (s : Table (d+1)) :
        readAt (d+1) s k = readAt d (if k%2 = 0 then s.1 else s.2) (k/2) := by rfl
    rw [bump]
    by_cases he : i % 2 = 0
    · erw [if_pos he, rd t, rd]
      by_cases hk : k % 2 = 0
      · erw [if_pos hk, if_pos hk, ih _ _ _ h]
        split_ifs <;> omega
      · erw [if_neg hk, if_neg hk, if_neg (show i ≠ k by omega), Nat.add_zero]
    · erw [if_neg he, rd t, rd]
      by_cases hk : k % 2 = 0
      · erw [if_pos hk, if_pos hk, if_neg (show i ≠ k by omega), Nat.add_zero]
      · erw [if_neg hk, if_neg hk, ih _ _ _ h]
        split_ifs <;> omega

private lemma read_scan (t acc : Table 9) (m y : ℕ) (hm : m ≤ 512)
    (hb : ∀ i < m, readAt 9 t i < 512) :
    readAt 9 (scan t m acc) y = readAt 9 acc y +
      (((List.range m).filter fun i => decide (0 < readAt 9 t i)).flatMap
        fun i => [i, readAt 9 t i]).count y := by
  induction m generalizing acc with
  | zero => simp [scan]
  | succ m ih =>
    have ih' := fun a => ih a (by omega) (fun i hi => hb i (by omega))
    have h : m < 2^9 := by omega
    have h' : readAt 9 t m < 2^9 := hb m (by omega)
    rw [List.range_succ, List.filter_append, List.flatMap_append, List.count_append]
    by_cases hz : readAt 9 t m = 0
    · simp [scan,hz,ih']
    · simp only [scan, hz, if_false, ih', read_bump _ _ _ h', read_bump _ _ _ h,
        List.filter_cons, decide_eq_true_eq, if_pos (Nat.pos_of_ne_zero hz),
        List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega

private lemma cert : checkStages 69 6 (bump 9 (blank 9) 5) = true := by
  decide +kernel

private lemma eraseDups_nodup (l : List ℕ) : l.eraseDups.Nodup := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h k ih =>
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨?_, ih (as.filter (fun b => !b == a)).length
        (by have := List.length_filter_le (fun b => !b == a) as; simp at hn; omega) _ rfl⟩
      rw [List.mem_eraseDups, List.mem_filter]
      simp

/-- Each represented value contributes a pair. The traversal visits those
pairs in a different order, which preserves all counts. -/
private lemma advance (xs : List ℕ) (t : Table 9) (b : ℕ) (h : b+4 ≤ 512)
    (ht : ∀ i, xs.count i = readAt 9 t i) (hx : ∀ i ∈ xs, i < b)
    (hb : ∀ i < b, readAt 9 t i < b+4) :
    (∀ y, (xs ++ nextSegment xs).count y = readAt 9 (scan t b t) y) ∧
    ∀ i ∈ xs ++ nextSegment xs, i < b+4 := by
  constructor
  · intro y
    let L := (List.range b).filter fun i => decide (0 < readAt 9 t i)
    have perm : xs.eraseDups.Perm L := by
      rw [List.perm_ext_iff_of_nodup (eraseDups_nodup xs) (List.nodup_range.filter _)]
      intro x
      rw [List.mem_eraseDups, ← List.count_pos_iff, ht]
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨fun p => ⟨hx x (List.count_pos_iff.mp ((ht x).symm ▸ p)),p⟩,And.right⟩
    have eq : (nextSegment xs).Perm (L.flatMap fun i => [i,readAt 9 t i]) := by
      unfold nextSegment
      simp_rw [ht]
      exact perm.flatMap (fun _ _ => List.Perm.refl _)
    rw [List.count_append, eq.count_eq, ht, read_scan t t b y (by omega)
      (fun i hi => (hb i hi).trans_le h)]
  · intro i hi
    obtain hi|hi := List.mem_append.mp hi
    · exact (hx i hi).trans (by omega)
    obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp hi
    have hj' := hx j (List.mem_eraseDups.mp hj)
    simp only [List.mem_cons, List.not_mem_nil, or_false, ht] at he
    have := hb j hj'
    omega

private lemma verified (n k b : ℕ) (t : Table 9) (bound : b + 4*n ≤ 512)
    (ht : ∀ i, (stage k).count i = readAt 9 t i) (hx : ∀ i ∈ stage k, i < b)
    (h : checkStages n b t = true) :
    ∀ m : ℕ, 0 < m → m ≤ 184 → m ∈ stage (k+n) := by
  induction n generalizing k b t with
  | zero =>
    intro m hm hb
    rw [Nat.add_zero, ← List.count_pos_iff, ht]
    have hpos : 0 < readAt 9 t (m-1+1) :=
      of_decide_eq_true (List.all_eq_true.mp h (m-1) (List.mem_range.mpr (by omega)))
    rwa [Nat.sub_add_cancel hm] at hpos
  | succ n ih =>
    simp only [checkStages, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at h
    obtain ⟨hc,hs⟩ := advance _ _ b (by omega) ht hx h.1
    rw [show k + (n+1) = k+1+n by omega]
    exact ih (k+1) (b+4) (scan t b t) (by omega) hc hs h.2

theorem OMA.solution : OMA.R_oeis_a055183_R1.H1 := by
  have init (i : ℕ) : (stage 0).count i = readAt 9 (bump 9 (blank 9) 5) i := by
    rw [read_bump _ _ _ (by decide), zeroes]
    by_cases h : 5 = i <;> simp [stage, h]
  exact fun m hm hb => ⟨69, verified 69 0 6 _ (by decide) init (by simp [stage]) cert m hm hb⟩
