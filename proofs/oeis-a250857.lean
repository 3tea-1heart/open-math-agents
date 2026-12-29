import OMAStatements.S_oeis_a250857

open OMA.S_oeis_a250857 Finset PowerSeries

-- Count paths with i strict transitions. For n steps the times of
-- the strict transitions give a factor of binomial(n,i).
private def tab : List (List (List ℕ)) := [
  [[1], [0, 2], [0, 3, 4], [0, 4, 12, 8]],
  [[1, 1], [0, 3, 3], [0, 4, 11, 7], [0, 4, 21, 31, 14]],
  [[1, 2, 1], [0, 4, 8, 4], [0, 4, 18, 24, 10], [0, 4, 28, 64, 60, 20]],
  [[1, 3, 3, 1], [0, 4, 12, 12, 4], [0, 4, 22, 42, 34, 10], [0, 4, 32, 92, 124, 80, 20]],
  [[], [1], [0, 2], [0, 3, 4]],
  [[], [1], [0, 2], [0, 3, 4]],
  [[], [1, 1], [0, 3, 3], [0, 3, 9, 6]],
  [[], [1, 2, 1], [0, 3, 6, 3], [0, 3, 12, 15, 6]],
  [[], [], [1], [0, 2]],
  [[], [], [1], [0, 2]],
  [[], [], [1], [0, 2]],
  [[], [], [1, 1], [0, 2, 2]],
  [[], [], [], [1]],
  [[], [], [], [1]],
  [[], [], [], [1]],
  [[], [], [], [1]]]

private def path (s e i : ℕ) := ((tab.getD s []).getD e []).getD i 0

private lemma initPath : ∀ s < 16, ∀ e < 7,
    path s e 0 = (if s/4 = e then 1 else 0) ∧ path s e 7 = 0 := by decide +kernel

private lemma advPath : ∀ s < 16, ∀ e < 7, ∀ i < 7,
    (∑ t ∈ range 16, if stepOK s t then path t e i else 0) =
      path s e i + path s e (i+1) := by decide +kernel

private def B (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | i+1 => B x i * (x-i) / (i+1)

private def evalP (f : ℕ → ℕ) (x : ℚ) := ∑ i ∈ range 7, (f i:ℚ)*B x i

private lemma shift (f : ℕ → ℕ) (h : f 7 = 0) (x : ℚ) :
    evalP f (x+1) = evalP (fun i => f i + f (i+1)) x := by
  simp [evalP,sum_range_succ,B,h]
  ring

private lemma top (n s e : ℕ) (hs : s < 16) (he : e < 7) :
    topWays n s e = evalP (path s e) n := by
  induction n generalizing s with
  | zero =>
    simp [topWays,evalP,sum_range_succ,B,(initPath s hs e he).1]
  | succ n ih =>
    rw [topWays,Nat.cast_succ,shift _ (initPath s hs e he).2]
    unfold evalP
    have eq (i : ℕ) (h : i ∈ range 7) : ((path s e i + path s e (i+1) : ℕ):ℚ)*B n i =
        ∑ t ∈ range 16, if stepOK s t then (path t e i : ℚ)*B n i else 0 := by
      rw [← advPath s hs e he i (mem_range.mp h),Nat.cast_sum,sum_mul]
      simp [ite_mul]
    rw [sum_congr rfl eq,sum_comm]
    refine sum_congr rfl fun t ht => ?_
    split <;> simp_all [evalP]

private def totals (u i : ℕ) :=
  (([[16,10,5,1],[0,31,34,19,4],[0,27,84,94,50,10],[0,16,93,195,198,100,20]]
    : List (List ℕ)).getD u []).getD i 0

private lemma topLayer (n u : ℕ) (hu : u < 4) :
    layer n 0 u = evalP (totals u) n := by
  have eq : ∀ v < 4, ∀ i < 7,
      (∑ s ∈ range 16, path s (s/4+v) i) = totals v i := by decide +kernel
  rw [layer]
  trans ∑ s ∈ range 16, evalP (path s (s/4+u)) n
  · exact sum_congr rfl fun s hs => top n s _ (mem_range.mp hs) (by simp at hs; omega)
  unfold evalP
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_mul,← Nat.cast_sum,eq u hu i (mem_range.mp hi)]

private lemma extra (n : ℕ) : extras n 0 = 1 ∧ extras n 1 = n ∧
    extras n 2 = n*((n:ℚ)+1)/2 ∧ extras n 3 = n*((n:ℚ)+1)*(n+2)/6 := by
  induction n with
  | zero => simp [extras]
  | succ n ih =>
    simp only [extras,sum_range_succ,sum_range_zero,Nat.reduceSub,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    push_cast
    constructor
    · ring
    exact ⟨by ring,by ring,by ring⟩

private def P (x : ℚ) :=
  763/18*x^6 + 1949/3*x^5 + 136493/36*x^4 + 72691/6*x^3 + 693923/36*x^2 + 43319/3*x + 4096

set_option maxHeartbeats 4000000 in
private lemma closed (n : ℕ) : a n = P n := by
  obtain ⟨e0,e1,e2,e3⟩ := extra n
  simp (disch := decide) only [a,sum_range_succ,sum_range_zero,layer.eq_2,
    Nat.reduceSub,topLayer,e0,e1,e2,e3]
  norm_num [P,evalP,totals,List.getD,B,sum_range_succ]
  ring

set_option maxHeartbeats 1800000 in
private lemma recQ (n : ℕ) (hn : 7 < n) : a n =
    7*a (n-1) - 21*a (n-2) + 35*a (n-3) - 35*a (n-4) + 21*a (n-5) - 7*a (n-6) + a (n-7) := by
  simp (disch := omega) only [closed,P,Nat.cast_sub]
  push_cast
  ring

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a250857.main := by
  refine ⟨fun n _ => closed n,recQ,?_⟩
  dsimp only
  ring_nf
  ext n
  by_cases h : n ≤ 7
  · interval_cases n <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,closed] <;> norm_num [P]
  have step (p : ℚ⟦X⟧) : coeff n (p*X) = coeff (n-1) p := by
    simpa only [pow_one,if_pos (show 1≤n by omega)] using coeff_mul_X_pow' p 1 n
  simp (disch := omega) [step,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,if_neg,if_pos]
  linear_combination recQ n (by omega)
