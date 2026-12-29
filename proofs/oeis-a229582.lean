import OMAStatements.S_oeis_a229582

open OMA.S_oeis_a229582 PowerSeries Finset
private abbrev R := Fin 4 → Fin 3

-- m is the first unused color. Consume one position at a time.
private def legal (n m : ℕ) (f : ℕ → ℕ) :=
  ∀ i < n, ∀ v < f i, v < m ∨ ∃ j < i, f j = v

private instance (n m : ℕ) (f : ℕ → ℕ) : Decidable (legal n m f) := by
  unfold legal
  infer_instance

private lemma digit (n m : ℕ) (f : ℕ → ℕ) :
    legal (n+1) m f ↔ f 0 ≤ m ∧ legal n (max m (f 0 + 1)) (fun i => f (i+1)) := by
  constructor
  · intro h
    constructor
    · by_contra! e
      simpa using h 0 (by omega) m e
    · intro i hi v hv
      rcases h (i+1) (by omega) v hv with e | ⟨_|j,b,e⟩
      · left; omega
      · left; omega
      · exact Or.inr ⟨j,by omega,e⟩
  · rintro ⟨a,h⟩ (_|i) hi v hv
    · left; omega
    rcases h i (by omega) v hv with e | ⟨j,b,e⟩
    · by_cases b : v < m
      · exact Or.inl b
      · exact Or.inr ⟨0,by omega,by omega⟩
    · exact Or.inr ⟨j+1,by omega,e⟩

private def readAt {n : ℕ} (A : Fin n → R) (i : ℕ) : ℕ :=
  if h : i < 4 * n then (A ⟨i / 4,by omega⟩ ⟨i % 4,by omega⟩).val else 0

private lemma major (n : ℕ) (A : Fin n → R) :
    isRowMajor n A ↔ legal (4*n) 0 (readAt A) := by
  constructor
  · intro h i hi v hv
    rw [readAt,dif_pos hi] at hv
    obtain ⟨j,b,e⟩ := h ⟨i,hi⟩ v hv
    exact Or.inr ⟨j.val,b,by simpa [readAt,j.isLt] using e⟩
  · intro h i v hv
    rcases h i.val i.isLt v (by simpa [readAt,i.isLt] using hv) with a | ⟨j,b,e⟩
    · omega
    · have u := b.trans i.isLt
      exact ⟨⟨j,u⟩,b,by simpa [readAt,u] using e⟩

private lemma read_step {n : ℕ} (x : R) (A : Fin n → R) (i : ℕ) :
    readAt (Fin.cons x A) (i+4) = readAt A i := by
  unfold readAt
  split_ifs with h g g
  · have r : (⟨(i+4)/4,by omega⟩ : Fin (n+1)) = (⟨i/4,by omega⟩ : Fin n).succ :=
      Fin.ext (by simp)
    rw [r,Fin.cons_succ]
    congr 2
    exact Fin.ext (by simp)
  all_goals first | rfl | omega

private abbrev fit (m : ℕ) (x : R) := (x 0).val ≤ m ∧ (x 1).val ≤ (max m ((x 0).val+1)) ∧ (x 2).val ≤ (max (max m ((x 0).val+1)) ((x 1).val+1)) ∧ (x 3).val ≤ (max (max (max m ((x 0).val+1)) ((x 1).val+1)) ((x 2).val+1))
private def addColor (m : ℕ) (x : R) := (max (max (max (max m ((x 0).val+1)) ((x 1).val+1)) ((x 2).val+1)) ((x 3).val+1))

private lemma legal_step {n : ℕ} (m : ℕ) (x : R) (A : Fin n → R) :
    legal (4*(n+1)) m (readAt (Fin.cons x A)) ↔ fit m x ∧ legal (4*n) (addColor m x) (readAt A) := by
  rw [Nat.mul_succ,digit,digit,digit,digit]
  have e : (fun i => readAt (Fin.cons x A) (i+4)) = readAt A := funext (read_step x A)
  rw [e]
  simp only [fit, addColor, and_assoc]
  have h0 : readAt (Fin.cons x A) 0 = (x 0).val := by
    rw [readAt,dif_pos (by omega)]
    exact congrArg (fun f : R => (f 0).val) (Fin.cons_zero (α := fun _ => R) x A)
  have h1 : readAt (Fin.cons x A) 1 = (x 1).val := by
    rw [readAt,dif_pos (by omega)]
    exact congrArg (fun f : R => (f 1).val) (Fin.cons_zero (α := fun _ => R) x A)
  have h2 : readAt (Fin.cons x A) 2 = (x 2).val := by
    rw [readAt,dif_pos (by omega)]
    exact congrArg (fun f : R => (f 2).val) (Fin.cons_zero (α := fun _ => R) x A)
  have h3 : readAt (Fin.cons x A) 3 = (x 3).val := by
    rw [readAt,dif_pos (by omega)]
    exact congrArg (fun f : R => (f 3).val) (Fin.cons_zero (α := fun _ => R) x A)
  rw [h0,h1,h2,h3]

private def inside (x : R) : ℕ := ∑ j : Fin 3, if x j.castSucc = x j.succ then 1 else 0
private def gap (p : Option R) (x : R) : ℕ :=
  match p with
  | none => 0
  | some y => ∑ j : Fin 3, if y j.succ = x j.castSucc then 1 else 0

private def cost (p : Option R) (x : R) := inside x + gap p x
private def errors {n : ℕ} (p : Option R) (A : Fin n → R) :=
  mistakes n A + if h : 0 < n then gap p (A ⟨0,h⟩) else 0

private lemma err {n : ℕ} (A : Fin (n+1) → R) : mistakes (n+1) A =
    (∑ i, inside (A i)) + ∑ j : Fin n, gap (some (A j.castSucc)) (A j.succ) := rfl

private lemma err_step {n : ℕ} (p : Option R) (x : R) (A : Fin n → R) :
    errors p (Fin.cons x A) = cost p x + errors (some x) A := by
  cases n with
  | zero =>
    have h : mistakes 0 A = 0 := by simp [mistakes]
    simp [errors, h, err, cost]
  | succ n =>
    simp only [errors, err, cost, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.castSucc_zero, ← Fin.succ_castSucc, Nat.succ_pos, dif_pos]
    change _ + gap p x = _ + (_ + gap (some x) (A 0))
    omega

private def count (n : ℕ) (p : Option R) (m k : ℕ) :=
  ∑ A : Fin n → R, if legal (4*n) m (readAt A) ∧ errors p A = k then 1 else 0

-- Normalize the two natural-number arguments of a repeated lookup.
private def getN (f : ℕ → ℕ) (i : ℕ) := i.casesOn (motive := fun _ => ℕ) (f 0) (fun j => f j.succ)
private lemma getN_eq (f : ℕ → ℕ) (i : ℕ) : getN f i = f i := by cases i <;> rfl

private def move (f : Option R → ℕ → ℕ → ℕ) (p : Option R) (m k : ℕ) (x : R) :=
  if fit m x ∧ cost p x ≤ k then
    getN (fun u => getN (f (some x) u) (k - cost p x)) (addColor m x) else 0

private lemma count_step (n : ℕ) (p : Option R) (m k : ℕ) :
    count (n+1) p m k = ∑ x, move (count n) p m k x := by
  unfold count move
  simp only [getN_eq]
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => R)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_const_zero (s := (univ : Finset (Fin n → R))), ← sum_ite_irrel]
  refine sum_congr rfl fun A _ => ?_
  have he : (Fin.consEquiv (fun _ : Fin (n+1) => R)) (x,A) = Fin.cons x A := rfl
  simp only [he,legal_step,err_step,sum_const_zero]
  split_ifs <;> grind

private def dp (n : ℕ) : Option R → ℕ → ℕ → ℕ :=
  n.rec (motive := fun _ => Option R → ℕ → ℕ → ℕ)
    (fun _ _ k => if k = 0 then 1 else 0)
    (fun _ f p m k => ∑ x, move f p m k x)

private lemma dp_step (n : ℕ) (p : Option R) (m k : ℕ) :
    dp (n+1) p m k = ∑ x, move (dp n) p m k x := rfl

private lemma dp_eq (n : ℕ) : count n = dp n := by
  induction n with
  | zero =>
    funext p m k
    simp [count,legal,errors,mistakes,dp,eq_comm]
  | succ n ih =>
    funext p m k
    rw [count_step,ih,dp_step]

private lemma total (n : ℕ) : a n = dp n none 0 1 := by
  rw [← dp_eq]
  cases n with
  | zero => simp [a,count,errors,mistakes]
  | succ n =>
    simp only [a,Nat.succ_ne_zero,if_false,Fintype.card_subtype,count,← major]
    simp [errors,gap, and_comm]

private lemma recAll (n : ℕ) (p : Option R) (m k : ℕ) (hm : m < 4) (hk : k < 2) :
    dp (n+4) p m k + 81 * dp (n+2) p m k = 18 * dp (n+3) p m k := by
  induction n generalizing p m k with
  | zero => revert k; revert m; revert p; decide +kernel
  | succ n ih =>
    simp only [Nat.add_right_comm n 1,dp_step _ p m k,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [move,getN_eq]
    split
    · exact ih _ _ _ (by unfold addColor; omega) (by omega)
    · simp

private lemma step (n : ℕ) :
    a (n+4) + 81 * a (n+2) = 18 * a (n+3) := by
  simp only [total]
  exact recAll n _ _ _ (by decide) (by decide)

private lemma v0 : a 0 = 0 := (total _).trans (by decide +kernel)
private lemma v1 : a 1 = 6 := (total _).trans (by decide +kernel)
private lemma v2 : a 2 = 116 := (total _).trans (by decide +kernel)
private lemma v3 : a 3 = 1620 := (total _).trans (by decide +kernel)

set_option maxHeartbeats 2800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a229582.main := by
  constructor
  · rw [show (1 - 9 * X : PowerSeries ℚ)^2 = 1 - 18*X + 81*X^2 by ring]
    ext (_|_|_|_|n) <;>
      simp [v0, v1, v2, v3, pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_succ_mul_X,
        coeff_X, coeff_mul_C, ← map_ofNat (C : ℚ →+* _)] <;> try norm_num
    have h := step n
    qify at h
    linear_combination h
  · intro n h
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hs : n < 4
      · interval_cases n <;> norm_num [v2, v3]
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have t := step n
      zify at t
      rw [ih (n+2) (by omega) (by omega), ih (n+3) (by omega) (by omega)] at t
      simp only [Nat.reduceSubDiff,pow_add] at t ⊢
      push_cast at t ⊢
      linear_combination t
