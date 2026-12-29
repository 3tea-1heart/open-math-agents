import OMAStatements.S_oeis_a262332

open OMA.S_oeis_a262332 Finset
private abbrev Row (k : ℕ) := Fin (k+1) → Bool
private abbrev State (k : ℕ) := Fin (k+1) → Fin 3
private def rows (k : ℕ) := univ.filter fun r : Row k => rowVal k r % 3 = 0
private def advance {k : ℕ} (d : State k) (r : Row k) : State k :=
  fun j => ⟨(2*(d j).val + if r j then 1 else 0)%3,by omega⟩

-- Keep only the residues of the column prefixes. The same transfer acts
-- at every height, so a linear identity of vectors propagates by summation.
private def ways (k : ℕ) : ℕ → State k → ℤ
  | 0,d => if ∀ j, d j = 0 then 1 else 0
  | m+1,d => ∑ r ∈ rows k, ways k m (advance d r)

private def col {m k : ℕ} (A : Fin m → Row k) (j : Fin (k+1)) :=
  ∑ i : Fin m, if A i j then 2^(m-1-i.val) else 0

private lemma colCons {m k : ℕ} (r : Row k) (A : Fin m → Row k) (j : Fin (k+1)) :
    col (Fin.cons r A : Fin (m+1) → Row k) j = (if r j then 2^m else 0) + col A j := by
  unfold col
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show m+1-1-(i.val+1) = m-1-i.val by omega]

private lemma count (k m : ℕ) (d : State k) : ways k m d =
    ((univ.filter fun A : Fin m → Row k =>
      (∀ i, rowVal k (A i) % 3 = 0) ∧
      ∀ j, ((d j).val * 2^m + col A j) % 3 = 0).card : ℤ) := by
  induction m generalizing d with
  | zero =>
    have q (j) : (d j).val % 3 = 0 ↔ d j = 0 := by rw [Nat.mod_eq_of_lt (d j).isLt]; simp
    simp [ways,col,q]; split <;> simp
  | succ m ih =>
    rw [ways,rows,sum_filter,card_filter,
      ← (Fin.consEquiv (fun _ : Fin (m+1) => Row k)).sum_comp,Fintype.sum_prod_type,Nat.cast_sum]
    refine sum_congr rfl fun r _ => ?_
    by_cases h : rowVal k r % 3 = 0
    · rw [if_pos h,ih,card_filter,Nat.cast_sum,Nat.cast_sum]
      refine sum_congr rfl fun A _ => ?_
      have e (j : Fin (k+1)) :
          ((advance d r j).val*2^m + col A j)%3 =
          ((d j).val*2^(m+1) + ((if r j then 2^m else 0) + col A j))%3 := by
        simp only [advance]
        rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod]
        split <;> ring_nf
      simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,
        colCons,e,h,true_and]
    · simp [h,Fin.consEquiv,Fin.forall_fin_succ]

private lemma transfer (k : ℕ) (b c : ℤ)
    (base : ∀ d, ways k 4 d = b*ways k 3 d + c*ways k 2 d - b*c*ways k 1 d)
    (n : ℕ) (hn : 4 ≤ n) : (T n k : ℤ) =
    b*T (n-1) k + c*T (n-2) k - b*c*T (n-3) k := by
  have go (m : ℕ) (d : State k) : ways k (m+4) d =
      b*ways k (m+3) d + c*ways k (m+2) d - b*c*ways k (m+1) d := by
    induction m generalizing d with
    | zero => exact base d
    | succ m ih =>
      have eq (i) := ways.eq_2 k d i
      rw [eq (m+4),eq (m+3),eq (m+2),eq (m+1)]
      simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun r _ => ih _
  have read (m : ℕ) : (T m k : ℤ) = ways k (m+1) (fun _ => 0) := by
    simp [count,T,col,colVal,Row]
    congr 1
  obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
  simp only [Nat.reduceSubDiff,read]
  exact go (m+1) _

-- Store the first three nonempty layers with ternary column indexing.
-- Each layer is checked from its predecessor so no large sum is unrolled.
private def layer {k : ℕ} (t : Array ℤ) (d : State k) : ℤ :=
  t[∑ j, (d j).val*3^j.val]!

private def addRow {k : ℕ} (f : State k → ℤ) (d : State k) :=
  ∑ r ∈ rows k, f (advance d r)

private lemma initialRows (k : ℕ) (b c : ℤ) (u v w : State k → ℤ)
    (h : ∀ d, ways k 1 d = u d ∧ addRow u d = v d ∧ addRow v d = w d ∧
      addRow w d = b*w d + c*v d - b*c*u d) :
    ∀ d, ways k 4 d = b*ways k 3 d + c*ways k 2 d - b*c*ways k 1 d := by
  have p : ways k 1 = u := funext fun d => (h d).1
  have q : ways k 2 = v := by
    change addRow (ways k 1) = v
    rw [p]
    exact funext fun d => (h d).2.1
  have r : ways k 3 = w := by
    change addRow (ways k 2) = w
    rw [q]
    exact funext fun d => (h d).2.2.1
  intro d
  change addRow (ways k 3) d = _
  rw [p,q,r]
  exact (h d).2.2.2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a262332.main := by
  intro n h
  have a := transfer 1 2 1 (initialRows 1 2 1
    (layer #[1,0,0,0,1,0,0,0,0])
    (layer #[2,0,0,0,1,0,0,0,1])
    (layer #[3,0,0,0,3,0,0,0,2])
    (by decide +kernel)) n h
  have b := transfer 2 3 3 (initialRows 2 3 3
    (layer #[1,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
    (layer #[3,0,0,0,1,0,0,0,1,0,0,1,1,0,0,0,0,0,0,1,0,0,0,0,1,0,0])
    (layer #[5,0,0,0,5,0,0,0,2,0,0,2,5,0,0,0,2,0,0,2,0,0,0,2,2,0,0])
    (by decide +kernel)) n h
  have c := transfer 3 6 9 (initialRows 3 6 9
    (layer #[1,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
    (layer #[6,0,0,0,2,0,0,0,2,0,0,2,2,0,0,0,0,0,0,2,0,0,0,0,2,0,0,0,2,0,0,0,0,2,0,0,2,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,2,2,0,0,0,0,0,0,0,0,0,0,1,0,0,0,2,0,0,0,1,0,0,0,1])
    (layer #[15,0,0,0,15,0,0,0,6,0,0,6,15,0,0,0,6,0,0,6,0,0,0,6,6,0,0,0,15,0,0,0,6,6,0,0,15,0,0,0,15,0,0,0,6,0,0,6,6,0,0,0,6,0,0,0,6,6,0,0,0,6,0,0,6,0,0,0,6,6,0,0,6,0,0,0,6,0,0,0,6])
    (by decide +kernel)) n h
  norm_num at a b c
  exact ⟨a,b,c⟩
